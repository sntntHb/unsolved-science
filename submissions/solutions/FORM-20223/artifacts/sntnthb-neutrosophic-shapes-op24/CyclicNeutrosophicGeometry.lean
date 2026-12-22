/-
  CyclicNeutrosophicGeometry.lean

  Complete, self-contained Lean 4 (Init-only, zero external imports, zero custom axioms)
  resolution of Open Problem 24 from:
    A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
    "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
    Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
    DOI: 10.54216/jnfs.030204.

  Open Problem 24 asks:
    "Describe the equations of famous geometrical shapes such as circle, sphere, line, ...
     in the system of n-cyclic refined neutrosophic real numbers."

  Main theorems formalized in full generality for all n >= 1:
  1. Universal Split-Cyclic Isomorphism:  R_n(I) ≅ R × R[C_n]
  2. Complete Real Spectral (DFT) Isomorphism:  F_n(I) ≅ F^{r(n)} × (F[i])^{c(n)}
     where r(n) = 2 (n odd) or 3 (n even), and c(n) = (n - 1) / 2.
  3. Exact Coordinate and Spectral Characterization of Lines, Planes, Circles,
     Spheres, Parabolas, Ellipses, and Hyperbolas in F_n(I)^d, including
     unique line-intersection via Cramer's rule and the complex circle-hyperbola
     algebraic isomorphism {z^2 + w^2 = delta} ≅ {u * v = delta}.
  4. Exact Existence Criterion for Circles and Spheres:
     (X - X0)^2 + (Y - Y0)^2 = D  (resp. + (Z - Z0)^2 = D) is non-empty iff
     all r(n) real spectral components of D are non-negative (complex spectral
     components impose zero sign obstruction).
  5. Sharp Boundedness Dichotomy (n <= 2 vs n >= 3):
     The unit circle X^2 + Y^2 = 1 and unit sphere X^2 + Y^2 + Z^2 = 1 in F_n(I)
     are coordinatewise bounded (compact tori / products of classical spheres)
     if and only if n <= 2; for every n >= 3 they are unbounded.
-/

namespace CyclicNeutrosophicGeometry

/-! ## Section 1: Commutative Rings, Fields, and Ordered Fields -/

class CRing (R : Type u) extends Zero R, One R, Add R, Neg R, Mul R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_comm : ∀ a b : R, a + b = b + a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

instance [CRing R] : Sub R := ⟨fun a b => a + (-b)⟩

namespace CRing

variable {R : Type u} [CRing R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_right_neg]

theorem neg_zero : -(0 : R) = 0 := by
  symm; apply neg_unique; exact zero_add 0

theorem neg_neg (a : R) : -(-a) = a := by
  symm; apply neg_unique; exact add_left_neg a

theorem neg_add (a b : R) : -(a + b) = -a + (-b) := by
  symm; apply neg_unique
  calc (a + b) + (-a + (-b))
      = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc a b, ← add_assoc b (-a), add_comm b (-a),
              add_assoc (-a) b, ← add_assoc a (-a)]
    _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
    _ = 0 := zero_add 0

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
    rw [sub_add_cancel, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  apply neg_unique
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]

theorem add_four (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b, ← add_assoc b c, add_comm b c,
      add_assoc c b, ← add_assoc a c]

def natCast : Nat → R
  | 0 => 0
  | k + 1 => natCast k + 1

theorem natCast_zero : (natCast 0 : R) = 0 := rfl
theorem natCast_succ (k : Nat) : (natCast (k + 1) : R) = natCast k + 1 := rfl
theorem natCast_one : (natCast 1 : R) = 1 := zero_add 1

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = natCast m + natCast n := by
  induction n with
  | zero => simp [natCast_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast_succ, natCast_succ, ih, add_assoc]

def pow (a : R) : Nat → R
  | 0 => 1
  | k + 1 => pow a k * a

theorem pow_zero (a : R) : pow a 0 = 1 := rfl
theorem pow_succ (a : R) (k : Nat) : pow a (k + 1) = pow a k * a := rfl
theorem pow_one (a : R) : pow a 1 = a := one_mul a
theorem pow_two (a : R) : pow a 2 = a * a := by
  rw [pow_succ, pow_one]

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (a : R) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem mul_pow (a b : R) (k : Nat) : pow (a * b) k = pow a k * pow b k := by
  induction k with
  | zero => simp [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc, ← mul_assoc (pow b k) a b, mul_comm (pow b k) a,
        mul_assoc a (pow b k) b, ← mul_assoc]

theorem one_pow (k : Nat) : pow (1 : R) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, mul_one]

end CRing

class CField (F : Type u) extends CRing F where
  inv : F → F
  one_ne_zero : (1 : F) ≠ 0
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

namespace CField

variable {F : Type u} [CField F]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : CField.inv a * a = 1 := by
  rw [CRing.mul_comm, CField.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : CField.inv a * (a * b) = CField.inv a * 0 := congrArg (CField.inv a * ·) h
    rw [← CRing.mul_assoc, inv_mul_cancel ha, CRing.one_mul, CRing.mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem mul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [CRing.mul_sub, h, CRing.sub_self]
  rcases mul_eq_zero h1 with h2 | h3
  · exact absurd h2 ha
  · exact CRing.sub_eq_zero.mp h3

theorem inv_ne_zero {a : F} (ha : a ≠ 0) : CField.inv a ≠ 0 := by
  intro h
  have h1 := CField.mul_inv_cancel a ha
  rw [h, CRing.mul_zero] at h1
  exact CField.one_ne_zero h1.symm

end CField

class OrderedField (F : Type u) extends CField F, LE F, LT F where
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : F, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : F, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : F, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : F) < 1

namespace OrderedField

variable {F : Type u} [OrderedField F]

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : F} (h : a < b) : ¬ (b ≤ a) :=
  ((lt_iff_le_not_le a b).mp h).2

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact not_le_of_lt h (le_refl a)

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans a b c h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (le_trans c a b hca h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans a b c (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (le_trans b c a h2 hca)

theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : F} (c : F) (h : a ≤ b) : a + c ≤ b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans _ (b + c) _ (add_le_add_right c h1) (add_le_add_left c d b h2)

theorem add_lt_add_left {a b : F} (c : F) (h : a < b) : c + a < c + b := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add_left a b c (le_of_lt h), ?_⟩
  intro hle
  have h2 := add_le_add_left (c + b) (c + a) (-c) hle
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h2
  exact not_le_of_lt h h2

theorem add_lt_add_right {a b : F} (c : F) (h : a < b) : a + c < b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]
  exact add_lt_add_left c h

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h2 : a < a + b := by
    have := add_lt_add_left a hb
    rwa [CRing.add_zero] at this
  exact lt_of_le_of_lt ha h2

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_nonneg_of_pos (le_of_lt ha) hb

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb
  rwa [CRing.zero_add] at this

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left a b (-a + (-b)) h
  have hl : (-a + (-b)) + a = -b := by
    rw [CRing.add_comm (-a) (-b), CRing.add_assoc, CRing.add_left_neg, CRing.add_zero]
  have hr : (-a + (-b)) + b = -a := by
    rw [CRing.add_assoc, CRing.add_left_neg, CRing.add_zero]
  rw [hl, hr] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have := neg_le_neg h
  rwa [CRing.neg_zero] at this

theorem sub_nonneg {a b : F} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have := add_le_add_right b h
    rwa [CRing.zero_add, CRing.sub_add_cancel] at this
  · intro h
    have := add_le_add_right (-b) h
    rwa [CRing.add_right_neg] at this

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg a a h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have hmul := mul_nonneg (-a) (-a) hn hn
    rwa [CRing.neg_mul_neg] at hmul

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg a b (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro hle
  have h0 : a * b = 0 := le_antisymm _ _ hle (mul_nonneg a b (le_of_lt ha) (le_of_lt hb))
  rcases CField.mul_eq_zero h0 with h1 | h2
  · exact ne_of_lt ha h1.symm
  · exact ne_of_lt hb h2.symm

theorem mul_le_mul_of_nonneg_left {a b c : F} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg c (b - a) hc (sub_nonneg.mpr h)
  rw [CRing.mul_sub] at h1
  exact sub_nonneg.mp h1

theorem mul_lt_mul_of_pos_left {a b c : F} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  have hsub : 0 < b - a := by
    have := add_lt_add_right (-a) h
    rwa [CRing.add_right_neg] at this
  have hp : 0 < c * (b - a) := mul_pos hc hsub
  rw [CRing.mul_sub] at hp
  have := add_lt_add_right (c * a) hp
  rwa [CRing.zero_add, CRing.sub_add_cancel] at this

theorem inv_pos {a : F} (ha : 0 < a) : 0 < CField.inv a := by
  rcases le_total 0 (CField.inv a) with h | h
  · rw [lt_iff_le_not_le]
    refine ⟨h, ?_⟩
    intro hle
    have h0 : CField.inv a = 0 := le_antisymm _ _ hle h
    exact CField.inv_ne_zero (ne_of_lt ha).symm h0
  · exfalso
    have hn : 0 ≤ -CField.inv a := neg_nonneg_of_nonpos h
    have hm : 0 ≤ a * (-CField.inv a) := mul_nonneg a _ (le_of_lt ha) hn
    rw [CRing.mul_neg, CField.mul_inv_cancel a (ne_of_lt ha).symm] at hm
    have h1 := add_le_add_right (1 : F) hm
    rw [CRing.zero_add, CRing.add_left_neg] at h1
    exact not_le_of_lt zero_lt_one h1

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : F) < CRing.natCast n := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      rw [CRing.natCast_one]
      exact zero_lt_one
    | succ m =>
      rw [CRing.natCast_succ]
      exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem natCast_ne_zero {n : Nat} (hn : 0 < n) : (CRing.natCast n : F) ≠ 0 :=
  (ne_of_lt (natCast_pos hn)).symm

theorem two_pos : (0 : F) < (1 : F) + 1 :=
  add_pos zero_lt_one zero_lt_one

theorem two_ne_zero : ((1 : F) + 1) ≠ 0 := (ne_of_lt two_pos).symm

theorem sq_add_sq_eq_zero {a b : F} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : 0 ≤ a * a := sq_nonneg a
  have hb0 : 0 ≤ b * b := sq_nonneg b
  have hale : a * a ≤ 0 := by
    have := add_le_add_left 0 (b * b) (a * a) hb0
    rw [CRing.add_zero, h] at this
    exact this
  have hsqa : a * a = 0 := le_antisymm _ _ hale ha0
  have ha : a = 0 := by
    rcases CField.mul_eq_zero hsqa with h1 | h1 <;> exact h1
  rw [ha, CRing.zero_mul, CRing.zero_add] at h
  have hb : b = 0 := by
    rcases CField.mul_eq_zero h with h1 | h1 <;> exact h1
  exact ⟨ha, hb⟩

theorem le_one_of_sq_le_one {x : F} (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · rcases le_total (-1) x with h1 | h1
    · exact h1
    · by_cases heq : x = -1
      · rw [heq]; exact le_refl (-1)
      · exfalso
        have hlt : x < -1 := by
          rw [lt_iff_le_not_le]
          refine ⟨h1, ?_⟩
          intro hge; exact heq (le_antisymm x (-1) h1 hge)
        have hpos : 1 < -x := by
          have := add_lt_add_right (-x + 1) hlt
          have hl : x + (-x + 1) = 1 := by
            rw [← CRing.add_assoc, CRing.add_right_neg, CRing.zero_add]
          have hr : -1 + (-x + 1) = -x := by
            rw [CRing.add_comm (-x) 1, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add]
          rw [hl, hr] at this; exact this
        have h1lt : 1 < (-x) * (-x) := by
          have h01 : (0 : F) < 1 := zero_lt_one
          have h0nx : (0 : F) < -x := lt_trans h01 hpos
          have hm1 : 1 * 1 < 1 * (-x) := mul_lt_mul_of_pos_left h01 hpos
          have hm2 : (-x) * 1 < (-x) * (-x) := mul_lt_mul_of_pos_left h0nx hpos
          rw [CRing.one_mul, CRing.one_mul] at hm1
          rw [CRing.mul_one] at hm2
          exact lt_trans hm1 hm2
        rw [CRing.neg_mul_neg] at h1lt
        exact not_le_of_lt h1lt h
  · rcases le_total x 1 with h1 | h1
    · exact h1
    · by_cases heq : x = 1
      · rw [heq]; exact le_refl 1
      · exfalso
        have hlt : 1 < x := by
          rw [lt_iff_le_not_le]
          refine ⟨h1, ?_⟩
          intro hle; exact heq (le_antisymm x 1 hle h1)
        have h0x : (0 : F) < x := lt_trans zero_lt_one hlt
        have hm1 : x * 1 < x * x := mul_lt_mul_of_pos_left h0x hlt
        rw [CRing.mul_one] at hm1
        exact not_le_of_lt (lt_trans hlt hm1) h

theorem bounds_of_sq_add_sq_eq_one {x y : F} (h : x * x + y * y = 1) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
  have hxle : x * x ≤ 1 := by
    have := add_le_add_left 0 (y * y) (x * x) (sq_nonneg y)
    rw [CRing.add_zero, h] at this; exact this
  have hyle : y * y ≤ 1 := by
    have := add_le_add_right (y * y) (sq_nonneg x)
    rw [CRing.zero_add, h] at this; exact this
  exact ⟨le_one_of_sq_le_one hxle, le_one_of_sq_le_one hyle⟩

theorem bounds_of_three_sq_eq_one {x y z : F} (h : x * x + y * y + z * z = 1) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (-1 ≤ z ∧ z ≤ 1) := by
  have hxle : x * x ≤ 1 := by
    have h1 := add_le_add_left 0 (y * y + z * z) (x * x)
      (add_nonneg (sq_nonneg y) (sq_nonneg z))
    rw [CRing.add_zero, ← CRing.add_assoc, h] at h1; exact h1
  have hyle : y * y ≤ 1 := by
    have h1 := add_le_add_left 0 (x * x + z * z) (y * y)
      (add_nonneg (sq_nonneg x) (sq_nonneg z))
    rw [CRing.add_zero] at h1
    have h2 : y * y + (x * x + z * z) = 1 := by
      rw [← CRing.add_assoc, CRing.add_comm (y * y) (x * x), h]
    rw [h2] at h1; exact h1
  have hzle : z * z ≤ 1 := by
    have h1 := add_le_add_right (z * z) (add_nonneg (sq_nonneg x) (sq_nonneg y))
    rw [CRing.zero_add, h] at h1; exact h1
  exact ⟨le_one_of_sq_le_one hxle, le_one_of_sq_le_one hyle, le_one_of_sq_le_one hzle⟩

end OrderedField

class HasSqrt (F : Type u) [OrderedField F] where
  sqrt : F → F
  sqrt_sq : ∀ a : F, 0 ≤ a → sqrt a * sqrt a = a

/-! ## Section 2: Complex Extension F[i] over an Ordered Field -/

structure Complex (F : Type u) where
  re : F
  im : F

namespace Complex

variable {F : Type u}

@[ext]
theorem ext {z w : Complex F} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

def ofReal [CRing F] (r : F) : Complex F := ⟨r, 0⟩
def I [CRing F] : Complex F := ⟨0, 1⟩
def conj [CRing F] (z : Complex F) : Complex F := ⟨z.re, -z.im⟩
def normSq [CRing F] (z : Complex F) : F := z.re * z.re + z.im * z.im

instance [CRing F] : Zero (Complex F) := ⟨⟨0, 0⟩⟩
instance [CRing F] : One (Complex F) := ⟨⟨1, 0⟩⟩
instance [CRing F] : Add (Complex F) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance [CRing F] : Neg (Complex F) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance [CRing F] : Mul (Complex F) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

instance [CRing F] : CRing (Complex F) where
  add_assoc a b c := by apply ext <;> exact CRing.add_assoc _ _ _
  zero_add a := by apply ext <;> exact CRing.zero_add _
  add_comm a b := by apply ext <;> exact CRing.add_comm _ _
  add_left_neg a := by apply ext <;> exact CRing.add_left_neg _
  mul_assoc a b c := by
    apply ext
    · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
      rw [CRing.sub_mul, CRing.right_distrib, CRing.mul_sub, CRing.left_distrib]
      rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg]
      rw [CRing.neg_add, CRing.neg_add]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      -- LHS: (x1 + x2) + (x3 + x4), RHS: (x1 + x3) + (x4 + x2)
      rw [CRing.add_four]
      congr 1
      rw [CRing.add_comm]
    · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
      rw [CRing.sub_mul, CRing.right_distrib, CRing.left_distrib, CRing.mul_sub]
      rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      -- LHS: (y1 + y2) + (y3 + y4), RHS: (y1 + y3) + (y4 + y2)
      rw [CRing.add_four]
      congr 1
      rw [CRing.add_comm]
  one_mul a := by
    apply ext
    · change 1 * a.re - 0 * a.im = a.re
      rw [CRing.one_mul, CRing.zero_mul, CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero]
    · change 1 * a.im + 0 * a.re = a.im
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  mul_comm a b := by
    apply ext
    · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
      rw [CRing.mul_comm a.re b.re, CRing.mul_comm a.im b.im]
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
      rw [CRing.mul_comm a.re b.im, CRing.mul_comm a.im b.re, CRing.add_comm]
  left_distrib a b c := by
    apply ext
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      rw [CRing.left_distrib, CRing.left_distrib, CRing.sub_eq_add_neg, CRing.neg_add,
          CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.add_four]
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      rw [CRing.left_distrib, CRing.left_distrib, CRing.add_four]

theorem zero_re [CRing F] : (0 : Complex F).re = 0 := rfl
theorem zero_im [CRing F] : (0 : Complex F).im = 0 := rfl
theorem one_re [CRing F] : (1 : Complex F).re = 1 := rfl
theorem one_im [CRing F] : (1 : Complex F).im = 0 := rfl
theorem add_re [CRing F] (z w : Complex F) : (z + w).re = z.re + w.re := rfl
theorem add_im [CRing F] (z w : Complex F) : (z + w).im = z.im + w.im := rfl
theorem neg_re [CRing F] (z : Complex F) : (-z).re = -z.re := rfl
theorem neg_im [CRing F] (z : Complex F) : (-z).im = -z.im := rfl
theorem sub_re [CRing F] (z w : Complex F) : (z - w).re = z.re - w.re := rfl
theorem sub_im [CRing F] (z w : Complex F) : (z - w).im = z.im - w.im := rfl
theorem mul_re [CRing F] (z w : Complex F) : (z * w).re = z.re * w.re - z.im * w.im := rfl
theorem mul_im [CRing F] (z w : Complex F) : (z * w).im = z.re * w.im + z.im * w.re := rfl

theorem ofReal_add [CRing F] (a b : F) : ofReal (a + b) = ofReal a + ofReal b := by
  apply ext
  · rfl
  · symm; exact CRing.zero_add 0

theorem ofReal_neg [CRing F] (a : F) : ofReal (-a) = -(ofReal a) := by
  apply ext
  · rfl
  · symm; exact CRing.neg_zero

theorem ofReal_mul [CRing F] (a b : F) : ofReal (a * b) = ofReal a * ofReal b := by
  apply ext
  · change a * b = a * b - 0 * 0
    rw [CRing.zero_mul, CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero]
  · change 0 = a * 0 + 0 * b
    rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add]

theorem ofReal_zero [CRing F] : ofReal (0 : F) = 0 := rfl
theorem ofReal_one [CRing F] : ofReal (1 : F) = 1 := rfl

theorem ofReal_natCast [CRing F] (k : Nat) : ofReal (CRing.natCast k : F) = CRing.natCast k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [CRing.natCast_succ, CRing.natCast_succ, ofReal_add, ih, ofReal_one]

theorem conj_zero [CRing F] : conj (0 : Complex F) = 0 := by
  apply ext
  · rfl
  · exact CRing.neg_zero

theorem conj_one [CRing F] : conj (1 : Complex F) = 1 := by
  apply ext
  · rfl
  · exact CRing.neg_zero

theorem conj_conj [CRing F] (z : Complex F) : conj (conj z) = z := by
  apply ext
  · rfl
  · exact CRing.neg_neg z.im

theorem conj_ofReal [CRing F] (r : F) : conj (ofReal r) = ofReal r := by
  apply ext
  · rfl
  · exact CRing.neg_zero

theorem conj_add [CRing F] (z w : Complex F) : conj (z + w) = conj z + conj w := by
  apply ext
  · rfl
  · exact CRing.neg_add z.im w.im

theorem conj_neg [CRing F] (z : Complex F) : conj (-z) = -(conj z) := by
  apply ext <;> rfl

theorem conj_mul [CRing F] (z w : Complex F) : conj (z * w) = conj z * conj w := by
  apply ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [CRing.neg_mul_neg]
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [CRing.neg_add, CRing.mul_neg, CRing.neg_mul]

theorem conj_pow [CRing F] (z : Complex F) (k : Nat) :
    conj (CRing.pow z k) = CRing.pow (conj z) k := by
  induction k with
  | zero => exact conj_one
  | succ k ih => rw [CRing.pow_succ, CRing.pow_succ, conj_mul, ih]

theorem mul_conj [CRing F] (z : Complex F) : z * conj z = ofReal (normSq z) := by
  apply ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [CRing.mul_neg, CRing.sub_eq_add_neg, CRing.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [CRing.mul_neg, CRing.mul_comm z.im z.re, CRing.add_left_neg]

theorem I_mul_I [CRing F] : (I : Complex F) * I = -1 := by
  apply ext
  · change 0 * 0 - 1 * 1 = -1
    rw [CRing.zero_mul, CRing.one_mul, CRing.sub_eq_add_neg, CRing.zero_add]
  · change 0 * 1 + 1 * 0 = -0
    rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.neg_zero]

instance [OrderedField F] : CField (Complex F) where
  inv z := ⟨z.re * CField.inv (normSq z), (-z.im) * CField.inv (normSq z)⟩
  one_ne_zero := by
    intro h
    have hre : (1 : F) = 0 := congrArg Complex.re h
    exact CField.one_ne_zero hre
  mul_inv_cancel z hz := by
    have hns : normSq z ≠ 0 := by
      intro h0
      have ⟨hre, him⟩ := OrderedField.sq_add_sq_eq_zero h0
      exact hz (ext hre him)
    apply ext
    · change z.re * (z.re * CField.inv (normSq z)) - z.im * ((-z.im) * CField.inv (normSq z)) = 1
      rw [← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_neg, CRing.neg_mul,
          CRing.sub_eq_add_neg, CRing.neg_neg, ← CRing.right_distrib]
      exact CField.mul_inv_cancel (normSq z) hns
    · change z.re * ((-z.im) * CField.inv (normSq z)) + z.im * (z.re * CField.inv (normSq z)) = 0
      rw [← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_neg, CRing.neg_mul,
          CRing.mul_comm z.im z.re, CRing.add_left_neg]

end Complex

/-! ## Section 3: Finite Sums natSum -/

section NatSum

def natSum {R : Type u} [CRing R] (f : Nat → R) : Nat → R
  | 0 => 0
  | k + 1 => natSum f k + f k

variable {R : Type u} [CRing R]

theorem natSum_zero (f : Nat → R) : natSum f 0 = 0 := rfl
theorem natSum_succ (f : Nat → R) (k : Nat) : natSum f (k + 1) = natSum f k + f k := rfl

theorem natSum_congr {f g : Nat → R} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natSum_succ, natSum_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem natSum_zero_fn (n : Nat) : natSum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum_succ, ih, CRing.zero_add]

theorem natSum_add (f g : Nat → R) (n : Nat) :
    natSum (fun j => f j + g j) n = natSum f n + natSum g n := by
  induction n with
  | zero => symm; exact CRing.zero_add 0
  | succ k ih => rw [natSum_succ, natSum_succ, natSum_succ, ih, CRing.add_four]

theorem natSum_neg (f : Nat → R) (n : Nat) :
    natSum (fun j => -f j) n = -(natSum f n) := by
  induction n with
  | zero => symm; exact CRing.neg_zero
  | succ k ih => rw [natSum_succ, natSum_succ, ih, CRing.neg_add]

theorem natSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    natSum (fun j => c * f j) n = c * natSum f n := by
  induction n with
  | zero => symm; exact CRing.mul_zero c
  | succ k ih => rw [natSum_succ, natSum_succ, ih, CRing.left_distrib]

theorem natSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    natSum (fun j => f j * c) n = natSum f n * c := by
  induction n with
  | zero => symm; exact CRing.zero_mul c
  | succ k ih => rw [natSum_succ, natSum_succ, ih, CRing.right_distrib]

theorem natSum_comm (f : Nat → Nat → R) (m n : Nat) :
    natSum (fun i => natSum (fun j => f i j) n) m =
    natSum (fun j => natSum (fun i => f i j) m) n := by
  induction m with
  | zero => symm; exact natSum_zero_fn n
  | succ k ih =>
    rw [natSum_succ, ih, ← natSum_add]
    apply natSum_congr
    intro j _
    rfl

theorem natSum_const (c : R) (n : Nat) : natSum (fun _ => c) n = CRing.natCast n * c := by
  induction n with
  | zero => symm; exact CRing.zero_mul c
  | succ k ih =>
    rw [natSum_succ, ih, CRing.natCast_succ, CRing.right_distrib, CRing.one_mul]

theorem natSum_delta {f : Nat → R} {n i : Nat} (hi : i < n)
    (h0 : ∀ j, j < n → j ≠ i → f j = 0) : natSum f n = f i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    rw [natSum_succ]
    by_cases hki : k = i
    · subst hki
      have hz : natSum f k = 0 := by
        rw [natSum_congr (g := fun _ => 0) (fun j hj => h0 j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj))]
        exact natSum_zero_fn k
      rw [hz, CRing.zero_add]
    · have hik : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (Ne.symm hki)
      rw [ih hik (fun j hj hne => h0 j (Nat.lt_succ_of_lt hj) hne),
          h0 k (Nat.lt_succ_self k) hki, CRing.add_zero]

theorem natSum_succ_shift (f : Nat → R) (n : Nat) :
    natSum f (n + 1) = f 0 + natSum (fun j => f (j + 1)) n := by
  induction n with
  | zero => rw [natSum_succ, natSum_zero, natSum_zero, CRing.zero_add, CRing.add_zero]
  | succ k ih => rw [natSum_succ, ih, natSum_succ, CRing.add_assoc]

theorem natSum_shift_one {f : Nat → R} {n : Nat} (hn : 0 < n) (hper : ∀ j, f (j % n) = f j) :
    natSum (fun j => f (j + 1)) n = natSum f n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    have h1 := natSum_succ_shift f m
    have h2 : natSum (fun j => f (j + 1)) (m + 1) = natSum (fun j => f (j + 1)) m + f (m + 1) := rfl
    rw [h2, h1]
    have hper0 : f (m + 1) = f 0 := by
      rw [← hper (m + 1), Nat.mod_self]
    rw [hper0, CRing.add_comm]

theorem natSum_shift {f : Nat → R} {n : Nat} (hn : 0 < n) (hper : ∀ j, f (j % n) = f j) (d : Nat) :
    natSum (fun j => f (j + d)) n = natSum f n := by
  induction d with
  | zero => exact natSum_congr (fun j _ => by simp)
  | succ k ih =>
    have h1 : natSum (fun j => f (j + (k + 1))) n = natSum (fun j => f ((j + 1) + k)) n :=
      natSum_congr (fun j _ => by rw [Nat.add_succ, Nat.succ_add])
    rw [h1]
    have hshift := natSum_shift_one (f := fun j => f (j + k)) hn (fun j => by
      rw [← hper ((j % n) + k), ← hper (j + k)]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
    rw [hshift, ih]

theorem natSum_geom (z : R) (n : Nat) :
    (z - 1) * natSum (fun j => CRing.pow z j) n = CRing.pow z n - 1 := by
  induction n with
  | zero =>
    rw [natSum_zero, CRing.mul_zero, CRing.pow_zero, CRing.sub_self]
  | succ k ih =>
    rw [natSum_succ, CRing.left_distrib, ih, CRing.pow_succ]
    rw [CRing.sub_mul, CRing.one_mul, CRing.mul_comm z (CRing.pow z k)]
    rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg]
    rw [CRing.add_assoc, ← CRing.add_assoc (-1), CRing.add_comm (-1) (CRing.pow z k * z),
        CRing.add_assoc (CRing.pow z k * z) (-1), CRing.add_comm (CRing.pow z k * z),
        ← CRing.add_assoc (CRing.pow z k), CRing.add_comm (-1),
        ← CRing.add_assoc (CRing.pow z k), CRing.add_right_neg, CRing.zero_add,
        CRing.add_comm]

theorem natSum_re {F : Type u} [CRing F] (f : Nat → Complex F) (n : Nat) :
    (natSum f n).re = natSum (fun j => (f j).re) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum_succ, natSum_succ, Complex.add_re, ih]

theorem natSum_im {F : Type u} [CRing F] (f : Nat → Complex F) (n : Nat) :
    (natSum f n).im = natSum (fun j => (f j).im) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum_succ, natSum_succ, Complex.add_im, ih]

theorem natSum_ofReal {F : Type u} [CRing F] (f : Nat → F) (n : Nat) :
    Complex.ofReal (natSum f n) = natSum (fun j => Complex.ofReal (f j)) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum_succ, natSum_succ, Complex.ofReal_add, ih]

end NatSum

/-! ## Section 4: The n-Cyclic Refined Neutrosophic Ring RN F n and Split-Cyclic Isomorphism -/

structure CyclicRing (F : Type u) (n : Nat) where
  b : Fin n → F

namespace CyclicRing

variable {F : Type u}

@[ext]
theorem ext {n : Nat} {x y : CyclicRing F n} (h : ∀ k : Fin n, x.b k = y.b k) : x = y := by
  cases x; cases y; congr; funext k; exact h k

def coeff [CRing F] {n : Nat} (x : CyclicRing F n) (i : Nat) : F :=
  if hi : i < n then x.b ⟨i, hi⟩ else 0

theorem coeff_mod [CRing F] {n : Nat} (hn : 0 < n) (x : CyclicRing F n) (i : Nat) :
    x.coeff (i % n) = x.b ⟨i % n, Nat.mod_lt i hn⟩ := by
  unfold coeff
  simp only [Nat.mod_lt i hn, dite_true]

def zero [CRing F] (n : Nat) : CyclicRing F n := ⟨fun _ => 0⟩

def one [CRing F] (n : Nat) : CyclicRing F n := ⟨fun k => if k.val = 0 then 1 else 0⟩

def add [CRing F] {n : Nat} (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨fun k => x.b k + y.b k⟩

def neg [CRing F] {n : Nat} (x : CyclicRing F n) : CyclicRing F n :=
  ⟨fun k => -x.b k⟩

def mul [CRing F] {n : Nat} (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨fun k => natSum (fun i => x.coeff i * y.coeff ((k.val + n - i % n) % n)) n⟩

theorem mul_b_double [CRing F] {n : Nat} (hn : 0 < n) (x y : CyclicRing F n) (k : Fin n) :
    (mul x y).b k =
    natSum (fun i => natSum (fun j => if (i + j) % n = k.val then x.coeff i * y.coeff j else 0) n) n := by
  have h1 : (mul x y).b k =
      natSum (fun i => x.coeff i * y.coeff ((k.val + n - i) % n)) n := by
    apply natSum_congr; intro i hi; rw [Nat.mod_eq_of_lt hi]
  rw [h1]
  apply natSum_congr; intro i hi
  have hlt : (k.val + n - i) % n < n := Nat.mod_lt _ hn
  symm
  have hdel := natSum_delta (f := fun j => if (i + j) % n = k.val then x.coeff i * y.coeff j else 0) hlt
    (fun j hj hne => by
      simp only [ite_eq_right_iff]
      intro heq; exfalso; apply hne
      have hklt : k.val < n := k.isLt
      have hmod : i + j = k.val ∨ i + j = k.val + n := by
        by_cases hltij : i + j < n
        · left; rw [Nat.mod_eq_of_lt hltij] at heq; exact heq
        · right
          have hsub : (i + j) % n = i + j - n := by
            have h2 : i + j = (i + j - n) + n := by omega
            have h3 : (i + j) % n = (i + j - n) % n := by
              conv => lhs; rw [h2]
              exact Nat.add_mod_right _ _
            rw [h3, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at heq; omega
      by_cases hik : i ≤ k.val
      · have hval : (k.val + n - i) % n = k.val - i := by
          have hsub : k.val + n - i = (k.val - i) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hval]; omega
      · have hval : (k.val + n - i) % n = k.val + n - i := Nat.mod_eq_of_lt (by omega)
        rw [hval]; omega)
  rw [hdel]
  have heq : (i + (k.val + n - i) % n) % n = k.val := by
    have hklt : k.val < n := k.isLt
    by_cases hik : i ≤ k.val
    · have : (k.val + n - i) % n = k.val - i := by
        have hsub : k.val + n - i = (k.val - i) + n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      have : i + (k.val - i) = k.val := by omega
      rw [this, Nat.mod_eq_of_lt hklt]
    · have : (k.val + n - i) % n = k.val + n - i := Nat.mod_eq_of_lt (by omega)
      rw [this]
      have : i + (k.val + n - i) = k.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
  simp only [heq, ite_true]

theorem mul_comm_aux [CRing F] {n : Nat} (hn : 0 < n) (x y : CyclicRing F n) (k : Fin n) :
    (mul x y).b k = (mul y x).b k := by
  rw [mul_b_double hn x y k, mul_b_double hn y x k, natSum_comm]
  apply natSum_congr; intro j _
  apply natSum_congr; intro i _
  rw [Nat.add_comm j i]
  by_cases h : (i + j) % n = k.val
  · simp only [h, ite_true]; exact CRing.mul_comm _ _
  · simp only [h, ite_false]

@[instance_reducible]
def instCRing [CRing F] {n : Nat} (hn : 0 < n) : CRing (CyclicRing F n) where
  zero := zero n
  one := one n
  add := add
  neg := neg
  mul := mul
  add_assoc a b c := by apply ext; intro k; exact CRing.add_assoc _ _ _
  zero_add a := by apply ext; intro k; exact CRing.zero_add _
  add_comm a b := by apply ext; intro k; exact CRing.add_comm _ _
  add_left_neg a := by apply ext; intro k; exact CRing.add_left_neg _
  mul_comm a b := by apply ext; intro k; exact mul_comm_aux hn a b k
  one_mul a := by
    apply ext; intro k
    change natSum (fun i => (one n).coeff i * a.coeff ((k.val + n - i % n) % n)) n = a.b k
    have hdel := natSum_delta (f := fun i => (one n).coeff i * a.coeff ((k.val + n - i % n) % n)) hn
      (fun j hj hne => by
        simp only [coeff, one, hj, dite_true, hne, ite_false]
        exact CRing.zero_mul _)
    rw [hdel]
    have h0 : (k.val + n - 0 % n) % n = k.val := by
      simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    simp only [coeff, one, hn, dite_true, ite_true, h0, k.isLt]
    exact CRing.one_mul _
  left_distrib a b c := by
    apply ext; intro k
    change natSum (fun i => a.coeff i * (add b c).coeff ((k.val + n - i % n) % n)) n =
      natSum (fun i => a.coeff i * b.coeff ((k.val + n - i % n) % n)) n +
      natSum (fun i => a.coeff i * c.coeff ((k.val + n - i % n) % n)) n
    rw [← natSum_add]
    apply natSum_congr; intro i _
    have hlt := Nat.mod_lt (k.val + n - i % n) hn
    simp only [coeff, add, hlt, dite_true]
    exact CRing.left_distrib _ _ _
  mul_assoc a b c := by
    apply ext; intro k
    change (mul (mul a b) c).b k = (mul a (mul b c)).b k
    rw [mul_b_double hn (mul a b) c k, mul_b_double hn a (mul b c) k]
    have hL :
        natSum (fun s => natSum (fun l =>
          if (s + l) % n = k.val then (mul a b).coeff s * c.coeff l else 0) n) n =
        natSum (fun i => natSum (fun j => natSum (fun l =>
          if (i + j + l) % n = k.val then a.coeff i * b.coeff j * c.coeff l else 0) n) n) n := by
      have step1 :
          natSum (fun s => natSum (fun l =>
            if (s + l) % n = k.val then (mul a b).coeff s * c.coeff l else 0) n) n =
          natSum (fun s => natSum (fun l => natSum (fun i => natSum (fun j =>
            if (s + l) % n = k.val then
              (if (i + j) % n = s then a.coeff i * b.coeff j * c.coeff l else 0)
            else 0) n) n) n) n := by
        apply natSum_congr; intro s hs
        apply natSum_congr; intro l _
        by_cases hsl : (s + l) % n = k.val
        · simp only [hsl, ite_true]
          have hcs : (mul a b).coeff s = (mul a b).b ⟨s, hs⟩ := by
            simp only [coeff, hs, dite_true]
          rw [hcs, mul_b_double hn a b ⟨s, hs⟩]
          rw [← natSum_mul_right]
          apply natSum_congr; intro i _
          rw [← natSum_mul_right]
          apply natSum_congr; intro j _
          by_cases hij : (i + j) % n = s
          · simp only [hij, ite_true]
          · simp only [hij, ite_false]; exact CRing.zero_mul _
        · simp only [hsl, ite_false]
          symm
          rw [natSum_congr (g := fun _ => 0) (fun i _ => natSum_zero_fn n)]
          exact natSum_zero_fn n
      rw [step1, natSum_comm]
      have swap2 :
          natSum (fun l => natSum (fun s => natSum (fun i => natSum (fun j =>
            if (s + l) % n = k.val then
              (if (i + j) % n = s then a.coeff i * b.coeff j * c.coeff l else 0)
            else 0) n) n) n) n =
          natSum (fun i => natSum (fun j => natSum (fun l => natSum (fun s =>
            if (s + l) % n = k.val then
              (if (i + j) % n = s then a.coeff i * b.coeff j * c.coeff l else 0)
            else 0) n) n) n) n := by
        have e1 : ∀ l,
            natSum (fun s => natSum (fun i => natSum (fun j =>
              if (s + l) % n = k.val then
                (if (i + j) % n = s then a.coeff i * b.coeff j * c.coeff l else 0)
              else 0) n) n) n =
            natSum (fun i => natSum (fun j => natSum (fun s =>
              if (s + l) % n = k.val then
                (if (i + j) % n = s then a.coeff i * b.coeff j * c.coeff l else 0)
              else 0) n) n) n := by
          intro l
          rw [natSum_comm]
          apply natSum_congr; intro i _
          exact natSum_comm _ n n
        rw [natSum_congr (fun l _ => e1 l), natSum_comm]
        apply natSum_congr; intro i _
        exact natSum_comm _ n n
      rw [swap2]
      apply natSum_congr; intro i _
      apply natSum_congr; intro j _
      apply natSum_congr; intro l _
      have hdel := natSum_delta
        (f := fun s => if (s + l) % n = k.val then
          (if (i + j) % n = s then a.coeff i * b.coeff j * c.coeff l else 0) else 0)
        (Nat.mod_lt (i + j) hn)
        (fun s _ hne => by
          by_cases hsl : (s + l) % n = k.val
          · simp only [hsl, ite_true, Ne.symm hne, ite_false]
          · simp only [hsl, ite_false])
      rw [hdel]
      have hmod : ((i + j) % n + l) % n = (i + j + l) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simp only [hmod, ite_true]
    have hR :
        natSum (fun i => natSum (fun t =>
          if (i + t) % n = k.val then a.coeff i * (mul b c).coeff t else 0) n) n =
        natSum (fun i => natSum (fun j => natSum (fun l =>
          if (i + j + l) % n = k.val then a.coeff i * (b.coeff j * c.coeff l) else 0) n) n) n := by
      apply natSum_congr; intro i _
      have step1 :
          natSum (fun t =>
            if (i + t) % n = k.val then a.coeff i * (mul b c).coeff t else 0) n =
          natSum (fun t => natSum (fun j => natSum (fun l =>
            if (i + t) % n = k.val then
              (if (j + l) % n = t then a.coeff i * (b.coeff j * c.coeff l) else 0)
            else 0) n) n) n := by
        apply natSum_congr; intro t ht
        by_cases hit : (i + t) % n = k.val
        · simp only [hit, ite_true]
          have hct : (mul b c).coeff t = (mul b c).b ⟨t, ht⟩ := by
            simp only [coeff, ht, dite_true]
          rw [hct, mul_b_double hn b c ⟨t, ht⟩]
          rw [← natSum_mul_left]
          apply natSum_congr; intro j _
          rw [← natSum_mul_left]
          apply natSum_congr; intro l _
          by_cases hjl : (j + l) % n = t
          · simp only [hjl, ite_true]
          · simp only [hjl, ite_false]; exact CRing.mul_zero _
        · simp only [hit, ite_false]
          symm
          rw [natSum_congr (g := fun _ => 0) (fun j _ => natSum_zero_fn n)]
          exact natSum_zero_fn n
      rw [step1, natSum_comm]
      apply natSum_congr; intro j _
      rw [natSum_comm]
      apply natSum_congr; intro l _
      have hdel := natSum_delta
        (f := fun t => if (i + t) % n = k.val then
          (if (j + l) % n = t then a.coeff i * (b.coeff j * c.coeff l) else 0) else 0)
        (Nat.mod_lt (j + l) hn)
        (fun t _ hne => by
          by_cases hit : (i + t) % n = k.val
          · simp only [hit, ite_true, Ne.symm hne, ite_false]
          · simp only [hit, ite_false])
      rw [hdel]
      have hmod : (i + (j + l) % n) % n = (i + j + l) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simp only [hmod, ite_true]
    rw [hL, hR]
    apply natSum_congr; intro i _
    apply natSum_congr; intro j _
    apply natSum_congr; intro l _
    by_cases h : (i + j + l) % n = k.val
    · simp only [h, ite_true]; exact CRing.mul_assoc _ _ _
    · simp only [h, ite_false]

end CyclicRing

/-- The n-cyclic refined neutrosophic ring F_n(I).
    Element (a0, a) represents a0 + a_n * I_n + sum_{k=1}^{n-1} a_k * I_k,
    where index 0 in Fin n corresponds to the cyclic identity I_n and
    index k (1 <= k <= n - 1) corresponds to I_k, so I_i * I_j = I_{(i+j) mod n}. -/
structure RN (F : Type u) (n : Nat) where
  a0 : F
  a : Fin n → F

namespace RN

variable {F : Type u}

@[ext]
theorem ext {n : Nat} {x y : RN F n} (h0 : x.a0 = y.a0) (ha : ∀ k : Fin n, x.a k = y.a k) :
    x = y := by
  cases x; cases y; simp only at h0 ha; subst h0; congr; funext k; exact ha k

def coeff [CRing F] {n : Nat} (x : RN F n) (i : Nat) : F :=
  if hi : i < n then x.a ⟨i, hi⟩ else 0

def zero [CRing F] (n : Nat) : RN F n := ⟨0, fun _ => 0⟩
def one [CRing F] (n : Nat) : RN F n := ⟨1, fun _ => 0⟩
def add [CRing F] {n : Nat} (x y : RN F n) : RN F n := ⟨x.a0 + y.a0, fun k => x.a k + y.a k⟩
def neg [CRing F] {n : Nat} (x : RN F n) : RN F n := ⟨-x.a0, fun k => -x.a k⟩
def sub [CRing F] {n : Nat} (x y : RN F n) : RN F n := ⟨x.a0 - y.a0, fun k => x.a k - y.a k⟩

def mul [CRing F] {n : Nat} (x y : RN F n) : RN F n :=
  ⟨x.a0 * y.a0, fun k =>
    x.a0 * y.a k + x.a k * y.a0 +
    natSum (fun i => x.coeff i * y.coeff ((k.val + n - i % n) % n)) n⟩

/-- Canonical Split-Cyclic map: F_n(I) -> F × F[C_n]. -/
def toSplitCyclic [CRing F] {n : Nat} (x : RN F n) : F × CyclicRing F n :=
  (x.a0, ⟨fun k => if k.val = 0 then x.a0 + x.a k else x.a k⟩)

/-- Canonical inverse Split-Cyclic map: F × F[C_n] -> F_n(I). -/
def ofSplitCyclic [CRing F] {n : Nat} (p : F × CyclicRing F n) : RN F n :=
  ⟨p.1, fun k => if k.val = 0 then p.2.b k - p.1 else p.2.b k⟩

theorem ofSplitCyclic_toSplitCyclic [CRing F] {n : Nat} (x : RN F n) :
    ofSplitCyclic (toSplitCyclic x) = x := by
  apply ext
  · rfl
  · intro k
    change (if k.val = 0 then (if k.val = 0 then x.a0 + x.a k else x.a k) - x.a0
            else (if k.val = 0 then x.a0 + x.a k else x.a k)) = x.a k
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]; rw [CRing.add_comm, CRing.add_sub_cancel]
    · simp only [hk, ite_false]

theorem toSplitCyclic_ofSplitCyclic [CRing F] {n : Nat} (p : F × CyclicRing F n) :
    toSplitCyclic (ofSplitCyclic p) = p := by
  rcases p with ⟨r, c⟩
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro k
    change (if k.val = 0 then r + (if k.val = 0 then c.b k - r else c.b k)
            else (if k.val = 0 then c.b k - r else c.b k)) = c.b k
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]; rw [CRing.add_comm, CRing.sub_add_cancel]
    · simp only [hk, ite_false]

theorem toSplitCyclic_inj [CRing F] {n : Nat} {x y : RN F n}
    (h : toSplitCyclic x = toSplitCyclic y) : x = y := by
  have := congrArg ofSplitCyclic h
  rwa [ofSplitCyclic_toSplitCyclic, ofSplitCyclic_toSplitCyclic] at this

theorem toSplitCyclic_zero [CRing F] (n : Nat) :
    toSplitCyclic (zero n : RN F n) = (0, CyclicRing.zero n) := by
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro k
    change (if k.val = 0 then (0 : F) + 0 else 0) = 0
    by_cases hk : k.val = 0
    · simp only [hk, ite_true, CRing.zero_add]
    · simp only [hk, ite_false]

theorem toSplitCyclic_one [CRing F] (n : Nat) :
    toSplitCyclic (one n : RN F n) = (1, CyclicRing.one n) := by
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro k
    change (if k.val = 0 then (1 : F) + 0 else 0) = (if k.val = 0 then 1 else 0)
    by_cases hk : k.val = 0
    · simp only [hk, ite_true, CRing.add_zero]
    · simp only [hk, ite_false]

theorem toSplitCyclic_add [CRing F] {n : Nat} (x y : RN F n) :
    toSplitCyclic (add x y) =
      ((toSplitCyclic x).1 + (toSplitCyclic y).1,
       CyclicRing.add (toSplitCyclic x).2 (toSplitCyclic y).2) := by
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro k
    change (if k.val = 0 then (x.a0 + y.a0) + (x.a k + y.a k) else x.a k + y.a k) =
      (if k.val = 0 then x.a0 + x.a k else x.a k) + (if k.val = 0 then y.a0 + y.a k else y.a k)
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]; exact CRing.add_four _ _ _ _
    · simp only [hk, ite_false]

theorem toSplitCyclic_neg [CRing F] {n : Nat} (x : RN F n) :
    toSplitCyclic (neg x) = (-(toSplitCyclic x).1, CyclicRing.neg (toSplitCyclic x).2) := by
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro k
    change (if k.val = 0 then (-x.a0) + (-x.a k) else -x.a k) =
      -(if k.val = 0 then x.a0 + x.a k else x.a k)
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]; exact (CRing.neg_add x.a0 (x.a k)).symm
    · simp only [hk, ite_false]

/-- Theorem 1 (Universal Split-Cyclic Isomorphism):
    For every commutative ring F and every n >= 1, toSplitCyclic preserves multiplication. -/
theorem toSplitCyclic_mul [CRing F] {n : Nat} (hn : 0 < n) (x y : RN F n) :
    toSplitCyclic (mul x y) =
      ((toSplitCyclic x).1 * (toSplitCyclic y).1,
       CyclicRing.mul (toSplitCyclic x).2 (toSplitCyclic y).2) := by
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro k
    let bx := (toSplitCyclic x).2
    let by_ := (toSplitCyclic y).2
    have hbx : ∀ i, i < n → bx.coeff i = (if i = 0 then x.a0 else 0) + x.coeff i := by
      intro i hi
      unfold bx toSplitCyclic CyclicRing.coeff coeff
      simp only [hi, dite_true]
      by_cases h0 : i = 0
      · simp only [h0, ite_true]
      · simp only [h0, ite_false]; exact (CRing.zero_add _).symm
    have hby : ∀ i, i < n → by_.coeff i = (if i = 0 then y.a0 else 0) + y.coeff i := by
      intro i hi
      unfold by_ toSplitCyclic CyclicRing.coeff coeff
      simp only [hi, dite_true]
      by_cases h0 : i = 0
      · simp only [h0, ite_true]
      · simp only [h0, ite_false]; exact (CRing.zero_add _).symm
    have hconv : (CyclicRing.mul bx by_).b k =
        (if k.val = 0 then x.a0 * y.a0 else 0) +
        (x.a0 * y.a k + x.a k * y.a0) +
        natSum (fun i => x.coeff i * y.coeff ((k.val + n - i % n) % n)) n := by
      change natSum (fun i => bx.coeff i * by_.coeff ((k.val + n - i % n) % n)) n = _
      have hexp :
          natSum (fun i => bx.coeff i * by_.coeff ((k.val + n - i % n) % n)) n =
          natSum (fun i =>
            ((if i = 0 then x.a0 else 0) * (if (k.val + n - i % n) % n = 0 then y.a0 else 0) +
             (if i = 0 then x.a0 else 0) * y.coeff ((k.val + n - i % n) % n)) +
            (x.coeff i * (if (k.val + n - i % n) % n = 0 then y.a0 else 0) +
             x.coeff i * y.coeff ((k.val + n - i % n) % n))) n := by
        apply natSum_congr; intro i hi
        have hj := Nat.mod_lt (k.val + n - i % n) hn
        rw [hbx i hi, hby _ hj, CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
      rw [hexp, natSum_add, natSum_add, natSum_add]
      have ht1 :
          natSum (fun i => (if i = 0 then x.a0 else 0) * (if (k.val + n - i % n) % n = 0 then y.a0 else 0)) n =
          (if k.val = 0 then x.a0 * y.a0 else 0) := by
        rw [natSum_delta hn (fun j _ hne => by simp only [hne, ite_false]; exact CRing.zero_mul _)]
        have hk0 : (k.val + n - 0 % n) % n = k.val := by
          simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        simp only [ite_true, hk0]
        by_cases hk : k.val = 0
        · simp only [hk, ite_true]
        · simp only [hk, ite_false]; exact CRing.mul_zero _
      have ht2 :
          natSum (fun i => (if i = 0 then x.a0 else 0) * y.coeff ((k.val + n - i % n) % n)) n =
          x.a0 * y.a k := by
        rw [natSum_delta hn (fun j _ hne => by simp only [hne, ite_false]; exact CRing.zero_mul _)]
        have hk0 : (k.val + n - 0 % n) % n = k.val := by
          simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        simp only [ite_true, hk0, coeff, k.isLt, dite_true]
      have ht3 :
          natSum (fun i => x.coeff i * (if (k.val + n - i % n) % n = 0 then y.a0 else 0)) n =
          x.a k * y.a0 := by
        rw [natSum_delta k.isLt (fun j hj hne => by
          have hnz : (k.val + n - j % n) % n ≠ 0 := by
            rw [Nat.mod_eq_of_lt hj]
            have hklt : k.val < n := k.isLt
            intro h0
            apply hne
            by_cases hjk : j ≤ k.val
            · have : (k.val + n - j) % n = k.val - j := by
                have hsub : k.val + n - j = (k.val - j) + n := by omega
                rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [this] at h0; omega
            · have : (k.val + n - j) % n = k.val + n - j := Nat.mod_eq_of_lt (by omega)
              rw [this] at h0; omega
          simp only [hnz, ite_false]; exact CRing.mul_zero _)]
        have hkself : (k.val + n - k.val % n) % n = 0 := by
          rw [Nat.mod_eq_of_lt k.isLt]
          have : k.val + n - k.val = n := by omega
          rw [this, Nat.mod_self]
        simp only [hkself, ite_true, coeff, k.isLt, dite_true]
      rw [ht1, ht2, ht3]
      rw [CRing.add_assoc (if k.val = 0 then x.a0 * y.a0 else 0),
          ← CRing.add_assoc (x.a0 * y.a k),
          ← CRing.add_assoc (if k.val = 0 then x.a0 * y.a0 else 0)]
    rw [hconv]
    change (if k.val = 0 then x.a0 * y.a0 + (x.a0 * y.a k + x.a k * y.a0 +
        natSum (fun i => x.coeff i * y.coeff ((k.val + n - i % n) % n)) n)
      else x.a0 * y.a k + x.a k * y.a0 +
        natSum (fun i => x.coeff i * y.coeff ((k.val + n - i % n) % n)) n) = _
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]; exact (CRing.add_assoc (R := F) _ _ _).symm
    · simp only [hk, ite_false]; rw [CRing.zero_add]

@[instance_reducible]
def instCRing [CRing F] {n : Nat} (hn : 0 < n) : CRing (RN F n) :=
  letI : CRing (CyclicRing F n) := CyclicRing.instCRing (F := F) hn
  { zero := zero n
    one := one n
    add := add
    neg := neg
    mul := mul
    add_assoc := fun a b c => by
      apply toSplitCyclic_inj
      change toSplitCyclic (add (add a b) c) = toSplitCyclic (add a (add b c))
      rw [toSplitCyclic_add, toSplitCyclic_add, toSplitCyclic_add, toSplitCyclic_add]
      exact Prod.ext (CRing.add_assoc _ _ _) (CRing.add_assoc (R := CyclicRing F n) _ _ _)
    zero_add := fun a => by
      apply toSplitCyclic_inj
      change toSplitCyclic (add (zero n) a) = toSplitCyclic a
      rw [toSplitCyclic_add, toSplitCyclic_zero]
      exact Prod.ext (CRing.zero_add _) (CRing.zero_add (R := CyclicRing F n) _)
    add_comm := fun a b => by
      apply toSplitCyclic_inj
      change toSplitCyclic (add a b) = toSplitCyclic (add b a)
      rw [toSplitCyclic_add, toSplitCyclic_add]
      exact Prod.ext (CRing.add_comm _ _) (CRing.add_comm (R := CyclicRing F n) _ _)
    add_left_neg := fun a => by
      apply toSplitCyclic_inj
      change toSplitCyclic (add (neg a) a) = toSplitCyclic (zero n)
      rw [toSplitCyclic_add, toSplitCyclic_neg, toSplitCyclic_zero]
      exact Prod.ext (CRing.add_left_neg _) (CRing.add_left_neg (R := CyclicRing F n) _)
    mul_assoc := fun a b c => by
      apply toSplitCyclic_inj
      change toSplitCyclic (mul (mul a b) c) = toSplitCyclic (mul a (mul b c))
      rw [toSplitCyclic_mul hn, toSplitCyclic_mul hn, toSplitCyclic_mul hn, toSplitCyclic_mul hn]
      exact Prod.ext (CRing.mul_assoc _ _ _) (CRing.mul_assoc (R := CyclicRing F n) _ _ _)
    one_mul := fun a => by
      apply toSplitCyclic_inj
      change toSplitCyclic (mul (one n) a) = toSplitCyclic a
      rw [toSplitCyclic_mul hn, toSplitCyclic_one]
      exact Prod.ext (CRing.one_mul _) (CRing.one_mul (R := CyclicRing F n) _)
    mul_comm := fun a b => by
      apply toSplitCyclic_inj
      change toSplitCyclic (mul a b) = toSplitCyclic (mul b a)
      rw [toSplitCyclic_mul hn, toSplitCyclic_mul hn]
      exact Prod.ext (CRing.mul_comm _ _) (CRing.mul_comm (R := CyclicRing F n) _ _)
    left_distrib := fun a b c => by
      apply toSplitCyclic_inj
      change toSplitCyclic (mul a (add b c)) = toSplitCyclic (add (mul a b) (mul a c))
      rw [toSplitCyclic_mul hn, toSplitCyclic_add, toSplitCyclic_add,
          toSplitCyclic_mul hn, toSplitCyclic_mul hn]
      exact Prod.ext (CRing.left_distrib _ _ _) (CRing.left_distrib (R := CyclicRing F n) _ _ _) }

end RN

/-! ## Section 5: Real Cyclotomic Data and Complete Real Spectral Isomorphism -/

/-- Primitive n-th root of unity on the unit circle of F[i].
    For F = R, this is instantiated by c = cos(2*pi/n), s = sin(2*pi/n). -/
structure RealCyclotomicData (F : Type u) [OrderedField F] (n : Nat) where
  hn : 0 < n
  c : F
  s : F
  unit : c * c + s * s = 1
  pow_n : CRing.pow (Complex.mk c s) n = 1
  primitive : ∀ k : Nat, 0 < k → k < n → CRing.pow (Complex.mk c s) k ≠ 1

namespace RealCyclotomicData

variable {F : Type u} [OrderedField F] {n : Nat}

def ζ (d : RealCyclotomicData F n) : Complex F := ⟨d.c, d.s⟩

theorem ζ_pow_n (d : RealCyclotomicData F n) : CRing.pow d.ζ n = 1 := d.pow_n

theorem ζ_mul_conj (d : RealCyclotomicData F n) : d.ζ * Complex.conj d.ζ = 1 := by
  rw [Complex.mul_conj]
  change Complex.ofReal (d.c * d.c + d.s * d.s) = 1
  rw [d.unit]; rfl

theorem ζ_pow_mul_conj (d : RealCyclotomicData F n) (k : Nat) :
    CRing.pow d.ζ k * Complex.conj (CRing.pow d.ζ k) = 1 := by
  rw [Complex.conj_pow, ← CRing.mul_pow, d.ζ_mul_conj, CRing.one_pow]

theorem ζ_pow_ne_zero (d : RealCyclotomicData F n) (k : Nat) : CRing.pow d.ζ k ≠ 0 := by
  intro h
  have h1 := d.ζ_pow_mul_conj k
  rw [h, CRing.zero_mul] at h1
  exact CField.one_ne_zero h1.symm

theorem ζ_pow_mod (d : RealCyclotomicData F n) (k : Nat) :
    CRing.pow d.ζ (k % n) = CRing.pow d.ζ k := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv => rhs; rw [hdiv]
  rw [CRing.pow_add, CRing.pow_mul, d.ζ_pow_n, CRing.one_pow, CRing.one_mul]

theorem ζ_conj_pow (d : RealCyclotomicData F n) (k : Nat) :
    Complex.conj (CRing.pow d.ζ k) = CRing.pow d.ζ ((n - k % n) % n) := by
  apply CField.mul_left_cancel (d.ζ_pow_ne_zero (k % n))
  rw [d.ζ_pow_mod k, d.ζ_pow_mul_conj k, ← d.ζ_pow_mod k, ← CRing.pow_add]
  rw [← d.ζ_pow_mod]
  have hlt : k % n < n := Nat.mod_lt k d.hn
  have hmod : (k % n + (n - k % n) % n) % n = 0 := by
    have h1 : (k % n + (n - k % n) % n) % n = (k % n + (n - k % n)) % n := by
      rw [Nat.add_mod (k % n) ((n - k % n) % n), Nat.mod_mod (n - k % n), ← Nat.add_mod (k % n) (n - k % n)]
    have hsum : k % n + (n - k % n) = n := by omega
    rw [h1, hsum, Nat.mod_self]
  rw [hmod, CRing.pow_zero]

theorem ζ_orthog (d : RealCyclotomicData F n) {m : Nat} (hm : m < n) :
    natSum (fun j => CRing.pow (CRing.pow d.ζ m) j) n =
      if m = 0 then CRing.natCast n else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [ite_true, CRing.pow_zero]
    have h1 : natSum (fun j => CRing.pow (1 : Complex F) j) n = natSum (fun _ => (1 : Complex F)) n :=
      natSum_congr (fun j _ => CRing.one_pow j)
    rw [h1, natSum_const, CRing.mul_one]
  · simp only [hm0, ite_false]
    have hne1 : CRing.pow d.ζ m ≠ 1 := d.primitive m (Nat.pos_of_ne_zero hm0) hm
    have hsubne : CRing.pow d.ζ m - 1 ≠ 0 := by
      intro h0; exact hne1 (CRing.sub_eq_zero.mp h0)
    have hgeom := natSum_geom (CRing.pow d.ζ m) n
    have hpown : CRing.pow (CRing.pow d.ζ m) n = 1 := by
      rw [← CRing.pow_mul, Nat.mul_comm, CRing.pow_mul, d.ζ_pow_n, CRing.one_pow]
    rw [hpown, CRing.sub_self] at hgeom
    rcases CField.mul_eq_zero hgeom with h1 | h2
    · exact absurd h1 hsubne
    · exact h2

theorem ζ_half_eq_neg_one (d : RealCyclotomicData F n) (heven : n % 2 = 0) :
    CRing.pow d.ζ (n / 2) = -1 := by
  have hm_pos : 0 < n / 2 := by have := d.hn; omega
  have hm_lt : n / 2 < n := by have := d.hn; omega
  have hne1 : CRing.pow d.ζ (n / 2) ≠ 1 := d.primitive (n / 2) hm_pos hm_lt
  have hsq : CRing.pow d.ζ (n / 2) * CRing.pow d.ζ (n / 2) = 1 := by
    rw [← CRing.pow_add]
    have h2 : n / 2 + n / 2 = n := by omega
    rw [h2, d.ζ_pow_n]
  have hfac : (CRing.pow d.ζ (n / 2) - 1) * (CRing.pow d.ζ (n / 2) + 1) = 0 := by
    rw [CRing.sub_mul, CRing.left_distrib, CRing.mul_one, CRing.one_mul, hsq]
    rw [CRing.sub_eq_add_neg, CRing.neg_add, CRing.add_comm (1 : Complex F) (CRing.pow d.ζ (n / 2)),
        CRing.add_four, CRing.add_right_neg, CRing.add_right_neg, CRing.zero_add]
  rcases CField.mul_eq_zero hfac with h1 | h2
  · exact absurd (CRing.sub_eq_zero.mp h1) hne1
  · exact CRing.neg_unique (by rwa [CRing.add_comm] at h2)

theorem ζ_half_pow (d : RealCyclotomicData F n) (heven : n % 2 = 0) (j : Nat) :
    CRing.pow d.ζ ((n / 2) * j) = if j % 2 = 0 then 1 else -1 := by
  induction j with
  | zero => simp [CRing.pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, CRing.pow_add, ih, d.ζ_half_eq_neg_one heven]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, ite_true, hk1, ite_false, CRing.one_mul]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ite_false, hk1, ite_true]
      rw [CRing.neg_mul_neg, CRing.one_mul]

/-- Concrete instance for n = 1 over any ordered field F: zeta = 1. -/
def data1 : RealCyclotomicData F 1 where
  hn := Nat.zero_lt_one
  c := 1
  s := 0
  unit := by rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  pow_n := CRing.pow_one _
  primitive := fun k hk1 hk2 => by omega

/-- Concrete instance for n = 2 over any ordered field F: zeta = -1. -/
def data2 : RealCyclotomicData F 2 where
  hn := by omega
  c := -1
  s := 0
  unit := by rw [CRing.neg_mul_neg, CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  pow_n := by
    rw [CRing.pow_two]
    apply Complex.ext
    · change (-1) * (-1) - 0 * 0 = 1
      rw [CRing.neg_mul_neg, CRing.one_mul, CRing.zero_mul, CRing.sub_eq_add_neg,
          CRing.neg_zero, CRing.add_zero]
    · change (-1) * 0 + 0 * (-1) = 0
      rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add]
  primitive := fun k hk1 hk2 => by
    have hk : k = 1 := by omega
    subst hk
    rw [CRing.pow_one]
    intro h
    have hre : (-1 : F) = 1 := congrArg Complex.re h
    have h2 : (1 : F) + 1 = 0 := by
      have := congrArg (1 + ·) hre
      rw [CRing.add_right_neg] at this
      exact this.symm
    exact OrderedField.two_ne_zero h2

/-- Concrete instance for n = 4 over any ordered field F: zeta = i = (0, 1). -/
def data4 : RealCyclotomicData F 4 where
  hn := by omega
  c := 0
  s := 1
  unit := by rw [CRing.zero_mul, CRing.one_mul, CRing.zero_add]
  pow_n := by
    have h2 : CRing.pow (Complex.mk (0 : F) 1) 2 = -1 := by
      rw [CRing.pow_two]; exact Complex.I_mul_I
    have h4 : CRing.pow (Complex.mk (0 : F) 1) 4 =
        CRing.pow (Complex.mk (0 : F) 1) 2 * CRing.pow (Complex.mk (0 : F) 1) 2 :=
      CRing.pow_add _ 2 2
    rw [h4, h2, CRing.neg_mul_neg, CRing.one_mul]
  primitive := fun k hk1 hk2 => by
    have h2 : CRing.pow (Complex.mk (0 : F) 1) 2 = -1 := by
      rw [CRing.pow_two]; exact Complex.I_mul_I
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [CRing.pow_one]
      intro h; exact CField.one_ne_zero (congrArg Complex.re h).symm
    · rw [h2]
      intro h
      have hre : (-1 : F) = 1 := congrArg Complex.re h
      have hsum : (1 : F) + 1 = 0 := by
        have := congrArg (1 + ·) hre; rw [CRing.add_right_neg] at this; exact this.symm
      exact OrderedField.two_ne_zero hsum
    · have h3 : CRing.pow (Complex.mk (0 : F) 1) 3 =
          CRing.pow (Complex.mk (0 : F) 1) 2 * Complex.mk (0 : F) 1 := rfl
      rw [h3, h2, CRing.neg_mul, CRing.one_mul]
      intro h
      have hre : (-(0 : F)) = 1 := congrArg Complex.re h
      rw [CRing.neg_zero] at hre
      exact CField.one_ne_zero hre.symm

end RealCyclotomicData

/-- Number of complex spectral factors in R_n(I): floor((n - 1) / 2). -/
def complexSlots (n : Nat) : Nat := (n - 1) / 2

/-- Number of real spectral factors in R_n(I): 2 if n is odd, 3 if n is even. -/
def realSlots (n : Nat) : Nat := if n % 2 = 0 then 3 else 2

theorem spectral_dim_eq {n : Nat} (hn : 0 < n) :
    realSlots n + 2 * complexSlots n = n + 1 := by
  unfold realSlots complexSlots
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]; omega

/-- The real spectral algebra F^{r(n)} × (F[i])^{c(n)} isomorphic to F_n(I). -/
structure RealSpectrum (F : Type u) (n : Nat) where
  rFree : F
  rPlus : F
  rMinus : (n % 2 = 0) → F
  z : Fin (complexSlots n) → Complex F

namespace RealSpectrum

variable {F : Type u}

@[ext]
theorem ext {n : Nat} {x y : RealSpectrum F n}
    (hf : x.rFree = y.rFree)
    (hp : x.rPlus = y.rPlus)
    (hm : ∀ h : n % 2 = 0, x.rMinus h = y.rMinus h)
    (hz : ∀ k : Fin (complexSlots n), x.z k = y.z k) : x = y := by
  cases x; cases y; simp only at hf hp hm hz
  subst hf; subst hp
  congr
  · funext h; exact hm h
  · funext k; exact hz k

instance [CRing F] {n : Nat} : Zero (RealSpectrum F n) :=
  ⟨⟨0, 0, fun _ => 0, fun _ => 0⟩⟩
instance [CRing F] {n : Nat} : One (RealSpectrum F n) :=
  ⟨⟨1, 1, fun _ => 1, fun _ => 1⟩⟩
instance [CRing F] {n : Nat} : Add (RealSpectrum F n) :=
  ⟨fun x y => ⟨x.rFree + y.rFree, x.rPlus + y.rPlus,
    fun h => x.rMinus h + y.rMinus h, fun k => x.z k + y.z k⟩⟩
instance [CRing F] {n : Nat} : Neg (RealSpectrum F n) :=
  ⟨fun x => ⟨-x.rFree, -x.rPlus, fun h => -x.rMinus h, fun k => -x.z k⟩⟩
instance [CRing F] {n : Nat} : Mul (RealSpectrum F n) :=
  ⟨fun x y => ⟨x.rFree * y.rFree, x.rPlus * y.rPlus,
    fun h => x.rMinus h * y.rMinus h, fun k => x.z k * y.z k⟩⟩

instance [CRing F] {n : Nat} : CRing (RealSpectrum F n) where
  add_assoc a b c := by
    apply ext
    · exact CRing.add_assoc _ _ _
    · exact CRing.add_assoc _ _ _
    · intro _; exact CRing.add_assoc _ _ _
    · intro _; exact CRing.add_assoc _ _ _
  zero_add a := by
    apply ext
    · exact CRing.zero_add _
    · exact CRing.zero_add _
    · intro _; exact CRing.zero_add _
    · intro _; exact CRing.zero_add _
  add_comm a b := by
    apply ext
    · exact CRing.add_comm _ _
    · exact CRing.add_comm _ _
    · intro _; exact CRing.add_comm _ _
    · intro _; exact CRing.add_comm _ _
  add_left_neg a := by
    apply ext
    · exact CRing.add_left_neg _
    · exact CRing.add_left_neg _
    · intro _; exact CRing.add_left_neg _
    · intro _; exact CRing.add_left_neg _
  mul_assoc a b c := by
    apply ext
    · exact CRing.mul_assoc _ _ _
    · exact CRing.mul_assoc _ _ _
    · intro _; exact CRing.mul_assoc _ _ _
    · intro _; exact CRing.mul_assoc _ _ _
  one_mul a := by
    apply ext
    · exact CRing.one_mul _
    · exact CRing.one_mul _
    · intro _; exact CRing.one_mul _
    · intro _; exact CRing.one_mul _
  mul_comm a b := by
    apply ext
    · exact CRing.mul_comm _ _
    · exact CRing.mul_comm _ _
    · intro _; exact CRing.mul_comm _ _
    · intro _; exact CRing.mul_comm _ _
  left_distrib a b c := by
    apply ext
    · exact CRing.left_distrib _ _ _
    · exact CRing.left_distrib _ _ _
    · intro _; exact CRing.left_distrib _ _ _
    · intro _; exact CRing.left_distrib _ _ _

end RealSpectrum

section RealDFT

variable {F : Type u} [OrderedField F] {n : Nat}

/-- Evaluation of a cyclic ring element at the k-th character zeta^k. -/
def dftEval (d : RealCyclotomicData F n) (c : CyclicRing F n) (k : Nat) : Complex F :=
  natSum (fun j => Complex.ofReal (c.coeff j) * CRing.pow d.ζ (k * j)) n

theorem dftEval_zero (d : RealCyclotomicData F n) (k : Nat) :
    dftEval d (CyclicRing.zero n) k = 0 := by
  unfold dftEval
  rw [natSum_congr (g := fun _ => (0 : Complex F)) (fun j hj => by
    simp only [CyclicRing.coeff, CyclicRing.zero, hj, dite_true, Complex.ofReal_zero]
    exact CRing.zero_mul _)]
  exact natSum_zero_fn n

theorem dftEval_one (d : RealCyclotomicData F n) (k : Nat) :
    dftEval d (CyclicRing.one n) k = 1 := by
  unfold dftEval
  rw [natSum_delta d.hn (fun j hj hne => by
    simp only [CyclicRing.coeff, CyclicRing.one, hj, dite_true, hne, ite_false, Complex.ofReal_zero]
    exact CRing.zero_mul _)]
  simp only [CyclicRing.coeff, CyclicRing.one, d.hn, dite_true, ite_true, Complex.ofReal_one,
    Nat.mul_zero, CRing.pow_zero]
  exact CRing.one_mul 1

theorem dftEval_add (d : RealCyclotomicData F n) (c1 c2 : CyclicRing F n) (k : Nat) :
    dftEval d (CyclicRing.add c1 c2) k = dftEval d c1 k + dftEval d c2 k := by
  unfold dftEval
  rw [← natSum_add]
  apply natSum_congr; intro j hj
  simp only [CyclicRing.coeff, CyclicRing.add, hj, dite_true, Complex.ofReal_add]
  exact CRing.right_distrib _ _ _

theorem dftEval_neg (d : RealCyclotomicData F n) (c : CyclicRing F n) (k : Nat) :
    dftEval d (CyclicRing.neg c) k = -(dftEval d c k) := by
  unfold dftEval
  rw [← natSum_neg]
  apply natSum_congr; intro j hj
  simp only [CyclicRing.coeff, CyclicRing.neg, hj, dite_true, Complex.ofReal_neg]
  exact CRing.neg_mul _ _

theorem dftEval_mul (d : RealCyclotomicData F n) (c1 c2 : CyclicRing F n) (k : Nat) :
    dftEval d (CyclicRing.mul c1 c2) k = dftEval d c1 k * dftEval d c2 k := by
  unfold dftEval
  have hL :
      natSum (fun s => Complex.ofReal ((CyclicRing.mul c1 c2).coeff s) * CRing.pow d.ζ (k * s)) n =
      natSum (fun s => natSum (fun i => natSum (fun j =>
        if (i + j) % n = s then
          (Complex.ofReal (c1.coeff i) * CRing.pow d.ζ (k * i)) *
          (Complex.ofReal (c2.coeff j) * CRing.pow d.ζ (k * j))
        else 0) n) n) n := by
    apply natSum_congr; intro s hs
    have hcs : (CyclicRing.mul c1 c2).coeff s = (CyclicRing.mul c1 c2).b ⟨s, hs⟩ := by
      simp only [CyclicRing.coeff, hs, dite_true]
    rw [hcs, CyclicRing.mul_b_double d.hn c1 c2 ⟨s, hs⟩, natSum_ofReal, ← natSum_mul_right]
    apply natSum_congr; intro i _
    rw [natSum_ofReal, ← natSum_mul_right]
    apply natSum_congr; intro j _
    by_cases hij : (i + j) % n = s
    · simp only [hij, ite_true, Complex.ofReal_mul]
      have hpow : CRing.pow d.ζ (k * s) = CRing.pow d.ζ (k * i) * CRing.pow d.ζ (k * j) := by
        rw [← CRing.pow_add, ← Nat.mul_add, ← d.ζ_pow_mod (k * (i + j)), ← d.ζ_pow_mod (k * s)]
        congr 1
        rw [Nat.mul_mod k (i + j), hij, Nat.mul_mod k s, Nat.mod_eq_of_lt hs]
      rw [hpow]
      rw [CRing.mul_assoc, CRing.mul_assoc]
      congr 1
      rw [← CRing.mul_assoc (Complex.ofReal (c2.coeff j)),
          CRing.mul_comm (Complex.ofReal (c2.coeff j)) (CRing.pow d.ζ (k * i)),
          CRing.mul_assoc]
    · simp only [hij, ite_false, Complex.ofReal_zero]
      exact CRing.zero_mul _
  rw [hL, natSum_comm]
  have hswap :
      natSum (fun i => natSum (fun s => natSum (fun j =>
        if (i + j) % n = s then
          (Complex.ofReal (c1.coeff i) * CRing.pow d.ζ (k * i)) *
          (Complex.ofReal (c2.coeff j) * CRing.pow d.ζ (k * j))
        else 0) n) n) n =
      natSum (fun i => natSum (fun j => natSum (fun s =>
        if (i + j) % n = s then
          (Complex.ofReal (c1.coeff i) * CRing.pow d.ζ (k * i)) *
          (Complex.ofReal (c2.coeff j) * CRing.pow d.ζ (k * j))
        else 0) n) n) n := by
    apply natSum_congr; intro i _
    exact natSum_comm _ n n
  rw [hswap]
  have hR :
      natSum (fun i => Complex.ofReal (c1.coeff i) * CRing.pow d.ζ (k * i)) n *
      natSum (fun j => Complex.ofReal (c2.coeff j) * CRing.pow d.ζ (k * j)) n =
      natSum (fun i => natSum (fun j =>
        (Complex.ofReal (c1.coeff i) * CRing.pow d.ζ (k * i)) *
        (Complex.ofReal (c2.coeff j) * CRing.pow d.ζ (k * j))) n) n := by
    rw [← natSum_mul_right]
    apply natSum_congr; intro i _
    rw [← natSum_mul_left]
  rw [hR]
  apply natSum_congr; intro i _
  apply natSum_congr; intro j _
  have hdel := natSum_delta
    (f := fun s => if (i + j) % n = s then
      (Complex.ofReal (c1.coeff i) * CRing.pow d.ζ (k * i)) *
      (Complex.ofReal (c2.coeff j) * CRing.pow d.ζ (k * j)) else 0)
    (Nat.mod_lt (i + j) d.hn)
    (fun s _ hne => by simp only [Ne.symm hne, ite_false])
  rw [hdel]
  simp only [ite_true]

/-- Modular additive inverse uniqueness: if (a + b) % n = 0 then (n - a % n) % n = b % n. -/
private theorem mod_neg_eq {n a b : Nat} (hn : 0 < n) (h : (a + b) % n = 0) :
    (n - a % n) % n = b % n := by
  have ha : a % n < n := Nat.mod_lt a hn
  have hb : b % n < n := Nat.mod_lt b hn
  rw [Nat.add_mod] at h
  by_cases ha0 : a % n = 0
  · rw [ha0, Nat.sub_zero, Nat.mod_self]
    rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt hb] at h
    exact h.symm
  · have hlt : n - a % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases hsum : a % n + b % n < n
    · rw [Nat.mod_eq_of_lt hsum] at h; omega
    · have hsub : (a % n + b % n) % n = a % n + b % n - n := by
        have he : a % n + b % n = (a % n + b % n - n) + n := by omega
        have h1 : (a % n + b % n) % n = (a % n + b % n - n) % n := by
          conv => lhs; rw [he]
          exact Nat.add_mod_right _ _
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega

theorem dftEval_conj (d : RealCyclotomicData F n) (c : CyclicRing F n) (k : Nat) :
    Complex.conj (dftEval d c k) = dftEval d c ((n - k % n) % n) := by
  unfold dftEval
  have hconjSum : ∀ (f : Nat → Complex F) (m : Nat),
      Complex.conj (natSum f m) = natSum (fun j => Complex.conj (f j)) m := by
    intro f m
    induction m with
    | zero => exact Complex.conj_zero
    | succ m ih => rw [natSum_succ, natSum_succ, Complex.conj_add, ih]
  rw [hconjSum]
  apply natSum_congr; intro j _
  rw [Complex.conj_mul, Complex.conj_ofReal, d.ζ_conj_pow]
  congr 1
  rw [← d.ζ_pow_mod, ← d.ζ_pow_mod ((n - k % n) % n * j)]
  congr 1
  rw [Nat.mod_mod]
  apply mod_neg_eq d.hn
  rw [← Nat.add_mul, Nat.mul_mod]
  have hz : (k + (n - k % n) % n) % n = 0 := by
    have hk : k % n < n := Nat.mod_lt k d.hn
    have h1 : (k + (n - k % n) % n) % n = (k % n + (n - k % n)) % n := by
      rw [Nat.add_mod k ((n - k % n) % n), Nat.mod_mod, Nat.add_mod (k % n) (n - k % n), Nat.mod_mod]
    have hs : k % n + (n - k % n) = n := by omega
    rw [h1, hs, Nat.mod_self]
  rw [hz, Nat.zero_mul, Nat.zero_mod]

theorem dftEval_zero_k (d : RealCyclotomicData F n) (c : CyclicRing F n) :
    dftEval d c 0 = Complex.ofReal (natSum (fun j => c.coeff j) n) := by
  unfold dftEval
  rw [natSum_ofReal]
  apply natSum_congr; intro j _
  rw [Nat.zero_mul, CRing.pow_zero, CRing.mul_one]

theorem dftEval_half_k (d : RealCyclotomicData F n) (heven : n % 2 = 0) (c : CyclicRing F n) :
    dftEval d c (n / 2) =
      Complex.ofReal (natSum (fun j => if j % 2 = 0 then c.coeff j else -c.coeff j) n) := by
  unfold dftEval
  rw [natSum_ofReal]
  apply natSum_congr; intro j _
  rw [d.ζ_half_pow heven j]
  by_cases hj : j % 2 = 0
  · simp only [hj, ite_true]; exact CRing.mul_one _
  · simp only [hj, ite_false, Complex.ofReal_neg]; rw [CRing.mul_neg, CRing.mul_one]

/-- Forward Real Spectral (DFT) map: F_n(I) -> F^{r(n)} × (F[i])^{c(n)}. -/
def toRealSpectrum (d : RealCyclotomicData F n) (x : RN F n) : RealSpectrum F n :=
  let c := (RN.toSplitCyclic x).2
  { rFree := x.a0
    rPlus := natSum (fun j => c.coeff j) n
    rMinus := fun _ => natSum (fun j => if j % 2 = 0 then c.coeff j else -c.coeff j) n
    z := fun k => dftEval d c (k.val + 1) }

/-- Full length-n Hermitian-symmetric complex DFT vector reconstructed from a RealSpectrum. -/
def fullDFT (S : RealSpectrum F n) (k : Nat) : Complex F :=
  if hk0 : k = 0 then Complex.ofReal S.rPlus
  else if hk1 : k ≤ complexSlots n then S.z ⟨k - 1, by unfold complexSlots at hk1 ⊢; omega⟩
  else if hev : n % 2 = 0 ∧ 2 * k = n then Complex.ofReal (S.rMinus hev.1)
  else if hk2 : k < n then
    Complex.conj (S.z ⟨n - k - 1, by unfold complexSlots at hk1 ⊢; omega⟩)
  else 0

theorem fullDFT_toRealSpectrum (d : RealCyclotomicData F n) (x : RN F n) {k : Nat} (hk : k < n) :
    fullDFT (toRealSpectrum d x) k = dftEval d (RN.toSplitCyclic x).2 k := by
  unfold fullDFT toRealSpectrum
  by_cases hk0 : k = 0
  · subst hk0; simp only [dite_true]; exact (dftEval_zero_k d _).symm
  · simp only [hk0, dite_false]
    by_cases hk1 : k ≤ complexSlots n
    · simp only [hk1, dite_true]
      have hsucc : k - 1 + 1 = k := by omega
      rw [hsucc]
    · simp only [hk1, dite_false]
      by_cases hev : n % 2 = 0 ∧ 2 * k = n
      · simp only [hev]
        have hkeq : k = n / 2 := by omega
        rw [hkeq]
        exact (dftEval_half_k d hev.1 _).symm
      · simp only [hev, dite_false, hk, dite_true]
        rw [dftEval_conj]
        have hidx : (n - (n - k - 1 + 1) % n) % n = k := by
          have h1 : n - k - 1 + 1 = n - k := by omega
          have hlt : n - k < n := by omega
          have h2 : n - (n - k) = k := by omega
          rw [h1, Nat.mod_eq_of_lt hlt, h2, Nat.mod_eq_of_lt hk]
        rw [hidx]

theorem fullDFT_conj (S : RealSpectrum F n) {k : Nat} (hk : k < n) :
    Complex.conj (fullDFT S k) = fullDFT S ((n - k) % n) := by
  unfold fullDFT
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.sub_zero, Nat.mod_self, dite_true, Complex.conj_ofReal]
  · have hnk_lt : n - k < n := by omega
    have hmod : (n - k) % n = n - k := Nat.mod_eq_of_lt hnk_lt
    have hnk_ne0 : n - k ≠ 0 := by omega
    rw [hmod]
    simp only [hk0, hnk_ne0, dite_false]
    by_cases hk1 : k ≤ complexSlots n
    · have hnk1 : ¬ (n - k ≤ complexSlots n) := by unfold complexSlots at hk1 ⊢; omega
      have hnk_ev : ¬ (n % 2 = 0 ∧ 2 * (n - k) = n) := by unfold complexSlots at hk1; omega
      simp only [hk1, dite_true, hnk1, hnk_ev, dite_false, hnk_lt]
      have hidx : n - (n - k) - 1 = k - 1 := by omega
      congr 1; congr 1; apply Fin.ext; exact hidx.symm
    · simp only [hk1, dite_false]
      by_cases hev : n % 2 = 0 ∧ 2 * k = n
      · have hnk1 : ¬ (n - k ≤ complexSlots n) := by unfold complexSlots at hk1 ⊢; omega
        have hnk_ev : n % 2 = 0 ∧ 2 * (n - k) = n := ⟨hev.1, by omega⟩
        simp only [hev, hnk1, dite_false, hnk_ev, and_self, dite_true, Complex.conj_ofReal]
      · have hnk1 : n - k ≤ complexSlots n := by unfold complexSlots at hk1 ⊢; omega
        simp only [hev, dite_false, hk, dite_true, hnk1, Complex.conj_conj]

/-- Inverse Real Spectral (DFT) map: F^{r(n)} × (F[i])^{c(n)} -> F_n(I). -/
def ofRealSpectrum (d : RealCyclotomicData F n) (S : RealSpectrum F n) : RN F n :=
  RN.ofSplitCyclic
    (S.rFree,
     ⟨fun j =>
       CField.inv (CRing.natCast n) *
       (natSum (fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j.val))) n).re⟩)

/-- The inverse DFT sum of a Hermitian-symmetric spectrum has zero imaginary part. -/
theorem invDFTSum_real (d : RealCyclotomicData F n) (S : RealSpectrum F n) (j : Nat) :
    (natSum (fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j))) n).im = 0 := by
  let g : Nat → Complex F := fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j))
  have hconjSum : ∀ (f : Nat → Complex F) (m : Nat),
      Complex.conj (natSum f m) = natSum (fun k => Complex.conj (f k)) m := by
    intro f m
    induction m with
    | zero => exact Complex.conj_zero
    | succ m ih => rw [natSum_succ, natSum_succ, Complex.conj_add, ih]
  have hsym : ∀ k, k < n → Complex.conj (g k) = g ((n - k) % n) := by
    intro k hk
    unfold g
    rw [Complex.conj_mul, Complex.conj_conj, fullDFT_conj S hk]
    congr 1
    rw [d.ζ_conj_pow, ← d.ζ_pow_mod (k * j)]
    congr 1
    symm
    apply mod_neg_eq d.hn
    rw [← Nat.add_mul, Nat.mul_mod]
    have hz : ((n - k) % n + k) % n = 0 := by
      have h1 : ((n - k) % n + k) % n = ((n - k) + k) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs : (n - k) + k = n := by omega
      rw [h1, hs, Nat.mod_self]
    rw [hz, Nat.zero_mul, Nat.zero_mod]
  -- Reindexing k |-> (n - k) % n preserves natSum over 0..n-1
  have hrev : natSum (fun k => g ((n - k) % n)) n = natSum g n := by
    have hdouble : natSum (fun k => g ((n - k) % n)) n =
        natSum (fun k => natSum (fun l => if (k + l) % n = 0 then g l else 0) n) n := by
      apply natSum_congr; intro k hk
      symm
      rw [natSum_delta (Nat.mod_lt (n - k) d.hn) (fun l hl hne => by
        simp only [ite_eq_right_iff]
        intro h0; exfalso; apply hne
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.sub_zero, Nat.mod_self]
          rw [Nat.zero_add, Nat.mod_eq_of_lt hl] at h0; exact h0
        · have hlt : n - k < n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          by_cases hkl : k + l < n
          · rw [Nat.mod_eq_of_lt hkl] at h0; omega
          · have hmod2 : (k + l) % n = k + l - n := by
              have he : k + l = (k + l - n) + n := by omega
              conv => lhs; rw [he]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod2] at h0; omega)]
      have h0 : (k + (n - k) % n) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hs : k + (n - k) = n := by omega
        rw [hs, Nat.mod_self]
      simp only [h0, ite_true]
    rw [hdouble, natSum_comm]
    apply natSum_congr; intro l hl
    rw [natSum_delta (Nat.mod_lt (n - l) d.hn) (fun k hk hne => by
      simp only [ite_eq_right_iff]
      intro h0; exfalso; apply hne
      by_cases hl0 : l = 0
      · subst hl0; simp only [Nat.sub_zero, Nat.mod_self]
        rw [Nat.add_zero, Nat.mod_eq_of_lt hk] at h0; exact h0
      · have hlt : n - l < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        by_cases hkl : k + l < n
        · rw [Nat.mod_eq_of_lt hkl] at h0; omega
        · have hmod2 : (k + l) % n = k + l - n := by
            have he : k + l = (k + l - n) + n := by omega
            conv => lhs; rw [he]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod2] at h0; omega)]
    have h0 : ((n - l) % n + l) % n = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hs : (n - l) + l = n := by omega
      rw [hs, Nat.mod_self]
    simp only [h0, ite_true]
  have hconj_eq : Complex.conj (natSum g n) = natSum g n := by
    rw [hconjSum, natSum_congr hsym, hrev]
  have him_eq : -(natSum g n).im = (natSum g n).im := congrArg Complex.im hconj_eq
  have h2im : ((1 : F) + 1) * (natSum g n).im = 0 := by
    rw [CRing.right_distrib, CRing.one_mul]
    have := congrArg (· + (natSum g n).im) him_eq
    rw [CRing.add_left_neg] at this
    exact this.symm
  rcases CField.mul_eq_zero h2im with h2 | him
  · exact absurd h2 OrderedField.two_ne_zero
  · exact him

theorem invDFTSum_ofReal (d : RealCyclotomicData F n) (S : RealSpectrum F n) (j : Nat) :
    Complex.ofReal (natSum (fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j))) n).re =
    natSum (fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j))) n := by
  apply Complex.ext
  · rfl
  · exact (invDFTSum_real d S j).symm

/-- Theorem 2a (Left Inverse of Real Spectral Isomorphism):
    ofRealSpectrum (toRealSpectrum x) = x for all x in F_n(I). -/
theorem ofRealSpectrum_toRealSpectrum (d : RealCyclotomicData F n) (x : RN F n) :
    ofRealSpectrum d (toRealSpectrum d x) = x := by
  apply RN.toSplitCyclic_inj
  unfold ofRealSpectrum
  rw [RN.toSplitCyclic_ofSplitCyclic]
  apply Prod.ext
  · rfl
  · apply CyclicRing.ext; intro j
    let c := (RN.toSplitCyclic x).2
    have hsum :
        natSum (fun k => fullDFT (toRealSpectrum d x) k * Complex.conj (CRing.pow d.ζ (k * j.val))) n =
        Complex.ofReal (CRing.natCast n * c.b j) := by
      have h1 :
          natSum (fun k => fullDFT (toRealSpectrum d x) k * Complex.conj (CRing.pow d.ζ (k * j.val))) n =
          natSum (fun k => natSum (fun l =>
            Complex.ofReal (c.coeff l) *
            CRing.pow d.ζ (k * l) * Complex.conj (CRing.pow d.ζ (k * j.val))) n) n := by
        apply natSum_congr; intro k hk
        rw [fullDFT_toRealSpectrum d x hk]
        unfold dftEval
        rw [← natSum_mul_right]
      rw [h1, natSum_comm]
      rw [natSum_delta j.isLt (fun l hl hne => by
        have hfac :
            natSum (fun k => Complex.ofReal (c.coeff l) * CRing.pow d.ζ (k * l) *
              Complex.conj (CRing.pow d.ζ (k * j.val))) n =
            Complex.ofReal (c.coeff l) *
            natSum (fun k => CRing.pow (CRing.pow d.ζ ((l + n - j.val) % n)) k) n := by
          rw [← natSum_mul_left]
          apply natSum_congr; intro k _
          rw [CRing.mul_assoc]
          congr 1
          rw [d.ζ_conj_pow, ← CRing.pow_add, ← CRing.pow_mul, ← d.ζ_pow_mod,
              ← d.ζ_pow_mod (((l + n - j.val) % n) * k)]
          congr 1
          have hltj : j.val < n := j.isLt
          have hkj : (k * j.val) % n < n := Nat.mod_lt _ d.hn
          have hmod_eq : (k * l + (n - (k * j.val) % n) % n) % n =
              (((l + n - j.val) % n) * k) % n := by
            have heq_mod : (n - (k * j.val) % n) % n = (k * (n - j.val)) % n := by
              apply mod_neg_eq d.hn
              rw [← Nat.mul_add]
              have hs : j.val + (n - j.val) = n := by omega
              rw [hs, Nat.mul_mod_left]
            rw [Nat.add_mod (k * l), heq_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add, Nat.mul_comm k]
            have hlin : l + (n - j.val) = l + n - j.val := by omega
            rw [hlin, Nat.mul_mod (l + n - j.val) k, Nat.mul_mod ((l + n - j.val) % n) k, Nat.mod_mod]
          exact hmod_eq
        rw [hfac, d.ζ_orthog (Nat.mod_lt _ d.hn)]
        have hnz : (l + n - j.val) % n ≠ 0 := by
          have hltj : j.val < n := j.isLt
          intro h0; apply hne
          by_cases hlj : j.val ≤ l
          · have : (l + n - j.val) % n = l - j.val := by
              have hs : l + n - j.val = (l - j.val) + n := by omega
              rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this] at h0; omega
          · have : (l + n - j.val) % n = l + n - j.val := Nat.mod_eq_of_lt (by omega)
            rw [this] at h0; omega
        simp only [hnz, ite_false]; exact CRing.mul_zero _)]
      have hdiag :
          natSum (fun k => Complex.ofReal (c.coeff j.val) * CRing.pow d.ζ (k * j.val) *
            Complex.conj (CRing.pow d.ζ (k * j.val))) n =
          natSum (fun _ => Complex.ofReal (c.b j)) n := by
        apply natSum_congr; intro k _
        rw [CRing.mul_assoc, d.ζ_pow_mul_conj, CRing.mul_one]
        simp only [CyclicRing.coeff, j.isLt, dite_true]
      rw [hdiag, natSum_const, Complex.ofReal_mul, Complex.ofReal_natCast]
    change CField.inv (CRing.natCast n) *
      (natSum (fun k => fullDFT (toRealSpectrum d x) k * Complex.conj (CRing.pow d.ζ (k * j.val))) n).re =
      c.b j
    rw [hsum]
    change CField.inv (CRing.natCast n) * (CRing.natCast n * c.b j) = c.b j
    rw [← CRing.mul_assoc, CField.inv_mul_cancel (OrderedField.natCast_ne_zero d.hn), CRing.one_mul]

/-- Theorem 2b (Right Inverse of Real Spectral Isomorphism):
    toRealSpectrum (ofRealSpectrum S) = S for all S in RealSpectrum F n. -/
theorem toRealSpectrum_ofRealSpectrum (d : RealCyclotomicData F n) (S : RealSpectrum F n) :
    toRealSpectrum d (ofRealSpectrum d S) = S := by
  -- First prove dftEval on the reconstructed cyclic component equals fullDFT S m for all m < n
  have hdft : ∀ m : Nat, m < n →
      dftEval d (RN.toSplitCyclic (ofRealSpectrum d S)).2 m = fullDFT S m := by
    intro m hm
    unfold dftEval ofRealSpectrum
    rw [RN.toSplitCyclic_ofSplitCyclic]
    have h1 :
        natSum (fun j => Complex.ofReal ((⟨fun j' : Fin n => CField.inv (CRing.natCast n) *
          (natSum (fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j'.val))) n).re⟩ :
          CyclicRing F n).coeff j) * CRing.pow d.ζ (m * j)) n =
        Complex.ofReal (CField.inv (CRing.natCast n)) *
        natSum (fun k => fullDFT S k *
          natSum (fun j => CRing.pow (CRing.pow d.ζ ((m + n - k) % n)) j) n) n := by
      have hstep :
          natSum (fun j => Complex.ofReal ((⟨fun j' : Fin n => CField.inv (CRing.natCast n) *
            (natSum (fun k => fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j'.val))) n).re⟩ :
            CyclicRing F n).coeff j) * CRing.pow d.ζ (m * j)) n =
          Complex.ofReal (CField.inv (CRing.natCast n)) *
          natSum (fun j => natSum (fun k =>
            fullDFT S k * Complex.conj (CRing.pow d.ζ (k * j)) * CRing.pow d.ζ (m * j)) n) n := by
        rw [← natSum_mul_left]
        apply natSum_congr; intro j hj
        simp only [CyclicRing.coeff, hj, dite_true, Complex.ofReal_mul]
        rw [invDFTSum_ofReal d S j, CRing.mul_assoc, ← natSum_mul_right]
      rw [hstep, natSum_comm]
      congr 1
      apply natSum_congr; intro k hk
      rw [← natSum_mul_left]
      apply natSum_congr; intro j _
      rw [CRing.mul_assoc]
      congr 1
      rw [d.ζ_conj_pow, ← CRing.pow_add, ← CRing.pow_mul, ← d.ζ_pow_mod,
          ← d.ζ_pow_mod (((m + n - k) % n) * j)]
      congr 1
      have hmod_eq : ((n - (k * j) % n) % n + m * j) % n = (((m + n - k) % n) * j) % n := by
        have heq_mod : (n - (k * j) % n) % n = ((n - k) * j) % n := by
          apply mod_neg_eq d.hn
          rw [← Nat.add_mul]
          have hs : k + (n - k) = n := by omega
          rw [hs, Nat.mul_mod_right]
        rw [Nat.add_mod, heq_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul]
        have hlin : (n - k) + m = m + n - k := by omega
        rw [hlin, Nat.mul_mod (m + n - k) j, Nat.mul_mod ((m + n - k) % n) j, Nat.mod_mod]
      exact hmod_eq
    rw [h1]
    rw [natSum_delta hm (fun k hk hne => by
      rw [d.ζ_orthog (Nat.mod_lt _ d.hn)]
      have hnz : (m + n - k) % n ≠ 0 := by
        intro h0; apply hne
        by_cases hkm : k ≤ m
        · have : (m + n - k) % n = m - k := by
            have hs : m + n - k = (m - k) + n := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h0; omega
        · have : (m + n - k) % n = m + n - k := Nat.mod_eq_of_lt (by omega)
          rw [this] at h0; omega
      simp only [hnz, ite_false]; exact CRing.mul_zero _)]
    have hdiag : (m + n - m) % n = 0 := by
      have hs : m + n - m = n := by omega
      rw [hs, Nat.mod_self]
    rw [d.ζ_orthog (Nat.mod_lt _ d.hn)]
    simp only [hdiag, ite_true]
    rw [← Complex.ofReal_natCast, CRing.mul_comm (fullDFT S m), ← CRing.mul_assoc,
        ← Complex.ofReal_mul, CField.inv_mul_cancel (OrderedField.natCast_ne_zero d.hn),
        Complex.ofReal_one, CRing.one_mul]
  apply RealSpectrum.ext
  · rfl
  · have h0 := hdft 0 d.hn
    rw [dftEval_zero_k] at h0
    unfold fullDFT at h0; simp only [dite_true] at h0
    exact congrArg Complex.re h0
  · intro heven
    have hm : n / 2 < n := by have := d.hn; omega
    have hmid := hdft (n / 2) hm
    rw [dftEval_half_k d heven] at hmid
    unfold fullDFT at hmid
    have hne0 : n / 2 ≠ 0 := by have := d.hn; omega
    have hnot1 : ¬ (n / 2 ≤ complexSlots n) := by unfold complexSlots; omega
    have hev2 : n % 2 = 0 ∧ 2 * (n / 2) = n := ⟨heven, by omega⟩
    simp only [hne0, dite_false, hnot1, hev2] at hmid
    exact congrArg Complex.re hmid
  · intro k
    have hklt : k.val + 1 < n := by have := k.isLt; unfold complexSlots at this; omega
    have hval := hdft (k.val + 1) hklt
    unfold fullDFT at hval
    have hne0 : k.val + 1 ≠ 0 := by omega
    have hk1 : k.val + 1 ≤ complexSlots n := by have := k.isLt; omega
    simp only [hne0, dite_false, hk1, dite_true] at hval
    have hidx : (⟨k.val + 1 - 1, by unfold complexSlots at hk1 ⊢; omega⟩ : Fin (complexSlots n)) = k := by
      apply Fin.ext; simp
    rw [hidx] at hval
    exact hval

/-- Theorem 2c (Real Spectral Homomorphism Laws):
    toRealSpectrum is a ring isomorphism F_n(I) ≅ F^{r(n)} × (F[i])^{c(n)}. -/
theorem toRealSpectrum_inj (d : RealCyclotomicData F n) {x y : RN F n}
    (h : toRealSpectrum d x = toRealSpectrum d y) : x = y := by
  have := congrArg (ofRealSpectrum d) h
  rwa [ofRealSpectrum_toRealSpectrum, ofRealSpectrum_toRealSpectrum] at this

theorem toRealSpectrum_zero (d : RealCyclotomicData F n) :
    toRealSpectrum d (RN.zero n) = 0 := by
  apply RealSpectrum.ext
  · rfl
  · change natSum (fun j => (RN.toSplitCyclic (RN.zero n)).2.coeff j) n = 0
    rw [RN.toSplitCyclic_zero]
    rw [natSum_congr (g := fun _ => (0 : F)) (fun j hj => by
      simp only [CyclicRing.coeff, CyclicRing.zero, hj, dite_true])]
    exact natSum_zero_fn n
  · intro _
    change natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic (RN.zero n)).2.coeff j
      else -(RN.toSplitCyclic (RN.zero n)).2.coeff j) n = 0
    rw [RN.toSplitCyclic_zero]
    rw [natSum_congr (g := fun _ => (0 : F)) (fun j hj => by
      simp only [CyclicRing.coeff, CyclicRing.zero, hj, dite_true]
      by_cases h2 : j % 2 = 0
      · simp only [h2, ite_true]
      · simp only [h2, ite_false]; exact CRing.neg_zero)]
    exact natSum_zero_fn n
  · intro k
    change dftEval d (RN.toSplitCyclic (RN.zero n)).2 (k.val + 1) = 0
    rw [RN.toSplitCyclic_zero]; exact dftEval_zero d _

theorem toRealSpectrum_one (d : RealCyclotomicData F n) :
    toRealSpectrum d (RN.one n) = 1 := by
  apply RealSpectrum.ext
  · rfl
  · change natSum (fun j => (RN.toSplitCyclic (RN.one n)).2.coeff j) n = 1
    rw [RN.toSplitCyclic_one]
    have h0 := dftEval_one d 0
    rw [dftEval_zero_k] at h0
    exact congrArg Complex.re h0
  · intro heven
    change natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic (RN.one n)).2.coeff j
      else -(RN.toSplitCyclic (RN.one n)).2.coeff j) n = 1
    rw [RN.toSplitCyclic_one]
    have hmid := dftEval_one d (n / 2)
    rw [dftEval_half_k d heven] at hmid
    exact congrArg Complex.re hmid
  · intro k
    change dftEval d (RN.toSplitCyclic (RN.one n)).2 (k.val + 1) = 1
    rw [RN.toSplitCyclic_one]; exact dftEval_one d _

theorem toRealSpectrum_add (d : RealCyclotomicData F n) (x y : RN F n) :
    toRealSpectrum d (RN.add x y) = toRealSpectrum d x + toRealSpectrum d y := by
  apply RealSpectrum.ext
  · rfl
  · change natSum (fun j => (RN.toSplitCyclic (RN.add x y)).2.coeff j) n =
      natSum (fun j => (RN.toSplitCyclic x).2.coeff j) n +
      natSum (fun j => (RN.toSplitCyclic y).2.coeff j) n
    rw [RN.toSplitCyclic_add, ← natSum_add]
    apply natSum_congr; intro j hj
    simp only [CyclicRing.coeff, CyclicRing.add, hj, dite_true]
  · intro _
    change natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic (RN.add x y)).2.coeff j
        else -(RN.toSplitCyclic (RN.add x y)).2.coeff j) n =
      natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic x).2.coeff j
        else -(RN.toSplitCyclic x).2.coeff j) n +
      natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic y).2.coeff j
        else -(RN.toSplitCyclic y).2.coeff j) n
    rw [RN.toSplitCyclic_add, ← natSum_add]
    apply natSum_congr; intro j hj
    simp only [CyclicRing.coeff, CyclicRing.add, hj, dite_true]
    by_cases h2 : j % 2 = 0
    · simp only [h2, ite_true]
    · simp only [h2, ite_false]; exact CRing.neg_add _ _
  · intro k
    change dftEval d (RN.toSplitCyclic (RN.add x y)).2 (k.val + 1) =
      dftEval d (RN.toSplitCyclic x).2 (k.val + 1) + dftEval d (RN.toSplitCyclic y).2 (k.val + 1)
    rw [RN.toSplitCyclic_add]; exact dftEval_add d _ _ _

theorem toRealSpectrum_neg (d : RealCyclotomicData F n) (x : RN F n) :
    toRealSpectrum d (RN.neg x) = -(toRealSpectrum d x) := by
  apply RealSpectrum.ext
  · rfl
  · change natSum (fun j => (RN.toSplitCyclic (RN.neg x)).2.coeff j) n =
      -(natSum (fun j => (RN.toSplitCyclic x).2.coeff j) n)
    rw [RN.toSplitCyclic_neg, ← natSum_neg]
    apply natSum_congr; intro j hj
    simp only [CyclicRing.coeff, CyclicRing.neg, hj, dite_true]
  · intro _
    change natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic (RN.neg x)).2.coeff j
        else -(RN.toSplitCyclic (RN.neg x)).2.coeff j) n =
      -(natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic x).2.coeff j
        else -(RN.toSplitCyclic x).2.coeff j) n)
    rw [RN.toSplitCyclic_neg, ← natSum_neg]
    apply natSum_congr; intro j hj
    simp only [CyclicRing.coeff, CyclicRing.neg, hj, dite_true]
    by_cases h2 : j % 2 = 0
    · simp only [h2, ite_true]
    · simp only [h2, ite_false]
  · intro k
    change dftEval d (RN.toSplitCyclic (RN.neg x)).2 (k.val + 1) =
      -(dftEval d (RN.toSplitCyclic x).2 (k.val + 1))
    rw [RN.toSplitCyclic_neg]; exact dftEval_neg d _ _

theorem toRealSpectrum_sub (d : RealCyclotomicData F n) (x y : RN F n) :
    toRealSpectrum d (RN.sub x y) = toRealSpectrum d x - toRealSpectrum d y := by
  have hsub : RN.sub x y = RN.add x (RN.neg y) := rfl
  rw [hsub, toRealSpectrum_add, toRealSpectrum_neg, CRing.sub_eq_add_neg]

theorem toRealSpectrum_mul (d : RealCyclotomicData F n) (x y : RN F n) :
    toRealSpectrum d (RN.mul x y) = toRealSpectrum d x * toRealSpectrum d y := by
  apply RealSpectrum.ext
  · rfl
  · change natSum (fun j => (RN.toSplitCyclic (RN.mul x y)).2.coeff j) n =
      natSum (fun j => (RN.toSplitCyclic x).2.coeff j) n *
      natSum (fun j => (RN.toSplitCyclic y).2.coeff j) n
    have h2 : (RN.toSplitCyclic (RN.mul x y)).2 =
        CyclicRing.mul (RN.toSplitCyclic x).2 (RN.toSplitCyclic y).2 := by
      rw [RN.toSplitCyclic_mul d.hn x y]
    have h3 : dftEval d (RN.toSplitCyclic (RN.mul x y)).2 0 =
        dftEval d (RN.toSplitCyclic x).2 0 * dftEval d (RN.toSplitCyclic y).2 0 := by
      rw [h2]; exact dftEval_mul d _ _ 0
    rw [dftEval_zero_k, dftEval_zero_k, dftEval_zero_k, ← Complex.ofReal_mul] at h3
    exact congrArg Complex.re h3
  · intro heven
    change natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic (RN.mul x y)).2.coeff j
        else -(RN.toSplitCyclic (RN.mul x y)).2.coeff j) n =
      natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic x).2.coeff j
        else -(RN.toSplitCyclic x).2.coeff j) n *
      natSum (fun j => if j % 2 = 0 then (RN.toSplitCyclic y).2.coeff j
        else -(RN.toSplitCyclic y).2.coeff j) n
    have h2 : (RN.toSplitCyclic (RN.mul x y)).2 =
        CyclicRing.mul (RN.toSplitCyclic x).2 (RN.toSplitCyclic y).2 := by
      rw [RN.toSplitCyclic_mul d.hn x y]
    have h3 : dftEval d (RN.toSplitCyclic (RN.mul x y)).2 (n / 2) =
        dftEval d (RN.toSplitCyclic x).2 (n / 2) * dftEval d (RN.toSplitCyclic y).2 (n / 2) := by
      rw [h2]; exact dftEval_mul d _ _ (n / 2)
    rw [dftEval_half_k d heven, dftEval_half_k d heven, dftEval_half_k d heven,
        ← Complex.ofReal_mul] at h3
    exact congrArg Complex.re h3
  · intro k
    change dftEval d (RN.toSplitCyclic (RN.mul x y)).2 (k.val + 1) =
      dftEval d (RN.toSplitCyclic x).2 (k.val + 1) * dftEval d (RN.toSplitCyclic y).2 (k.val + 1)
    have h2 : (RN.toSplitCyclic (RN.mul x y)).2 =
        CyclicRing.mul (RN.toSplitCyclic x).2 (RN.toSplitCyclic y).2 := by
      rw [RN.toSplitCyclic_mul d.hn x y]
    rw [h2]; exact dftEval_mul d _ _ (k.val + 1)

end RealDFT

/-! ## Section 6: Exact Equations and Classification of Famous Geometrical Shapes in F_n(I) -/

section Geometry

variable {F : Type u} [OrderedField F] {n : Nat}

/-- A line in F_n(I)^2:  A * X + B * Y = C. -/
def onLine (A B C X Y : RN F n) : Prop :=
  RN.add (RN.mul A X) (RN.mul B Y) = C

/-- A plane in F_n(I)^3:  A * X + B * Y + C * Z = D. -/
def onPlane (A B C D X Y Z : RN F n) : Prop :=
  RN.add (RN.add (RN.mul A X) (RN.mul B Y)) (RN.mul C Z) = D

/-- A circle in F_n(I)^2:  (X - X0)^2 + (Y - Y0)^2 = D. -/
def onCircle (X0 Y0 D X Y : RN F n) : Prop :=
  RN.add (RN.mul (RN.sub X X0) (RN.sub X X0)) (RN.mul (RN.sub Y Y0) (RN.sub Y Y0)) = D

/-- The unit circle in F_n(I)^2:  X^2 + Y^2 = 1. -/
def onUnitCircle (X Y : RN F n) : Prop :=
  RN.add (RN.mul X X) (RN.mul Y Y) = RN.one n

/-- A sphere in F_n(I)^3:  (X - X0)^2 + (Y - Y0)^2 + (Z - Z0)^2 = D. -/
def onSphere (X0 Y0 Z0 D X Y Z : RN F n) : Prop :=
  RN.add
    (RN.add (RN.mul (RN.sub X X0) (RN.sub X X0)) (RN.mul (RN.sub Y Y0) (RN.sub Y Y0)))
    (RN.mul (RN.sub Z Z0) (RN.sub Z Z0)) = D

/-- The unit sphere in F_n(I)^3:  X^2 + Y^2 + Z^2 = 1. -/
def onUnitSphere (X Y Z : RN F n) : Prop :=
  RN.add (RN.add (RN.mul X X) (RN.mul Y Y)) (RN.mul Z Z) = RN.one n

/-- A parabola in F_n(I)^2:  Y - Y0 = A * (X - X0)^2. -/
def onParabola (X0 Y0 A X Y : RN F n) : Prop :=
  RN.sub Y Y0 = RN.mul A (RN.mul (RN.sub X X0) (RN.sub X X0))

/-- A hyperbola in F_n(I)^2:  B^2 * (X - X0)^2 - A^2 * (Y - Y0)^2 = A^2 * B^2. -/
def onHyperbola (X0 Y0 A B X Y : RN F n) : Prop :=
  RN.sub
    (RN.mul (RN.mul B B) (RN.mul (RN.sub X X0) (RN.sub X X0)))
    (RN.mul (RN.mul A A) (RN.mul (RN.sub Y Y0) (RN.sub Y Y0))) =
  RN.mul (RN.mul A A) (RN.mul B B)

/-- An ellipse in F_n(I)^2:  B^2 * (X - X0)^2 + A^2 * (Y - Y0)^2 = A^2 * B^2. -/
def onEllipse (X0 Y0 A B X Y : RN F n) : Prop :=
  RN.add
    (RN.mul (RN.mul B B) (RN.mul (RN.sub X X0) (RN.sub X X0)))
    (RN.mul (RN.mul A A) (RN.mul (RN.sub Y Y0) (RN.sub Y Y0))) =
  RN.mul (RN.mul A A) (RN.mul B B)

/-- Multiplicative unit in F_n(I). -/
def IsUnit (A : RN F n) : Prop :=
  ∃ U : RN F n, RN.mul A U = RN.one n

/-- Exact spectral characterization of units in F_n(I). -/
theorem isUnit_iff_spectral (d : RealCyclotomicData F n) (A : RN F n) :
    IsUnit A ↔
      (toRealSpectrum d A).rFree ≠ 0 ∧
      (toRealSpectrum d A).rPlus ≠ 0 ∧
      (∀ h : n % 2 = 0, (toRealSpectrum d A).rMinus h ≠ 0) ∧
      (∀ k : Fin (complexSlots n), (toRealSpectrum d A).z k ≠ 0) := by
  let sA := toRealSpectrum d A
  constructor
  · rintro ⟨U, hU⟩
    have hsp : sA * toRealSpectrum d U = 1 := by
      change toRealSpectrum d A * toRealSpectrum d U = 1
      rw [← toRealSpectrum_mul d, hU, toRealSpectrum_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have h1 : sA.rFree * (toRealSpectrum d U).rFree = 1 := congrArg RealSpectrum.rFree hsp
      rw [h0, CRing.zero_mul] at h1
      exact CField.one_ne_zero h1.symm
    · intro h0
      have h1 : sA.rPlus * (toRealSpectrum d U).rPlus = 1 := congrArg RealSpectrum.rPlus hsp
      rw [h0, CRing.zero_mul] at h1
      exact CField.one_ne_zero h1.symm
    · intro hev h0
      have h1 : sA.rMinus hev * (toRealSpectrum d U).rMinus hev = 1 :=
        congrFun (congrArg RealSpectrum.rMinus hsp) hev
      rw [h0, CRing.zero_mul] at h1
      exact CField.one_ne_zero h1.symm
    · intro k h0
      have h1 : sA.z k * (toRealSpectrum d U).z k = 1 :=
        congrFun (congrArg RealSpectrum.z hsp) k
      rw [h0, CRing.zero_mul] at h1
      exact CField.one_ne_zero h1.symm
  · rintro ⟨hf, hp, hm, hz⟩
    let sU : RealSpectrum F n :=
      { rFree := CField.inv sA.rFree
        rPlus := CField.inv sA.rPlus
        rMinus := fun h => CField.inv (sA.rMinus h)
        z := fun k => CField.inv (sA.z k) }
    refine ⟨ofRealSpectrum d sU, ?_⟩
    apply toRealSpectrum_inj d
    rw [toRealSpectrum_mul d, toRealSpectrum_ofRealSpectrum, toRealSpectrum_one]
    apply RealSpectrum.ext
    · exact CField.mul_inv_cancel _ hf
    · exact CField.mul_inv_cancel _ hp
    · intro h; exact CField.mul_inv_cancel _ (hm h)
    · intro k; exact CField.mul_inv_cancel _ (hz k)

/-! ### Theorem 3: Spectral Classification of Lines and Planes, and Cramer's Rule -/

theorem onLine_iff_spectral (d : RealCyclotomicData F n) (A B C X Y : RN F n) :
    onLine A B C X Y ↔
      ((toRealSpectrum d A).rFree * (toRealSpectrum d X).rFree +
        (toRealSpectrum d B).rFree * (toRealSpectrum d Y).rFree = (toRealSpectrum d C).rFree) ∧
      ((toRealSpectrum d A).rPlus * (toRealSpectrum d X).rPlus +
        (toRealSpectrum d B).rPlus * (toRealSpectrum d Y).rPlus = (toRealSpectrum d C).rPlus) ∧
      (∀ h : n % 2 = 0,
        (toRealSpectrum d A).rMinus h * (toRealSpectrum d X).rMinus h +
        (toRealSpectrum d B).rMinus h * (toRealSpectrum d Y).rMinus h =
        (toRealSpectrum d C).rMinus h) ∧
      (∀ k : Fin (complexSlots n),
        (toRealSpectrum d A).z k * (toRealSpectrum d X).z k +
        (toRealSpectrum d B).z k * (toRealSpectrum d Y).z k = (toRealSpectrum d C).z k) := by
  unfold onLine
  constructor
  · intro h
    have hsp : toRealSpectrum d A * toRealSpectrum d X +
        toRealSpectrum d B * toRealSpectrum d Y = toRealSpectrum d C := by
      rw [← toRealSpectrum_mul d, ← toRealSpectrum_mul d, ← toRealSpectrum_add d, h]
    exact ⟨congrArg RealSpectrum.rFree hsp,
           congrArg RealSpectrum.rPlus hsp,
           fun hev => congrFun (congrArg RealSpectrum.rMinus hsp) hev,
           fun k => congrFun (congrArg RealSpectrum.z hsp) k⟩
  · rintro ⟨hf, hp, hm, hz⟩
    apply toRealSpectrum_inj d
    rw [toRealSpectrum_add d, toRealSpectrum_mul d, toRealSpectrum_mul d]
    exact RealSpectrum.ext hf hp hm hz

theorem onPlane_iff_spectral (d : RealCyclotomicData F n) (A B C D X Y Z : RN F n) :
    onPlane A B C D X Y Z ↔
      ((toRealSpectrum d A).rFree * (toRealSpectrum d X).rFree +
        (toRealSpectrum d B).rFree * (toRealSpectrum d Y).rFree +
        (toRealSpectrum d C).rFree * (toRealSpectrum d Z).rFree = (toRealSpectrum d D).rFree) ∧
      ((toRealSpectrum d A).rPlus * (toRealSpectrum d X).rPlus +
        (toRealSpectrum d B).rPlus * (toRealSpectrum d Y).rPlus +
        (toRealSpectrum d C).rPlus * (toRealSpectrum d Z).rPlus = (toRealSpectrum d D).rPlus) ∧
      (∀ h : n % 2 = 0,
        (toRealSpectrum d A).rMinus h * (toRealSpectrum d X).rMinus h +
        (toRealSpectrum d B).rMinus h * (toRealSpectrum d Y).rMinus h +
        (toRealSpectrum d C).rMinus h * (toRealSpectrum d Z).rMinus h =
        (toRealSpectrum d D).rMinus h) ∧
      (∀ k : Fin (complexSlots n),
        (toRealSpectrum d A).z k * (toRealSpectrum d X).z k +
        (toRealSpectrum d B).z k * (toRealSpectrum d Y).z k +
        (toRealSpectrum d C).z k * (toRealSpectrum d Z).z k = (toRealSpectrum d D).z k) := by
  unfold onPlane
  constructor
  · intro h
    have hsp : toRealSpectrum d A * toRealSpectrum d X +
        toRealSpectrum d B * toRealSpectrum d Y +
        toRealSpectrum d C * toRealSpectrum d Z = toRealSpectrum d D := by
      rw [← toRealSpectrum_mul d, ← toRealSpectrum_mul d, ← toRealSpectrum_mul d,
          ← toRealSpectrum_add d, ← toRealSpectrum_add d, h]
    exact ⟨congrArg RealSpectrum.rFree hsp,
           congrArg RealSpectrum.rPlus hsp,
           fun hev => congrFun (congrArg RealSpectrum.rMinus hsp) hev,
           fun k => congrFun (congrArg RealSpectrum.z hsp) k⟩
  · rintro ⟨hf, hp, hm, hz⟩
    apply toRealSpectrum_inj d
    rw [toRealSpectrum_add d, toRealSpectrum_add d,
        toRealSpectrum_mul d, toRealSpectrum_mul d, toRealSpectrum_mul d]
    exact RealSpectrum.ext hf hp hm hz

/-- Unique intersection of two lines in F_n(I)^2 via Cramer's rule whenever
    the determinant Delta = A1*B2 - A2*B1 is a unit in F_n(I). -/
theorem two_lines_unique_intersection (hn : 0 < n)
    (A1 B1 C1 A2 B2 C2 : RN F n)
    (hdet : IsUnit (RN.sub (RN.mul A1 B2) (RN.mul A2 B1))) :
    ∃ X Y : RN F n,
      (onLine A1 B1 C1 X Y ∧ onLine A2 B2 C2 X Y) ∧
      ∀ X' Y' : RN F n, onLine A1 B1 C1 X' Y' → onLine A2 B2 C2 X' Y' → X' = X ∧ Y' = Y := by
  letI : CRing (RN F n) := RN.instCRing hn
  rcases hdet with ⟨U, hU⟩
  have hU' : (A1 * B2 - A2 * B1) * U = 1 := hU
  let X0 : RN F n := (C1 * B2 - C2 * B1) * U
  let Y0 : RN F n := (A1 * C2 - A2 * C1) * U
  have hX0Y0_1 : A1 * X0 + B1 * Y0 = C1 := by
    have h1 : A1 * X0 + B1 * Y0 = (A1 * (C1 * B2 - C2 * B1) + B1 * (A1 * C2 - A2 * C1)) * U := by
      change A1 * ((C1 * B2 - C2 * B1) * U) + B1 * ((A1 * C2 - A2 * C1) * U) = _
      rw [← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.right_distrib]
    have h2 : A1 * (C1 * B2 - C2 * B1) + B1 * (A1 * C2 - A2 * C1) = C1 * (A1 * B2 - A2 * B1) := by
      rw [CRing.mul_sub, CRing.mul_sub, CRing.mul_sub]
      rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg]
      have hterm1 : A1 * (C1 * B2) = C1 * (A1 * B2) := by
        rw [← CRing.mul_assoc, CRing.mul_comm A1 C1, CRing.mul_assoc]
      have hterm2 : B1 * (A1 * C2) = A1 * (C2 * B1) := by
        rw [CRing.mul_comm B1 (A1 * C2), CRing.mul_assoc, CRing.mul_comm C2 B1]
      have hterm3 : B1 * (A2 * C1) = C1 * (A2 * B1) := by
        rw [CRing.mul_comm B1 (A2 * C1), CRing.mul_assoc, CRing.mul_comm C1 B1,
            ← CRing.mul_assoc, CRing.mul_comm A2 B1, CRing.mul_comm (B1 * A2) C1,
            CRing.mul_comm B1 A2]
      rw [hterm1, hterm2, hterm3]
      rw [CRing.add_four, CRing.add_assoc (C1 * (A1 * B2)),
          ← CRing.add_assoc (A1 * (C2 * B1)), CRing.add_right_neg, CRing.zero_add]
    rw [h1, h2, CRing.mul_assoc, hU', CRing.mul_one]
  have hX0Y0_2 : A2 * X0 + B2 * Y0 = C2 := by
    have h1 : A2 * X0 + B2 * Y0 = (A2 * (C1 * B2 - C2 * B1) + B2 * (A1 * C2 - A2 * C1)) * U := by
      change A2 * ((C1 * B2 - C2 * B1) * U) + B2 * ((A1 * C2 - A2 * C1) * U) = _
      rw [← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.right_distrib]
    have h2 : A2 * (C1 * B2 - C2 * B1) + B2 * (A1 * C2 - A2 * C1) = C2 * (A1 * B2 - A2 * B1) := by
      rw [CRing.mul_sub, CRing.mul_sub, CRing.mul_sub]
      rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg]
      have hterm1 : B2 * (A2 * C1) = A2 * (C1 * B2) := by
        rw [CRing.mul_comm B2 (A2 * C1), CRing.mul_assoc, CRing.mul_comm C1 B2]
      have hterm2 : B2 * (A1 * C2) = C2 * (A1 * B2) := by
        rw [CRing.mul_comm B2 (A1 * C2), CRing.mul_assoc, CRing.mul_comm C2 B2,
            ← CRing.mul_assoc, CRing.mul_comm A1 B2, CRing.mul_comm (B2 * A1) C2,
            CRing.mul_comm B2 A1]
      have hterm3 : A2 * (C2 * B1) = C2 * (A2 * B1) := by
        rw [← CRing.mul_assoc, CRing.mul_comm A2 C2, CRing.mul_assoc]
      rw [hterm1, hterm2, hterm3]
      rw [CRing.add_four, CRing.add_comm (A2 * (C1 * B2)) (C2 * (A1 * B2)),
          CRing.add_comm (-(C2 * (A2 * B1))) (-(A2 * (C1 * B2))),
          CRing.add_assoc (C2 * (A1 * B2)), ← CRing.add_assoc (A2 * (C1 * B2)),
          CRing.add_right_neg, CRing.zero_add]
    rw [h1, h2, CRing.mul_assoc, hU', CRing.mul_one]
  refine ⟨X0, Y0, ⟨hX0Y0_1, hX0Y0_2⟩, ?_⟩
  intro X' Y' h1 h2
  have h1' : A1 * X' + B1 * Y' = C1 := h1
  have h2' : A2 * X' + B2 * Y' = C2 := h2
  have hXeq : X' = X0 := by
    have hmul : (A1 * B2 - A2 * B1) * X' = C1 * B2 - C2 * B1 := by
      rw [← h1', ← h2', CRing.right_distrib, CRing.right_distrib]
      rw [CRing.sub_mul, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.neg_add]
      have he1 : A1 * X' * B2 = A1 * B2 * X' := by
        rw [CRing.mul_assoc, CRing.mul_comm X' B2, ← CRing.mul_assoc]
      have he2 : A2 * X' * B1 = A2 * B1 * X' := by
        rw [CRing.mul_assoc, CRing.mul_comm X' B1, ← CRing.mul_assoc]
      have he3 : B1 * Y' * B2 = B2 * Y' * B1 := by
        rw [CRing.mul_assoc, CRing.mul_comm Y' B2, ← CRing.mul_assoc, CRing.mul_comm B1 B2,
            CRing.mul_assoc, CRing.mul_comm B1 Y', ← CRing.mul_assoc]
      rw [he1, he2, he3, CRing.add_four, CRing.add_right_neg, CRing.add_zero]
    calc X' = 1 * X' := (CRing.one_mul X').symm
      _ = ((A1 * B2 - A2 * B1) * U) * X' := by rw [hU']
      _ = ((A1 * B2 - A2 * B1) * X') * U := by
            rw [CRing.mul_assoc, CRing.mul_comm U X', ← CRing.mul_assoc]
      _ = X0 := by rw [hmul]
  have hYeq : Y' = Y0 := by
    have hmul : (A1 * B2 - A2 * B1) * Y' = A1 * C2 - A2 * C1 := by
      rw [← h1', ← h2', CRing.left_distrib, CRing.left_distrib]
      rw [CRing.sub_mul, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.neg_add]
      have he1 : A1 * (A2 * X') = A2 * (A1 * X') := by
        rw [← CRing.mul_assoc, CRing.mul_comm A1 A2, CRing.mul_assoc]
      have he2 : A1 * (B2 * Y') = A1 * B2 * Y' := (CRing.mul_assoc _ _ _).symm
      have he3 : A2 * (B1 * Y') = A2 * B1 * Y' := (CRing.mul_assoc _ _ _).symm
      rw [he1, he2, he3, CRing.add_four, CRing.add_right_neg, CRing.zero_add]
    calc Y' = 1 * Y' := (CRing.one_mul Y').symm
      _ = ((A1 * B2 - A2 * B1) * U) * Y' := by rw [hU']
      _ = ((A1 * B2 - A2 * B1) * Y') * U := by
            rw [CRing.mul_assoc, CRing.mul_comm U Y', ← CRing.mul_assoc]
      _ = Y0 := by rw [hmul]
  exact ⟨hXeq, hYeq⟩

/-! ### Theorem 4: Spectral Classification of Circles, Spheres, and Conic Sections -/

theorem onCircle_iff_spectral (d : RealCyclotomicData F n) (X0 Y0 D X Y : RN F n) :
    onCircle X0 Y0 D X Y ↔
      (((toRealSpectrum d X).rFree - (toRealSpectrum d X0).rFree) *
        ((toRealSpectrum d X).rFree - (toRealSpectrum d X0).rFree) +
       ((toRealSpectrum d Y).rFree - (toRealSpectrum d Y0).rFree) *
        ((toRealSpectrum d Y).rFree - (toRealSpectrum d Y0).rFree) =
        (toRealSpectrum d D).rFree) ∧
      (((toRealSpectrum d X).rPlus - (toRealSpectrum d X0).rPlus) *
        ((toRealSpectrum d X).rPlus - (toRealSpectrum d X0).rPlus) +
       ((toRealSpectrum d Y).rPlus - (toRealSpectrum d Y0).rPlus) *
        ((toRealSpectrum d Y).rPlus - (toRealSpectrum d Y0).rPlus) =
        (toRealSpectrum d D).rPlus) ∧
      (∀ h : n % 2 = 0,
        ((toRealSpectrum d X).rMinus h - (toRealSpectrum d X0).rMinus h) *
         ((toRealSpectrum d X).rMinus h - (toRealSpectrum d X0).rMinus h) +
        ((toRealSpectrum d Y).rMinus h - (toRealSpectrum d Y0).rMinus h) *
         ((toRealSpectrum d Y).rMinus h - (toRealSpectrum d Y0).rMinus h) =
         (toRealSpectrum d D).rMinus h) ∧
      (∀ k : Fin (complexSlots n),
        ((toRealSpectrum d X).z k - (toRealSpectrum d X0).z k) *
         ((toRealSpectrum d X).z k - (toRealSpectrum d X0).z k) +
        ((toRealSpectrum d Y).z k - (toRealSpectrum d Y0).z k) *
         ((toRealSpectrum d Y).z k - (toRealSpectrum d Y0).z k) =
         (toRealSpectrum d D).z k) := by
  unfold onCircle
  constructor
  · intro h
    have hsp : (toRealSpectrum d X - toRealSpectrum d X0) *
          (toRealSpectrum d X - toRealSpectrum d X0) +
        (toRealSpectrum d Y - toRealSpectrum d Y0) *
          (toRealSpectrum d Y - toRealSpectrum d Y0) = toRealSpectrum d D := by
      rw [← toRealSpectrum_sub d, ← toRealSpectrum_sub d,
          ← toRealSpectrum_mul d, ← toRealSpectrum_mul d, ← toRealSpectrum_add d, h]
    exact ⟨congrArg RealSpectrum.rFree hsp,
           congrArg RealSpectrum.rPlus hsp,
           fun hev => congrFun (congrArg RealSpectrum.rMinus hsp) hev,
           fun k => congrFun (congrArg RealSpectrum.z hsp) k⟩
  · rintro ⟨hf, hp, hm, hz⟩
    apply toRealSpectrum_inj d
    rw [toRealSpectrum_add d, toRealSpectrum_mul d, toRealSpectrum_mul d,
        toRealSpectrum_sub d, toRealSpectrum_sub d]
    exact RealSpectrum.ext hf hp hm hz

theorem onSphere_iff_spectral (d : RealCyclotomicData F n) (X0 Y0 Z0 D X Y Z : RN F n) :
    onSphere X0 Y0 Z0 D X Y Z ↔
      (((toRealSpectrum d X).rFree - (toRealSpectrum d X0).rFree) *
        ((toRealSpectrum d X).rFree - (toRealSpectrum d X0).rFree) +
       ((toRealSpectrum d Y).rFree - (toRealSpectrum d Y0).rFree) *
        ((toRealSpectrum d Y).rFree - (toRealSpectrum d Y0).rFree) +
       ((toRealSpectrum d Z).rFree - (toRealSpectrum d Z0).rFree) *
        ((toRealSpectrum d Z).rFree - (toRealSpectrum d Z0).rFree) =
        (toRealSpectrum d D).rFree) ∧
      (((toRealSpectrum d X).rPlus - (toRealSpectrum d X0).rPlus) *
        ((toRealSpectrum d X).rPlus - (toRealSpectrum d X0).rPlus) +
       ((toRealSpectrum d Y).rPlus - (toRealSpectrum d Y0).rPlus) *
        ((toRealSpectrum d Y).rPlus - (toRealSpectrum d Y0).rPlus) +
       ((toRealSpectrum d Z).rPlus - (toRealSpectrum d Z0).rPlus) *
        ((toRealSpectrum d Z).rPlus - (toRealSpectrum d Z0).rPlus) =
        (toRealSpectrum d D).rPlus) ∧
      (∀ h : n % 2 = 0,
        ((toRealSpectrum d X).rMinus h - (toRealSpectrum d X0).rMinus h) *
         ((toRealSpectrum d X).rMinus h - (toRealSpectrum d X0).rMinus h) +
        ((toRealSpectrum d Y).rMinus h - (toRealSpectrum d Y0).rMinus h) *
         ((toRealSpectrum d Y).rMinus h - (toRealSpectrum d Y0).rMinus h) +
        ((toRealSpectrum d Z).rMinus h - (toRealSpectrum d Z0).rMinus h) *
         ((toRealSpectrum d Z).rMinus h - (toRealSpectrum d Z0).rMinus h) =
         (toRealSpectrum d D).rMinus h) ∧
      (∀ k : Fin (complexSlots n),
        ((toRealSpectrum d X).z k - (toRealSpectrum d X0).z k) *
         ((toRealSpectrum d X).z k - (toRealSpectrum d X0).z k) +
        ((toRealSpectrum d Y).z k - (toRealSpectrum d Y0).z k) *
         ((toRealSpectrum d Y).z k - (toRealSpectrum d Y0).z k) +
        ((toRealSpectrum d Z).z k - (toRealSpectrum d Z0).z k) *
         ((toRealSpectrum d Z).z k - (toRealSpectrum d Z0).z k) =
         (toRealSpectrum d D).z k) := by
  unfold onSphere
  constructor
  · intro h
    have hsp : (toRealSpectrum d X - toRealSpectrum d X0) *
          (toRealSpectrum d X - toRealSpectrum d X0) +
        (toRealSpectrum d Y - toRealSpectrum d Y0) *
          (toRealSpectrum d Y - toRealSpectrum d Y0) +
        (toRealSpectrum d Z - toRealSpectrum d Z0) *
          (toRealSpectrum d Z - toRealSpectrum d Z0) = toRealSpectrum d D := by
      rw [← toRealSpectrum_sub d, ← toRealSpectrum_sub d, ← toRealSpectrum_sub d,
          ← toRealSpectrum_mul d, ← toRealSpectrum_mul d, ← toRealSpectrum_mul d,
          ← toRealSpectrum_add d, ← toRealSpectrum_add d, h]
    exact ⟨congrArg RealSpectrum.rFree hsp,
           congrArg RealSpectrum.rPlus hsp,
           fun hev => congrFun (congrArg RealSpectrum.rMinus hsp) hev,
           fun k => congrFun (congrArg RealSpectrum.z hsp) k⟩
  · rintro ⟨hf, hp, hm, hz⟩
    apply toRealSpectrum_inj d
    rw [toRealSpectrum_add d, toRealSpectrum_add d,
        toRealSpectrum_mul d, toRealSpectrum_mul d, toRealSpectrum_mul d,
        toRealSpectrum_sub d, toRealSpectrum_sub d, toRealSpectrum_sub d]
    exact RealSpectrum.ext hf hp hm hz

/-- Algebraic isomorphism between complex circles {z^2 + w^2 = delta} and
    complex hyperbolas {u * v = delta} on every complex spectral component. -/
theorem complex_circle_eq_hyperbola (z w : Complex F) :
    (z + Complex.I * w) * (z - Complex.I * w) = z * z + w * w := by
  rw [CRing.right_distrib, CRing.mul_sub, CRing.mul_sub]
  have h1 : Complex.I * w * z = z * (Complex.I * w) := by
    rw [CRing.mul_comm]
  have h2 : Complex.I * w * (Complex.I * w) = -(w * w) := by
    rw [CRing.mul_assoc, ← CRing.mul_assoc w Complex.I w, CRing.mul_comm w Complex.I,
        CRing.mul_assoc Complex.I w w, ← CRing.mul_assoc, Complex.I_mul_I,
        CRing.neg_mul, CRing.one_mul]
  rw [h1, h2, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.neg_neg,
      CRing.add_assoc (z * z), ← CRing.add_assoc (-(z * (Complex.I * w))),
      CRing.add_left_neg, CRing.zero_add]

/-- Every complex circle z^2 + w^2 = delta is non-empty (zero sign obstruction). -/
theorem complex_circle_nonempty (delta : Complex F) :
    ∃ z w : Complex F, z * z + w * w = delta := by
  let half : Complex F := Complex.ofReal (CField.inv ((1 : F) + 1))
  let z : Complex F := half * (1 + delta)
  let w : Complex F := (-(Complex.I)) * (half * (1 - delta))
  have h2half : ((1 : Complex F) + 1) * half = 1 := by
    change (Complex.ofReal (1 : F) + Complex.ofReal 1) * Complex.ofReal (CField.inv ((1 : F) + 1)) = 1
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, CField.mul_inv_cancel _ OrderedField.two_ne_zero]
    rfl
  have hIw : Complex.I * w = half * (1 - delta) := by
    change Complex.I * (-(Complex.I) * (half * (1 - delta))) = half * (1 - delta)
    rw [← CRing.mul_assoc, CRing.mul_neg, Complex.I_mul_I, CRing.neg_neg, CRing.one_mul]
  have hu : z + Complex.I * w = 1 := by
    rw [hIw]
    change half * (1 + delta) + half * (1 - delta) = 1
    rw [← CRing.left_distrib, CRing.sub_eq_add_neg, CRing.add_four, CRing.add_right_neg,
        CRing.add_zero, CRing.mul_comm, h2half]
  have hv : z - Complex.I * w = delta := by
    rw [hIw]
    change half * (1 + delta) - half * (1 - delta) = delta
    rw [← CRing.mul_sub, CRing.sub_eq_add_neg (1 : Complex F) delta,
        CRing.sub_eq_add_neg (1 + delta), CRing.neg_add, CRing.neg_neg,
        CRing.add_four, CRing.add_right_neg, CRing.zero_add]
    have hd : delta + delta = ((1 : Complex F) + 1) * delta := by
      rw [CRing.right_distrib, CRing.one_mul]
    rw [hd, CRing.mul_comm half, CRing.mul_assoc, CRing.mul_comm delta half,
        ← CRing.mul_assoc, h2half, CRing.one_mul]
  refine ⟨z, w, ?_⟩
  rw [← complex_circle_eq_hyperbola, hu, hv, CRing.one_mul]

/-! ### Theorem 5: Exact Existence Criterion for Circles and Spheres in F_n(I) -/

theorem circle_nonempty_iff [HasSqrt F] (d : RealCyclotomicData F n) (X0 Y0 D : RN F n) :
    (∃ X Y : RN F n, onCircle X0 Y0 D X Y) ↔
      0 ≤ (toRealSpectrum d D).rFree ∧
      0 ≤ (toRealSpectrum d D).rPlus ∧
      (∀ h : n % 2 = 0, 0 ≤ (toRealSpectrum d D).rMinus h) := by
  constructor
  · rintro ⟨X, Y, hC⟩
    have ⟨hf, hp, hm, _⟩ := (onCircle_iff_spectral d X0 Y0 D X Y).mp hC
    refine ⟨?_, ?_, ?_⟩
    · rw [← hf]; exact OrderedField.add_nonneg (OrderedField.sq_nonneg _) (OrderedField.sq_nonneg _)
    · rw [← hp]; exact OrderedField.add_nonneg (OrderedField.sq_nonneg _) (OrderedField.sq_nonneg _)
    · intro hev; rw [← hm hev]
      exact OrderedField.add_nonneg (OrderedField.sq_nonneg _) (OrderedField.sq_nonneg _)
  · rintro ⟨hf, hp, hm⟩
    let sD := toRealSpectrum d D
    let sX0 := toRealSpectrum d X0
    let sY0 := toRealSpectrum d Y0
    have hcz : ∀ k : Fin (complexSlots n), ∃ p : Complex F × Complex F, p.1 * p.1 + p.2 * p.2 = sD.z k := by
      intro k
      rcases complex_circle_nonempty (sD.z k) with ⟨z, w, hzw⟩
      exact ⟨(z, w), hzw⟩
    let sX : RealSpectrum F n :=
      { rFree := sX0.rFree + HasSqrt.sqrt sD.rFree
        rPlus := sX0.rPlus + HasSqrt.sqrt sD.rPlus
        rMinus := fun h => sX0.rMinus h + HasSqrt.sqrt (sD.rMinus h)
        z := fun k => sX0.z k + (Classical.choose (hcz k)).1 }
    let sY : RealSpectrum F n :=
      { rFree := sY0.rFree
        rPlus := sY0.rPlus
        rMinus := fun h => sY0.rMinus h
        z := fun k => sY0.z k + (Classical.choose (hcz k)).2 }
    refine ⟨ofRealSpectrum d sX, ofRealSpectrum d sY, ?_⟩
    rw [onCircle_iff_spectral d]
    rw [toRealSpectrum_ofRealSpectrum, toRealSpectrum_ofRealSpectrum]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (sX0.rFree + HasSqrt.sqrt sD.rFree - sX0.rFree) *
        (sX0.rFree + HasSqrt.sqrt sD.rFree - sX0.rFree) +
        (sY0.rFree - sY0.rFree) * (sY0.rFree - sY0.rFree) = sD.rFree
      rw [CRing.add_comm sX0.rFree, CRing.add_sub_cancel, CRing.sub_self,
          CRing.zero_mul, CRing.add_zero, HasSqrt.sqrt_sq _ hf]
    · change (sX0.rPlus + HasSqrt.sqrt sD.rPlus - sX0.rPlus) *
        (sX0.rPlus + HasSqrt.sqrt sD.rPlus - sX0.rPlus) +
        (sY0.rPlus - sY0.rPlus) * (sY0.rPlus - sY0.rPlus) = sD.rPlus
      rw [CRing.add_comm sX0.rPlus, CRing.add_sub_cancel, CRing.sub_self,
          CRing.zero_mul, CRing.add_zero, HasSqrt.sqrt_sq _ hp]
    · intro hev
      change (sX0.rMinus hev + HasSqrt.sqrt (sD.rMinus hev) - sX0.rMinus hev) *
        (sX0.rMinus hev + HasSqrt.sqrt (sD.rMinus hev) - sX0.rMinus hev) +
        (sY0.rMinus hev - sY0.rMinus hev) * (sY0.rMinus hev - sY0.rMinus hev) = sD.rMinus hev
      rw [CRing.add_comm (sX0.rMinus hev), CRing.add_sub_cancel, CRing.sub_self,
          CRing.zero_mul, CRing.add_zero, HasSqrt.sqrt_sq _ (hm hev)]
    · intro k
      change (sX0.z k + (Classical.choose (hcz k)).1 - sX0.z k) *
        (sX0.z k + (Classical.choose (hcz k)).1 - sX0.z k) +
        (sY0.z k + (Classical.choose (hcz k)).2 - sY0.z k) *
        (sY0.z k + (Classical.choose (hcz k)).2 - sY0.z k) = sD.z k
      rw [CRing.add_comm (sX0.z k), CRing.add_sub_cancel,
          CRing.add_comm (sY0.z k), CRing.add_sub_cancel]
      exact Classical.choose_spec (hcz k)

theorem sphere_nonempty_iff [HasSqrt F] (d : RealCyclotomicData F n) (X0 Y0 Z0 D : RN F n) :
    (∃ X Y Z : RN F n, onSphere X0 Y0 Z0 D X Y Z) ↔
      0 ≤ (toRealSpectrum d D).rFree ∧
      0 ≤ (toRealSpectrum d D).rPlus ∧
      (∀ h : n % 2 = 0, 0 ≤ (toRealSpectrum d D).rMinus h) := by
  constructor
  · rintro ⟨X, Y, Z, hS⟩
    have ⟨hf, hp, hm, _⟩ := (onSphere_iff_spectral d X0 Y0 Z0 D X Y Z).mp hS
    refine ⟨?_, ?_, ?_⟩
    · rw [← hf]
      exact OrderedField.add_nonneg
        (OrderedField.add_nonneg (OrderedField.sq_nonneg _) (OrderedField.sq_nonneg _))
        (OrderedField.sq_nonneg _)
    · rw [← hp]
      exact OrderedField.add_nonneg
        (OrderedField.add_nonneg (OrderedField.sq_nonneg _) (OrderedField.sq_nonneg _))
        (OrderedField.sq_nonneg _)
    · intro hev; rw [← hm hev]
      exact OrderedField.add_nonneg
        (OrderedField.add_nonneg (OrderedField.sq_nonneg _) (OrderedField.sq_nonneg _))
        (OrderedField.sq_nonneg _)
  · intro hnonneg
    rcases (circle_nonempty_iff d X0 Y0 D).mpr hnonneg with ⟨X, Y, hC⟩
    refine ⟨X, Y, Z0, ?_⟩
    letI : CRing (RN F n) := RN.instCRing d.hn
    unfold onSphere
    have hsub0 : RN.sub Z0 Z0 = RN.zero n := CRing.sub_self Z0
    have hmul0 : RN.mul (RN.zero n) (RN.zero n) = RN.zero n :=
      CRing.zero_mul (R := RN F n) (0 : RN F n)
    rw [hsub0, hmul0]
    exact (CRing.add_zero (R := RN F n) _).trans hC

/-! ### Conic Sections: Parabola, Hyperbola, Ellipse -/

theorem onParabola_unique_Y (hn : 0 < n) (X0 Y0 A X : RN F n) :
    ∃ Y : RN F n, onParabola X0 Y0 A X Y ∧ ∀ Y' : RN F n, onParabola X0 Y0 A X Y' → Y' = Y := by
  letI : CRing (RN F n) := RN.instCRing hn
  let Y := Y0 + A * ((X - X0) * (X - X0))
  refine ⟨Y, ?_, ?_⟩
  · unfold onParabola
    change Y0 + A * ((X - X0) * (X - X0)) - Y0 = A * ((X - X0) * (X - X0))
    rw [CRing.add_comm Y0, CRing.add_sub_cancel]
  · intro Y' hY'
    have h1 : Y' - Y0 = A * ((X - X0) * (X - X0)) := hY'
    have h2 : (Y' - Y0) + Y0 = A * ((X - X0) * (X - X0)) + Y0 := congrArg (· + Y0) h1
    rw [CRing.sub_add_cancel, CRing.add_comm] at h2
    exact h2

theorem onEllipse_iff_unitCircle (hn : 0 < n) (X0 Y0 A B X Y : RN F n)
    (UA UB : RN F n) (hUA : RN.mul A UA = RN.one n) (hUB : RN.mul B UB = RN.one n) :
    onEllipse X0 Y0 A B X Y ↔
      onUnitCircle (RN.mul (RN.sub X X0) UA) (RN.mul (RN.sub Y Y0) UB) := by
  letI : CRing (RN F n) := RN.instCRing hn
  unfold onEllipse onUnitCircle
  have hUA' : A * UA = 1 := hUA
  have hUB' : B * UB = 1 := hUB
  constructor
  · intro hE
    have hE' : B * B * ((X - X0) * (X - X0)) + A * A * ((Y - Y0) * (Y - Y0)) = A * A * (B * B) := hE
    have hmul := congrArg (· * ((UA * UA) * (UB * UB))) hE'
    have hA2 : A * A * (UA * UA) = 1 := by
      rw [← CRing.pow_two, ← CRing.pow_two, ← CRing.mul_pow, hUA', CRing.one_pow]
    have hB2 : B * B * (UB * UB) = 1 := by
      rw [← CRing.pow_two, ← CRing.pow_two, ← CRing.mul_pow, hUB', CRing.one_pow]
    have hRHS : A * A * (B * B) * (UA * UA * (UB * UB)) = 1 := by
      rw [CRing.mul_assoc (A * A), ← CRing.mul_assoc (B * B),
          CRing.mul_comm (B * B) (UA * UA), CRing.mul_assoc (UA * UA),
          ← CRing.mul_assoc (A * A), hA2, CRing.one_mul, hB2]
    have hL1 : B * B * ((X - X0) * (X - X0)) * (UA * UA * (UB * UB)) =
        (X - X0) * UA * ((X - X0) * UA) := by
      have hp : (X - X0) * (X - X0) * (UA * UA) = (X - X0) * UA * ((X - X0) * UA) := by
        rw [← CRing.pow_two, ← CRing.pow_two, ← CRing.mul_pow, CRing.pow_two]
      rw [CRing.mul_assoc (B * B), CRing.mul_comm (B * B), CRing.mul_assoc,
          CRing.mul_comm (UA * UA * (UB * UB)) (B * B),
          ← CRing.mul_assoc (B * B), CRing.mul_comm (B * B) (UA * UA),
          CRing.mul_assoc (UA * UA), hB2, CRing.mul_one, hp]
    have hL2 : A * A * ((Y - Y0) * (Y - Y0)) * (UA * UA * (UB * UB)) =
        (Y - Y0) * UB * ((Y - Y0) * UB) := by
      have hp : (Y - Y0) * (Y - Y0) * (UB * UB) = (Y - Y0) * UB * ((Y - Y0) * UB) := by
        rw [← CRing.pow_two, ← CRing.pow_two, ← CRing.mul_pow, CRing.pow_two]
      rw [CRing.mul_assoc (A * A), CRing.mul_comm (A * A), CRing.mul_assoc,
          CRing.mul_comm (UA * UA * (UB * UB)) (A * A),
          ← CRing.mul_assoc (A * A), hA2, CRing.one_mul, hp]
    rw [CRing.right_distrib, hL1, hL2, hRHS] at hmul
    exact hmul
  · intro hC
    have hC' : (X - X0) * UA * ((X - X0) * UA) + (Y - Y0) * UB * ((Y - Y0) * UB) = 1 := hC
    have hmul := congrArg (· * ((A * A) * (B * B))) hC'
    have hA2 : UA * UA * (A * A) = 1 := by
      rw [CRing.mul_comm, ← CRing.pow_two, ← CRing.pow_two, ← CRing.mul_pow, hUA', CRing.one_pow]
    have hB2 : UB * UB * (B * B) = 1 := by
      rw [CRing.mul_comm, ← CRing.pow_two, ← CRing.pow_two, ← CRing.mul_pow, hUB', CRing.one_pow]
    have hL1 : (X - X0) * UA * ((X - X0) * UA) * (A * A * (B * B)) =
        B * B * ((X - X0) * (X - X0)) := by
      have hp : (X - X0) * UA * ((X - X0) * UA) = (X - X0) * (X - X0) * (UA * UA) := by
        rw [← CRing.pow_two, CRing.mul_pow, CRing.pow_two, CRing.pow_two]
      rw [hp, CRing.mul_assoc, ← CRing.mul_assoc (UA * UA), hA2, CRing.one_mul, CRing.mul_comm]
    have hL2 : (Y - Y0) * UB * ((Y - Y0) * UB) * (A * A * (B * B)) =
        A * A * ((Y - Y0) * (Y - Y0)) := by
      have hp : (Y - Y0) * UB * ((Y - Y0) * UB) = (Y - Y0) * (Y - Y0) * (UB * UB) := by
        rw [← CRing.pow_two, CRing.mul_pow, CRing.pow_two, CRing.pow_two]
      rw [hp, CRing.mul_assoc, CRing.mul_comm (A * A) (B * B), ← CRing.mul_assoc (UB * UB),
          hB2, CRing.one_mul, CRing.mul_comm]
    rw [CRing.right_distrib, hL1, hL2, CRing.one_mul] at hmul
    exact hmul

/-! ### Theorem 6: Sharp Boundedness Dichotomy (n <= 2 vs n >= 3) for Unit Circles and Spheres -/

/-- Coordinatewise boundedness of the unit circle X^2 + Y^2 = 1 in F_n(I)^2. -/
def UnitCircleIsBounded (F : Type u) [OrderedField F] (n : Nat) : Prop :=
  ∃ B : F, ∀ X Y : RN F n, onUnitCircle X Y →
    (-B ≤ X.a0 ∧ X.a0 ≤ B) ∧ (∀ k : Fin n, -B ≤ X.a k ∧ X.a k ≤ B)

/-- Coordinatewise boundedness of the unit sphere X^2 + Y^2 + Z^2 = 1 in F_n(I)^3. -/
def UnitSphereIsBounded (F : Type u) [OrderedField F] (n : Nat) : Prop :=
  ∃ B : F, ∀ X Y Z : RN F n, onUnitSphere X Y Z →
    (-B ≤ X.a0 ∧ X.a0 ≤ B) ∧ (∀ k : Fin n, -B ≤ X.a k ∧ X.a k ≤ B)

/-- Sharp coordinate bounds for n = 1 (classical neutrosophic ring R_1(I) ≅ R × R):
    Every point (X, Y) on X^2 + Y^2 = 1 satisfies |x0| <= 1 and |x1| <= 2. -/
theorem unitCircle_bounded_n1 (X Y : RN F 1) (h : onUnitCircle X Y) :
    (-1 ≤ X.a0 ∧ X.a0 ≤ 1) ∧ (-((1 : F) + 1) ≤ X.a ⟨0, Nat.zero_lt_one⟩ ∧ X.a ⟨0, Nat.zero_lt_one⟩ ≤ (1 : F) + 1) := by
  have hsp := (onCircle_iff_spectral RealCyclotomicData.data1 (RN.zero 1) (RN.zero 1) (RN.one 1) X Y).mp
    (by
      letI : CRing (RN F 1) := RN.instCRing Nat.zero_lt_one
      unfold onCircle
      have hsub0 : ∀ Z : RN F 1, RN.sub Z (RN.zero 1) = Z := fun Z => by
        change Z + -(0 : RN F 1) = Z; rw [CRing.neg_zero, CRing.add_zero]
      rw [hsub0 X, hsub0 Y]; exact h)
  have h1 := toRealSpectrum_one (F := F) RealCyclotomicData.data1
  have h0 := toRealSpectrum_zero (F := F) RealCyclotomicData.data1
  rw [h1, h0] at hsp
  have hfree : X.a0 * X.a0 + Y.a0 * Y.a0 = 1 := by
    have hf := hsp.1
    change (X.a0 - 0) * (X.a0 - 0) + (Y.a0 - 0) * (Y.a0 - 0) = 1 at hf
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hf
    exact hf
  have hplus : (X.a0 + X.a ⟨0, Nat.zero_lt_one⟩) * (X.a0 + X.a ⟨0, Nat.zero_lt_one⟩) +
      (Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩) * (Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩) = 1 := by
    have hp := hsp.2.1
    have hx : (toRealSpectrum RealCyclotomicData.data1 X).rPlus = X.a0 + X.a ⟨0, Nat.zero_lt_one⟩ := by
      unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
      simp only [natSum, Nat.zero_lt_one, dite_true, ite_true, CRing.zero_add]
    have hy : (toRealSpectrum RealCyclotomicData.data1 Y).rPlus = Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩ := by
      unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
      simp only [natSum, Nat.zero_lt_one, dite_true, ite_true, CRing.zero_add]
    rw [hx, hy] at hp
    change ((X.a0 + X.a ⟨0, Nat.zero_lt_one⟩) - 0) * ((X.a0 + X.a ⟨0, Nat.zero_lt_one⟩) - 0) +
      ((Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩) - 0) * ((Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩) - 0) = 1 at hp
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hp
    exact hp
  have hb0 := (OrderedField.bounds_of_sq_add_sq_eq_one hfree).1
  have hbp := (OrderedField.bounds_of_sq_add_sq_eq_one hplus).1
  refine ⟨hb0, ?_, ?_⟩
  · have hneg : -1 ≤ -X.a0 := by
      have := OrderedField.neg_le_neg hb0.2; exact this
    have hsum := OrderedField.add_le_add hbp.1 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero,
        ← CRing.neg_add] at hsum
    exact hsum
  · have hneg : -X.a0 ≤ 1 := by
      have := OrderedField.neg_le_neg hb0.1; rwa [CRing.neg_neg] at this
    have hsum := OrderedField.add_le_add hbp.2 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero] at hsum
    exact hsum

/-- Sharp coordinate bounds for n = 2 (R_2(I) ≅ R × R × R):
    Every point (X, Y) on X^2 + Y^2 = 1 satisfies |x0| <= 1, |x1| <= 1, and |x2| <= 2. -/
theorem unitCircle_bounded_n2 (X Y : RN F 2) (h : onUnitCircle X Y) :
    (-1 ≤ X.a0 ∧ X.a0 ≤ 1) ∧
    (-((1 : F) + 1) ≤ X.a ⟨0, by omega⟩ ∧ X.a ⟨0, by omega⟩ ≤ (1 : F) + 1) ∧
    (-1 ≤ X.a ⟨1, by omega⟩ ∧ X.a ⟨1, by omega⟩ ≤ 1) := by
  have hsp := (onCircle_iff_spectral RealCyclotomicData.data2 (RN.zero 2) (RN.zero 2) (RN.one 2) X Y).mp
    (by
      letI : CRing (RN F 2) := RN.instCRing (by omega)
      unfold onCircle
      have hsub0 : ∀ Z : RN F 2, RN.sub Z (RN.zero 2) = Z := fun Z => by
        change Z + -(0 : RN F 2) = Z; rw [CRing.neg_zero, CRing.add_zero]
      rw [hsub0 X, hsub0 Y]; exact h)
  have h1 := toRealSpectrum_one (F := F) RealCyclotomicData.data2
  have h0 := toRealSpectrum_zero (F := F) RealCyclotomicData.data2
  rw [h1, h0] at hsp
  have hfree : X.a0 * X.a0 + Y.a0 * Y.a0 = 1 := by
    have hf := hsp.1
    change (X.a0 - 0) * (X.a0 - 0) + (Y.a0 - 0) * (Y.a0 - 0) = 1 at hf
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hf
    exact hf
  have hxplus : (toRealSpectrum RealCyclotomicData.data2 X).rPlus =
      (X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩ := by
    unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
    simp only [natSum, CRing.zero_add]
    rfl
  have hyplus : (toRealSpectrum RealCyclotomicData.data2 Y).rPlus =
      (Y.a0 + Y.a ⟨0, by omega⟩) + Y.a ⟨1, by omega⟩ := by
    unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
    simp only [natSum, CRing.zero_add]
    rfl
  have hxminus : (toRealSpectrum RealCyclotomicData.data2 X).rMinus rfl =
      (X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩ := by
    unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
    simp only [natSum, CRing.zero_add]
    rfl
  have hyminus : (toRealSpectrum RealCyclotomicData.data2 Y).rMinus rfl =
      (Y.a0 + Y.a ⟨0, by omega⟩) - Y.a ⟨1, by omega⟩ := by
    unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
    simp only [natSum, CRing.zero_add]
    rfl
  have hplus : ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) *
      ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) +
      ((Y.a0 + Y.a ⟨0, by omega⟩) + Y.a ⟨1, by omega⟩) *
      ((Y.a0 + Y.a ⟨0, by omega⟩) + Y.a ⟨1, by omega⟩) = 1 := by
    have hp := hsp.2.1
    rw [hxplus, hyplus] at hp
    change (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) = 1 at hp
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hp
    exact hp
  have hminus : ((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) *
      ((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) +
      ((Y.a0 + Y.a ⟨0, by omega⟩) - Y.a ⟨1, by omega⟩) *
      ((Y.a0 + Y.a ⟨0, by omega⟩) - Y.a ⟨1, by omega⟩) = 1 := by
    have hm := hsp.2.2.1 rfl
    rw [hxminus, hyminus] at hm
    have hsubz : ∀ a : F, a - 0 = a := fun a => by
      rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero]
    change (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) = 1 at hm
    simp only [hsubz] at hm
    exact hm
  have hb0 := (OrderedField.bounds_of_sq_add_sq_eq_one hfree).1
  have hbp := (OrderedField.bounds_of_sq_add_sq_eq_one hplus).1
  have hbm := (OrderedField.bounds_of_sq_add_sq_eq_one hminus).1
  -- b0 = (rPlus + rMinus) / 2 lies in [-1, 1], and b1 = (rPlus - rMinus) / 2 lies in [-1, 1]
  have h2pos : (0 : F) < (1 : F) + 1 := OrderedField.two_pos
  have hhalf_pos : (0 : F) < CField.inv ((1 : F) + 1) := OrderedField.inv_pos h2pos
  have hhalf_nonneg : (0 : F) ≤ CField.inv ((1 : F) + 1) := OrderedField.le_of_lt hhalf_pos
  have hinv2 : CField.inv ((1 : F) + 1) * ((1 : F) + 1) = 1 :=
    CField.inv_mul_cancel OrderedField.two_ne_zero
  have hb0_cyc_le : -1 ≤ X.a0 + X.a ⟨0, by omega⟩ ∧ X.a0 + X.a ⟨0, by omega⟩ ≤ 1 := by
    have hsum_lo := OrderedField.add_le_add hbp.1 hbm.1
    have hsum_hi := OrderedField.add_le_add hbp.2 hbm.2
    have hsimp : ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) +
        ((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) =
        ((1 : F) + 1) * (X.a0 + X.a ⟨0, by omega⟩) := by
      rw [CRing.sub_eq_add_neg, CRing.add_four, CRing.add_right_neg, CRing.add_zero,
          CRing.right_distrib, CRing.one_mul]
    rw [hsimp] at hsum_lo hsum_hi
    have hlo := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_lo
    have hhi := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_hi
    rw [← CRing.neg_add, CRing.mul_neg, hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hlo
    rw [hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hhi
    exact ⟨hlo, hhi⟩
  have ha1_le : -1 ≤ X.a ⟨1, by omega⟩ ∧ X.a ⟨1, by omega⟩ ≤ 1 := by
    have hneg_lo : -1 ≤ -((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) :=
      OrderedField.neg_le_neg hbm.2
    have hneg_hi : -((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) ≤ 1 := by
      have := OrderedField.neg_le_neg hbm.1; rwa [CRing.neg_neg] at this
    have hsum_lo := OrderedField.add_le_add hbp.1 hneg_lo
    have hsum_hi := OrderedField.add_le_add hbp.2 hneg_hi
    have hsimp : ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) +
        -((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) =
        ((1 : F) + 1) * X.a ⟨1, by omega⟩ := by
      rw [CRing.sub_eq_add_neg, CRing.neg_add, CRing.neg_neg, CRing.add_four,
          CRing.add_right_neg, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
    rw [hsimp] at hsum_lo hsum_hi
    have hlo := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_lo
    have hhi := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_hi
    rw [← CRing.neg_add, CRing.mul_neg, hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hlo
    rw [hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hhi
    exact ⟨hlo, hhi⟩
  refine ⟨hb0, ⟨?_, ?_⟩, ha1_le⟩
  · have hneg : -1 ≤ -X.a0 := OrderedField.neg_le_neg hb0.2
    have hsum := OrderedField.add_le_add hb0_cyc_le.1 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero,
        ← CRing.neg_add] at hsum
    exact hsum
  · have hneg : -X.a0 ≤ 1 := by
      have := OrderedField.neg_le_neg hb0.1; rwa [CRing.neg_neg] at this
    have hsum := OrderedField.add_le_add hb0_cyc_le.2 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero] at hsum
    exact hsum

/-- Sharp coordinate bounds for the unit sphere in R_1(I)^3. -/
theorem unitSphere_bounded_n1 (X Y Z : RN F 1) (h : onUnitSphere X Y Z) :
    (-1 ≤ X.a0 ∧ X.a0 ≤ 1) ∧ (-((1 : F) + 1) ≤ X.a ⟨0, Nat.zero_lt_one⟩ ∧ X.a ⟨0, Nat.zero_lt_one⟩ ≤ (1 : F) + 1) := by
  have hsp := (onSphere_iff_spectral RealCyclotomicData.data1 (RN.zero 1) (RN.zero 1) (RN.zero 1) (RN.one 1) X Y Z).mp
    (by
      letI : CRing (RN F 1) := RN.instCRing Nat.zero_lt_one
      unfold onSphere
      have hsub0 : ∀ W : RN F 1, RN.sub W (RN.zero 1) = W := fun W => by
        change W + -(0 : RN F 1) = W; rw [CRing.neg_zero, CRing.add_zero]
      rw [hsub0 X, hsub0 Y, hsub0 Z]; exact h)
  have h1 := toRealSpectrum_one (F := F) RealCyclotomicData.data1
  have h0 := toRealSpectrum_zero (F := F) RealCyclotomicData.data1
  rw [h1, h0] at hsp
  have hfree : X.a0 * X.a0 + Y.a0 * Y.a0 + Z.a0 * Z.a0 = 1 := by
    have hf := hsp.1
    change (X.a0 - 0) * (X.a0 - 0) + (Y.a0 - 0) * (Y.a0 - 0) + (Z.a0 - 0) * (Z.a0 - 0) = 1 at hf
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hf
    exact hf
  have hplus : (X.a0 + X.a ⟨0, Nat.zero_lt_one⟩) * (X.a0 + X.a ⟨0, Nat.zero_lt_one⟩) +
      (Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩) * (Y.a0 + Y.a ⟨0, Nat.zero_lt_one⟩) +
      (Z.a0 + Z.a ⟨0, Nat.zero_lt_one⟩) * (Z.a0 + Z.a ⟨0, Nat.zero_lt_one⟩) = 1 := by
    have hp := hsp.2.1
    have hval : ∀ W : RN F 1, (toRealSpectrum RealCyclotomicData.data1 W).rPlus =
        W.a0 + W.a ⟨0, Nat.zero_lt_one⟩ := fun W => by
      unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
      simp only [natSum, Nat.zero_lt_one, dite_true, ite_true, CRing.zero_add]
    rw [hval X, hval Y, hval Z] at hp
    change (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) = 1 at hp
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hp
    exact hp
  have hb0 := (OrderedField.bounds_of_three_sq_eq_one hfree).1
  have hbp := (OrderedField.bounds_of_three_sq_eq_one hplus).1
  refine ⟨hb0, ?_, ?_⟩
  · have hneg : -1 ≤ -X.a0 := OrderedField.neg_le_neg hb0.2
    have hsum := OrderedField.add_le_add hbp.1 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero,
        ← CRing.neg_add] at hsum
    exact hsum
  · have hneg : -X.a0 ≤ 1 := by
      have := OrderedField.neg_le_neg hb0.1; rwa [CRing.neg_neg] at this
    have hsum := OrderedField.add_le_add hbp.2 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero] at hsum
    exact hsum

/-- Sharp coordinate bounds for the unit sphere in R_2(I)^3. -/
theorem unitSphere_bounded_n2 (X Y Z : RN F 2) (h : onUnitSphere X Y Z) :
    (-1 ≤ X.a0 ∧ X.a0 ≤ 1) ∧
    (-((1 : F) + 1) ≤ X.a ⟨0, by omega⟩ ∧ X.a ⟨0, by omega⟩ ≤ (1 : F) + 1) ∧
    (-1 ≤ X.a ⟨1, by omega⟩ ∧ X.a ⟨1, by omega⟩ ≤ 1) := by
  have hsp := (onSphere_iff_spectral RealCyclotomicData.data2 (RN.zero 2) (RN.zero 2) (RN.zero 2) (RN.one 2) X Y Z).mp
    (by
      letI : CRing (RN F 2) := RN.instCRing (by omega)
      unfold onSphere
      have hsub0 : ∀ W : RN F 2, RN.sub W (RN.zero 2) = W := fun W => by
        change W + -(0 : RN F 2) = W; rw [CRing.neg_zero, CRing.add_zero]
      rw [hsub0 X, hsub0 Y, hsub0 Z]; exact h)
  have h1 := toRealSpectrum_one (F := F) RealCyclotomicData.data2
  have h0 := toRealSpectrum_zero (F := F) RealCyclotomicData.data2
  rw [h1, h0] at hsp
  have hfree : X.a0 * X.a0 + Y.a0 * Y.a0 + Z.a0 * Z.a0 = 1 := by
    have hf := hsp.1
    change (X.a0 - 0) * (X.a0 - 0) + (Y.a0 - 0) * (Y.a0 - 0) + (Z.a0 - 0) * (Z.a0 - 0) = 1 at hf
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hf
    exact hf
  have hvplus : ∀ W : RN F 2, (toRealSpectrum RealCyclotomicData.data2 W).rPlus =
      (W.a0 + W.a ⟨0, by omega⟩) + W.a ⟨1, by omega⟩ := fun W => by
    unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
    simp only [natSum, CRing.zero_add]; rfl
  have hvminus : ∀ W : RN F 2, (toRealSpectrum RealCyclotomicData.data2 W).rMinus rfl =
      (W.a0 + W.a ⟨0, by omega⟩) - W.a ⟨1, by omega⟩ := fun W => by
    unfold toRealSpectrum RN.toSplitCyclic CyclicRing.coeff
    simp only [natSum, CRing.zero_add]; rfl
  have hplus : ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) *
      ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) +
      ((Y.a0 + Y.a ⟨0, by omega⟩) + Y.a ⟨1, by omega⟩) *
      ((Y.a0 + Y.a ⟨0, by omega⟩) + Y.a ⟨1, by omega⟩) +
      ((Z.a0 + Z.a ⟨0, by omega⟩) + Z.a ⟨1, by omega⟩) *
      ((Z.a0 + Z.a ⟨0, by omega⟩) + Z.a ⟨1, by omega⟩) = 1 := by
    have hp := hsp.2.1
    rw [hvplus X, hvplus Y, hvplus Z] at hp
    change (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) = 1 at hp
    rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero,
        CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero] at hp
    exact hp
  have hminus : ((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) *
      ((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) +
      ((Y.a0 + Y.a ⟨0, by omega⟩) - Y.a ⟨1, by omega⟩) *
      ((Y.a0 + Y.a ⟨0, by omega⟩) - Y.a ⟨1, by omega⟩) +
      ((Z.a0 + Z.a ⟨0, by omega⟩) - Z.a ⟨1, by omega⟩) *
      ((Z.a0 + Z.a ⟨0, by omega⟩) - Z.a ⟨1, by omega⟩) = 1 := by
    have hm := hsp.2.2.1 rfl
    rw [hvminus X, hvminus Y, hvminus Z] at hm
    have hsubz : ∀ a : F, a - 0 = a := fun a => by
      rw [CRing.sub_eq_add_neg, CRing.neg_zero, CRing.add_zero]
    change (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) + (_ - 0) * (_ - 0) = 1 at hm
    simp only [hsubz] at hm
    exact hm
  have hb0 := (OrderedField.bounds_of_three_sq_eq_one hfree).1
  have hbp := (OrderedField.bounds_of_three_sq_eq_one hplus).1
  have hbm := (OrderedField.bounds_of_three_sq_eq_one hminus).1
  have hhalf_nonneg : (0 : F) ≤ CField.inv ((1 : F) + 1) :=
    OrderedField.le_of_lt (OrderedField.inv_pos OrderedField.two_pos)
  have hinv2 : CField.inv ((1 : F) + 1) * ((1 : F) + 1) = 1 :=
    CField.inv_mul_cancel OrderedField.two_ne_zero
  have hb0_cyc_le : -1 ≤ X.a0 + X.a ⟨0, by omega⟩ ∧ X.a0 + X.a ⟨0, by omega⟩ ≤ 1 := by
    have hsum_lo := OrderedField.add_le_add hbp.1 hbm.1
    have hsum_hi := OrderedField.add_le_add hbp.2 hbm.2
    have hsimp : ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) +
        ((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) =
        ((1 : F) + 1) * (X.a0 + X.a ⟨0, by omega⟩) := by
      rw [CRing.sub_eq_add_neg, CRing.add_four, CRing.add_right_neg, CRing.add_zero,
          CRing.right_distrib, CRing.one_mul]
    rw [hsimp] at hsum_lo hsum_hi
    have hlo := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_lo
    have hhi := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_hi
    rw [← CRing.neg_add, CRing.mul_neg, hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hlo
    rw [hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hhi
    exact ⟨hlo, hhi⟩
  have ha1_le : -1 ≤ X.a ⟨1, by omega⟩ ∧ X.a ⟨1, by omega⟩ ≤ 1 := by
    have hneg_lo : -1 ≤ -((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) :=
      OrderedField.neg_le_neg hbm.2
    have hneg_hi : -((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) ≤ 1 := by
      have := OrderedField.neg_le_neg hbm.1; rwa [CRing.neg_neg] at this
    have hsum_lo := OrderedField.add_le_add hbp.1 hneg_lo
    have hsum_hi := OrderedField.add_le_add hbp.2 hneg_hi
    have hsimp : ((X.a0 + X.a ⟨0, by omega⟩) + X.a ⟨1, by omega⟩) +
        -((X.a0 + X.a ⟨0, by omega⟩) - X.a ⟨1, by omega⟩) =
        ((1 : F) + 1) * X.a ⟨1, by omega⟩ := by
      rw [CRing.sub_eq_add_neg, CRing.neg_add, CRing.neg_neg, CRing.add_four,
          CRing.add_right_neg, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
    rw [hsimp] at hsum_lo hsum_hi
    have hlo := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_lo
    have hhi := OrderedField.mul_le_mul_of_nonneg_left hhalf_nonneg hsum_hi
    rw [← CRing.neg_add, CRing.mul_neg, hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hlo
    rw [hinv2, ← CRing.mul_assoc, hinv2, CRing.one_mul] at hhi
    exact ⟨hlo, hhi⟩
  refine ⟨hb0, ⟨?_, ?_⟩, ha1_le⟩
  · have hneg : -1 ≤ -X.a0 := OrderedField.neg_le_neg hb0.2
    have hsum := OrderedField.add_le_add hb0_cyc_le.1 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero,
        ← CRing.neg_add] at hsum
    exact hsum
  · have hneg : -X.a0 ≤ 1 := by
      have := OrderedField.neg_le_neg hb0.1; rwa [CRing.neg_neg] at this
    have hsum := OrderedField.add_le_add hb0_cyc_le.2 hneg
    rw [CRing.add_comm X.a0, CRing.add_assoc, CRing.add_right_neg, CRing.add_zero] at hsum
    exact hsum

/-- Unboundedness of the unit circle X^2 + Y^2 = 1 for EVERY n >= 3:
    For every bound M in F, there exists an explicit point (X, Y) on X^2 + Y^2 = 1
    whose I_n-coordinate strictly exceeds M. -/
theorem unitCircle_unbounded_ge3 (d : RealCyclotomicData F n) (hn3 : 3 ≤ n) (M : F) :
    ∃ X Y : RN F n, onUnitCircle X Y ∧ M < X.a ⟨0, d.hn⟩ := by
  have hc1 : 0 < complexSlots n := by unfold complexSlots; omega
  have hMpos_ex : ∃ Mpos : F, M ≤ Mpos ∧ 0 ≤ Mpos := by
    rcases OrderedField.le_total 0 M with h0 | h0
    · exact ⟨M, OrderedField.le_refl M, h0⟩
    · exact ⟨0, h0, OrderedField.le_refl 0⟩
  rcases hMpos_ex with ⟨Mpos, hMle, hMpos⟩
  let two : F := (1 : F) + 1
  let three : F := two + 1
  let t : F := CRing.natCast n * Mpos + three
  have h3pos : (0 : F) < three := OrderedField.add_pos OrderedField.two_pos OrderedField.zero_lt_one
  have htpos : (0 : F) < t :=
    OrderedField.add_pos_of_nonneg_of_pos
      (OrderedField.mul_nonneg _ _ (OrderedField.le_of_lt (OrderedField.natCast_pos d.hn)) hMpos)
      h3pos
  have htne : t ≠ 0 := (OrderedField.ne_of_lt htpos).symm
  have htinv_pos : (0 : F) < CField.inv t := OrderedField.inv_pos htpos
  let half : F := CField.inv two
  let ch : F := half * (t + CField.inv t)
  let sh : F := half * (t - CField.inv t)
  -- Construct spectral coordinates: 1 on all slots except k = 0 complex slot where (ch, i*sh)
  let sX : RealSpectrum F n :=
    { rFree := 1
      rPlus := 1
      rMinus := fun _ => 1
      z := fun k => if k.val = 0 then ⟨ch, 0⟩ else 1 }
  let sY : RealSpectrum F n :=
    { rFree := 0
      rPlus := 0
      rMinus := fun _ => 0
      z := fun k => if k.val = 0 then ⟨0, sh⟩ else 0 }
  let X := ofRealSpectrum d sX
  let Y := ofRealSpectrum d sY
  have hch_sh : Complex.mk ch 0 * Complex.mk ch 0 + Complex.mk 0 sh * Complex.mk 0 sh = 1 := by
    have hsq : ch * ch - sh * sh = 1 := by
      have hfac : ch * ch - sh * sh = (ch + sh) * (ch - sh) := by
        rw [CRing.right_distrib, CRing.mul_sub, CRing.mul_sub,
            CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.sub_eq_add_neg,
            CRing.mul_comm sh ch, CRing.add_assoc (ch * ch),
            ← CRing.add_assoc (-(ch * sh)), CRing.add_left_neg, CRing.zero_add]
      have h2h : two * half = 1 := CField.mul_inv_cancel two OrderedField.two_ne_zero
      have hplus : ch + sh = t := by
        change half * (t + CField.inv t) + half * (t - CField.inv t) = t
        rw [← CRing.left_distrib, CRing.sub_eq_add_neg, CRing.add_four, CRing.add_right_neg,
            CRing.add_zero]
        have h2t : t + t = two * t := by rw [CRing.right_distrib, CRing.one_mul]
        rw [h2t, ← CRing.mul_assoc, CRing.mul_comm half two, h2h, CRing.one_mul]
      have hminus : ch - sh = CField.inv t := by
        change half * (t + CField.inv t) - half * (t - CField.inv t) = CField.inv t
        rw [← CRing.mul_sub, CRing.sub_eq_add_neg t (CField.inv t),
            CRing.sub_eq_add_neg (t + CField.inv t), CRing.neg_add, CRing.neg_neg,
            CRing.add_four, CRing.add_right_neg, CRing.zero_add]
        have h2ti : CField.inv t + CField.inv t = two * CField.inv t := by
          rw [CRing.right_distrib, CRing.one_mul]
        rw [h2ti, ← CRing.mul_assoc, CRing.mul_comm half two, h2h, CRing.one_mul]
      rw [hfac, hplus, hminus, CField.mul_inv_cancel t htne]
    apply Complex.ext
    · change (ch * ch - 0 * 0) + (0 * 0 - sh * sh) = 1
      rw [CRing.zero_mul, CRing.sub_eq_add_neg (ch * ch), CRing.neg_zero, CRing.add_zero,
          CRing.sub_eq_add_neg 0, CRing.zero_add, ← CRing.sub_eq_add_neg]
      exact hsq
    · change (ch * 0 + 0 * ch) + (0 * sh + sh * 0) = 0
      rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add,
          CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.zero_add]
  have hon : onUnitCircle X Y := by
    unfold onUnitCircle
    apply toRealSpectrum_inj d
    rw [toRealSpectrum_add d, toRealSpectrum_mul d, toRealSpectrum_mul d,
        toRealSpectrum_ofRealSpectrum, toRealSpectrum_ofRealSpectrum, toRealSpectrum_one]
    apply RealSpectrum.ext
    · change (1 : F) * 1 + 0 * 0 = 1
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
    · change (1 : F) * 1 + 0 * 0 = 1
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
    · intro _
      change (1 : F) * 1 + 0 * 0 = 1
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
    · intro k
      change sX.z k * sX.z k + sY.z k * sY.z k = 1
      unfold sX sY
      by_cases hk0 : k.val = 0
      · simp only [hk0, ite_true]; exact hch_sh
      · simp only [hk0, ite_false, CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  -- Now compute X.a ⟨0, d.hn⟩ = (t + t^-1 - 2) / n > M!
  have hsum_re :
      (natSum (fun k => fullDFT sX k * Complex.conj (CRing.pow d.ζ (k * 0))) n).re =
      CRing.natCast n + (t + CField.inv t - two) := by
    have hsimp :
        natSum (fun k => fullDFT sX k * Complex.conj (CRing.pow d.ζ (k * 0))) n =
        natSum (fun k => fullDFT sX k) n := by
      apply natSum_congr; intro k _
      rw [Nat.mul_zero, CRing.pow_zero, Complex.conj_one, CRing.mul_one]
    rw [hsimp, natSum_re]
    -- Each term (fullDFT sX k).re is 1 EXCEPT at k = 1 and k = n - 1 where it is ch!
    have hterm : ∀ k, k < n →
        (fullDFT sX k).re = (1 : F) +
          (if k = 1 then ch - 1 else 0) + (if k = n - 1 then ch - 1 else 0) := by
      intro k hk
      unfold fullDFT
      by_cases hk0 : k = 0
      · subst hk0
        have hne1 : (0 : Nat) ≠ 1 := by omega
        have hnen : (0 : Nat) ≠ n - 1 := by omega
        simp only [dite_true, hne1, hnen, ite_false, CRing.add_zero]
        rfl
      · simp only [hk0, dite_false]
        by_cases hk1 : k ≤ complexSlots n
        · simp only [hk1, dite_true]
          have hnen : k ≠ n - 1 := by unfold complexSlots at hk1; omega
          by_cases hke1 : k = 1
          · subst hke1
            have h0 : (1 : Nat) - 1 = 0 := rfl
            simp only [ite_true, hnen, ite_false, CRing.add_zero]
            change ch = 1 + (ch - 1)
            rw [CRing.add_comm, CRing.sub_add_cancel]
          · have hne0 : k - 1 ≠ 0 := by omega
            simp only [hke1, hnen, ite_false, CRing.add_zero]
            change (if k - 1 = 0 then (⟨ch, 0⟩ : Complex F) else 1).re = 1
            simp only [hne0, ite_false]; rfl
        · simp only [hk1, dite_false]
          by_cases hev : n % 2 = 0 ∧ 2 * k = n
          · have hke1 : k ≠ 1 := by omega
            have hnen : k ≠ n - 1 := by omega
            simp only [hev, hke1, hnen, ite_false, CRing.add_zero]
            rfl
          · simp only [hev, dite_false, hk, dite_true]
            have hke1 : k ≠ 1 := by unfold complexSlots at hk1; omega
            by_cases hkn : k = n - 1
            · subst hkn
              have h0 : n - (n - 1) - 1 = 0 := by omega
              simp only [hke1, ite_false, ite_true, CRing.add_zero]
              change ((if n - (n - 1) - 1 = 0 then (⟨ch, 0⟩ : Complex F) else 1).conj).re = 1 + (ch - 1)
              simp only [h0, ite_true]
              change ch = 1 + (ch - 1)
              rw [CRing.add_comm, CRing.sub_add_cancel]
            · have hne0 : n - k - 1 ≠ 0 := by omega
              simp only [hke1, hkn, ite_false, CRing.add_zero]
              change ((if n - k - 1 = 0 then (⟨ch, 0⟩ : Complex F) else 1).conj).re = 1
              simp only [hne0, ite_false]; rfl
    rw [natSum_congr hterm, natSum_add, natSum_add, natSum_const, CRing.mul_one]
    have hdel1 : natSum (fun k => if k = 1 then ch - 1 else 0) n = ch - 1 := by
      rw [natSum_delta (by omega : 1 < n) (fun j _ hne => by simp only [hne, ite_false])]
      simp only [ite_true]
    have hdel2 : natSum (fun k => if k = n - 1 then ch - 1 else 0) n = ch - 1 := by
      rw [natSum_delta (by omega : n - 1 < n) (fun j _ hne => by simp only [hne, ite_false])]
      simp only [ite_true]
    rw [hdel1, hdel2, CRing.add_assoc]
    congr 1
    have h2ch : (ch - 1) + (ch - 1) = two * ch - two := by
      rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.add_four,
          ← CRing.neg_add, ← CRing.sub_eq_add_neg]
      have h2c : ch + ch = two * ch := by rw [CRing.right_distrib, CRing.one_mul]
      rw [h2c]; rfl
    have h2ch_val : two * ch = t + CField.inv t := by
      change two * (half * (t + CField.inv t)) = t + CField.inv t
      rw [← CRing.mul_assoc, CField.mul_inv_cancel two OrderedField.two_ne_zero, CRing.one_mul]
    rw [h2ch, h2ch_val]
  have hXa0 : X.a ⟨0, d.hn⟩ = CField.inv (CRing.natCast n) * (t + CField.inv t - two) := by
    change CField.inv (CRing.natCast n) *
      (natSum (fun k => fullDFT sX k * Complex.conj (CRing.pow d.ζ (k * 0))) n).re - 1 = _
    rw [hsum_re, CRing.left_distrib,
        CField.inv_mul_cancel (OrderedField.natCast_ne_zero d.hn),
        CRing.add_comm (1 : F), CRing.add_sub_cancel]
  refine ⟨X, Y, hon, ?_⟩
  rw [hXa0]
  have hnum_gt : CRing.natCast n * Mpos < t + CField.inv t - two := by
    have hsub : t - two = CRing.natCast n * Mpos + 1 := by
      change (CRing.natCast n * Mpos + (two + 1)) - two = CRing.natCast n * Mpos + 1
      rw [CRing.sub_eq_add_neg, CRing.add_assoc, CRing.add_assoc,
          CRing.add_comm (1 : F) (-two), ← CRing.add_assoc two, CRing.add_right_neg,
          CRing.zero_add]
    have heq : t + CField.inv t - two = (t - two) + CField.inv t := by
      rw [CRing.sub_eq_add_neg, CRing.sub_eq_add_neg, CRing.add_assoc,
          CRing.add_comm (CField.inv t) (-two), ← CRing.add_assoc]
    rw [heq, hsub, CRing.add_assoc]
    have hpos : (0 : F) < 1 + CField.inv t :=
      OrderedField.add_pos OrderedField.zero_lt_one htinv_pos
    have hlt := OrderedField.add_lt_add_left (CRing.natCast n * Mpos) hpos
    rwa [CRing.add_zero] at hlt
  have hinvn_pos : (0 : F) < CField.inv (CRing.natCast n) :=
    OrderedField.inv_pos (OrderedField.natCast_pos d.hn)
  have hmul_gt := OrderedField.mul_lt_mul_of_pos_left hinvn_pos hnum_gt
  rw [← CRing.mul_assoc, CField.inv_mul_cancel (OrderedField.natCast_ne_zero d.hn),
      CRing.one_mul] at hmul_gt
  exact OrderedField.lt_of_le_of_lt hMle hmul_gt

/-- Unboundedness of the unit sphere X^2 + Y^2 + Z^2 = 1 for EVERY n >= 3. -/
theorem unitSphere_unbounded_ge3 (d : RealCyclotomicData F n) (hn3 : 3 ≤ n) (M : F) :
    ∃ X Y Z : RN F n, onUnitSphere X Y Z ∧ M < X.a ⟨0, d.hn⟩ := by
  rcases unitCircle_unbounded_ge3 d hn3 M with ⟨X, Y, hC, hgt⟩
  refine ⟨X, Y, RN.zero n, ?_, hgt⟩
  letI : CRing (RN F n) := RN.instCRing d.hn
  unfold onUnitSphere
  have hmul0 : RN.mul (RN.zero n) (RN.zero n) = RN.zero n :=
      CRing.zero_mul (R := RN F n) (0 : RN F n)
  rw [hmul0]
  exact (CRing.add_zero (R := RN F n) _).trans hC

/-- Master Theorem 6a (Unit Circle Boundedness Dichotomy):
    The unit circle X^2 + Y^2 = 1 in F_n(I)^2 is coordinatewise bounded iff n <= 2. -/
theorem unitCircle_bounded_dichotomy (d : RealCyclotomicData F n) :
    UnitCircleIsBounded F n ↔ n ≤ 2 := by
  constructor
  · intro ⟨B, hB⟩
    by_cases hle : n ≤ 2
    · exact hle
    · exfalso
      have hn3 : 3 ≤ n := by omega
      rcases unitCircle_unbounded_ge3 d hn3 B with ⟨X, Y, hC, hgt⟩
      have hleB := ((hB X Y hC).2 ⟨0, d.hn⟩).2
      exact OrderedField.not_le_of_lt hgt hleB
  · intro hle
    have hcases : n = 1 ∨ n = 2 := by have := d.hn; omega
    rcases hcases with rfl | rfl
    · refine ⟨(1 : F) + 1, ?_⟩
      intro X Y hC
      have ⟨hb0, hb1⟩ := unitCircle_bounded_n1 X Y hC
      have h12 : (1 : F) ≤ (1 : F) + 1 := by
        have := OrderedField.add_le_add_left 0 1 (1 : F) (OrderedField.le_of_lt OrderedField.zero_lt_one)
        rwa [CRing.add_zero] at this
      have hn12 : -((1 : F) + 1) ≤ -1 := OrderedField.neg_le_neg h12
      refine ⟨⟨OrderedField.le_trans _ _ _ hn12 hb0.1, OrderedField.le_trans _ _ _ hb0.2 h12⟩, ?_⟩
      intro k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hk]; exact hb1
    · refine ⟨(1 : F) + 1, ?_⟩
      intro X Y hC
      have ⟨hb0, hb1, hb2⟩ := unitCircle_bounded_n2 X Y hC
      have h12 : (1 : F) ≤ (1 : F) + 1 := by
        have := OrderedField.add_le_add_left 0 1 (1 : F) (OrderedField.le_of_lt OrderedField.zero_lt_one)
        rwa [CRing.add_zero] at this
      have hn12 : -((1 : F) + 1) ≤ -1 := OrderedField.neg_le_neg h12
      refine ⟨⟨OrderedField.le_trans _ _ _ hn12 hb0.1, OrderedField.le_trans _ _ _ hb0.2 h12⟩, ?_⟩
      intro k
      have hk : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
        rcases k with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hk with rfl | rfl
      · exact hb1
      · exact ⟨OrderedField.le_trans _ _ _ hn12 hb2.1, OrderedField.le_trans _ _ _ hb2.2 h12⟩

/-- Master Theorem 6b (Unit Sphere Boundedness Dichotomy):
    The unit sphere X^2 + Y^2 + Z^2 = 1 in F_n(I)^3 is coordinatewise bounded iff n <= 2. -/
theorem unitSphere_bounded_dichotomy (d : RealCyclotomicData F n) :
    UnitSphereIsBounded F n ↔ n ≤ 2 := by
  constructor
  · intro ⟨B, hB⟩
    by_cases hle : n ≤ 2
    · exact hle
    · exfalso
      have hn3 : 3 ≤ n := by omega
      rcases unitSphere_unbounded_ge3 d hn3 B with ⟨X, Y, Z, hS, hgt⟩
      have hleB := ((hB X Y Z hS).2 ⟨0, d.hn⟩).2
      exact OrderedField.not_le_of_lt hgt hleB
  · intro hle
    have hcases : n = 1 ∨ n = 2 := by have := d.hn; omega
    rcases hcases with rfl | rfl
    · refine ⟨(1 : F) + 1, ?_⟩
      intro X Y Z hS
      have ⟨hb0, hb1⟩ := unitSphere_bounded_n1 X Y Z hS
      have h12 : (1 : F) ≤ (1 : F) + 1 := by
        have := OrderedField.add_le_add_left 0 1 (1 : F) (OrderedField.le_of_lt OrderedField.zero_lt_one)
        rwa [CRing.add_zero] at this
      have hn12 : -((1 : F) + 1) ≤ -1 := OrderedField.neg_le_neg h12
      refine ⟨⟨OrderedField.le_trans _ _ _ hn12 hb0.1, OrderedField.le_trans _ _ _ hb0.2 h12⟩, ?_⟩
      intro k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hk]; exact hb1
    · refine ⟨(1 : F) + 1, ?_⟩
      intro X Y Z hS
      have ⟨hb0, hb1, hb2⟩ := unitSphere_bounded_n2 X Y Z hS
      have h12 : (1 : F) ≤ (1 : F) + 1 := by
        have := OrderedField.add_le_add_left 0 1 (1 : F) (OrderedField.le_of_lt OrderedField.zero_lt_one)
        rwa [CRing.add_zero] at this
      have hn12 : -((1 : F) + 1) ≤ -1 := OrderedField.neg_le_neg h12
      refine ⟨⟨OrderedField.le_trans _ _ _ hn12 hb0.1, OrderedField.le_trans _ _ _ hb0.2 h12⟩, ?_⟩
      intro k
      have hk : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
        rcases k with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hk with rfl | rfl
      · exact hb1
      · exact ⟨OrderedField.le_trans _ _ _ hn12 hb2.1, OrderedField.le_trans _ _ _ hb2.2 h12⟩

end Geometry

end CyclicNeutrosophicGeometry

#print axioms CyclicNeutrosophicGeometry.RN.toSplitCyclic_mul
#print axioms CyclicNeutrosophicGeometry.ofRealSpectrum_toRealSpectrum
#print axioms CyclicNeutrosophicGeometry.toRealSpectrum_ofRealSpectrum
#print axioms CyclicNeutrosophicGeometry.toRealSpectrum_mul
#print axioms CyclicNeutrosophicGeometry.two_lines_unique_intersection
#print axioms CyclicNeutrosophicGeometry.complex_circle_eq_hyperbola
#print axioms CyclicNeutrosophicGeometry.circle_nonempty_iff
#print axioms CyclicNeutrosophicGeometry.sphere_nonempty_iff
#print axioms CyclicNeutrosophicGeometry.onEllipse_iff_unitCircle
#print axioms CyclicNeutrosophicGeometry.unitCircle_bounded_dichotomy
#print axioms CyclicNeutrosophicGeometry.unitSphere_bounded_dichotomy
