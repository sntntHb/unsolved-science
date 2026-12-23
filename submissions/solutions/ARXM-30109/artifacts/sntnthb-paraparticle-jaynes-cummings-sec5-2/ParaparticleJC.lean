/-
  ARXM-30109 (Section 5.2 of K. Kanakoglou, arXiv:1210.2348):
  Exact Spectral Decomposition, Hidden u(1|1) Supersymmetry, and Dynamical Dichotomy
  of Paraparticle Jaynes-Cummings Hamiltonians on P_BF^(1,1), P_FB^(1,1), SCR^(1,1), SAR^(1,1).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace ParaparticleJC

/-! ### 1. Commutative Rings with 1/2 -/

class CommRingHalf (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  half : K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_half : mul (add one one) half = one

section CommRingHalfLemmas
variable {K : Type u} [CommRingHalf K]

instance : Zero K := ⟨CommRingHalf.zero⟩
instance : One K := ⟨CommRingHalf.one⟩
instance : Add K := ⟨CommRingHalf.add⟩
instance : Mul K := ⟨CommRingHalf.mul⟩
instance : Neg K := ⟨CommRingHalf.neg⟩
instance : Sub K := ⟨fun a b => a + (-b)⟩

def halfK : K := CommRingHalf.half

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

theorem k_add_assoc (a b c : K) : (a + b) + c = a + (b + c) := CommRingHalf.add_assoc a b c
theorem k_zero_add (a : K) : 0 + a = a := CommRingHalf.zero_add a
theorem k_add_comm (a b : K) : a + b = b + a := CommRingHalf.add_comm a b
theorem k_add_left_neg (a : K) : -a + a = 0 := CommRingHalf.add_left_neg a
theorem k_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := CommRingHalf.mul_assoc a b c
theorem k_one_mul (a : K) : 1 * a = a := CommRingHalf.one_mul a
theorem k_mul_comm (a b : K) : a * b = b * a := CommRingHalf.mul_comm a b
theorem k_left_distrib (a b c : K) : a * (b + c) = a * b + a * c := CommRingHalf.left_distrib a b c
theorem k_two_mul_half : ((1 : K) + 1) * halfK = 1 := CommRingHalf.two_mul_half

theorem k_add_zero (a : K) : a + 0 = a := by
  rw [k_add_comm, k_zero_add]

theorem k_add_right_neg (a : K) : a + (-a) = 0 := by
  rw [k_add_comm, k_add_left_neg]

theorem k_mul_one (a : K) : a * 1 = a := by
  rw [k_mul_comm, k_one_mul]

theorem k_right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [k_mul_comm, k_left_distrib, k_mul_comm c a, k_mul_comm c b]

theorem k_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => -a + x) h
  rw [← k_add_assoc, ← k_add_assoc, k_add_left_neg, k_zero_add, k_zero_add] at h1
  exact h1

theorem k_neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply k_add_left_cancel (a := a)
  rw [k_add_right_neg, h]

theorem k_neg_zero : -(0 : K) = 0 := by
  exact k_neg_eq_of_add_eq_zero (k_zero_add 0)

theorem k_neg_neg (a : K) : -(-a) = a := by
  exact k_neg_eq_of_add_eq_zero (k_add_left_neg a)

theorem k_neg_add (a b : K) : -(a + b) = -a + -b := by
  apply k_neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [k_add_assoc, ← k_add_assoc b (-a), k_add_comm b (-a), k_add_assoc (-a) b, ← k_add_assoc]
    _ = 0 + 0 := by rw [k_add_right_neg, k_add_right_neg]
    _ = 0 := k_zero_add 0

theorem k_mul_zero (a : K) : a * 0 = 0 := by
  apply k_add_left_cancel (a := a * 0)
  rw [← k_left_distrib, k_zero_add, k_add_zero]

theorem k_zero_mul (a : K) : 0 * a = 0 := by
  rw [k_mul_comm, k_mul_zero]

theorem k_mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply k_neg_eq_of_add_eq_zero
  rw [← k_left_distrib, k_add_right_neg, k_mul_zero]

theorem k_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [k_mul_comm, k_mul_neg, k_mul_comm]

theorem k_neg_one_mul (a : K) : (-1) * a = -a := by
  rw [k_neg_mul, k_one_mul]

theorem k_neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [k_neg_mul, k_mul_neg, k_neg_neg]

theorem k_sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl

theorem k_sub_self (a : K) : a - a = 0 := k_add_right_neg a

theorem k_half_add_half : (halfK : K) + halfK = 1 := by
  calc (halfK : K) + halfK = 1 * halfK + 1 * halfK := by rw [k_one_mul]
    _ = (1 + 1) * halfK := by rw [← k_right_distrib]
    _ = 1 := k_two_mul_half

theorem k_half_mul_two : halfK * ((1 : K) + 1) = 1 := by
  rw [k_mul_comm, k_two_mul_half]

theorem k_ofNat_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => simp [ofNatK, k_add_zero]
  | succ n ih =>
    change ofNatK (m + n) + 1 = ofNatK m + (ofNatK n + 1)
    rw [ih, k_add_assoc]

theorem k_ofNat_mul (m n : Nat) : (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
  induction n with
  | zero => simp [ofNatK, k_mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, k_ofNat_add, ih]
    change ofNatK m * ofNatK n + ofNatK m = ofNatK m * (ofNatK n + 1)
    rw [k_left_distrib, k_mul_one]

end CommRingHalfLemmas

/-! ### 2. Associative K-Algebras, Commutators, Anticommutators, Graded Leibniz Rules -/

class AssocRing (A : Type v) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  neg : A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  zero_add : ∀ x : A, add zero x = x
  add_comm : ∀ x y : A, add x y = add y x
  add_left_neg : ∀ x : A, add (neg x) x = zero
  mul_assoc : ∀ x y z : A, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : A, mul one x = x
  mul_one : ∀ x : A, mul x one = x
  left_distrib : ∀ x y z : A, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z : A, mul (add x y) z = add (mul x z) (mul y z)

class KAlgebra (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] where
  smul : K → A → A
  smul_add : ∀ (c : K) (x y : A), smul c (AssocRing.add x y) = AssocRing.add (smul c x) (smul c y)
  add_smul : ∀ (c d : K) (x : A), smul (c + d) x = AssocRing.add (smul c x) (smul d x)
  mul_smul : ∀ (c d : K) (x : A), smul (c * d) x = smul c (smul d x)
  one_smul : ∀ x : A, smul (1 : K) x = x
  smul_mul_assoc : ∀ (c : K) (x y : A), AssocRing.mul (smul c x) y = smul c (AssocRing.mul x y)
  mul_smul_comm : ∀ (c : K) (x y : A), AssocRing.mul x (smul c y) = smul c (AssocRing.mul x y)

section AssocAlgLemmas
variable {K : Type u} [CommRingHalf K] {A : Type v} [AssocRing A] [KAlgebra K A]

instance : Zero A := ⟨AssocRing.zero⟩
instance : One A := ⟨AssocRing.one⟩
instance : Add A := ⟨AssocRing.add⟩
instance : Mul A := ⟨AssocRing.mul⟩
instance : Neg A := ⟨AssocRing.neg⟩
instance : Sub A := ⟨fun x y => x + (-y)⟩

def smulA (c : K) (x : A) : A := KAlgebra.smul c x
infixr:73 " •ₐ " => smulA

def comm (x y : A) : A := x * y - y * x
def anticomm (x y : A) : A := x * y + y * x

theorem a_add_assoc (x y z : A) : (x + y) + z = x + (y + z) := AssocRing.add_assoc x y z
theorem a_zero_add (x : A) : 0 + x = x := AssocRing.zero_add x
theorem a_add_comm (x y : A) : x + y = y + x := AssocRing.add_comm x y
theorem a_add_left_neg (x : A) : -x + x = 0 := AssocRing.add_left_neg x
theorem a_mul_assoc (x y z : A) : (x * y) * z = x * (y * z) := AssocRing.mul_assoc x y z
theorem a_one_mul (x : A) : 1 * x = x := AssocRing.one_mul x
theorem a_mul_one (x : A) : x * 1 = x := AssocRing.mul_one x
theorem a_left_distrib (x y z : A) : x * (y + z) = x * y + x * z := AssocRing.left_distrib x y z
theorem a_right_distrib (x y z : A) : (x + y) * z = x * z + y * z := AssocRing.right_distrib x y z
theorem a_smul_add (c : K) (x y : A) : c •ₐ (x + y) = c •ₐ x + c •ₐ y := KAlgebra.smul_add c x y
theorem a_add_smul (c d : K) (x : A) : (c + d) •ₐ x = c •ₐ x + d •ₐ x := KAlgebra.add_smul c d x
theorem a_mul_smul (c d : K) (x : A) : (c * d) •ₐ x = c •ₐ (d •ₐ x) := KAlgebra.mul_smul c d x
theorem a_one_smul (x : A) : (1 : K) •ₐ x = x := KAlgebra.one_smul x
theorem a_smul_mul (c : K) (x y : A) : (c •ₐ x) * y = c •ₐ (x * y) := KAlgebra.smul_mul_assoc c x y
theorem a_mul_smul_comm (c : K) (x y : A) : x * (c •ₐ y) = c •ₐ (x * y) := KAlgebra.mul_smul_comm c x y

theorem a_add_zero (x : A) : x + 0 = x := by rw [a_add_comm, a_zero_add]
theorem a_add_right_neg (x : A) : x + (-x) = 0 := by rw [a_add_comm, a_add_left_neg]

theorem a_add_left_cancel {x y z : A} (h : x + y = x + z) : y = z := by
  have h1 : (-x) + (x + y) = (-x) + (x + z) := congrArg (fun w => -x + w) h
  rw [← a_add_assoc, ← a_add_assoc, a_add_left_neg, a_zero_add, a_zero_add] at h1
  exact h1

theorem a_neg_eq_of_add_eq_zero {x y : A} (h : x + y = 0) : -x = y := by
  apply a_add_left_cancel (x := x)
  rw [a_add_right_neg, h]

theorem a_neg_zero : -(0 : A) = 0 := a_neg_eq_of_add_eq_zero (a_zero_add 0)
theorem a_neg_neg (x : A) : -(-x) = x := a_neg_eq_of_add_eq_zero (a_add_left_neg x)

theorem a_neg_add (x y : A) : -(x + y) = -x + -y := by
  apply a_neg_eq_of_add_eq_zero
  calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
        rw [a_add_assoc, ← a_add_assoc y (-x), a_add_comm y (-x), a_add_assoc (-x) y, ← a_add_assoc]
    _ = 0 + 0 := by rw [a_add_right_neg, a_add_right_neg]
    _ = 0 := a_zero_add 0

theorem a_mul_zero (x : A) : x * 0 = 0 := by
  apply a_add_left_cancel (x := x * 0)
  rw [← a_left_distrib, a_zero_add, a_add_zero]

theorem a_zero_mul (x : A) : 0 * x = 0 := by
  apply a_add_left_cancel (x := 0 * x)
  rw [← a_right_distrib, a_zero_add, a_add_zero]

theorem a_mul_neg (x y : A) : x * (-y) = -(x * y) := by
  symm; apply a_neg_eq_of_add_eq_zero
  rw [← a_left_distrib, a_add_right_neg, a_mul_zero]

theorem a_neg_mul (x y : A) : (-x) * y = -(x * y) := by
  symm; apply a_neg_eq_of_add_eq_zero
  rw [← a_right_distrib, a_add_right_neg, a_zero_mul]

theorem a_smul_zero (c : K) : c •ₐ (0 : A) = 0 := by
  apply a_add_left_cancel (x := c •ₐ (0 : A))
  rw [← a_smul_add, a_zero_add, a_add_zero]

theorem a_zero_smul (x : A) : (0 : K) •ₐ x = 0 := by
  apply a_add_left_cancel (x := (0 : K) •ₐ x)
  rw [← a_add_smul, k_zero_add, a_add_zero]

theorem a_neg_smul (c : K) (x : A) : (-c) •ₐ x = -(c •ₐ x) := by
  symm; apply a_neg_eq_of_add_eq_zero
  rw [← a_add_smul, k_add_right_neg, a_zero_smul]

theorem a_smul_neg (c : K) (x : A) : c •ₐ (-x) = -(c •ₐ x) := by
  symm; apply a_neg_eq_of_add_eq_zero
  rw [← a_smul_add, a_add_right_neg, a_smul_zero]

theorem a_sub_eq_add_neg (x y : A) : x - y = x + (-y) := rfl
theorem a_sub_self (x : A) : x - x = 0 := a_add_right_neg x
theorem a_sub_zero (x : A) : x - 0 = x := by rw [a_sub_eq_add_neg, a_neg_zero, a_add_zero]
theorem a_zero_sub (x : A) : 0 - x = -x := by rw [a_sub_eq_add_neg, a_zero_add]

theorem a_left_sub (x y z : A) : x * (y - z) = x * y - x * z := by
  rw [a_sub_eq_add_neg, a_left_distrib, a_mul_neg, ← a_sub_eq_add_neg]

theorem a_right_sub (x y z : A) : (x - y) * z = x * z - y * z := by
  rw [a_sub_eq_add_neg, a_right_distrib, a_neg_mul, ← a_sub_eq_add_neg]

theorem a_smul_sub (c : K) (x y : A) : c •ₐ (x - y) = c •ₐ x - c •ₐ y := by
  rw [a_sub_eq_add_neg, a_smul_add, a_smul_neg, ← a_sub_eq_add_neg]

theorem a_sub_smul (c d : K) (x : A) : (c - d) •ₐ x = c •ₐ x - d •ₐ x := by
  rw [k_sub_eq_add_neg, a_add_smul, a_neg_smul, ← a_sub_eq_add_neg]

theorem a_two_smul (x : A) : ((1 : K) + 1) •ₐ x = x + x := by
  rw [a_add_smul, a_one_smul]

theorem a_half_two_smul (K : Type u) [CommRingHalf K] [KAlgebra K A] (x : A) :
    (halfK : K) •ₐ (x + x) = x := by
  rw [← a_two_smul (K := K), ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem a_sq_zero_of_anticomm_zero (K : Type u) [CommRingHalf K] [KAlgebra K A] {x : A}
    (h : anticomm x x = 0) : x * x = 0 := by
  have h1 : (halfK : K) •ₐ (x * x + x * x) = (halfK : K) •ₐ (0 : A) := congrArg (smulA halfK) h
  rw [a_half_two_smul K, a_smul_zero] at h1
  exact h1

/-! #### Graded Leibniz identities for commutators and anticommutators -/

theorem comm_comm_symm (x y : A) : comm y x = -comm x y := by
  unfold comm
  rw [a_sub_eq_add_neg, a_sub_eq_add_neg, a_neg_add, a_neg_neg, a_add_comm]

theorem anticomm_symm (x y : A) : anticomm y x = anticomm x y := by
  unfold anticomm
  exact a_add_comm _ _

theorem comm_add_right (x y z : A) : comm x (y + z) = comm x y + comm x z := by
  unfold comm
  rw [a_left_distrib, a_right_distrib, a_sub_eq_add_neg, a_neg_add]
  rw [a_sub_eq_add_neg, a_sub_eq_add_neg]
  rw [a_add_assoc, ← a_add_assoc (x * z) (-(y * x)), a_add_comm (x * z) (-(y * x)),
      a_add_assoc (-(y * x)) (x * z), ← a_add_assoc]

theorem comm_sub_right (x y z : A) : comm x (y - z) = comm x y - comm x z := by
  unfold comm
  rw [a_left_sub, a_right_sub, a_sub_eq_add_neg, a_sub_eq_add_neg, a_sub_eq_add_neg,
      a_sub_eq_add_neg, a_sub_eq_add_neg, a_sub_eq_add_neg, a_neg_add, a_neg_add, a_neg_neg]
  rw [a_add_assoc, ← a_add_assoc (-(x * z)) (-(y * x)), a_add_comm (-(x * z)) (-(y * x)),
      a_add_assoc (-(y * x)) (-(x * z)), ← a_add_assoc]

theorem comm_add_left (x y z : A) : comm (x + y) z = comm x z + comm y z := by
  have h : -comm z (x + y) = -(comm z x + comm z y) := congrArg Neg.neg (comm_add_right z x y)
  rw [comm_comm_symm (x + y) z, a_neg_neg, a_neg_add,
      comm_comm_symm x z, a_neg_neg, comm_comm_symm y z, a_neg_neg] at h
  exact h

theorem comm_smul_right (c : K) (x y : A) : comm x (c •ₐ y) = c •ₐ comm x y := by
  unfold comm
  rw [a_mul_smul_comm, a_smul_mul, a_smul_sub]

theorem comm_smul_left (c : K) (x y : A) : comm (c •ₐ x) y = c •ₐ comm x y := by
  unfold comm
  rw [a_smul_mul, a_mul_smul_comm, a_smul_sub]

theorem comm_one_left (x : A) : comm (1 : A) x = 0 := by
  unfold comm; rw [a_one_mul, a_mul_one, a_sub_self]

theorem comm_one_right (x : A) : comm x (1 : A) = 0 := by
  unfold comm; rw [a_one_mul, a_mul_one, a_sub_self]

theorem comm_self (x : A) : comm x x = 0 := by
  unfold comm; exact a_sub_self _

theorem anticomm_add_right (x y z : A) : anticomm x (y + z) = anticomm x y + anticomm x z := by
  unfold anticomm
  rw [a_left_distrib, a_right_distrib]
  rw [a_add_assoc, ← a_add_assoc (x * z) (y * x), a_add_comm (x * z) (y * x),
      a_add_assoc (y * x) (x * z), ← a_add_assoc]

theorem anticomm_sub_right (x y z : A) : anticomm x (y - z) = anticomm x y - anticomm x z := by
  unfold anticomm
  rw [a_left_sub, a_right_sub, a_sub_eq_add_neg, a_sub_eq_add_neg, a_sub_eq_add_neg, a_neg_add]
  rw [a_add_assoc, ← a_add_assoc (-(x * z)) (y * x), a_add_comm (-(x * z)) (y * x),
      a_add_assoc (y * x) (-(x * z)), ← a_add_assoc]

theorem anticomm_smul_right (c : K) (x y : A) : anticomm x (c •ₐ y) = c •ₐ anticomm x y := by
  unfold anticomm
  rw [a_mul_smul_comm, a_smul_mul, a_smul_add]

theorem anticomm_smul_left (c : K) (x y : A) : anticomm (c •ₐ x) y = c •ₐ anticomm x y := by
  unfold anticomm
  rw [a_smul_mul, a_mul_smul_comm, a_smul_add]

theorem anticomm_mul_right (x y z : A) :
    anticomm x (y * z) = comm x y * z + y * anticomm x z := by
  unfold anticomm comm
  rw [a_right_sub, a_left_distrib, a_sub_eq_add_neg, a_mul_assoc, a_mul_assoc, a_mul_assoc]
  rw [a_add_assoc, ← a_add_assoc (-(y * (x * z))), a_add_left_neg, a_zero_add]

theorem anticomm_mul_left (x y z : A) :
    anticomm x (y * z) = anticomm x y * z - y * comm x z := by
  unfold anticomm comm
  rw [a_right_distrib, a_left_sub, a_sub_eq_add_neg, a_sub_eq_add_neg, a_neg_add, a_neg_neg,
      a_mul_assoc, a_mul_assoc, a_mul_assoc]
  rw [a_add_assoc, ← a_add_assoc (y * (x * z)), a_add_right_neg, a_zero_add]

theorem comm_mul_right (x y z : A) :
    comm x (y * z) = comm x y * z + y * comm x z := by
  unfold comm
  rw [a_right_sub, a_left_sub, a_sub_eq_add_neg, a_sub_eq_add_neg, a_sub_eq_add_neg,
      a_mul_assoc, a_mul_assoc, a_mul_assoc]
  rw [a_add_assoc, ← a_add_assoc (-(y * (x * z))), a_add_left_neg, a_zero_add]

theorem comm_mul_left (x y z : A) :
    comm x (y * z) = anticomm x y * z - y * anticomm x z := by
  unfold comm anticomm
  rw [a_right_distrib, a_left_distrib, a_sub_eq_add_neg, a_sub_eq_add_neg, a_neg_add,
      a_mul_assoc, a_mul_assoc, a_mul_assoc]
  rw [a_add_assoc, ← a_add_assoc (y * (x * z)), a_add_right_neg, a_zero_add]

end AssocAlgLemmas

/-! ### 3. The Four Mixed Paraparticle Algebras (Section 2 of arXiv:1210.2348) -/

/-- Base structure shared by all four mixed paraparticle algebras in (1,1) degrees of freedom:
    free parabosonic relations for b+, b-, free parafermionic relations for f+, f-,
    and mutual number-operator commutativity [{b+, b-}, f±] = 0 = [[f+, f-], b±]. -/
structure MixedBase (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] [KAlgebra K A] where
  bp : A
  bm : A
  fp : A
  fm : A
  -- Parabosonic trilinear relations (with {b+, b-})
  comm_bb_bm : comm (anticomm bp bm) bm = -(((1 : K) + 1) •ₐ bm)
  comm_bb_bp : comm (anticomm bp bm) bp = ((1 : K) + 1) •ₐ bp
  -- Parafermionic trilinear relations (with [f+, f-])
  comm_ff_fm : comm (comm fp fm) fm = -(((1 : K) + 1) •ₐ fm)
  comm_ff_fp : comm (comm fp fm) fp = ((1 : K) + 1) •ₐ fp
  -- Mutual number-operator relations (present in P_BF, P_FB, SCR, SAR)
  comm_bb_fp : comm (anticomm bp bm) fp = 0
  comm_bb_fm : comm (anticomm bp bm) fm = 0
  comm_ff_bp : comm (comm fp fm) bp = 0
  comm_ff_bm : comm (comm fp fm) bm = 0

/-- Relative Parabose Set P_BF^(1,1) (Section 2 Table, p. 4 of arXiv:1210.2348). -/
structure PBF11 (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] [KAlgebra K A] extends MixedBase K A where
  -- [{f^ξ, b^η}, b^ε] = (ε - η) f^ξ
  comm_ac_bmfp_bp : comm (anticomm bm fp) bp = ((1 : K) + 1) •ₐ fp
  comm_ac_bmfp_bm : comm (anticomm bm fp) bm = 0
  comm_ac_bpfm_bm : comm (anticomm bp fm) bm = -(((1 : K) + 1) •ₐ fm)
  comm_ac_bpfm_bp : comm (anticomm bp fm) bp = 0
  -- {{b^ξ, f^η}, f^ε} = 1/2 (ε - η)^2 b^ξ
  ac_ac_bmfp_fp : anticomm (anticomm bm fp) fp = 0
  ac_ac_bmfp_fm : anticomm (anticomm bm fp) fm = ((1 : K) + 1) •ₐ bm
  ac_ac_bpfm_fm : anticomm (anticomm bp fm) fm = 0
  ac_ac_bpfm_fp : anticomm (anticomm bp fm) fp = ((1 : K) + 1) •ₐ bp

/-- Relative Parafermi Set P_FB^(1,1) (Section 2 Table, p. 4 of arXiv:1210.2348). -/
structure PFB11 (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] [KAlgebra K A] extends MixedBase K A where
  -- {[f^ξ, b^η], b^ε} = (ε - η) f^ξ  <=>  {[b^η, f^ξ], b^ε} = -(ε - η) f^ξ
  ac_c_bmfp_bp : anticomm (comm bm fp) bp = -(((1 : K) + 1) •ₐ fp)
  ac_c_bmfp_bm : anticomm (comm bm fp) bm = 0
  ac_c_fmbp_bm : anticomm (comm fm bp) bm = -(((1 : K) + 1) •ₐ fm)
  ac_c_fmbp_bp : anticomm (comm fm bp) bp = 0
  -- [[b^ξ, f^η], f^ε] = 1/2 (ε - η)^2 b^ξ
  c_c_bmfp_fp : comm (comm bm fp) fp = 0
  c_c_bmfp_fm : comm (comm bm fp) fm = ((1 : K) + 1) •ₐ bm
  c_c_fmbp_fm : comm (comm fm bp) fm = 0
  c_c_fmbp_fp : comm (comm fm bp) fp = -(((1 : K) + 1) •ₐ bp)

/-- Straight Commutation Relations SCR^(1,1) (Section 2 Table, p. 4 of arXiv:1210.2348). -/
structure SCR11 (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] [KAlgebra K A] extends MixedBase K A where
  comm_bm_fp : comm bm fp = 0
  comm_bp_fm : comm bp fm = 0
  comm_bp_fp : comm bp fp = 0
  comm_bm_fm : comm bm fm = 0

/-- Straight Anticommutation Relations SAR^(1,1) (Section 2 Table, p. 4 of arXiv:1210.2348). -/
structure SAR11 (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] [KAlgebra K A] extends MixedBase K A where
  ac_bm_fp : anticomm bm fp = 0
  ac_bp_fm : anticomm bp fm = 0
  ac_bp_fp : anticomm bp fp = 0
  ac_bm_fm : anticomm bm fm = 0

section OperatorsAndHamiltonians
variable {K : Type u} [CommRingHalf K] {A : Type v} [AssocRing A] [KAlgebra K A]

/-- Number operators N_b = 1/2 {b+, b-} - (p/2) 1 and N_f = 1/2 [f+, f-] + (p/2) 1. -/
def Nb (B : MixedBase K A) (p : K) : A :=
  (halfK : K) •ₐ anticomm B.bp B.bm - (halfK * p) •ₐ (1 : A)

def Nf (B : MixedBase K A) (p : K) : A :=
  (halfK : K) •ₐ comm B.fp B.fm + (halfK * p) •ₐ (1 : A)

/-- Total excitation number N = N_b + N_f = 1/2 {b+, b-} + 1/2 [f+, f-]. -/
def Ntot (B : MixedBase K A) (p : K) : A := Nb B p + Nf B p

/-- Anticommutator interaction charges Q+ = 1/2 {b-, f+}, Q- = 1/2 {b+, f-}. -/
def Qp (B : MixedBase K A) : A := (halfK : K) •ₐ anticomm B.bm B.fp
def Qm (B : MixedBase K A) : A := (halfK : K) •ₐ anticomm B.bp B.fm

/-- Commutator interaction charges C+ = 1/2 [b-, f+], C- = 1/2 [f-, b+]. -/
def Cp (B : MixedBase K A) : A := (halfK : K) •ₐ comm B.bm B.fp
def Cm (B : MixedBase K A) : A := (halfK : K) •ₐ comm B.fm B.bp

/-- Free Hamiltonian H_free = ω_b N_b + ω_f N_f (Section 5.2, p. 16 of arXiv:1210.2348). -/
def Hfree (B : MixedBase K A) (p ωb ωf : K) : A :=
  ωb •ₐ Nb B p + ωf •ₐ Nf B p

/-- Dynamical Hamiltonian H_dyn = H_free + λ (Q+ + Q-) (Section 5.2, p. 15 of arXiv:1210.2348). -/
def Hdyn (B : MixedBase K A) (p ωb ωf lam : K) : A :=
  Hfree B p ωb ωf + lam •ₐ (Qp B + Qm B)

/-- General dynamical Hamiltonian H_dyn* with commutator coupling (λ_1 = -λ_2 = λ/2):
    H_dyn^comm = H_free + λ (C+ + C-). -/
def HdynComm (B : MixedBase K A) (p ωb ωf lam : K) : A :=
  Hfree B p ωb ωf + lam •ₐ (Cp B + Cm B)

/-- General H_dyn* = H_free + λ1 b- f+ + λ2 f+ b- + λ2c b+ f- + λ1c f- b+ (Section 5.2, p. 15). -/
def HdynStar (B : MixedBase K A) (p ωb ωf l1 l2 l1c l2c : K) : A :=
  Hfree B p ωb ωf + l1 •ₐ (B.bm * B.fp) + l2 •ₐ (B.fp * B.bm)
    + l2c •ₐ (B.bp * B.fm) + l1c •ₐ (B.fm * B.bp)

theorem Ntot_eq (B : MixedBase K A) (p : K) :
    Ntot B p = (halfK : K) •ₐ anticomm B.bp B.bm + (halfK : K) •ₐ comm B.fp B.fm := by
  unfold Ntot Nb Nf
  rw [a_sub_eq_add_neg, a_add_assoc, ← a_add_assoc (-((halfK * p) •ₐ (1 : A))),
      a_add_comm (-((halfK * p) •ₐ (1 : A))), a_add_assoc, a_add_left_neg, a_add_zero]

theorem Hdyn_eq_HdynStar_sym (B : MixedBase K A) (p ωb ωf lam : K) :
    Hdyn B p ωb ωf lam =
      HdynStar B p ωb ωf (lam * halfK) (lam * halfK) (lam * halfK) (lam * halfK) := by
  unfold Hdyn HdynStar Qp Qm anticomm
  rw [a_smul_add, ← a_mul_smul, ← a_mul_smul, a_smul_add, a_smul_add,
      a_add_assoc, a_add_assoc, a_add_assoc, a_add_assoc]

theorem HdynComm_eq_HdynStar_antisym (B : MixedBase K A) (p ωb ωf lam : K) :
    HdynComm B p ωb ωf lam =
      HdynStar B p ωb ωf (lam * halfK) (-(lam * halfK)) (lam * halfK) (-(lam * halfK)) := by
  unfold HdynComm HdynStar Cp Cm comm
  rw [a_smul_add, ← a_mul_smul, ← a_mul_smul, a_smul_sub, a_smul_sub,
      a_sub_eq_add_neg, a_sub_eq_add_neg, a_neg_smul, a_neg_smul]
  rw [a_add_comm ((lam * halfK) •ₐ (B.fm * B.bp)) (-((lam * halfK) •ₐ (B.bp * B.fm)))]
  rw [← a_add_assoc, ← a_add_assoc, ← a_add_assoc]

/-! #### Universal Number-Operator Commutation Relations (All Four Algebras) -/

theorem comm_Nb_bm (B : MixedBase K A) (p : K) : comm (Nb B p) B.bm = -B.bm := by
  unfold Nb
  rw [a_sub_eq_add_neg, comm_add_left, comm_smul_left, B.comm_bb_bm, a_smul_neg,
      ← a_mul_smul, k_half_mul_two, a_one_smul]
  rw [← a_neg_smul, comm_smul_left, comm_one_left, a_smul_zero, a_add_zero]

theorem comm_Nb_bp (B : MixedBase K A) (p : K) : comm (Nb B p) B.bp = B.bp := by
  unfold Nb
  rw [a_sub_eq_add_neg, comm_add_left, comm_smul_left, B.comm_bb_bp,
      ← a_mul_smul, k_half_mul_two, a_one_smul]
  rw [← a_neg_smul, comm_smul_left, comm_one_left, a_smul_zero, a_add_zero]

theorem comm_Nb_fp (B : MixedBase K A) (p : K) : comm (Nb B p) B.fp = 0 := by
  unfold Nb
  rw [a_sub_eq_add_neg, comm_add_left, comm_smul_left, B.comm_bb_fp, a_smul_zero,
      ← a_neg_smul, comm_smul_left, comm_one_left, a_smul_zero, a_zero_add]

theorem comm_Nb_fm (B : MixedBase K A) (p : K) : comm (Nb B p) B.fm = 0 := by
  unfold Nb
  rw [a_sub_eq_add_neg, comm_add_left, comm_smul_left, B.comm_bb_fm, a_smul_zero,
      ← a_neg_smul, comm_smul_left, comm_one_left, a_smul_zero, a_zero_add]

theorem comm_Nf_fm (B : MixedBase K A) (p : K) : comm (Nf B p) B.fm = -B.fm := by
  unfold Nf
  rw [comm_add_left, comm_smul_left, B.comm_ff_fm, a_smul_neg,
      ← a_mul_smul, k_half_mul_two, a_one_smul,
      comm_smul_left, comm_one_left, a_smul_zero, a_add_zero]

theorem comm_Nf_fp (B : MixedBase K A) (p : K) : comm (Nf B p) B.fp = B.fp := by
  unfold Nf
  rw [comm_add_left, comm_smul_left, B.comm_ff_fp,
      ← a_mul_smul, k_half_mul_two, a_one_smul,
      comm_smul_left, comm_one_left, a_smul_zero, a_add_zero]

theorem comm_Nf_bp (B : MixedBase K A) (p : K) : comm (Nf B p) B.bp = 0 := by
  unfold Nf
  rw [comm_add_left, comm_smul_left, B.comm_ff_bp, a_smul_zero,
      comm_smul_left, comm_one_left, a_smul_zero, a_zero_add]

theorem comm_Nf_bm (B : MixedBase K A) (p : K) : comm (Nf B p) B.bm = 0 := by
  unfold Nf
  rw [comm_add_left, comm_smul_left, B.comm_ff_bm, a_smul_zero,
      comm_smul_left, comm_one_left, a_smul_zero, a_zero_add]

/-- Theorem 4 (Part A): In ALL four algebras (P_BF, P_FB, SCR, SAR), N_b and N_f commute,
    and H_free commutes with both N_b and N_f individually. -/
theorem comm_Nb_Nf (B : MixedBase K A) (p : K) : comm (Nb B p) (Nf B p) = 0 := by
  unfold Nf
  rw [comm_add_right, comm_smul_right, comm_smul_right, comm_one_right, a_smul_zero, a_add_zero]
  have h1 : comm (Nb B p) (B.fp * B.fm) = 0 := by
    rw [comm_mul_right, comm_Nb_fp, comm_Nb_fm, a_zero_mul, a_mul_zero, a_zero_add]
  have h2 : comm (Nb B p) (B.fm * B.fp) = 0 := by
    rw [comm_mul_right, comm_Nb_fm, comm_Nb_fp, a_zero_mul, a_mul_zero, a_zero_add]
  change (halfK : K) •ₐ comm (Nb B p) (B.fp * B.fm - B.fm * B.fp) = 0
  rw [comm_sub_right, h1, h2, a_sub_self, a_smul_zero]

theorem comm_Hfree_Nb (B : MixedBase K A) (p ωb ωf : K) :
    comm (Hfree B p ωb ωf) (Nb B p) = 0 := by
  unfold Hfree
  rw [comm_add_left, comm_smul_left, comm_self, a_smul_zero, a_zero_add,
      comm_smul_left, comm_comm_symm, comm_Nb_Nf, a_neg_zero, a_smul_zero]

theorem comm_Hfree_Nf (B : MixedBase K A) (p ωb ωf : K) :
    comm (Hfree B p ωb ωf) (Nf B p) = 0 := by
  unfold Hfree
  rw [comm_add_left, comm_smul_left, comm_Nb_Nf, a_smul_zero, a_zero_add,
      comm_smul_left, comm_self, a_smul_zero]

/-- Universal ladder relations of Q± and C± with N_b, N_f, and N_tot. -/
theorem comm_Nb_Qp (B : MixedBase K A) (p : K) : comm (Nb B p) (Qp B) = -Qp B := by
  unfold Qp anticomm
  rw [comm_smul_right, comm_add_right,
      comm_mul_right, comm_Nb_bm, comm_Nb_fp, a_mul_zero, a_add_zero, a_neg_mul,
      comm_mul_right, comm_Nb_fp, comm_Nb_bm, a_zero_mul, a_zero_add, a_mul_neg,
      ← a_neg_add, a_smul_neg]

theorem comm_Nb_Qm (B : MixedBase K A) (p : K) : comm (Nb B p) (Qm B) = Qm B := by
  unfold Qm anticomm
  rw [comm_smul_right, comm_add_right,
      comm_mul_right, comm_Nb_bp, comm_Nb_fm, a_mul_zero, a_add_zero,
      comm_mul_right, comm_Nb_fm, comm_Nb_bp, a_zero_mul, a_zero_add]

theorem comm_Nf_Qp (B : MixedBase K A) (p : K) : comm (Nf B p) (Qp B) = Qp B := by
  unfold Qp anticomm
  rw [comm_smul_right, comm_add_right,
      comm_mul_right, comm_Nf_bm, comm_Nf_fp, a_zero_mul, a_zero_add,
      comm_mul_right, comm_Nf_fp, comm_Nf_bm, a_mul_zero, a_add_zero]

theorem comm_Nf_Qm (B : MixedBase K A) (p : K) : comm (Nf B p) (Qm B) = -Qm B := by
  unfold Qm anticomm
  rw [comm_smul_right, comm_add_right,
      comm_mul_right, comm_Nf_bp, comm_Nf_fm, a_zero_mul, a_zero_add, a_mul_neg,
      comm_mul_right, comm_Nf_fm, comm_Nf_bp, a_mul_zero, a_add_zero, a_neg_mul,
      ← a_neg_add, a_smul_neg]

theorem comm_Ntot_Qp (B : MixedBase K A) (p : K) : comm (Ntot B p) (Qp B) = 0 := by
  unfold Ntot; rw [comm_add_left, comm_Nb_Qp, comm_Nf_Qp, a_add_left_neg]

theorem comm_Ntot_Qm (B : MixedBase K A) (p : K) : comm (Ntot B p) (Qm B) = 0 := by
  unfold Ntot; rw [comm_add_left, comm_Nb_Qm, comm_Nf_Qm, a_add_right_neg]

theorem comm_Ntot_Hdyn (B : MixedBase K A) (p ωb ωf lam : K) :
    comm (Ntot B p) (Hdyn B p ωb ωf lam) = 0 := by
  unfold Hdyn
  rw [comm_add_right, comm_comm_symm (Hfree B p ωb ωf) (Ntot B p)]
  have hf : comm (Hfree B p ωb ωf) (Ntot B p) = 0 := by
    unfold Ntot; rw [comm_add_right, comm_Hfree_Nb, comm_Hfree_Nf, a_zero_add]
  rw [hf, a_neg_zero, a_zero_add, comm_smul_right, comm_add_right,
      comm_Ntot_Qp, comm_Ntot_Qm, a_zero_add, a_smul_zero]

theorem comm_Nb_Cp (B : MixedBase K A) (p : K) : comm (Nb B p) (Cp B) = -Cp B := by
  unfold Cp
  rw [comm_smul_right]
  change (halfK : K) •ₐ comm (Nb B p) (B.bm * B.fp - B.fp * B.bm) = -((halfK : K) •ₐ (B.bm * B.fp - B.fp * B.bm))
  rw [comm_sub_right,
      comm_mul_right, comm_Nb_bm, comm_Nb_fp, a_mul_zero, a_add_zero, a_neg_mul,
      comm_mul_right, comm_Nb_fp, comm_Nb_bm, a_zero_mul, a_zero_add, a_mul_neg]
  rw [a_sub_eq_add_neg, a_sub_eq_add_neg, ← a_neg_add, a_smul_neg]

theorem comm_Nb_Cm (B : MixedBase K A) (p : K) : comm (Nb B p) (Cm B) = Cm B := by
  unfold Cm
  rw [comm_smul_right]
  change (halfK : K) •ₐ comm (Nb B p) (B.fm * B.bp - B.bp * B.fm) = (halfK : K) •ₐ (B.fm * B.bp - B.bp * B.fm)
  rw [comm_sub_right,
      comm_mul_right, comm_Nb_fm, comm_Nb_bp, a_zero_mul, a_zero_add,
      comm_mul_right, comm_Nb_bp, comm_Nb_fm, a_mul_zero, a_add_zero]

theorem comm_Nf_Cp (B : MixedBase K A) (p : K) : comm (Nf B p) (Cp B) = Cp B := by
  unfold Cp
  rw [comm_smul_right]
  change (halfK : K) •ₐ comm (Nf B p) (B.bm * B.fp - B.fp * B.bm) = (halfK : K) •ₐ (B.bm * B.fp - B.fp * B.bm)
  rw [comm_sub_right,
      comm_mul_right, comm_Nf_bm, comm_Nf_fp, a_zero_mul, a_zero_add,
      comm_mul_right, comm_Nf_fp, comm_Nf_bm, a_mul_zero, a_add_zero]

theorem comm_Nf_Cm (B : MixedBase K A) (p : K) : comm (Nf B p) (Cm B) = -Cm B := by
  unfold Cm
  rw [comm_smul_right]
  change (halfK : K) •ₐ comm (Nf B p) (B.fm * B.bp - B.bp * B.fm) = -((halfK : K) •ₐ (B.fm * B.bp - B.bp * B.fm))
  rw [comm_sub_right,
      comm_mul_right, comm_Nf_fm, comm_Nf_bp, a_mul_zero, a_add_zero, a_neg_mul,
      comm_mul_right, comm_Nf_bp, comm_Nf_fm, a_zero_mul, a_zero_add, a_mul_neg]
  rw [a_sub_eq_add_neg, a_sub_eq_add_neg, ← a_neg_add, a_smul_neg]

theorem comm_Ntot_Cp (B : MixedBase K A) (p : K) : comm (Ntot B p) (Cp B) = 0 := by
  unfold Ntot; rw [comm_add_left, comm_Nb_Cp, comm_Nf_Cp, a_add_left_neg]

theorem comm_Ntot_Cm (B : MixedBase K A) (p : K) : comm (Ntot B p) (Cm B) = 0 := by
  unfold Ntot; rw [comm_add_left, comm_Nb_Cm, comm_Nf_Cm, a_add_right_neg]

theorem comm_Ntot_HdynComm (B : MixedBase K A) (p ωb ωf lam : K) :
    comm (Ntot B p) (HdynComm B p ωb ωf lam) = 0 := by
  unfold HdynComm
  rw [comm_add_right, comm_comm_symm (Hfree B p ωb ωf) (Ntot B p)]
  have hf : comm (Hfree B p ωb ωf) (Ntot B p) = 0 := by
    unfold Ntot; rw [comm_add_right, comm_Hfree_Nb, comm_Hfree_Nf, a_zero_add]
  rw [hf, a_neg_zero, a_zero_add, comm_smul_right, comm_add_right,
      comm_Ntot_Cp, comm_Ntot_Cm, a_zero_add, a_smul_zero]

/-! ### 4. Theorem 1: Hidden u(1|1) Supersymmetry in P_BF^(1,1) -/

theorem pbf_comm_Qp_bp (P : PBF11 K A) : comm (Qp P.toMixedBase) P.bp = P.fp := by
  unfold Qp; rw [comm_smul_left, P.comm_ac_bmfp_bp, ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem pbf_comm_Qp_bm (P : PBF11 K A) : comm (Qp P.toMixedBase) P.bm = 0 := by
  unfold Qp; rw [comm_smul_left, P.comm_ac_bmfp_bm, a_smul_zero]

theorem pbf_ac_Qp_fp (P : PBF11 K A) : anticomm (Qp P.toMixedBase) P.fp = 0 := by
  unfold Qp; rw [anticomm_smul_left, P.ac_ac_bmfp_fp, a_smul_zero]

theorem pbf_ac_Qp_fm (P : PBF11 K A) : anticomm (Qp P.toMixedBase) P.fm = P.bm := by
  unfold Qp; rw [anticomm_smul_left, P.ac_ac_bmfp_fm, ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem pbf_comm_Qm_bm (P : PBF11 K A) : comm (Qm P.toMixedBase) P.bm = -P.fm := by
  unfold Qm; rw [comm_smul_left, P.comm_ac_bpfm_bm, a_smul_neg, ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem pbf_comm_Qm_bp (P : PBF11 K A) : comm (Qm P.toMixedBase) P.bp = 0 := by
  unfold Qm; rw [comm_smul_left, P.comm_ac_bpfm_bp, a_smul_zero]

theorem pbf_ac_Qm_fm (P : PBF11 K A) : anticomm (Qm P.toMixedBase) P.fm = 0 := by
  unfold Qm; rw [anticomm_smul_left, P.ac_ac_bpfm_fm, a_smul_zero]

theorem pbf_ac_Qm_fp (P : PBF11 K A) : anticomm (Qm P.toMixedBase) P.fp = P.bp := by
  unfold Qm; rw [anticomm_smul_left, P.ac_ac_bpfm_fp, ← a_mul_smul, k_half_mul_two, a_one_smul]

/-- Theorem 1a: (Q+)^2 = 0 identically in P_BF^(1,1). -/
theorem pbf_Qp_sq_zero (P : PBF11 K A) : Qp P.toMixedBase * Qp P.toMixedBase = 0 := by
  apply a_sq_zero_of_anticomm_zero K
  conv => lhs; arg 2; unfold Qp anticomm
  rw [anticomm_smul_right, anticomm_add_right,
      anticomm_mul_right, pbf_comm_Qp_bm, pbf_ac_Qp_fp, a_zero_mul, a_mul_zero, a_zero_add,
      anticomm_mul_left, pbf_ac_Qp_fp, pbf_comm_Qp_bm, a_zero_mul, a_mul_zero, a_sub_self,
      a_zero_add, a_smul_zero]

/-- Theorem 1b: (Q-)^2 = 0 identically in P_BF^(1,1). -/
theorem pbf_Qm_sq_zero (P : PBF11 K A) : Qm P.toMixedBase * Qm P.toMixedBase = 0 := by
  apply a_sq_zero_of_anticomm_zero K
  conv => lhs; arg 2; unfold Qm anticomm
  rw [anticomm_smul_right, anticomm_add_right,
      anticomm_mul_right, pbf_comm_Qm_bp, pbf_ac_Qm_fm, a_zero_mul, a_mul_zero, a_zero_add,
      anticomm_mul_left, pbf_ac_Qm_fm, pbf_comm_Qm_bp, a_zero_mul, a_mul_zero, a_sub_self,
      a_zero_add, a_smul_zero]

/-- Theorem 1c: {Q+, Q-} = N_b + N_f identically in P_BF^(1,1). -/
theorem pbf_anticomm_Qp_Qm (P : PBF11 K A) (p : K) :
    anticomm (Qp P.toMixedBase) (Qm P.toMixedBase) = Ntot P.toMixedBase p := by
  rw [Ntot_eq]
  conv => lhs; arg 2; unfold Qm anticomm
  rw [anticomm_smul_right, anticomm_add_right,
      anticomm_mul_right, pbf_comm_Qp_bp, pbf_ac_Qp_fm,
      anticomm_mul_left, pbf_ac_Qp_fm, pbf_comm_Qp_bp]
  unfold anticomm comm
  rw [a_sub_eq_add_neg, a_sub_eq_add_neg, ← a_smul_add]
  congr 1
  -- (fp*fm + bp*bm) + (bm*bp + -(fm*fp)) = (bp*bm + bm*bp) + (fp*fm + -(fm*fp))
  calc (P.fp * P.fm + P.bp * P.bm) + (P.bm * P.bp + -(P.fm * P.fp))
      = P.fp * P.fm + (P.bp * P.bm + P.bm * P.bp) + -(P.fm * P.fp) := by
          rw [a_add_assoc, ← a_add_assoc (P.bp * P.bm), ← a_add_assoc]
    _ = (P.bp * P.bm + P.bm * P.bp) + P.fp * P.fm + -(P.fm * P.fp) := by
          rw [a_add_comm (P.fp * P.fm) (P.bp * P.bm + P.bm * P.bp)]
    _ = (P.bp * P.bm + P.bm * P.bp) + (P.fp * P.fm + -(P.fm * P.fp)) := by
          rw [a_add_assoc]

/-- Theorem 1d: (Q+ + Q-)^2 = N_b + N_f identically in P_BF^(1,1). -/
theorem pbf_Hinteract_sq (P : PBF11 K A) (p : K) :
    (Qp P.toMixedBase + Qm P.toMixedBase) * (Qp P.toMixedBase + Qm P.toMixedBase) =
      Ntot P.toMixedBase p := by
  rw [a_left_distrib, a_right_distrib, a_right_distrib,
      pbf_Qp_sq_zero, pbf_Qm_sq_zero, a_zero_add, a_add_zero, a_add_comm]
  exact pbf_anticomm_Qp_Qm P p

/-! ### 5. Theorem 2: Hidden u(1|1) Supersymmetry in P_FB^(1,1) -/

theorem pfb_ac_Cp_bp (P : PFB11 K A) : anticomm (Cp P.toMixedBase) P.bp = -P.fp := by
  unfold Cp; rw [anticomm_smul_left, P.ac_c_bmfp_bp, a_smul_neg, ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem pfb_ac_Cp_bm (P : PFB11 K A) : anticomm (Cp P.toMixedBase) P.bm = 0 := by
  unfold Cp; rw [anticomm_smul_left, P.ac_c_bmfp_bm, a_smul_zero]

theorem pfb_c_Cp_fp (P : PFB11 K A) : comm (Cp P.toMixedBase) P.fp = 0 := by
  unfold Cp; rw [comm_smul_left, P.c_c_bmfp_fp, a_smul_zero]

theorem pfb_c_Cp_fm (P : PFB11 K A) : comm (Cp P.toMixedBase) P.fm = P.bm := by
  unfold Cp; rw [comm_smul_left, P.c_c_bmfp_fm, ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem pfb_ac_Cm_bm (P : PFB11 K A) : anticomm (Cm P.toMixedBase) P.bm = -P.fm := by
  unfold Cm; rw [anticomm_smul_left, P.ac_c_fmbp_bm, a_smul_neg, ← a_mul_smul, k_half_mul_two, a_one_smul]

theorem pfb_ac_Cm_bp (P : PFB11 K A) : anticomm (Cm P.toMixedBase) P.bp = 0 := by
  unfold Cm; rw [anticomm_smul_left, P.ac_c_fmbp_bp, a_smul_zero]

theorem pfb_c_Cm_fm (P : PFB11 K A) : comm (Cm P.toMixedBase) P.fm = 0 := by
  unfold Cm; rw [comm_smul_left, P.c_c_fmbp_fm, a_smul_zero]

theorem pfb_c_Cm_fp (P : PFB11 K A) : comm (Cm P.toMixedBase) P.fp = -P.bp := by
  unfold Cm; rw [comm_smul_left, P.c_c_fmbp_fp, a_smul_neg, ← a_mul_smul, k_half_mul_two, a_one_smul]

/-- Theorem 2a: (C+)^2 = 0 identically in P_FB^(1,1). -/
theorem pfb_Cp_sq_zero (P : PFB11 K A) : Cp P.toMixedBase * Cp P.toMixedBase = 0 := by
  apply a_sq_zero_of_anticomm_zero K
  conv => lhs; arg 2; unfold Cp comm
  rw [anticomm_smul_right, anticomm_sub_right,
      anticomm_mul_left, pfb_ac_Cp_bm, pfb_c_Cp_fp, a_zero_mul, a_mul_zero, a_sub_self,
      anticomm_mul_right, pfb_c_Cp_fp, pfb_ac_Cp_bm, a_zero_mul, a_mul_zero, a_zero_add,
      a_sub_self, a_smul_zero]

/-- Theorem 2b: (C-)^2 = 0 identically in P_FB^(1,1). -/
theorem pfb_Cm_sq_zero (P : PFB11 K A) : Cm P.toMixedBase * Cm P.toMixedBase = 0 := by
  apply a_sq_zero_of_anticomm_zero K
  conv => lhs; arg 2; unfold Cm comm
  rw [anticomm_smul_right, anticomm_sub_right,
      anticomm_mul_right, pfb_c_Cm_fm, pfb_ac_Cm_bp, a_zero_mul, a_mul_zero, a_zero_add,
      anticomm_mul_left, pfb_ac_Cm_bp, pfb_c_Cm_fm, a_zero_mul, a_mul_zero, a_sub_self,
      a_sub_self, a_smul_zero]

/-- Theorem 2c: {C+, C-} = N_b + N_f identically in P_FB^(1,1). -/
theorem pfb_anticomm_Cp_Cm (P : PFB11 K A) (p : K) :
    anticomm (Cp P.toMixedBase) (Cm P.toMixedBase) = Ntot P.toMixedBase p := by
  rw [Ntot_eq]
  conv => lhs; arg 2; unfold Cm comm
  rw [anticomm_smul_right, anticomm_sub_right,
      anticomm_mul_right, pfb_c_Cp_fm, pfb_ac_Cp_bp,
      anticomm_mul_left, pfb_ac_Cp_bp, pfb_c_Cp_fm]
  unfold anticomm comm
  rw [a_mul_neg, a_neg_mul, a_sub_eq_add_neg, a_sub_eq_add_neg, a_sub_eq_add_neg,
      a_neg_add, a_neg_neg, a_neg_neg, ← a_smul_add]
  congr 1
  calc (P.bm * P.bp + -(P.fm * P.fp)) + (P.fp * P.fm + P.bp * P.bm)
      = P.bm * P.bp + (-(P.fm * P.fp) + (P.fp * P.fm + P.bp * P.bm)) := by rw [a_add_assoc]
    _ = P.bm * P.bp + (P.bp * P.bm + (-(P.fm * P.fp) + P.fp * P.fm)) := by
          rw [← a_add_assoc (-(P.fm * P.fp)), a_add_comm (-(P.fm * P.fp) + P.fp * P.fm) (P.bp * P.bm)]
    _ = (P.bm * P.bp + P.bp * P.bm) + (-(P.fm * P.fp) + P.fp * P.fm) := by rw [← a_add_assoc]
    _ = (P.bp * P.bm + P.bm * P.bp) + (P.fp * P.fm + -(P.fm * P.fp)) := by
          rw [a_add_comm (P.bm * P.bp) (P.bp * P.bm), a_add_comm (-(P.fm * P.fp)) (P.fp * P.fm)]

/-- Theorem 2d: (C+ + C-)^2 = N_b + N_f identically in P_FB^(1,1). -/
theorem pfb_HinteractComm_sq (P : PFB11 K A) (p : K) :
    (Cp P.toMixedBase + Cm P.toMixedBase) * (Cp P.toMixedBase + Cm P.toMixedBase) =
      Ntot P.toMixedBase p := by
  rw [a_left_distrib, a_right_distrib, a_right_distrib,
      pfb_Cp_sq_zero, pfb_Cm_sq_zero, a_zero_add, a_add_zero, a_add_comm]
  exact pfb_anticomm_Cp_Cm P p

/-! ### 6. Theorem 3: Interaction Vanishing Dichotomy in SAR^(1,1) and SCR^(1,1) -/

/-- Theorem 3a: In SAR^(1,1), Q+ = 0, Q- = 0, and H_dyn = H_free identically (zero interaction). -/
theorem sar_Qp_zero (S : SAR11 K A) : Qp S.toMixedBase = 0 := by
  unfold Qp; rw [S.ac_bm_fp, a_smul_zero]

theorem sar_Qm_zero (S : SAR11 K A) : Qm S.toMixedBase = 0 := by
  unfold Qm; rw [S.ac_bp_fm, a_smul_zero]

theorem sar_Hdyn_eq_Hfree (S : SAR11 K A) (p ωb ωf lam : K) :
    Hdyn S.toMixedBase p ωb ωf lam = Hfree S.toMixedBase p ωb ωf := by
  unfold Hdyn; rw [sar_Qp_zero, sar_Qm_zero, a_zero_add, a_smul_zero, a_add_zero]

/-- Theorem 3b: In SCR^(1,1), C+ = 0, C- = 0, and H_dyn^comm = H_free identically (zero interaction). -/
theorem scr_Cp_zero (S : SCR11 K A) : Cp S.toMixedBase = 0 := by
  unfold Cp; rw [S.comm_bm_fp, a_smul_zero]

theorem scr_Cm_zero (S : SCR11 K A) : Cm S.toMixedBase = 0 := by
  unfold Cm; rw [comm_comm_symm, S.comm_bp_fm, a_neg_zero, a_smul_zero]

theorem scr_HdynComm_eq_Hfree (S : SCR11 K A) (p ωb ωf lam : K) :
    HdynComm S.toMixedBase p ωb ωf lam = Hfree S.toMixedBase p ωb ωf := by
  unfold HdynComm; rw [scr_Cp_zero, scr_Cm_zero, a_zero_add, a_smul_zero, a_add_zero]

end OperatorsAndHamiltonians

/-! ### 7. Universal Module Spectral Theorem (2D Jaynes-Cummings Doublets & No-Transition for H_free) -/

class AddGroupV (V : Type w) where
  zero : V
  add : V → V → V
  neg : V → V
  add_assoc : ∀ u v w : V, add (add u v) w = add u (add v w)
  zero_add : ∀ v : V, add zero v = v
  add_comm : ∀ u v : V, add u v = add v u
  add_left_neg : ∀ v : V, add (neg v) v = zero

class KVec (K : Type u) [CommRingHalf K] (V : Type w) [AddGroupV V] where
  smul : K → V → V
  smul_add : ∀ (c : K) (u v : V), smul c (AddGroupV.add u v) = AddGroupV.add (smul c u) (smul c v)
  add_smul : ∀ (c d : K) (v : V), smul (c + d) v = AddGroupV.add (smul c v) (smul d v)
  mul_smul : ∀ (c d : K) (v : V), smul (c * d) v = smul c (smul d v)
  one_smul : ∀ v : V, smul (1 : K) v = v

class AlgAct (A : Type v) [AssocRing A] (V : Type w) [AddGroupV V] where
  act : A → V → V
  act_add : ∀ (x y : A) (v : V), act (x + y) v = AddGroupV.add (act x v) (act y v)
  act_vadd : ∀ (x : A) (u v : V), act x (AddGroupV.add u v) = AddGroupV.add (act x u) (act x v)
  act_mul : ∀ (x y : A) (v : V), act (x * y) v = act x (act y v)
  act_one : ∀ v : V, act (1 : A) v = v

class KAlgMod (K : Type u) [CommRingHalf K] (A : Type v) [AssocRing A] [KAlgebra K A]
    (V : Type w) [AddGroupV V] [KVec K V] [AlgAct A V] where
  act_smul_alg : ∀ (c : K) (x : A) (v : V), AlgAct.act (c •ₐ x) v = KVec.smul c (AlgAct.act x v)
  act_smul_vec : ∀ (c : K) (x : A) (v : V), AlgAct.act x (KVec.smul c v) = KVec.smul c (AlgAct.act x v)

section ModuleSpectralTheorem
variable {K : Type u} [CommRingHalf K] {A : Type v} [AssocRing A] [KAlgebra K A]
variable {V : Type w} [AddGroupV V] [KVec K V] [AlgAct A V] [KAlgMod K A V]

def vzero : V := AddGroupV.zero
def vadd (u v : V) : V := AddGroupV.add u v
def vneg (v : V) : V := AddGroupV.neg v
def vsmul (c : K) (v : V) : V := KVec.smul c v
def actM (x : A) (v : V) : V := AlgAct.act x v

infixl:65 " +ᵥ " => vadd
infixr:73 " •ᵥ " => vsmul
infixr:73 " ▷ " => actM

theorem v_add_assoc (u v w : V) : (u +ᵥ v) +ᵥ w = u +ᵥ (v +ᵥ w) := AddGroupV.add_assoc u v w
theorem v_zero_add (v : V) : (vzero : V) +ᵥ v = v := AddGroupV.zero_add v
theorem v_add_comm (u v : V) : u +ᵥ v = v +ᵥ u := AddGroupV.add_comm u v
theorem v_add_left_neg (v : V) : vneg v +ᵥ v = (vzero : V) := AddGroupV.add_left_neg v
theorem v_add_zero (v : V) : v +ᵥ (vzero : V) = v := by rw [v_add_comm, v_zero_add]
theorem v_smul_add (c : K) (u v : V) : c •ᵥ (u +ᵥ v) = c •ᵥ u +ᵥ c •ᵥ v := KVec.smul_add c u v
theorem v_add_smul (c d : K) (v : V) : (c + d) •ᵥ v = c •ᵥ v +ᵥ d •ᵥ v := KVec.add_smul c d v
theorem v_mul_smul (c d : K) (v : V) : (c * d) •ᵥ v = c •ᵥ (d •ᵥ v) := KVec.mul_smul c d v
theorem v_one_smul (v : V) : (1 : K) •ᵥ v = v := KVec.one_smul v

theorem v_add_left_cancel {u v w : V} (h : u +ᵥ v = u +ᵥ w) : v = w := by
  have h1 := congrArg (fun x => vneg u +ᵥ x) h
  rw [← v_add_assoc, ← v_add_assoc, v_add_left_neg, v_zero_add, v_zero_add] at h1
  exact h1

theorem v_zero_smul (v : V) : (0 : K) •ᵥ v = (vzero : V) := by
  apply v_add_left_cancel (u := (0 : K) •ᵥ v)
  rw [← v_add_smul, k_zero_add, v_add_zero]

theorem v_smul_zero (c : K) : c •ᵥ (vzero : V) = (vzero : V) := by
  apply v_add_left_cancel (u := c •ᵥ (vzero : V))
  rw [← v_smul_add, v_zero_add, v_add_zero]

theorem v_neg_eq_neg_one_smul (v : V) : vneg v = (-1 : K) •ᵥ v := by
  apply v_add_left_cancel (u := v)
  rw [v_add_comm, v_add_left_neg, v_add_comm]
  conv => rhs; arg 2; rw [← v_one_smul (K := K) v]
  rw [← v_add_smul, k_add_left_neg, v_zero_smul]

theorem m_act_add (x y : A) (v : V) : (x + y) ▷ v = x ▷ v +ᵥ y ▷ v := AlgAct.act_add x y v
theorem m_act_vadd (x : A) (u v : V) : x ▷ (u +ᵥ v) = x ▷ u +ᵥ x ▷ v := AlgAct.act_vadd x u v
theorem m_act_mul (x y : A) (v : V) : (x * y) ▷ v = x ▷ (y ▷ v) := AlgAct.act_mul x y v
theorem m_act_one (v : V) : (1 : A) ▷ v = v := AlgAct.act_one v
theorem m_act_smul_alg (c : K) (x : A) (v : V) : (c •ₐ x) ▷ v = c •ᵥ (x ▷ v) := KAlgMod.act_smul_alg c x v
theorem m_act_smul_vec (c : K) (x : A) (v : V) : x ▷ (c •ᵥ v) = c •ᵥ (x ▷ v) := KAlgMod.act_smul_vec c x v

theorem m_act_zero (v : V) : (0 : A) ▷ v = (vzero : V) := by
  apply v_add_left_cancel (u := (0 : A) ▷ v)
  rw [← m_act_add, a_zero_add, v_add_zero]

theorem m_act_vzero (x : A) : x ▷ (vzero : V) = (vzero : V) := by
  apply v_add_left_cancel (u := x ▷ (vzero : V))
  rw [← m_act_vadd, v_zero_add, v_add_zero]

theorem m_act_neg (K : Type u) [CommRingHalf K] [KAlgebra K A] [KVec K V] [KAlgMod K A V]
    (x : A) (v : V) : (-x) ▷ v = (-1 : K) •ᵥ (x ▷ v) := by
  have h : -x = (-1 : K) •ₐ x := by rw [a_neg_smul, a_one_smul]
  rw [h, m_act_smul_alg]

theorem m_act_sub (K : Type u) [CommRingHalf K] [KAlgebra K A] [KVec K V] [KAlgMod K A V]
    (x y : A) (v : V) : (x - y) ▷ v = x ▷ v +ᵥ ((-1 : K) •ᵥ (y ▷ v)) := by
  rw [a_sub_eq_add_neg, m_act_add, m_act_neg K]

/-- Theorem 4 (Part B, Module No-Transition Theorem for H_free):
    In ANY module V over ANY of the four algebras (P_BF, P_FB, SCR, SAR),
    every simultaneous weight vector v of (N_b, N_f) with eigenvalues (m, n)
    is an exact eigenvector of H_free with eigenvalue m * ω_b + n * ω_f.
    Hence H_free leaves every weight subspace V_{m,n} invariant and produces
    ZERO transitions between distinct subspaces V_{m,n} and V_{m',n'}. -/
theorem Hfree_eigen_on_weight (B : MixedBase K A) (p ωb ωf m n : K) (v : V)
    (hNb : Nb B p ▷ v = m •ᵥ v) (hNf : Nf B p ▷ v = n •ᵥ v) :
    Hfree B p ωb ωf ▷ v = (ωb * m + ωf * n) •ᵥ v := by
  unfold Hfree
  rw [m_act_add, m_act_smul_alg, m_act_smul_alg, hNb, hNf,
      ← v_mul_smul, ← v_mul_smul, ← v_add_smul]

/-- Abstract u(1|1) Jaynes-Cummings doublet action theorem:
    Applies simultaneously to H_dyn on P_BF^(1,1) (with X+ = Q+, X- = Q-)
    and to H_dyn^comm on P_FB^(1,1) (with X+ = C+, X- = C-). -/
theorem susy_doublet_action
    (NbOp NfOp Xp Xm : A) (ωb ωf lam m n : K) (v : V)
    (hXp2 : Xp * Xp = 0)
    (hAC : anticomm Xp Xm = NbOp + NfOp)
    (hNbXp : comm NbOp Xp = -Xp)
    (hNfXp : comm NfOp Xp = Xp)
    (hvNb : NbOp ▷ v = m •ᵥ v)
    (hvNf : NfOp ▷ v = n •ᵥ v)
    (hvXm : Xm ▷ v = (vzero : V)) :
    let H := ωb •ₐ NbOp + ωf •ₐ NfOp + lam •ₐ (Xp + Xm)
    let w := Xp ▷ v
    (H ▷ v = (ωb * m + ωf * n) •ᵥ v +ᵥ lam •ᵥ w) ∧
    (H ▷ w = (lam * (m + n)) •ᵥ v +ᵥ (ωb * (m - 1) + ωf * (n + 1)) •ᵥ w) := by
  intro H w
  have hwNb : NbOp ▷ w = (m - 1) •ᵥ w := by
    have h1 : (NbOp * Xp - Xp * NbOp) ▷ v = (-Xp) ▷ v := congrArg (fun a => a ▷ v) hNbXp
    rw [m_act_sub K, m_act_mul, m_act_mul, hvNb, m_act_smul_vec, m_act_neg K] at h1
    have h2 : NbOp ▷ w +ᵥ ((-1 : K) •ᵥ (m •ᵥ w)) +ᵥ (m •ᵥ w) = (-1 : K) •ᵥ w +ᵥ (m •ᵥ w) :=
      congrArg (fun u => u +ᵥ (m •ᵥ w)) h1
    rw [v_add_assoc, ← v_mul_smul, k_neg_one_mul] at h2
    have h3 : (-m) •ᵥ w +ᵥ m •ᵥ w = (vzero : V) := by
      rw [← v_add_smul, k_add_left_neg, v_zero_smul]
    rw [h3, v_add_zero] at h2
    rw [h2, v_add_comm, ← v_add_smul, k_sub_eq_add_neg]
  have hwNf : NfOp ▷ w = (n + 1) •ᵥ w := by
    have h1 : (NfOp * Xp - Xp * NfOp) ▷ v = Xp ▷ v := congrArg (fun a => a ▷ v) hNfXp
    rw [m_act_sub K, m_act_mul, m_act_mul, hvNf, m_act_smul_vec] at h1
    have h2 : NfOp ▷ w +ᵥ ((-1 : K) •ᵥ (n •ᵥ w)) +ᵥ (n •ᵥ w) = w +ᵥ (n •ᵥ w) :=
      congrArg (fun u => u +ᵥ (n •ᵥ w)) h1
    rw [v_add_assoc, ← v_mul_smul, k_neg_one_mul] at h2
    have h3 : (-n) •ᵥ w +ᵥ n •ᵥ w = (vzero : V) := by
      rw [← v_add_smul, k_add_left_neg, v_zero_smul]
    rw [h3, v_add_zero] at h2
    rw [h2, v_add_comm]
    conv => rhs; rw [v_add_smul, v_one_smul]
  have hwXp : Xp ▷ w = (vzero : V) := by
    change Xp ▷ (Xp ▷ v) = (vzero : V)
    rw [← m_act_mul, hXp2, m_act_zero]
  have hwXm : Xm ▷ w = (m + n) •ᵥ v := by
    have h1 : (Xp * Xm + Xm * Xp) ▷ v = (NbOp + NfOp) ▷ v := congrArg (fun a => a ▷ v) hAC
    rw [m_act_add, m_act_mul, m_act_mul, hvXm, m_act_vzero, v_zero_add,
        m_act_add, hvNb, hvNf, ← v_add_smul] at h1
    exact h1
  constructor
  · change (ωb •ₐ NbOp + ωf •ₐ NfOp + lam •ₐ (Xp + Xm)) ▷ v = _
    rw [m_act_add, m_act_add, m_act_smul_alg, m_act_smul_alg, m_act_smul_alg,
        hvNb, hvNf, ← v_mul_smul, ← v_mul_smul, ← v_add_smul,
        m_act_add, hvXm, v_add_zero]
  · change (ωb •ₐ NbOp + ωf •ₐ NfOp + lam •ₐ (Xp + Xm)) ▷ w = _
    rw [m_act_add, m_act_add, m_act_smul_alg, m_act_smul_alg, m_act_smul_alg,
        hwNb, hwNf, ← v_mul_smul, ← v_mul_smul, ← v_add_smul,
        m_act_add, hwXp, hwXm, v_zero_add, ← v_mul_smul, v_add_comm]

/-- Helper ring identities for 2x2 doublet diagonalization. -/
theorem k_doublet_diag_v (ωb ωf m n : K) :
    (ωb * m + ωf * n) - ((m - halfK) * ωb + (n + halfK) * ωf) = -(halfK * (ωf - ωb)) := by
  have ha : ∀ a b c d : K, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [k_add_assoc, ← k_add_assoc b c, k_add_comm b c, k_add_assoc c b, ← k_add_assoc]
  rw [k_sub_eq_add_neg, k_sub_eq_add_neg, k_sub_eq_add_neg,
      k_right_distrib, k_right_distrib, k_neg_mul, k_neg_add, k_neg_add, k_neg_add,
      k_neg_neg, k_left_distrib, k_mul_neg, k_neg_add, k_neg_neg,
      k_mul_comm m ωb, k_mul_comm n ωf, k_mul_comm halfK ωb, k_mul_comm halfK ωf]
  calc (ωb * m + ωf * n) + ((-(ωb * m) + ωb * halfK) + (-(ωf * n) + -(ωf * halfK)))
      = (ωb * m + (-(ωb * m) + ωb * halfK)) + (ωf * n + (-(ωf * n) + -(ωf * halfK))) := ha _ _ _ _
    _ = ((ωb * m + -(ωb * m)) + ωb * halfK) + ((ωf * n + -(ωf * n)) + -(ωf * halfK)) := by
          rw [← k_add_assoc (ωb * m), ← k_add_assoc (ωf * n)]
    _ = (0 + ωb * halfK) + (0 + -(ωf * halfK)) := by rw [k_add_right_neg, k_add_right_neg]
    _ = -(ωf * halfK) + ωb * halfK := by rw [k_zero_add, k_zero_add, k_add_comm]

theorem k_doublet_diag_w (ωb ωf m n : K) :
    (ωb * (m - 1) + ωf * (n + 1)) - ((m - halfK) * ωb + (n + halfK) * ωf) = halfK * (ωf - ωb) := by
  have ha : ∀ a b c d : K, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [k_add_assoc, ← k_add_assoc b c, k_add_comm b c, k_add_assoc c b, ← k_add_assoc]
  rw [k_sub_eq_add_neg, k_sub_eq_add_neg, k_sub_eq_add_neg, k_sub_eq_add_neg,
      k_left_distrib, k_left_distrib, k_mul_neg, k_mul_one, k_mul_one,
      k_right_distrib, k_right_distrib, k_neg_mul, k_neg_add, k_neg_add, k_neg_add, k_neg_neg,
      k_left_distrib, k_mul_neg,
      k_mul_comm m ωb, k_mul_comm n ωf, k_mul_comm halfK ωb, k_mul_comm halfK ωf]
  have h2 : -(ωb) + ωb * halfK = -(ωb * halfK) := by
    apply k_add_left_cancel (a := ωb * halfK)
    rw [k_add_right_neg, k_add_comm (ωb * halfK), k_add_assoc, ← k_left_distrib,
        k_half_add_half, k_mul_one, k_add_left_neg]
  have h3 : ωf + -(ωf * halfK) = ωf * halfK := by
    apply k_add_left_cancel (a := ωf * halfK)
    rw [k_add_comm (ωf * halfK) (ωf + -(ωf * halfK)), k_add_assoc, k_add_left_neg, k_add_zero,
        ← k_left_distrib, k_half_add_half, k_mul_one]
  calc (ωb * m + -ωb + (ωf * n + ωf)) + ((-(ωb * m) + ωb * halfK) + (-(ωf * n) + -(ωf * halfK)))
      = (ωb * m + -(ωb * m)) + (ωf * n + -(ωf * n)) + ((-ωb + ωb * halfK) + (ωf + -(ωf * halfK))) := by
          rw [ha (ωb * m + -ωb) (ωf * n + ωf) (-(ωb * m) + ωb * halfK) (-(ωf * n) + -(ωf * halfK)),
              ha (ωb * m) (-ωb) (-(ωb * m)) (ωb * halfK),
              ha (ωf * n) ωf (-(ωf * n)) (-(ωf * halfK)),
              ha (ωb * m + -(ωb * m)) (-ωb + ωb * halfK) (ωf * n + -(ωf * n)) (ωf + -(ωf * halfK))]
    _ = 0 + 0 + (-(ωb * halfK) + ωf * halfK) := by rw [k_add_right_neg, k_add_right_neg, h2, h3]
    _ = ωf * halfK + -(ωb * halfK) := by rw [k_zero_add, k_zero_add, k_add_comm]

/-- Exact 2D Jaynes-Cummings Quadratic Minimal Polynomial & Eigenvector Theorem:
    On ANY doublet span{v, w = X+ ▷ v} with N_b ▷ v = m v, N_f ▷ v = n v, X- ▷ v = 0:
    1. (H - center • 1)^2 ▷ x = (delta^2 + lam^2 (m + n)) • x  for ALL x ∈ span{v, w}.
    2. For ANY Ω ∈ K with Ω^2 = delta^2 + lam^2 (m + n),
       v_± = (Ω ∓ delta) • v ± lam • w are EXACT eigenvectors of H with eigenvalues center ± Ω! -/
theorem susy_doublet_spectral
    (NbOp NfOp Xp Xm : A) (ωb ωf lam m n : K) (v : V)
    (hXp2 : Xp * Xp = 0)
    (hAC : anticomm Xp Xm = NbOp + NfOp)
    (hNbXp : comm NbOp Xp = -Xp)
    (hNfXp : comm NfOp Xp = Xp)
    (hvNb : NbOp ▷ v = m •ᵥ v)
    (hvNf : NfOp ▷ v = n •ᵥ v)
    (hvXm : Xm ▷ v = (vzero : V)) :
    let H := ωb •ₐ NbOp + ωf •ₐ NfOp + lam •ₐ (Xp + Xm)
    let w := Xp ▷ v
    let center := (m - halfK) * ωb + (n + halfK) * ωf
    let delta := halfK * (ωf - ωb)
    let rabiSq := delta * delta + lam * lam * (m + n)
    let Hs := H - center •ₐ (1 : A)
    (∀ c1 c2 : K, Hs ▷ (Hs ▷ (c1 •ᵥ v +ᵥ c2 •ᵥ w)) = rabiSq •ᵥ (c1 •ᵥ v +ᵥ c2 •ᵥ w)) ∧
    (∀ Ω : K, Ω * Ω = rabiSq →
      H ▷ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) = (center + Ω) •ᵥ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) ∧
      H ▷ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w) = (center - Ω) •ᵥ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w)) := by
  intro H w center delta rabiSq Hs
  obtain ⟨hHv, hHw⟩ := susy_doublet_action NbOp NfOp Xp Xm ωb ωf lam m n v hXp2 hAC hNbXp hNfXp hvNb hvNf hvXm
  have hHsv : Hs ▷ v = (-delta) •ᵥ v +ᵥ lam •ᵥ w := by
    change (H - center •ₐ (1 : A)) ▷ v = _
    rw [m_act_sub K, hHv, m_act_smul_alg, m_act_one, ← v_mul_smul, k_neg_one_mul]
    rw [v_add_assoc, v_add_comm (lam •ᵥ w), ← v_add_assoc, ← v_add_smul, ← k_sub_eq_add_neg,
        k_doublet_diag_v]
  have hHsw : Hs ▷ w = (lam * (m + n)) •ᵥ v +ᵥ delta •ᵥ w := by
    change (H - center •ₐ (1 : A)) ▷ w = _
    rw [m_act_sub K, hHw, m_act_smul_alg, m_act_one, ← v_mul_smul, k_neg_one_mul]
    rw [v_add_assoc, ← v_add_smul, ← k_sub_eq_add_neg, k_doublet_diag_w]
  have hHs2v : Hs ▷ (Hs ▷ v) = rabiSq •ᵥ v := by
    rw [hHsv, m_act_vadd, m_act_smul_vec, m_act_smul_vec, hHsv, hHsw,
        v_smul_add, v_smul_add, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul,
        k_neg_mul_neg]
    have ha : ∀ a b c d : V, (a +ᵥ b) +ᵥ (c +ᵥ d) = (a +ᵥ c) +ᵥ (b +ᵥ d) := by
      intro a b c d
      rw [v_add_assoc, ← v_add_assoc b c, v_add_comm b c, v_add_assoc c b, ← v_add_assoc]
    rw [ha, ← v_add_smul, ← v_add_smul, ← k_mul_assoc lam lam (m + n)]
    have h0 : (-delta) * lam + lam * delta = 0 := by
      rw [k_neg_mul, k_mul_comm delta lam, k_add_left_neg]
    rw [h0, v_zero_smul, v_add_zero]
  have hHs2w : Hs ▷ (Hs ▷ w) = rabiSq •ᵥ w := by
    rw [hHsw, m_act_vadd, m_act_smul_vec, m_act_smul_vec, hHsv, hHsw,
        v_smul_add, v_smul_add, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul]
    have ha : ∀ a b c d : V, (a +ᵥ b) +ᵥ (c +ᵥ d) = (a +ᵥ c) +ᵥ (b +ᵥ d) := by
      intro a b c d
      rw [v_add_assoc, ← v_add_assoc b c, v_add_comm b c, v_add_assoc c b, ← v_add_assoc]
    rw [ha, ← v_add_smul, ← v_add_smul]
    have h0 : lam * (m + n) * (-delta) + delta * (lam * (m + n)) = 0 := by
      rw [k_mul_neg, k_mul_comm (lam * (m + n)) delta, k_add_left_neg]
    have h1 : lam * (m + n) * lam + delta * delta = rabiSq := by
      rw [k_add_comm, k_mul_comm (lam * (m + n)) lam, ← k_mul_assoc lam lam (m + n)]
    rw [h0, v_zero_smul, v_zero_add, h1]
  constructor
  · intro c1 c2
    rw [m_act_vadd, m_act_smul_vec, m_act_smul_vec,
        m_act_vadd, m_act_smul_vec, m_act_smul_vec,
        hHs2v, hHs2w, ← v_mul_smul, ← v_mul_smul,
        k_mul_comm c1 rabiSq, k_mul_comm c2 rabiSq, v_mul_smul, v_mul_smul, ← v_smul_add]
  · intro Ω hΩ
    have hH_from_Hs : ∀ u : V, H ▷ u = Hs ▷ u +ᵥ center •ᵥ u := by
      intro u
      have h1 : Hs ▷ u = H ▷ u +ᵥ ((-center) •ᵥ u) := by
        change (H - center •ₐ (1 : A)) ▷ u = _
        rw [m_act_sub K, m_act_smul_alg, m_act_one, ← v_mul_smul, k_neg_one_mul]
      rw [h1, v_add_assoc, ← v_add_smul, k_add_left_neg, v_zero_smul, v_add_zero]
    constructor
    · -- +Ω eigenvector
      have hHs_eig : Hs ▷ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) = Ω •ᵥ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) := by
        rw [m_act_vadd, m_act_smul_vec, m_act_smul_vec, hHsv, hHsw,
            v_smul_add, v_smul_add, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul]
        have ha : ∀ a b c d : V, (a +ᵥ b) +ᵥ (c +ᵥ d) = (a +ᵥ c) +ᵥ (b +ᵥ d) := by
          intro a b c d
          rw [v_add_assoc, ← v_add_assoc b c, v_add_comm b c, v_add_assoc c b, ← v_add_assoc]
        rw [ha, ← v_add_smul, ← v_add_smul, v_smul_add, ← v_mul_smul, ← v_mul_smul]
        have hc1 : (Ω - delta) * (-delta) + lam * (lam * (m + n)) = Ω * (Ω - delta) := by
          rw [k_sub_eq_add_neg, k_right_distrib, k_neg_mul_neg, k_mul_neg, ← k_mul_assoc lam lam (m + n),
              k_add_assoc]
          change -(Ω * delta) + rabiSq = Ω * (Ω + -delta)
          rw [← hΩ, k_left_distrib, k_mul_neg, k_add_comm (-(Ω * delta)) (Ω * Ω)]
        have hc2 : (Ω - delta) * lam + lam * delta = Ω * lam := by
          rw [k_sub_eq_add_neg, k_right_distrib, k_neg_mul, k_mul_comm lam delta,
              k_add_assoc, k_add_left_neg, k_add_zero]
        rw [hc1, hc2]
      rw [hH_from_Hs, hHs_eig, v_add_comm, ← v_add_smul]
    · -- -Ω eigenvector
      have hHs_eig : Hs ▷ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w) = (-Ω) •ᵥ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w) := by
        rw [m_act_vadd, m_act_smul_vec, m_act_smul_vec, hHsv, hHsw,
            v_smul_add, v_smul_add, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul, ← v_mul_smul]
        have ha : ∀ a b c d : V, (a +ᵥ b) +ᵥ (c +ᵥ d) = (a +ᵥ c) +ᵥ (b +ᵥ d) := by
          intro a b c d
          rw [v_add_assoc, ← v_add_assoc b c, v_add_comm b c, v_add_assoc c b, ← v_add_assoc]
        rw [ha, ← v_add_smul, ← v_add_smul, v_smul_add, ← v_mul_smul, ← v_mul_smul]
        have hc1 : (Ω + delta) * (-delta) + (-lam) * (lam * (m + n)) = (-Ω) * (Ω + delta) := by
          rw [k_right_distrib, k_mul_neg, k_mul_neg, k_neg_mul, ← k_mul_assoc lam lam (m + n),
              k_add_assoc, ← k_neg_add]
          change -(Ω * delta) + -rabiSq = (-Ω) * (Ω + delta)
          rw [← hΩ, k_neg_mul, k_left_distrib, k_neg_add,
              k_add_comm (-(Ω * delta)) (-(Ω * Ω))]
        have hc2 : (Ω + delta) * lam + (-lam) * delta = (-Ω) * (-lam) := by
          rw [k_right_distrib, k_neg_mul, k_mul_comm lam delta, k_add_assoc,
              k_add_right_neg, k_add_zero, k_neg_mul_neg]
        rw [hc1, hc2]
      rw [hH_from_Hs, hHs_eig, v_add_comm, ← v_add_smul, ← k_sub_eq_add_neg]

/-- Corollary 1: Exact 2D Jaynes-Cummings diagonalization of H_dyn on ANY P_BF^(1,1)-module. -/
theorem pbf_Hdyn_doublet_spectral (P : PBF11 K A) (p ωb ωf lam m n : K) (v : V)
    (hvNb : Nb P.toMixedBase p ▷ v = m •ᵥ v)
    (hvNf : Nf P.toMixedBase p ▷ v = n •ᵥ v)
    (hvQm : Qm P.toMixedBase ▷ v = (vzero : V)) :
    let H := Hdyn P.toMixedBase p ωb ωf lam
    let w := Qp P.toMixedBase ▷ v
    let center := (m - halfK) * ωb + (n + halfK) * ωf
    let delta := halfK * (ωf - ωb)
    let rabiSq := delta * delta + lam * lam * (m + n)
    let Hs := H - center •ₐ (1 : A)
    (∀ c1 c2 : K, Hs ▷ (Hs ▷ (c1 •ᵥ v +ᵥ c2 •ᵥ w)) = rabiSq •ᵥ (c1 •ᵥ v +ᵥ c2 •ᵥ w)) ∧
    (∀ Ω : K, Ω * Ω = rabiSq →
      H ▷ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) = (center + Ω) •ᵥ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) ∧
      H ▷ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w) = (center - Ω) •ᵥ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w)) :=
  susy_doublet_spectral (Nb P.toMixedBase p) (Nf P.toMixedBase p) (Qp P.toMixedBase) (Qm P.toMixedBase)
    ωb ωf lam m n v (pbf_Qp_sq_zero P) (pbf_anticomm_Qp_Qm P p)
    (comm_Nb_Qp P.toMixedBase p) (comm_Nf_Qp P.toMixedBase p) hvNb hvNf hvQm

/-- Corollary 2: Exact 2D Jaynes-Cummings diagonalization of H_dyn^comm on ANY P_FB^(1,1)-module. -/
theorem pfb_HdynComm_doublet_spectral (P : PFB11 K A) (p ωb ωf lam m n : K) (v : V)
    (hvNb : Nb P.toMixedBase p ▷ v = m •ᵥ v)
    (hvNf : Nf P.toMixedBase p ▷ v = n •ᵥ v)
    (hvCm : Cm P.toMixedBase ▷ v = (vzero : V)) :
    let H := HdynComm P.toMixedBase p ωb ωf lam
    let w := Cp P.toMixedBase ▷ v
    let center := (m - halfK) * ωb + (n + halfK) * ωf
    let delta := halfK * (ωf - ωb)
    let rabiSq := delta * delta + lam * lam * (m + n)
    let Hs := H - center •ₐ (1 : A)
    (∀ c1 c2 : K, Hs ▷ (Hs ▷ (c1 •ᵥ v +ᵥ c2 •ᵥ w)) = rabiSq •ᵥ (c1 •ᵥ v +ᵥ c2 •ᵥ w)) ∧
    (∀ Ω : K, Ω * Ω = rabiSq →
      H ▷ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) = (center + Ω) •ᵥ ((Ω - delta) •ᵥ v +ᵥ lam •ᵥ w) ∧
      H ▷ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w) = (center - Ω) •ᵥ ((Ω + delta) •ᵥ v +ᵥ (-lam) •ᵥ w)) :=
  susy_doublet_spectral (Nb P.toMixedBase p) (Nf P.toMixedBase p) (Cp P.toMixedBase) (Cm P.toMixedBase)
    ωb ωf lam m n v (pfb_Cp_sq_zero P) (pfb_anticomm_Cp_Cm P p)
    (comm_Nb_Cp P.toMixedBase p) (comm_Nf_Cp P.toMixedBase p) hvNb hvNf hvCm

end ModuleSpectralTheorem

/-! ### 8. Exact Infinite-Dimensional Order-p Fock Space V^(p) of P_BF^(1,1) for ALL p ≥ 1 -/

section FockSpacePBF
variable {K : Type u} [CommRingHalf K]

/-- Alternating sign (-1)^n in K. -/
def sgnK (n : Nat) : K :=
  if n % 2 = 0 then (1 : K) else (-1 : K)

theorem sgnK_zero : (sgnK 0 : K) = 1 := rfl
theorem sgnK_one : (sgnK 1 : K) = -1 := rfl

theorem sgnK_succ (n : Nat) : (sgnK (n + 1) : K) = -(sgnK n) := by
  unfold sgnK
  by_cases h0 : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h0, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h0, h1, k_neg_neg]

theorem sgnK_mul_self (n : Nat) : (sgnK n : K) * sgnK n = 1 := by
  unfold sgnK
  split
  · exact k_one_mul 1
  · rw [k_neg_mul_neg, k_one_mul]

theorem k_ofNat_sub {a b : Nat} (h : b ≤ a) : (ofNatK (a - b) : K) = ofNatK a - ofNatK b := by
  have h1 : (ofNatK (a - b) : K) + ofNatK b = ofNatK a := by
    rw [← k_ofNat_add, Nat.sub_add_cancel h]
  apply k_add_left_cancel (a := ofNatK b)
  rw [k_add_comm (ofNatK b) (ofNatK (a - b)), h1, k_sub_eq_add_neg,
      k_add_comm (ofNatK b), k_add_assoc, k_add_left_neg, k_add_zero]

theorem k_two_eq : (ofNatK 2 : K) = 1 + 1 := by
  simp [ofNatK, k_zero_add]

theorem k_half_two_mul (a : K) : (halfK : K) * (((1 : K) + 1) * a) = a := by
  rw [← k_mul_assoc, k_half_mul_two, k_one_mul]

theorem k_half_add_same (a : K) : (halfK : K) * (a + a) = a := by
  have h : a + a = ((1 : K) + 1) * a := by rw [k_right_distrib, k_one_mul]
  rw [h, k_half_two_mul]

/-- Infinite-dimensional carrier space V^(p) = ⊕_{n=0}^p ⊕_{m=0}^∞ V_{m,n}
    of the order-p Fock-like representation of P_BF^(1,1) (Kanakoglou & Herrera-Aguilar 2011).
    At each (m, n), .1 is the |m, n, α⟩ coefficient and .2 is the |m, n, β⟩ coefficient. -/
abbrev FockVec (K : Type u) (_p : Nat) := Nat → Nat → (K × K)

def fZero (p : Nat) : FockVec K p := fun _ _ => (0, 0)
def fAdd {p : Nat} (u v : FockVec K p) : FockVec K p :=
  fun m n => ((u m n).1 + (v m n).1, (u m n).2 + (v m n).2)
def fNeg {p : Nat} (u : FockVec K p) : FockVec K p :=
  fun m n => (-(u m n).1, -(u m n).2)
def fSub {p : Nat} (u v : FockVec K p) : FockVec K p := fAdd u (fNeg v)
def fSmul {p : Nat} (c : K) (u : FockVec K p) : FockVec K p :=
  fun m n => (c * (u m n).1, c * (u m n).2)

/-- Canonical coordinate extractors enforcing |0, n, β⟩ = |m, 0, β⟩ = 0 and n ≤ p. -/
def getA {p : Nat} (v : FockVec K p) (m n : Nat) : K :=
  if n ≤ p then (v m n).1 else 0

def getB {p : Nat} (v : FockVec K p) (m n : Nat) : K :=
  if m ≠ 0 ∧ n ≠ 0 ∧ n < p then (v m n).2 else 0

/-- Basis vectors |m, n, α⟩ and |m, n, β⟩ (encoding eq. (8): |m, p, β⟩ = (1/p) |m, p, α⟩). -/
def ketA (p : Nat) (m n : Nat) : FockVec K p :=
  fun m' n' => if m' = m ∧ n' = n ∧ n ≤ p then (1, 0) else (0, 0)

def ketB (p : Nat) (invp : K) (m n : Nat) : FockVec K p :=
  fun m' n' =>
    if m' = m ∧ n' = n then
      if m = 0 ∨ n = 0 ∨ n > p then (0, 0)
      else if n = p then (invp, 0)
      else (0, 1)
    else (0, 0)

/-- Exact Kanakoglou-Herrera-Aguilar ladder operators on V^(p) (Propositions 3.3, 3.5, 3.6 of [37]). -/
def fpOp (p : Nat) (invp : K) (v : FockVec K p) : FockVec K p :=
  fun m n =>
    if n = 0 ∨ n > p then (0, 0)
    else
      let va := getA v m (n - 1)
      let vb := getB v m (n - 1)
      if n = p then
        if m = 0 then (va, 0) else (va + invp * vb, 0)
      else (va, vb)

def fmOp (p : Nat) (v : FockVec K p) : FockVec K p :=
  fun m n =>
    if n ≥ p then (0, 0)
    else
      let va := getA v m (n + 1)
      let vb := getB v m (n + 1)
      let outA := ofNatK (n + 1) * ofNatK (p - n) * va + vb
      let outB := if m = 0 ∨ n = 0 then (0 : K) else ofNatK n * ofNatK (p - n - 1) * vb
      (outA, outB)

def bpOp (p : Nat) (v : FockVec K p) : FockVec K p :=
  fun m n =>
    if m = 0 ∨ n > p then (0, 0)
    else
      let va := getA v (m - 1) n
      let vb := getB v (m - 1) n
      let sn : K := sgnK n
      if n = 0 then (va, 0)
      else if n = p then (-(sn * va), 0)
      else (sn * va, -(sn * ofNatK (2 * n) * va) + -(sn * vb))

def bmOp (p : Nat) (v : FockVec K p) : FockVec K p :=
  fun m n =>
    if n > p then (0, 0)
    else
      let va := getA v (m + 1) n
      let vb := getB v (m + 1) n
      let sn : K := sgnK n
      let mp := m + 1
      let caA : K :=
        if mp % 2 = 0 then sn * ofNatK mp
        else -(sn * (ofNatK (2 * n) - ofNatK mp - ofNatK (p - 1)))
      let caB : K :=
        if mp % 2 = 0 then -(sn * ofNatK (2 * n) * ofNatK mp)
        else -(sn * ofNatK (2 * n) * ofNatK (mp - 1))
      let cbA : K := -sn
      let cbB : K :=
        if mp % 2 = 0 then sn * (ofNatK (2 * n) - ofNatK mp - ofNatK p)
        else -(sn * ofNatK (mp - 1))
      if m = 0 ∨ n = 0 then (caA * va + cbA * vb, 0)
      else if n = p then
        let cBoundary : K :=
          if mp % 2 = 0 then -(sn * ofNatK mp)
          else -(sn * ofNatK (p + mp - 1))
        (cBoundary * va, 0)
      else (caA * va + cbA * vb, caB * va + cbB * vb)

/-- Derived operators Q+, Q-, C+ on V^(p). -/
def QpOp (p : Nat) (invp : K) (v : FockVec K p) : FockVec K p :=
  fSmul halfK (fAdd (bmOp p (fpOp p invp v)) (fpOp p invp (bmOp p v)))

def QmOp (p : Nat) (v : FockVec K p) : FockVec K p :=
  fSmul halfK (fAdd (bpOp p (fmOp p v)) (fmOp p (bpOp p v)))

def CpOp (p : Nat) (invp : K) (v : FockVec K p) : FockVec K p :=
  fSmul halfK (fSub (bmOp p (fpOp p invp v)) (fpOp p invp (bmOp p v)))

/-- Explicit Jaynes-Cummings doublet basis vectors u_{m,n} and w_{m,n} in V^(p)
    for m ≥ 1 and 0 ≤ n ≤ p - 1. -/
def uVec (p : Nat) (invp : K) (m n : Nat) : FockVec K p :=
  fSub (ketA p m n) (fSmul (ofNatK n) (ketB p invp m n))

def wVec (p : Nat) (invp : K) (m n : Nat) : FockVec K p :=
  if m % 2 = 0 then
    fSmul (sgnK n * ofNatK (m + n)) (ketB p invp (m - 1) (n + 1))
  else
    fSmul (sgnK n) (fAdd (ketA p (m - 1) (n + 1)) (fSmul (ofNatK (m - 1)) (ketB p invp (m - 1) (n + 1))))

/-- Theorem 5 (Complete Explicit Doublet Basis Theorem for V^(p) \ V_{0,0}, ALL p ≥ 1):
    Every basis state |m, n, α⟩ and |m, n, β⟩ with (m, n) ≠ (0, 0) and n ≤ p is an EXPLICIT
    linear combination of the Jaynes-Cummings doublet vectors u_{m,n} and w_{m+1, n-1},
    with determinant ±(m + n) ≠ 0 (in char 0). -/
theorem basis_decomp_n0 (p : Nat) (invp : K) (m : Nat) :
    ketA p m 0 = uVec p invp m 0 := by
  funext m' n'
  unfold uVec fSub fAdd fNeg fSmul ketA ketB
  apply Prod.ext <;> (
    by_cases h : m' = m ∧ n' = 0
    · simp [h, ofNatK, k_zero_mul, k_neg_zero, k_add_zero]
    · simp [h, k_mul_zero, k_neg_zero, k_add_zero]
  )

theorem basis_decomp_m0 (p : Nat) (invp : K) (n : Nat) (hn1 : 1 ≤ n) (hnp : n ≤ p) :
    ketA p 0 n = fSmul (sgnK (n - 1)) (wVec p invp 1 (n - 1)) := by
  funext m' n'
  unfold wVec fSmul fAdd ketA ketB
  have h1 : (1 : Nat) % 2 ≠ 0 := by omega
  have hns : n - 1 + 1 = n := by omega
  simp only [h1, ite_false, Nat.sub_self, hns, ofNatK]
  by_cases h : m' = 0 ∧ n' = n
  · apply Prod.ext
    · simp [h, hnp, k_zero_mul, k_add_zero, k_mul_one, sgnK_mul_self]
    · simp [h, hnp, k_mul_zero, k_add_zero]
  · have hf : ¬(m' = 0 ∧ n' = n ∧ n ≤ p) := fun hx => h ⟨hx.1, hx.2.1⟩
    apply Prod.ext <;> simp [h, hf, k_mul_zero, k_add_zero]

theorem basis_decomp_np (p : Nat) (invp : K) (hinv : ofNatK p * invp = 1)
    (m : Nat) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    fSmul (ofNatK (m + p)) (ketA p m p) =
      fSmul (sgnK (p - 1) * ofNatK p) (wVec p invp (m + 1) (p - 1)) := by
  funext m' n'
  unfold wVec fSmul fAdd ketA ketB
  have hps : p - 1 + 1 = p := by omega
  have hms : m + 1 - 1 = m := by omega
  have hmp : m + 1 + (p - 1) = m + p := by omega
  have hp0 : p ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  simp only [hms, hps, hmp]
  by_cases hpar : (m + 1) % 2 = 0
  · simp only [hpar, ite_true]
    apply Prod.ext
    · by_cases h : m' = m ∧ n' = p
      · simp [h, hm0, hp0, k_mul_one]
        calc ofNatK (m + p)
            = 1 * ofNatK (m + p) * 1 := by rw [k_one_mul, k_mul_one]
          _ = (sgnK (p - 1) * sgnK (p - 1)) * ofNatK (m + p) * (ofNatK p * invp) := by
                rw [sgnK_mul_self, hinv]
          _ = sgnK (p - 1) * ofNatK p * (sgnK (p - 1) * ofNatK (m + p) * invp) := by
                rw [k_mul_assoc (sgnK (p - 1)) (ofNatK p),
                    k_mul_comm (ofNatK p) (sgnK (p - 1) * ofNatK (m + p) * invp),
                    ← k_mul_assoc (sgnK (p - 1)) (sgnK (p - 1) * ofNatK (m + p) * invp) (ofNatK p),
                    ← k_mul_assoc (sgnK (p - 1)) (sgnK (p - 1) * ofNatK (m + p)) invp,
                    ← k_mul_assoc (sgnK (p - 1)) (sgnK (p - 1)) (ofNatK (m + p)),
                    k_mul_assoc (sgnK (p - 1) * sgnK (p - 1) * ofNatK (m + p)) invp (ofNatK p),
                    k_mul_comm invp (ofNatK p)]
      · simp [h, k_mul_zero]
    · by_cases h : m' = m ∧ n' = p
      · simp [h, hm0, hp0, k_mul_zero]
      · simp [h, k_mul_zero]
  · simp only [hpar, ite_false]
    apply Prod.ext
    · by_cases h : m' = m ∧ n' = p
      · simp [h, hm0, hp0, k_mul_one]
        calc ofNatK (m + p)
            = ofNatK m + ofNatK p := k_ofNat_add m p
          _ = ofNatK p + ofNatK m * (ofNatK p * invp) := by rw [hinv, k_mul_one, k_add_comm]
          _ = ofNatK p * (1 + ofNatK m * invp) := by
                rw [k_left_distrib, k_mul_one, ← k_mul_assoc, k_mul_comm (ofNatK m) (ofNatK p), k_mul_assoc]
          _ = (sgnK (p - 1) * sgnK (p - 1)) * (ofNatK p * (1 + ofNatK m * invp)) := by
                rw [sgnK_mul_self, k_one_mul]
          _ = sgnK (p - 1) * ofNatK p * (sgnK (p - 1) * (1 + ofNatK m * invp)) := by
                rw [k_mul_assoc (sgnK (p - 1)) (ofNatK p),
                    k_mul_comm (ofNatK p) (sgnK (p - 1) * (1 + ofNatK m * invp)),
                    ← k_mul_assoc (sgnK (p - 1)) (sgnK (p - 1) * (1 + ofNatK m * invp)) (ofNatK p),
                    ← k_mul_assoc (sgnK (p - 1)) (sgnK (p - 1)) (1 + ofNatK m * invp),
                    k_mul_assoc (sgnK (p - 1) * sgnK (p - 1)) (1 + ofNatK m * invp) (ofNatK p),
                    k_mul_comm (1 + ofNatK m * invp) (ofNatK p)]
      · simp [h, k_mul_zero, k_add_zero]
    · by_cases h : m' = m ∧ n' = p
      · simp [h, hm0, hp0, k_mul_zero, k_add_zero]
      · simp [h, k_mul_zero, k_add_zero]

theorem basis_decomp_interior_odd (p : Nat) (invp : K) (m n : Nat)
    (hm : 1 ≤ m) (hodd : m % 2 = 1) (hn1 : 1 ≤ n) (hnp : n < p) :
    (fSmul (ofNatK (m + n)) (ketB p invp m n) =
      fSmul (sgnK (n - 1)) (wVec p invp (m + 1) (n - 1))) ∧
    (fSmul (ofNatK (m + n)) (ketA p m n) =
      fAdd (fSmul (ofNatK (m + n)) (uVec p invp m n))
           (fSmul (sgnK (n - 1) * ofNatK n) (wVec p invp (m + 1) (n - 1)))) := by
  have heven : (m + 1) % 2 = 0 := by omega
  have hms : m + 1 - 1 = m := by omega
  have hns : n - 1 + 1 = n := by omega
  have hmn : m + 1 + (n - 1) = m + n := by omega
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hnle : n ≤ p := by omega
  have hnne : n ≠ p := by omega
  have hng : ¬ n > p := by omega
  constructor
  · funext m' n'
    unfold wVec fSmul ketB
    simp only [heven, ite_true, hms, hns, hmn]
    apply Prod.ext
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, k_mul_zero]
      · simp [h, k_mul_zero]
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, k_mul_one, ← k_mul_assoc, sgnK_mul_self, k_one_mul]
      · simp [h, k_mul_zero]
  · funext m' n'
    unfold uVec wVec fSub fAdd fNeg fSmul ketA ketB
    simp only [heven, ite_true, hms, hns, hmn]
    apply Prod.ext
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, hnle, k_mul_one, k_mul_zero, k_neg_zero, k_add_zero]
      · simp [h, k_mul_zero, k_neg_zero, k_add_zero]
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, hnle, k_mul_one, k_mul_zero, k_zero_add, k_mul_neg]
        have h1 : (sgnK (n - 1) : K) * ofNatK n * (sgnK (n - 1) * ofNatK (m + n)) =
            ofNatK (m + n) * ofNatK n := by
          rw [k_mul_assoc (sgnK (n - 1)) (ofNatK n),
              k_mul_comm (ofNatK n) (sgnK (n - 1) * ofNatK (m + n)),
              ← k_mul_assoc (sgnK (n - 1)) (sgnK (n - 1) * ofNatK (m + n)) (ofNatK n),
              ← k_mul_assoc (sgnK (n - 1)) (sgnK (n - 1)) (ofNatK (m + n)),
              sgnK_mul_self, k_one_mul]
        rw [h1, k_add_left_neg]
      · simp [h, k_mul_zero, k_neg_zero, k_add_zero]

theorem basis_decomp_interior_even (p : Nat) (invp : K) (m n : Nat)
    (hm : 1 ≤ m) (heven : m % 2 = 0) (hn1 : 1 ≤ n) (hnp : n < p) :
    (fSmul (ofNatK (m + n)) (ketA p m n) =
      fAdd (fSmul (ofNatK m) (uVec p invp m n))
           (fSmul (sgnK (n - 1) * ofNatK n) (wVec p invp (m + 1) (n - 1)))) ∧
    (fSmul (ofNatK (m + n)) (ketB p invp m n) =
      fAdd (fSmul (-1 : K) (uVec p invp m n))
           (fSmul (sgnK (n - 1)) (wVec p invp (m + 1) (n - 1)))) := by
  have hodd : (m + 1) % 2 ≠ 0 := by omega
  have hms : m + 1 - 1 = m := by omega
  have hns : n - 1 + 1 = n := by omega
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hnle : n ≤ p := by omega
  have hnne : n ≠ p := by omega
  have hng : ¬ n > p := by omega
  constructor
  · funext m' n'
    unfold uVec wVec fSub fAdd fNeg fSmul ketA ketB
    simp only [hodd, ite_false, hms, hns]
    apply Prod.ext
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, hnle, k_mul_one, k_mul_zero, k_neg_zero, k_add_zero]
        have h1 : (sgnK (n - 1) : K) * ofNatK n * sgnK (n - 1) = ofNatK n := by
          rw [k_mul_comm (sgnK (n - 1) * ofNatK n) (sgnK (n - 1)),
              ← k_mul_assoc, sgnK_mul_self, k_one_mul]
        rw [h1, k_ofNat_add]
      · have hf : ¬(m' = m ∧ n' = n ∧ n ≤ p) := fun hx => h ⟨hx.1, hx.2.1⟩
        simp [h, hf, k_mul_zero, k_neg_zero, k_add_zero]
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, hnle, k_mul_one, k_mul_zero, k_zero_add, k_mul_neg]
        have h1 : (sgnK (n - 1) : K) * ofNatK n * (sgnK (n - 1) * ofNatK m) = ofNatK m * ofNatK n := by
          rw [k_mul_assoc (sgnK (n - 1)) (ofNatK n),
              k_mul_comm (ofNatK n) (sgnK (n - 1) * ofNatK m),
              ← k_mul_assoc (sgnK (n - 1)) (sgnK (n - 1) * ofNatK m) (ofNatK n),
              ← k_mul_assoc (sgnK (n - 1)) (sgnK (n - 1)) (ofNatK m),
              sgnK_mul_self, k_one_mul]
        rw [h1, k_add_left_neg]
      · have hf : ¬(m' = m ∧ n' = n ∧ n ≤ p) := fun hx => h ⟨hx.1, hx.2.1⟩
        simp [h, hf, k_mul_zero, k_neg_zero, k_add_zero]
  · funext m' n'
    unfold uVec wVec fSub fAdd fNeg fSmul ketA ketB
    simp only [hodd, ite_false, hms, hns]
    apply Prod.ext
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, hnle, k_mul_one, k_mul_zero, k_neg_zero, k_add_zero,
              sgnK_mul_self, k_add_left_neg]
      · have hf : ¬(m' = m ∧ n' = n ∧ n ≤ p) := fun hx => h ⟨hx.1, hx.2.1⟩
        simp [h, hf, k_mul_zero, k_neg_zero, k_add_zero]
    · by_cases h : m' = m ∧ n' = n
      · simp [h, hm0, hn0, hng, hnne, hnle, k_mul_one, k_zero_add,
              k_neg_mul_neg, k_one_mul, ← k_mul_assoc, sgnK_mul_self,
              k_add_comm (ofNatK n) (ofNatK m), k_ofNat_add]
      · have hf : ¬(m' = m ∧ n' = n ∧ n ≤ p) := fun hx => h ⟨hx.1, hx.2.1⟩
        simp [h, hf, k_mul_zero, k_neg_zero, k_add_zero]

/-- Theorem 6 (Exact Multi-Level Coupling Witness for H_dyn* on V^(p) for ALL p ≥ 2):
    In the order-p Fock-like representation V^(p) of P_BF^(1,1),
      (C+)^2 |2, 0, α⟩ = -2(p - 2) |0, 2, α⟩.
    Consequently, for ALL p ≥ 3 (in any characteristic-0 field), (C+)^2 ≠ 0, proving that
    the general Hamiltonian H_dyn* with λ1 ≠ λ2 couples multi-step transitions V_{m,n} → V_{m-2,n+2},
    in sharp contrast to H_dyn (λ1 = λ2) where (Q+)^2 = 0 identically for all p ≥ 1. -/
theorem pbf_fock_Cp_sq_witness (p : Nat) (invp : K) (hp : 2 ≤ p) (hinv : ofNatK p * invp = 1) :
    CpOp p invp (CpOp p invp (ketA p 2 0)) =
      fSmul (-(ofNatK 2 * ofNatK (p - 2))) (ketA p 0 2) := by
  -- Step 1: compute CpOp |2, 0, α⟩ = -2 |1, 1, α⟩ + 2 |1, 1, β⟩
  have hstep1 : CpOp p invp (ketA p 2 0) =
      fAdd (fSmul (-(ofNatK 2)) (ketA p 1 1)) (fSmul (ofNatK 2) (ketB p invp 1 1)) := by
    funext m' n'
    unfold CpOp fSub fAdd fNeg fSmul bmOp fpOp getA getB ketA ketB
    by_cases h11 : m' = 1 ∧ n' = 1
    · rcases h11 with ⟨rfl, rfl⟩
      have hp1 : ¬ (1 : Nat) > p := by omega
      have hp0 : (0 : Nat) ≤ p := by omega
      have h1le : (1 : Nat) ≤ p := by omega
      have h1ne0 : (1 : Nat) ≠ 0 := by omega
      have h2ne0 : (2 : Nat) ≠ 0 := by omega
      have h1ltp : (1 : Nat) < p := by omega
      have h1nep : (1 : Nat) ≠ p := by omega
      simp [hp1, hp0, h1le, h1ne0, h2ne0, h1ltp, h1nep, sgnK_zero, sgnK_one,
            ofNatK, k_zero_add, k_mul_zero, k_add_zero,
            k_mul_one, k_one_mul, k_neg_zero, k_neg_mul, k_neg_neg]
      exact ⟨k_half_add_same _, k_half_two_mul _⟩
    · have hnot : ¬(m' = 1 ∧ n' = 1) := h11
      have hf : ¬(m' = 1 ∧ n' = 1 ∧ 1 ≤ p) := fun hx => hnot ⟨hx.1, hx.2.1⟩
      by_cases hn0 : n' = 0
      · subst hn0; simp [k_mul_zero, k_neg_zero, k_add_zero]
      · by_cases hnp : n' > p
        · simp [hnot, hf, hnp, k_mul_zero, k_neg_zero, k_add_zero]
        · by_cases hneq1 : n' = 1
          · subst hneq1
            have hmne1 : m' ≠ 1 := fun hm => hnot ⟨hm, rfl⟩
            have hm1ne2 : m' + 1 ≠ 2 := by omega
            simp [hmne1, hm1ne2, k_mul_zero, k_neg_zero, k_add_zero]
          · have hnm1ne0 : n' - 1 ≠ 0 := by omega
            simp [hn0, hnp, hneq1, hnm1ne0, k_mul_zero, k_neg_zero, k_add_zero]
  rw [hstep1]
  -- Step 2: compute CpOp (-2 |1, 1, α⟩ + 2 |1, 1, β⟩) = -2(p - 2) |0, 2, α⟩
  funext m' n'
  unfold CpOp fSub fAdd fNeg fSmul bmOp fpOp getA getB ketA ketB
  by_cases h02 : m' = 0 ∧ n' = 2
  · rcases h02 with ⟨rfl, rfl⟩
    have h2le : (2 : Nat) ≤ p := hp
    have h2ng : ¬ (2 : Nat) > p := by omega
    have h1le : (1 : Nat) ≤ p := by omega
    have h1ltp : (1 : Nat) < p := by omega
    have h1nep : (1 : Nat) ≠ p := by omega
    have h2ne0 : (2 : Nat) ≠ 0 := by omega
    have h1ne0 : (1 : Nat) ≠ 0 := by omega
    have hsg2 : (sgnK 2 : K) = 1 := rfl
    by_cases hp2 : p = 2
    · subst hp2
      simp [h2ng, h1le, h1ltp, h1nep, h2ne0, h1ne0, hsg2, sgnK_one,
            ofNatK, k_zero_add, k_mul_zero, k_add_zero, k_mul_one, k_one_mul,
            k_neg_zero, k_neg_mul, k_mul_neg, k_neg_neg, k_sub_eq_add_neg]
      have h2inv : ((1 : K) + 1) * invp = 1 := by
        have h := hinv; simp [ofNatK, k_zero_add] at h; exact h
      rw [k_left_distrib, k_mul_neg, ← k_mul_assoc, k_mul_comm invp ((1 : K) + 1), h2inv]
      have h2m1 : -((1 : K) + 1) + 1 = -1 := by
        rw [k_neg_add, k_add_assoc, k_add_left_neg, k_add_zero]
      have h4m2 : (1 : K) + 1 + 1 + 1 + -1 + -1 = 1 + 1 := by
        rw [k_add_assoc ((1 : K) + 1 + 1) 1 (-1), k_add_right_neg, k_add_zero,
            k_add_assoc ((1 : K) + 1) 1 (-1), k_add_right_neg, k_add_zero]
      have h2m2 : (1 : K) + 1 + -1 + -1 = 0 := by
        rw [k_add_assoc (1 : K) 1 (-1), k_add_right_neg, k_add_zero, k_add_right_neg]
      rw [h4m2, h2m1, h2m2, k_zero_mul, k_neg_zero, k_zero_add,
          k_mul_neg, k_mul_one, k_neg_neg, k_mul_neg, k_half_mul_two, k_add_right_neg]
    · have hp3 : 3 ≤ p := by omega
      have h2nep : (2 : Nat) ≠ p := by omega
      have h2ltp : (2 : Nat) < p := by omega
      have hp0 : p ≠ 0 := by omega
      have h1eq : (ofNatK 1 : K) = 1 := by simp [ofNatK, k_zero_add]
      simp [h2le, h2ng, h1le, h1ltp, h1nep, h2ne0, h1ne0, h2nep, h2ltp, hp0, h1eq, hsg2, sgnK_one,
            k_zero_add, k_mul_zero, k_add_zero, k_mul_one, k_one_mul,
            k_neg_zero, k_neg_mul, k_neg_neg, k_sub_eq_add_neg]
      have h4eq : (ofNatK 4 : K) = ofNatK 2 + ofNatK 2 := by rw [← k_ofNat_add]
      have h2m1 : (ofNatK 2 : K) + -1 = 1 := by
        rw [k_two_eq, k_add_assoc, k_add_right_neg, k_add_zero]
      have hp_sub : (ofNatK (p - 2) : K) = ofNatK (p - 1) + -1 := by
        have h : p - 2 = (p - 1) - 1 := by omega
        rw [h, k_ofNat_sub (by omega : 1 ≤ p - 1), k_sub_eq_add_neg, h1eq]
      rw [k_left_distrib (halfK : K), k_left_distrib (halfK : K)]
      have hA : (ofNatK 4 : K) + -1 + -ofNatK (p - 1) = (ofNatK 2 + 1) + -ofNatK (p - 1) := by
        rw [h4eq, k_add_assoc (ofNatK 2 : K), h2m1]
      have hB : (ofNatK 2 : K) + -1 + -ofNatK (p - 1) = 1 + -ofNatK (p - 1) := by rw [h2m1]
      rw [hA, hB, k_two_eq]
      rw [k_mul_neg ((1 : K) + 1 + 1 + -ofNatK (p - 1)) ((1 : K) + 1), k_neg_neg,
          k_mul_neg ((1 : K) + -ofNatK (p - 1)) ((1 : K) + 1),
          k_neg_add (-(((1 : K) + -ofNatK (p - 1)) * ((1 : K) + 1))) ((1 : K) + 1), k_neg_neg,
          k_left_distrib (halfK : K), k_mul_neg (halfK : K),
          k_mul_comm ((1 : K) + 1 + 1 + -ofNatK (p - 1)) ((1 : K) + 1),
          k_mul_comm ((1 : K) + -ofNatK (p - 1)) ((1 : K) + 1),
          k_half_two_mul, k_half_two_mul, k_half_mul_two]
      rw [hp_sub, k_left_distrib ((1 : K) + 1), k_mul_neg, k_mul_one, k_neg_add, k_neg_neg,
          k_right_distrib (1 : K) 1 (ofNatK (p - 1)), k_one_mul, k_neg_add]
      have ha : ∀ a b c d : K, (a + b) + (c + d) = (a + c) + (b + d) := by
        intro a b c d
        rw [k_add_assoc, ← k_add_assoc b c, k_add_comm b c, k_add_assoc c b, ← k_add_assoc]
      calc (((1 : K) + 1 + 1 + -ofNatK (p - 1)) + -1) + ((1 + -ofNatK (p - 1)) + -1)
          = ((1 + 1 + 1 + -1) + (1 + -1)) + (-ofNatK (p - 1) + -ofNatK (p - 1)) := by
              rw [k_add_assoc ((1 : K) + 1 + 1) (-ofNatK (p - 1)) (-1),
                  k_add_comm (-ofNatK (p - 1)) (-1),
                  ← k_add_assoc ((1 : K) + 1 + 1) (-1) (-ofNatK (p - 1)),
                  k_add_assoc (1 : K) (-ofNatK (p - 1)) (-1),
                  k_add_comm (-ofNatK (p - 1)) (-1),
                  ← k_add_assoc (1 : K) (-1) (-ofNatK (p - 1)),
                  ha]
        _ = (((1 : K) + 1) + 0) + (-ofNatK (p - 1) + -ofNatK (p - 1)) := by
              rw [k_add_assoc ((1 : K) + 1) 1 (-1), k_add_right_neg, k_add_zero]
        _ = (-ofNatK (p - 1) + -ofNatK (p - 1)) + ((1 : K) + 1) := by
              rw [k_add_zero, k_add_comm]
  · have hnot : ¬(m' = 0 ∧ n' = 2) := h02
    have hf : ¬(m' = 0 ∧ n' = 2 ∧ 2 ≤ p) := fun hx => hnot ⟨hx.1, hx.2.1⟩
    by_cases hn0 : n' = 0
    · subst hn0; simp [k_mul_zero, k_neg_zero, k_add_zero]
    · by_cases hnp : n' > p
      · simp [hf, hnp, k_mul_zero, k_neg_zero, k_add_zero]
      · by_cases hneq2 : n' = 2
        · subst hneq2
          have hmne0 : m' ≠ 0 := fun h => hnot ⟨h, rfl⟩
          simp [hmne0, k_mul_zero, k_neg_zero, k_add_zero]
        · have hnm1ne1 : n' - 1 ≠ 1 := by omega
          simp [hn0, hnp, hneq2, hnm1ne1, k_mul_zero, k_neg_zero, k_add_zero]

end FockSpacePBF

end ParaparticleJC

-- Axiom checks for all main theorems (must be strictly a subset of [propext, Classical.choice, Quot.sound])
#print axioms ParaparticleJC.pbf_Qp_sq_zero
#print axioms ParaparticleJC.pbf_Qm_sq_zero
#print axioms ParaparticleJC.pbf_anticomm_Qp_Qm
#print axioms ParaparticleJC.pbf_Hinteract_sq
#print axioms ParaparticleJC.pfb_Cp_sq_zero
#print axioms ParaparticleJC.pfb_Cm_sq_zero
#print axioms ParaparticleJC.pfb_anticomm_Cp_Cm
#print axioms ParaparticleJC.pfb_HinteractComm_sq
#print axioms ParaparticleJC.sar_Hdyn_eq_Hfree
#print axioms ParaparticleJC.scr_HdynComm_eq_Hfree
#print axioms ParaparticleJC.comm_Nb_Nf
#print axioms ParaparticleJC.Hfree_eigen_on_weight
#print axioms ParaparticleJC.pbf_Hdyn_doublet_spectral
#print axioms ParaparticleJC.pfb_HdynComm_doublet_spectral
#print axioms ParaparticleJC.basis_decomp_n0
#print axioms ParaparticleJC.basis_decomp_m0
#print axioms ParaparticleJC.basis_decomp_np
#print axioms ParaparticleJC.basis_decomp_interior_odd
#print axioms ParaparticleJC.basis_decomp_interior_even
#print axioms ParaparticleJC.pbf_fock_Cp_sq_witness
