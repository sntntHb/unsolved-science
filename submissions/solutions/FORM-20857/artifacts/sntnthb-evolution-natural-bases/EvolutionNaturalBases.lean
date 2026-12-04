/-
  EvolutionNaturalBases.lean
  Pure Lean 4 (v4.36.0) Formalization — Zero external imports

  Complete, loophole-free resolution of Question 14 (Natural bases of non-perfect
  algebras) from:
    Ivan Kaygorodov, Candido Martin Gonzalez, and Antonio Viruel,
    "Evolution algebras: a survey of results and a list of open problems",
    arXiv:2610.22248 [math.RA], October 2026 (unsolved-science ID: FORM-20857).
-/

set_option autoImplicit false

namespace EvolutionNaturalBases

/-! ## Section 1: Self-Contained Field and Finite-Sum Infrastructure -/

class MyField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)

section FieldBasics

variable {K : Type} [MyField K]

def fSub (a b : K) : K := MyField.add a (MyField.neg b)
def fDiv (a b : K) : K := MyField.mul a (MyField.inv b)
def fTwo (K : Type) [MyField K] : K := MyField.add MyField.one MyField.one

theorem add_zero_f (a : K) : MyField.add a MyField.zero = a := by
  rw [MyField.add_comm, MyField.zero_add]

theorem neg_add_f (a : K) : MyField.add (MyField.neg a) a = MyField.zero := by
  rw [MyField.add_comm, MyField.add_neg]

theorem mul_one_f (a : K) : MyField.mul a MyField.one = a := by
  rw [MyField.mul_comm, MyField.one_mul]

theorem right_distrib_f (a b c : K) :
    MyField.mul (MyField.add a b) c = MyField.add (MyField.mul a c) (MyField.mul b c) := by
  rw [MyField.mul_comm, MyField.left_distrib, MyField.mul_comm c a, MyField.mul_comm c b]

theorem zero_mul_f (a : K) : MyField.mul MyField.zero a = MyField.zero := by
  have h : MyField.add (MyField.mul MyField.zero a) (MyField.mul MyField.zero a) =
      MyField.mul MyField.zero a := by
    rw [← right_distrib_f, MyField.zero_add]
  have h2 := congrArg (fun x => MyField.add x (MyField.neg (MyField.mul MyField.zero a))) h
  rw [MyField.add_assoc, MyField.add_neg, add_zero_f] at h2
  exact h2

theorem mul_zero_f (a : K) : MyField.mul a MyField.zero = MyField.zero := by
  rw [MyField.mul_comm, zero_mul_f]

theorem neg_mul_f (a b : K) :
    MyField.mul (MyField.neg a) b = MyField.neg (MyField.mul a b) := by
  have h : MyField.add (MyField.mul a b) (MyField.mul (MyField.neg a) b) = MyField.zero := by
    rw [← right_distrib_f, MyField.add_neg, zero_mul_f]
  have h2 := congrArg (fun x => MyField.add (MyField.neg (MyField.mul a b)) x) h
  rw [← MyField.add_assoc, neg_add_f, MyField.zero_add, add_zero_f] at h2
  exact h2

theorem mul_neg_f (a b : K) :
    MyField.mul a (MyField.neg b) = MyField.neg (MyField.mul a b) := by
  rw [MyField.mul_comm, neg_mul_f, MyField.mul_comm]

theorem neg_neg_f (a : K) : MyField.neg (MyField.neg a) = a := by
  have h : MyField.add (MyField.neg a) (MyField.neg (MyField.neg a)) = MyField.zero :=
    MyField.add_neg _
  have h2 := congrArg (fun x => MyField.add a x) h
  rw [← MyField.add_assoc, MyField.add_neg, MyField.zero_add, add_zero_f] at h2
  exact h2

theorem neg_zero_f : MyField.neg (MyField.zero : K) = MyField.zero := by
  have h : MyField.add (MyField.zero : K) (MyField.neg MyField.zero) = MyField.zero :=
    MyField.add_neg _
  rw [MyField.zero_add] at h
  exact h

theorem neg_add_distrib_f (a b : K) :
    MyField.neg (MyField.add a b) = MyField.add (MyField.neg a) (MyField.neg b) := by
  have h : MyField.add (MyField.add a b) (MyField.add (MyField.neg a) (MyField.neg b)) =
      MyField.zero := by
    rw [MyField.add_assoc, ← MyField.add_assoc b (MyField.neg a) (MyField.neg b)]
    rw [MyField.add_comm b (MyField.neg a), MyField.add_assoc (MyField.neg a) b (MyField.neg b)]
    rw [MyField.add_neg, add_zero_f, MyField.add_neg]
  have h2 := congrArg (fun x => MyField.add (MyField.neg (MyField.add a b)) x) h
  rw [← MyField.add_assoc, neg_add_f, MyField.zero_add, add_zero_f] at h2
  exact h2.symm

theorem add_left_cancel_f {a b c : K} (h : MyField.add a b = MyField.add a c) : b = c := by
  have h2 := congrArg (fun x => MyField.add (MyField.neg a) x) h
  rw [← MyField.add_assoc, ← MyField.add_assoc, neg_add_f, MyField.zero_add, MyField.zero_add] at h2
  exact h2

theorem add_right_cancel_f {a b c : K} (h : MyField.add a c = MyField.add b c) : a = b := by
  rw [MyField.add_comm a c, MyField.add_comm b c] at h
  exact add_left_cancel_f h

theorem sub_eq_zero_iff_f (a b : K) : fSub a b = MyField.zero ↔ a = b := by
  constructor
  · intro h
    unfold fSub at h
    have h2 := congrArg (fun x => MyField.add x b) h
    rw [MyField.add_assoc, neg_add_f, add_zero_f, MyField.zero_add] at h2
    exact h2
  · intro h
    subst h
    exact MyField.add_neg a

theorem inv_mul_cancel_f {a : K} (ha : a ≠ MyField.zero) :
    MyField.mul (MyField.inv a) a = MyField.one := by
  rw [MyField.mul_comm]
  exact MyField.mul_inv_cancel a ha

theorem mul_eq_zero_iff_f {a b : K} :
    MyField.mul a b = MyField.zero ↔ a = MyField.zero ∨ b = MyField.zero := by
  constructor
  · intro h
    by_cases ha : a = MyField.zero
    · exact Or.inl ha
    · right
      have h2 := congrArg (fun x => MyField.mul (MyField.inv a) x) h
      rw [← MyField.mul_assoc, inv_mul_cancel_f ha, MyField.one_mul, mul_zero_f] at h2
      exact h2
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul_f b
    · exact mul_zero_f a

theorem mul_ne_zero_f {a b : K} (ha : a ≠ MyField.zero) (hb : b ≠ MyField.zero) :
    MyField.mul a b ≠ MyField.zero := by
  intro h
  rcases (mul_eq_zero_iff_f.mp h) with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero_f {a : K} (ha : a ≠ MyField.zero) : MyField.inv a ≠ MyField.zero := by
  intro h
  have h1 := MyField.mul_inv_cancel a ha
  rw [h, mul_zero_f] at h1
  exact MyField.zero_ne_one h1

theorem mul_left_cancel_f {a b c : K} (ha : a ≠ MyField.zero)
    (h : MyField.mul a b = MyField.mul a c) : b = c := by
  have h2 := congrArg (fun x => MyField.mul (MyField.inv a) x) h
  rw [← MyField.mul_assoc, ← MyField.mul_assoc, inv_mul_cancel_f ha, MyField.one_mul, MyField.one_mul] at h2
  exact h2

theorem mul_right_cancel_f {a b c : K} (hc : c ≠ MyField.zero)
    (h : MyField.mul a c = MyField.mul b c) : a = b := by
  rw [MyField.mul_comm a c, MyField.mul_comm b c] at h
  exact mul_left_cancel_f hc h

theorem sq_eq_sq_iff_f (a b : K) :
    MyField.mul a a = MyField.mul b b ↔ a = b ∨ a = MyField.neg b := by
  have hdiff : MyField.mul (MyField.add a b) (fSub a b) =
      fSub (MyField.mul a a) (MyField.mul b b) := by
    unfold fSub
    rw [MyField.left_distrib, right_distrib_f, right_distrib_f]
    rw [mul_neg_f, mul_neg_f]
    rw [MyField.mul_comm b a]
    rw [MyField.add_assoc, ← MyField.add_assoc (MyField.mul a b) (MyField.neg (MyField.mul a b)) (MyField.neg (MyField.mul b b))]
    rw [MyField.add_neg, MyField.zero_add]
  constructor
  · intro h
    have h0 : fSub (MyField.mul a a) (MyField.mul b b) = MyField.zero :=
      (sub_eq_zero_iff_f _ _).mpr h
    rw [← hdiff] at h0
    rcases mul_eq_zero_iff_f.mp h0 with hadd | hsub
    · right
      have h2 := congrArg (fun x => MyField.add x (MyField.neg b)) hadd
      rw [MyField.add_assoc, MyField.add_neg, add_zero_f, MyField.zero_add] at h2
      exact h2
    · left
      exact (sub_eq_zero_iff_f _ _).mp hsub
  · intro h
    rcases h with rfl | rfl
    · rfl
    · rw [neg_mul_f, mul_neg_f, neg_neg_f]

theorem eq_neg_self_iff_two_eq_zero (a : K) (ha : a ≠ MyField.zero) :
    a = MyField.neg a ↔ fTwo K = MyField.zero := by
  have h : MyField.add a a = MyField.mul (fTwo K) a := by
    unfold fTwo
    rw [right_distrib_f, MyField.one_mul]
  constructor
  · intro h1
    have h2 : MyField.add a a = MyField.zero := by
      conv => lhs; rhs; rw [h1]
      exact MyField.add_neg a
    rw [h] at h2
    rcases mul_eq_zero_iff_f.mp h2 with htwo | ha0
    · exact htwo
    · exact False.elim (ha ha0)
  · intro htwo
    have h2 : MyField.add a a = MyField.zero := by
      rw [h, htwo, zero_mul_f]
    have h3 := congrArg (fun x => MyField.add x (MyField.neg a)) h2
    rw [MyField.add_assoc, MyField.add_neg, add_zero_f, MyField.zero_add] at h3
    exact h3

end FieldBasics

structure IsInfiniteField (K : Type) [MyField K] where
  enum : Nat → K
  injective : ∀ m n : Nat, enum m = enum n → m = n

structure IsFiniteField (K : Type) [MyField K] where
  elems : List K
  elems_nodup : elems.Nodup
  elems_mem : ∀ x : K, x ∈ elems

/-! ## Section 2: Finite Sums and Vectors -/

section FinSumSection

variable {K : Type} [MyField K]

def finSumAux (n : Nat) : (k : Nat) → (k ≤ n) → (Fin n → K) → K
  | 0, _, _ => MyField.zero
  | k + 1, hk, f =>
      MyField.add (finSumAux n k (Nat.le_of_succ_le hk) f)
        (f ⟨k, hk⟩)

def finSum {n : Nat} (f : Fin n → K) : K :=
  finSumAux n n (Nat.le_refl n) f

theorem finSumAux_zero (n k : Nat) (hk : k ≤ n) :
    finSumAux n k hk (fun _ : Fin n => (MyField.zero : K)) = MyField.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk), MyField.zero_add]

theorem finSum_zero (n : Nat) :
    finSum (fun _ : Fin n => (MyField.zero : K)) = MyField.zero :=
  finSumAux_zero n n (Nat.le_refl n)

theorem finSumAux_add (n k : Nat) (hk : k ≤ n) (f g : Fin n → K) :
    finSumAux n k hk (fun i => MyField.add (f i) (g i)) =
      MyField.add (finSumAux n k hk f) (finSumAux n k hk g) := by
  induction k with
  | zero =>
      simp only [finSumAux]
      rw [MyField.zero_add]
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      rw [MyField.add_assoc, ← MyField.add_assoc (finSumAux n k _ g) (f ⟨k, hk⟩) (g ⟨k, hk⟩)]
      rw [MyField.add_comm (finSumAux n k _ g) (f ⟨k, hk⟩)]
      rw [MyField.add_assoc (f ⟨k, hk⟩) (finSumAux n k _ g) (g ⟨k, hk⟩)]
      rw [← MyField.add_assoc]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => MyField.add (f i) (g i)) = MyField.add (finSum f) (finSum g) :=
  finSumAux_add n n (Nat.le_refl n) f g

theorem finSumAux_smul_left (n k : Nat) (hk : k ≤ n) (c : K) (f : Fin n → K) :
    finSumAux n k hk (fun i => MyField.mul c (f i)) =
      MyField.mul c (finSumAux n k hk f) := by
  induction k with
  | zero =>
      simp only [finSumAux]
      rw [mul_zero_f]
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk), ← MyField.left_distrib]

theorem finSum_smul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => MyField.mul c (f i)) = MyField.mul c (finSum f) :=
  finSumAux_smul_left n n (Nat.le_refl n) c f

theorem finSum_smul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => MyField.mul (f i) c) = MyField.mul (finSum f) c := by
  have h1 : (fun i => MyField.mul (f i) c) = (fun i => MyField.mul c (f i)) := by
    funext i; exact MyField.mul_comm (f i) c
  rw [h1, finSum_smul_left, MyField.mul_comm]

theorem finSumAux_ext (n k : Nat) (hk : k ≤ n) (f g : Fin n → K)
    (h : ∀ i : Fin n, i.val < k → f i = g i) :
    finSumAux n k hk f = finSumAux n k hk g := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi))]
      rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  finSumAux_ext n n (Nat.le_refl n) f g (fun i _ => h i)

theorem finSumAux_single (n k : Nat) (hk : k ≤ n) (j : Fin n) (c : K) :
    finSumAux n k hk (fun i => if i = j then c else MyField.zero) =
      if j.val < k then c else MyField.zero := by
  induction k with
  | zero =>
      simp only [finSumAux, Nat.not_lt_zero, ite_false]
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hjk : j.val = k
      · have heq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hjk.symm
        have hnotlt : ¬ (j.val < k) := by rw [hjk]; exact Nat.lt_irrefl k
        have hlt : j.val < k + 1 := by rw [hjk]; exact Nat.lt_succ_self k
        simp only [heq, ↓reduceIte, hnotlt, hlt, MyField.zero_add]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun hh => hjk (congrArg Fin.val hh).symm
        have hlt_iff : j.val < k + 1 ↔ j.val < k :=
          ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hjk, Nat.lt_succ_of_lt⟩
        by_cases hjlt : j.val < k
        · have hjlt1 : j.val < k + 1 := Nat.lt_succ_of_lt hjlt
          simp only [hne, ↓reduceIte, hjlt, hjlt1, add_zero_f]
        · have hnotlt1 : ¬ (j.val < k + 1) := fun hh => hjlt (hlt_iff.mp hh)
          simp only [hne, ↓reduceIte, hjlt, hnotlt1, MyField.zero_add]

theorem finSum_single {n : Nat} (j : Fin n) (c : K) :
    finSum (fun i => if i = j then c else MyField.zero) = c := by
  have h := finSumAux_single n n (Nat.le_refl n) j c
  simp only [j.isLt, ↓reduceIte] at h
  exact h

theorem finSumAux_comm (m n k : Nat) (hk : k ≤ m) (f : Fin m → Fin n → K) :
    finSumAux m k hk (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSumAux m k hk (fun i => f i j)) := by
  induction k with
  | zero =>
      simp only [finSumAux]
      rw [finSum_zero]
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      rw [← finSum_add]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) :=
  finSumAux_comm m n m (Nat.le_refl m) f

theorem finSumAux_eq_zero_of_all_zero (n k : Nat) (hk : k ≤ n) (f : Fin n → K)
    (hz : ∀ i : Fin n, i.val < k → f i = MyField.zero) :
    finSumAux n k hk f = MyField.zero := by
  rw [finSumAux_ext n k hk f (fun _ => MyField.zero) hz, finSumAux_zero]

theorem finSum_eq_zero_of_all_zero {n : Nat} (f : Fin n → K)
    (hz : ∀ i, f i = MyField.zero) : finSum f = MyField.zero :=
  finSumAux_eq_zero_of_all_zero n n (Nat.le_refl n) f (fun i _ => hz i)

theorem finSumAux_single_eq (n k : Nat) (hk : k ≤ n) (j : Fin n) (f : Fin n → K)
    (hz : ∀ i : Fin n, i ≠ j → f i = MyField.zero) :
    finSumAux n k hk f = if j.val < k then f j else MyField.zero := by
  have h1 : finSumAux n k hk f =
      finSumAux n k hk (fun i => if i = j then f j else MyField.zero) := by
    apply finSumAux_ext
    intro i _
    by_cases h : i = j
    · subst h; simp
    · simp [h, hz i h]
  rw [h1, finSumAux_single]

theorem finSum_eq_single {n : Nat} (j : Fin n) (f : Fin n → K)
    (hz : ∀ i, i ≠ j → f i = MyField.zero) : finSum f = f j := by
  have h := finSumAux_single_eq n n (Nat.le_refl n) j f hz
  simp only [j.isLt, ↓reduceIte] at h
  exact h

theorem finSum_eq_two {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) (f : Fin n → K)
    (hz : ∀ k : Fin n, k ≠ i0 → k ≠ j0 → f k = MyField.zero) :
    finSum f = MyField.add (f i0) (f j0) := by
  have h1 : f = fun k => MyField.add (if k = i0 then f i0 else MyField.zero)
      (if k = j0 then f j0 else MyField.zero) := by
    funext k
    by_cases hki : k = i0
    · subst hki
      have hkj : k ≠ j0 := hij
      simp [hkj, add_zero_f]
    · by_cases hkj : k = j0
      · subst hkj; simp [hki, MyField.zero_add]
      · simp [hki, hkj, hz k hki hkj, MyField.zero_add]
  conv => lhs; rw [h1]
  rw [finSum_add, finSum_single, finSum_single]

end FinSumSection

/-! ## Section 3: Vector Spaces, Bases, Evolution Algebras, and Automorphisms -/

section AlgebraCore

variable {K : Type} [MyField K]

abbrev Vec (K : Type) (n : Nat) : Type := Fin n → K

def vZero (K : Type) [MyField K] (n : Nat) : Vec K n := fun _ => MyField.zero

def vAdd {n : Nat} (u v : Vec K n) : Vec K n := fun i => MyField.add (u i) (v i)

def vSmul {n : Nat} (c : K) (u : Vec K n) : Vec K n := fun i => MyField.mul c (u i)

def stdBasis (K : Type) [MyField K] (n : Nat) (i : Fin n) : Vec K n :=
  fun j => if i = j then MyField.one else MyField.zero

theorem stdBasis_apply_self {n : Nat} (i : Fin n) :
    stdBasis K n i i = MyField.one := by
  simp [stdBasis]

theorem stdBasis_apply_ne {n : Nat} {i j : Fin n} (h : i ≠ j) :
    stdBasis K n i j = MyField.zero := by
  simp [stdBasis, h]

theorem vSmul_zero {n : Nat} (v : Vec K n) : vSmul (MyField.zero : K) v = vZero K n := by
  funext i; exact zero_mul_f (v i)

theorem vSmul_vZero {n : Nat} (c : K) : vSmul c (vZero K n) = vZero K n := by
  funext i; exact mul_zero_f c

theorem vSmul_one {n : Nat} (v : Vec K n) : vSmul (MyField.one : K) v = v := by
  funext i; exact MyField.one_mul (v i)

theorem vSmul_smul {n : Nat} (a b : K) (v : Vec K n) :
    vSmul a (vSmul b v) = vSmul (MyField.mul a b) v := by
  funext i; exact (MyField.mul_assoc a b (v i)).symm

theorem vSmul_eq_zero_iff {n : Nat} (c : K) (v : Vec K n) :
    vSmul c v = vZero K n ↔ c = MyField.zero ∨ v = vZero K n := by
  constructor
  · intro h
    by_cases hc : c = MyField.zero
    · exact Or.inl hc
    · right
      funext i
      have hi := congrFun h i
      dsimp [vSmul, vZero] at hi
      rcases mul_eq_zero_iff_f.mp hi with hc0 | hvi
      · exact False.elim (hc hc0)
      · exact hvi
  · intro h
    rcases h with rfl | rfl
    · exact vSmul_zero v
    · exact vSmul_vZero c

theorem vec_eq_finSum_stdBasis {n : Nat} (v : Vec K n) :
    ∀ k : Fin n, v k = finSum (fun i => MyField.mul (v i) (stdBasis K n i k)) := by
  intro k
  have h1 : (fun i : Fin n => MyField.mul (v i) (stdBasis K n i k)) =
      (fun i : Fin n => if i = k then v k else MyField.zero) := by
    funext i
    by_cases h : i = k
    · subst h; simp [stdBasis, mul_one_f]
    · simp [stdBasis, h, mul_zero_f]
  rw [h1, finSum_single]

structure IsBasis (K : Type) [MyField K] (n : Nat) (F : Fin n → Vec K n) : Prop where
  linIndep : ∀ c : Fin n → K, (∀ k : Fin n, finSum (fun p => MyField.mul (c p) (F p k)) = MyField.zero) →
    ∀ p : Fin n, c p = MyField.zero
  spans : ∀ v : Vec K n, ∃ c : Fin n → K, ∀ k : Fin n,
    v k = finSum (fun p => MyField.mul (c p) (F p k))

theorem stdBasis_isBasis (K : Type) [MyField K] (n : Nat) : IsBasis K n (stdBasis K n) := by
  refine ⟨?_, ?_⟩
  · intro c hc p
    have hp := hc p
    have h1 : (fun q : Fin n => MyField.mul (c q) (stdBasis K n q p)) =
        (fun q : Fin n => if q = p then c p else MyField.zero) := by
      funext q
      by_cases h : q = p
      · subst h; simp [stdBasis, mul_one_f]
      · simp [stdBasis, h, mul_zero_f]
    rw [h1, finSum_single] at hp
    exact hp
  · intro v
    exact ⟨v, vec_eq_finSum_stdBasis v⟩

theorem isBasis_of_inv_matrix {n : Nat} (F : Fin n → Vec K n) (Cinv : Fin n → Fin n → K)
    (hLeft : ∀ p q : Fin n, finSum (fun k => MyField.mul (F p k) (Cinv k q)) =
      if p = q then MyField.one else MyField.zero)
    (hRight : ∀ i k : Fin n, finSum (fun p => MyField.mul (Cinv i p) (F p k)) =
      if i = k then MyField.one else MyField.zero) :
    IsBasis K n F := by
  refine ⟨?_, ?_⟩
  · intro c hc q
    have hsum : finSum (fun k => MyField.mul (finSum (fun p => MyField.mul (c p) (F p k))) (Cinv k q)) =
        MyField.zero := by
      apply finSum_eq_zero_of_all_zero
      intro k
      rw [hc k, zero_mul_f]
    have hlhs : finSum (fun k => MyField.mul (finSum (fun p => MyField.mul (c p) (F p k))) (Cinv k q)) =
        finSum (fun p => MyField.mul (c p) (finSum (fun k => MyField.mul (F p k) (Cinv k q)))) := by
      calc
        finSum (fun k => MyField.mul (finSum (fun p => MyField.mul (c p) (F p k))) (Cinv k q))
            = finSum (fun k => finSum (fun p => MyField.mul (MyField.mul (c p) (F p k)) (Cinv k q))) := by
                apply finSum_congr; intro k; rw [← finSum_smul_right]
        _ = finSum (fun p => finSum (fun k => MyField.mul (c p) (MyField.mul (F p k) (Cinv k q)))) := by
                rw [finSum_comm]
                apply finSum_congr; intro p; apply finSum_congr; intro k; exact MyField.mul_assoc _ _ _
        _ = finSum (fun p => MyField.mul (c p) (finSum (fun k => MyField.mul (F p k) (Cinv k q)))) := by
                apply finSum_congr; intro p; exact finSum_smul_left _ _
    rw [hlhs] at hsum
    have hred : (fun p => MyField.mul (c p) (finSum (fun k => MyField.mul (F p k) (Cinv k q)))) =
        (fun p => if p = q then c q else MyField.zero) := by
      funext p
      rw [hLeft p q]
      by_cases hpq : p = q
      · subst hpq; simp [mul_one_f]
      · simp [hpq, mul_zero_f]
    rw [hred, finSum_single] at hsum
    exact hsum
  · intro v
    refine ⟨fun p => finSum (fun i => MyField.mul (v i) (Cinv i p)), ?_⟩
    intro k
    calc
      v k = finSum (fun i => MyField.mul (v i) (if i = k then MyField.one else MyField.zero)) := by
            have hh : (fun i : Fin n => MyField.mul (v i) (if i = k then MyField.one else MyField.zero)) =
                (fun i : Fin n => if i = k then v k else MyField.zero) := by
              funext i
              by_cases h : i = k
              · subst h; simp [mul_one_f]
              · simp [h, mul_zero_f]
            rw [hh, finSum_single]
      _ = finSum (fun i => MyField.mul (v i) (finSum (fun p => MyField.mul (Cinv i p) (F p k)))) := by
            apply finSum_congr; intro i; rw [hRight i k]
      _ = finSum (fun i => finSum (fun p => MyField.mul (MyField.mul (v i) (Cinv i p)) (F p k))) := by
            apply finSum_congr; intro i
            rw [← finSum_smul_left]
            apply finSum_congr; intro p; exact (MyField.mul_assoc _ _ _).symm
      _ = finSum (fun p => MyField.mul (finSum (fun i => MyField.mul (v i) (Cinv i p))) (F p k)) := by
            rw [finSum_comm]
            apply finSum_congr; intro p; rw [← finSum_smul_right]

structure EvoAlg (K : Type) [MyField K] (n : Nat) where
  sq : Fin n → Vec K n

def EvoAlg.mul {n : Nat} (A : EvoAlg K n) (x y : Vec K n) : Vec K n :=
  fun k => finSum (fun i => MyField.mul (MyField.mul (x i) (y i)) (A.sq i k))

theorem EvoAlg.mul_comm {n : Nat} (A : EvoAlg K n) (x y : Vec K n) :
    A.mul x y = A.mul y x := by
  funext k
  unfold EvoAlg.mul
  apply finSum_congr
  intro i
  rw [MyField.mul_comm (x i) (y i)]

theorem EvoAlg.mul_add_left {n : Nat} (A : EvoAlg K n) (x y z : Vec K n) :
    A.mul (vAdd x y) z = vAdd (A.mul x z) (A.mul y z) := by
  funext k
  unfold EvoAlg.mul vAdd
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [right_distrib_f, right_distrib_f]

theorem EvoAlg.mul_smul_left {n : Nat} (A : EvoAlg K n) (c : K) (x y : Vec K n) :
    A.mul (vSmul c x) y = vSmul c (A.mul x y) := by
  funext k
  unfold EvoAlg.mul vSmul
  rw [← finSum_smul_left]
  apply finSum_congr
  intro i
  rw [MyField.mul_assoc c (x i) (y i), MyField.mul_assoc c _ (A.sq i k)]

theorem EvoAlg.mul_smul_right {n : Nat} (A : EvoAlg K n) (x : Vec K n) (c : K) (y : Vec K n) :
    A.mul x (vSmul c y) = vSmul c (A.mul x y) := by
  rw [A.mul_comm, A.mul_smul_left, A.mul_comm]

theorem EvoAlg.mul_zero_left {n : Nat} (A : EvoAlg K n) (y : Vec K n) :
    A.mul (vZero K n) y = vZero K n := by
  funext k
  unfold EvoAlg.mul vZero
  apply finSum_eq_zero_of_all_zero
  intro i; rw [zero_mul_f, zero_mul_f]

theorem EvoAlg.mul_stdBasis_self {n : Nat} (A : EvoAlg K n) (i : Fin n) :
    A.mul (stdBasis K n i) (stdBasis K n i) = A.sq i := by
  funext k
  unfold EvoAlg.mul
  rw [finSum_eq_single i]
  · simp [stdBasis, MyField.one_mul]
  · intro j hj
    have hij : i ≠ j := fun h => hj h.symm
    simp [stdBasis, hij, zero_mul_f]

theorem EvoAlg.mul_stdBasis_ne {n : Nat} (A : EvoAlg K n) {i j : Fin n} (h : i ≠ j) :
    A.mul (stdBasis K n i) (stdBasis K n j) = vZero K n := by
  funext k
  unfold EvoAlg.mul vZero
  apply finSum_eq_zero_of_all_zero
  intro r
  by_cases hr : i = r
  · subst hr
    have hjr : j ≠ i := fun hh => h hh.symm
    simp [stdBasis, hjr, mul_zero_f, zero_mul_f]
  · simp [stdBasis, hr, zero_mul_f]

theorem EvoAlg.mul_stdBasis_left {n : Nat} (A : EvoAlg K n) (i : Fin n) (x : Vec K n) :
    A.mul (stdBasis K n i) x = vSmul (x i) (A.sq i) := by
  funext k
  unfold EvoAlg.mul vSmul
  rw [finSum_eq_single i]
  · simp [stdBasis, MyField.one_mul, MyField.mul_comm (x i) (A.sq i k)]
  · intro j hj
    have hij : i ≠ j := fun hh => hj hh.symm
    simp [stdBasis, hij, zero_mul_f]

theorem EvoAlg.mul_finSum_left {m n : Nat} (A : EvoAlg K n)
    (c : Fin m → K) (f : Fin m → Vec K n) (y : Vec K n) :
    A.mul (fun k => finSum (fun p => MyField.mul (c p) (f p k))) y =
      fun k => finSum (fun p => MyField.mul (c p) (A.mul (f p) y k)) := by
  funext k
  unfold EvoAlg.mul
  calc
    finSum (fun i => MyField.mul (MyField.mul (finSum (fun p => MyField.mul (c p) (f p i))) (y i)) (A.sq i k))
        = finSum (fun i => finSum (fun p => MyField.mul (MyField.mul (c p) (f p i)) (MyField.mul (y i) (A.sq i k)))) := by
            apply finSum_congr; intro i
            rw [← finSum_smul_right, ← finSum_smul_right]
            apply finSum_congr; intro p; exact MyField.mul_assoc _ _ _
    _ = finSum (fun p => finSum (fun i => MyField.mul (c p) (MyField.mul (MyField.mul (f p i) (y i)) (A.sq i k)))) := by
            rw [finSum_comm]
            apply finSum_congr; intro p; apply finSum_congr; intro i
            rw [MyField.mul_assoc (c p) (f p i) _, MyField.mul_assoc (f p i) (y i) (A.sq i k)]
    _ = finSum (fun p => MyField.mul (c p) (finSum (fun i => MyField.mul (MyField.mul (f p i) (y i)) (A.sq i k)))) := by
            apply finSum_congr; intro p; exact finSum_smul_left _ _

def IsNonDegenerate {n : Nat} (A : EvoAlg K n) : Prop :=
  ∀ i : Fin n, A.sq i ≠ vZero K n

theorem nonDegenerate_iff_annihilator_zero {n : Nat} (A : EvoAlg K n) :
    IsNonDegenerate A ↔ ∀ x : Vec K n, (∀ y : Vec K n, A.mul x y = vZero K n) → x = vZero K n := by
  constructor
  · intro hnd x hx
    funext i
    have hi := hx (stdBasis K n i)
    rw [A.mul_comm, A.mul_stdBasis_left] at hi
    rcases (vSmul_eq_zero_iff (x i) (A.sq i)).mp hi with hxi | hsq
    · exact hxi
    · exact False.elim (hnd i hsq)
  · intro hann i hsq
    have hx : ∀ y : Vec K n, A.mul (stdBasis K n i) y = vZero K n := by
      intro y
      rw [A.mul_stdBasis_left, hsq, vSmul_vZero]
    have h0 := hann (stdBasis K n i) hx
    have h1 := congrFun h0 i
    dsimp [stdBasis, vZero] at h1
    simp only [↓reduceIte] at h1
    exact MyField.zero_ne_one h1.symm

def IsNaturalBasis {n : Nat} (A : EvoAlg K n) (F : Fin n → Vec K n) : Prop :=
  IsBasis K n F ∧ ∀ p q : Fin n, p ≠ q → A.mul (F p) (F q) = vZero K n

theorem stdBasis_isNaturalBasis {n : Nat} (A : EvoAlg K n) :
    IsNaturalBasis A (stdBasis K n) :=
  ⟨stdBasis_isBasis K n, fun _ _ h => A.mul_stdBasis_ne h⟩

theorem naturalBasis_sq_ne_zero {n : Nat} (A : EvoAlg K n)
    (hnd : IsNonDegenerate A) {F : Fin n → Vec K n} (hF : IsNaturalBasis A F) :
    ∀ p : Fin n, A.mul (F p) (F p) ≠ vZero K n := by
  intro p hsq
  have hAnn : ∀ y : Vec K n, A.mul (F p) y = vZero K n := by
    intro y
    rcases hF.1.spans y with ⟨c, hc⟩
    have hy : y = fun k => finSum (fun q => MyField.mul (c q) (F q k)) := funext hc
    rw [hy, A.mul_comm, A.mul_finSum_left]
    funext k
    apply finSum_eq_zero_of_all_zero
    intro q
    by_cases hqp : q = p
    · subst hqp
      rw [hsq]; exact mul_zero_f _
    · rw [A.mul_comm (F q) (F p), hF.2 p q (fun hh => hqp hh.symm)]
      exact mul_zero_f _
  have hp0 := (nonDegenerate_iff_annihilator_zero A).mp hnd (F p) hAnn
  have hli := hF.1.linIndep (fun q => if q = p then MyField.one else MyField.zero)
  have hzero : ∀ k : Fin n,
      finSum (fun q => MyField.mul (if q = p then MyField.one else MyField.zero) (F q k)) =
        MyField.zero := by
    intro k
    rw [finSum_eq_single p]
    · simp only [↓reduceIte, MyField.one_mul]; rw [hp0]; rfl
    · intro q hq; simp [hq, zero_mul_f]
  have h1 := hli hzero p
  simp only [↓reduceIte] at h1
  exact MyField.zero_ne_one h1.symm

def BasisEquiv {n : Nat} (F G : Fin n → Vec K n) : Prop :=
  ∃ (σ : Fin n → Fin n) (σInv : Fin n → Fin n) (c : Fin n → K),
    (∀ p, σInv (σ p) = p) ∧ (∀ p, σ (σInv p) = p) ∧
    (∀ p, c p ≠ MyField.zero) ∧ (∀ p, G p = vSmul (c p) (F (σ p)))

theorem basisEquiv_refl {n : Nat} (F : Fin n → Vec K n) : BasisEquiv F F :=
  ⟨id, id, fun _ => MyField.one, fun _ => rfl, fun _ => rfl,
    fun _ h => MyField.zero_ne_one h.symm, fun _ => (vSmul_one _).symm⟩

theorem basisEquiv_symm {n : Nat} {F G : Fin n → Vec K n} (h : BasisEquiv F G) :
    BasisEquiv G F := by
  rcases h with ⟨σ, σInv, c, hL, hR, hc, hG⟩
  refine ⟨σInv, σ, fun p => MyField.inv (c (σInv p)), hR, hL,
    fun p => inv_ne_zero_f (hc (σInv p)), ?_⟩
  intro p
  rw [hG (σInv p), hR p, vSmul_smul, inv_mul_cancel_f (hc (σInv p)), vSmul_one]

theorem basisEquiv_trans {n : Nat} {F G H : Fin n → Vec K n}
    (h1 : BasisEquiv F G) (h2 : BasisEquiv G H) : BasisEquiv F H := by
  rcases h1 with ⟨σ1, σ1Inv, c1, hL1, hR1, hc1, hG⟩
  rcases h2 with ⟨σ2, σ2Inv, c2, hL2, hR2, hc2, hH⟩
  refine ⟨fun p => σ1 (σ2 p), fun p => σ2Inv (σ1Inv p),
    fun p => MyField.mul (c2 p) (c1 (σ2 p)), ?_, ?_, ?_, ?_⟩
  · intro p; dsimp; rw [hL1, hL2]
  · intro p; dsimp; rw [hR2, hR1]
  · intro p; exact mul_ne_zero_f (hc2 p) (hc1 (σ2 p))
  · intro p; rw [hH p, hG (σ2 p), vSmul_smul]

structure AlgAut {n : Nat} (A : EvoAlg K n) where
  toFun : Vec K n → Vec K n
  invFun : Vec K n → Vec K n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_add : ∀ x y, toFun (vAdd x y) = vAdd (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (vSmul c x) = vSmul c (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = A.mul (toFun x) (toFun y)

theorem AlgAut.map_zero {n : Nat} {A : EvoAlg K n} (φ : AlgAut A) :
    φ.toFun (vZero K n) = vZero K n := by
  have h := φ.map_smul (MyField.zero : K) (vZero K n)
  rw [vSmul_zero, vSmul_zero] at h
  exact h

theorem AlgAut.map_finSum {m n : Nat} {A : EvoAlg K n} (φ : AlgAut A)
    (c : Fin m → K) (f : Fin m → Vec K n) :
    φ.toFun (fun k => finSum (fun p => MyField.mul (c p) (f p k))) =
      fun k => finSum (fun p => MyField.mul (c p) (φ.toFun (f p) k)) := by
  suffices h : ∀ (s : Nat) (hs : s ≤ m),
      φ.toFun (fun k => finSumAux m s hs (fun p => MyField.mul (c p) (f p k))) =
        fun k => finSumAux m s hs (fun p => MyField.mul (c p) (φ.toFun (f p) k)) from
    h m (Nat.le_refl m)
  intro s
  induction s with
  | zero =>
      intro _; simp only [finSumAux]
      exact φ.map_zero
  | succ s ih =>
      intro hs
      have hs' := Nat.le_of_succ_le hs
      have hvec : (fun k => finSumAux m (s + 1) hs (fun p => MyField.mul (c p) (f p k))) =
          vAdd (fun k => finSumAux m s hs' (fun p => MyField.mul (c p) (f p k)))
               (vSmul (c ⟨s, hs⟩) (f ⟨s, hs⟩)) := rfl
      rw [hvec, φ.map_add, φ.map_smul, ih hs']
      rfl

theorem AlgAut.image_stdBasis_isNaturalBasis {n : Nat} {A : EvoAlg K n} (φ : AlgAut A) :
    IsNaturalBasis A (fun p => φ.toFun (stdBasis K n p)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc p
    have h0 : φ.toFun (fun k => finSum (fun q => MyField.mul (c q) (stdBasis K n q k))) =
        vZero K n := by
      rw [φ.map_finSum]
      funext k
      exact hc k
    have h1 := congrArg φ.invFun h0
    rw [φ.left_inv] at h1
    have hz : φ.invFun (vZero K n) = vZero K n := by
      have h2 := congrArg φ.invFun φ.map_zero
      rw [φ.left_inv] at h2
      exact h2.symm
    rw [hz] at h1
    exact (stdBasis_isBasis K n).linIndep c (fun k => congrFun h1 k) p
  · intro v
    rcases (stdBasis_isBasis K n).spans (φ.invFun v) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hinv : φ.invFun v = fun k => finSum (fun p => MyField.mul (c p) (stdBasis K n p k)) :=
      funext hc
    have hto := congrArg φ.toFun hinv
    rw [φ.right_inv, φ.map_finSum] at hto
    intro k
    exact congrFun hto k
  · intro p q hpq
    rw [← φ.map_mul, A.mul_stdBasis_ne hpq, φ.map_zero]

end AlgebraCore

/-! ## Section 4: Theorem 1 — Block-Orthogonal Characterization (Question 14 Part 1) -/

section Theorem1

variable {K : Type} [MyField K]

def Collinear {n : Nat} (A : EvoAlg K n) (i j : Fin n) : Prop :=
  ∃ c : K, c ≠ MyField.zero ∧ A.sq i = vSmul c (A.sq j)

theorem collinear_refl {n : Nat} (A : EvoAlg K n) (i : Fin n) : Collinear A i i :=
  ⟨MyField.one, fun h => MyField.zero_ne_one h.symm, (vSmul_one _).symm⟩

theorem collinear_symm {n : Nat} (A : EvoAlg K n) {i j : Fin n} (h : Collinear A i j) :
    Collinear A j i := by
  rcases h with ⟨c, hc, hsq⟩
  refine ⟨MyField.inv c, inv_ne_zero_f hc, ?_⟩
  rw [hsq, vSmul_smul, inv_mul_cancel_f hc, vSmul_one]

theorem collinear_trans {n : Nat} (A : EvoAlg K n) {i j k : Fin n}
    (h1 : Collinear A i j) (h2 : Collinear A j k) : Collinear A i k := by
  rcases h1 with ⟨c1, hc1, hsq1⟩
  rcases h2 with ⟨c2, hc2, hsq2⟩
  refine ⟨MyField.mul c1 c2, mul_ne_zero_f hc1 hc2, ?_⟩
  rw [hsq1, hsq2, vSmul_smul]

theorem naturalBasis_support_collinear {n : Nat} (A : EvoAlg K n) (hnd : IsNonDegenerate A)
    {F : Fin n → Vec K n} (hF : IsNaturalBasis A F) (p i j : Fin n)
    (hi : F p i ≠ MyField.zero) (hj : F p j ≠ MyField.zero) :
    Collinear A i j := by
  rcases hF.1.spans (stdBasis K n i) with ⟨lam, hlam⟩
  rcases hF.1.spans (stdBasis K n j) with ⟨mu, hmu⟩
  have hexpand : ∀ (u : Fin n) (coeff : Fin n → K),
      (∀ k, stdBasis K n u k = finSum (fun q => MyField.mul (coeff q) (F q k))) →
      vSmul (F p u) (A.sq u) = vSmul (coeff p) (A.mul (F p) (F p)) := by
    intro u coeff hcoeff
    have hsu : stdBasis K n u = fun k => finSum (fun q => MyField.mul (coeff q) (F q k)) :=
      funext hcoeff
    have hmul : A.mul (F p) (stdBasis K n u) =
        A.mul (F p) (fun k => finSum (fun q => MyField.mul (coeff q) (F q k))) := by
      rw [hsu]
    rw [A.mul_comm (F p) (stdBasis K n u), A.mul_stdBasis_left] at hmul
    rw [A.mul_comm (F p) _, A.mul_finSum_left] at hmul
    have hrhs : (fun k => finSum (fun q => MyField.mul (coeff q) (A.mul (F q) (F p) k))) =
        vSmul (coeff p) (A.mul (F p) (F p)) := by
      funext k
      rw [finSum_eq_single p]
      · rfl
      · intro q hqp
        rw [hF.2 q p hqp]; exact mul_zero_f _
    rw [hrhs] at hmul
    exact hmul
  have h1 := hexpand i lam hlam
  have h2 := hexpand j mu hmu
  have hlam_ne : lam p ≠ MyField.zero := by
    intro h0
    rw [h0, vSmul_zero] at h1
    rcases (vSmul_eq_zero_iff (F p i) (A.sq i)).mp h1 with hfi | hsqi
    · exact hi hfi
    · exact hnd i hsqi
  have hmu_ne : mu p ≠ MyField.zero := by
    intro h0
    rw [h0, vSmul_zero] at h2
    rcases (vSmul_eq_zero_iff (F p j) (A.sq j)).mp h2 with hfj | hsqj
    · exact hj hfj
    · exact hnd j hsqj
  have hsq_p1 : A.mul (F p) (F p) = vSmul (MyField.mul (MyField.inv (lam p)) (F p i)) (A.sq i) := by
    have hh := congrArg (vSmul (MyField.inv (lam p))) h1.symm
    rw [vSmul_smul, inv_mul_cancel_f hlam_ne, vSmul_one, vSmul_smul] at hh
    exact hh
  have hsq_p2 : A.mul (F p) (F p) = vSmul (MyField.mul (MyField.inv (mu p)) (F p j)) (A.sq j) := by
    have hh := congrArg (vSmul (MyField.inv (mu p))) h2.symm
    rw [vSmul_smul, inv_mul_cancel_f hmu_ne, vSmul_one, vSmul_smul] at hh
    exact hh
  have hrel : vSmul (MyField.mul (MyField.inv (lam p)) (F p i)) (A.sq i) =
      vSmul (MyField.mul (MyField.inv (mu p)) (F p j)) (A.sq j) :=
    hsq_p1.symm.trans hsq_p2
  have hcoeff1_ne : MyField.mul (MyField.inv (lam p)) (F p i) ≠ MyField.zero :=
    mul_ne_zero_f (inv_ne_zero_f hlam_ne) hi
  have hcoeff2_ne : MyField.mul (MyField.inv (mu p)) (F p j) ≠ MyField.zero :=
    mul_ne_zero_f (inv_ne_zero_f hmu_ne) hj
  refine ⟨MyField.mul (MyField.inv (MyField.mul (MyField.inv (lam p)) (F p i)))
      (MyField.mul (MyField.inv (mu p)) (F p j)),
    mul_ne_zero_f (inv_ne_zero_f hcoeff1_ne) hcoeff2_ne, ?_⟩
  have hh := congrArg (vSmul (MyField.inv (MyField.mul (MyField.inv (lam p)) (F p i)))) hrel
  rw [vSmul_smul, inv_mul_cancel_f hcoeff1_ne, vSmul_one, vSmul_smul] at hh
  exact hh

def InClass {n : Nat} (A : EvoAlg K n) (r : Fin n) (v : Vec K n) : Prop :=
  ∀ i : Fin n, v i ≠ MyField.zero → Collinear A i r

noncomputable def classWeight {n : Nat} (A : EvoAlg K n) (r i : Fin n) : K :=
  by
    classical
    exact if h : Collinear A i r then Classical.choose h else MyField.zero

theorem classWeight_spec {n : Nat} (A : EvoAlg K n) {r i : Fin n} (h : Collinear A i r) :
    classWeight A r i ≠ MyField.zero ∧ A.sq i = vSmul (classWeight A r i) (A.sq r) := by
  classical
  unfold classWeight
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · rename_i hn
    exact False.elim (hn h)

theorem classWeight_zero_of_not_collinear {n : Nat} (A : EvoAlg K n) {r i : Fin n}
    (h : ¬ Collinear A i r) : classWeight A r i = MyField.zero := by
  classical
  unfold classWeight
  simp only [h, ↓reduceDIte]

noncomputable def classForm {n : Nat} (A : EvoAlg K n) (r : Fin n) (x y : Vec K n) : K :=
  finSum (fun i => MyField.mul (classWeight A r i) (MyField.mul (x i) (y i)))

theorem mul_eq_zero_of_disjoint_classes {n : Nat} (A : EvoAlg K n)
    {r1 r2 : Fin n} (hr : ¬ Collinear A r1 r2) {x y : Vec K n}
    (hx : InClass A r1 x) (hy : InClass A r2 y) :
    A.mul x y = vZero K n := by
  funext k
  unfold EvoAlg.mul vZero
  apply finSum_eq_zero_of_all_zero
  intro i
  by_cases hxi : x i = MyField.zero
  · rw [hxi, zero_mul_f, zero_mul_f]
  · by_cases hyi : y i = MyField.zero
    · rw [hyi, mul_zero_f, zero_mul_f]
    · exfalso
      exact hr (collinear_trans A (collinear_symm A (hx i hxi)) (hy i hyi))

theorem mul_eq_classForm_smul {n : Nat} (A : EvoAlg K n) (r : Fin n) {x y : Vec K n}
    (hx : InClass A r x) (_hy : InClass A r y) :
    A.mul x y = vSmul (classForm A r x y) (A.sq r) := by
  funext k
  unfold EvoAlg.mul vSmul classForm
  rw [← finSum_smul_right]
  apply finSum_congr
  intro i
  by_cases hxi : x i = MyField.zero
  · rw [hxi, zero_mul_f, zero_mul_f, mul_zero_f, zero_mul_f]
  · have hcol : Collinear A i r := hx i hxi
    have hspec := (classWeight_spec A hcol).2
    have hsqk := congrFun hspec k
    dsimp [vSmul] at hsqk
    rw [hsqk]
    rw [MyField.mul_comm (classWeight A r i) (MyField.mul (x i) (y i))]
    exact (MyField.mul_assoc (MyField.mul (x i) (y i)) (classWeight A r i) (A.sq r k)).symm

theorem naturalBasis_block_orthogonality {n : Nat} (A : EvoAlg K n) (hnd : IsNonDegenerate A)
    {F : Fin n → Vec K n} (hF : IsNaturalBasis A F) :
    (∀ p : Fin n, ∃ r : Fin n, InClass A r (F p)) ∧
    (∀ p q r1 r2 : Fin n, p ≠ q → InClass A r1 (F p) → InClass A r2 (F q) →
      (¬ Collinear A r1 r2 → A.mul (F p) (F q) = vZero K n) ∧
      (r1 = r2 → A.mul (F p) (F q) = vSmul (classForm A r1 (F p) (F q)) (A.sq r1))) := by
  have hpart1 : ∀ p : Fin n, ∃ r : Fin n, InClass A r (F p) := by
    intro p
    have hnonzero : ∃ r : Fin n, F p r ≠ MyField.zero :=
      Classical.byContradiction fun hall => by
        have hzero : F p = vZero K n := funext fun i =>
          Classical.byContradiction fun hi => hall ⟨i, hi⟩
        have hmul0 := naturalBasis_sq_ne_zero A hnd hF p
        rw [hzero, A.mul_zero_left] at hmul0
        exact hmul0 rfl
    rcases hnonzero with ⟨r, hr⟩
    refine ⟨r, fun i hi => naturalBasis_support_collinear A hnd hF p i r hi hr⟩
  refine ⟨hpart1, ?_⟩
  intro p q r1 r2 _ hp hq
  refine ⟨fun hr => mul_eq_zero_of_disjoint_classes A hr hp hq, ?_⟩
  intro heq; subst heq
  exact mul_eq_classForm_smul A r1 hp hq

theorem naturalBasis_iff_blockOrthogonal {n : Nat} (A : EvoAlg K n) (hnd : IsNonDegenerate A)
    {F : Fin n → Vec K n} (hBas : IsBasis K n F) :
    IsNaturalBasis A F ↔
      (∀ p : Fin n, ∃ r : Fin n, InClass A r (F p)) ∧
      (∀ p q r : Fin n, p ≠ q → InClass A r (F p) → InClass A r (F q) →
        classForm A r (F p) (F q) = MyField.zero) := by
  constructor
  · intro hF
    have hbo := naturalBasis_block_orthogonality A hnd hF
    refine ⟨hbo.1, ?_⟩
    intro p q r hpq hp hq
    have hmul := (hbo.2 p q r r hpq hp hq).2 rfl
    rw [hF.2 p q hpq] at hmul
    rcases (vSmul_eq_zero_iff (classForm A r (F p) (F q)) (A.sq r)).mp hmul.symm with hc | hsq
    · exact hc
    · exact False.elim (hnd r hsq)
  · rintro ⟨hcls, horth⟩
    refine ⟨hBas, ?_⟩
    intro p q hpq
    rcases hcls p with ⟨r1, hr1⟩
    rcases hcls q with ⟨r2, hr2⟩
    by_cases hcol : Collinear A r1 r2
    · have hq1 : InClass A r1 (F q) :=
        fun i hi => collinear_trans A (hr2 i hi) (collinear_symm A hcol)
      rw [mul_eq_classForm_smul A r1 hr1 hq1]
      rw [horth p q r1 hpq hr1 hq1, vSmul_zero]
    · exact mul_eq_zero_of_disjoint_classes A hcol hr1 hr2

end Theorem1

/-! ## Section 5: Theorem 2 — Complete Finiteness Dichotomy (Question 14 Part 2) -/

section Theorem2

variable {K : Type} [MyField K]

theorem unique_naturalBasis_of_pairwise_noncollinear {n : Nat} (A : EvoAlg K n)
    (hnd : IsNonDegenerate A)
    (hpw : ∀ i j : Fin n, i ≠ j → ¬ Collinear A i j)
    {F : Fin n → Vec K n} (hF : IsNaturalBasis A F) :
    BasisEquiv (stdBasis K n) F := by
  classical
  have hcls := (naturalBasis_block_orthogonality A hnd hF).1
  have hsingle : ∀ p : Fin n, ∃ r : Fin n, ∃ c : K, c ≠ MyField.zero ∧
      F p = vSmul c (stdBasis K n r) := by
    intro p
    rcases hcls p with ⟨r, hr⟩
    have hsupp : ∀ i : Fin n, i ≠ r → F p i = MyField.zero := by
      intro i hir
      exact Classical.byContradiction fun hnz => hpw i r hir (hr i hnz)
    have hnz : F p r ≠ MyField.zero := by
      intro hzr
      have hzvec : F p = vZero K n := by
        funext i
        by_cases hir : i = r
        · subst hir; exact hzr
        · exact hsupp i hir
      have hsq := naturalBasis_sq_ne_zero A hnd hF p
      rw [hzvec, A.mul_zero_left] at hsq
      exact hsq rfl
    refine ⟨r, F p r, hnz, ?_⟩
    funext i
    by_cases hir : i = r
    · subst hir; simp [vSmul, stdBasis, mul_one_f]
    · have hri : r ≠ i := fun hh => hir hh.symm
      simp [vSmul, stdBasis, hri, mul_zero_f, hsupp i hir]
  let σ : Fin n → Fin n := fun p => Classical.choose (hsingle p)
  let c : Fin n → K := fun p => Classical.choose (Classical.choose_spec (hsingle p))
  have hc : ∀ p, c p ≠ MyField.zero ∧ F p = vSmul (c p) (stdBasis K n (σ p)) :=
    fun p => Classical.choose_spec (Classical.choose_spec (hsingle p))
  have hσ_inj : ∀ p q : Fin n, σ p = σ q → p = q := by
    intro p q heq
    exact Classical.byContradiction fun hpq => by
      have hli := hF.1.linIndep (fun k =>
        if k = p then c q else if k = q then MyField.neg (c p) else MyField.zero)
      have hsum0 : ∀ j : Fin n,
          finSum (fun k => MyField.mul (if k = p then c q else if k = q then MyField.neg (c p) else MyField.zero)
            (F k j)) = MyField.zero := by
        intro j
        have hrewrite : (fun k : Fin n => MyField.mul
            (if k = p then c q else if k = q then MyField.neg (c p) else MyField.zero) (F k j)) =
            (fun k : Fin n => MyField.add
              (if k = p then MyField.mul (c q) (F p j) else MyField.zero)
              (if k = q then MyField.mul (MyField.neg (c p)) (F q j) else MyField.zero)) := by
          funext k
          by_cases hkp : k = p
          · subst hkp
            have hkq : k ≠ q := hpq
            simp [hkq, add_zero_f]
          · by_cases hkq : k = q
            · subst hkq
              simp [hkp, MyField.zero_add]
            · simp [hkp, hkq, zero_mul_f, MyField.zero_add]
        rw [hrewrite, finSum_add, finSum_single, finSum_single]
        rw [(hc p).2, (hc q).2, heq]
        dsimp [vSmul]
        rw [neg_mul_f, ← MyField.mul_assoc, ← MyField.mul_assoc, MyField.mul_comm (c q) (c p), MyField.add_neg]
      have hp0 := hli hsum0 p
      simp only [↓reduceIte] at hp0
      exact (hc q).1 hp0
  have hσ_surj : ∀ r : Fin n, ∃ p : Fin n, σ p = r := by
    intro r
    exact Classical.byContradiction fun hno => by
      rcases hF.1.spans (stdBasis K n r) with ⟨d, hd⟩
      have h1 := hd r
      rw [stdBasis_apply_self] at h1
      have hsum0 : finSum (fun p => MyField.mul (d p) (F p r)) = MyField.zero := by
        apply finSum_eq_zero_of_all_zero
        intro p
        have hne : σ p ≠ r := fun hp => hno ⟨p, hp⟩
        rw [(hc p).2]
        dsimp [vSmul]
        rw [stdBasis_apply_ne hne, mul_zero_f, mul_zero_f]
      rw [hsum0] at h1
      exact MyField.zero_ne_one h1.symm
  let σInv : Fin n → Fin n := fun r => Classical.choose (hσ_surj r)
  have hR : ∀ r, σ (σInv r) = r := fun r => Classical.choose_spec (hσ_surj r)
  have hL : ∀ p, σInv (σ p) = p := fun p => hσ_inj (σInv (σ p)) p (hR (σ p))
  refine ⟨σ, σInv, c, hL, hR, fun p => (hc p).1, fun p => (hc p).2⟩

section InfFieldHelpers

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
      refine List.nodup_cons.mpr ⟨?_, ih ht⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
      exact ha ((hf b a hba) ▸ hb)

theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
      by_cases hpa : p a = true
      · simp only [List.filter_cons, hpa, ↓reduceIte]
        refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hm
        exact ha (List.mem_filter.mp hm).1
      · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
        exact ih ht

theorem length_erase_of_mem {α : Type} [DecidableEq α] (x : α) (l : List α) (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
      by_cases hax : a = x
      · subst hax
        simp [List.erase_cons_head]
      · simp only [List.mem_cons] at hx
        rcases hx with h1 | h2
        · exact False.elim (hax h1.symm)
        · have hne : (a == x) = false := beq_false_of_ne hax
          simp only [List.erase_cons, hne, List.length_cons]
          exact congrArg Nat.succ (ih h2)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
      rcases List.nodup_cons.mp hnd1 with ⟨ha, ht⟩
      have ha2 : a ∈ l2 := hsub a List.mem_cons_self
      have hlen := ih (l2.erase a) ht (fun x hx => by
        have hx2 : x ∈ l2 := hsub x (List.mem_cons_of_mem _ hx)
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        exact List.mem_erase_of_ne hxa |>.mpr hx2)
      have he := length_erase_of_mem a l2 ha2
      rw [List.length_cons, ← he]
      exact Nat.succ_le_succ hlen

theorem exists_not_mem_of_infinite {K : Type} [MyField K] (inf : IsInfiniteField K)
    (bad : List K) : ∃ t : K, t ∉ bad := by
  classical
  let m := bad.length + 1
  let cand : List K := (List.range m).map inf.enum
  have hnd : cand.Nodup := nodup_map_of_inj inf.enum inf.injective (List.range m) List.nodup_range
  have hlen : cand.length = bad.length + 1 := by simp [cand, m]
  exact Classical.byContradiction fun hno => by
    have hsub : ∀ x ∈ cand, x ∈ bad := fun x hx =>
      Classical.byContradiction fun hnb => hno ⟨x, hnb⟩
    have hle := nodup_length_le_of_subset cand bad hnd hsub
    omega

end InfFieldHelpers

def orthoPairBasis {n : Nat} (i0 j0 : Fin n) (γ t : K) : Fin n → Vec K n :=
  fun p k =>
    if p = i0 then
      if k = i0 then MyField.one else if k = j0 then t else MyField.zero
    else if p = j0 then
      if k = i0 then MyField.mul γ t else if k = j0 then MyField.neg MyField.one else MyField.zero
    else
      stdBasis K n p k

def orthoPairBasisInv {n : Nat} (i0 j0 : Fin n) (γ t d : K) : Fin n → Fin n → K :=
  fun i p =>
    if i = i0 then
      if p = i0 then d else if p = j0 then MyField.mul t d else MyField.zero
    else if i = j0 then
      if p = i0 then MyField.mul (MyField.mul γ t) d else if p = j0 then MyField.neg d else MyField.zero
    else
      stdBasis K n i p

section OrthoPairLemmas

theorem opb_i0_i0 {n : Nat} {i0 j0 : Fin n} {γ t : K} :
    orthoPairBasis i0 j0 γ t i0 i0 = MyField.one := by simp [orthoPairBasis]
theorem opb_i0_j0 {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t : K} :
    orthoPairBasis i0 j0 γ t i0 j0 = t := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasis, hji]
theorem opb_i0_other {n : Nat} {i0 j0 : Fin n} {γ t : K} {k : Fin n} (h1 : k ≠ i0) (h2 : k ≠ j0) :
    orthoPairBasis i0 j0 γ t i0 k = MyField.zero := by simp [orthoPairBasis, h1, h2]
theorem opb_j0_i0 {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t : K} :
    orthoPairBasis i0 j0 γ t j0 i0 = MyField.mul γ t := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasis, hji]
theorem opb_j0_j0 {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t : K} :
    orthoPairBasis i0 j0 γ t j0 j0 = MyField.neg MyField.one := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasis, hji]
theorem opb_j0_other {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t : K} {k : Fin n}
    (h1 : k ≠ i0) (h2 : k ≠ j0) :
    orthoPairBasis i0 j0 γ t j0 k = MyField.zero := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasis, hji, h1, h2]
theorem opb_other {n : Nat} {i0 j0 : Fin n} {γ t : K} {p k : Fin n} (h1 : p ≠ i0) (h2 : p ≠ j0) :
    orthoPairBasis i0 j0 γ t p k = stdBasis K n p k := by simp [orthoPairBasis, h1, h2]

theorem opbi_i0_i0 {n : Nat} {i0 j0 : Fin n} {γ t d : K} :
    orthoPairBasisInv i0 j0 γ t d i0 i0 = d := by simp [orthoPairBasisInv]
theorem opbi_i0_j0 {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t d : K} :
    orthoPairBasisInv i0 j0 γ t d i0 j0 = MyField.mul t d := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasisInv, hji]
theorem opbi_i0_other {n : Nat} {i0 j0 : Fin n} {γ t d : K} {p : Fin n}
    (h1 : p ≠ i0) (h2 : p ≠ j0) :
    orthoPairBasisInv i0 j0 γ t d i0 p = MyField.zero := by simp [orthoPairBasisInv, h1, h2]
theorem opbi_j0_i0 {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t d : K} :
    orthoPairBasisInv i0 j0 γ t d j0 i0 = MyField.mul (MyField.mul γ t) d := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasisInv, hji]
theorem opbi_j0_j0 {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t d : K} :
    orthoPairBasisInv i0 j0 γ t d j0 j0 = MyField.neg d := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasisInv, hji]
theorem opbi_j0_other {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ t d : K} {p : Fin n}
    (h1 : p ≠ i0) (h2 : p ≠ j0) :
    orthoPairBasisInv i0 j0 γ t d j0 p = MyField.zero := by
  have hji : j0 ≠ i0 := fun h => hij h.symm
  simp [orthoPairBasisInv, hji, h1, h2]
theorem opbi_other {n : Nat} {i0 j0 : Fin n} {γ t d : K} {i p : Fin n}
    (h1 : i ≠ i0) (h2 : i ≠ j0) :
    orthoPairBasisInv i0 j0 γ t d i p = stdBasis K n i p := by simp [orthoPairBasisInv, h1, h2]

end OrthoPairLemmas

private theorem one_add_mul_right {K : Type} [MyField K] (d x : K) :
    MyField.add d (MyField.mul x d) = MyField.mul (MyField.add MyField.one x) d := by
  rw [right_distrib_f, MyField.one_mul]

private theorem one_add_mul_left {K : Type} [MyField K] (d x : K) :
    MyField.add d (MyField.mul d x) = MyField.mul d (MyField.add MyField.one x) := by
  rw [MyField.left_distrib, mul_one_f]

theorem orthoPairBasis_isBasis {n : Nat} (i0 j0 : Fin n) (hij : i0 ≠ j0) (γ t : K)
    (hΔ : MyField.add MyField.one (MyField.mul γ (MyField.mul t t)) ≠ MyField.zero) :
    IsBasis K n (orthoPairBasis i0 j0 γ t) := by
  let Δ := MyField.add MyField.one (MyField.mul γ (MyField.mul t t))
  let d := MyField.inv Δ
  have hdΔ : MyField.mul Δ d = MyField.one := MyField.mul_inv_cancel Δ hΔ
  have hdΔ' : MyField.mul d Δ = MyField.one := inv_mul_cancel_f hΔ
  have hji : j0 ≠ i0 := fun h => hij h.symm
  apply isBasis_of_inv_matrix (orthoPairBasis i0 j0 γ t) (orthoPairBasisInv i0 j0 γ t d)
  · intro p q
    by_cases hpi : p = i0
    · rw [hpi]
      rw [finSum_eq_two hij]
      · rw [opb_i0_i0, opb_i0_j0 hij]
        by_cases hqi : q = i0
        · rw [hqi, opbi_i0_i0, opbi_j0_i0 hij, show (if i0 = i0 then MyField.one else MyField.zero) = MyField.one by simp]
          have hstep : MyField.mul t (MyField.mul (MyField.mul γ t) d) =
              MyField.mul (MyField.mul γ (MyField.mul t t)) d := by
            rw [← MyField.mul_assoc t (MyField.mul γ t) d, MyField.mul_comm t (MyField.mul γ t), MyField.mul_assoc γ t t]
          rw [MyField.one_mul, hstep, one_add_mul_right]
          exact hdΔ
        · by_cases hqj : q = j0
          · rw [hqj, opbi_i0_j0 hij, opbi_j0_j0 hij, show (if i0 = j0 then MyField.one else MyField.zero) = MyField.zero by simp [hij]]
            rw [MyField.one_mul, mul_neg_f, MyField.add_neg]
          · rw [opbi_i0_other hqi hqj, opbi_j0_other hij hqi hqj, mul_zero_f, mul_zero_f, add_zero_f]
            rw [show (if i0 = q then MyField.one else MyField.zero) = MyField.zero by simp [Ne.symm hqi]]
      · intro k hki hkj; rw [opb_i0_other hki hkj, zero_mul_f]
    · by_cases hpj : p = j0
      · rw [hpj]
        rw [finSum_eq_two hij]
        · rw [opb_j0_i0 hij, opb_j0_j0 hij]
          by_cases hqi : q = i0
          · rw [hqi, opbi_i0_i0, opbi_j0_i0 hij, show (if j0 = i0 then MyField.one else MyField.zero) = MyField.zero by simp [hji]]
            rw [neg_mul_f, MyField.one_mul, MyField.add_neg]
          · by_cases hqj : q = j0
            · rw [hqj, opbi_i0_j0 hij, opbi_j0_j0 hij, show (if j0 = j0 then MyField.one else MyField.zero) = MyField.one by simp]
              have hstep : MyField.mul (MyField.mul γ t) (MyField.mul t d) =
                  MyField.mul (MyField.mul γ (MyField.mul t t)) d := by
                rw [← MyField.mul_assoc, MyField.mul_assoc γ t t]
              rw [hstep, neg_mul_f, mul_neg_f, neg_neg_f, MyField.one_mul, MyField.add_comm]
              rw [one_add_mul_right]
              exact hdΔ
            · rw [opbi_i0_other hqi hqj, opbi_j0_other hij hqi hqj, mul_zero_f, mul_zero_f, add_zero_f]
              rw [show (if j0 = q then MyField.one else MyField.zero) = MyField.zero by simp [Ne.symm hqj]]
        · intro k hki hkj; rw [opb_j0_other hij hki hkj, zero_mul_f]
      · rw [finSum_eq_single p]
        · rw [opb_other hpi hpj, stdBasis_apply_self, MyField.one_mul, opbi_other hpi hpj]
          by_cases hpq : p = q
          · rw [hpq, stdBasis_apply_self, show (if q = q then MyField.one else MyField.zero) = MyField.one by simp]
          · rw [stdBasis_apply_ne hpq, show (if p = q then MyField.one else MyField.zero) = MyField.zero by simp [hpq]]
        · intro k hkp
          rw [opb_other hpi hpj, stdBasis_apply_ne (fun h => hkp h.symm), zero_mul_f]
  · intro i k
    by_cases hii : i = i0
    · rw [hii]
      rw [finSum_eq_two hij]
      · rw [opbi_i0_i0, opbi_i0_j0 hij]
        by_cases hki : k = i0
        · rw [hki, opb_i0_i0, opb_j0_i0 hij, show (if i0 = i0 then MyField.one else MyField.zero) = MyField.one by simp, mul_one_f]
          have hstep : MyField.mul (MyField.mul t d) (MyField.mul γ t) =
              MyField.mul d (MyField.mul γ (MyField.mul t t)) := by
            rw [MyField.mul_comm t d, MyField.mul_assoc, MyField.mul_comm t (MyField.mul γ t), MyField.mul_assoc γ t t]
          rw [hstep, one_add_mul_left]
          exact hdΔ'
        · by_cases hkj : k = j0
          · rw [hkj, opb_i0_j0 hij, opb_j0_j0 hij, show (if i0 = j0 then MyField.one else MyField.zero) = MyField.zero by simp [hij], mul_neg_f, mul_one_f]
            rw [MyField.mul_comm t d, MyField.add_neg]
          · rw [opb_i0_other hki hkj, opb_j0_other hij hki hkj, mul_zero_f, mul_zero_f, add_zero_f]
            rw [show (if i0 = k then MyField.one else MyField.zero) = MyField.zero by simp [Ne.symm hki]]
      · intro p hpi hpj; rw [opbi_i0_other hpi hpj, zero_mul_f]
    · by_cases hij0 : i = j0
      · rw [hij0]
        rw [finSum_eq_two hij]
        · rw [opbi_j0_i0 hij, opbi_j0_j0 hij]
          by_cases hki : k = i0
          · rw [hki, opb_i0_i0, opb_j0_i0 hij, show (if j0 = i0 then MyField.one else MyField.zero) = MyField.zero by simp [hji], mul_one_f, neg_mul_f, MyField.mul_comm d (MyField.mul γ t), MyField.add_neg]
          · by_cases hkj : k = j0
            · rw [hkj, opb_i0_j0 hij, opb_j0_j0 hij, show (if j0 = j0 then MyField.one else MyField.zero) = MyField.one by simp]
              have hstep : MyField.mul (MyField.mul (MyField.mul γ t) d) t =
                  MyField.mul d (MyField.mul γ (MyField.mul t t)) := by
                rw [MyField.mul_comm (MyField.mul γ t) d, MyField.mul_assoc, MyField.mul_assoc γ t t]
              rw [hstep, neg_mul_f, mul_neg_f, neg_neg_f, mul_one_f, MyField.add_comm]
              rw [one_add_mul_left]
              exact hdΔ'
            · rw [opb_i0_other hki hkj, opb_j0_other hij hki hkj, mul_zero_f, mul_zero_f, add_zero_f]
              rw [show (if j0 = k then MyField.one else MyField.zero) = MyField.zero by simp [Ne.symm hkj]]
        · intro p hpi hpj; rw [opbi_j0_other hij hpi hpj, zero_mul_f]
      · rw [finSum_eq_single i]
        · rw [opbi_other hii hij0, stdBasis_apply_self, MyField.one_mul, opb_other hii hij0]
          by_cases hik : i = k
          · rw [hik, stdBasis_apply_self, show (if k = k then MyField.one else MyField.zero) = MyField.one by simp]
          · rw [stdBasis_apply_ne hik, show (if i = k then MyField.one else MyField.zero) = MyField.zero by simp [hik]]
        · intro p hpi
          rw [opbi_other hii hij0, stdBasis_apply_ne (fun h => hpi h.symm), zero_mul_f]

theorem orthoPairBasis_isNaturalBasis {n : Nat} (A : EvoAlg K n)
    {i0 j0 : Fin n} (hij : i0 ≠ j0) {γ : K} (hsq : A.sq j0 = vSmul γ (A.sq i0))
    (t : K) (hΔ : MyField.add MyField.one (MyField.mul γ (MyField.mul t t)) ≠ MyField.zero) :
    IsNaturalBasis A (orthoPairBasis i0 j0 γ t) := by
  refine ⟨orthoPairBasis_isBasis i0 j0 hij γ t hΔ, ?_⟩
  have hpair : A.mul (orthoPairBasis i0 j0 γ t i0) (orthoPairBasis i0 j0 γ t j0) = vZero K n := by
    funext k
    unfold EvoAlg.mul vZero
    rw [finSum_eq_two hij]
    · rw [opb_i0_i0, opb_j0_i0 hij, opb_i0_j0 hij, opb_j0_j0 hij]
      have hsqk := congrFun hsq k
      dsimp [vSmul] at hsqk
      rw [hsqk, MyField.one_mul, mul_neg_f, mul_one_f, neg_mul_f, ← MyField.mul_assoc t γ (A.sq i0 k), MyField.mul_comm t γ, MyField.add_neg]
    · intro r hri hrj; rw [opb_i0_other hri hrj, zero_mul_f, zero_mul_f]
  intro p q hpq
  by_cases h1 : p = i0 ∧ q = j0
  · rw [h1.1, h1.2]; exact hpair
  · by_cases h2 : p = j0 ∧ q = i0
    · rw [h2.1, h2.2, A.mul_comm]; exact hpair
    · funext k
      unfold EvoAlg.mul vZero
      apply finSum_eq_zero_of_all_zero
      intro r
      have hprod0 : MyField.mul (orthoPairBasis i0 j0 γ t p r) (orthoPairBasis i0 j0 γ t q r) =
          MyField.zero := by
        by_cases hpi : p = i0
        · have hqj : q ≠ j0 := fun h => h1 ⟨hpi, h⟩
          have hqi : q ≠ i0 := fun h => hpq (hpi.trans h.symm)
          rw [opb_other hqi hqj]
          by_cases hqr : q = r
          · rw [← hqr, hpi, opb_i0_other hqi hqj, zero_mul_f]
          · rw [stdBasis_apply_ne hqr, mul_zero_f]
        · by_cases hpj : p = j0
          · have hqi : q ≠ i0 := fun h => h2 ⟨hpj, h⟩
            have hqj : q ≠ j0 := fun h => hpq (hpj.trans h.symm)
            rw [opb_other hqi hqj]
            by_cases hqr : q = r
            · rw [← hqr, hpj, opb_j0_other hij hqi hqj, zero_mul_f]
            · rw [stdBasis_apply_ne hqr, mul_zero_f]
          · rw [opb_other hpi hpj]
            by_cases hpr : p = r
            · rw [← hpr]
              by_cases hqi : q = i0
              · rw [hqi, opb_i0_other hpi hpj, mul_zero_f]
              · by_cases hqj : q = j0
                · rw [hqj, opb_j0_other hij hpi hpj, mul_zero_f]
                · rw [opb_other hqi hqj, stdBasis_apply_ne hpq.symm, mul_zero_f]
            · rw [stdBasis_apply_ne hpr, zero_mul_f]
      rw [hprod0, zero_mul_f]

theorem orthoPairBasis_equiv_imp {n : Nat} {i0 j0 : Fin n} (hij : i0 ≠ j0)
    {γ s t : K} (_hs : s ≠ MyField.zero) (_ht : t ≠ MyField.zero)
    (heq : BasisEquiv (orthoPairBasis i0 j0 γ s) (orthoPairBasis i0 j0 γ t)) :
    t = s ∨ MyField.mul (MyField.mul γ s) t = MyField.neg MyField.one := by
  rcases heq with ⟨σ, _, c, _, _, _, hG⟩
  have h0 := hG i0
  have hi0 := congrFun h0 i0
  have hj0 := congrFun h0 j0
  dsimp [vSmul] at hi0 hj0
  rw [opb_i0_i0] at hi0
  rw [opb_i0_j0 hij] at hj0
  by_cases hsi : σ i0 = i0
  · rw [hsi] at hi0 hj0
    rw [opb_i0_i0, mul_one_f] at hi0
    rw [opb_i0_j0 hij] at hj0
    left
    rw [hj0, ← hi0, MyField.one_mul]
  · by_cases hsj : σ i0 = j0
    · rw [hsj] at hi0 hj0
      rw [opb_j0_i0 hij] at hi0
      rw [opb_j0_j0 hij, mul_neg_f, mul_one_f] at hj0
      right
      have hci : c i0 = MyField.neg t := by
        have hneg := congrArg MyField.neg hj0
        rw [neg_neg_f] at hneg
        exact hneg.symm
      rw [hci, neg_mul_f, MyField.mul_comm t (MyField.mul γ s)] at hi0
      have hneg := congrArg MyField.neg hi0
      rw [neg_neg_f] at hneg
      exact hneg.symm
    · exfalso
      rw [opb_other hsi hsj, stdBasis_apply_ne hsi, mul_zero_f] at hi0
      exact MyField.zero_ne_one hi0.symm

theorem infinite_naturalBases_of_collinear_pair {n : Nat} (A : EvoAlg K n)
    (inf : IsInfiniteField K)
    {i0 j0 : Fin n} (hij : i0 ≠ j0) (hcol : Collinear A j0 i0)
    (L : List (Fin n → Vec K n)) :
    ∃ F : Fin n → Vec K n, IsNaturalBasis A F ∧ ∀ G ∈ L, ¬ BasisEquiv G F := by
  classical
  rcases hcol with ⟨γ, hγ, hsq⟩
  let Pquad : Prop := ∃ r : K, MyField.add MyField.one (MyField.mul γ (MyField.mul r r)) = MyField.zero
  let badQuad : List K :=
    if h : Pquad then let r := Classical.choose h; [r, MyField.neg r] else []
  let PG (G : Fin n → Vec K n) : Prop :=
    ∃ s : K, s ≠ MyField.zero ∧
      MyField.add MyField.one (MyField.mul γ (MyField.mul s s)) ≠ MyField.zero ∧
      BasisEquiv G (orthoPairBasis i0 j0 γ s)
  let badPerG : (Fin n → Vec K n) → List K := fun G =>
    if h : PG G then let s := Classical.choose h; [s, MyField.neg (MyField.inv (MyField.mul γ s))] else []
  let bad : List K := [MyField.zero] ++ badQuad ++ (L.map badPerG).flatten
  rcases exists_not_mem_of_infinite inf bad with ⟨t, ht⟩
  have ht_ne0 : t ≠ MyField.zero := by
    intro h0
    apply ht
    rw [h0]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hΔ : MyField.add MyField.one (MyField.mul γ (MyField.mul t t)) ≠ MyField.zero := by
    intro h0
    apply ht
    have hEx : Pquad := ⟨t, h0⟩
    let r := Classical.choose hEx
    have hr := Classical.choose_spec hEx
    have hsq_eq : MyField.mul t t = MyField.mul r r := by
      have hsub0 : MyField.mul γ (MyField.mul t t) = MyField.mul γ (MyField.mul r r) := by
        apply add_left_cancel_f (a := MyField.one)
        rw [h0, hr]
      exact mul_left_cancel_f hγ hsub0
    have hmQuad : t ∈ badQuad := by
      dsimp [badQuad]
      split
      · rename_i h'
        have hr' : Classical.choose h' = r := rfl
        rw [hr']
        rcases (sq_eq_sq_iff_f t r).mp hsq_eq with htr | htnr
        · rw [htr]; exact List.mem_cons_self
        · rw [htnr]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rename_i hno; exact False.elim (hno hEx)
    exact List.mem_append_left _ (List.mem_append_right _ hmQuad)
  refine ⟨orthoPairBasis i0 j0 γ t, orthoPairBasis_isNaturalBasis A hij hsq t hΔ, ?_⟩
  intro G hG heqGt
  apply ht
  have hEx : PG G := ⟨t, ht_ne0, hΔ, heqGt⟩
  let s := Classical.choose hEx
  have hs := Classical.choose_spec hEx
  have heqst : BasisEquiv (orthoPairBasis i0 j0 γ s) (orthoPairBasis i0 j0 γ t) :=
    basisEquiv_trans (basisEquiv_symm hs.2.2) heqGt
  have hmG : t ∈ badPerG G := by
    dsimp [badPerG]
    split
    · rename_i h'
      have hs' : Classical.choose h' = s := rfl
      rw [hs']
      rcases orthoPairBasis_equiv_imp hij hs.1 ht_ne0 heqst with hts | hprod
      · rw [hts]; exact List.mem_cons_self
      · have hγs : MyField.mul γ s ≠ MyField.zero := mul_ne_zero_f hγ hs.1
        have htval : t = MyField.neg (MyField.inv (MyField.mul γ s)) := by
          have h1 := congrArg (fun x => MyField.mul (MyField.inv (MyField.mul γ s)) x) hprod
          rw [← MyField.mul_assoc, inv_mul_cancel_f hγs, MyField.one_mul, mul_neg_f, mul_one_f] at h1
          exact h1
        rw [htval]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rename_i hno; exact False.elim (hno hEx)
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨badPerG G, List.mem_map.mpr ⟨G, hG, rfl⟩, hmG⟩)

theorem finiteness_dichotomy_infinite_field {n : Nat} (A : EvoAlg K n)
    (hnd : IsNonDegenerate A) (inf : IsInfiniteField K) :
    ((∃ L : List (Fin n → Vec K n), ∀ F : Fin n → Vec K n,
        IsNaturalBasis A F → ∃ G ∈ L, BasisEquiv G F) ↔
      (∀ i j : Fin n, i ≠ j → ¬ Collinear A i j)) ∧
    ((∀ i j : Fin n, i ≠ j → ¬ Collinear A i j) ↔
      (∀ F : Fin n → Vec K n, IsNaturalBasis A F → BasisEquiv (stdBasis K n) F)) := by
  have h12 : (∃ L : List (Fin n → Vec K n), ∀ F, IsNaturalBasis A F → ∃ G ∈ L, BasisEquiv G F) ↔
      (∀ i j : Fin n, i ≠ j → ¬ Collinear A i j) := by
    constructor
    · rintro ⟨L, hL⟩ i j hij hcol
      rcases infinite_naturalBases_of_collinear_pair A inf hij (collinear_symm A hcol) L with ⟨F, hF, hnot⟩
      rcases hL F hF with ⟨G, hG, heq⟩
      exact hnot G hG heq
    · intro hpw
      refine ⟨[stdBasis K n], fun F hF => ⟨stdBasis K n, List.mem_cons_self,
        unique_naturalBasis_of_pairwise_noncollinear A hnd hpw hF⟩⟩
  have h23 : (∀ i j : Fin n, i ≠ j → ¬ Collinear A i j) ↔
      (∀ F, IsNaturalBasis A F → BasisEquiv (stdBasis K n) F) := by
    constructor
    · intro hpw F hF
      exact unique_naturalBasis_of_pairwise_noncollinear A hnd hpw hF
    · intro huniq
      exact h12.mp ⟨[stdBasis K n], fun F hF => ⟨stdBasis K n, List.mem_cons_self, huniq F hF⟩⟩
  exact ⟨h12, h23⟩

end Theorem2

/-! ## Section 6: Theorem 3 — Minimal-Dimension & Strictly Rigid Infinite-NB Algebras (Question 14 Part 3) -/

section Theorem3

variable {K : Type} [MyField K]

private theorem if_true_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem if_false_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem dif_true_f {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]

private theorem dif_false_f {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by simp [h]

def algA2 (K : Type) [MyField K] : EvoAlg K 2 where
  sq _ := stdBasis K 2 ⟨0, by omega⟩

theorem algA2_nonDegenerate : IsNonDegenerate (algA2 K) := by
  intro i h
  have h0 := congrFun h ⟨0, by omega⟩
  dsimp [algA2, vZero] at h0
  rw [stdBasis_apply_self] at h0
  exact MyField.zero_ne_one h0.symm

theorem algA2_collinear : Collinear (algA2 K) ⟨1, by omega⟩ ⟨0, by omega⟩ :=
  ⟨MyField.one, fun h => MyField.zero_ne_one h.symm, (vSmul_one _).symm⟩

theorem algA2_infinite_naturalBases (inf : IsInfiniteField K)
    (L : List (Fin 2 → Vec K 2)) :
    ∃ F : Fin 2 → Vec K 2, IsNaturalBasis (algA2 K) F ∧ ∀ G ∈ L, ¬ BasisEquiv G F :=
  infinite_naturalBases_of_collinear_pair (algA2 K) inf
    (by decide : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)
    (collinear_symm (algA2 K) algA2_collinear) L

private theorem algA2_mul_coord0 (x y : Vec K 2) :
    (algA2 K).mul x y ⟨0, by omega⟩ =
      MyField.add (MyField.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩))
                  (MyField.mul (x ⟨1, by omega⟩) (y ⟨1, by omega⟩)) := by
  unfold EvoAlg.mul
  rw [finSum_eq_two (by decide : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)]
  · dsimp [algA2]; rw [stdBasis_apply_self, mul_one_f, mul_one_f]
  · intro k hk0 hk1
    exfalso; cases k with | mk v hv =>
    have h0 : v ≠ 0 := fun h => hk0 (Fin.ext h)
    have h1 : v ≠ 1 := fun h => hk1 (Fin.ext h)
    omega

private theorem algA2_mul_coord1 (x y : Vec K 2) :
    (algA2 K).mul x y ⟨1, by omega⟩ = MyField.zero := by
  unfold EvoAlg.mul
  apply finSum_eq_zero_of_all_zero
  intro i
  dsimp [algA2]
  rw [stdBasis_apply_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1)), mul_zero_f]

theorem algA2_aut_le_two (φ : AlgAut (algA2 K)) :
    φ.toFun (stdBasis K 2 ⟨0, by omega⟩) = stdBasis K 2 ⟨0, by omega⟩ ∧
    (φ.toFun (stdBasis K 2 ⟨1, by omega⟩) = stdBasis K 2 ⟨1, by omega⟩ ∨
     φ.toFun (stdBasis K 2 ⟨1, by omega⟩) = vSmul (MyField.neg MyField.one) (stdBasis K 2 ⟨1, by omega⟩)) := by
  let e0 : Fin 2 := ⟨0, by omega⟩
  let e1 : Fin 2 := ⟨1, by omega⟩
  let f0 := φ.toFun (stdBasis K 2 e0)
  let f1 := φ.toFun (stdBasis K 2 e1)
  have hf0sq : (algA2 K).mul f0 f0 = f0 := by
    change (algA2 K).mul (φ.toFun (stdBasis K 2 e0)) (φ.toFun (stdBasis K 2 e0)) = φ.toFun (stdBasis K 2 e0)
    rw [← φ.map_mul, (algA2 K).mul_stdBasis_self]
    rfl
  have hf1sq : (algA2 K).mul f1 f1 = f0 := by
    change (algA2 K).mul (φ.toFun (stdBasis K 2 e1)) (φ.toFun (stdBasis K 2 e1)) = φ.toFun (stdBasis K 2 e0)
    rw [← φ.map_mul, (algA2 K).mul_stdBasis_self]
    rfl
  have hf01 : (algA2 K).mul f0 f1 = vZero K 2 := by
    change (algA2 K).mul (φ.toFun (stdBasis K 2 e0)) (φ.toFun (stdBasis K 2 e1)) = vZero K 2
    rw [← φ.map_mul, (algA2 K).mul_stdBasis_ne (by decide : e0 ≠ e1), φ.map_zero]
  have hf0_1 : f0 e1 = MyField.zero := by
    have h := congrFun hf0sq e1
    rw [algA2_mul_coord1] at h
    exact h.symm
  have hf0_0_sq : MyField.mul (f0 e0) (f0 e0) = f0 e0 := by
    have h := congrFun hf0sq e0
    rw [algA2_mul_coord0, hf0_1, zero_mul_f, add_zero_f] at h
    exact h
  have hf0_ne0 : f0 e0 ≠ MyField.zero := by
    intro h0
    have hz : f0 = vZero K 2 := funext fun i => by
      cases i with | mk v hv =>
      match v with
      | 0 => exact h0
      | 1 => exact hf0_1
      | n + 2 => omega
    have hinv := congrArg φ.invFun hz
    rw [φ.left_inv] at hinv
    have hzinv : φ.invFun (vZero K 2) = vZero K 2 := by
      have h2 := congrArg φ.invFun φ.map_zero
      rw [φ.left_inv] at h2
      exact h2.symm
    rw [hzinv] at hinv
    have hc := congrFun hinv e0
    rw [stdBasis_apply_self] at hc
    exact MyField.zero_ne_one hc.symm
  have hf0_0 : f0 e0 = MyField.one := by
    have h := hf0_0_sq
    conv at h => rhs; rw [← mul_one_f (f0 e0)]
    exact mul_left_cancel_f hf0_ne0 h
  have hf0_eq : f0 = stdBasis K 2 e0 := funext fun i => by
    cases i with | mk v hv =>
    match v with
    | 0 => exact hf0_0
    | 1 => exact hf0_1
    | n + 2 => omega
  have hf1_0 : f1 e0 = MyField.zero := by
    have h := congrFun hf01 e0
    rw [algA2_mul_coord0, hf0_0, hf0_1, MyField.one_mul, zero_mul_f, add_zero_f] at h
    exact h
  have hf1_1_sq : MyField.mul (f1 e1) (f1 e1) = MyField.mul MyField.one MyField.one := by
    have h := congrFun hf1sq e0
    rw [algA2_mul_coord0, hf1_0, zero_mul_f, MyField.zero_add, hf0_0] at h
    rw [mul_one_f]
    exact h
  refine ⟨hf0_eq, ?_⟩
  rcases (sq_eq_sq_iff_f (f1 e1) MyField.one).mp hf1_1_sq with h1 | hm1
  · left
    funext i
    cases i with | mk v hv =>
    match v with
    | 0 => exact hf1_0
    | 1 => exact h1
    | n + 2 => omega
  · right
    funext i
    cases i with | mk v hv =>
    match v with
    | 0 =>
        change f1 e0 = vSmul (MyField.neg MyField.one) (stdBasis K 2 e1) e0
        dsimp [vSmul]
        rw [stdBasis_apply_ne (by decide : e1 ≠ e0), mul_zero_f]
        exact hf1_0
    | 1 =>
        change f1 e1 = vSmul (MyField.neg MyField.one) (stdBasis K 2 e1) e1
        dsimp [vSmul]
        rw [stdBasis_apply_self, mul_one_f]
        exact hm1
    | n + 2 => omega

def algAnSq (K : Type) [MyField K] (n : Nat) (i k : Fin n) : K :=
  if i.val ≤ 1 then
    if k.val = 0 then MyField.one else MyField.zero
  else if i.val = 2 then
    if k.val ≤ 2 then MyField.one else MyField.zero
  else
    if k.val + 1 = i.val ∨ k.val = i.val then MyField.one else MyField.zero

def algAn (K : Type) [MyField K] (n : Nat) (_hn : 3 ≤ n) : EvoAlg K n where
  sq := algAnSq K n

private theorem algAnSq_le1 {n : Nat} {i k : Fin n} (hi : i.val ≤ 1) :
    algAnSq K n i k = if k.val = 0 then MyField.one else MyField.zero := by
  dsimp [algAnSq]; rw [if_true_f hi]

private theorem algAnSq_2 {n : Nat} {i k : Fin n} (hi : i.val = 2) :
    algAnSq K n i k = if k.val ≤ 2 then MyField.one else MyField.zero := by
  dsimp [algAnSq]; rw [if_false_f (by omega : ¬ i.val ≤ 1), if_true_f hi]

private theorem algAnSq_ge3 {n : Nat} {i k : Fin n} (hi : 3 ≤ i.val) :
    algAnSq K n i k = if k.val + 1 = i.val ∨ k.val = i.val then MyField.one else MyField.zero := by
  dsimp [algAnSq]; rw [if_false_f (by omega : ¬ i.val ≤ 1), if_false_f (by omega : i.val ≠ 2)]

theorem algAn_nonDegenerate (n : Nat) (hn : 3 ≤ n) : IsNonDegenerate (algAn K n hn) := by
  intro i h
  by_cases hi1 : i.val ≤ 1
  · have h0 := congrFun h ⟨0, by omega⟩
    dsimp [algAn, vZero] at h0
    rw [algAnSq_le1 hi1, if_true_f rfl] at h0
    exact MyField.zero_ne_one h0.symm
  · by_cases hi2 : i.val = 2
    · have hk := congrFun h i
      dsimp [algAn, vZero] at hk
      rw [algAnSq_2 hi2, if_true_f (by omega : i.val ≤ 2)] at hk
      exact MyField.zero_ne_one hk.symm
    · have hk := congrFun h i
      dsimp [algAn, vZero] at hk
      rw [algAnSq_ge3 (by omega : 3 ≤ i.val), if_true_f (Or.inr rfl)] at hk
      exact MyField.zero_ne_one hk.symm

theorem algAn_collinear_0_1 (n : Nat) (hn : 3 ≤ n) :
    Collinear (algAn K n hn) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  refine ⟨MyField.one, fun h => MyField.zero_ne_one h.symm, ?_⟩
  funext k
  dsimp [algAn, vSmul]
  rw [algAnSq_le1 (by simp : (⟨1, by omega⟩ : Fin n).val ≤ 1),
      algAnSq_le1 (by simp : (⟨0, by omega⟩ : Fin n).val ≤ 1), MyField.one_mul]

theorem algAn_not_collinear_ge2 (n : Nat) (hn : 3 ≤ n) {i j : Fin n}
    (hi : 2 ≤ i.val) (hij : i ≠ j) : ¬ Collinear (algAn K n hn) i j := by
  rintro ⟨c, hc, hsq⟩
  by_cases hj1 : j.val ≤ 1
  · have hk := congrFun hsq i
    dsimp [algAn, vSmul] at hk
    rw [algAnSq_le1 hj1, if_false_f (by omega : i.val ≠ 0), mul_zero_f] at hk
    by_cases hi2 : i.val = 2
    · rw [algAnSq_2 hi2, if_true_f (by omega : i.val ≤ 2)] at hk
      exact MyField.zero_ne_one hk.symm
    · rw [algAnSq_ge3 (by omega : 3 ≤ i.val), if_true_f (Or.inr rfl)] at hk
      exact MyField.zero_ne_one hk.symm
  · have hlt_or_gt : i.val < j.val ∨ j.val < i.val := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    rcases hlt_or_gt with hlt | hgt
    · have hk := congrFun hsq j
      dsimp [algAn, vSmul] at hk
      have hLHS : algAnSq K n i j = MyField.zero := by
        by_cases hi2 : i.val = 2
        · rw [algAnSq_2 hi2, if_false_f (by omega : ¬ j.val ≤ 2)]
        · rw [algAnSq_ge3 (by omega : 3 ≤ i.val), if_false_f (by omega : ¬ (j.val + 1 = i.val ∨ j.val = i.val))]
      have hRHS : algAnSq K n j j = MyField.one := by
        by_cases hj2 : j.val = 2
        · rw [algAnSq_2 hj2, if_true_f (by omega : j.val ≤ 2)]
        · rw [algAnSq_ge3 (by omega : 3 ≤ j.val), if_true_f (Or.inr rfl)]
      rw [hLHS, hRHS, mul_one_f] at hk
      exact hc hk.symm
    · have hk := congrFun hsq i
      dsimp [algAn, vSmul] at hk
      have hLHS : algAnSq K n i i = MyField.one := by
        by_cases hi2 : i.val = 2
        · rw [algAnSq_2 hi2, if_true_f (by omega : i.val ≤ 2)]
        · rw [algAnSq_ge3 (by omega : 3 ≤ i.val), if_true_f (Or.inr rfl)]
      have hRHS : algAnSq K n j i = MyField.zero := by
        by_cases hj2 : j.val = 2
        · rw [algAnSq_2 hj2, if_false_f (by omega : ¬ i.val ≤ 2)]
        · rw [algAnSq_ge3 (by omega : 3 ≤ j.val), if_false_f (by omega : ¬ (i.val + 1 = j.val ∨ i.val = j.val))]
      rw [hLHS, hRHS, mul_zero_f] at hk
      exact MyField.zero_ne_one hk.symm

theorem algAn_infinite_naturalBases (n : Nat) (hn : 3 ≤ n) (inf : IsInfiniteField K)
    (L : List (Fin n → Vec K n)) :
    ∃ F : Fin n → Vec K n, IsNaturalBasis (algAn K n hn) F ∧ ∀ G ∈ L, ¬ BasisEquiv G F :=
  infinite_naturalBases_of_collinear_pair (algAn K n hn) inf
    (Fin.ne_of_val_ne (by simp : (⟨0, by omega⟩ : Fin n).val ≠ (⟨1, by omega⟩ : Fin n).val))
    (collinear_symm (algAn K n hn) (algAn_collinear_0_1 n hn)) L

private theorem algAn_mul_coord0 (n : Nat) (hn : 3 ≤ n) (x y : Vec K n) :
    (algAn K n hn).mul x y ⟨0, by omega⟩ =
      MyField.add
        (MyField.add (MyField.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩))
                     (MyField.mul (x ⟨1, by omega⟩) (y ⟨1, by omega⟩)))
        (MyField.mul (x ⟨2, by omega⟩) (y ⟨2, by omega⟩)) := by
  unfold EvoAlg.mul
  have hre : (fun i : Fin n => MyField.mul (MyField.mul (x i) (y i)) ((algAn K n hn).sq i ⟨0, by omega⟩)) =
      fun i : Fin n =>
        MyField.add
          (MyField.add (if i = ⟨0, by omega⟩ then MyField.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) else MyField.zero)
                       (if i = ⟨1, by omega⟩ then MyField.mul (x ⟨1, by omega⟩) (y ⟨1, by omega⟩) else MyField.zero))
          (if i = ⟨2, by omega⟩ then MyField.mul (x ⟨2, by omega⟩) (y ⟨2, by omega⟩) else MyField.zero) := by
    funext i
    dsimp [algAn]
    by_cases hi0 : i.val = 0
    · have hfeq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [algAnSq_le1 (by omega : i.val ≤ 1), if_true_f rfl, mul_one_f]
      rw [if_true_f hfeq, if_false_f (Fin.ne_of_val_ne (by simp; omega)),
          if_false_f (Fin.ne_of_val_ne (by simp; omega)), add_zero_f, add_zero_f, hfeq]
    · by_cases hi1 : i.val = 1
      · have hfeq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [algAnSq_le1 (by omega : i.val ≤ 1), if_true_f rfl, mul_one_f]
        rw [if_false_f (Fin.ne_of_val_ne (by simp; omega)), if_true_f hfeq,
            if_false_f (Fin.ne_of_val_ne (by simp; omega)), MyField.zero_add, add_zero_f, hfeq]
      · by_cases hi2 : i.val = 2
        · have hfeq : i = ⟨2, by omega⟩ := Fin.ext hi2
          rw [algAnSq_2 hi2, if_true_f (by simp : (⟨0, by omega⟩ : Fin n).val ≤ 2), mul_one_f]
          rw [if_false_f (Fin.ne_of_val_ne (by simp; omega)),
              if_false_f (Fin.ne_of_val_ne (by simp; omega)), if_true_f hfeq,
              MyField.zero_add, MyField.zero_add, hfeq]
        · have hi3 : 3 ≤ i.val := by omega
          rw [algAnSq_ge3 hi3, if_false_f (by simp; omega), mul_zero_f]
          rw [if_false_f (Fin.ne_of_val_ne (by simp; omega)),
              if_false_f (Fin.ne_of_val_ne (by simp; omega)),
              if_false_f (Fin.ne_of_val_ne (by simp; omega)), MyField.zero_add, MyField.zero_add]
  rw [hre, finSum_add, finSum_add]
  simp only [finSum_single]

private theorem algAn_mul_coord1 (n : Nat) (hn : 3 ≤ n) (x y : Vec K n) :
    (algAn K n hn).mul x y ⟨1, by omega⟩ =
      MyField.mul (x ⟨2, by omega⟩) (y ⟨2, by omega⟩) := by
  unfold EvoAlg.mul
  rw [finSum_eq_single ⟨2, by omega⟩]
  · dsimp [algAn]; rw [algAnSq_2 rfl, if_true_f (by simp), mul_one_f]
  · intro i hi
    dsimp [algAn]
    have hiv : i.val ≠ 2 := fun h => hi (Fin.ext h)
    by_cases hi1 : i.val ≤ 1
    · rw [algAnSq_le1 hi1, if_false_f (by simp), mul_zero_f]
    · rw [algAnSq_ge3 (by omega), if_false_f (by simp; omega), mul_zero_f]

private theorem algAn_mul_coord_ge2 (n : Nat) (hn : 3 ≤ n) (x y : Vec K n)
    (k : Fin n) (hk : 2 ≤ k.val) :
    (algAn K n hn).mul x y k =
      if h : k.val + 1 < n then
        MyField.add (MyField.mul (x k) (y k))
                    (MyField.mul (x ⟨k.val + 1, h⟩) (y ⟨k.val + 1, h⟩))
      else
        MyField.mul (x k) (y k) := by
  unfold EvoAlg.mul
  have hsqk : algAnSq K n k k = MyField.one := by
    by_cases hk2 : k.val = 2
    · rw [algAnSq_2 hk2, if_true_f (by omega)]
    · rw [algAnSq_ge3 (by omega), if_true_f (Or.inr rfl)]
  have hsq_other : ∀ i : Fin n, i ≠ k → i.val ≠ k.val + 1 → algAnSq K n i k = MyField.zero := by
    intro i hik hik1
    have hiv : i.val ≠ k.val := fun h => hik (Fin.ext h)
    by_cases hi1 : i.val ≤ 1
    · rw [algAnSq_le1 hi1, if_false_f (by omega)]
    · by_cases hi2 : i.val = 2
      · rw [algAnSq_2 hi2, if_false_f (by omega)]
      · rw [algAnSq_ge3 (by omega), if_false_f (by omega)]
  by_cases hkn : k.val + 1 < n
  · rw [dif_true_f hkn]
    have hk_ne : k ≠ ⟨k.val + 1, hkn⟩ := Fin.ne_of_val_ne (by simp)
    rw [finSum_eq_two hk_ne]
    · dsimp [algAn]
      have hsqk1 : algAnSq K n ⟨k.val + 1, hkn⟩ k = MyField.one := by
        rw [algAnSq_ge3 (by simp; omega), if_true_f (Or.inl rfl)]
      rw [hsqk, hsqk1, mul_one_f, mul_one_f]
    · intro i hik hik1
      dsimp [algAn]
      rw [hsq_other i hik (fun h => hik1 (Fin.ext h)), mul_zero_f]
  · rw [dif_false_f hkn]
    rw [finSum_eq_single k]
    · dsimp [algAn]; rw [hsqk, mul_one_f]
    · intro i hik
      dsimp [algAn]
      have hik1 : i.val ≠ k.val + 1 := by omega
      rw [hsq_other i hik hik1, mul_zero_f]

private theorem algAn_vec_ne_zero_of_aut {n : Nat} {hn : 3 ≤ n} (φ : AlgAut (algAn K n hn))
    (p : Fin n) : φ.toFun (stdBasis K n p) ≠ vZero K n := by
  intro hz
  have hinv := congrArg φ.invFun hz
  rw [φ.left_inv] at hinv
  have hzinv : φ.invFun (vZero K n) = vZero K n := by
    have h2 := congrArg φ.invFun φ.map_zero
    rw [φ.left_inv] at h2
    exact h2.symm
  rw [hzinv] at hinv
  have hc := congrFun hinv p
  rw [stdBasis_apply_self] at hc
  exact MyField.zero_ne_one hc.symm

theorem algAn_aut_trivial (n : Nat) (hn : 3 ≤ n) (φ : AlgAut (algAn K n hn)) :
    ∀ v : Vec K n, φ.toFun v = v := by
  let A := algAn K n hn
  have hnd := algAn_nonDegenerate (K := K) n hn
  let F : Fin n → Vec K n := fun p => φ.toFun (stdBasis K n p)
  have hF : IsNaturalBasis A F := φ.image_stdBasis_isNaturalBasis
  have hdich : ∀ p : Fin n, (∀ i : Fin n, 2 ≤ i.val → F p i = MyField.zero) ∨
      (∃ r : Fin n, 2 ≤ r.val ∧ F p r ≠ MyField.zero ∧ ∀ j : Fin n, j ≠ r → F p j = MyField.zero) := by
    intro p
    by_cases hex : ∃ r : Fin n, 2 ≤ r.val ∧ F p r ≠ MyField.zero
    · rcases hex with ⟨r, hr2, hrnz⟩
      right
      refine ⟨r, hr2, hrnz, fun j hjr => Classical.byContradiction fun hjnz => ?_⟩
      exact algAn_not_collinear_ge2 n hn hr2 hjr.symm (naturalBasis_support_collinear A hnd hF p r j hrnz hjnz)
    · left
      intro i hi2
      exact Classical.byContradiction fun hinz => hex ⟨i, hi2, hinz⟩
  have hf0sq : A.mul (F ⟨0, by omega⟩) (F ⟨0, by omega⟩) = F ⟨0, by omega⟩ := by
    change A.mul (φ.toFun (stdBasis K n ⟨0, by omega⟩)) (φ.toFun (stdBasis K n ⟨0, by omega⟩)) =
      φ.toFun (stdBasis K n ⟨0, by omega⟩)
    rw [← φ.map_mul, A.mul_stdBasis_self]
    change φ.toFun (algAnSq K n ⟨0, by omega⟩) = φ.toFun (stdBasis K n ⟨0, by omega⟩)
    have hsq0 : algAnSq K n ⟨0, by omega⟩ = stdBasis K n ⟨0, by omega⟩ := by
      funext k
      rw [algAnSq_le1 (by simp)]
      by_cases hk0 : k.val = 0
      · have hke : ⟨0, by omega⟩ = k := Fin.ext hk0.symm
        rw [if_true_f hk0, ← hke, stdBasis_apply_self]
      · have hkne : (⟨0, by omega⟩ : Fin n) ≠ k := Fin.ne_of_val_ne (by simp; omega)
        rw [if_false_f hk0, stdBasis_apply_ne hkne]
    rw [hsq0]
  have hf1sq : A.mul (F ⟨1, by omega⟩) (F ⟨1, by omega⟩) = F ⟨0, by omega⟩ := by
    change A.mul (φ.toFun (stdBasis K n ⟨1, by omega⟩)) (φ.toFun (stdBasis K n ⟨1, by omega⟩)) =
      φ.toFun (stdBasis K n ⟨0, by omega⟩)
    rw [← φ.map_mul, A.mul_stdBasis_self]
    have hsq1 : A.sq ⟨1, by omega⟩ = stdBasis K n ⟨0, by omega⟩ := by
      funext k
      dsimp [A, algAn]
      rw [algAnSq_le1 (by simp)]
      by_cases hk0 : k.val = 0
      · have hke : ⟨0, by omega⟩ = k := Fin.ext hk0.symm
        rw [if_true_f hk0, ← hke, stdBasis_apply_self]
      · have hkne : (⟨0, by omega⟩ : Fin n) ≠ k := Fin.ne_of_val_ne (by simp; omega)
        rw [if_false_f hk0, stdBasis_apply_ne hkne]
    rw [hsq1]
  have hf0_small : ∀ i : Fin n, 2 ≤ i.val → F ⟨0, by omega⟩ i = MyField.zero := by
    rcases hdich ⟨0, by omega⟩ with hsm | ⟨r, hr2, hrnz, hrzero⟩
    · exact hsm
    · exfalso
      by_cases hr_eq2 : r.val = 2
      · have hr2' : r = ⟨2, by omega⟩ := Fin.ext hr_eq2
        rw [hr2'] at hrnz hrzero
        have hcoord0 := congrFun hf0sq ⟨0, by omega⟩
        rw [algAn_mul_coord0,
            hrzero ⟨0, by omega⟩ (Fin.ne_of_val_ne (by simp)),
            hrzero ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)), zero_mul_f,
            MyField.zero_add, MyField.zero_add] at hcoord0
        exact mul_ne_zero_f hrnz hrnz hcoord0
      · have hr3 : 3 ≤ r.val := by omega
        have hrm1_lt : r.val - 1 < n := by omega
        let rm1 : Fin n := ⟨r.val - 1, hrm1_lt⟩
        have hrm1_2 : 2 ≤ rm1.val := by dsimp [rm1]; omega
        have hcoord := congrFun hf0sq rm1
        rw [algAn_mul_coord_ge2 n hn (F ⟨0, by omega⟩) (F ⟨0, by omega⟩) rm1 hrm1_2] at hcoord
        have hlt : rm1.val + 1 < n := by dsimp [rm1]; omega
        rw [dif_true_f hlt] at hcoord
        have hrm1_ne : rm1 ≠ r := Fin.ne_of_val_ne (by dsimp [rm1]; omega)
        have hsucc : (⟨rm1.val + 1, hlt⟩ : Fin n) = r := Fin.ext (by dsimp [rm1]; omega)
        rw [hrzero rm1 hrm1_ne, zero_mul_f, MyField.zero_add, hsucc] at hcoord
        exact mul_ne_zero_f hrnz hrnz hcoord
  have hf0_1 : F ⟨0, by omega⟩ ⟨1, by omega⟩ = MyField.zero := by
    have h1 := congrFun hf0sq ⟨1, by omega⟩
    rw [algAn_mul_coord1, hf0_small ⟨2, by omega⟩ (by simp), zero_mul_f] at h1
    exact h1.symm
  have hf0_0_ne : F ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ MyField.zero := by
    intro h0
    apply algAn_vec_ne_zero_of_aut φ ⟨0, by omega⟩
    funext j
    cases j with | mk jv hjv =>
    match jv with
    | 0 => exact h0
    | 1 => exact hf0_1
    | m + 2 => exact hf0_small ⟨m + 2, hjv⟩ (by simp)
  have hf0_0 : F ⟨0, by omega⟩ ⟨0, by omega⟩ = MyField.one := by
    have h0 := congrFun hf0sq ⟨0, by omega⟩
    rw [algAn_mul_coord0, hf0_1, hf0_small ⟨2, by omega⟩ (by simp), zero_mul_f, add_zero_f, add_zero_f] at h0
    conv at h0 => rhs; rw [← mul_one_f (F ⟨0, by omega⟩ ⟨0, by omega⟩)]
    exact mul_left_cancel_f hf0_0_ne h0
  have hf0_eq : F ⟨0, by omega⟩ = stdBasis K n ⟨0, by omega⟩ := by
    funext j
    cases j with | mk jv hjv =>
    match jv with
    | 0 => exact hf0_0.trans (stdBasis_apply_self _).symm
    | 1 => exact hf0_1.trans (stdBasis_apply_ne (Fin.ne_of_val_ne (by simp))).symm
    | m + 2 =>
        exact (hf0_small ⟨m + 2, hjv⟩ (by simp)).trans
          (stdBasis_apply_ne (Fin.ne_of_val_ne (by simp))).symm
  have hf1_small : ∀ i : Fin n, 2 ≤ i.val → F ⟨1, by omega⟩ i = MyField.zero := by
    rcases hdich ⟨1, by omega⟩ with hsm | ⟨r, hr2, hrnz, hrzero⟩
    · exact hsm
    · exfalso
      have hcoord := congrFun hf1sq r
      rw [algAn_mul_coord_ge2 n hn (F ⟨1, by omega⟩) (F ⟨1, by omega⟩) r hr2, hf0_eq] at hcoord
      have hzero_r : stdBasis K n ⟨0, by omega⟩ r = MyField.zero :=
        stdBasis_apply_ne (Fin.ne_of_val_ne (by simp; omega))
      rw [hzero_r] at hcoord
      by_cases hrn : r.val + 1 < n
      · rw [dif_true_f hrn] at hcoord
        have hne : (⟨r.val + 1, hrn⟩ : Fin n) ≠ r := Fin.ne_of_val_ne (by simp)
        rw [hrzero _ hne, zero_mul_f, add_zero_f] at hcoord
        exact mul_ne_zero_f hrnz hrnz hcoord
      · rw [dif_false_f hrn] at hcoord
        exact mul_ne_zero_f hrnz hrnz hcoord
  have hf1_0 : F ⟨1, by omega⟩ ⟨0, by omega⟩ = MyField.zero := by
    have hf01 := congrFun (hF.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp))) ⟨0, by omega⟩
    rw [algAn_mul_coord0, hf0_eq, stdBasis_apply_self,
        stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
        stdBasis_apply_ne (Fin.ne_of_val_ne (by simp))] at hf01
    simp only [zero_mul_f, add_zero_f, MyField.one_mul] at hf01
    exact hf01
  have hf1_eq_b : ∃ b : K, b ≠ MyField.zero ∧ MyField.mul b b = MyField.one ∧
      F ⟨1, by omega⟩ = vSmul b (stdBasis K n ⟨1, by omega⟩) := by
    have hsq0 := congrFun hf1sq ⟨0, by omega⟩
    rw [algAn_mul_coord0, hf1_0, hf1_small ⟨2, by omega⟩ (by simp), hf0_eq, stdBasis_apply_self] at hsq0
    simp only [zero_mul_f, MyField.zero_add, add_zero_f] at hsq0
    have hne : F ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ MyField.zero := by
      intro h0
      rw [h0, zero_mul_f] at hsq0
      exact MyField.zero_ne_one hsq0
    refine ⟨F ⟨1, by omega⟩ ⟨1, by omega⟩, hne, hsq0, ?_⟩
    funext j
    cases j with | mk jv hjv =>
    match jv with
    | 0 =>
        rw [hf1_0]; dsimp [vSmul]
        rw [stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)), mul_zero_f]
    | 1 =>
        dsimp [vSmul]; rw [stdBasis_apply_self, mul_one_f]
    | m + 2 =>
        rw [hf1_small ⟨m + 2, hjv⟩ (by simp)]; dsimp [vSmul]
        rw [stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)), mul_zero_f]
  rcases hf1_eq_b with ⟨b, hb_ne, _, hf1_eq⟩
  have hfp_single : ∀ p : Fin n, 2 ≤ p.val →
      ∃ (r : Fin n) (c : K), 2 ≤ r.val ∧ c ≠ MyField.zero ∧ F p = vSmul c (stdBasis K n r) := by
    intro p hp2
    have hp0 : p ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hp1 : p ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hfp_0 : F p ⟨0, by omega⟩ = MyField.zero := by
      have hm := congrFun (hF.2 p ⟨0, by omega⟩ hp0) ⟨0, by omega⟩
      rw [algAn_mul_coord0, hf0_eq, stdBasis_apply_self,
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          mul_zero_f, mul_zero_f, add_zero_f, add_zero_f, mul_one_f] at hm
      exact hm
    have hfp_1 : F p ⟨1, by omega⟩ = MyField.zero := by
      have hm := congrFun (hF.2 p ⟨1, by omega⟩ hp1) ⟨0, by omega⟩
      rw [algAn_mul_coord0, hf1_eq] at hm
      dsimp [vSmul] at hm
      rw [stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          stdBasis_apply_self,
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp))] at hm
      simp only [mul_zero_f, MyField.zero_add, add_zero_f, mul_one_f] at hm
      exact (mul_eq_zero_iff_f.mp hm).resolve_right hb_ne
    rcases hdich p with hsm | ⟨r, hr2, hrnz, hrzero⟩
    · exfalso
      apply algAn_vec_ne_zero_of_aut φ p
      funext j
      cases j with | mk jv hjv =>
      match jv with
      | 0 => exact hfp_0
      | 1 => exact hfp_1
      | m + 2 => exact hsm ⟨m + 2, hjv⟩ (by simp)
    · refine ⟨r, F p r, hr2, hrnz, ?_⟩
      funext j
      by_cases hjr : j = r
      · rw [hjr]; dsimp [vSmul]; rw [stdBasis_apply_self, mul_one_f]
      · rw [hrzero j hjr]; dsimp [vSmul]; rw [stdBasis_apply_ne (fun h => hjr h.symm), mul_zero_f]
  have hf2_and_b : F ⟨2, by omega⟩ = stdBasis K n ⟨2, by omega⟩ ∧ b = MyField.one := by
    rcases hfp_single ⟨2, by omega⟩ (by simp) with ⟨r2, c2, hr2_ge2, _, hf2_eq⟩
    have hf2sq_lhs : A.mul (F ⟨2, by omega⟩) (F ⟨2, by omega⟩) = vSmul (MyField.mul c2 c2) (A.sq r2) := by
      rw [hf2_eq, A.mul_smul_left, A.mul_smul_right, A.mul_stdBasis_self, vSmul_smul]
    have hf2sq_rhs : A.mul (F ⟨2, by omega⟩) (F ⟨2, by omega⟩) =
        vAdd (vAdd (stdBasis K n ⟨0, by omega⟩) (F ⟨1, by omega⟩)) (F ⟨2, by omega⟩) := by
      have hsq2_eq : A.sq ⟨2, by omega⟩ =
          vAdd (vAdd (stdBasis K n ⟨0, by omega⟩) (stdBasis K n ⟨1, by omega⟩))
               (stdBasis K n ⟨2, by omega⟩) := by
        funext k
        dsimp [A, algAn, vAdd]
        rw [algAnSq_2 rfl]
        cases k with | mk kv hkv =>
        match kv with
        | 0 =>
            rw [if_true_f (by simp), stdBasis_apply_self,
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                add_zero_f, add_zero_f]
        | 1 =>
            rw [if_true_f (by simp),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                stdBasis_apply_self,
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                MyField.zero_add, add_zero_f]
        | 2 =>
            rw [if_true_f (by simp),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                stdBasis_apply_self, MyField.zero_add, MyField.zero_add]
        | m + 3 =>
            rw [if_false_f (by simp),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                MyField.zero_add, MyField.zero_add]
      have hmul : A.mul (F ⟨2, by omega⟩) (F ⟨2, by omega⟩) = φ.toFun (A.sq ⟨2, by omega⟩) := by
        change A.mul (φ.toFun (stdBasis K n ⟨2, by omega⟩)) (φ.toFun (stdBasis K n ⟨2, by omega⟩)) =
          φ.toFun (A.sq ⟨2, by omega⟩)
        rw [← φ.map_mul, A.mul_stdBasis_self]
      rw [hmul, hsq2_eq, φ.map_add, φ.map_add]
      change vAdd (vAdd (F ⟨0, by omega⟩) (F ⟨1, by omega⟩)) (F ⟨2, by omega⟩) = _
      rw [hf0_eq]
    have hEq := hf2sq_lhs.symm.trans hf2sq_rhs
    have hr2_eq2 : r2 = ⟨2, by omega⟩ := by
      apply Fin.ext
      exact Classical.byContradiction fun hne => by
        dsimp at hne
        have hr3 : 3 ≤ r2.val := by omega
        have h0 := congrFun hEq ⟨0, by omega⟩
        dsimp [vSmul, A, algAn, vAdd] at h0
        rw [algAnSq_ge3 hr3, if_false_f (by simp; omega), mul_zero_f] at h0
        rw [hf1_eq, hf2_eq] at h0
        dsimp [vSmul] at h0
        rw [stdBasis_apply_self,
            stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
            stdBasis_apply_ne (Fin.ne_of_val_ne (by simp; omega))] at h0
        simp only [mul_zero_f, add_zero_f] at h0
        exact MyField.zero_ne_one h0
    rw [hr2_eq2] at hf2_eq hEq
    have hc2_sq : MyField.mul c2 c2 = MyField.one := by
      have h0 := congrFun hEq ⟨0, by omega⟩
      dsimp [vSmul, A, algAn, vAdd] at h0
      rw [algAnSq_2 rfl, if_true_f (by simp), mul_one_f] at h0
      rw [hf1_eq, hf2_eq] at h0
      dsimp [vSmul] at h0
      rw [stdBasis_apply_self,
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          mul_zero_f, mul_zero_f, add_zero_f, add_zero_f] at h0
      exact h0
    have hc2_eq1 : c2 = MyField.one := by
      have h2 := congrFun hEq ⟨2, by omega⟩
      dsimp [vSmul, A, algAn, vAdd] at h2
      rw [algAnSq_2 rfl, if_true_f (by simp), mul_one_f] at h2
      rw [hf1_eq, hf2_eq] at h2
      dsimp [vSmul] at h2
      rw [stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          stdBasis_apply_self, mul_zero_f, mul_one_f, add_zero_f, MyField.zero_add] at h2
      rw [hc2_sq] at h2
      exact h2.symm
    have hb_eq1 : b = MyField.one := by
      have h1 := congrFun hEq ⟨1, by omega⟩
      dsimp [vSmul, A, algAn, vAdd] at h1
      rw [algAnSq_2 rfl, if_true_f (by simp), mul_one_f] at h1
      rw [hf1_eq, hf2_eq] at h1
      dsimp [vSmul] at h1
      rw [stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          stdBasis_apply_self,
          stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
          mul_one_f, mul_zero_f, MyField.zero_add, add_zero_f] at h1
      rw [hc2_sq] at h1
      exact h1.symm
    refine ⟨?_, hb_eq1⟩
    rw [hf2_eq, hc2_eq1, vSmul_one]
  have hf1_eq' : F ⟨1, by omega⟩ = stdBasis K n ⟨1, by omega⟩ := by
    rw [hf1_eq, hf2_and_b.2, vSmul_one]
  have hall : ∀ m : Nat, (hm : m < n) → F ⟨m, hm⟩ = stdBasis K n ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact hf0_eq
    | succ k ih =>
        intro hk
        match k with
        | 0 => exact hf1_eq'
        | 1 => exact hf2_and_b.1
        | j + 2 =>
            have hpm1 : F ⟨j + 2, by omega⟩ = stdBasis K n ⟨j + 2, by omega⟩ := ih (by omega)
            rcases hfp_single ⟨j + 3, hk⟩ (by simp) with ⟨rk, ck, hrk2, hck_ne, hfk_eq⟩
            have hfk_sq_lhs : A.mul (F ⟨j + 3, hk⟩) (F ⟨j + 3, hk⟩) =
                vSmul (MyField.mul ck ck) (A.sq rk) := by
              rw [hfk_eq, A.mul_smul_left, A.mul_smul_right, A.mul_stdBasis_self, vSmul_smul]
            have hfk_sq_rhs : A.mul (F ⟨j + 3, hk⟩) (F ⟨j + 3, hk⟩) =
                vAdd (F ⟨j + 2, by omega⟩) (F ⟨j + 3, hk⟩) := by
              have hsqpk : A.sq ⟨j + 3, hk⟩ =
                  vAdd (stdBasis K n ⟨j + 2, by omega⟩) (stdBasis K n ⟨j + 3, hk⟩) := by
                funext u
                dsimp [A, algAn, vAdd]
                rw [algAnSq_ge3 (by simp)]
                by_cases hu1 : u.val = j + 2
                · have hue : u = ⟨j + 2, by omega⟩ := Fin.ext hu1
                  rw [if_true_f (Or.inl (by simp; omega)), hue, stdBasis_apply_self,
                      stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)), add_zero_f]
                · by_cases hu2 : u.val = j + 3
                  · have hue : u = ⟨j + 3, hk⟩ := Fin.ext hu2
                    rw [if_true_f (Or.inr (by simp; exact hu2)), hue,
                        stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                        stdBasis_apply_self, MyField.zero_add]
                  · rw [if_false_f (by simp; omega),
                        stdBasis_apply_ne (Fin.ne_of_val_ne (by simp; omega)),
                        stdBasis_apply_ne (Fin.ne_of_val_ne (by simp; omega)), add_zero_f]
              have hmul : A.mul (F ⟨j + 3, hk⟩) (F ⟨j + 3, hk⟩) = φ.toFun (A.sq ⟨j + 3, hk⟩) := by
                change A.mul (φ.toFun (stdBasis K n ⟨j + 3, hk⟩)) (φ.toFun (stdBasis K n ⟨j + 3, hk⟩)) =
                  φ.toFun (A.sq ⟨j + 3, hk⟩)
                rw [← φ.map_mul, A.mul_stdBasis_self]
              rw [hmul, hsqpk, φ.map_add]
            have hEqk := hfk_sq_lhs.symm.trans hfk_sq_rhs
            have hrk_ne_pm1 : rk ≠ ⟨j + 2, by omega⟩ := by
              intro hsame
              have h0 := hF.2 ⟨j + 3, hk⟩ ⟨j + 2, by omega⟩ (Fin.ne_of_val_ne (by simp))
              rw [hfk_eq, hpm1, hsame, A.mul_smul_left, A.mul_stdBasis_self] at h0
              rcases (vSmul_eq_zero_iff ck (A.sq ⟨j + 2, by omega⟩)).mp h0 with hck0 | hsq0
              · exact hck_ne hck0
              · exact hnd ⟨j + 2, by omega⟩ hsq0
            have hrk_eq_pk : rk = ⟨j + 3, hk⟩ := by
              have hcoord := congrFun hEqk ⟨j + 2, by omega⟩
              dsimp [vSmul, vAdd] at hcoord
              rw [hpm1, hfk_eq, stdBasis_apply_self] at hcoord
              dsimp [vSmul] at hcoord
              rw [stdBasis_apply_ne hrk_ne_pm1, mul_zero_f, add_zero_f] at hcoord
              have hsq_ne0 : algAnSq K n rk ⟨j + 2, by omega⟩ ≠ MyField.zero := by
                intro hz
                dsimp [A, algAn] at hcoord
                rw [hz, mul_zero_f] at hcoord
                exact MyField.zero_ne_one hcoord
              apply Fin.ext
              by_cases hrk2' : rk.val = 2
              · rw [algAnSq_2 hrk2'] at hsq_ne0
                by_cases hle2 : j + 2 ≤ 2
                · have hpm1_2 : (⟨j + 2, by omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
                  have hrk_2 : rk = ⟨2, by omega⟩ := Fin.ext hrk2'
                  exact False.elim (hrk_ne_pm1 (hrk_2.trans hpm1_2.symm))
                · rw [if_false_f (by simp; omega)] at hsq_ne0
                  exact False.elim (hsq_ne0 rfl)
              · rw [algAnSq_ge3 (by omega : 3 ≤ rk.val)] at hsq_ne0
                dsimp at hsq_ne0
                have hcond : (j + 2) + 1 = rk.val ∨ j + 2 = rk.val :=
                  Classical.byContradiction fun hn => hsq_ne0 (if_false_f hn)
                rcases hcond with h1 | h2
                · simp; omega
                · exact False.elim (hrk_ne_pm1 (Fin.ext h2.symm))
            rw [hrk_eq_pk] at hfk_eq hEqk
            have hck_eq1 : ck = MyField.one := by
              have hcoord := congrFun hEqk ⟨j + 3, hk⟩
              dsimp [vSmul, vAdd, A, algAn] at hcoord
              rw [algAnSq_ge3 (by simp), if_true_f (Or.inr rfl), mul_one_f] at hcoord
              rw [hpm1, hfk_eq, stdBasis_apply_ne (Fin.ne_of_val_ne (by simp)),
                  MyField.zero_add] at hcoord
              dsimp [vSmul] at hcoord
              rw [stdBasis_apply_self, mul_one_f] at hcoord
              have hck_sq := hcoord
              conv at hck_sq => rhs; rw [← mul_one_f ck]
              exact mul_left_cancel_f hck_ne hck_sq
            rw [hfk_eq, hck_eq1, vSmul_one]
  intro v
  rcases (stdBasis_isBasis K n).spans v with ⟨coeff, hcoeff⟩
  have hv : v = fun k => finSum (fun p => MyField.mul (coeff p) (stdBasis K n p k)) :=
    funext hcoeff
  have hmap : φ.toFun (fun k => finSum (fun p => MyField.mul (coeff p) (stdBasis K n p k))) =
      fun k => finSum (fun p => MyField.mul (coeff p) (F p k)) := φ.map_finSum coeff (stdBasis K n)
  calc
    φ.toFun v = fun k => finSum (fun p => MyField.mul (coeff p) (F p k)) := by
          rw [hv]; exact hmap
    _ = fun k => finSum (fun p => MyField.mul (coeff p) (stdBasis K n p k)) := by
          funext k
          apply finSum_congr
          intro p
          rw [show F p = stdBasis K n p from hall p.val p.isLt]
    _ = v := hv.symm

end Theorem3

/-! ## Section 7: Theorem 4 — Finite-Field Counting Identities & Product Formula -/

section Theorem4

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def IsFiniteSet {α : Type} (P : α → Prop) (L : List α) : Prop :=
  L.Nodup ∧ ∀ x : α, x ∈ L ↔ P x

def IsTransversal {α : Type} (R : α → α → Prop) (P : α → Prop) (L : List α) : Prop :=
  L.Nodup ∧
  (∀ x ∈ L, P x) ∧
  (∀ x : α, P x → ∃ y ∈ L, R x y) ∧
  (∀ x ∈ L, ∀ y ∈ L, R x y → x = y)

section ListCountingHelpers

theorem mem_filter_iff_and {α : Type} (p : α → Bool) (l : List α) (x : α) :
    x ∈ l.filter p ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hpa : p a with
      | true =>
          rw [List.filter_cons, if_true_f hpa]
          simp only [List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨hx, hpx⟩)
            · exact ⟨Or.inl rfl, hpa⟩
            · exact ⟨Or.inr hx, hpx⟩
          · rintro ⟨(rfl | hx), hpx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hpx⟩
      | false =>
          have hne : p a ≠ true := by simp [hpa]
          rw [List.filter_cons, if_false_f hne]
          simp only [List.mem_cons, ih]
          constructor
          · intro ⟨hx, hpx⟩; exact ⟨Or.inr hx, hpx⟩
          · rintro ⟨(rfl | hx), hpx⟩
            · exact False.elim (hne hpx)
            · exact ⟨hx, hpx⟩

theorem length_filter_add_length_filter_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hpa : p a with
      | true =>
          have hnot : (!p a) ≠ true := by simp [hpa]
          rw [List.filter_cons, if_true_f hpa, List.filter_cons, if_false_f hnot,
              List.length_cons, List.length_cons]
          omega
      | false =>
          have hne : p a ≠ true := by simp [hpa]
          have hnot : (!p a) = true := by simp [hpa]
          rw [List.filter_cons, if_false_f hne, List.filter_cons, if_true_f hnot,
              List.length_cons, List.length_cons]
          omega

theorem nodup_length_eq_of_equiv {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length := by
  have h12 : l1.length ≤ l2.length :=
    nodup_length_le_of_subset l1 l2 h1 (fun x hx => (heq x).mp hx)
  have h21 : l2.length ≤ l1.length :=
    nodup_length_le_of_subset l2 l1 h2 (fun x hx => (heq x).mpr hx)
  omega

theorem finiteSet_card_unique {α : Type} [DecidableEq α] {P : α → Prop} {l1 l2 : List α}
    (h1 : IsFiniteSet P l1) (h2 : IsFiniteSet P l2) : l1.length = l2.length :=
  nodup_length_eq_of_equiv l1 l2 h1.1 h2.1 (fun x => (h1.2 x).trans (h2.2 x).symm)

theorem nodup_map_on {α β : Type} (P : α → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (l : List α) (hl : l.Nodup) (hlP : ∀ x ∈ l, P x) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
      refine List.nodup_cons.mpr ⟨?_, ih ht (fun x hx => hlP x (List.mem_cons_of_mem _ hx))⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      have heq := hinj b a (hlP b (List.mem_cons_of_mem _ hb)) (hlP a List.mem_cons_self) hba
      exact ha (heq ▸ hb)

theorem finiteSet_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    {P : α → Prop} {Q : β → Prop} {LA : List α} {LB : List β}
    (hA : IsFiniteSet P LA) (hB : IsFiniteSet Q LB)
    (f : α → β) (g : β → α)
    (hfP : ∀ x, P x → Q (f x)) (hgQ : ∀ y, Q y → P (g y))
    (hgf : ∀ x, P x → g (f x) = x) (hfg : ∀ y, Q y → f (g y) = y) :
    LA.length = LB.length := by
  have hnd : (LA.map f).Nodup :=
    nodup_map_on P f (fun x y hx hy heq => by
      have h1 := congrArg g heq
      rw [hgf x hx, hgf y hy] at h1
      exact h1) LA hA.1 (fun x hx => (hA.2 x).mp hx)
  have heq : ∀ y, y ∈ LA.map f ↔ y ∈ LB := by
    intro y
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
      exact (hB.2 _).mpr (hfP x ((hA.2 x).mp hx))
    · intro hy
      have hQy : Q y := (hB.2 y).mp hy
      exact List.mem_map.mpr ⟨g y, (hA.2 _).mpr (hgQ y hQy), hfg y hQy⟩
  have hlen := nodup_length_eq_of_equiv (LA.map f) LB hnd hB.1 heq
  simpa [List.length_map] using hlen

theorem card_eq_mul_transversal {α : Type} [DecidableEq α]
    {R : α → α → Prop} (_hR_refl : ∀ x, R x x)
    (hR_symm : ∀ x y, R x y → R y x) (hR_trans : ∀ x y z, R x y → R y z → R x z)
    {P : α → Prop} {LP LT : List α}
    (hLP : IsFiniteSet P LP) (hLT : IsTransversal R P LT)
    (k : Nat)
    (hfib : ∀ y ∈ LT, ∀ LF : List α, IsFiniteSet (fun x => P x ∧ R x y) LF → LF.length = k) :
    LP.length = k * LT.length := by
  classical
  have hS : ∀ S : List α, S.Nodup → (∀ y ∈ S, y ∈ LT) →
      (LP.filter (fun x => decide (∃ y ∈ S, R x y))).length = k * S.length := by
    intro S
    induction S with
    | nil =>
        intro _ _
        have hnil : LP.filter (fun x => decide (∃ y ∈ ([] : List α), R x y)) = [] := by
          clear hLP hLT hfib
          induction LP with
          | nil => rfl
          | cons u t ih => simp
        rw [hnil]
        simp
    | cons a t ih =>
        intro hndS hsubS
        rcases List.nodup_cons.mp hndS with ⟨ha_not_in_t, hndt⟩
        have haLT : a ∈ LT := hsubS a List.mem_cons_self
        have htLT : ∀ y ∈ t, y ∈ LT := fun y hy => hsubS y (List.mem_cons_of_mem _ hy)
        let Q := LP.filter (fun x => decide (∃ y ∈ a :: t, R x y))
        let p : α → Bool := fun x => decide (R x a)
        have hQ_nd : Q.Nodup := nodup_filter _ LP hLP.1
        have hp_len : (Q.filter p).length = k := by
          apply hfib a haLT (Q.filter p)
          refine ⟨nodup_filter p Q hQ_nd, fun x => ?_⟩
          simp only [Q, p, mem_filter_iff_and, decide_eq_true_eq, hLP.2]
          constructor
          · rintro ⟨⟨hPx, _⟩, hRxa⟩; exact ⟨hPx, hRxa⟩
          · rintro ⟨hPx, hRxa⟩; exact ⟨⟨hPx, ⟨a, List.mem_cons_self, hRxa⟩⟩, hRxa⟩
        have hnp_len : (Q.filter (fun x => !p x)).length = k * t.length := by
          rw [← ih hndt htLT]
          apply nodup_length_eq_of_equiv
          · exact nodup_filter _ Q hQ_nd
          · exact nodup_filter _ LP hLP.1
          · intro x
            simp only [Q, p, mem_filter_iff_and, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, hLP.2]
            constructor
            · rintro ⟨⟨hPx, ⟨y, hy, hRxy⟩⟩, hnot⟩
              refine ⟨hPx, ?_⟩
              rcases List.mem_cons.mp hy with rfl | hyt
              · exact False.elim (hnot hRxy)
              · exact ⟨y, hyt, hRxy⟩
            · rintro ⟨hPx, ⟨y, hyt, hRxy⟩⟩
              refine ⟨⟨hPx, ⟨y, List.mem_cons_of_mem _ hyt, hRxy⟩⟩, ?_⟩
              intro hRxa
              have hRay : R a y := hR_trans a x y (hR_symm x a hRxa) hRxy
              have hay : a = y := hLT.2.2.2 a haLT y (htLT y hyt) hRay
              exact ha_not_in_t (hay ▸ hyt)
        have hsplit := length_filter_add_length_filter_not p Q
        rw [hp_len, hnp_len] at hsplit
        rw [← hsplit, List.length_cons, Nat.mul_succ, Nat.add_comm]
  have hfull := hS LT hLT.1 (fun _ h => h)
  rw [← hfull]
  apply nodup_length_eq_of_equiv LP (LP.filter (fun x => decide (∃ y ∈ LT, R x y))) hLP.1 (nodup_filter _ LP hLP.1)
  intro x
  simp only [mem_filter_iff_and, decide_eq_true_eq, hLP.2]
  constructor
  · intro hPx; exact ⟨hPx, hLT.2.2.1 x hPx⟩
  · intro ⟨hPx, _⟩; exact hPx

theorem nodup_flatMap_pair {α β γ : Type} (L : List α) (M : List β) (g : α → β → γ)
    (hg : ∀ a1 b1 a2 b2, a1 ∈ L → a2 ∈ L → b1 ∈ M → b2 ∈ M → g a1 b1 = g a2 b2 → a1 = a2 ∧ b1 = b2)
    (hL : L.Nodup) (hM : M.Nodup) : (L.flatMap (fun a => M.map (g a))).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rcases List.nodup_cons.mp hL with ⟨ha, ht⟩
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · apply nodup_map_on (fun b => b ∈ M) (g a)
        · intro b1 b2 hb1 hb2 heq
          exact (hg a b1 a b2 List.mem_cons_self List.mem_cons_self hb1 hb2 heq).2
        · exact hM
        · intro b hb; exact hb
      · apply ih
        · intro a1 b1 a2 b2 ha1 ha2 hb1 hb2 heq
          exact hg a1 b1 a2 b2 (List.mem_cons_of_mem _ ha1) (List.mem_cons_of_mem _ ha2) hb1 hb2 heq
        · exact ht
      · intro x hx1 y hy1 hxy
        rcases List.mem_map.mp hx1 with ⟨b1, hb1, rfl⟩
        rcases List.mem_flatMap.mp hy1 with ⟨a2, ha2, hx2⟩
        rcases List.mem_map.mp hx2 with ⟨b2, hb2, hgb⟩
        have haeq := (hg a b1 a2 b2 List.mem_cons_self (List.mem_cons_of_mem _ ha2) hb1 hb2 (hxy.trans hgb.symm)).1
        exact ha (haeq ▸ ha2)

theorem finType_allFinFun {α : Type} (L : List α) (hL : L.Nodup) (hAll : ∀ x, x ∈ L) :
    ∀ m : Nat, ∃ LF : List (Fin m → α), LF.Nodup ∧ ∀ f : Fin m → α, f ∈ LF := by
  intro m
  induction m with
  | zero =>
      refine ⟨[Fin.elim0], by simp, fun f => ?_⟩
      exact List.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  | succ m ih =>
      rcases ih with ⟨LF, hLF_nd, hLF_all⟩
      let consFin : (Fin m → α) → α → Fin (m + 1) → α := fun f a i =>
        if hi : i.val < m then f ⟨i.val, hi⟩ else a
      refine ⟨LF.flatMap (fun f => L.map (consFin f)), ?_, ?_⟩
      · refine nodup_flatMap_pair LF L consFin ?_ hLF_nd hL
        intro f1 a1 f2 a2 _ _ _ _ heq
        refine ⟨funext (fun q => ?_), ?_⟩
        · have hq := congrFun heq ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          dsimp [consFin] at hq
          rw [if_true_f q.isLt, if_true_f q.isLt] at hq
          exact hq
        · have hm := congrFun heq ⟨m, Nat.lt_succ_self m⟩
          dsimp [consFin] at hm
          rw [dif_false_f (Nat.lt_irrefl m), dif_false_f (Nat.lt_irrefl m)] at hm
          exact hm
      · intro f
        let f_init : Fin m → α := fun q => f ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
        let a : α := f ⟨m, Nat.lt_succ_self m⟩
        apply List.mem_flatMap.mpr
        refine ⟨f_init, hLF_all f_init, List.mem_map.mpr ⟨a, hAll a, ?_⟩⟩
        funext i
        dsimp [consFin]
        by_cases hi : i.val < m
        · rw [dif_true_f hi]
        · rw [dif_false_f hi]
          have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
          rw [him]

theorem exists_finiteSet_of_all {α : Type} (L : List α) (hL : L.Nodup) (hAll : ∀ x, x ∈ L)
    (P : α → Prop) : ∃ LP : List α, IsFiniteSet P LP := by
  classical
  refine ⟨L.filter (fun x => decide (P x)), nodup_filter _ L hL, fun x => ?_⟩
  simp only [mem_filter_iff_and, decide_eq_true_eq]
  exact ⟨fun ⟨_, hPx⟩ => hPx, fun hPx => ⟨hAll x, hPx⟩⟩

theorem allFin_exists (d : Nat) : ∃ LF : List (Fin d), LF.Nodup ∧ ∀ i : Fin d, i ∈ LF := by
  induction d with
  | zero => exact ⟨[], List.nodup_nil, fun i => Fin.elim0 i⟩
  | succ d ih =>
      rcases ih with ⟨LF, hLF_nd, hLF_all⟩
      let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      let lift : Fin d → Fin (d + 1) := fun q => ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
      let rest := LF.map lift
      have hrest_nd : rest.Nodup := by
        apply nodup_map_on (fun _ => True) lift
        · intro q1 q2 _ _ heq
          exact Fin.ext (by simpa [lift] using congrArg Fin.val heq)
        · exact hLF_nd
        · intro _ _; trivial
      have htop_not : top ∉ rest := by
        intro hm
        rcases List.mem_map.mp hm with ⟨q, _, hq⟩
        have hv := congrArg Fin.val hq
        dsimp [top, lift] at hv
        omega
      refine ⟨top :: rest, List.nodup_cons.mpr ⟨htop_not, hrest_nd⟩, fun i => ?_⟩
      by_cases hi : i.val < d
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i.val, hi⟩, hLF_all _, rfl⟩)
      · have htop : i = top := Fin.ext (by dsimp [top]; omega)
        rw [htop]
        exact List.mem_cons_self

theorem card_eq_mul_of_fin_fibers {α : Type} [DecidableEq α] {P : α → Prop} {LP : List α}
    (hLP : IsFiniteSet P LP) {m : Nat} (f : α → Fin m) (k : Nat)
    (hfib : ∀ r : Fin m, ∀ LF : List α, IsFiniteSet (fun x => P x ∧ f x = r) LF → LF.length = k) :
    LP.length = m * k := by
  classical
  have hbound : ∀ t : Nat, t ≤ m → (LP.filter (fun x => decide ((f x).val < t))).length = t * k := by
    intro t
    induction t with
    | zero =>
        intro _
        have hnil : LP.filter (fun x => decide ((f x).val < 0)) = [] := by
          clear hLP hfib
          induction LP with
          | nil => rfl
          | cons u t _ => simp
        rw [hnil]
        simp
    | succ t ih =>
        intro htm
        have ih_t := ih (Nat.le_of_succ_le htm)
        let Q := LP.filter (fun x => decide ((f x).val < t + 1))
        let p : α → Bool := fun x => decide (f x = ⟨t, htm⟩)
        have hQ_nd : Q.Nodup := nodup_filter _ LP hLP.1
        have hp_len : (Q.filter p).length = k := by
          apply hfib ⟨t, htm⟩ (Q.filter p)
          refine ⟨nodup_filter p Q hQ_nd, fun x => ?_⟩
          simp only [Q, p, mem_filter_iff_and, decide_eq_true_eq, hLP.2]
          constructor
          · rintro ⟨⟨hPx, _⟩, hfx⟩; exact ⟨hPx, hfx⟩
          · rintro ⟨hPx, hfx⟩; refine ⟨⟨hPx, ?_⟩, hfx⟩; rw [hfx]; exact Nat.lt_succ_self t
        have hnp_len : (Q.filter (fun x => !p x)).length = t * k := by
          rw [← ih_t]
          apply nodup_length_eq_of_equiv (Q.filter (fun x => !p x)) (LP.filter (fun x => decide ((f x).val < t)))
            (nodup_filter _ Q hQ_nd) (nodup_filter _ LP hLP.1)
          intro x
          simp only [Q, p, mem_filter_iff_and, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not, hLP.2]
          constructor
          · rintro ⟨⟨hPx, hlt⟩, hne⟩
            refine ⟨hPx, ?_⟩
            have hnev : (f x).val ≠ t := fun he => hne (Fin.ext he)
            omega
          · rintro ⟨hPx, hlt⟩
            refine ⟨⟨hPx, Nat.lt_succ_of_lt hlt⟩, ?_⟩
            intro heq
            have hv : (f x).val = t := by simpa using congrArg Fin.val heq
            omega
        have hsplit := length_filter_add_length_filter_not p Q
        rw [hp_len, hnp_len] at hsplit
        rw [← hsplit, Nat.succ_mul, Nat.add_comm]
  have hfull := hbound m (Nat.le_refl m)
  rw [← hfull]
  apply nodup_length_eq_of_equiv LP (LP.filter (fun x => decide ((f x).val < m))) hLP.1 (nodup_filter _ LP hLP.1)
  intro x
  simp only [mem_filter_iff_and, decide_eq_true_eq, hLP.2]
  exact ⟨fun hPx => ⟨hPx, (f x).isLt⟩, fun ⟨hPx, _⟩ => hPx⟩

def finNatProd : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => finNatProd (fun q : Fin _ => f ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) * f ⟨_, Nat.lt_succ_self _⟩

theorem finNatProd_pos {m : Nat} (f : Fin m → Nat) (hf : ∀ i, 0 < f i) : 0 < finNatProd f := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
      unfold finNatProd
      exact Nat.mul_pos (ih _ (fun q => hf _)) (hf _)

end ListCountingHelpers

section FiniteFieldOrthoCounting

variable {K : Type} [MyField K]

def diagForm {d : Nat} (a : Fin d → K) (x y : Vec K d) : K :=
  finSum (fun i => MyField.mul (a i) (MyField.mul (x i) (y i)))

theorem diagForm_comm {d : Nat} (a : Fin d → K) (x y : Vec K d) :
    diagForm a x y = diagForm a y x := by
  unfold diagForm
  apply finSum_congr
  intro i
  rw [MyField.mul_comm (x i) (y i)]

theorem diagForm_smul_left {d : Nat} (a : Fin d → K) (c : K) (x y : Vec K d) :
    diagForm a (vSmul c x) y = MyField.mul c (diagForm a x y) := by
  unfold diagForm vSmul
  rw [← finSum_smul_left]
  apply finSum_congr
  intro i
  rw [MyField.mul_assoc c (x i) (y i), ← MyField.mul_assoc (a i) c _,
      MyField.mul_comm (a i) c, MyField.mul_assoc c (a i) _]

theorem diagForm_smul_right {d : Nat} (a : Fin d → K) (x : Vec K d) (c : K) (y : Vec K d) :
    diagForm a x (vSmul c y) = MyField.mul c (diagForm a x y) := by
  rw [diagForm_comm, diagForm_smul_left, diagForm_comm]

theorem diagForm_finSum_left {m d : Nat} (a : Fin d → K)
    (c : Fin m → K) (f : Fin m → Vec K d) (y : Vec K d) :
    diagForm a (fun i => finSum (fun p => MyField.mul (c p) (f p i))) y =
      finSum (fun p => MyField.mul (c p) (diagForm a (f p) y)) := by
  unfold diagForm
  calc
    finSum (fun i => MyField.mul (a i) (MyField.mul (finSum (fun p => MyField.mul (c p) (f p i))) (y i)))
        = finSum (fun i => finSum (fun p => MyField.mul (a i) (MyField.mul (MyField.mul (c p) (f p i)) (y i)))) := by
            apply finSum_congr; intro i
            rw [← finSum_smul_right, ← finSum_smul_left]
    _ = finSum (fun p => finSum (fun i => MyField.mul (c p) (MyField.mul (a i) (MyField.mul (f p i) (y i))))) := by
            rw [finSum_comm]
            apply finSum_congr; intro p; apply finSum_congr; intro i
            rw [MyField.mul_assoc (c p) (f p i) (y i), ← MyField.mul_assoc (a i) (c p) _,
                MyField.mul_comm (a i) (c p), MyField.mul_assoc (c p) (a i) _]
    _ = finSum (fun p => MyField.mul (c p) (finSum (fun i => MyField.mul (a i) (MyField.mul (f p i) (y i))))) := by
            apply finSum_congr; intro p; exact finSum_smul_left _ _

def IsOrthoFrame {d : Nat} (a : Fin d → K) (F : Fin d → Vec K d) : Prop :=
  (∀ p : Fin d, diagForm a (F p) (F p) ≠ MyField.zero) ∧
  (∀ p q : Fin d, p ≠ q → diagForm a (F p) (F q) = MyField.zero)

def swapFin {n : Nat} (u v i : Fin n) : Fin n :=
  if i = u then v else if i = v then u else i

theorem swapFin_involutive {n : Nat} (u v i : Fin n) :
    swapFin u v (swapFin u v i) = i := by
  dsimp [swapFin]
  by_cases hiu : i = u
  · rw [if_true_f hiu]
    by_cases hvu : v = u
    · rw [if_true_f hvu, hiu, hvu]
    · rw [if_false_f hvu, if_true_f rfl, hiu]
  · rw [if_false_f hiu]
    by_cases hiv : i = v
    · rw [if_true_f hiv, if_true_f rfl, hiv]
    · rw [if_false_f hiv, if_false_f hiu, if_false_f hiv]

theorem finSum_swap {n : Nat} (u v : Fin n) (f : Fin n → K) :
    finSum (fun i => f (swapFin u v i)) = finSum f := by
  by_cases huv : u = v
  · subst huv
    apply finSum_congr
    intro i
    dsimp [swapFin]
    by_cases hiu : i = u
    · rw [if_true_f hiu, hiu]
    · rw [if_false_f hiu, if_false_f hiu]
  · have hre : f = fun i =>
        MyField.add
          (MyField.add (f (swapFin u v i))
            (if i = u then fSub (f u) (f v) else MyField.zero))
          (if i = v then fSub (f v) (f u) else MyField.zero) := by
      funext i
      by_cases hiu : i = u
      · have hiv : i ≠ v := fun h => huv (hiu.symm.trans h)
        rw [if_true_f hiu, if_false_f hiv, add_zero_f]
        dsimp [swapFin]; rw [if_true_f hiu, ← hiu]
        unfold fSub
        rw [MyField.add_comm (f i) (MyField.neg (f v)), ← MyField.add_assoc, MyField.add_neg, MyField.zero_add]
      · by_cases hiv : i = v
        · rw [if_false_f hiu, if_true_f hiv, add_zero_f]
          dsimp [swapFin]; rw [if_false_f hiu, if_true_f hiv, ← hiv]
          unfold fSub
          rw [MyField.add_comm (f i) (MyField.neg (f u)), ← MyField.add_assoc, MyField.add_neg, MyField.zero_add]
        · rw [if_false_f hiu, if_false_f hiv, add_zero_f, add_zero_f]
          dsimp [swapFin]; rw [if_false_f hiu, if_false_f hiv]
    conv => rhs; rw [hre]
    rw [finSum_add, finSum_add, finSum_single, finSum_single, MyField.add_assoc]
    have hcancel : MyField.add (fSub (f u) (f v)) (fSub (f v) (f u)) = MyField.zero := by
      unfold fSub
      rw [MyField.add_assoc, ← MyField.add_assoc (MyField.neg (f v)) (f v) (MyField.neg (f u)),
          neg_add_f, MyField.zero_add, MyField.add_neg]
    rw [hcancel, add_zero_f]

private theorem finSumAux_restrict {n k : Nat} (hk : k ≤ n) (f : Fin (n + 1) → K) :
    finSumAux (n + 1) k (Nat.le_trans hk (Nat.le_succ n)) f =
      finSumAux n k hk (fun q => f ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]

private theorem finSum_succ_split {m : Nat} (f : Fin (m + 1) → K) :
    finSum f = MyField.add (finSum (fun q : Fin m => f ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩) := by
  simp only [finSum, finSumAux]
  rw [finSumAux_restrict (Nat.le_refl m) f]

private theorem finSum_peel {m : Nat} (p0 : Fin (m + 1)) (f : Fin (m + 1) → K) :
    finSum f = MyField.add
      (finSum (fun q : Fin m => f (swapFin p0 ⟨m, Nat.lt_succ_self m⟩ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)))
      (f p0) := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  rw [← finSum_swap p0 last f, finSum_succ_split]
  have hlast : swapFin p0 last last = p0 := by
    dsimp [swapFin]
    by_cases h : last = p0
    · rw [if_true_f h, h]
    · rw [if_false_f h, if_true_f rfl]
  rw [hlast]

theorem linIndep_succ_false : ∀ (k : Nat) (G : Fin (k + 1) → Vec K k),
    ¬ (∀ c : Fin (k + 1) → K, (∀ j : Fin k, finSum (fun p => MyField.mul (c p) (G p j)) = MyField.zero) →
      ∀ p : Fin (k + 1), c p = MyField.zero) := by
  intro k
  induction k with
  | zero =>
      intro G hli
      have h0 := hli (fun _ => MyField.one) (fun j => Fin.elim0 j) ⟨0, Nat.zero_lt_succ 0⟩
      exact MyField.zero_ne_one h0.symm
  | succ k ih =>
      intro G hli
      let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      let topIdx : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      by_cases hex : ∃ p0 : Fin (k + 2), G p0 last ≠ MyField.zero
      · rcases hex with ⟨p0, hp0⟩
        let perm : Fin (k + 1) → Fin (k + 2) :=
          fun q => swapFin p0 topIdx ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
        have hperm_ne : ∀ q : Fin (k + 1), perm q ≠ p0 := by
          intro q h
          dsimp [perm, swapFin] at h
          have hqn : (⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Fin (k + 2)) ≠ topIdx :=
            Fin.ne_of_val_ne (by simp [topIdx]; omega)
          by_cases hq1 : (⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Fin (k + 2)) = p0
          · rw [if_true_f hq1] at h
            exact hqn (hq1.trans h.symm)
          · rw [if_false_f hq1] at h
            rw [if_false_f hqn] at h
            exact hq1 h
        have hswap_lt : ∀ r : Fin (k + 2), r ≠ p0 → (swapFin p0 topIdx r).val < k + 1 := by
          intro r hrp
          dsimp [swapFin]
          rw [if_false_f hrp]
          by_cases hrt : r = topIdx
          · rw [if_true_f hrt]
            have hpn : p0.val ≠ k + 1 := fun h => hrp (hrt.trans (Fin.ext h.symm))
            omega
          · rw [if_false_f hrt]
            have hrn : r.val ≠ k + 1 := fun h => hrt (Fin.ext h)
            omega
        let αq : Fin (k + 1) → K := fun q => fDiv (G (perm q) last) (G p0 last)
        let G' : Fin (k + 1) → Vec K k := fun q j =>
          fSub (G (perm q) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
               (MyField.mul (αq q) (G p0 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
        apply ih G'
        intro d hd q0
        let c : Fin (k + 2) → K := fun r =>
          if hrp : r = p0 then MyField.neg (finSum (fun q => MyField.mul (d q) (αq q)))
          else d ⟨(swapFin p0 topIdx r).val, hswap_lt r hrp⟩
        have hc_p0 : c p0 = MyField.neg (finSum (fun q => MyField.mul (d q) (αq q))) := by
          dsimp [c]; rw [dif_true_f rfl]
        have hc_perm : ∀ q : Fin (k + 1), c (perm q) = d q := by
          intro q
          dsimp [c]
          rw [dif_false_f (hperm_ne q)]
          congr 1
          apply Fin.ext
          dsimp [perm]
          rw [swapFin_involutive]
        have hc_zero : ∀ j : Fin (k + 1), finSum (fun r => MyField.mul (c r) (G r j)) = MyField.zero := by
          intro j
          rw [finSum_peel p0]
          have hfirst : finSum (fun q : Fin (k + 1) => MyField.mul (c (perm q)) (G (perm q) j)) =
              finSum (fun q : Fin (k + 1) => MyField.mul (d q) (G (perm q) j)) := by
            apply finSum_congr; intro q; rw [hc_perm q]
          have hsecond : MyField.mul (c p0) (G p0 j) =
              finSum (fun q : Fin (k + 1) => MyField.neg (MyField.mul (d q) (MyField.mul (αq q) (G p0 j)))) := by
            rw [hc_p0, neg_mul_f, ← finSum_smul_right]
            have hneg_sum : ∀ (f : Fin (k + 1) → K),
                MyField.neg (finSum f) = finSum (fun q => MyField.neg (f q)) := by
              intro f
              have hm : (fun q => MyField.neg (f q)) = fun q => MyField.mul (MyField.neg MyField.one) (f q) := by
                funext q; rw [neg_mul_f, MyField.one_mul]
              rw [hm, finSum_smul_left, neg_mul_f, MyField.one_mul]
            rw [hneg_sum]
            apply finSum_congr; intro q
            rw [MyField.mul_assoc]
          change MyField.add (finSum (fun q : Fin (k + 1) => MyField.mul (c (perm q)) (G (perm q) j)))
            (MyField.mul (c p0) (G p0 j)) = MyField.zero
          rw [hfirst, hsecond, ← finSum_add]
          have hcomb : finSum (fun q : Fin (k + 1) =>
                MyField.add (MyField.mul (d q) (G (perm q) j))
                  (MyField.neg (MyField.mul (d q) (MyField.mul (αq q) (G p0 j))))) =
              finSum (fun q : Fin (k + 1) =>
                MyField.mul (d q) (fSub (G (perm q) j) (MyField.mul (αq q) (G p0 j)))) := by
            apply finSum_congr; intro q
            unfold fSub
            rw [MyField.left_distrib, mul_neg_f]
          rw [hcomb]
          by_cases hj : j.val < k
          · have hjeq : j = ⟨j.val, Nat.lt_succ_of_lt hj⟩ := Fin.ext rfl
            rw [hjeq]
            exact hd ⟨j.val, hj⟩
          · have hjeq : j = last := Fin.ext (by simp [last]; omega)
            rw [hjeq]
            apply finSum_eq_zero_of_all_zero
            intro q
            have hα : MyField.mul (αq q) (G p0 last) = G (perm q) last := by
              dsimp [αq, fDiv]
              rw [MyField.mul_assoc, inv_mul_cancel_f hp0, mul_one_f]
            rw [hα]
            unfold fSub
            rw [MyField.add_neg, mul_zero_f]
        have hcr := hli c hc_zero (perm q0)
        rw [hc_perm q0] at hcr
        exact hcr
      · have hall : ∀ p : Fin (k + 2), G p last = MyField.zero := by
          intro p
          exact Classical.byContradiction fun hne => hex ⟨p, hne⟩
        let G' : Fin (k + 1) → Vec K k :=
          fun q j => G ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        apply ih G'
        intro d hd q0
        let c : Fin (k + 2) → K := fun r =>
          if hr : r.val < k + 1 then d ⟨r.val, hr⟩ else MyField.zero
        have hc_zero : ∀ j : Fin (k + 1), finSum (fun r => MyField.mul (c r) (G r j)) = MyField.zero := by
          intro j
          by_cases hj : j.val < k
          · rw [finSum_succ_split]
            have htop : c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = MyField.zero := by
              dsimp [c]; rw [dif_false_f (by omega)]
            rw [htop, zero_mul_f, add_zero_f]
            have hjeq : j = ⟨j.val, Nat.lt_succ_of_lt hj⟩ := Fin.ext rfl
            rw [hjeq]
            have heq : finSum (fun q : Fin (k + 1) =>
                  MyField.mul (c ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) (G ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt hj⟩)) =
                finSum (fun q : Fin (k + 1) => MyField.mul (d q) (G' q ⟨j.val, hj⟩)) := by
              apply finSum_congr; intro q
              dsimp [c, G']
              rw [if_true_f q.isLt]
            rw [heq]
            exact hd ⟨j.val, hj⟩
          · have hjeq : j = last := Fin.ext (by simp [last]; omega)
            rw [hjeq]
            apply finSum_eq_zero_of_all_zero
            intro r
            rw [hall r, mul_zero_f]
        have hcr := hli c hc_zero ⟨q0.val, Nat.lt_succ_of_lt q0.isLt⟩
        dsimp [c] at hcr
        rw [if_true_f q0.isLt] at hcr
        exact hcr

theorem isBasis_of_linIndep {d : Nat} {F : Fin d → Vec K d}
    (hli : ∀ c : Fin d → K, (∀ j : Fin d, finSum (fun p => MyField.mul (c p) (F p j)) = MyField.zero) →
      ∀ p : Fin d, c p = MyField.zero) :
    IsBasis K d F := by
  refine ⟨hli, ?_⟩
  intro v
  let G : Fin (d + 1) → Vec K d := fun r =>
    if hr : r.val < d then F ⟨r.val, hr⟩ else v
  have hdep := linIndep_succ_false d G
  have hex : ∃ c : Fin (d + 1) → K,
      (∀ j : Fin d, finSum (fun r => MyField.mul (c r) (G r j)) = MyField.zero) ∧
      ∃ r0 : Fin (d + 1), c r0 ≠ MyField.zero := by
    exact Classical.byContradiction fun hno =>
      hdep (fun c hc r => Classical.byContradiction fun hne => hno ⟨c, hc, r, hne⟩)
  rcases hex with ⟨c, hc, r0, hr0⟩
  let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have hctop : c top ≠ MyField.zero := by
    intro htz
    have hli_c : ∀ j : Fin d, finSum (fun p => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (F p j)) = MyField.zero := by
      intro j
      have hj := hc j
      rw [finSum_succ_split] at hj
      change MyField.add (finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (G ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ j)))
        (MyField.mul (c top) (G top j)) = MyField.zero at hj
      rw [htz, zero_mul_f, add_zero_f] at hj
      have hG : finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (G ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ j)) =
          finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (F p j)) := by
        apply finSum_congr; intro p; dsimp [G]; rw [if_true_f p.isLt]
      rw [← hG]; exact hj
    have hall0 := hli (fun p => c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) hli_c
    by_cases hlt : r0.val < d
    · exact hr0 (hall0 ⟨r0.val, hlt⟩)
    · have heq : r0 = top := Fin.ext (by simp [top]; omega)
      rw [heq] at hr0
      exact hr0 htz
  refine ⟨fun p => MyField.neg (fDiv (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (c top)), ?_⟩
  intro j
  have hj := hc j
  rw [finSum_succ_split] at hj
  have hGtop : G top j = v j := by
    dsimp [G, top]
    rw [dif_false_f (Nat.lt_irrefl d)]
  have hGlt : finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (G ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ j)) =
      finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (F p j)) := by
    apply finSum_congr; intro p; dsimp [G]; rw [if_true_f p.isLt]
  change MyField.add (finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (G ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ j)))
    (MyField.mul (c top) (G top j)) = MyField.zero at hj
  rw [hGlt, hGtop] at hj
  have hsum : finSum (fun p : Fin d => MyField.mul (MyField.neg (fDiv (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (c top))) (F p j)) =
      MyField.mul (MyField.neg (MyField.inv (c top)))
        (finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (F p j))) := by
    rw [← finSum_smul_left]
    apply finSum_congr; intro p
    unfold fDiv
    rw [neg_mul_f, neg_mul_f,
        MyField.mul_comm (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (MyField.inv (c top)),
        MyField.mul_assoc (MyField.inv (c top)) (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (F p j)]
  rw [hsum]
  have hadd : MyField.mul (MyField.neg (MyField.inv (c top)))
      (MyField.add (finSum (fun p : Fin d => MyField.mul (c ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (F p j)))
        (MyField.mul (c top) (v j))) = MyField.zero := by
    rw [hj, mul_zero_f]
  rw [MyField.left_distrib] at hadd
  have hvterm : MyField.mul (MyField.neg (MyField.inv (c top))) (MyField.mul (c top) (v j)) = MyField.neg (v j) := by
    rw [neg_mul_f, ← MyField.mul_assoc, inv_mul_cancel_f hctop, MyField.one_mul]
  rw [hvterm] at hadd
  exact ((sub_eq_zero_iff_f _ _).mp hadd).symm

theorem isBasis_of_orthoFrame {d : Nat} (a : Fin d → K)
    {F : Fin d → Vec K d} (hF : IsOrthoFrame a F) : IsBasis K d F := by
  apply isBasis_of_linIndep
  intro c hc q
  have h0 : diagForm a (fun i => finSum (fun p => MyField.mul (c p) (F p i))) (F q) = MyField.zero := by
    unfold diagForm
    apply finSum_eq_zero_of_all_zero
    intro i
    dsimp only
    rw [hc i, zero_mul_f, mul_zero_f]
  rw [diagForm_finSum_left, finSum_eq_single q] at h0
  · exact (mul_eq_zero_iff_f.mp h0).resolve_right (hF.1 q)
  · intro p hpq; rw [hF.2 p q hpq, mul_zero_f]

theorem isOrthoFrame_iff_orthoBasis {d : Nat} {a : Fin d → K} (ha : ∀ i, a i ≠ MyField.zero)
    (F : Fin d → Vec K d) :
    IsOrthoFrame a F ↔ (IsBasis K d F ∧ ∀ p q : Fin d, p ≠ q → diagForm a (F p) (F q) = MyField.zero) := by
  constructor
  · intro hF
    exact ⟨isBasis_of_orthoFrame a hF, hF.2⟩
  · rintro ⟨hB, horth⟩
    refine ⟨?_, horth⟩
    intro p hpp
    have heq : ∀ i : Fin d, diagForm a (F p) (stdBasis K d i) = MyField.zero := by
      intro i
      rcases hB.2 (stdBasis K d i) with ⟨c, hc⟩
      have hsub : diagForm a (F p) (stdBasis K d i) =
          diagForm a (F p) (fun j => finSum (fun q => MyField.mul (c q) (F q j))) := by
        unfold diagForm
        apply finSum_congr; intro j; rw [hc j]
      rw [hsub, diagForm_comm, diagForm_finSum_left]
      apply finSum_eq_zero_of_all_zero
      intro q
      by_cases hqp : q = p
      · subst hqp; rw [hpp, mul_zero_f]
      · rw [horth q p hqp, mul_zero_f]
    have hF0 : ∀ i : Fin d, F p i = MyField.zero := by
      intro i
      have hi := heq i
      unfold diagForm stdBasis at hi
      rw [finSum_eq_single i] at hi
      · rw [if_true_f rfl, mul_one_f] at hi
        exact (mul_eq_zero_iff_f.mp hi).resolve_left (ha i)
      · intro j hji
        rw [if_false_f hji.symm, mul_zero_f, mul_zero_f]
    have h0 := hB.1 (fun q => if q = p then MyField.one else MyField.zero) (by
      intro j
      rw [finSum_eq_single p]
      · rw [if_true_f rfl, hF0 j, mul_zero_f]
      · intro q hqp; rw [if_false_f hqp, zero_mul_f]) p
    rw [if_true_f rfl] at h0
    exact MyField.zero_ne_one h0.symm

def IsPerm (d : Nat) (σ : Fin d → Fin d) : Prop :=
  (∀ p q : Fin d, σ p = σ q → p = q) ∧ (∀ q : Fin d, ∃ p : Fin d, σ p = q)

theorem perm_card_eq_fact : ∀ (d : Nat) (L : List (Fin d → Fin d)),
    IsFiniteSet (IsPerm d) L → L.length = fact d := by
  intro d
  induction d with
  | zero =>
      intro L hL
      classical
      have hall : IsFiniteSet (IsPerm 0) [Fin.elim0] := by
        refine ⟨by simp, fun σ => ?_⟩
        constructor
        · intro hmem
          rw [List.mem_singleton.mp hmem]
          exact ⟨fun p => Fin.elim0 p, fun q => Fin.elim0 q⟩
        · intro _
          exact List.mem_singleton.mpr (funext (fun p => Fin.elim0 p))
      exact finiteSet_card_unique hL hall
  | succ d ih =>
      intro L hL
      classical
      let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      rcases allFin_exists d with ⟨LD, hLD_nd, hLD_all⟩
      rcases finType_allFinFun LD hLD_nd hLD_all d with ⟨LP_all, hLP_all_nd, hLP_all_mem⟩
      rcases exists_finiteSet_of_all LP_all hLP_all_nd hLP_all_mem (IsPerm d) with ⟨LPd, hLPd⟩
      have hLPd_len : LPd.length = fact d := ih LPd hLPd
      change L.length = (d + 1) * fact d
      apply card_eq_mul_of_fin_fibers hL (fun σ => σ top) (fact d)
      intro r LF hLF
      rw [← hLPd_len]
      have hswap_ne_top : ∀ x : Fin (d + 1), x ≠ r → swapFin r top x ≠ top := by
        intro x hxr heq
        have hinv := congrArg (swapFin r top) heq
        rw [swapFin_involutive] at hinv
        dsimp [swapFin] at hinv
        by_cases htr : top = r
        · rw [if_true_f htr] at hinv
          exact hxr (hinv.trans htr)
        · rw [if_false_f htr, if_true_f rfl] at hinv
          exact hxr hinv
      have hswap_ne_top_lt : ∀ x : Fin (d + 1), x ≠ r → (swapFin r top x).val < d := by
        intro x hxr
        have hne := hswap_ne_top x hxr
        have hvn : (swapFin r top x).val ≠ d := fun h => hne (Fin.ext h)
        have hlt := (swapFin r top x).isLt
        omega
      let phi : (Fin (d + 1) → Fin (d + 1)) → (Fin d → Fin d) := fun σ q =>
        if h : σ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ≠ r then
          ⟨(swapFin r top (σ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)).val, hswap_ne_top_lt _ h⟩
        else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt⟩
      let psi : (Fin d → Fin d) → (Fin (d + 1) → Fin (d + 1)) := fun τ i =>
        if hi : i.val < d then
          swapFin r top ⟨(τ ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (τ ⟨i.val, hi⟩).isLt⟩
        else r
      apply finiteSet_bijection hLF hLPd phi psi
      · rintro σ ⟨⟨hinj, hsurj⟩, htop⟩
        have hne : ∀ q : Fin d, σ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ≠ r := by
          intro q hqr
          have hqt := hinj ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ top (hqr.trans htop.symm)
          have hv := congrArg Fin.val hqt
          dsimp [top] at hv
          omega
        refine ⟨fun q1 q2 heq => ?_, fun q0 => ?_⟩
        · dsimp [phi] at heq
          rw [dif_true_f (hne q1), dif_true_f (hne q2)] at heq
          have hv : (swapFin r top (σ ⟨q1.val, Nat.lt_succ_of_lt q1.isLt⟩)).val =
              (swapFin r top (σ ⟨q2.val, Nat.lt_succ_of_lt q2.isLt⟩)).val := by
            simpa using congrArg Fin.val heq
          have hs : swapFin r top (σ ⟨q1.val, Nat.lt_succ_of_lt q1.isLt⟩) =
              swapFin r top (σ ⟨q2.val, Nat.lt_succ_of_lt q2.isLt⟩) := Fin.ext hv
          have hσ := congrArg (swapFin r top) hs
          rw [swapFin_involutive, swapFin_involutive] at hσ
          have hqeq := hinj _ _ hσ
          exact Fin.ext (by simpa using congrArg Fin.val hqeq)
        · let target : Fin (d + 1) := swapFin r top ⟨q0.val, Nat.lt_succ_of_lt q0.isLt⟩
          rcases hsurj target with ⟨p, hp⟩
          have hp_ne_top : p ≠ top := by
            intro hpt
            rw [hpt, htop] at hp
            dsimp [target] at hp
            have h2 := congrArg (swapFin r top) hp
            rw [swapFin_involutive] at h2
            dsimp [swapFin] at h2
            rw [if_true_f rfl] at h2
            have hv := congrArg Fin.val h2
            dsimp [top] at hv
            omega
          have hplt : p.val < d := by
            have hvn : p.val ≠ d := fun h => hp_ne_top (Fin.ext h)
            omega
          refine ⟨⟨p.val, hplt⟩, ?_⟩
          dsimp [phi]
          rw [dif_true_f (hne ⟨p.val, hplt⟩)]
          apply Fin.ext
          change (swapFin r top (σ p)).val = q0.val
          rw [hp]
          dsimp [target]
          rw [swapFin_involutive]
      · rintro τ ⟨hinj, hsurj⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro p1 p2 heq
          by_cases h1 : p1.val < d <;> by_cases h2 : p2.val < d
          · dsimp [psi] at heq
            rw [dif_true_f h1, dif_true_f h2] at heq
            have hswap := congrArg (swapFin r top) heq
            rw [swapFin_involutive, swapFin_involutive] at hswap
            have hτ := hinj ⟨p1.val, h1⟩ ⟨p2.val, h2⟩ (Fin.ext (by simpa using congrArg Fin.val hswap))
            exact Fin.ext (by simpa using congrArg Fin.val hτ)
          · dsimp [psi] at heq
            rw [dif_true_f h1, dif_false_f h2] at heq
            have hswap := congrArg (swapFin r top) heq
            rw [swapFin_involutive] at hswap
            have hrtop : swapFin r top r = top := by dsimp [swapFin]; rw [if_true_f rfl]
            rw [hrtop] at hswap
            have hv := congrArg Fin.val hswap
            dsimp [top] at hv
            omega
          · dsimp [psi] at heq
            rw [dif_false_f h1, dif_true_f h2] at heq
            have hswap := congrArg (swapFin r top) heq
            rw [swapFin_involutive] at hswap
            have hrtop : swapFin r top r = top := by dsimp [swapFin]; rw [if_true_f rfl]
            rw [hrtop] at hswap
            have hv := congrArg Fin.val hswap
            dsimp [top] at hv
            omega
          · exact Fin.ext (by omega)
        · intro y
          by_cases hyr : y = r
          · refine ⟨top, ?_⟩
            dsimp [psi, top]
            rw [dif_false_f (Nat.lt_irrefl d), hyr]
          · have hlt := hswap_ne_top_lt y hyr
            rcases hsurj ⟨(swapFin r top y).val, hlt⟩ with ⟨q, hq⟩
            refine ⟨⟨q.val, Nat.lt_succ_of_lt q.isLt⟩, ?_⟩
            dsimp [psi]
            rw [dif_true_f q.isLt]
            have hqe : (⟨(τ q).val, Nat.lt_succ_of_lt (τ q).isLt⟩ : Fin (d + 1)) = swapFin r top y := by
              apply Fin.ext
              simpa using congrArg Fin.val hq
            rw [hqe, swapFin_involutive]
        · dsimp [psi, top]
          rw [dif_false_f (Nat.lt_irrefl d)]
      · rintro σ ⟨⟨hinj, _⟩, htop⟩
        have hne : ∀ q : Fin d, σ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ≠ r := by
          intro q hqr
          have hqt := hinj ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ top (hqr.trans htop.symm)
          have hv := congrArg Fin.val hqt
          dsimp [top] at hv
          omega
        funext i
        dsimp [psi, phi]
        by_cases hi : i.val < d
        · rw [dif_true_f hi]
          have hnei : σ i ≠ r := hne ⟨i.val, hi⟩
          have heq : (⟨(if h : ¬σ i = r then (⟨(swapFin r top (σ i)).val, hswap_ne_top_lt (σ i) h⟩ : Fin d)
              else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩).val,
              Nat.lt_succ_of_lt (if h : ¬σ i = r then (⟨(swapFin r top (σ i)).val, hswap_ne_top_lt (σ i) h⟩ : Fin d)
              else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩).isLt⟩ : Fin (d + 1)) =
              swapFin r top (σ i) := by
            apply Fin.ext
            rw [dif_true_f hnei]
          rw [heq, swapFin_involutive]
        · rw [dif_false_f hi]
          have hitop : i = top := Fin.ext (by dsimp [top]; omega)
          rw [hitop, htop]
      · rintro τ ⟨_, _⟩
        funext q
        dsimp [phi, psi]
        have hne : swapFin r top ⟨(τ q).val, Nat.lt_succ_of_lt (τ q).isLt⟩ ≠ r := by
          intro heq
          have hinv := congrArg (swapFin r top) heq
          rw [swapFin_involutive] at hinv
          have hrtop : swapFin r top r = top := by dsimp [swapFin]; rw [if_true_f rfl]
          rw [hrtop] at hinv
          have hv := congrArg Fin.val hinv
          dsimp [top] at hv
          omega
        have hdif1 : (if hi : (⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ : Fin (d + 1)).val < d then
            swapFin r top ⟨(τ ⟨q.val, hi⟩).val, Nat.lt_succ_of_lt (τ ⟨q.val, hi⟩).isLt⟩ else r) ≠ r := by
          rw [dif_true_f q.isLt]
          exact hne
        rw [dif_true_f hdif1]
        apply Fin.ext
        change (swapFin r top (if hi : q.val < d then
            swapFin r top ⟨(τ ⟨q.val, hi⟩).val, Nat.lt_succ_of_lt (τ ⟨q.val, hi⟩).isLt⟩ else r)).val = (τ q).val
        rw [dif_true_f q.isLt, swapFin_involutive]

def finProdAux (n : Nat) : (k : Nat) → (k ≤ n) → (Fin n → K) → K
  | 0, _, _ => MyField.one
  | k + 1, hk, f =>
      MyField.mul (finProdAux n k (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)

def finProd {n : Nat} (f : Fin n → K) : K :=
  finProdAux n n (Nat.le_refl n) f

theorem finProdAux_ne_zero (n k : Nat) (hk : k ≤ n) (f : Fin n → K) (hf : ∀ i, f i ≠ MyField.zero) :
    finProdAux n k hk f ≠ MyField.zero := by
  induction k with
  | zero => exact MyField.zero_ne_one.symm
  | succ k ih =>
      simp only [finProdAux]
      exact mul_ne_zero_f (ih (Nat.le_of_succ_le hk)) (hf ⟨k, hk⟩)

theorem finProd_ne_zero {n : Nat} (f : Fin n → K) (hf : ∀ i, f i ≠ MyField.zero) :
    finProd f ≠ MyField.zero :=
  finProdAux_ne_zero n n (Nat.le_refl n) f hf

theorem finProdAux_mul (n k : Nat) (hk : k ≤ n) (f g : Fin n → K) :
    finProdAux n k hk (fun i => MyField.mul (f i) (g i)) =
      MyField.mul (finProdAux n k hk f) (finProdAux n k hk g) := by
  induction k with
  | zero => simp only [finProdAux, mul_one_f]
  | succ k ih =>
      simp only [finProdAux]
      rw [ih (Nat.le_of_succ_le hk)]
      rw [MyField.mul_assoc (finProdAux n k _ f) (finProdAux n k _ g) (MyField.mul (f ⟨k, hk⟩) (g ⟨k, hk⟩)),
          ← MyField.mul_assoc (finProdAux n k _ g) (f ⟨k, hk⟩) (g ⟨k, hk⟩),
          MyField.mul_comm (finProdAux n k _ g) (f ⟨k, hk⟩),
          MyField.mul_assoc (f ⟨k, hk⟩) (finProdAux n k _ g) (g ⟨k, hk⟩),
          ← MyField.mul_assoc (finProdAux n k _ f) (f ⟨k, hk⟩) _]

theorem finProd_mul {n : Nat} (f g : Fin n → K) :
    finProd (fun i => MyField.mul (f i) (g i)) = MyField.mul (finProd f) (finProd g) :=
  finProdAux_mul n n (Nat.le_refl n) f g

private theorem finProdAux_restrict {n k : Nat} (hk : k ≤ n) (f : Fin (n + 1) → K) :
    finProdAux (n + 1) k (Nat.le_trans hk (Nat.le_succ n)) f =
      finProdAux n k hk (fun q => f ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [finProdAux]
      rw [ih (Nat.le_of_succ_le hk)]

theorem finProd_succ_split {m : Nat} (f : Fin (m + 1) → K) :
    finProd f = MyField.mul (finProd (fun q : Fin m => f ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩) := by
  simp only [finProd, finProdAux]
  rw [finProdAux_restrict (Nat.le_refl m) f]

theorem finProdAux_congr (n k : Nat) (hk : k ≤ n) (f g : Fin n → K) (hfg : ∀ i, f i = g i) :
    finProdAux n k hk f = finProdAux n k hk g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finProdAux]; rw [ih (Nat.le_of_succ_le hk), hfg]

theorem finProd_congr {n : Nat} {f g : Fin n → K} (hfg : ∀ i, f i = g i) :
    finProd f = finProd g :=
  finProdAux_congr n n (Nat.le_refl n) f g hfg

theorem exists_allFrames (finF : IsFiniteField K) (d : Nat) :
    ∃ LF : List (Fin d → Vec K d), LF.Nodup ∧ ∀ F : Fin d → Vec K d, F ∈ LF := by
  rcases finType_allFinFun finF.elems finF.elems_nodup finF.elems_mem d with ⟨LV, hLV_nd, hLV_mem⟩
  exact finType_allFinFun LV hLV_nd hLV_mem d

theorem finiteField_even_sq_bij (finF : IsFiniteField K) (htwo : fTwo K = MyField.zero) :
    (∀ x y : K, MyField.mul x x = MyField.mul y y → x = y) ∧
    (∀ y : K, ∃ x : K, MyField.mul x x = y) := by
  have hinj : ∀ x y : K, MyField.mul x x = MyField.mul y y → x = y := by
    intro x y hsq
    rcases (sq_eq_sq_iff_f x y).mp hsq with h | h
    · exact h
    · by_cases hy : y = MyField.zero
      · subst hy; rw [neg_zero_f] at h; exact h
      · have hneg := (eq_neg_self_iff_two_eq_zero y hy).mpr htwo
        exact h.trans hneg.symm
  refine ⟨hinj, fun y => ?_⟩
  classical
  exact Classical.byContradiction fun hno => by
    let S := finF.elems.map (fun x => MyField.mul x x)
    have hS_nd : S.Nodup :=
      nodup_map_on (fun _ => True) (fun x => MyField.mul x x)
        (fun x y _ _ h => hinj x y h) finF.elems finF.elems_nodup (fun _ _ => trivial)
    have hy_not : y ∉ S := by
      intro hm
      rcases List.mem_map.mp hm with ⟨x, _, hx⟩
      exact hno ⟨x, hx⟩
    have hcons_nd : (y :: S).Nodup := List.nodup_cons.mpr ⟨hy_not, hS_nd⟩
    have hle := nodup_length_le_of_subset (y :: S) finF.elems hcons_nd (fun z _ => finF.elems_mem z)
    rw [List.length_cons, List.length_map] at hle
    omega

def IsUnitOrthoFrame {d : Nat} (a : Fin d → K) (F : Fin d → Vec K d) : Prop :=
  (∀ p : Fin d, diagForm a (F p) (F p) = MyField.one) ∧
  (∀ p q : Fin d, p ≠ q → diagForm a (F p) (F q) = MyField.zero)

theorem isUnitOrthoFrame_isOrthoFrame {d : Nat} {a : Fin d → K} {F : Fin d → Vec K d}
    (hF : IsUnitOrthoFrame a F) : IsOrthoFrame a F :=
  ⟨fun p h => MyField.zero_ne_one (h.symm.trans (hF.1 p)), hF.2⟩

theorem finiteField_even_OB_count (finF : IsFiniteField K) (htwo : fTwo K = MyField.zero)
    {d : Nat} (a : Fin d → K)
    {orthList obList : List (Fin d → Vec K d)}
    (hOrth : IsFiniteSet (IsUnitOrthoFrame a) orthList)
    (hOB : IsTransversal BasisEquiv (IsOrthoFrame a) obList) :
    orthList.length = fact d * obList.length := by
  classical
  have hsq := finiteField_even_sq_bij finF htwo
  let normFrame : (Fin d → Vec K d) → (Fin d → Vec K d) := fun G p =>
    if h : ∃ r : K, MyField.mul r r = diagForm a (G p) (G p) ∧ r ≠ MyField.zero then
      vSmul (MyField.inv (Classical.choose h)) (G p)
    else G p
  have hnorm_prop : ∀ G : Fin d → Vec K d, IsOrthoFrame a G →
      IsUnitOrthoFrame a (normFrame G) ∧ BasisEquiv G (normFrame G) := by
    intro G hG
    have hex : ∀ p : Fin d, ∃ r : K, MyField.mul r r = diagForm a (G p) (G p) ∧ r ≠ MyField.zero := by
      intro p
      rcases hsq.2 (diagForm a (G p) (G p)) with ⟨r, hr⟩
      have hrnz : r ≠ MyField.zero := by
        intro hrz
        rw [hrz, zero_mul_f] at hr
        exact hG.1 p hr.symm
      exact ⟨r, hr, hrnz⟩
    have hnorm_eq : ∀ p : Fin d,
        normFrame G p = vSmul (MyField.inv (Classical.choose (hex p))) (G p) := fun p => by
      dsimp [normFrame]
      rw [dif_true_f (hex p)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p
      rw [hnorm_eq p, diagForm_smul_left, diagForm_smul_right]
      have hspec := Classical.choose_spec (hex p)
      conv => lhs; rhs; rhs; rw [← hspec.1]
      rw [← MyField.mul_assoc (MyField.inv (Classical.choose (hex p))) (Classical.choose (hex p)) (Classical.choose (hex p)),
          inv_mul_cancel_f hspec.2, MyField.one_mul, inv_mul_cancel_f hspec.2]
    · intro p q hpq
      rw [hnorm_eq p, hnorm_eq q, diagForm_smul_left, diagForm_smul_right, hG.2 p q hpq, mul_zero_f, mul_zero_f]
    · refine ⟨id, id, fun p => MyField.inv (Classical.choose (hex p)),
        fun _ => rfl, fun _ => rfl, fun p => inv_ne_zero_f (Classical.choose_spec (hex p)).2, fun p => hnorm_eq p⟩
  let obUnit := obList.map normFrame
  have hob_unit_len : obUnit.length = obList.length := List.length_map _
  have hob_unit_inj : ∀ G1 G2, G1 ∈ obList → G2 ∈ obList → normFrame G1 = normFrame G2 → G1 = G2 := by
    intro G1 G2 hG1 hG2 heq
    have h1 := (hnorm_prop G1 (hOB.2.1 G1 hG1)).2
    have h2 := (hnorm_prop G2 (hOB.2.1 G2 hG2)).2
    rw [heq] at h1
    exact hOB.2.2.2 G1 hG1 G2 hG2 (basisEquiv_trans h1 (basisEquiv_symm h2))
  have hob_unit_trans : IsTransversal BasisEquiv (IsUnitOrthoFrame a) obUnit := by
    refine ⟨nodup_map_on (fun G => G ∈ obList) normFrame hob_unit_inj obList hOB.1 (fun _ h => h), ?_, ?_, ?_⟩
    · intro U hU
      rcases List.mem_map.mp hU with ⟨G, hG, rfl⟩
      exact (hnorm_prop G (hOB.2.1 G hG)).1
    · intro F hF
      rcases hOB.2.2.1 F (isUnitOrthoFrame_isOrthoFrame hF) with ⟨G, hG, hFG⟩
      refine ⟨normFrame G, List.mem_map.mpr ⟨G, hG, rfl⟩,
        basisEquiv_trans hFG (hnorm_prop G (hOB.2.1 G hG)).2⟩
    · intro U1 hU1 U2 hU2 hU12
      rcases List.mem_map.mp hU1 with ⟨G1, hG1, rfl⟩
      rcases List.mem_map.mp hU2 with ⟨G2, hG2, rfl⟩
      have h1 := (hnorm_prop G1 (hOB.2.1 G1 hG1)).2
      have h2 := (hnorm_prop G2 (hOB.2.1 G2 hG2)).2
      have hG12 := basisEquiv_trans h1 (basisEquiv_trans hU12 (basisEquiv_symm h2))
      rw [hOB.2.2.2 G1 hG1 G2 hG2 hG12]
  rw [← hob_unit_len]
  apply card_eq_mul_transversal basisEquiv_refl (fun _ _ h => basisEquiv_symm h)
    (fun _ _ _ h1 h2 => basisEquiv_trans h1 h2) hOrth hob_unit_trans (fact d)
  intro U hU LF hLF
  rcases allFin_exists d with ⟨LD, hLD_nd, hLD_all⟩
  rcases finType_allFinFun LD hLD_nd hLD_all d with ⟨LP_all, hLP_all_nd, hLP_all_mem⟩
  rcases exists_finiteSet_of_all LP_all hLP_all_nd hLP_all_mem (IsPerm d) with ⟨LPd, hLPd⟩
  have hLPd_len : LPd.length = fact d := perm_card_eq_fact d LPd hLPd
  rw [← hLPd_len]
  have hUunit : IsUnitOrthoFrame a U := hob_unit_trans.2.1 U hU
  let phi : (Fin d → Vec K d) → (Fin d → Fin d) := fun F p =>
    if h : ∃ q : Fin d, F p = U q then Classical.choose h else p
  let psi : (Fin d → Fin d) → (Fin d → Vec K d) := fun σ p => U (σ p)
  have hUinj : ∀ p1 p2 : Fin d, U p1 = U p2 → p1 = p2 := by
    intro p1 p2 heq
    exact Classical.byContradiction fun hne => by
      have h0 := hUunit.2 p1 p2 hne
      rw [heq, hUunit.1 p2] at h0
      exact MyField.zero_ne_one h0.symm
  have heq_perm : ∀ F : Fin d → Vec K d, IsUnitOrthoFrame a F → BasisEquiv F U →
      ∃ σ : Fin d → Fin d, IsPerm d σ ∧ ∀ p : Fin d, F p = U (σ p) := by
    intro F hF ⟨σ, σInv, c, hL, hR, _, hG⟩
    have hc1 : ∀ p : Fin d, c p = MyField.one := by
      intro p
      have hdp := hUunit.1 p
      rw [hG p, diagForm_smul_left, diagForm_smul_right, hF.1 (σ p), mul_one_f] at hdp
      exact hsq.1 (c p) MyField.one (hdp.trans (mul_one_f _).symm)
    refine ⟨σInv, ⟨fun q1 q2 heq => by
        have := congrArg σ heq; rw [hR q1, hR q2] at this; exact this,
      fun p => ⟨σ p, hL p⟩⟩, fun q => ?_⟩
    have hq := hG (σInv q)
    rw [hc1 (σInv q), vSmul_one, hR q] at hq
    exact hq.symm
  apply finiteSet_bijection hLF hLPd phi psi
  · rintro F ⟨hFunit, hFE⟩
    rcases heq_perm F hFunit hFE with ⟨σ, ⟨hinj, hsurj⟩, hFσ⟩
    have hphi_eq : ∀ p : Fin d, phi F p = σ p := by
      intro p
      dsimp [phi]
      have hex : ∃ q : Fin d, F p = U q := ⟨σ p, hFσ p⟩
      rw [dif_true_f hex]
      have hch := Classical.choose_spec hex
      exact (hUinj _ _ ((hFσ p).symm.trans hch)).symm
    refine ⟨fun p1 p2 heq => ?_, fun q0 => ?_⟩
    · rw [hphi_eq p1, hphi_eq p2] at heq
      exact hinj p1 p2 heq
    · rcases hsurj q0 with ⟨p, hp⟩
      exact ⟨p, (hphi_eq p).trans hp⟩
  · rintro σ ⟨hinj, hsurj⟩
    refine ⟨⟨fun p => ?_, fun p q hpq => ?_⟩, ?_⟩
    · exact hUunit.1 (σ p)
    · exact hUunit.2 (σ p) (σ q) (fun h => hpq (hinj p q h))
    · have hex : ∀ q : Fin d, ∃ p : Fin d, σ p = q := hsurj
      let σInv : Fin d → Fin d := fun q => Classical.choose (hex q)
      have hR : ∀ q, σ (σInv q) = q := fun q => Classical.choose_spec (hex q)
      have hL : ∀ p, σInv (σ p) = p := fun p => hinj _ _ (hR (σ p))
      refine ⟨σInv, σ, fun _ => MyField.one, hR, hL,
        fun _ h => MyField.zero_ne_one h.symm, fun p => ?_⟩
      dsimp [psi]
      rw [vSmul_one, hR p]
  · rintro F ⟨hFunit, hFE⟩
    rcases heq_perm F hFunit hFE with ⟨σ, ⟨_, _⟩, hFσ⟩
    funext p
    dsimp [psi, phi]
    have hex : ∃ q : Fin d, F p = U q := ⟨σ p, hFσ p⟩
    rw [dif_true_f hex]
    exact (Classical.choose_spec hex).symm
  · rintro σ ⟨_, _⟩
    funext p
    dsimp [phi, psi]
    have hex : ∃ q : Fin d, U (σ p) = U q := ⟨σ p, rfl⟩
    rw [dif_true_f hex]
    exact hUinj _ _ (Classical.choose_spec hex).symm

theorem eq_of_nodup_subset_length {α : Type} (A B : List α)
    (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) (hlen : B.length ≤ A.length) :
    ∀ x ∈ B, x ∈ A := by
  classical
  intro x hxB
  exact Classical.byContradiction fun hxA => by
    have hnd : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxA, hA⟩
    have hle := nodup_length_le_of_subset (x :: A) B hnd (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hyA
      · exact hxB
      · exact hsub y hyA)
    rw [List.length_cons] at hle
    omega

noncomputable def dedupRel {α : Type} (R : α → α → Prop) : List α → List α
  | [] => []
  | a :: t => by
      classical
      exact if ∃ y ∈ dedupRel R t, R a y then dedupRel R t else a :: dedupRel R t

theorem exists_transversal_of_finiteSet {α : Type} {R : α → α → Prop}
    (hR_refl : ∀ x, R x x) (hR_symm : ∀ x y, R x y → R y x)
    {P : α → Prop} {LP : List α} (hLP : IsFiniteSet P LP) :
    ∃ LT : List α, IsTransversal R P LT := by
  classical
  have haux : ∀ L : List α,
      (dedupRel R L).Nodup ∧
      (∀ x ∈ dedupRel R L, x ∈ L) ∧
      (∀ x ∈ L, ∃ y ∈ dedupRel R L, R x y) ∧
      (∀ x ∈ dedupRel R L, ∀ y ∈ dedupRel R L, R x y → x = y) := by
    intro L
    induction L with
    | nil =>
        refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
        · intro x hx; exact False.elim (List.not_mem_nil hx)
        · intro x hx; exact False.elim (List.not_mem_nil hx)
        · intro x hx; exact False.elim (List.not_mem_nil hx)
    | cons a t ih =>
        rcases ih with ⟨ht_nd, ht_sub, ht_cov, ht_uniq⟩
        dsimp [dedupRel]
        by_cases hex : ∃ y ∈ dedupRel R t, R a y
        · rw [if_true_f hex]
          refine ⟨ht_nd, fun x hx => List.mem_cons_of_mem _ (ht_sub x hx), ?_, ht_uniq⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hex
          · exact ht_cov x hxt
        · rw [if_false_f hex]
          have ha_not : a ∉ dedupRel R t := fun hm => hex ⟨a, hm, hR_refl a⟩
          refine ⟨List.nodup_cons.mpr ⟨ha_not, ht_nd⟩, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ht_sub x hxt)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact ⟨x, List.mem_cons_self, hR_refl x⟩
            · rcases ht_cov x hxt with ⟨y, hy, hxy⟩
              exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
          · intro x hx y hy hxy
            rcases List.mem_cons.mp hx with hx_eq | hxt <;> rcases List.mem_cons.mp hy with hy_eq | hyt
            · exact hx_eq.trans hy_eq.symm
            · exact False.elim (hex ⟨y, hyt, hx_eq ▸ hxy⟩)
            · exact False.elim (hex ⟨x, hxt, hy_eq ▸ hR_symm x y hxy⟩)
            · exact ht_uniq x hxt y hyt hxy
  rcases haux LP with ⟨hnd, hsub, hcov, huniq⟩
  exact ⟨dedupRel R LP, hnd, fun x hx => (hLP.2 x).mp (hsub x hx),
    fun x hPx => hcov x ((hLP.2 x).mpr hPx), huniq⟩

def SameSqClass (x y : K) : Prop :=
  ∃ t : K, t ≠ MyField.zero ∧ y = MyField.mul (MyField.mul t t) x

theorem sameSqClass_refl (x : K) : SameSqClass x x :=
  ⟨MyField.one, MyField.zero_ne_one.symm, by rw [mul_one_f, MyField.one_mul]⟩

theorem sameSqClass_symm {x y : K} (h : SameSqClass x y) : SameSqClass y x := by
  rcases h with ⟨t, htnz, rfl⟩
  refine ⟨MyField.inv t, inv_ne_zero_f htnz, ?_⟩
  rw [MyField.mul_assoc (MyField.inv t) (MyField.inv t) _,
      ← MyField.mul_assoc (MyField.inv t) (MyField.mul t t) x,
      ← MyField.mul_assoc (MyField.inv t) t t,
      inv_mul_cancel_f htnz, MyField.one_mul,
      ← MyField.mul_assoc (MyField.inv t) t x,
      inv_mul_cancel_f htnz, MyField.one_mul]

theorem sameSqClass_trans {x y z : K} (h1 : SameSqClass x y) (h2 : SameSqClass y z) :
    SameSqClass x z := by
  rcases h1 with ⟨t1, ht1, rfl⟩
  rcases h2 with ⟨t2, ht2, rfl⟩
  refine ⟨MyField.mul t2 t1, mul_ne_zero_f ht2 ht1, ?_⟩
  have hsq : MyField.mul (MyField.mul t2 t1) (MyField.mul t2 t1) =
      MyField.mul (MyField.mul t2 t2) (MyField.mul t1 t1) := by
    rw [MyField.mul_assoc t2 t1 (MyField.mul t2 t1),
        ← MyField.mul_assoc t1 t2 t1, MyField.mul_comm t1 t2,
        MyField.mul_assoc t2 t1 t1, ← MyField.mul_assoc t2 t2 (MyField.mul t1 t1)]
  rw [hsq, MyField.mul_assoc (MyField.mul t2 t2) (MyField.mul t1 t1) x,
      MyField.mul_assoc t2 t2 _]

theorem sameSqClass_mul {x1 y1 x2 y2 : K} (h1 : SameSqClass x1 y1) (h2 : SameSqClass x2 y2) :
    SameSqClass (MyField.mul x1 x2) (MyField.mul y1 y2) := by
  rcases h1 with ⟨t1, ht1, rfl⟩
  rcases h2 with ⟨t2, ht2, rfl⟩
  refine ⟨MyField.mul t1 t2, mul_ne_zero_f ht1 ht2, ?_⟩
  calc
    MyField.mul (MyField.mul (MyField.mul t1 t1) x1) (MyField.mul (MyField.mul t2 t2) x2)
        = MyField.mul (MyField.mul (MyField.mul t1 t1) (MyField.mul t2 t2)) (MyField.mul x1 x2) := by
            rw [MyField.mul_assoc (MyField.mul t1 t1) x1 _,
                ← MyField.mul_assoc x1 (MyField.mul t2 t2) x2,
                MyField.mul_comm x1 (MyField.mul t2 t2),
                MyField.mul_assoc (MyField.mul t2 t2) x1 x2,
                ← MyField.mul_assoc (MyField.mul t1 t1) (MyField.mul t2 t2) _]
    _ = MyField.mul (MyField.mul (MyField.mul t1 t2) (MyField.mul t1 t2)) (MyField.mul x1 x2) := by
            congr 1
            rw [MyField.mul_assoc t1 t2 (MyField.mul t1 t2),
                ← MyField.mul_assoc t2 t1 t2, MyField.mul_comm t2 t1,
                MyField.mul_assoc t1 t2 t2, ← MyField.mul_assoc t1 t1 (MyField.mul t2 t2)]

theorem finiteField_odd_sqList (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero) :
    ∃ Kstar sqList : List K,
      IsFiniteSet (fun x : K => x ≠ MyField.zero) Kstar ∧
      IsFiniteSet (fun z : K => z ≠ MyField.zero ∧ ∃ x : K, MyField.mul x x = z) sqList ∧
      Kstar.length = 2 * sqList.length ∧
      ∃ ν : K, ν ≠ MyField.zero ∧ ∀ x : K, MyField.mul x x ≠ ν := by
  classical
  rcases exists_finiteSet_of_all finF.elems finF.elems_nodup finF.elems_mem (fun x : K => x ≠ MyField.zero) with
    ⟨Kstar, hKstar⟩
  let Rsq : K → K → Prop := fun x y => MyField.mul x x = MyField.mul y y
  rcases exists_transversal_of_finiteSet (R := Rsq) (fun _ => rfl) (fun _ _ h => h.symm) hKstar with
    ⟨LT, hLT⟩
  have hcard : Kstar.length = 2 * LT.length := by
    apply card_eq_mul_transversal (R := Rsq) (fun _ => rfl) (fun _ _ h => h.symm)
      (fun _ _ _ h1 h2 => h1.trans h2) hKstar hLT 2
    intro y hyLT LF hLF
    have hy_nz : y ≠ MyField.zero := hLT.2.1 y hyLT
    have hy_neg : y ≠ MyField.neg y := by
      intro h
      exact htwo ((eq_neg_self_iff_two_eq_zero y hy_nz).mp h)
    have hpair : IsFiniteSet (fun x : K => x ≠ MyField.zero ∧ Rsq x y) [y, MyField.neg y] := by
      refine ⟨?_, fun x => ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, by simp⟩
        intro hm
        exact hy_neg (List.mem_singleton.mp hm)
      · constructor
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨hy_nz, rfl⟩
          · rw [List.mem_singleton.mp hm]
            refine ⟨fun h => hy_nz (by rw [← neg_neg_f y, h, neg_zero_f]), ?_⟩
            dsimp [Rsq]; rw [neg_mul_f, mul_neg_f, neg_neg_f]
        · rintro ⟨_, hsq⟩
          rcases (sq_eq_sq_iff_f x y).mp hsq with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    exact finiteSet_card_unique hLF hpair
  let sqList := LT.map (fun y => MyField.mul y y)
  have hsq_len : sqList.length = LT.length := List.length_map _
  have hsq_nd : sqList.Nodup := by
    apply nodup_map_on (fun y => y ∈ LT) (fun y => MyField.mul y y) _ LT hLT.1 (fun _ h => h)
    intro y1 y2 hy1 hy2 heq
    exact hLT.2.2.2 y1 hy1 y2 hy2 heq
  have hsq_fs : IsFiniteSet (fun z : K => z ≠ MyField.zero ∧ ∃ x : K, MyField.mul x x = z) sqList := by
    refine ⟨hsq_nd, fun z => ?_⟩
    constructor
    · intro hz
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      have hynz : y ≠ MyField.zero := hLT.2.1 y hy
      exact ⟨mul_ne_zero_f hynz hynz, y, rfl⟩
    · rintro ⟨hznz, x, rfl⟩
      have hxnz : x ≠ MyField.zero := fun hxz => hznz (by rw [hxz, zero_mul_f])
      rcases hLT.2.2.1 x hxnz with ⟨y, hy, hxy⟩
      exact List.mem_map.mpr ⟨y, hy, hxy.symm⟩
  have hKstar_pos : 0 < Kstar.length := by
    have h1 : MyField.one ∈ Kstar := (hKstar.2 MyField.one).mpr MyField.zero_ne_one.symm
    cases Kstar with
    | nil => exact False.elim (List.not_mem_nil h1)
    | cons _ _ => exact Nat.zero_lt_succ _
  have hlt_len : sqList.length < Kstar.length := by omega
  have hex_nsq : ∃ ν ∈ Kstar, ν ∉ sqList :=
    Classical.byContradiction fun hno => by
      have hsub : ∀ x ∈ Kstar, x ∈ sqList := fun x hx =>
        Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩
      have hle := nodup_length_le_of_subset Kstar sqList hKstar.1 hsub
      omega
  rcases hex_nsq with ⟨ν, hνK, hν_not⟩
  have hν_nz : ν ≠ MyField.zero := (hKstar.2 ν).mp hνK
  refine ⟨Kstar, sqList, hKstar, hsq_fs, by omega, ν, hν_nz, fun x hsq => ?_⟩
  exact hν_not ((hsq_fs.2 ν).mpr ⟨hν_nz, x, hsq⟩)

theorem finiteField_odd_sq_class (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    {ν : K} (hν_nz : ν ≠ MyField.zero) (hν_nsq : ∀ x : K, MyField.mul x x ≠ ν) :
    ∀ c : K, c ≠ MyField.zero →
      ((∃ x : K, x ≠ MyField.zero ∧ MyField.mul x x = c) ∧
        ¬ (∃ x : K, x ≠ MyField.zero ∧ MyField.mul ν (MyField.mul x x) = c)) ∨
      (¬ (∃ x : K, x ≠ MyField.zero ∧ MyField.mul x x = c) ∧
        (∃ x : K, x ≠ MyField.zero ∧ MyField.mul ν (MyField.mul x x) = c)) := by
  classical
  rcases finiteField_odd_sqList finF htwo with ⟨Kstar, sqList, hKstar, hsq_fs, hlen, _, _, _⟩
  let nsqList := sqList.map (fun z => MyField.mul ν z)
  have hnsq_nd : nsqList.Nodup := by
    apply nodup_map_on (fun _ => True) (fun z => MyField.mul ν z) _ sqList hsq_fs.1 (fun _ _ => trivial)
    intro z1 z2 _ _ heq
    exact mul_left_cancel_f hν_nz heq
  have hdisj : ∀ z : K, z ∈ sqList → z ∉ nsqList := by
    intro z hz hnz
    rcases (hsq_fs.2 z).mp hz with ⟨_, x, hxz⟩
    rcases List.mem_map.mp hnz with ⟨w, hw, hwz⟩
    rcases (hsq_fs.2 w).mp hw with ⟨hwnz, y, hyw⟩
    have hynz : y ≠ MyField.zero := fun hy0 => hwnz (by rw [hy0, zero_mul_f] at hyw; exact hyw.symm)
    have hEq : MyField.mul (fDiv x y) (fDiv x y) = ν := by
      unfold fDiv
      rw [MyField.mul_assoc x (MyField.inv y) _,
          ← MyField.mul_assoc (MyField.inv y) x (MyField.inv y),
          MyField.mul_comm (MyField.inv y) x,
          MyField.mul_assoc x (MyField.inv y) (MyField.inv y),
          ← MyField.mul_assoc x x (MyField.mul (MyField.inv y) (MyField.inv y)),
          hxz, ← hwz, ← hyw]
      have hinv2 : MyField.mul (MyField.mul y y) (MyField.mul (MyField.inv y) (MyField.inv y)) = MyField.one := by
        rw [MyField.mul_assoc y y _, ← MyField.mul_assoc y (MyField.inv y) _,
            MyField.mul_comm y (MyField.inv y), inv_mul_cancel_f hynz, MyField.one_mul,
            MyField.mul_comm y (MyField.inv y), inv_mul_cancel_f hynz]
      rw [MyField.mul_assoc ν (MyField.mul y y) _, hinv2, mul_one_f]
    exact hν_nsq (fDiv x y) hEq
  have hunion_nd : (sqList ++ nsqList).Nodup :=
    List.nodup_append.mpr ⟨hsq_fs.1, hnsq_nd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hunion_sub : ∀ z ∈ sqList ++ nsqList, z ∈ Kstar := by
    intro z hz
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact (hKstar.2 z).mpr ((hsq_fs.2 z).mp hz1).1
    · rcases List.mem_map.mp hz2 with ⟨w, hw, rfl⟩
      exact (hKstar.2 _).mpr (mul_ne_zero_f hν_nz ((hsq_fs.2 w).mp hw).1)
  have hunion_len : Kstar.length ≤ (sqList ++ nsqList).length := by
    rw [List.length_append, List.length_map, hlen]
    omega
  have hcov := eq_of_nodup_subset_length (sqList ++ nsqList) Kstar hunion_nd hunion_sub hunion_len
  intro c hcnz
  rcases List.mem_append.mp (hcov c ((hKstar.2 c).mpr hcnz)) with hc1 | hc2
  · left
    rcases (hsq_fs.2 c).mp hc1 with ⟨_, x, hxc⟩
    have hxnz : x ≠ MyField.zero := fun hx0 => hcnz (by rw [hx0, zero_mul_f] at hxc; exact hxc.symm)
    refine ⟨⟨x, hxnz, hxc⟩, ?_⟩
    rintro ⟨y, hynz, hyc⟩
    have hmem : c ∈ nsqList :=
      List.mem_map.mpr ⟨MyField.mul y y, (hsq_fs.2 _).mpr ⟨mul_ne_zero_f hynz hynz, y, rfl⟩, hyc⟩
    exact hdisj c hc1 hmem
  · right
    rcases List.mem_map.mp hc2 with ⟨w, hw, hwc⟩
    rcases (hsq_fs.2 w).mp hw with ⟨hwnz, y, hyw⟩
    have hynz : y ≠ MyField.zero := fun hy0 => hwnz (by rw [hy0, zero_mul_f] at hyw; exact hyw.symm)
    refine ⟨?_, ⟨y, hynz, by rw [hyw]; exact hwc⟩⟩
    rintro ⟨x, hxnz, hxc⟩
    have hmem : c ∈ sqList := (hsq_fs.2 c).mpr ⟨hcnz, x, hxc⟩
    exact hdisj c hmem hc2

theorem finiteField_odd_two_var_diag (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    {a1 a2 c : K} (ha1 : a1 ≠ MyField.zero) (ha2 : a2 ≠ MyField.zero) :
    ∃ x y : K, MyField.add (MyField.mul a1 (MyField.mul x x)) (MyField.mul a2 (MyField.mul y y)) = c := by
  classical
  rcases finiteField_odd_sqList finF htwo with ⟨Kstar, sqList, hKstar, hsq_fs, hlen, _, _, _⟩
  let A0 := MyField.zero :: sqList
  have h0not : MyField.zero ∉ sqList := fun hm => ((hsq_fs.2 _).mp hm).1 rfl
  have hA0_nd : A0.Nodup := List.nodup_cons.mpr ⟨h0not, hsq_fs.1⟩
  have hA0_sq : ∀ z ∈ A0, ∃ x : K, MyField.mul x x = z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzS
    · exact ⟨MyField.zero, zero_mul_f _⟩
    · exact ((hsq_fs.2 z).mp hzS).2
  let S1 := A0.map (fun z => MyField.mul a1 z)
  let S2 := A0.map (fun z => fSub c (MyField.mul a2 z))
  have hS1_nd : S1.Nodup :=
    nodup_map_on (fun _ => True) (fun z => MyField.mul a1 z)
      (fun z1 z2 _ _ heq => mul_left_cancel_f ha1 heq) A0 hA0_nd (fun _ _ => trivial)
  have hS2_nd : S2.Nodup := by
    apply nodup_map_on (fun _ => True) (fun z => fSub c (MyField.mul a2 z)) _ A0 hA0_nd (fun _ _ => trivial)
    intro z1 z2 _ _ heq
    have h1 : fSub c (MyField.mul a2 z1) = fSub c (MyField.mul a2 z2) := heq
    unfold fSub at h1
    have h2 := add_left_cancel_f h1
    have h3 : MyField.mul a2 z1 = MyField.mul a2 z2 := by
      rw [← neg_neg_f (MyField.mul a2 z1), h2, neg_neg_f]
    exact mul_left_cancel_f ha2 h3
  have hfin_len : finF.elems.length = 1 + Kstar.length := by
    have h0K : MyField.zero ∉ Kstar := fun hm => ((hKstar.2 _).mp hm) rfl
    have hnd0 : (MyField.zero :: Kstar).Nodup := List.nodup_cons.mpr ⟨h0K, hKstar.1⟩
    have heq := nodup_length_eq_of_equiv finF.elems (MyField.zero :: Kstar) finF.elems_nodup hnd0 (fun z => by
      constructor
      · intro _
        by_cases hz : z = MyField.zero
        · subst hz; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hKstar.2 z).mpr hz)
      · intro _; exact finF.elems_mem z)
    rw [List.length_cons] at heq
    omega
  have hinter : ∃ w : K, w ∈ S1 ∧ w ∈ S2 :=
    Classical.byContradiction fun hno => by
      have hdisj : ∀ w1 ∈ S1, ∀ w2 ∈ S2, w1 ≠ w2 := fun w1 hw1 w2 hw2 heq =>
        hno ⟨w1, hw1, heq ▸ hw2⟩
      have hund : (S1 ++ S2).Nodup := List.nodup_append.mpr ⟨hS1_nd, hS2_nd, hdisj⟩
      have hle := nodup_length_le_of_subset (S1 ++ S2) finF.elems hund (fun z _ => finF.elems_mem z)
      rw [List.length_append, List.length_map, List.length_map, List.length_cons] at hle
      omega
  rcases hinter with ⟨w, hw1, hw2⟩
  rcases List.mem_map.mp hw1 with ⟨z1, hz1, rfl⟩
  rcases List.mem_map.mp hw2 with ⟨z2, hz2, h2⟩
  rcases hA0_sq z1 hz1 with ⟨x, rfl⟩
  rcases hA0_sq z2 hz2 with ⟨y, rfl⟩
  refine ⟨x, y, ?_⟩
  rw [← h2]
  unfold fSub
  rw [MyField.add_assoc, neg_add_f, add_zero_f]

theorem diagForm_add_left {d : Nat} (a : Fin d → K) (x y z : Vec K d) :
    diagForm a (vAdd x y) z = MyField.add (diagForm a x z) (diagForm a y z) := by
  unfold diagForm vAdd
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [right_distrib_f, MyField.left_distrib]

theorem diagForm_add_right {d : Nat} (a : Fin d → K) (x y z : Vec K d) :
    diagForm a x (vAdd y z) = MyField.add (diagForm a x y) (diagForm a x z) := by
  rw [diagForm_comm, diagForm_add_left, diagForm_comm, diagForm_comm a z x]

def vSub {d : Nat} (x y : Vec K d) : Vec K d := fun i => fSub (x i) (y i)

theorem diagForm_sub_left {d : Nat} (a : Fin d → K) (x y z : Vec K d) :
    diagForm a (vSub x y) z = fSub (diagForm a x z) (diagForm a y z) := by
  have h : vSub x y = vAdd x (vSmul (MyField.neg MyField.one) y) := by
    funext i; unfold vSub vAdd vSmul fSub
    rw [neg_mul_f, MyField.one_mul]
  rw [h, diagForm_add_left, diagForm_smul_left, neg_mul_f, MyField.one_mul]
  rfl

theorem diagForm_sub_right {d : Nat} (a : Fin d → K) (x y z : Vec K d) :
    diagForm a x (vSub y z) = fSub (diagForm a x y) (diagForm a x z) := by
  rw [diagForm_comm, diagForm_sub_left, diagForm_comm, diagForm_comm a z x]

theorem diagForm_comp {m d : Nat} {a : Fin d → K} {a' : Fin m → K}
    {T : Fin m → Vec K d}
    (hT_diag : ∀ r : Fin m, diagForm a (T r) (T r) = a' r)
    (hT_off : ∀ r s : Fin m, r ≠ s → diagForm a (T r) (T s) = MyField.zero)
    (c d' : Vec K m) :
    diagForm a (fun i => finSum (fun r => MyField.mul (c r) (T r i)))
               (fun i => finSum (fun s => MyField.mul (d' s) (T s i))) =
      diagForm a' c d' := by
  rw [diagForm_finSum_left]
  unfold diagForm
  apply finSum_congr; intro r
  change MyField.mul (c r) (diagForm a (T r) (fun i => finSum (fun s => MyField.mul (d' s) (T s i)))) =
      MyField.mul (a' r) (MyField.mul (c r) (d' r))
  rw [diagForm_comm, diagForm_finSum_left, finSum_eq_single r]
  · rw [diagForm_comm, hT_diag r, MyField.mul_comm (d' r) (a' r),
        ← MyField.mul_assoc (c r) (a' r) (d' r), MyField.mul_comm (c r) (a' r),
        MyField.mul_assoc (a' r) (c r) (d' r)]
  · intro s hsr
    rw [diagForm_comm, hT_off r s hsr.symm, mul_zero_f]

theorem orthoFrame_expand {d : Nat} {a a' : Fin d → K} {T : Fin d → Vec K d}
    (ha' : ∀ r, a' r ≠ MyField.zero)
    (hT_diag : ∀ r : Fin d, diagForm a (T r) (T r) = a' r)
    (hT_off : ∀ r s : Fin d, r ≠ s → diagForm a (T r) (T s) = MyField.zero) :
    let coord : Vec K d → Vec K d := fun u r => fDiv (diagForm a u (T r)) (a' r)
    (∀ u i, u i = finSum (fun r => MyField.mul (coord u r) (T r i))) ∧
    (∀ p, coord (T p) = stdBasis K d p) ∧
    (∀ u v, diagForm a' (coord u) (coord v) = diagForm a u v) := by
  intro coord
  have hT_orth : IsOrthoFrame a T := ⟨fun r h => ha' r ((hT_diag r).symm.trans h), hT_off⟩
  have hB : IsBasis K d T := isBasis_of_orthoFrame a hT_orth
  have hexp : ∀ u i, u i = finSum (fun r => MyField.mul (coord u r) (T r i)) := by
    intro u
    rcases hB.2 u with ⟨c, hc⟩
    have hc_eq : ∀ r : Fin d, c r = coord u r := by
      intro r
      have hdot : diagForm a u (T r) = diagForm a (fun i => finSum (fun q => MyField.mul (c q) (T q i))) (T r) := by
        unfold diagForm; apply finSum_congr; intro i; rw [hc i]
      rw [diagForm_finSum_left, finSum_eq_single r] at hdot
      · dsimp [coord, fDiv]
        rw [hdot, hT_diag r, MyField.mul_assoc, MyField.mul_comm (a' r) _, inv_mul_cancel_f (ha' r), mul_one_f]
      · intro q hqr; rw [hT_off q r hqr, mul_zero_f]
    intro i
    rw [hc i]
    apply finSum_congr; intro r; rw [hc_eq r]
  refine ⟨hexp, ?_, ?_⟩
  · intro p
    funext r
    dsimp [coord, stdBasis, fDiv]
    by_cases hrp : r = p
    · subst hrp; rw [if_true_f rfl, hT_diag r, MyField.mul_comm (a' r) _, inv_mul_cancel_f (ha' r)]
    · rw [if_false_f (fun h => hrp h.symm), hT_off p r (fun h => hrp h.symm), zero_mul_f]
  · intro u v
    have hcomp := diagForm_comp hT_diag hT_off (coord u) (coord v)
    rw [← hcomp]
    unfold diagForm
    apply finSum_congr; intro i
    dsimp only
    rw [← hexp u i, ← hexp v i]

def wittRefl {d : Nat} (a : Fin d → K) (w x : Vec K d) : Vec K d :=
  vSub x (vSmul (fDiv (MyField.mul (fTwo K) (diagForm a x w)) (diagForm a w w)) w)

theorem wittRefl_isom {d : Nat} (a : Fin d → K) (w : Vec K d) (hw : diagForm a w w ≠ MyField.zero)
    (x y : Vec K d) :
    diagForm a (wittRefl a w x) (wittRefl a w y) = diagForm a x y := by
  let d0 := diagForm a w w
  let px := diagForm a x w
  let py := diagForm a y w
  let α := fDiv (MyField.mul (fTwo K) px) d0
  let β := fDiv (MyField.mul (fTwo K) py) d0
  change diagForm a (vSub x (vSmul α w)) (vSub y (vSmul β w)) = diagForm a x y
  rw [diagForm_sub_left, diagForm_sub_right, diagForm_sub_right,
      diagForm_smul_left, diagForm_smul_right, diagForm_smul_right, diagForm_smul_left]
  have hwy : diagForm a w y = py := diagForm_comm a w y
  rw [hwy]
  have hβd0 : MyField.mul β d0 = MyField.mul (fTwo K) py := by
    dsimp [β, fDiv]
    rw [MyField.mul_assoc, inv_mul_cancel_f hw, mul_one_f]
  have hsub_py : fSub py (MyField.mul β d0) = MyField.neg py := by
    rw [hβd0]
    unfold fTwo fSub
    rw [right_distrib_f, MyField.one_mul, neg_add_distrib_f,
        ← MyField.add_assoc, MyField.add_neg, MyField.zero_add]
  have hterm2 : fSub (MyField.mul α py) (MyField.mul α (MyField.mul β d0)) =
      MyField.neg (MyField.mul α py) := by
    unfold fSub
    rw [← mul_neg_f α (MyField.mul β d0), ← MyField.left_distrib]
    change MyField.mul α (fSub py (MyField.mul β d0)) = MyField.neg (MyField.mul α py)
    rw [hsub_py, mul_neg_f]
  have hαβ : MyField.mul α py = MyField.mul β px := by
    dsimp [α, β, fDiv]
    rw [MyField.mul_assoc (MyField.mul (fTwo K) px) (MyField.inv d0) py,
        MyField.mul_comm (MyField.inv d0) py,
        ← MyField.mul_assoc (MyField.mul (fTwo K) px) py (MyField.inv d0),
        MyField.mul_assoc (fTwo K) px py,
        MyField.mul_comm px py,
        ← MyField.mul_assoc (fTwo K) py px,
        MyField.mul_assoc (MyField.mul (fTwo K) py) px (MyField.inv d0),
        MyField.mul_comm px (MyField.inv d0),
        ← MyField.mul_assoc (MyField.mul (fTwo K) py) (MyField.inv d0) px]
  change fSub (fSub (diagForm a x y) (MyField.mul β px))
              (fSub (MyField.mul α py) (MyField.mul β (MyField.mul α d0))) = diagForm a x y
  rw [← MyField.mul_assoc β α d0, MyField.mul_comm β α, MyField.mul_assoc α β d0, hterm2, hαβ]
  unfold fSub
  rw [neg_neg_f, MyField.add_assoc, neg_add_f, add_zero_f]

theorem witt_reflection_transitivity {d : Nat} (a : Fin d → K) (htwo : fTwo K ≠ MyField.zero)
    {u v : Vec K d} (huv : diagForm a u u = diagForm a v v) (hu : diagForm a u u ≠ MyField.zero) :
    ∃ T : Vec K d → Vec K d,
      (∀ x y : Vec K d, diagForm a (T x) (T y) = diagForm a x y) ∧ T u = v := by
  let du := diagForm a u u
  let uv := diagForm a u v
  have hdiag_sub : diagForm a (vSub u v) (vSub u v) = MyField.mul (fTwo K) (fSub du uv) := by
    rw [diagForm_sub_left, diagForm_sub_right, diagForm_sub_right, diagForm_comm a v u]
    change fSub (fSub du uv) (fSub uv (diagForm a v v)) = MyField.mul (fTwo K) (fSub du uv)
    rw [← huv]
    unfold fTwo fSub
    rw [right_distrib_f, MyField.one_mul, neg_add_distrib_f, neg_neg_f,
        MyField.add_comm (MyField.neg uv) du]
  have hdiag_add : diagForm a (vAdd u v) (vAdd u v) = MyField.mul (fTwo K) (MyField.add du uv) := by
    rw [diagForm_add_left, diagForm_add_right, diagForm_add_right, diagForm_comm a v u]
    change MyField.add (MyField.add du uv) (MyField.add uv (diagForm a v v)) =
      MyField.mul (fTwo K) (MyField.add du uv)
    rw [← huv]
    unfold fTwo
    rw [right_distrib_f, MyField.one_mul, MyField.add_comm uv du]
  have hsum_nz : MyField.add (diagForm a (vSub u v) (vSub u v)) (diagForm a (vAdd u v) (vAdd u v)) ≠ MyField.zero := by
    rw [hdiag_sub, hdiag_add, ← MyField.left_distrib]
    unfold fSub
    rw [MyField.add_assoc du (MyField.neg uv) (MyField.add du uv),
        ← MyField.add_assoc (MyField.neg uv) du uv,
        MyField.add_comm (MyField.neg uv) du, MyField.add_assoc du (MyField.neg uv) uv,
        neg_add_f, add_zero_f]
    have hdd : MyField.add du du = MyField.mul (fTwo K) du := by
      unfold fTwo; rw [right_distrib_f, MyField.one_mul]
    rw [hdd]
    exact mul_ne_zero_f htwo (mul_ne_zero_f htwo hu)
  by_cases hsub0 : diagForm a (vSub u v) (vSub u v) ≠ MyField.zero
  · refine ⟨wittRefl a (vSub u v), wittRefl_isom a (vSub u v) hsub0, ?_⟩
    have hcoeff : fDiv (MyField.mul (fTwo K) (diagForm a u (vSub u v)))
        (diagForm a (vSub u v) (vSub u v)) = MyField.one := by
      rw [diagForm_sub_right, hdiag_sub]
      change fDiv (MyField.mul (fTwo K) (fSub du uv)) (MyField.mul (fTwo K) (fSub du uv)) = MyField.one
      unfold fDiv
      have hden0 : MyField.mul (fTwo K) (fSub du uv) ≠ MyField.zero := by rw [← hdiag_sub]; exact hsub0
      rw [MyField.mul_comm _ (MyField.inv _)]
      exact inv_mul_cancel_f hden0
    funext i
    dsimp [wittRefl, vSub, vSmul]
    rw [hcoeff, MyField.one_mul]
    unfold fSub
    rw [neg_add_distrib_f, neg_neg_f, MyField.add_comm (MyField.neg (u i)) (v i),
        ← MyField.add_assoc, MyField.add_comm (u i) (v i), MyField.add_assoc,
        MyField.add_neg, add_zero_f]
  · have hadd0 : diagForm a (vAdd u v) (vAdd u v) ≠ MyField.zero := by
      intro ha0
      have hs0 : diagForm a (vSub u v) (vSub u v) = MyField.zero :=
        Classical.byContradiction hsub0
      rw [hs0, ha0, MyField.zero_add] at hsum_nz
      exact hsum_nz rfl
    refine ⟨fun x => vSmul (MyField.neg MyField.one) (wittRefl a (vAdd u v) x), ?_, ?_⟩
    · intro x y
      rw [diagForm_smul_left, diagForm_smul_right, wittRefl_isom a (vAdd u v) hadd0]
      rw [neg_mul_f, MyField.one_mul, neg_mul_f, MyField.one_mul, neg_neg_f]
    · have hcoeff : fDiv (MyField.mul (fTwo K) (diagForm a u (vAdd u v)))
          (diagForm a (vAdd u v) (vAdd u v)) = MyField.one := by
        rw [diagForm_add_right, hdiag_add]
        change fDiv (MyField.mul (fTwo K) (MyField.add du uv)) (MyField.mul (fTwo K) (MyField.add du uv)) = MyField.one
        unfold fDiv
        have hden0 : MyField.mul (fTwo K) (MyField.add du uv) ≠ MyField.zero := by rw [← hdiag_add]; exact hadd0
        rw [MyField.mul_comm _ (MyField.inv _)]
        exact inv_mul_cancel_f hden0
      funext i
      dsimp [vSmul, wittRefl, vSub, vAdd]
      rw [hcoeff, MyField.one_mul]
      unfold fSub
      rw [neg_add_distrib_f, ← MyField.add_assoc, MyField.add_neg, MyField.zero_add,
          neg_mul_f, MyField.one_mul, neg_neg_f]

theorem diagForm_stdBasis_left {d : Nat} (a : Fin d → K) (p : Fin d) (u : Vec K d) :
    diagForm a (stdBasis K d p) u = MyField.mul (a p) (u p) := by
  unfold diagForm stdBasis
  rw [finSum_eq_single p]
  · rw [if_true_f rfl, MyField.one_mul]
  · intro i hip
    rw [if_false_f hip.symm, zero_mul_f, mul_zero_f]

theorem two_coord_isometry (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    (k : Nat) (a : Fin (k + 2) → K) (ha : ∀ i, a i ≠ MyField.zero)
    (btop : K) (hbtop : btop ≠ MyField.zero) :
    ∃ (a' : Fin (k + 2) → K) (T2 : Fin (k + 2) → Vec K (k + 2)),
      (∀ i, a' i ≠ MyField.zero) ∧
      a' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = btop ∧
      finProd a' = finProd a ∧
      (∀ p : Fin (k + 2), diagForm a (T2 p) (T2 p) = a' p) ∧
      (∀ p q : Fin (k + 2), p ≠ q → diagForm a (T2 p) (T2 q) = MyField.zero) := by
  let last1 : Fin (k + 2) := ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
  let top1 : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
  have hlt_ne : last1 ≠ top1 := Fin.ne_of_val_ne (by dsimp [last1, top1]; omega)
  rcases finiteField_odd_two_var_diag finF htwo (ha top1) (ha last1) (c := btop) with ⟨x, y, hxy⟩
  let b_last := fDiv (MyField.mul (a top1) (a last1)) btop
  have hb_last : b_last ≠ MyField.zero :=
    mul_ne_zero_f (mul_ne_zero_f (ha top1) (ha last1)) (inv_ne_zero_f hbtop)
  let a' : Fin (k + 2) → K := fun i =>
    if i = top1 then btop else if i = last1 then b_last else a i
  let T2 : Fin (k + 2) → Vec K (k + 2) := fun p =>
    if p = top1 then
      fun i => if i = top1 then x else if i = last1 then y else MyField.zero
    else if p = last1 then
      vSmul (MyField.inv btop)
        (fun i => if i = top1 then MyField.neg (MyField.mul (a last1) y)
                  else if i = last1 then MyField.mul (a top1) x
                  else MyField.zero)
    else stdBasis K (k + 2) p
  have ha' : ∀ i, a' i ≠ MyField.zero := by
    intro i
    dsimp [a']
    by_cases hit : i = top1
    · rw [if_true_f hit]; exact hbtop
    · rw [if_false_f hit]
      by_cases hil : i = last1
      · rw [if_true_f hil]; exact hb_last
      · rw [if_false_f hil]; exact ha i
  have ha'_top : a' top1 = btop := by dsimp [a']; rw [if_true_f rfl]
  have ha'_last : a' last1 = b_last := by dsimp [a']; rw [if_false_f hlt_ne, if_true_f rfl]
  have ha'_lt : ∀ q : Fin k,
      a' ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ =
      a ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ := by
    intro q
    have hqt : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ top1 :=
      Fin.ne_of_val_ne (by dsimp [top1]; omega)
    have hql : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ last1 :=
      Fin.ne_of_val_ne (by dsimp [last1]; omega)
    dsimp [a']; rw [if_false_f hqt, if_false_f hql]
  have hprod : finProd a' = finProd a := by
    rw [finProd_succ_split a', finProd_succ_split (fun q => a' ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)]
    rw [finProd_succ_split a, finProd_succ_split (fun q => a ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)]
    have hpref : finProd (fun r : Fin k => a' ⟨r.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.isLt)⟩) =
        finProd (fun r : Fin k => a ⟨r.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.isLt)⟩) := by
      apply finProd_congr; intro r; exact ha'_lt r
    change MyField.mul (MyField.mul (finProd (fun r : Fin k => a' ⟨r.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.isLt)⟩)) (a' last1)) (a' top1) =
        MyField.mul (MyField.mul (finProd (fun r : Fin k => a ⟨r.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.isLt)⟩)) (a last1)) (a top1)
    rw [hpref, ha'_top, ha'_last, MyField.mul_assoc _ b_last btop, MyField.mul_assoc _ (a last1) (a top1)]
    congr 1
    dsimp [b_last, fDiv]
    rw [MyField.mul_assoc, inv_mul_cancel_f hbtop, mul_one_f, MyField.mul_comm]
  have hT2_top : ∀ i, T2 top1 i = (if i = top1 then x else if i = last1 then y else MyField.zero) := by
    intro i; dsimp [T2]; rw [if_true_f rfl]
  have hT2_last : ∀ i, T2 last1 i = MyField.mul (MyField.inv btop)
      (if i = top1 then MyField.neg (MyField.mul (a last1) y)
       else if i = last1 then MyField.mul (a top1) x
       else MyField.zero) := by
    intro i; dsimp [T2]; rw [if_false_f hlt_ne, if_true_f rfl]; rfl
  have hT2_lt : ∀ q : Fin k, T2 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ =
      stdBasis K (k + 2) ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ := by
    intro q
    have hqt : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ top1 :=
      Fin.ne_of_val_ne (by dsimp [top1]; omega)
    have hql : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ last1 :=
      Fin.ne_of_val_ne (by dsimp [last1]; omega)
    dsimp [T2]; rw [if_false_f hqt, if_false_f hql]
  have hT2_top_top : T2 top1 top1 = x := by rw [hT2_top, if_true_f rfl]
  have hT2_top_last : T2 top1 last1 = y := by rw [hT2_top, if_false_f hlt_ne, if_true_f rfl]
  have hT2_last_top : T2 last1 top1 = MyField.mul (MyField.inv btop) (MyField.neg (MyField.mul (a last1) y)) := by
    rw [hT2_last, if_true_f rfl]
  have hT2_last_last : T2 last1 last1 = MyField.mul (MyField.inv btop) (MyField.mul (a top1) x) := by
    rw [hT2_last, if_false_f hlt_ne, if_true_f rfl]
  have hdot_top_top : diagForm a (T2 top1) (T2 top1) = btop := by
    unfold diagForm
    rw [finSum_succ_split, finSum_succ_split]
    have hpref0 : finSum (fun q : Fin k => MyField.mul (a ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩)
        (MyField.mul (T2 top1 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩)
                     (T2 top1 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩))) = MyField.zero := by
      apply finSum_eq_zero_of_all_zero; intro q
      have hqt : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ top1 :=
        Fin.ne_of_val_ne (by dsimp [top1]; omega)
      have hql : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ last1 :=
        Fin.ne_of_val_ne (by dsimp [last1]; omega)
      rw [hT2_top, if_false_f hqt, if_false_f hql, zero_mul_f, mul_zero_f]
    rw [hpref0, MyField.zero_add]
    change MyField.add (MyField.mul (a last1) (MyField.mul (T2 top1 last1) (T2 top1 last1)))
                       (MyField.mul (a top1) (MyField.mul (T2 top1 top1) (T2 top1 top1))) = btop
    rw [hT2_top_last, hT2_top_top, MyField.add_comm]
    exact hxy
  have hdot_last_last : diagForm a (T2 last1) (T2 last1) = b_last := by
    unfold diagForm
    rw [finSum_succ_split, finSum_succ_split]
    have hpref0 : finSum (fun q : Fin k => MyField.mul (a ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩)
        (MyField.mul (T2 last1 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩)
                     (T2 last1 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩))) = MyField.zero := by
      apply finSum_eq_zero_of_all_zero; intro q
      have hqt : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ top1 :=
        Fin.ne_of_val_ne (by dsimp [top1]; omega)
      have hql : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ last1 :=
        Fin.ne_of_val_ne (by dsimp [last1]; omega)
      rw [hT2_last, if_false_f hqt, if_false_f hql, mul_zero_f, zero_mul_f, mul_zero_f]
    rw [hpref0, MyField.zero_add]
    change MyField.add (MyField.mul (a last1) (MyField.mul (T2 last1 last1) (T2 last1 last1)))
                       (MyField.mul (a top1) (MyField.mul (T2 last1 top1) (T2 last1 top1))) = b_last
    rw [hT2_last_last, hT2_last_top]
    have hsum_terms :
        MyField.add
          (MyField.mul (a last1) (MyField.mul (MyField.mul (MyField.inv btop) (MyField.mul (a top1) x))
                                              (MyField.mul (MyField.inv btop) (MyField.mul (a top1) x))))
          (MyField.mul (a top1) (MyField.mul (MyField.mul (MyField.inv btop) (MyField.neg (MyField.mul (a last1) y)))
                                              (MyField.mul (MyField.inv btop) (MyField.neg (MyField.mul (a last1) y))))) =
        MyField.mul (MyField.mul (MyField.inv btop) (MyField.inv btop))
          (MyField.mul (MyField.mul (a top1) (a last1)) btop) := by
      have ht1 : MyField.mul (a last1) (MyField.mul (MyField.mul (MyField.inv btop) (MyField.mul (a top1) x))
                    (MyField.mul (MyField.inv btop) (MyField.mul (a top1) x))) =
          MyField.mul (MyField.mul (MyField.inv btop) (MyField.inv btop))
            (MyField.mul (MyField.mul (a top1) (a last1)) (MyField.mul (a top1) (MyField.mul x x))) := by
        rw [MyField.mul_assoc (MyField.inv btop) (MyField.mul (a top1) x) _,
            ← MyField.mul_assoc (MyField.mul (a top1) x) (MyField.inv btop) _,
            MyField.mul_comm (MyField.mul (a top1) x) (MyField.inv btop),
            MyField.mul_assoc (MyField.inv btop) (MyField.mul (a top1) x) _,
            ← MyField.mul_assoc (MyField.inv btop) (MyField.inv btop) _,
            ← MyField.mul_assoc (a last1) (MyField.mul (MyField.inv btop) (MyField.inv btop)) _,
            MyField.mul_comm (a last1) (MyField.mul (MyField.inv btop) (MyField.inv btop)),
            MyField.mul_assoc (MyField.mul (MyField.inv btop) (MyField.inv btop)) (a last1) _]
        congr 1
        rw [MyField.mul_assoc (a top1) x (MyField.mul (a top1) x),
            ← MyField.mul_assoc x (a top1) x, MyField.mul_comm x (a top1),
            MyField.mul_assoc (a top1) x x,
            ← MyField.mul_assoc (a last1) (a top1) (MyField.mul (a top1) (MyField.mul x x)),
            MyField.mul_comm (a last1) (a top1)]
      have ht2 : MyField.mul (a top1) (MyField.mul (MyField.mul (MyField.inv btop) (MyField.neg (MyField.mul (a last1) y)))
                    (MyField.mul (MyField.inv btop) (MyField.neg (MyField.mul (a last1) y)))) =
          MyField.mul (MyField.mul (MyField.inv btop) (MyField.inv btop))
            (MyField.mul (MyField.mul (a top1) (a last1)) (MyField.mul (a last1) (MyField.mul y y))) := by
        rw [mul_neg_f (MyField.inv btop) (MyField.mul (a last1) y),
            neg_mul_f (MyField.mul (MyField.inv btop) (MyField.mul (a last1) y)) _,
            mul_neg_f _ (MyField.mul (MyField.inv btop) (MyField.mul (a last1) y)),
            neg_neg_f,
            MyField.mul_assoc (MyField.inv btop) (MyField.mul (a last1) y) _,
            ← MyField.mul_assoc (MyField.mul (a last1) y) (MyField.inv btop) _,
            MyField.mul_comm (MyField.mul (a last1) y) (MyField.inv btop),
            MyField.mul_assoc (MyField.inv btop) (MyField.mul (a last1) y) _,
            ← MyField.mul_assoc (MyField.inv btop) (MyField.inv btop) _,
            ← MyField.mul_assoc (a top1) (MyField.mul (MyField.inv btop) (MyField.inv btop)) _,
            MyField.mul_comm (a top1) (MyField.mul (MyField.inv btop) (MyField.inv btop)),
            MyField.mul_assoc (MyField.mul (MyField.inv btop) (MyField.inv btop)) (a top1) _]
        congr 1
        rw [MyField.mul_assoc (a last1) y (MyField.mul (a last1) y),
            ← MyField.mul_assoc y (a last1) y, MyField.mul_comm y (a last1),
            MyField.mul_assoc (a last1) y y,
            ← MyField.mul_assoc (a top1) (a last1) (MyField.mul (a last1) (MyField.mul y y))]
      rw [ht1, ht2, ← MyField.left_distrib, ← MyField.left_distrib, hxy]
    rw [hsum_terms, MyField.mul_assoc (MyField.inv btop) (MyField.inv btop) _,
        ← MyField.mul_assoc (MyField.inv btop) (MyField.mul (a top1) (a last1)) btop,
        MyField.mul_comm (MyField.inv btop) (MyField.mul (a top1) (a last1)),
        MyField.mul_assoc (MyField.mul (a top1) (a last1)) (MyField.inv btop) btop,
        inv_mul_cancel_f hbtop, mul_one_f]
    exact MyField.mul_comm (MyField.inv btop) (MyField.mul (a top1) (a last1))
  have hdot_top_last : diagForm a (T2 top1) (T2 last1) = MyField.zero := by
    unfold diagForm
    rw [finSum_succ_split, finSum_succ_split]
    have hpref0 : finSum (fun q : Fin k => MyField.mul (a ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩)
        (MyField.mul (T2 top1 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩)
                     (T2 last1 ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩))) = MyField.zero := by
      apply finSum_eq_zero_of_all_zero; intro q
      have hqt : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ top1 :=
        Fin.ne_of_val_ne (by dsimp [top1]; omega)
      have hql : (⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt q.isLt)⟩ : Fin (k + 2)) ≠ last1 :=
        Fin.ne_of_val_ne (by dsimp [last1]; omega)
      rw [hT2_top, if_false_f hqt, if_false_f hql, zero_mul_f, mul_zero_f]
    rw [hpref0, MyField.zero_add]
    change MyField.add (MyField.mul (a last1) (MyField.mul (T2 top1 last1) (T2 last1 last1)))
                       (MyField.mul (a top1) (MyField.mul (T2 top1 top1) (T2 last1 top1))) = MyField.zero
    rw [hT2_top_last, hT2_top_top, hT2_last_last, hT2_last_top]
    have ht1 : MyField.mul (a last1) (MyField.mul y (MyField.mul (MyField.inv btop) (MyField.mul (a top1) x))) =
        MyField.mul (MyField.inv btop) (MyField.mul (MyField.mul (a top1) (a last1)) (MyField.mul x y)) := by
      rw [MyField.mul_comm y _, MyField.mul_assoc (MyField.inv btop) _ y,
          ← MyField.mul_assoc (a last1) (MyField.inv btop) _,
          MyField.mul_comm (a last1) (MyField.inv btop),
          MyField.mul_assoc (MyField.inv btop) (a last1) _]
      congr 1
      rw [MyField.mul_assoc (a top1) x y, ← MyField.mul_assoc (a last1) (a top1) _,
          MyField.mul_comm (a last1) (a top1)]
    have ht2 : MyField.mul (a top1) (MyField.mul x (MyField.mul (MyField.inv btop) (MyField.neg (MyField.mul (a last1) y)))) =
        MyField.neg (MyField.mul (MyField.inv btop) (MyField.mul (MyField.mul (a top1) (a last1)) (MyField.mul x y))) := by
      rw [mul_neg_f, mul_neg_f, mul_neg_f,
          MyField.mul_comm x _, MyField.mul_assoc (MyField.inv btop) _ x,
          ← MyField.mul_assoc (a top1) (MyField.inv btop) _,
          MyField.mul_comm (a top1) (MyField.inv btop),
          MyField.mul_assoc (MyField.inv btop) (a top1) _]
      congr 2
      rw [MyField.mul_assoc (a last1) y x, MyField.mul_comm y x, ← MyField.mul_assoc (a top1) (a last1) _]
    rw [ht1, ht2, MyField.add_neg]
  refine ⟨a', T2, ha', ha'_top, hprod, ?_, ?_⟩
  · intro p
    by_cases hpt : p = top1
    · rw [hpt, ha'_top, hdot_top_top]
    · by_cases hpl : p = last1
      · rw [hpl, ha'_last, hdot_last_last]
      · have hp_lt : p.val < k := by
          have h1 : p.val ≠ k + 1 := fun h => hpt (Fin.ext h)
          have h2 : p.val ≠ k := fun h => hpl (Fin.ext h)
          omega
        have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp_lt)⟩ := Fin.ext rfl
        rw [hpeq, hT2_lt ⟨p.val, hp_lt⟩, diagForm_stdBasis_left]
        unfold stdBasis
        rw [if_true_f rfl, mul_one_f, ha'_lt ⟨p.val, hp_lt⟩]
  · intro p q hpq
    by_cases hpt : p = top1 <;> by_cases hqt : q = top1
    · exact False.elim (hpq (hpt.trans hqt.symm))
    · by_cases hql : q = last1
      · rw [hpt, hql, hdot_top_last]
      · have hq_lt : q.val < k := by
          have h1 : q.val ≠ k + 1 := fun h => hqt (Fin.ext h)
          have h2 : q.val ≠ k := fun h => hql (Fin.ext h)
          omega
        have hqeq : q = ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hq_lt)⟩ := Fin.ext rfl
        rw [hqeq, hT2_lt ⟨q.val, hq_lt⟩, diagForm_comm, diagForm_stdBasis_left, hpt, hT2_top,
            if_false_f (Fin.ne_of_val_ne (by dsimp [top1]; omega)),
            if_false_f (Fin.ne_of_val_ne (by dsimp [last1]; omega)), mul_zero_f]
    · by_cases hpl : p = last1
      · rw [hpl, hqt, diagForm_comm, hdot_top_last]
      · have hp_lt : p.val < k := by
          have h1 : p.val ≠ k + 1 := fun h => hpt (Fin.ext h)
          have h2 : p.val ≠ k := fun h => hpl (Fin.ext h)
          omega
        have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp_lt)⟩ := Fin.ext rfl
        rw [hpeq, hT2_lt ⟨p.val, hp_lt⟩, diagForm_stdBasis_left, hqt, hT2_top,
            if_false_f (Fin.ne_of_val_ne (by dsimp [top1]; omega)),
            if_false_f (Fin.ne_of_val_ne (by dsimp [last1]; omega)), mul_zero_f]
    · by_cases hpl : p = last1 <;> by_cases hql : q = last1
      · exact False.elim (hpq (hpl.trans hql.symm))
      · have hq_lt : q.val < k := by
          have h1 : q.val ≠ k + 1 := fun h => hqt (Fin.ext h)
          have h2 : q.val ≠ k := fun h => hql (Fin.ext h)
          omega
        have hqeq : q = ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hq_lt)⟩ := Fin.ext rfl
        rw [hqeq, hT2_lt ⟨q.val, hq_lt⟩, diagForm_comm, diagForm_stdBasis_left, hpl, hT2_last,
            if_false_f (Fin.ne_of_val_ne (by dsimp [top1]; omega)),
            if_false_f (Fin.ne_of_val_ne (by dsimp [last1]; omega)), mul_zero_f, mul_zero_f]
      · have hp_lt : p.val < k := by
          have h1 : p.val ≠ k + 1 := fun h => hpt (Fin.ext h)
          have h2 : p.val ≠ k := fun h => hpl (Fin.ext h)
          omega
        have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp_lt)⟩ := Fin.ext rfl
        rw [hpeq, hT2_lt ⟨p.val, hp_lt⟩, diagForm_stdBasis_left, hql, hT2_last,
            if_false_f (Fin.ne_of_val_ne (by dsimp [top1]; omega)),
            if_false_f (Fin.ne_of_val_ne (by dsimp [last1]; omega)), mul_zero_f, mul_zero_f]
      · have hp_lt : p.val < k := by
          have h1 : p.val ≠ k + 1 := fun h => hpt (Fin.ext h)
          have h2 : p.val ≠ k := fun h => hpl (Fin.ext h)
          omega
        have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hp_lt)⟩ := Fin.ext rfl
        rw [hpeq, hT2_lt ⟨p.val, hp_lt⟩, diagForm_stdBasis_left]
        have hq_lt : q.val < k := by
          have h1 : q.val ≠ k + 1 := fun h => hqt (Fin.ext h)
          have h2 : q.val ≠ k := fun h => hql (Fin.ext h)
          omega
        have hqeq : q = ⟨q.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hq_lt)⟩ := Fin.ext rfl
        rw [hqeq, hT2_lt ⟨q.val, hq_lt⟩]
        unfold stdBasis
        rw [if_false_f (by rw [← hpeq, ← hqeq]; exact hpq.symm), mul_zero_f]

theorem isometry_exists_of_same_disc (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero) :
    ∀ (d : Nat), 0 < d → ∀ (a b : Fin d → K),
      (∀ i, a i ≠ MyField.zero) → (∀ i, b i ≠ MyField.zero) →
      SameSqClass (finProd a) (finProd b) →
      ∃ M : Fin d → Vec K d,
        (∀ p : Fin d, diagForm a (M p) (M p) = b p) ∧
        (∀ p q : Fin d, p ≠ q → diagForm a (M p) (M q) = MyField.zero) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
      cases d with
      | zero =>
          intro _ a b _ _ hsc
          rcases hsc with ⟨t, _, ht⟩
          have hpa : finProd a = a ⟨0, Nat.zero_lt_succ 0⟩ := by
            rw [finProd_succ_split]; exact MyField.one_mul _
          have hpb : finProd b = b ⟨0, Nat.zero_lt_succ 0⟩ := by
            rw [finProd_succ_split]; exact MyField.one_mul _
          rw [hpa, hpb] at ht
          refine ⟨fun _ _ => t, fun p => ?_, fun p q hpq => ?_⟩
          · have hp0 : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
            rw [hp0]
            unfold diagForm
            rw [finSum_succ_split, show (finSum (fun q : Fin 0 => _)) = MyField.zero from rfl, MyField.zero_add]
            rw [ht, MyField.mul_comm (a ⟨0, _⟩) _]
          · exact False.elim (hpq (Fin.ext (by omega)))
      | succ k =>
          intro _ a b ha hb hsc
          let top1 : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
          rcases two_coord_isometry finF htwo k a ha (b top1) (hb top1) with
            ⟨a', T2, ha', ha'_top, hprod, hT2_diag, hT2_off⟩
          let a'_init : Fin (k + 1) → K := fun q => a' ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          let b_init : Fin (k + 1) → K := fun q => b ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          have hsc_init : SameSqClass (finProd a'_init) (finProd b_init) := by
            have hsc' : SameSqClass (finProd a') (finProd b) := by rw [hprod]; exact hsc
            rcases hsc' with ⟨t, htnz, ht⟩
            rw [finProd_succ_split a', finProd_succ_split b] at ht
            change MyField.mul (finProd b_init) (b top1) =
              MyField.mul (MyField.mul t t) (MyField.mul (finProd a'_init) (a' top1)) at ht
            rw [ha'_top, ← MyField.mul_assoc (MyField.mul t t) (finProd a'_init) (b top1),
                MyField.mul_comm (MyField.mul (MyField.mul t t) (finProd a'_init)) (b top1),
                MyField.mul_comm (finProd b_init) (b top1)] at ht
            exact ⟨t, htnz, mul_left_cancel_f (hb top1) ht⟩
          rcases ih (Nat.zero_lt_succ k) a'_init b_init
              (fun q => ha' _) (fun q => hb _) hsc_init with
            ⟨M_init, hM_init_diag, hM_init_off⟩
          let M1 : Fin (k + 2) → Vec K (k + 2) := fun p j =>
            if hp : p.val < k + 1 then
              if hj : j.val < k + 1 then M_init ⟨p.val, hp⟩ ⟨j.val, hj⟩ else MyField.zero
            else
              if hj : j.val < k + 1 then MyField.zero else MyField.one
          have hM1_top : M1 top1 = stdBasis K (k + 2) top1 := by
            funext j
            dsimp [M1, top1, stdBasis]
            rw [dif_false_f (Nat.lt_irrefl (k + 1))]
            by_cases hj : j.val < k + 1
            · rw [if_true_f hj, if_false_f (by intro heq; have hv := congrArg Fin.val heq; simp at hv; omega)]
            · rw [if_false_f hj, if_true_f (Fin.ext (by simp; omega))]
          have hM1_lt_top : ∀ (p : Fin (k + 1)), M1 ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ top1 = MyField.zero := by
            intro p
            dsimp [M1, top1]
            rw [if_true_f p.isLt, dif_false_f (Nat.lt_irrefl (k + 1))]
          have hM1_diag_lt : ∀ (p q : Fin (k + 1)),
              diagForm a' (M1 ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩) (M1 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) =
              diagForm a'_init (M_init p) (M_init q) := by
            intro p q
            unfold diagForm
            rw [finSum_succ_split]
            have htop0 : MyField.mul (a' top1) (MyField.mul (M1 ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ top1)
                (M1 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ top1)) = MyField.zero := by
              rw [hM1_lt_top p, zero_mul_f, mul_zero_f]
            change MyField.add (finSum (fun r : Fin (k + 1) =>
                MyField.mul (a'_init r)
                  (MyField.mul (M1 ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
                               (M1 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))))
              (MyField.mul (a' top1)
                (MyField.mul (M1 ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ top1)
                             (M1 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ top1))) = _
            rw [htop0, add_zero_f]
            apply finSum_congr; intro r
            dsimp [M1]
            rw [if_true_f p.isLt, if_true_f r.isLt, if_true_f q.isLt, if_true_f r.isLt]
          let M : Fin (k + 2) → Vec K (k + 2) := fun p i =>
            finSum (fun r => MyField.mul (M1 p r) (T2 r i))
          refine ⟨M, ?_, ?_⟩
          · intro p
            change diagForm a _ _ = b p
            rw [diagForm_comp hT2_diag hT2_off]
            by_cases hp : p.val < k + 1
            · have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt hp⟩ := Fin.ext rfl
              rw [hpeq, hM1_diag_lt ⟨p.val, hp⟩ ⟨p.val, hp⟩, hM_init_diag ⟨p.val, hp⟩]
            · have hptop : p = top1 := Fin.ext (by dsimp [top1]; omega)
              rw [hptop, hM1_top, diagForm_stdBasis_left]
              unfold stdBasis; rw [if_true_f rfl, mul_one_f, ha'_top]
          · intro p q hpq
            change diagForm a _ _ = MyField.zero
            rw [diagForm_comp hT2_diag hT2_off]
            by_cases hp : p.val < k + 1 <;> by_cases hq : q.val < k + 1
            · have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt hp⟩ := Fin.ext rfl
              have hqeq : q = ⟨q.val, Nat.lt_succ_of_lt hq⟩ := Fin.ext rfl
              rw [hpeq, hqeq, hM1_diag_lt ⟨p.val, hp⟩ ⟨q.val, hq⟩]
              exact hM_init_off ⟨p.val, hp⟩ ⟨q.val, hq⟩ (fun h => hpq (Fin.ext (by simpa using congrArg Fin.val h)))
            · have hqtop : q = top1 := Fin.ext (by dsimp [top1]; omega)
              have hpeq : p = ⟨p.val, Nat.lt_succ_of_lt hp⟩ := Fin.ext rfl
              rw [hqtop, hpeq, diagForm_comm, hM1_top, diagForm_stdBasis_left, hM1_lt_top ⟨p.val, hp⟩, mul_zero_f]
            · have hptop : p = top1 := Fin.ext (by dsimp [top1]; omega)
              have hqeq : q = ⟨q.val, Nat.lt_succ_of_lt hq⟩ := Fin.ext rfl
              rw [hptop, hqeq, hM1_top, diagForm_stdBasis_left, hM1_lt_top ⟨q.val, hq⟩, mul_zero_f]
            · exact False.elim (hpq (Fin.ext (by omega)))

theorem same_disc_of_isometry (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero) :
    ∀ (d : Nat), 0 < d → ∀ (a s : Fin d → K) (F : Fin d → Vec K d),
      (∀ i, a i ≠ MyField.zero) → (∀ i, s i ≠ MyField.zero) →
      (∀ p : Fin d, diagForm a (F p) (F p) = s p) →
      (∀ p q : Fin d, p ≠ q → diagForm a (F p) (F q) = MyField.zero) →
      SameSqClass (finProd a) (finProd s) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
      cases d with
      | zero =>
          intro _ a s F _ hs hF_diag _
          let i0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
          have hpa : finProd a = a i0 := by rw [finProd_succ_split]; exact MyField.one_mul _
          have hps : finProd s = s i0 := by rw [finProd_succ_split]; exact MyField.one_mul _
          have h0 := hF_diag i0
          unfold diagForm at h0
          rw [finSum_succ_split, show (finSum (fun q : Fin 0 => _)) = MyField.zero from rfl, MyField.zero_add] at h0
          change MyField.mul (a i0) (MyField.mul (F i0 i0) (F i0 i0)) = s i0 at h0
          have hFnz : F i0 i0 ≠ MyField.zero := by
            intro h
            rw [h, zero_mul_f, mul_zero_f] at h0
            exact hs i0 h0.symm
          rw [hpa, hps]
          exact ⟨F i0 i0, hFnz, by rw [← h0, MyField.mul_comm]⟩
      | succ k =>
          intro _ a s F ha hs hF_diag hF_off
          let top1 : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
          rcases two_coord_isometry finF htwo k a ha (s top1) (hs top1) with
            ⟨a', T2, ha', ha'_top, hprod, hT2_diag, hT2_off⟩
          have huv : diagForm a (F top1) (F top1) = diagForm a (T2 top1) (T2 top1) := by
            rw [hF_diag top1, hT2_diag top1, ha'_top]
          have hunz : diagForm a (F top1) (F top1) ≠ MyField.zero := by
            rw [hF_diag top1]; exact hs top1
          rcases witt_reflection_transitivity a htwo huv hunz with ⟨W, hW_isom, hW_top⟩
          rcases orthoFrame_expand ha' hT2_diag hT2_off with ⟨_, hcoord_T2, hcoord_isom⟩
          dsimp only at hcoord_T2 hcoord_isom
          let coord : Vec K (k + 2) → Vec K (k + 2) := fun u r => fDiv (diagForm a u (T2 r)) (a' r)
          let G : Fin (k + 2) → Vec K (k + 2) := fun p => coord (W (F p))
          have hG_diag : ∀ p, diagForm a' (G p) (G p) = s p := by
            intro p; dsimp [G]; rw [hcoord_isom, hW_isom, hF_diag p]
          have hG_off : ∀ p q, p ≠ q → diagForm a' (G p) (G q) = MyField.zero := by
            intro p q hpq; dsimp [G]; rw [hcoord_isom, hW_isom, hF_off p q hpq]
          have hG_top : G top1 = stdBasis K (k + 2) top1 := by
            dsimp [G]; rw [hW_top]; exact hcoord_T2 top1
          have hG_lt_top : ∀ p : Fin (k + 1), G ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ top1 = MyField.zero := by
            intro p
            have hne : (⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ : Fin (k + 2)) ≠ top1 :=
              Fin.ne_of_val_ne (by dsimp [top1]; omega)
            have h0 := hG_off ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ top1 hne
            rw [diagForm_comm, hG_top, diagForm_stdBasis_left] at h0
            exact (mul_eq_zero_iff_f.mp h0).resolve_left (ha' top1)
          let a'_init : Fin (k + 1) → K := fun q => a' ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          let s_init : Fin (k + 1) → K := fun q => s ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          let G_init : Fin (k + 1) → Vec K (k + 1) :=
            fun p j => G ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          have hG_init_diag : ∀ p : Fin (k + 1), diagForm a'_init (G_init p) (G_init p) = s_init p := by
            intro p
            have hp := hG_diag ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩
            unfold diagForm at hp ⊢
            rw [finSum_succ_split] at hp
            change MyField.add (finSum (fun j : Fin (k + 1) =>
                MyField.mul (a'_init j) (MyField.mul (G_init p j) (G_init p j))))
              (MyField.mul (a' top1) (MyField.mul (G ⟨p.val, _⟩ top1) (G ⟨p.val, _⟩ top1))) = s_init p at hp
            rw [hG_lt_top p, zero_mul_f, mul_zero_f, add_zero_f] at hp
            exact hp
          have hG_init_off : ∀ p q : Fin (k + 1), p ≠ q →
              diagForm a'_init (G_init p) (G_init q) = MyField.zero := by
            intro p q hpq
            have hne : (⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ : Fin (k + 2)) ≠ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ :=
              Fin.ne_of_val_ne (fun h => hpq (Fin.ext h))
            have hp := hG_off ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ hne
            unfold diagForm at hp ⊢
            rw [finSum_succ_split] at hp
            change MyField.add (finSum (fun j : Fin (k + 1) =>
                MyField.mul (a'_init j) (MyField.mul (G_init p j) (G_init q j))))
              (MyField.mul (a' top1) (MyField.mul (G ⟨p.val, _⟩ top1) (G ⟨q.val, _⟩ top1))) = MyField.zero at hp
            rw [hG_lt_top p, zero_mul_f, mul_zero_f, add_zero_f] at hp
            exact hp
          have hsc_init := ih (Nat.zero_lt_succ k) a'_init s_init G_init
            (fun q => ha' _) (fun q => hs _) hG_init_diag hG_init_off
          rw [← hprod, finProd_succ_split a', finProd_succ_split s]
          change SameSqClass (MyField.mul (finProd a'_init) (a' top1)) (MyField.mul (finProd s_init) (s top1))
          rw [ha'_top]
          exact sameSqClass_mul hsc_init (sameSqClass_refl (s top1))

def IsSignVec (d : Nat) (ε : Fin d → K) : Prop :=
  ∀ p : Fin d, ε p = MyField.one ∨ ε p = MyField.neg MyField.one

theorem signList_exists_and_card (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero) :
    ∀ d : Nat, ∃ LS : List (Fin d → K), IsFiniteSet (IsSignVec d) LS ∧ LS.length = Nat.pow 2 d := by
  intro d
  classical
  induction d with
  | zero =>
      refine ⟨[Fin.elim0], ⟨by simp, fun ε => ?_⟩, rfl⟩
      constructor
      · intro _ p; exact Fin.elim0 p
      · intro _; exact List.mem_singleton.mpr (funext (fun p => Fin.elim0 p))
  | succ d ih =>
      rcases ih with ⟨LS_d, hLS_d, hlen_d⟩
      rcases finType_allFinFun finF.elems finF.elems_nodup finF.elems_mem (d + 1) with ⟨Lall, hnd, hmem⟩
      rcases exists_finiteSet_of_all Lall hnd hmem (IsSignVec (d + 1)) with ⟨LS, hLS⟩
      refine ⟨LS, hLS, ?_⟩
      let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      let f : (Fin (d + 1) → K) → Fin 2 := fun ε =>
        if ε top = MyField.one then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
      have h1_neg : MyField.one ≠ (MyField.neg MyField.one : K) := by
        intro h
        exact htwo ((eq_neg_self_iff_two_eq_zero MyField.one MyField.zero_ne_one.symm).mp h)
      have hcard : LS.length = 2 * Nat.pow 2 d := by
        apply card_eq_mul_of_fin_fibers hLS f (Nat.pow 2 d)
        intro r LF hLF
        rw [← hlen_d]
        by_cases hr0 : r = (0 : Fin 2)
        · subst hr0
          let phi : (Fin (d + 1) → K) → (Fin d → K) := fun ε q => ε ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          let psi : (Fin d → K) → (Fin (d + 1) → K) := fun ε i =>
            if hi : i.val < d then ε ⟨i.val, hi⟩ else MyField.one
          apply finiteSet_bijection hLF hLS_d phi psi
          · rintro ε ⟨hsign, _⟩ q; exact hsign ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          · rintro ε hsign
            have hpsitop : psi ε top = MyField.one := by
              dsimp [psi, top]; exact dif_false_f (Nat.lt_irrefl d)
            refine ⟨fun i => ?_, ?_⟩
            · by_cases hi : i.val < d
              · dsimp [psi]; rw [dif_true_f hi]; exact hsign ⟨i.val, hi⟩
              · dsimp [psi]; rw [dif_false_f hi]; exact Or.inl rfl
            · dsimp [f]; rw [if_true_f hpsitop]
          · rintro ε ⟨_, hfr⟩
            have hε1 : ε top = MyField.one :=
              Classical.byContradiction fun hne => by
                dsimp [f] at hfr; rw [if_false_f hne] at hfr
                have hv := congrArg Fin.val hfr; simp at hv
            funext i
            dsimp [psi, phi]
            by_cases hi : i.val < d
            · rw [if_true_f hi]
            · rw [if_false_f hi]
              have hitop : i = top := Fin.ext (by dsimp [top]; omega)
              rw [hitop, hε1]
          · rintro ε _
            funext q; dsimp [phi, psi]; rw [if_true_f q.isLt]
        · have hr1 : r = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (by
            have hne : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
            have hrlt := r.isLt
            simp at *; omega)
          subst hr1
          let phi : (Fin (d + 1) → K) → (Fin d → K) := fun ε q => ε ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          let psi : (Fin d → K) → (Fin (d + 1) → K) := fun ε i =>
            if hi : i.val < d then ε ⟨i.val, hi⟩ else MyField.neg MyField.one
          apply finiteSet_bijection hLF hLS_d phi psi
          · rintro ε ⟨hsign, _⟩ q; exact hsign ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          · rintro ε hsign
            have hpsitop : psi ε top = MyField.neg MyField.one := by
              dsimp [psi, top]; exact dif_false_f (Nat.lt_irrefl d)
            refine ⟨fun i => ?_, ?_⟩
            · by_cases hi : i.val < d
              · dsimp [psi]; rw [dif_true_f hi]; exact hsign ⟨i.val, hi⟩
              · dsimp [psi]; rw [dif_false_f hi]; exact Or.inr rfl
            · dsimp [f]; rw [if_false_f (by rw [hpsitop]; exact h1_neg.symm)]
          · rintro ε ⟨hsign, hfr⟩
            have hεneg : ε top = MyField.neg MyField.one := by
              have hne1 : ε top ≠ MyField.one := by
                intro h1; dsimp [f] at hfr; rw [if_true_f h1] at hfr
                have hv := congrArg Fin.val hfr; simp at hv
              rcases hsign top with h | h
              · exact False.elim (hne1 h)
              · exact h
            funext i
            dsimp [psi, phi]
            by_cases hi : i.val < d
            · rw [if_true_f hi]
            · rw [if_false_f hi]
              have hitop : i = top := Fin.ext (by dsimp [top]; omega)
              rw [hitop, hεneg]
          · rintro ε _
            funext q; dsimp [phi, psi]; rw [if_true_f q.isLt]
      change LS.length = Nat.pow 2 d * 2
      rw [hcard, Nat.mul_comm]

def NormTupleVal (ν target : K) (d : Nat) (s : Fin d → K) : Prop :=
  (∀ p : Fin d, s p = MyField.one ∨ s p = ν) ∧ SameSqClass target (finProd s)

theorem normTupleVal_exists_and_card (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    {ν : K} (hν_nz : ν ≠ MyField.zero) (hν_nsq : ∀ x : K, MyField.mul x x ≠ ν) :
    ∀ (d : Nat), 0 < d → ∀ target : K, target ≠ MyField.zero →
      ∃ LS : List (Fin d → K), IsFiniteSet (NormTupleVal ν target d) LS ∧ LS.length = Nat.pow 2 (d - 1) := by
  intro d
  classical
  have h1_nu : (MyField.one : K) ≠ ν := by
    intro h
    exact hν_nsq MyField.one (by rw [mul_one_f]; exact h)
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
      cases d with
      | zero =>
          intro _ target htnz
          rcases finType_allFinFun finF.elems finF.elems_nodup finF.elems_mem 1 with ⟨Lall, hnd, hmem⟩
          rcases exists_finiteSet_of_all Lall hnd hmem (NormTupleVal ν target 1) with ⟨LS, hLS⟩
          refine ⟨LS, hLS, ?_⟩
          have hfin_1 : ∀ s : Fin 1 → K, finProd s = s ⟨0, Nat.zero_lt_succ 0⟩ := fun s => by
            rw [finProd_succ_split]; exact MyField.one_mul _
          rcases finiteField_odd_sq_class finF htwo hν_nz hν_nsq target htnz with ⟨⟨x, hxnz, rfl⟩, _⟩ | ⟨_, ⟨y, hynz, hy⟩⟩
          · have hsc1 : SameSqClass (MyField.mul x x) MyField.one :=
              ⟨MyField.inv x, inv_ne_zero_f hxnz, by
                rw [MyField.mul_assoc (MyField.inv x) (MyField.inv x) _,
                    ← MyField.mul_assoc (MyField.inv x) x x,
                    inv_mul_cancel_f hxnz, MyField.one_mul, inv_mul_cancel_f hxnz]⟩
            have hnsc_nu : ¬ SameSqClass (MyField.mul x x) ν := by
              rintro ⟨t, _, ht⟩
              have hsq : MyField.mul (MyField.mul t x) (MyField.mul t x) = ν := by
                rw [MyField.mul_assoc t x _, ← MyField.mul_assoc x t x, MyField.mul_comm x t,
                    MyField.mul_assoc t x x, ← MyField.mul_assoc t t (MyField.mul x x), ← ht]
              exact hν_nsq _ hsq
            have hall : IsFiniteSet (NormTupleVal ν (MyField.mul x x) 1) [fun _ => MyField.one] := by
              refine ⟨by simp, fun s => ?_⟩
              constructor
              · intro hm
                rw [List.mem_singleton.mp hm]
                exact ⟨fun _ => Or.inl rfl, by rw [hfin_1]; exact hsc1⟩
              · rintro ⟨hs, hsc⟩
                rw [hfin_1] at hsc
                apply List.mem_singleton.mpr
                funext p
                have hp0 : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
                rw [hp0]
                rcases hs ⟨0, Nat.zero_lt_succ 0⟩ with h | h
                · exact h
                · exact False.elim (hnsc_nu (by rw [← h]; exact hsc))
            have hlen := finiteSet_card_unique hLS hall
            rw [hlen]; rfl
          · have hsc_nu : SameSqClass target ν := by
              rw [← hy]
              refine ⟨MyField.inv y, inv_ne_zero_f hynz, ?_⟩
              rw [MyField.mul_assoc (MyField.inv y) (MyField.inv y) _,
                  ← MyField.mul_assoc (MyField.inv y) ν _,
                  MyField.mul_comm (MyField.inv y) ν,
                  MyField.mul_assoc ν (MyField.inv y) (MyField.mul y y),
                  ← MyField.mul_assoc (MyField.inv y) y y,
                  inv_mul_cancel_f hynz, MyField.one_mul,
                  MyField.mul_comm ν y, ← MyField.mul_assoc (MyField.inv y) y ν,
                  inv_mul_cancel_f hynz, MyField.one_mul]
            have hnsc_1 : ¬ SameSqClass target MyField.one := by
              rintro ⟨t, htnz', ht1⟩
              have hsq_inv : MyField.mul (MyField.mul t y) (MyField.mul t y) = MyField.inv ν := by
                have h1 : MyField.mul ν (MyField.mul (MyField.mul t y) (MyField.mul t y)) = MyField.one := by
                  rw [MyField.mul_assoc t y _, ← MyField.mul_assoc y t y, MyField.mul_comm y t,
                      MyField.mul_assoc t y y, ← MyField.mul_assoc t t (MyField.mul y y),
                      MyField.mul_comm ν _, MyField.mul_assoc (MyField.mul t t) (MyField.mul y y) ν,
                      MyField.mul_comm (MyField.mul y y) ν, hy]
                  exact ht1.symm
                have := congrArg (fun z => MyField.mul (MyField.inv ν) z) h1
                rw [← MyField.mul_assoc (MyField.inv ν) ν _, inv_mul_cancel_f hν_nz, MyField.one_mul, mul_one_f] at this
                exact this
              have htynz : MyField.mul t y ≠ MyField.zero := mul_ne_zero_f htnz' hynz
              have hsq : MyField.mul (MyField.inv (MyField.mul t y)) (MyField.inv (MyField.mul t y)) = ν := by
                have hinv1 := congrArg (fun z => MyField.mul z (MyField.mul (MyField.inv (MyField.mul t y)) (MyField.inv (MyField.mul t y)))) hsq_inv
                have hlhs : MyField.mul (MyField.mul (MyField.mul t y) (MyField.mul t y))
                    (MyField.mul (MyField.inv (MyField.mul t y)) (MyField.inv (MyField.mul t y))) = MyField.one := by
                  rw [MyField.mul_assoc (MyField.mul t y) (MyField.mul t y) _,
                      ← MyField.mul_assoc (MyField.mul t y) (MyField.inv (MyField.mul t y)) _,
                      MyField.mul_comm (MyField.mul t y) (MyField.inv (MyField.mul t y)),
                      inv_mul_cancel_f htynz, MyField.one_mul,
                      MyField.mul_comm (MyField.mul t y) (MyField.inv (MyField.mul t y)),
                      inv_mul_cancel_f htynz]
                rw [hlhs] at hinv1
                have h2 := congrArg (fun z => MyField.mul ν z) hinv1
                rw [mul_one_f, ← MyField.mul_assoc ν (MyField.inv ν) _, MyField.mul_comm ν (MyField.inv ν),
                    inv_mul_cancel_f hν_nz, MyField.one_mul] at h2
                exact h2.symm
              exact hν_nsq _ hsq
            have hall : IsFiniteSet (NormTupleVal ν target 1) [fun _ => ν] := by
              refine ⟨by simp, fun s => ?_⟩
              constructor
              · intro hm
                rw [List.mem_singleton.mp hm]
                exact ⟨fun _ => Or.inr rfl, by rw [hfin_1]; exact hsc_nu⟩
              · rintro ⟨hs, hsc⟩
                rw [hfin_1] at hsc
                apply List.mem_singleton.mpr
                funext p
                have hp0 : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
                rw [hp0]
                rcases hs ⟨0, Nat.zero_lt_succ 0⟩ with h | h
                · exact False.elim (hnsc_1 (by rw [← h]; exact hsc))
                · exact h
            have hlen := finiteSet_card_unique hLS hall
            rw [hlen]; rfl
      | succ k =>
          intro _ target htnz
          rcases finType_allFinFun finF.elems finF.elems_nodup finF.elems_mem (k + 2) with ⟨Lall, hnd, hmem⟩
          rcases exists_finiteSet_of_all Lall hnd hmem (NormTupleVal ν target (k + 2)) with ⟨LS, hLS⟩
          refine ⟨LS, hLS, ?_⟩
          let top : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
          let f : (Fin (k + 2) → K) → Fin 2 := fun s =>
            if s top = MyField.one then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
          rcases ih (Nat.zero_lt_succ k) target htnz with ⟨LS1, hLS1, hlen1⟩
          let tDiv := fDiv target ν
          have htDiv_nz : tDiv ≠ MyField.zero := mul_ne_zero_f htnz (inv_ne_zero_f hν_nz)
          rcases ih (Nat.zero_lt_succ k) tDiv htDiv_nz with ⟨LS2, hLS2, hlen2⟩
          have hcard : LS.length = 2 * Nat.pow 2 k := by
            apply card_eq_mul_of_fin_fibers hLS f (Nat.pow 2 k)
            intro r LF hLF
            by_cases hr0 : r = ⟨0, Nat.zero_lt_succ 1⟩
            · subst hr0
              have hlen1' : LS1.length = Nat.pow 2 k := hlen1
              rw [← hlen1']
              let phi : (Fin (k + 2) → K) → (Fin (k + 1) → K) := fun s q => s ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
              let psi : (Fin (k + 1) → K) → (Fin (k + 2) → K) := fun s i =>
                if hi : i.val < k + 1 then s ⟨i.val, hi⟩ else MyField.one
              apply finiteSet_bijection hLF hLS1 phi psi
              · rintro s ⟨⟨hs, hsc⟩, hfs⟩
                have hs_top : s top = MyField.one := by
                  exact Classical.byContradiction fun hne => by
                    dsimp [f] at hfs; rw [if_false_f hne] at hfs
                    have hv := congrArg Fin.val hfs; simp at hv
                refine ⟨fun q => hs _, ?_⟩
                rw [finProd_succ_split s] at hsc
                change SameSqClass target (MyField.mul (finProd (phi s)) (s top)) at hsc
                rw [hs_top, mul_one_f] at hsc
                exact hsc
              · rintro s ⟨hs, hsc⟩
                refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
                · by_cases hi : i.val < k + 1
                  · dsimp [psi]; rw [dif_true_f hi]; exact hs ⟨i.val, hi⟩
                  · dsimp [psi]; rw [dif_false_f hi]; exact Or.inl rfl
                · rw [finProd_succ_split (psi s)]
                  have hinit : (fun q : Fin (k + 1) => psi s ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) = s := by
                    funext q; dsimp [psi]; rw [if_true_f q.isLt]
                  have htop : psi s top = MyField.one := by
                    dsimp [psi, top]; exact dif_false_f (Nat.lt_irrefl (k + 1))
                  rw [hinit, htop, mul_one_f]; exact hsc
                · have htop : psi s top = MyField.one := by
                    dsimp [psi, top]; exact dif_false_f (Nat.lt_irrefl (k + 1))
                  dsimp [f]; rw [if_true_f htop]
              · rintro s ⟨⟨hs, _⟩, hfs⟩
                have hs_top : s top = MyField.one := by
                  exact Classical.byContradiction fun hne => by
                    dsimp [f] at hfs; rw [if_false_f hne] at hfs
                    have hv := congrArg Fin.val hfs; simp at hv
                funext i
                dsimp [psi, phi]
                by_cases hi : i.val < k + 1
                · rw [if_true_f hi]
                · rw [if_false_f hi]
                  have hitop : i = top := Fin.ext (by dsimp [top]; omega)
                  rw [hitop, hs_top]
              · rintro s _
                funext q; dsimp [phi, psi]; rw [if_true_f q.isLt]
            · have hr1 : r = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (by
                have hne : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
                have hrlt := r.isLt
                simp at *; omega)
              subst hr1
              have hlen2' : LS2.length = Nat.pow 2 k := hlen2
              rw [← hlen2']
              let phi : (Fin (k + 2) → K) → (Fin (k + 1) → K) := fun s q => s ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
              let psi : (Fin (k + 1) → K) → (Fin (k + 2) → K) := fun s i =>
                if hi : i.val < k + 1 then s ⟨i.val, hi⟩ else ν
              apply finiteSet_bijection hLF hLS2 phi psi
              · rintro s ⟨⟨hs, hsc⟩, hfs⟩
                have hs_top : s top = ν := by
                  have hne1 : s top ≠ MyField.one := by
                    intro h1; dsimp [f] at hfs; rw [if_true_f h1] at hfs
                    have hv := congrArg Fin.val hfs; simp at hv
                  rcases hs top with h | h
                  · exact False.elim (hne1 h)
                  · exact h
                refine ⟨fun q => hs _, ?_⟩
                rw [finProd_succ_split s] at hsc
                change SameSqClass target (MyField.mul (finProd (phi s)) (s top)) at hsc
                rw [hs_top] at hsc
                rcases hsc with ⟨t, htnz', ht⟩
                refine ⟨t, htnz', ?_⟩
                have ht2 := congrArg (fun z => MyField.mul z (MyField.inv ν)) ht
                rw [MyField.mul_assoc (finProd (phi s)) ν (MyField.inv ν),
                    MyField.mul_comm ν (MyField.inv ν), inv_mul_cancel_f hν_nz, mul_one_f] at ht2
                rw [ht2]
                dsimp [tDiv, fDiv]
                rw [MyField.mul_assoc (MyField.mul t t) target (MyField.inv ν)]
              · rintro s ⟨hs, ⟨t, htnz', ht⟩⟩
                refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
                · by_cases hi : i.val < k + 1
                  · dsimp [psi]; rw [dif_true_f hi]; exact hs ⟨i.val, hi⟩
                  · dsimp [psi]; rw [dif_false_f hi]; exact Or.inr rfl
                · rw [finProd_succ_split (psi s)]
                  have hinit : (fun q : Fin (k + 1) => psi s ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) = s := by
                    funext q; dsimp [psi]; rw [if_true_f q.isLt]
                  have htop : psi s top = ν := by
                    dsimp [psi, top]; exact dif_false_f (Nat.lt_irrefl (k + 1))
                  rw [hinit, htop]
                  refine ⟨t, htnz', ?_⟩
                  rw [ht]
                  dsimp [tDiv, fDiv]
                  rw [MyField.mul_assoc (MyField.mul t t) (MyField.mul target (MyField.inv ν)) ν,
                      MyField.mul_assoc target (MyField.inv ν) ν, inv_mul_cancel_f hν_nz, mul_one_f]
                · have htop : psi s top = ν := by
                    dsimp [psi, top]; exact dif_false_f (Nat.lt_irrefl (k + 1))
                  dsimp [f]; rw [if_false_f (by rw [htop]; exact h1_nu.symm)]
              · rintro s ⟨⟨hs, _⟩, hfs⟩
                have hs_top : s top = ν := by
                  have hne1 : s top ≠ MyField.one := by
                    intro h1; dsimp [f] at hfs; rw [if_true_f h1] at hfs
                    have hv := congrArg Fin.val hfs; simp at hv
                  rcases hs top with h | h
                  · exact False.elim (hne1 h)
                  · exact h
                funext i
                dsimp [psi, phi]
                by_cases hi : i.val < k + 1
                · rw [if_true_f hi]
                · rw [if_false_f hi]
                  have hitop : i = top := Fin.ext (by dsimp [top]; omega)
                  rw [hitop, hs_top]
              · rintro s _
                funext q; dsimp [phi, psi]; rw [if_true_f q.isLt]
          change LS.length = Nat.pow 2 k * 2
          rw [hcard, Nat.mul_comm]

def IsSelfOrthoFrame {d : Nat} (a : Fin d → K) (F : Fin d → Vec K d) : Prop :=
  (∀ p : Fin d, diagForm a (F p) (F p) = a p) ∧
  (∀ p q : Fin d, p ≠ q → diagForm a (F p) (F q) = MyField.zero)

def IsNormFrame {d : Nat} (ν : K) (a : Fin d → K) (F : Fin d → Vec K d) : Prop :=
  (∀ p : Fin d, diagForm a (F p) (F p) = MyField.one ∨ diagForm a (F p) (F p) = ν) ∧
  (∀ p q : Fin d, p ≠ q → diagForm a (F p) (F q) = MyField.zero)

theorem finiteField_odd_fiber_diag (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    {d : Nat} (hd : 0 < d) (a : Fin d → K) (ha : ∀ i, a i ≠ MyField.zero)
    {ν : K} (hν_nz : ν ≠ MyField.zero)
    {s : Fin d → K} (hs_val : ∀ p, s p = MyField.one ∨ s p = ν) (hsc : SameSqClass (finProd a) (finProd s))
    {orthList LF : List (Fin d → Vec K d)}
    (hOrth : IsFiniteSet (IsSelfOrthoFrame a) orthList)
    (hLF : IsFiniteSet (fun H => IsNormFrame ν a H ∧ ∀ p, diagForm a (H p) (H p) = s p) LF) :
    LF.length = orthList.length := by
  classical
  have hs_nz : ∀ p : Fin d, s p ≠ MyField.zero := by
    intro p
    rcases hs_val p with h | h <;> rw [h]
    · exact MyField.zero_ne_one.symm
    · exact hν_nz
  rcases isometry_exists_of_same_disc finF htwo d hd a s ha hs_nz hsc with ⟨M, hM_diag, hM_off⟩
  rcases orthoFrame_expand hs_nz hM_diag hM_off with ⟨hexp, hcoord_M, hcoord_isom⟩
  dsimp only at hexp hcoord_M hcoord_isom
  let coord : Vec K d → Vec K d := fun u r => fDiv (diagForm a u (M r)) (s r)
  let N : Fin d → Vec K d := fun k p => coord (stdBasis K d k) p
  have hNM : ∀ k r : Fin d, finSum (fun p => MyField.mul (N k p) (M p r)) = stdBasis K d k r :=
    fun k r => (hexp (stdBasis K d k) r).symm
  have hMN : ∀ p q : Fin d, finSum (fun k => MyField.mul (M p k) (N k q)) = stdBasis K d p q := by
    intro p q
    have hcpq := congrFun (hcoord_M p) q
    change fDiv (diagForm a (M p) (M q)) (s q) = stdBasis K d p q at hcpq
    rw [← hcpq]
    unfold diagForm fDiv
    rw [← finSum_smul_right]
    apply finSum_congr; intro k
    dsimp [N, coord, fDiv]
    rw [diagForm_stdBasis_left,
        ← MyField.mul_assoc (M p k) (MyField.mul (a k) (M q k)) (MyField.inv (s q)),
        ← MyField.mul_assoc (M p k) (a k) (M q k),
        MyField.mul_comm (M p k) (a k),
        MyField.mul_assoc (a k) (M p k) (M q k)]
  let psi : (Fin d → Vec K d) → (Fin d → Vec K d) := fun G p i =>
    finSum (fun r => MyField.mul (M p r) (G r i))
  let phi : (Fin d → Vec K d) → (Fin d → Vec K d) := fun H r i =>
    finSum (fun p => MyField.mul (N r p) (H p i))
  apply finiteSet_bijection hLF hOrth phi psi
  · rintro H ⟨hH, hHs⟩
    refine ⟨fun r => ?_, fun r t hrt => ?_⟩
    · change diagForm a _ _ = a r
      rw [diagForm_comp (fun p => hHs p) hH.2 (N r) (N r)]
      dsimp [N]
      rw [hcoord_isom, diagForm_stdBasis_left]
      unfold stdBasis; rw [if_true_f rfl, mul_one_f]
    · change diagForm a _ _ = MyField.zero
      rw [diagForm_comp (fun p => hHs p) hH.2 (N r) (N t)]
      dsimp [N]
      rw [hcoord_isom, diagForm_stdBasis_left]
      unfold stdBasis; rw [if_false_f hrt.symm, mul_zero_f]
  · rintro G ⟨hG_diag, hG_off⟩
    have hpsi_diag : ∀ p : Fin d, diagForm a (psi G p) (psi G p) = s p := by
      intro p
      change diagForm a _ _ = s p
      rw [diagForm_comp hG_diag hG_off (M p) (M p), hM_diag p]
    refine ⟨⟨fun p => ?_, fun p q hpq => ?_⟩, hpsi_diag⟩
    · rw [hpsi_diag p]; exact hs_val p
    · change diagForm a _ _ = MyField.zero
      rw [diagForm_comp hG_diag hG_off (M p) (M q), hM_off p q hpq]
  · rintro H _
    funext p i
    dsimp [psi, phi]
    have hsw : finSum (fun r => MyField.mul (M p r) (finSum (fun q => MyField.mul (N r q) (H q i)))) =
        finSum (fun q => MyField.mul (finSum (fun r => MyField.mul (M p r) (N r q))) (H q i)) := by
      calc
        finSum (fun r => MyField.mul (M p r) (finSum (fun q => MyField.mul (N r q) (H q i))))
            = finSum (fun r => finSum (fun q => MyField.mul (M p r) (MyField.mul (N r q) (H q i)))) := by
                apply finSum_congr; intro r; exact (finSum_smul_left _ _).symm
        _ = finSum (fun q => finSum (fun r => MyField.mul (MyField.mul (M p r) (N r q)) (H q i))) := by
                rw [finSum_comm]
                apply finSum_congr; intro q; apply finSum_congr; intro r
                rw [MyField.mul_assoc]
        _ = finSum (fun q => MyField.mul (finSum (fun r => MyField.mul (M p r) (N r q))) (H q i)) := by
                apply finSum_congr; intro q; exact finSum_smul_right _ _
    rw [hsw, finSum_eq_single p]
    · rw [hMN p p]; unfold stdBasis; rw [if_true_f rfl, MyField.one_mul]
    · intro q hqp; rw [hMN p q]; unfold stdBasis; rw [if_false_f hqp.symm, zero_mul_f]
  · rintro G _
    funext r i
    dsimp [phi, psi]
    have hsw : finSum (fun p => MyField.mul (N r p) (finSum (fun t => MyField.mul (M p t) (G t i)))) =
        finSum (fun t => MyField.mul (finSum (fun p => MyField.mul (N r p) (M p t))) (G t i)) := by
      calc
        finSum (fun p => MyField.mul (N r p) (finSum (fun t => MyField.mul (M p t) (G t i))))
            = finSum (fun p => finSum (fun t => MyField.mul (N r p) (MyField.mul (M p t) (G t i)))) := by
                apply finSum_congr; intro p; exact (finSum_smul_left _ _).symm
        _ = finSum (fun t => finSum (fun p => MyField.mul (MyField.mul (N r p) (M p t)) (G t i))) := by
                rw [finSum_comm]
                apply finSum_congr; intro t; apply finSum_congr; intro p
                rw [MyField.mul_assoc]
        _ = finSum (fun t => MyField.mul (finSum (fun p => MyField.mul (N r p) (M p t))) (G t i)) := by
                apply finSum_congr; intro t; exact finSum_smul_right _ _
    rw [hsw, finSum_eq_single r]
    · rw [hNM r r]; unfold stdBasis; rw [if_true_f rfl, MyField.one_mul]
    · intro t htr; rw [hNM r t]; unfold stdBasis; rw [if_false_f htr.symm, zero_mul_f]

theorem neg_one_ne_zero_f : (MyField.neg MyField.one : K) ≠ MyField.zero := by
  intro hn
  have h1 : (MyField.one : K) = MyField.zero := by
    rw [← neg_neg_f (MyField.one : K), hn, neg_zero_f]
  exact (MyField.zero_ne_one : (MyField.zero : K) ≠ MyField.one) h1.symm

theorem finiteField_odd_fiber_equiv (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    {d : Nat} (a : Fin d → K)
    {ν : K} (hν_nz : ν ≠ MyField.zero) (hν_nsq : ∀ x : K, MyField.mul x x ≠ ν)
    {U : Fin d → Vec K d} (hU : IsNormFrame ν a U)
    {LF : List (Fin d → Vec K d)}
    (hLF : IsFiniteSet (fun F => IsNormFrame ν a F ∧ BasisEquiv F U) LF) :
    LF.length = fact d * Nat.pow 2 d := by
  classical
  rcases allFin_exists d with ⟨LD, hLD_nd, hLD_all⟩
  rcases finType_allFinFun LD hLD_nd hLD_all d with ⟨LP_all, hLP_all_nd, hLP_all_mem⟩
  rcases exists_finiteSet_of_all LP_all hLP_all_nd hLP_all_mem (IsPerm d) with ⟨LPd, hLPd⟩
  have hLPd_len : LPd.length = fact d := perm_card_eq_fact d LPd hLPd
  rcases signList_exists_and_card finF htwo d with ⟨LSd, hLSd, hLSd_len⟩
  let pairs := LPd.flatMap (fun σ => LSd.map (fun ε => (σ, ε)))
  have hpairs_nd : pairs.Nodup :=
    nodup_flatMap_pair LPd LSd (fun σ ε => (σ, ε))
      (fun _ _ _ _ _ _ _ _ heq => ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩) hLPd.1 hLSd.1
  have hpairs_fs : IsFiniteSet (fun p : (Fin d → Fin d) × (Fin d → K) => IsPerm d p.1 ∧ IsSignVec d p.2) pairs := by
    refine ⟨hpairs_nd, fun p => ?_⟩
    constructor
    · intro hm
      rcases List.mem_flatMap.mp hm with ⟨σ, hσ, hm'⟩
      rcases List.mem_map.mp hm' with ⟨ε, hε, rfl⟩
      exact ⟨(hLPd.2 σ).mp hσ, (hLSd.2 ε).mp hε⟩
    · rintro ⟨hσ, hε⟩
      exact List.mem_flatMap.mpr ⟨p.1, (hLPd.2 p.1).mpr hσ, List.mem_map.mpr ⟨p.2, (hLSd.2 p.2).mpr hε, rfl⟩⟩
  have hpairs_len : pairs.length = fact d * Nat.pow 2 d := by
    clear hLF
    rw [← hLPd_len, ← hLSd_len]
    have hflat_len : ∀ (L1 : List (Fin d → Fin d)),
        (L1.flatMap (fun σ => LSd.map (fun ε => (σ, ε)))).length = L1.length * LSd.length := by
      intro L1
      induction L1 with
      | nil => simp
      | cons _ t ih => simp [List.flatMap_cons, List.length_append, List.length_map, ih]; rw [Nat.add_comm, Nat.succ_mul]
    exact hflat_len LPd
  rw [← hpairs_len]
  have hU_nz : ∀ q : Fin d, diagForm a (U q) (U q) ≠ MyField.zero := by
    intro q
    rcases hU.1 q with h | h <;> rw [h]
    · exact MyField.zero_ne_one.symm
    · exact hν_nz
  have hU_sign_inj : ∀ q1 q2 : Fin d, ∀ c1 c2 : K, c1 ≠ MyField.zero → c2 ≠ MyField.zero →
      vSmul c1 (U q1) = vSmul c2 (U q2) → q1 = q2 := by
    intro q1 q2 c1 c2 _ hc2 heq
    exact Classical.byContradiction fun hne => by
      have hdot := congrArg (fun v => diagForm a v (U q2)) heq
      rw [diagForm_smul_left, diagForm_smul_left, hU.2 q1 q2 hne, mul_zero_f] at hdot
      exact mul_ne_zero_f hc2 (hU_nz q2) hdot.symm
  have hU_neg_ne : ∀ q : Fin d, U q ≠ vSmul (MyField.neg MyField.one) (U q) := by
    intro q heq
    have hdot := congrArg (fun v => diagForm a v (U q)) heq
    rw [diagForm_smul_left, neg_mul_f, MyField.one_mul] at hdot
    exact htwo ((eq_neg_self_iff_two_eq_zero _ (hU_nz q)).mp hdot)
  have heq_perm_sign : ∀ F : Fin d → Vec K d, IsNormFrame ν a F → BasisEquiv F U →
      ∃ (σ : Fin d → Fin d) (ε : Fin d → K), IsPerm d σ ∧ IsSignVec d ε ∧
        ∀ p : Fin d, F p = vSmul (ε p) (U (σ p)) := by
    intro F hF ⟨σ, σInv, c, hL, hR, hc_nz, hUeq⟩
    have hc_sq : ∀ p : Fin d, MyField.mul (c p) (c p) = MyField.one := by
      intro p
      have hdp : diagForm a (U p) (U p) =
          MyField.mul (MyField.mul (c p) (c p)) (diagForm a (F (σ p)) (F (σ p))) := by
        rw [hUeq p, diagForm_smul_left, diagForm_smul_right, MyField.mul_assoc]
      have hsame : SameSqClass (diagForm a (F (σ p)) (F (σ p))) (diagForm a (U p) (U p)) :=
        ⟨c p, hc_nz p, hdp⟩
      rcases hU.1 p with hUp | hUp <;> rcases hF.1 (σ p) with hFp | hFp
      · rw [hUp, hFp, mul_one_f] at hdp; exact hdp.symm
      · rw [hUp, hFp] at hsame
        rcases hsame with ⟨t, htnz', ht⟩
        have hsq_inv : MyField.mul ν (MyField.mul t t) = MyField.one := by
          rw [MyField.mul_comm ν _]; exact ht.symm
        rcases finiteField_odd_sq_class finF htwo hν_nz hν_nsq MyField.one MyField.zero_ne_one.symm with
          ⟨_, hno⟩ | ⟨hno, _⟩
        · exact False.elim (hno ⟨t, htnz', hsq_inv⟩)
        · exact False.elim (hno ⟨MyField.one, MyField.zero_ne_one.symm, mul_one_f _⟩)
      · rw [hUp, hFp, mul_one_f] at hdp
        exact False.elim (hν_nsq (c p) hdp.symm)
      · rw [hUp, hFp] at hdp
        have hmult := congrArg (fun z => MyField.mul z (MyField.inv ν)) hdp
        rw [MyField.mul_assoc (MyField.mul (c p) (c p)) ν (MyField.inv ν),
            MyField.mul_comm ν (MyField.inv ν), inv_mul_cancel_f hν_nz, mul_one_f] at hmult
        exact hmult.symm
    have hcsign : ∀ p : Fin d, c p = MyField.one ∨ c p = MyField.neg MyField.one := by
      intro p
      exact (sq_eq_sq_iff_f (c p) MyField.one).mp ((hc_sq p).trans (mul_one_f _).symm)
    refine ⟨σInv, fun q => c (σInv q),
      ⟨fun q1 q2 heq => by have := congrArg σ heq; rw [hR q1, hR q2] at this; exact this,
       fun p => ⟨σ p, hL p⟩⟩,
      fun q => hcsign (σInv q),
      fun q => ?_⟩
    have hq := hUeq (σInv q)
    rw [hR q] at hq
    dsimp only
    rcases hcsign (σInv q) with h | h
    · rw [h, vSmul_one] at hq
      rw [h, vSmul_one]
      exact hq.symm
    · rw [h] at hq
      rw [h]
      have hneg := congrArg (fun v => vSmul (MyField.neg MyField.one) v) hq
      rw [vSmul_smul, neg_mul_f, MyField.one_mul, neg_neg_f, vSmul_one] at hneg
      exact hneg.symm
  let phi : (Fin d → Vec K d) → (Fin d → Fin d) × (Fin d → K) := fun F =>
    (fun p => if h : ∃ q : Fin d, F p = U q ∨ F p = vSmul (MyField.neg MyField.one) (U q) then
        Classical.choose h else p,
     fun p => if h : ∃ q : Fin d, F p = U q then MyField.one else MyField.neg MyField.one)
  let psi : (Fin d → Fin d) × (Fin d → K) → (Fin d → Vec K d) := fun x p =>
    vSmul (x.2 p) (U (x.1 p))
  apply finiteSet_bijection hLF hpairs_fs phi psi
  · rintro F ⟨hFnorm, hFE⟩
    rcases heq_perm_sign F hFnorm hFE with ⟨σ, ε, ⟨hinj, hsurj⟩, hεsign, hFseq⟩
    have hphi1 : ∀ p : Fin d, (phi F).1 p = σ p := by
      intro p
      dsimp [phi]
      have hex : ∃ q : Fin d, F p = U q ∨ F p = vSmul (MyField.neg MyField.one) (U q) := by
        refine ⟨σ p, ?_⟩
        rcases hεsign p with h | h
        · left; rw [hFseq p, h, vSmul_one]
        · right; rw [hFseq p, h]
      rw [dif_true_f hex]
      have hspec := Classical.choose_spec hex
      have hεnz : ε p ≠ MyField.zero := by
        rcases hεsign p with h | h <;> rw [h]
        · exact MyField.zero_ne_one.symm
        · exact (neg_one_ne_zero_f (K := K))
      rcases hspec with h | h
      · have h_eq := (hFseq p).symm.trans h
        have h' : vSmul MyField.one (U (Classical.choose hex)) = vSmul (ε p) (U (σ p)) := by
          rw [vSmul_one]; exact h_eq.symm
        exact hU_sign_inj _ _ MyField.one (ε p) MyField.zero_ne_one.symm hεnz h'
      · have h_eq := (hFseq p).symm.trans h
        have hneg_nz : (MyField.neg MyField.one : K) ≠ MyField.zero :=
          (neg_one_ne_zero_f (K := K))
        exact hU_sign_inj _ _ (MyField.neg MyField.one) (ε p) hneg_nz hεnz h_eq.symm
    have hphi2 : ∀ p : Fin d, (phi F).2 p = ε p := by
      intro p
      dsimp [phi]
      rcases hεsign p with h | h
      · have hex : ∃ q : Fin d, F p = U q := ⟨σ p, by rw [hFseq p, h, vSmul_one]⟩
        rw [if_true_f hex, h]
      · have hnex : ¬ ∃ q : Fin d, F p = U q := by
          rintro ⟨q, hq⟩
          rw [hFseq p, h] at hq
          have hqeq : σ p = q := by
            have hneg_nz : (MyField.neg MyField.one : K) ≠ MyField.zero :=
              (neg_one_ne_zero_f (K := K))
            have hq' : vSmul (MyField.neg MyField.one) (U (σ p)) = vSmul MyField.one (U q) := by
              rw [vSmul_one]; exact hq
            exact hU_sign_inj _ _ _ _ hneg_nz MyField.zero_ne_one.symm hq'
          subst hqeq
          exact hU_neg_ne (σ p) hq.symm
        rw [if_false_f hnex, h]
    refine ⟨⟨fun p1 p2 heq => ?_, fun q0 => ?_⟩, fun p => ?_⟩
    · rw [hphi1 p1, hphi1 p2] at heq; exact hinj p1 p2 heq
    · rcases hsurj q0 with ⟨p, hp⟩; exact ⟨p, (hphi1 p).trans hp⟩
    · rw [hphi2 p]; exact hεsign p
  · rintro ⟨σ, ε⟩ ⟨⟨hinj, hsurj⟩, hεsign⟩
    dsimp only at hinj hsurj hεsign
    have hεnz : ∀ p : Fin d, ε p ≠ MyField.zero := by
      intro p; rcases hεsign p with h | h <;> rw [h]
      · exact MyField.zero_ne_one.symm
      · exact (neg_one_ne_zero_f (K := K))
    have hεsq : ∀ p : Fin d, MyField.mul (ε p) (ε p) = MyField.one := by
      intro p; rcases hεsign p with h | h <;> rw [h]
      · exact mul_one_f _
      · rw [neg_mul_f, mul_neg_f, neg_neg_f, mul_one_f]
    refine ⟨⟨fun p => ?_, fun p q hpq => ?_⟩, ?_⟩
    · dsimp [psi]
      rw [diagForm_smul_left, diagForm_smul_right,
          ← MyField.mul_assoc (ε p) (ε p) _, hεsq p, MyField.one_mul]
      exact hU.1 (σ p)
    · dsimp [psi]
      rw [diagForm_smul_left, diagForm_smul_right, hU.2 (σ p) (σ q) (fun h => hpq (hinj p q h)),
          mul_zero_f, mul_zero_f]
    · let σInv : Fin d → Fin d := fun q => Classical.choose (hsurj q)
      have hR : ∀ q, σ (σInv q) = q := fun q => Classical.choose_spec (hsurj q)
      have hL : ∀ p, σInv (σ p) = p := fun p => hinj _ _ (hR (σ p))
      refine ⟨σInv, σ, fun q => ε (σInv q), hR, hL, fun q => hεnz (σInv q), fun q => ?_⟩
      dsimp [psi]
      rw [vSmul_smul, hεsq (σInv q), vSmul_one, hR q]
  · rintro F ⟨hFnorm, hFE⟩
    rcases heq_perm_sign F hFnorm hFE with ⟨σ, ε, _, hεsign, hFseq⟩
    funext p
    dsimp [psi, phi]
    have h1 : (if h : ∃ q : Fin d, F p = U q ∨ F p = vSmul (MyField.neg MyField.one) (U q) then
        Classical.choose h else p) = σ p := by
      have hex : ∃ q : Fin d, F p = U q ∨ F p = vSmul (MyField.neg MyField.one) (U q) := by
        refine ⟨σ p, ?_⟩
        rcases hεsign p with h | h
        · left; rw [hFseq p, h, vSmul_one]
        · right; rw [hFseq p, h]
      rw [dif_true_f hex]
      have hspec := Classical.choose_spec hex
      have hεnz : ε p ≠ MyField.zero := by
        rcases hεsign p with h | h <;> rw [h]
        · exact MyField.zero_ne_one.symm
        · exact (neg_one_ne_zero_f (K := K))
      rcases hspec with h | h
      · have h_eq := (hFseq p).symm.trans h
        exact hU_sign_inj _ _ MyField.one (ε p) MyField.zero_ne_one.symm hεnz (by rw [vSmul_one]; exact h_eq.symm)
      · have h_eq := (hFseq p).symm.trans h
        exact hU_sign_inj _ _ (MyField.neg MyField.one) (ε p)
          ((neg_one_ne_zero_f (K := K))) hεnz h_eq.symm
    have h2 : (if ∃ q : Fin d, F p = U q then MyField.one else MyField.neg MyField.one) = ε p := by
      rcases hεsign p with h | h
      · have hex : ∃ q : Fin d, F p = U q := ⟨σ p, by rw [hFseq p, h, vSmul_one]⟩
        rw [if_true_f hex, h]
      · have hnex : ¬ ∃ q : Fin d, F p = U q := by
          rintro ⟨q, hq⟩
          rw [hFseq p, h] at hq
          have hqeq : σ p = q := hU_sign_inj _ _ (MyField.neg MyField.one) MyField.one
            ((neg_one_ne_zero_f (K := K)))
            MyField.zero_ne_one.symm (by rw [vSmul_one]; exact hq)
          subst hqeq
          exact hU_neg_ne (σ p) hq.symm
        rw [if_false_f hnex, h]
    rw [h1, h2, hFseq p]
  · rintro ⟨σ, ε⟩ ⟨_, hεsign⟩
    dsimp only at hεsign
    have hεnz : ∀ p : Fin d, ε p ≠ MyField.zero := by
      intro p; rcases hεsign p with h | h <;> rw [h]
      · exact MyField.zero_ne_one.symm
      · exact (neg_one_ne_zero_f (K := K))
    apply Prod.ext
    · funext p
      dsimp [phi, psi]
      have hex : ∃ q : Fin d, vSmul (ε p) (U (σ p)) = U q ∨
          vSmul (ε p) (U (σ p)) = vSmul (MyField.neg MyField.one) (U q) := by
        refine ⟨σ p, ?_⟩
        rcases hεsign p with h | h
        · left; rw [h, vSmul_one]
        · right; rw [h]
      rw [dif_true_f hex]
      rcases Classical.choose_spec hex with h | h
      · exact hU_sign_inj _ _ MyField.one (ε p) MyField.zero_ne_one.symm (hεnz p) (by rw [vSmul_one]; exact h.symm)
      · exact hU_sign_inj _ _ (MyField.neg MyField.one) (ε p)
          ((neg_one_ne_zero_f (K := K))) (hεnz p) h.symm
    · funext p
      dsimp [phi, psi]
      rcases hεsign p with h | h
      · have hex : ∃ q : Fin d, vSmul (ε p) (U (σ p)) = U q := ⟨σ p, by rw [h, vSmul_one]⟩
        rw [if_true_f hex, h]
      · have hnex : ¬ ∃ q : Fin d, vSmul (ε p) (U (σ p)) = U q := by
          rintro ⟨q, hq⟩
          rw [h] at hq
          have hqeq : σ p = q := hU_sign_inj _ _ (MyField.neg MyField.one) MyField.one
            ((neg_one_ne_zero_f (K := K)))
            MyField.zero_ne_one.symm (by rw [vSmul_one]; exact hq)
          subst hqeq
          exact hU_neg_ne (σ p) hq.symm
        rw [if_false_f hnex, h]

theorem finiteField_odd_OB_count (finF : IsFiniteField K) (htwo : fTwo K ≠ MyField.zero)
    {d : Nat} (hd : 0 < d) (a : Fin d → K) (ha : ∀ i, a i ≠ MyField.zero)
    {orthList obList : List (Fin d → Vec K d)}
    (hOrth : IsFiniteSet (IsSelfOrthoFrame a) orthList)
    (hOB : IsTransversal BasisEquiv (IsOrthoFrame a) obList) :
    2 * fact d * obList.length = orthList.length := by
  classical
  rcases finiteField_odd_sqList finF htwo with ⟨_, _, _, _, _, ν, hν_nz, hν_nsq⟩
  have h1_nu : (MyField.one : K) ≠ ν := fun h => hν_nsq MyField.one (by rw [mul_one_f]; exact h)
  rcases exists_allFrames finF d with ⟨Lframes, hLfr_nd, hLfr_mem⟩
  rcases exists_finiteSet_of_all Lframes hLfr_nd hLfr_mem (IsNormFrame ν a) with ⟨normList, hNorm⟩
  -- Double count 1: partition by Gram diagonal tuple
  rcases normTupleVal_exists_and_card finF htwo hν_nz hν_nsq d hd (finProd a) (finProd_ne_zero a ha) with
    ⟨LS, hLS, hLS_len⟩
  let canonFrame : (Fin d → K) → (Fin d → Vec K d) := fun s =>
    if h : (∀ i, s i ≠ MyField.zero) ∧ SameSqClass (finProd a) (finProd s) then
      Classical.choose (isometry_exists_of_same_disc finF htwo d hd a s ha h.1 h.2)
    else fun _ _ => MyField.zero
  have hcanon_prop : ∀ s ∈ LS,
      IsNormFrame ν a (canonFrame s) ∧ ∀ p : Fin d, diagForm a (canonFrame s p) (canonFrame s p) = s p := by
    intro s hsL
    have hs := (hLS.2 s).mp hsL
    have hsnz : ∀ i, s i ≠ MyField.zero := by
      intro i; rcases hs.1 i with h | h <;> rw [h]
      · exact MyField.zero_ne_one.symm
      · exact hν_nz
    have hcond : (∀ i, s i ≠ MyField.zero) ∧ SameSqClass (finProd a) (finProd s) := ⟨hsnz, hs.2⟩
    have hspec := Classical.choose_spec (isometry_exists_of_same_disc finF htwo d hd a s ha hsnz hs.2)
    have hcf : canonFrame s = Classical.choose (isometry_exists_of_same_disc finF htwo d hd a s ha hsnz hs.2) := by
      dsimp [canonFrame]; rw [dif_true_f hcond]
    rw [hcf]
    refine ⟨⟨fun p => ?_, hspec.2⟩, hspec.1⟩
    rw [hspec.1 p]; exact hs.1 p
  let canonList := LS.map canonFrame
  have hcanon_inj : ∀ s1 s2, s1 ∈ LS → s2 ∈ LS → canonFrame s1 = canonFrame s2 → s1 = s2 := by
    intro s1 s2 h1 h2 heq
    funext p
    rw [← (hcanon_prop s1 h1).2 p, ← (hcanon_prop s2 h2).2 p, heq]
  have hcanon_nd : canonList.Nodup :=
    nodup_map_on (fun s => s ∈ LS) canonFrame hcanon_inj LS hLS.1 (fun _ h => h)
  have hcanon_len : canonList.length = Nat.pow 2 (d - 1) := by
    rw [List.length_map, hLS_len]
  let SameDiag : (Fin d → Vec K d) → (Fin d → Vec K d) → Prop :=
    fun F G => ∀ p : Fin d, diagForm a (F p) (F p) = diagForm a (G p) (G p)
  have hcanon_trans : IsTransversal SameDiag (IsNormFrame ν a) canonList := by
    refine ⟨hcanon_nd, ?_, ?_, ?_⟩
    · intro M hM
      rcases List.mem_map.mp hM with ⟨s, hs, rfl⟩
      exact (hcanon_prop s hs).1
    · intro H hH
      let sH : Fin d → K := fun p => diagForm a (H p) (H p)
      have hsH_nz : ∀ i, sH i ≠ MyField.zero := by
        intro i; dsimp [sH]; rcases hH.1 i with h | h <;> rw [h]
        · exact MyField.zero_ne_one.symm
        · exact hν_nz
      have hsH_sc : SameSqClass (finProd a) (finProd sH) :=
        same_disc_of_isometry finF htwo d hd a sH H ha hsH_nz (fun _ => rfl) hH.2
      have hsH_mem : sH ∈ LS := (hLS.2 sH).mpr ⟨hH.1, hsH_sc⟩
      refine ⟨canonFrame sH, List.mem_map.mpr ⟨sH, hsH_mem, rfl⟩, fun p => ?_⟩
      exact ((hcanon_prop sH hsH_mem).2 p).symm
    · intro M1 hM1 M2 hM2 hsd
      rcases List.mem_map.mp hM1 with ⟨s1, hs1, rfl⟩
      rcases List.mem_map.mp hM2 with ⟨s2, hs2, rfl⟩
      have heqs : s1 = s2 := funext fun p => by
        rw [← (hcanon_prop s1 hs1).2 p, ← (hcanon_prop s2 hs2).2 p, hsd p]
      rw [heqs]
  have hcount1 : normList.length = orthList.length * canonList.length := by
    apply card_eq_mul_transversal (R := SameDiag) (fun _ _ => rfl) (fun _ _ h p => (h p).symm)
      (fun _ _ _ h1 h2 p => (h1 p).trans (h2 p)) hNorm hcanon_trans orthList.length
    intro M hM LF hLF
    rcases List.mem_map.mp hM with ⟨s, hs, rfl⟩
    have hs_nt := (hLS.2 s).mp hs
    apply finiteField_odd_fiber_diag finF htwo hd a ha hν_nz hs_nt.1 hs_nt.2 hOrth
    refine ⟨hLF.1, fun H => ?_⟩
    rw [hLF.2 H]
    constructor
    · rintro ⟨hH, hsd⟩
      exact ⟨hH, fun p => (hsd p).trans ((hcanon_prop s hs).2 p)⟩
    · rintro ⟨hH, hsd⟩
      exact ⟨hH, fun p => (hsd p).trans ((hcanon_prop s hs).2 p).symm⟩
  rw [hcanon_len] at hcount1
  -- Double count 2: partition by BasisEquiv
  let scaleOneOrNu : K → K := fun dp =>
    if h : ∃ x : K, x ≠ MyField.zero ∧ (MyField.mul x x = dp ∨ MyField.mul ν (MyField.mul x x) = dp) then
      MyField.inv (Classical.choose h)
    else MyField.one
  let normOddFrame : (Fin d → Vec K d) → (Fin d → Vec K d) := fun G p =>
    vSmul (scaleOneOrNu (diagForm a (G p) (G p))) (G p)
  have hnormOdd_prop : ∀ G : Fin d → Vec K d, IsOrthoFrame a G →
      IsNormFrame ν a (normOddFrame G) ∧ BasisEquiv G (normOddFrame G) := by
    intro G hG
    have hex : ∀ p : Fin d, ∃ x : K, x ≠ MyField.zero ∧
        (MyField.mul x x = diagForm a (G p) (G p) ∨
         MyField.mul ν (MyField.mul x x) = diagForm a (G p) (G p)) := by
      intro p
      rcases finiteField_odd_sq_class finF htwo hν_nz hν_nsq (diagForm a (G p) (G p)) (hG.1 p) with
        ⟨⟨x, hx, hxq⟩, _⟩ | ⟨_, ⟨x, hx, hxq⟩⟩
      · exact ⟨x, hx, Or.inl hxq⟩
      · exact ⟨x, hx, Or.inr hxq⟩
    have hsc_nz : ∀ p : Fin d, scaleOneOrNu (diagForm a (G p) (G p)) ≠ MyField.zero := by
      intro p
      dsimp [scaleOneOrNu]; rw [dif_true_f (hex p)]
      exact inv_ne_zero_f (Classical.choose_spec (hex p)).1
    refine ⟨⟨fun p => ?_, fun p q hpq => ?_⟩,
        ⟨id, id, fun p => scaleOneOrNu (diagForm a (G p) (G p)),
         fun _ => rfl, fun _ => rfl, hsc_nz, fun _ => rfl⟩⟩
    · dsimp [normOddFrame, scaleOneOrNu]
      rw [dif_true_f (hex p), diagForm_smul_left, diagForm_smul_right]
      have hxspec := Classical.choose_spec (hex p)
      let x := Classical.choose (hex p)
      change MyField.mul (MyField.inv x) (MyField.mul (MyField.inv x) (diagForm a (G p) (G p))) = MyField.one ∨
             MyField.mul (MyField.inv x) (MyField.mul (MyField.inv x) (diagForm a (G p) (G p))) = ν
      rcases hxspec.2 with hxq | hxq
      · left
        rw [← hxq, ← MyField.mul_assoc (MyField.inv x) x x, inv_mul_cancel_f hxspec.1,
            MyField.one_mul, inv_mul_cancel_f hxspec.1]
      · right
        rw [← hxq, MyField.mul_comm ν (MyField.mul x x),
            ← MyField.mul_assoc (MyField.inv x) (MyField.mul x x) ν,
            ← MyField.mul_assoc (MyField.inv x) x x, inv_mul_cancel_f hxspec.1, MyField.one_mul,
            ← MyField.mul_assoc (MyField.inv x) x ν, inv_mul_cancel_f hxspec.1, MyField.one_mul]
    · dsimp [normOddFrame]
      rw [diagForm_smul_left, diagForm_smul_right, hG.2 p q hpq, mul_zero_f, mul_zero_f]
  let obNorm := obList.map normOddFrame
  have hob_norm_len : obNorm.length = obList.length := List.length_map _
  have hob_norm_inj : ∀ G1 G2, G1 ∈ obList → G2 ∈ obList → normOddFrame G1 = normOddFrame G2 → G1 = G2 := by
    intro G1 G2 hG1 hG2 heq
    have h1 := (hnormOdd_prop G1 (hOB.2.1 G1 hG1)).2
    have h2 := (hnormOdd_prop G2 (hOB.2.1 G2 hG2)).2
    rw [heq] at h1
    exact hOB.2.2.2 G1 hG1 G2 hG2 (basisEquiv_trans h1 (basisEquiv_symm h2))
  have hob_norm_trans : IsTransversal BasisEquiv (IsNormFrame ν a) obNorm := by
    refine ⟨nodup_map_on (fun G => G ∈ obList) normOddFrame hob_norm_inj obList hOB.1 (fun _ h => h), ?_, ?_, ?_⟩
    · intro U hU
      rcases List.mem_map.mp hU with ⟨G, hG, rfl⟩
      exact (hnormOdd_prop G (hOB.2.1 G hG)).1
    · intro F hF
      have hF_orth : IsOrthoFrame a F := ⟨fun p => by
        rcases hF.1 p with h | h <;> rw [h]
        · exact MyField.zero_ne_one.symm
        · exact hν_nz, hF.2⟩
      rcases hOB.2.2.1 F hF_orth with ⟨G, hG, hFG⟩
      exact ⟨normOddFrame G, List.mem_map.mpr ⟨G, hG, rfl⟩,
        basisEquiv_trans hFG (hnormOdd_prop G (hOB.2.1 G hG)).2⟩
    · intro U1 hU1 U2 hU2 hU12
      rcases List.mem_map.mp hU1 with ⟨G1, hG1, rfl⟩
      rcases List.mem_map.mp hU2 with ⟨G2, hG2, rfl⟩
      have h1 := (hnormOdd_prop G1 (hOB.2.1 G1 hG1)).2
      have h2 := (hnormOdd_prop G2 (hOB.2.1 G2 hG2)).2
      rw [hOB.2.2.2 G1 hG1 G2 hG2 (basisEquiv_trans h1 (basisEquiv_trans hU12 (basisEquiv_symm h2)))]
  have hcount2 : normList.length = (fact d * Nat.pow 2 d) * obNorm.length := by
    apply card_eq_mul_transversal basisEquiv_refl (fun _ _ h => basisEquiv_symm h)
      (fun _ _ _ h1 h2 => basisEquiv_trans h1 h2) hNorm hob_norm_trans (fact d * Nat.pow 2 d)
    intro U hU LF hLF
    exact finiteField_odd_fiber_equiv finF htwo a hν_nz hν_nsq (hob_norm_trans.2.1 U hU) hLF
  rw [hob_norm_len] at hcount2
  have hpow : Nat.pow 2 d = 2 * Nat.pow 2 (d - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    change Nat.pow 2 (m + 1) = 2 * Nat.pow 2 m
    change Nat.pow 2 m * 2 = 2 * Nat.pow 2 m
    exact Nat.mul_comm _ _
  have hpow_pos : 0 < Nat.pow 2 (d - 1) := Nat.pow_pos (by omega)
  have hmul_eq : (2 * fact d * obList.length) * Nat.pow 2 (d - 1) = orthList.length * Nat.pow 2 (d - 1) := by
    calc
      (2 * fact d * obList.length) * Nat.pow 2 (d - 1)
          = (fact d * 2 * obList.length) * Nat.pow 2 (d - 1) := by rw [Nat.mul_comm 2 (fact d)]
      _ = (fact d * (2 * Nat.pow 2 (d - 1))) * obList.length := by
              rw [Nat.mul_assoc (fact d * 2) obList.length (Nat.pow 2 (d - 1)),
                  Nat.mul_comm obList.length (Nat.pow 2 (d - 1)),
                  ← Nat.mul_assoc (fact d * 2) (Nat.pow 2 (d - 1)) obList.length,
                  Nat.mul_assoc (fact d) 2 (Nat.pow 2 (d - 1))]
      _ = (fact d * Nat.pow 2 d) * obList.length := by rw [← hpow]
      _ = normList.length := hcount2.symm
      _ = orthList.length * Nat.pow 2 (d - 1) := hcount1
  exact Nat.eq_of_mul_eq_mul_right hpow_pos hmul_eq



end FiniteFieldOrthoCounting

end Theorem4

/-! ## Section 8: Bundled resolution of Question 14 -/

theorem main_question14_resolution :
    -- Theorem 1: block-orthogonal characterization of natural bases
    (∀ (K : Type) [MyField K] {n : Nat} (A : EvoAlg K n), IsNonDegenerate A →
      ∀ {F : Fin n → Vec K n}, IsBasis K n F →
      (IsNaturalBasis A F ↔
        ((∀ p : Fin n, ∃ r : Fin n, InClass A r (F p)) ∧
         (∀ p q r : Fin n, p ≠ q → InClass A r (F p) → InClass A r (F q) →
            classForm A r (F p) (F q) = MyField.zero)))) ∧
    -- Theorem 2: finiteness dichotomy over infinite fields
    (∀ (K : Type) [MyField K] {n : Nat} (A : EvoAlg K n), IsNonDegenerate A → IsInfiniteField K →
      (((∃ L : List (Fin n → Vec K n), ∀ F : Fin n → Vec K n,
            IsNaturalBasis A F → ∃ G ∈ L, BasisEquiv G F) ↔
          (∀ i j : Fin n, i ≠ j → ¬ Collinear A i j)) ∧
       ((∀ i j : Fin n, i ≠ j → ¬ Collinear A i j) ↔
          ∀ F : Fin n → Vec K n, IsNaturalBasis A F → BasisEquiv (stdBasis K n) F))) ∧
    -- Theorem 3: infinitely many natural bases with (almost) trivial automorphism group
    (∀ (K : Type) [MyField K], IsInfiniteField K → ∀ L : List (Fin 2 → Vec K 2),
      ∃ F : Fin 2 → Vec K 2, IsNaturalBasis (algA2 K) F ∧ ∀ G ∈ L, ¬ BasisEquiv G F) ∧
    (∀ (K : Type) [MyField K] (φ : AlgAut (algA2 K)),
      φ.toFun (stdBasis K 2 ⟨0, by omega⟩) = stdBasis K 2 ⟨0, by omega⟩ ∧
      (φ.toFun (stdBasis K 2 ⟨1, by omega⟩) = stdBasis K 2 ⟨1, by omega⟩ ∨
       φ.toFun (stdBasis K 2 ⟨1, by omega⟩) =
         vSmul (MyField.neg MyField.one) (stdBasis K 2 ⟨1, by omega⟩))) ∧
    (∀ (K : Type) [MyField K] (n : Nat) (hn : 3 ≤ n), IsInfiniteField K →
      ∀ L : List (Fin n → Vec K n),
      ∃ F : Fin n → Vec K n, IsNaturalBasis (algAn K n hn) F ∧ ∀ G ∈ L, ¬ BasisEquiv G F) ∧
    (∀ (K : Type) [MyField K] (n : Nat) (hn : 3 ≤ n) (φ : AlgAut (algAn K n hn)),
      ∀ v : Vec K n, φ.toFun v = v) ∧
    -- Theorem 4: exact finite-field counting of orthogonal bases (single block)
    (∀ (K : Type) [MyField K] (_finF : IsFiniteField K), fTwo K = MyField.zero →
      ∀ {d : Nat} (a : Fin d → K) {orthList obList : List (Fin d → Vec K d)},
      IsFiniteSet (IsUnitOrthoFrame a) orthList →
      IsTransversal BasisEquiv (IsOrthoFrame a) obList →
      orthList.length = fact d * obList.length) ∧
    (∀ (K : Type) [MyField K] (_finF : IsFiniteField K), fTwo K ≠ MyField.zero →
      ∀ {d : Nat}, 0 < d → ∀ (a : Fin d → K), (∀ i, a i ≠ MyField.zero) →
      ∀ {orthList obList : List (Fin d → Vec K d)},
      IsFiniteSet (IsSelfOrthoFrame a) orthList →
      IsTransversal BasisEquiv (IsOrthoFrame a) obList →
      2 * fact d * obList.length = orthList.length) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n A hnd F hB
    exact naturalBasis_iff_blockOrthogonal A hnd hB
  · intro K _ n A hnd inf
    exact finiteness_dichotomy_infinite_field A hnd inf
  · intro K _ inf L
    exact algA2_infinite_naturalBases inf L
  · intro K _ φ
    exact algA2_aut_le_two φ
  · intro K _ n hn inf L
    exact algAn_infinite_naturalBases n hn inf L
  · intro K _ n hn φ
    exact algAn_aut_trivial n hn φ
  · intro K _ finF htwo d a orthList obList hOrth hOB
    exact finiteField_even_OB_count finF htwo a hOrth hOB
  · intro K _ finF htwo d hd a ha orthList obList hOrth hOB
    exact finiteField_odd_OB_count finF htwo hd a ha hOrth hOB

end EvolutionNaturalBases

#print axioms EvolutionNaturalBases.main_question14_resolution
