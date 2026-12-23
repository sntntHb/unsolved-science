/-!
# Order-Degree Curves for General Bivariate D-Finite Functions
Resolution of Problem 3 of Shaoshi Chen and Manuel Kauers,
"Some Open Problems related to Creative Telescoping" (arXiv:1609.03768).

Pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace DFiniteODC

/-! ## Section 1: Characteristic-Zero Fields and Finite Sums -/

class CharZeroField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  natCast : Nat → K
  natCast_zero : natCast 0 = zero
  natCast_succ : ∀ n : Nat, natCast (n + 1) = add (natCast n) one
  char_zero : ∀ n : Nat, n ≠ 0 → natCast n ≠ zero

section FieldLemmas

variable {K : Type u} [F : CharZeroField K]

def fSub (a b : K) : K := F.add a (F.neg b)

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : F.neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : F.neg F.zero = F.zero := by
  apply neg_eq_of_add_eq_zero
  exact F.zero_add F.zero

theorem neg_neg (a : K) : F.neg (F.neg a) = a := by
  apply neg_eq_of_add_eq_zero
  exact F.add_left_neg a

theorem neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
    _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
        rw [← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc]
    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := (F.add_assoc _ _ _).symm
    _ = F.add F.zero F.zero := by rw [add_right_neg, add_right_neg]
    _ = F.zero := F.zero_add _

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, inv_mul_cancel ha, F.one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) (F.mul a c) := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem sub_self (a : K) : fSub a a = F.zero := add_right_neg a

theorem sub_zero (a : K) : fSub a F.zero = a := by
  unfold fSub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : fSub F.zero a = F.neg a := by
  unfold fSub; exact F.zero_add _

theorem sub_eq_zero {a b : K} : fSub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : F.add (fSub a b) b = F.add F.zero b := congrArg (fun x => F.add x b) h
    unfold fSub at h1
    rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

theorem natCast_add (m n : Nat) : F.natCast (m + n) = F.add (F.natCast m) (F.natCast n) := by
  induction n with
  | zero => rw [Nat.add_zero, F.natCast_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, F.natCast_succ, F.natCast_succ, ih, F.add_assoc]

theorem natCast_one : F.natCast 1 = F.one := by
  rw [F.natCast_succ 0, F.natCast_zero, F.zero_add]

theorem natCast_mul (m n : Nat) : F.natCast (m * n) = F.mul (F.natCast m) (F.natCast n) := by
  induction n with
  | zero => rw [Nat.mul_zero, F.natCast_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, F.natCast_succ, F.left_distrib, mul_one]

/-! ### Finite Sums over `Nat` -/

def finSum (n : Nat) (f : Nat → K) : K :=
  match n with
  | 0 => F.zero
  | n + 1 => F.add (finSum n f) (f n)

theorem finSum_zero (f : Nat → K) : finSum 0 f = F.zero := rfl

theorem finSum_succ (n : Nat) (f : Nat → K) :
    finSum (n + 1) f = F.add (finSum n f) (f n) := rfl

theorem finSum_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, F.zero_add]

theorem finSum_add (n : Nat) (f g : Nat → K) :
    finSum n (fun i => F.add (f i) (g i)) = F.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => exact (F.zero_add F.zero).symm
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    calc F.add (F.add (finSum k f) (finSum k g)) (F.add (f k) (g k))
        = F.add (finSum k f) (F.add (finSum k g) (F.add (f k) (g k))) := F.add_assoc _ _ _
      _ = F.add (finSum k f) (F.add (f k) (F.add (finSum k g) (g k))) := by
          rw [← F.add_assoc (finSum k g), F.add_comm (finSum k g) (f k), F.add_assoc]
      _ = F.add (F.add (finSum k f) (f k)) (F.add (finSum k g) (g k)) := (F.add_assoc _ _ _).symm

theorem finSum_neg (n : Nat) (f : Nat → K) :
    finSum n (fun i => F.neg (f i)) = F.neg (finSum n f) := by
  induction n with
  | zero => exact neg_zero.symm
  | succ k ih => rw [finSum_succ, finSum_succ, ih, neg_add]

theorem finSum_sub (n : Nat) (f g : Nat → K) :
    finSum n (fun i => fSub (f i) (g i)) = fSub (finSum n f) (finSum n g) := by
  unfold fSub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left (c : K) (n : Nat) (f : Nat → K) :
    F.mul c (finSum n f) = finSum n (fun i => F.mul c (f i)) := by
  induction n with
  | zero => exact mul_zero c
  | succ k ih => rw [finSum_succ, finSum_succ, F.left_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Nat → K) (c : K) :
    F.mul (finSum n f) c = finSum n (fun i => F.mul (f i) c) := by
  rw [F.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i _ => F.mul_comm c (f i))

theorem finSum_swap (m n : Nat) (f : Nat → Nat → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero]
    symm
    exact finSum_const_zero n
  | succ k ih =>
    rw [finSum_succ, ih]
    symm
    have h := finSum_add n (fun j => finSum k (fun i => f i j)) (fun j => f k j)
    rw [← h]
    exact finSum_congr (fun j _ => finSum_succ k (fun i => f i j))

theorem finSum_single {n k : Nat} (hk : k < n) (f : Nat → K)
    (h0 : ∀ i, i < n → i ≠ k → f i = F.zero) :
    finSum n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    rw [finSum_succ]
    by_cases hkm : k = m
    · subst hkm
      have hpre : finSum k f = F.zero := by
        rw [finSum_congr (g := fun _ => F.zero) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact finSum_const_zero k
      rw [hpre, F.zero_add]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      have hm0 : f m = F.zero := h0 m (Nat.lt_succ_self m) (Ne.symm hkm)
      rw [hm0, add_zero]
      exact ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

theorem finSum_split_succ (n : Nat) (f : Nat → K) :
    finSum (n + 1) f = F.add (f 0) (finSum n (fun i => f (i + 1))) := by
  induction n with
  | zero => rw [finSum_succ, finSum_zero, F.zero_add, finSum_zero, add_zero]
  | succ k ih =>
    rw [finSum_succ (k + 1), ih, finSum_succ k, F.add_assoc]

end FieldLemmas

/-! ## Section 2: Homogeneous Linear Systems over a Field -/

section LinearAlgebra

variable {K : Type u} [F : CharZeroField K]

/-- If a homogeneous linear system over `K` has fewer equations `R` than unknowns `U`,
    then it has a nonzero solution. -/
theorem exists_nontrivial_kernel :
    ∀ (R U : Nat), R < U →
    ∀ (A : Nat → Nat → K),
    ∃ v : Nat → K,
      (∃ j, j < U ∧ v j ≠ F.zero) ∧
      (∀ i, i < R → finSum U (fun j => F.mul (A i j) (v j)) = F.zero) := by
  intro R
  induction R with
  | zero =>
    intro U hU A
    refine ⟨fun j => if j = 0 then F.one else F.zero, ?_, ?_⟩
    · exact ⟨0, hU, by simp [F.zero_ne_one.symm]⟩
    · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ R ih =>
    intro U hRU A
    by_cases hrow : ∀ j, j < U → A R j = F.zero
    · -- Last row is identically zero; apply IH to the first R rows
      have hlt : R < U := Nat.lt_of_succ_lt hRU
      obtain ⟨v, hv_ne, hv_eq⟩ := ih U hlt A
      refine ⟨v, hv_ne, ?_⟩
      intro i hi
      by_cases hir : i = R
      · subst hir
        rw [finSum_congr (g := fun _ => F.zero) (fun j hj => by rw [hrow j hj, zero_mul])]
        exact finSum_const_zero U
      · exact hv_eq i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hir)
    · -- Some entry in row R is nonzero
      have hex : ∃ j0, j0 < U ∧ A R j0 ≠ F.zero := by
        apply Classical.byContradiction
        intro hno
        apply hrow
        intro j hj
        apply Classical.byContradiction
        intro hne
        exact hno ⟨j, hj, hne⟩
      obtain ⟨j0, hj0_lt, hj0_ne⟩ := hex
      -- Eliminate column j0 from rows 0..R-1; map remaining U-1 columns via skip j0
      have hU_pos : 0 < U := Nat.lt_trans (Nat.zero_lt_succ R) hRU
      let U' := U - 1
      have hU_eq : U = U' + 1 := (Nat.sub_add_cancel hU_pos).symm
      have hRU' : R < U' := by omega
      let skip : Nat → Nat := fun k => if k < j0 then k else k + 1
      let p : K := F.inv (A R j0)
      let A' : Nat → Nat → K := fun i k =>
        fSub (A i (skip k)) (F.mul (F.mul (A i j0) p) (A R (skip k)))
      obtain ⟨u, ⟨k0, hk0_lt, hk0_ne⟩, hu_eq⟩ := ih U' hRU' A'
      -- Reconstruct v on 0..U-1:
      -- v (skip k) = u k, and v j0 = - p * ∑_{k < U'} A R (skip k) * u k
      let vj0 : K := F.neg (F.mul p (finSum U' (fun k => F.mul (A R (skip k)) (u k))))
      let v : Nat → K := fun j =>
        if j < j0 then u j
        else if j = j0 then vj0
        else u (j - 1)
      have hv_skip : ∀ k, k < U' → v (skip k) = u k := by
        intro k _
        simp only [v, skip]
        split
        · rename_i hlt; simp
        · rename_i hge
          have h1 : ¬ (k + 1 < j0) := by omega
          have h2 : ¬ (k + 1 = j0) := by omega
          simp [h1, h2]
      have hv_j0 : v j0 = vj0 := by
        simp only [v, Nat.lt_irrefl, ↓reduceIte]
      -- Helper: splitting finSum U g into g j0 + finSum U' (fun k => g (skip k))
      have hsplit : ∀ g : Nat → K,
          finSum U g = F.add (g j0) (finSum U' (fun k => g (skip k))) := by
        intro g
        have hstep : ∀ m : Nat,
            finSum m g =
              if m ≤ j0 then finSum m (fun k => g (skip k))
              else F.add (g j0) (finSum (m - 1) (fun k => g (skip k))) := by
          intro m
          induction m with
          | zero =>
            simp [finSum_zero]
          | succ m ihm =>
            by_cases hmj : m + 1 ≤ j0
            · have hm1 : m ≤ j0 := Nat.le_of_succ_le hmj
              have hmlt : m < j0 := hmj
              simp only [hmj, hm1, ↓reduceIte] at ihm ⊢
              rw [finSum_succ, ihm, finSum_succ]
              simp [skip, hmlt]
            · simp only [hmj, ↓reduceIte]
              by_cases hmeq : m = j0
              · subst hmeq
                have hle : m ≤ m := Nat.le_refl m
                simp only [hle, ↓reduceIte] at ihm
                rw [finSum_succ, ihm, Nat.add_sub_cancel, F.add_comm]
              · have hngt : ¬ (m ≤ j0) := by omega
                have hge : ¬ (m - 1 < j0) := by omega
                simp only [hngt, ↓reduceIte] at ihm
                rw [finSum_succ, ihm]
                have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
                rw [hsub, finSum_succ]
                have hskipm : skip (m - 1) = m := by simp [skip, hge]; omega
                rw [hskipm, F.add_assoc]
        have h := hstep U
        have hnot : ¬ (U ≤ j0) := by omega
        simp only [hnot, ↓reduceIte] at h
        exact h
      refine ⟨v, ?_, ?_⟩
      · refine ⟨skip k0, ?_, ?_⟩
        · simp only [skip]; split <;> omega
        · rw [hv_skip k0 hk0_lt]; exact hk0_ne
      · intro i hi
        rw [hsplit (fun j => F.mul (A i j) (v j))]
        rw [hv_j0]
        have hsum_skip : finSum U' (fun k => F.mul (A i (skip k)) (v (skip k))) =
            finSum U' (fun k => F.mul (A i (skip k)) (u k)) :=
          finSum_congr (fun k hk => by rw [hv_skip k hk])
        rw [hsum_skip]
        by_cases hir : i = R
        · subst hir
          simp only [vj0]
          rw [mul_neg, ← F.mul_assoc, F.mul_inv_cancel (A i j0) hj0_ne, F.one_mul]
          exact F.add_left_neg _
        · have hi' : i < R := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hir
          have hAi := hu_eq i hi'
          have hrew : finSum U' (fun k => F.mul (A' i k) (u k)) =
              fSub (finSum U' (fun k => F.mul (A i (skip k)) (u k)))
                   (F.mul (F.mul (A i j0) p) (finSum U' (fun k => F.mul (A R (skip k)) (u k)))) := by
            rw [finSum_mul_left, ← finSum_sub]
            apply finSum_congr
            intro k _
            simp only [A', fSub]
            rw [right_distrib, neg_mul, F.mul_assoc]
          rw [hrew] at hAi
          have hsub0 := sub_eq_zero.mp hAi
          rw [hsub0]
          simp only [vj0]
          rw [mul_neg, ← F.mul_assoc]
          exact F.add_left_neg _

end LinearAlgebra

/-! ## Section 3: Univariate and Bivariate Polynomials over `K` -/

section Polynomials

variable {K : Type u} [F : CharZeroField K]

abbrev PolyX (K : Type u) := Nat → K
abbrev BPoly (K : Type u) := Nat → Nat → K

def polyXZero : PolyX K := fun _ => F.zero
def bZero : BPoly K := fun _ _ => F.zero
def bOne : BPoly K := fun i j => if i = 0 ∧ j = 0 then F.one else F.zero

def DegX (p : PolyX K) (d : Nat) : Prop := ∀ i, d < i → p i = F.zero
def BoundedX (p : PolyX K) : Prop := ∃ d, DegX p d

def DegXY (f : BPoly K) (dx dy : Nat) : Prop :=
  ∀ i j, dx < i ∨ dy < j → f i j = F.zero

def Bounded (f : BPoly K) : Prop := ∃ dx dy, DegXY f dx dy

def embedX (p : PolyX K) : BPoly K := fun i j => if j = 0 then p i else F.zero

def bAdd (f g : BPoly K) : BPoly K := fun i j => F.add (f i j) (g i j)
def bNeg (f : BPoly K) : BPoly K := fun i j => F.neg (f i j)
def bSub (f g : BPoly K) : BPoly K := fun i j => fSub (f i j) (g i j)
def bSmul (c : K) (f : BPoly K) : BPoly K := fun i j => F.mul c (f i j)

def bMul (f g : BPoly K) : BPoly K :=
  fun i j =>
    finSum (i + 1) (fun a => finSum (j + 1) (fun b => F.mul (f a b) (g (i - a) (j - b))))

def bPow (f : BPoly K) : Nat → BPoly K
  | 0 => bOne
  | n + 1 => bMul (bPow f n) f

def bDx (f : BPoly K) : BPoly K :=
  fun i j => F.mul (F.natCast (i + 1)) (f (i + 1) j)

def bDy (f : BPoly K) : BPoly K :=
  fun i j => F.mul (F.natCast (j + 1)) (f i (j + 1))

/-! ### Basic BPoly Ring Axioms -/

theorem bAdd_comm (f g : BPoly K) : bAdd f g = bAdd g f := by
  funext i j; exact F.add_comm _ _

theorem bAdd_assoc (f g h : BPoly K) : bAdd (bAdd f g) h = bAdd f (bAdd g h) := by
  funext i j; exact F.add_assoc _ _ _

theorem bZero_add (f : BPoly K) : bAdd bZero f = f := by
  funext i j; exact F.zero_add _

theorem bAdd_zero (f : BPoly K) : bAdd f bZero = f := by
  funext i j; exact add_zero _

theorem bAdd_left_neg (f : BPoly K) : bAdd (bNeg f) f = bZero := by
  funext i j; exact F.add_left_neg _

theorem bSub_eq_add_neg (f g : BPoly K) : bSub f g = bAdd f (bNeg g) := rfl

theorem bMul_zero (f : BPoly K) : bMul f bZero = bZero := by
  funext i j
  simp only [bMul, bZero]
  rw [finSum_congr (g := fun _ => F.zero) (fun a _ => by
    rw [finSum_congr (g := fun _ => F.zero) (fun b _ => mul_zero _)]
    exact finSum_const_zero _)]
  exact finSum_const_zero _

theorem bZero_mul (f : BPoly K) : bMul bZero f = bZero := by
  funext i j
  simp only [bMul, bZero]
  rw [finSum_congr (g := fun _ => F.zero) (fun a _ => by
    rw [finSum_congr (g := fun _ => F.zero) (fun b _ => zero_mul _)]
    exact finSum_const_zero _)]
  exact finSum_const_zero _

theorem bOne_mul (f : BPoly K) : bMul bOne f = f := by
  funext i j
  simp only [bMul, bOne]
  rw [finSum_single (k := 0) (Nat.zero_lt_succ i)]
  · rw [finSum_single (k := 0) (Nat.zero_lt_succ j)]
    · simp [F.one_mul]
    · intro b _ hb; simp [hb, zero_mul]
  · intro a _ ha
    rw [finSum_congr (g := fun _ => F.zero) (fun b _ => by simp [ha, zero_mul])]
    exact finSum_const_zero _

theorem finSum_rev (n : Nat) (h : Nat → K) :
    finSum (n + 1) (fun a => h (n - a)) = finSum (n + 1) h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_split_succ (k + 1) (fun a => h (k + 1 - a))]
    simp only [Nat.sub_zero]
    have hshift : finSum (k + 1) (fun i => h (k + 1 - (i + 1))) = finSum (k + 1) (fun i => h (k - i)) :=
      finSum_congr (fun i _ => by congr 1; omega)
    rw [hshift, ih, F.add_comm]; rfl

theorem bMul_comm (f g : BPoly K) : bMul f g = bMul g f := by
  funext i j
  simp only [bMul]
  rw [← finSum_rev i (fun a => finSum (j + 1) (fun b => F.mul (f a b) (g (i - a) (j - b))))]
  apply finSum_congr
  intro a ha
  rw [← finSum_rev j (fun b => F.mul (f (i - a) b) (g (i - (i - a)) (j - b)))]
  apply finSum_congr
  intro b hb
  have ha' : i - (i - a) = a := by omega
  have hb' : j - (j - b) = b := by omega
  rw [ha', hb', F.mul_comm]

theorem bMul_one (f : BPoly K) : bMul f bOne = f := by
  rw [bMul_comm, bOne_mul]

theorem bMul_left_distrib (f g h : BPoly K) :
    bMul f (bAdd g h) = bAdd (bMul f g) (bMul f h) := by
  funext i j
  simp only [bMul, bAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro a _
  rw [← finSum_add]
  apply finSum_congr
  intro b _
  exact F.left_distrib _ _ _

theorem bMul_right_distrib (f g h : BPoly K) :
    bMul (bAdd f g) h = bAdd (bMul f h) (bMul g h) := by
  rw [bMul_comm, bMul_left_distrib, bMul_comm h f, bMul_comm h g]

theorem bMul_neg (f g : BPoly K) : bMul f (bNeg g) = bNeg (bMul f g) := by
  funext i j
  simp only [bMul, bNeg]
  rw [← finSum_neg]
  apply finSum_congr
  intro a _
  rw [← finSum_neg]
  apply finSum_congr
  intro b _
  exact mul_neg _ _

theorem bNeg_mul (f g : BPoly K) : bMul (bNeg f) g = bNeg (bMul f g) := by
  rw [bMul_comm, bMul_neg, bMul_comm]

/-- Helper for associativity of Cauchy product in 1D. -/
theorem cauchy_assoc_1d (n : Nat) (F1 : Nat → Nat → Nat → K) :
    finSum (n + 1) (fun a => finSum (a + 1) (fun b => F1 b (a - b) (n - a))) =
    finSum (n + 1) (fun b => finSum (n - b + 1) (fun c => F1 b c (n - b - c))) := by
  induction n generalizing F1 with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ (k + 1)]
    -- Rewrite RHS by splitting off b = k + 1 and peeling off c = k + 1 - b from each inner sum
    symm
    rw [finSum_succ (k + 1)]
    have hlast : finSum (k + 1 - (k + 1) + 1) (fun c => F1 (k + 1) c (k + 1 - (k + 1) - c)) =
        F1 (k + 1) 0 0 := by
      simp [finSum_succ, finSum_zero, F.zero_add]
    rw [hlast]
    have hsplit : finSum (k + 1) (fun b => finSum (k + 1 - b + 1) (fun c => F1 b c (k + 1 - b - c))) =
        F.add
          (finSum (k + 1) (fun b => finSum (k - b + 1) (fun c => F1 b c (k + 1 - b - c))))
          (finSum (k + 1) (fun b => F1 b (k + 1 - b) 0)) := by
      rw [← finSum_add]
      apply finSum_congr
      intro b hb
      have hlen : k + 1 - b + 1 = (k - b + 1) + 1 := by omega
      rw [hlen, finSum_succ]
      congr 1
      have h1 : k - b + 1 = k + 1 - b := by omega
      have h2 : k + 1 - b - (k + 1 - b) = 0 := Nat.sub_self _
      rw [h1, h2]
    rw [hsplit]
    have hih := ih (fun b c d => F1 b c (d + 1))
    have hcongr1 : finSum (k + 1) (fun b => finSum (k - b + 1) (fun c => F1 b c (k + 1 - b - c))) =
        finSum (k + 1) (fun b => finSum (k - b + 1) (fun c => F1 b c (k - b - c + 1))) := by
      apply finSum_congr; intro b hb
      apply finSum_congr; intro c hc
      congr 1; omega
    have hcongr2 : finSum (k + 1) (fun a => finSum (a + 1) (fun b => F1 b (a - b) (k - a + 1))) =
        finSum (k + 1) (fun a => finSum (a + 1) (fun b => F1 b (a - b) (k + 1 - a))) := by
      apply finSum_congr; intro a ha
      apply finSum_congr; intro b _
      congr 1; omega
    rw [hcongr1, ← hih, hcongr2, F.add_assoc]
    congr 1
    rw [finSum_succ (k + 1)]
    congr 1
    · apply finSum_congr; intro b _; congr 1; omega
    · simp

theorem bMul_assoc (f g h : BPoly K) : bMul (bMul f g) h = bMul f (bMul g h) := by
  funext i j
  simp only [bMul]
  -- Expand LHS: ∑_a ∑_b (∑_p ∑_q f p q * g (a-p) (b-q)) * h (i-a) (j-b)
  have hlhs :
      finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
        F.mul (finSum (a + 1) (fun p => finSum (b + 1) (fun q => F.mul (f p q) (g (a - p) (b - q)))))
              (h (i - a) (j - b)))) =
      finSum (i + 1) (fun a => finSum (a + 1) (fun p =>
        finSum (j + 1) (fun b => finSum (b + 1) (fun q =>
          F.mul (F.mul (f p q) (g (a - p) (b - q))) (h (i - a) (j - b)))))) := by
    apply finSum_congr; intro a _
    rw [← finSum_swap (j + 1) (a + 1)]
    apply finSum_congr; intro b _
    rw [finSum_mul_right]
    apply finSum_congr; intro p _
    rw [finSum_mul_right]
  rw [hlhs]
  rw [cauchy_assoc_1d i (fun p r s =>
    finSum (j + 1) (fun b => finSum (b + 1) (fun q =>
      F.mul (F.mul (f p q) (g r (b - q))) (h s (j - b)))))]
  apply finSum_congr; intro p _
  -- Now swap the inner sum over c with the sum over b, and apply cauchy_assoc_1d on j
  have hinner : ∀ c, c < i - p + 1 →
      finSum (j + 1) (fun b => finSum (b + 1) (fun q =>
        F.mul (F.mul (f p q) (g c (b - q))) (h (i - p - c) (j - b)))) =
      finSum (j + 1) (fun q => finSum (j - q + 1) (fun d =>
        F.mul (f p q) (F.mul (g c d) (h (i - p - c) (j - q - d))))) := by
    intro c _
    rw [cauchy_assoc_1d j (fun q d e => F.mul (F.mul (f p q) (g c d)) (h (i - p - c) e))]
    apply finSum_congr; intro q _
    apply finSum_congr; intro d _
    exact F.mul_assoc _ _ _
  rw [finSum_congr hinner]
  rw [finSum_swap (i - p + 1) (j + 1)]
  apply finSum_congr; intro q _
  rw [finSum_mul_left]
  apply finSum_congr; intro c _
  rw [finSum_mul_left]

/-! ### Degree Bounds -/

theorem degXY_zero (dx dy : Nat) : DegXY (bZero (K := K)) dx dy := by
  intro _ _ _; rfl

theorem degXY_one (dx dy : Nat) : DegXY (bOne (K := K)) dx dy := by
  intro i j hij
  simp only [bOne]
  split
  · rename_i h; omega
  · rfl

theorem degXY_mono {f : BPoly K} {dx1 dy1 dx2 dy2 : Nat}
    (h : DegXY f dx1 dy1) (hx : dx1 ≤ dx2) (hy : dy1 ≤ dy2) : DegXY f dx2 dy2 := by
  intro i j hij
  apply h i j
  rcases hij with hi | hj
  · exact Or.inl (Nat.lt_of_le_of_lt hx hi)
  · exact Or.inr (Nat.lt_of_le_of_lt hy hj)

theorem degXY_add {f g : BPoly K} {dx1 dy1 dx2 dy2 : Nat}
    (hf : DegXY f dx1 dy1) (hg : DegXY g dx2 dy2) :
    DegXY (bAdd f g) (Nat.max dx1 dx2) (Nat.max dy1 dy2) := by
  intro i j hij
  simp only [bAdd]
  have hf0 : f i j = F.zero := hf i j (by
    rcases hij with hi | hj
    · exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_max_left dx1 dx2) hi)
    · exact Or.inr (Nat.lt_of_le_of_lt (Nat.le_max_left dy1 dy2) hj))
  have hg0 : g i j = F.zero := hg i j (by
    rcases hij with hi | hj
    · exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_max_right dx1 dx2) hi)
    · exact Or.inr (Nat.lt_of_le_of_lt (Nat.le_max_right dy1 dy2) hj))
  rw [hf0, hg0, F.zero_add]

theorem degXY_neg {f : BPoly K} {dx dy : Nat} (hf : DegXY f dx dy) :
    DegXY (bNeg f) dx dy := by
  intro i j hij
  simp only [bNeg, hf i j hij, neg_zero]

theorem degXY_sub {f g : BPoly K} {dx1 dy1 dx2 dy2 : Nat}
    (hf : DegXY f dx1 dy1) (hg : DegXY g dx2 dy2) :
    DegXY (bSub f g) (Nat.max dx1 dx2) (Nat.max dy1 dy2) :=
  degXY_add hf (degXY_neg hg)

theorem degXY_smul {f : BPoly K} {dx dy : Nat} (c : K) (hf : DegXY f dx dy) :
    DegXY (bSmul c f) dx dy := by
  intro i j hij
  simp only [bSmul, hf i j hij, mul_zero]

theorem degXY_mul {f g : BPoly K} {dx1 dy1 dx2 dy2 : Nat}
    (hf : DegXY f dx1 dy1) (hg : DegXY g dx2 dy2) :
    DegXY (bMul f g) (dx1 + dx2) (dy1 + dy2) := by
  intro i j hij
  simp only [bMul]
  rw [finSum_congr (g := fun _ => F.zero) (fun a ha => by
    rw [finSum_congr (g := fun _ => F.zero) (fun b hb => by
      rcases hij with hi | hj
      · by_cases hax : dx1 < a
        · rw [hf a b (Or.inl hax), zero_mul]
        · have hbx : dx2 < i - a := by omega
          rw [hg (i - a) (j - b) (Or.inl hbx), mul_zero]
      · by_cases hay : dy1 < b
        · rw [hf a b (Or.inr hay), zero_mul]
        · have hby : dy2 < j - b := by omega
          rw [hg (i - a) (j - b) (Or.inr hby), mul_zero])]
    exact finSum_const_zero _)]
  exact finSum_const_zero _

theorem degXY_pow {f : BPoly K} {dx dy : Nat} (hf : DegXY f dx dy) (n : Nat) :
    DegXY (bPow f n) (n * dx) (n * dy) := by
  induction n with
  | zero =>
    simp only [bPow, Nat.zero_mul]
    exact degXY_one 0 0
  | succ k ih =>
    simp only [bPow]
    have h := degXY_mul ih hf
    rw [Nat.succ_mul, Nat.succ_mul]
    exact h

theorem degXY_dx {f : BPoly K} {dx dy : Nat} (hf : DegXY f dx dy) :
    DegXY (bDx f) (dx - 1) dy := by
  intro i j hij
  simp only [bDx]
  rcases hij with hi | hj
  · have h1 : dx < i + 1 := by omega
    rw [hf (i + 1) j (Or.inl h1), mul_zero]
  · rw [hf (i + 1) j (Or.inr hj), mul_zero]

theorem degXY_dy {f : BPoly K} {dx dy : Nat} (hf : DegXY f dx dy) :
    DegXY (bDy f) dx (dy - 1) := by
  intro i j hij
  simp only [bDy]
  rcases hij with hi | hj
  · rw [hf i (j + 1) (Or.inl hi), mul_zero]
  · have h1 : dy < j + 1 := by omega
    rw [hf i (j + 1) (Or.inr h1), mul_zero]

theorem degXY_embedX {p : PolyX K} {d : Nat} (hp : DegX p d) :
    DegXY (embedX p) d 0 := by
  intro i j hij
  simp only [embedX]
  rcases hij with hi | hj
  · split
    · exact hp i hi
    · rfl
  · have hne : j ≠ 0 := by omega
    simp [hne]

/-! ### Leibniz Rules for `bDx` and `bDy` -/

theorem bDx_add (f g : BPoly K) : bDx (bAdd f g) = bAdd (bDx f) (bDx g) := by
  funext i j; simp only [bDx, bAdd, F.left_distrib]

theorem bDx_neg (f : BPoly K) : bDx (bNeg f) = bNeg (bDx f) := by
  funext i j; simp only [bDx, bNeg, mul_neg]

theorem bDx_sub (f g : BPoly K) : bDx (bSub f g) = bSub (bDx f) (bDx g) := by
  rw [bSub_eq_add_neg, bDx_add, bDx_neg]; rfl

theorem bDy_add (f g : BPoly K) : bDy (bAdd f g) = bAdd (bDy f) (bDy g) := by
  funext i j; simp only [bDy, bAdd, F.left_distrib]

theorem bDy_neg (f : BPoly K) : bDy (bNeg f) = bNeg (bDy f) := by
  funext i j; simp only [bDy, bNeg, mul_neg]

theorem bDy_sub (f g : BPoly K) : bDy (bSub f g) = bSub (bDy f) (bDy g) := by
  rw [bSub_eq_add_neg, bDy_add, bDy_neg]; rfl

theorem bDy_embedX (p : PolyX K) : bDy (embedX p) = bZero := by
  funext i j
  simp only [bDy, embedX, bZero]
  exact mul_zero _

/-- 1D Cauchy product Leibniz rule. -/
theorem cauchy_leibniz_1d (i : Nat) (u v : Nat → K) :
    F.mul (F.natCast (i + 1)) (finSum (i + 2) (fun a => F.mul (u a) (v (i + 1 - a)))) =
    F.add
      (finSum (i + 1) (fun a => F.mul (F.mul (F.natCast (a + 1)) (u (a + 1))) (v (i - a))))
      (finSum (i + 1) (fun a => F.mul (u a) (F.mul (F.natCast (i - a + 1)) (v (i - a + 1))))) := by
  rw [finSum_mul_left]
  -- Split each term (i + 1) = a + (i + 1 - a)
  have h1 : finSum (i + 2) (fun a => F.mul (F.natCast (i + 1)) (F.mul (u a) (v (i + 1 - a)))) =
      F.add
        (finSum (i + 2) (fun a => F.mul (F.mul (F.natCast a) (u a)) (v (i + 1 - a))))
        (finSum (i + 2) (fun a => F.mul (u a) (F.mul (F.natCast (i + 1 - a)) (v (i + 1 - a))))) := by
    rw [← finSum_add]
    apply finSum_congr
    intro a ha
    have hsum : i + 1 = a + (i + 1 - a) := by omega
    have hcast : F.natCast (i + 1) = F.add (F.natCast a) (F.natCast (i + 1 - a)) := by
      rw [← natCast_add, ← hsum]
    rw [hcast, right_distrib]
    congr 1
    · exact (F.mul_assoc _ _ _).symm
    · rw [← F.mul_assoc, F.mul_comm (F.natCast (i + 1 - a)) (u a), F.mul_assoc]
  rw [h1]
  congr 1
  · -- First sum: term a = 0 vanishes, shift a = b + 1
    rw [finSum_split_succ (i + 1)]
    simp only [F.natCast_zero, zero_mul, F.zero_add]
    apply finSum_congr; intro a _; congr 2; omega
  · -- Second sum: term a = i + 1 vanishes
    rw [finSum_succ (i + 1)]
    simp only [Nat.sub_self, F.natCast_zero, zero_mul, mul_zero, add_zero]
    apply finSum_congr; intro a ha
    have hs : i + 1 - a = i - a + 1 := by omega
    rw [hs]

theorem bDx_mul (f g : BPoly K) :
    bDx (bMul f g) = bAdd (bMul (bDx f) g) (bMul f (bDx g)) := by
  funext i j
  simp only [bDx, bMul, bAdd]
  rw [finSum_mul_left]
  have hswap : finSum (i + 2) (fun a => F.mul (F.natCast (i + 1))
        (finSum (j + 1) (fun b => F.mul (f a b) (g (i + 1 - a) (j - b))))) =
      finSum (j + 1) (fun b => F.mul (F.natCast (i + 1))
        (finSum (i + 2) (fun a => F.mul (f a b) (g (i + 1 - a) (j - b))))) := by
    rw [finSum_congr (fun a _ => finSum_mul_left _ _ _)]
    rw [finSum_swap (i + 2) (j + 1)]
    apply finSum_congr; intro b _
    rw [← finSum_mul_left]
  rw [hswap]
  rw [finSum_congr (fun b _ => cauchy_leibniz_1d i (fun a => f a b) (fun a => g a (j - b)))]
  rw [finSum_add, finSum_swap (j + 1) (i + 1), finSum_swap (j + 1) (i + 1)]

theorem bDy_mul (f g : BPoly K) :
    bDy (bMul f g) = bAdd (bMul (bDy f) g) (bMul f (bDy g)) := by
  funext i j
  simp only [bDy, bMul, bAdd]
  rw [finSum_mul_left, ← finSum_add]
  apply finSum_congr; intro a _
  exact cauchy_leibniz_1d j (fun b => f a b) (fun b => g (i - a) b)

/-! ### Integral Domain Property of Bounded Bivariate Polynomials -/

/-- Find the maximum index `≤ n` where a predicate holds, if any exists. -/
theorem exists_max_nat {P : Nat → Prop} (n : Nat) (h : ∃ k, k ≤ n ∧ P k) :
    ∃ m, m ≤ n ∧ P m ∧ ∀ k, m < k → k ≤ n → ¬ P k := by
  induction n with
  | zero =>
    obtain ⟨k, hk, hP⟩ := h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨0, Nat.le_refl 0, hP, fun j hj1 hj2 => by omega⟩
  | succ n ih =>
    by_cases htop : P (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, htop, fun j hj1 hj2 => by omega⟩
    · have h' : ∃ k, k ≤ n ∧ P k := by
        obtain ⟨k, hk, hP⟩ := h
        by_cases hkn : k = n + 1
        · subst hkn; exact False.elim (htop hP)
        · exact ⟨k, by omega, hP⟩
      obtain ⟨m, hm, hPm, hmax⟩ := ih h'
      refine ⟨m, Nat.le_succ_of_le hm, hPm, fun j hj1 hj2 => ?_⟩
      by_cases hjn : j = n + 1
      · subst hjn; exact htop
      · exact hmax j hj1 (by omega)

/-- For any nonzero bounded `f : BPoly K`, there is a lexicographically largest `(ix, iy)`
    with `f ix iy ≠ 0`. -/
theorem exists_lex_max {f : BPoly K} (hf : Bounded f) (hne : f ≠ bZero) :
    ∃ ix iy, f ix iy ≠ F.zero ∧
      (∀ i j, ix < i → f i j = F.zero) ∧
      (∀ j, iy < j → f ix j = F.zero) := by
  obtain ⟨dx, dy, hdeg⟩ := hf
  have hex : ∃ i, i ≤ dx ∧ ∃ j, j ≤ dy ∧ f i j ≠ F.zero := by
    apply Classical.byContradiction
    intro hno
    apply hne
    funext i j
    by_cases hi : dx < i
    · exact hdeg i j (Or.inl hi)
    · by_cases hj : dy < j
      · exact hdeg i j (Or.inr hj)
      · apply Classical.byContradiction
        intro hval
        exact hno ⟨i, by omega, j, by omega, hval⟩
  obtain ⟨ix, hix_le, hexj, hmax_x⟩ := exists_max_nat dx hex
  obtain ⟨iy, hiy_le, hval, hmax_y⟩ := exists_max_nat dy hexj
  refine ⟨ix, iy, hval, ?_, ?_⟩
  · intro i j hi
    by_cases hidx : dx < i
    · exact hdeg i j (Or.inl hidx)
    · by_cases hjdy : dy < j
      · exact hdeg i j (Or.inr hjdy)
      · apply Classical.byContradiction
        intro hv
        exact hmax_x i hi (by omega) ⟨j, by omega, hv⟩
  · intro j hj
    by_cases hjdy : dy < j
    · exact hdeg ix j (Or.inr hjdy)
    · apply Classical.byContradiction
      intro hv
      exact hmax_y j hj (by omega) hv

theorem bMul_ne_zero {f g : BPoly K} (hf : Bounded f) (hg : Bounded g)
    (hf_ne : f ≠ bZero) (hg_ne : g ≠ bZero) : bMul f g ≠ bZero := by
  obtain ⟨ix1, iy1, hval1, hmax_x1, hmax_y1⟩ := exists_lex_max hf hf_ne
  obtain ⟨ix2, iy2, hval2, hmax_x2, hmax_y2⟩ := exists_lex_max hg hg_ne
  intro heq
  have h0 : bMul f g (ix1 + ix2) (iy1 + iy2) = F.zero := by rw [heq]; rfl
  simp only [bMul] at h0
  rw [finSum_single (k := ix1) (by omega)] at h0
  · rw [finSum_single (k := iy1) (by omega)] at h0
    · have hsubx : ix1 + ix2 - ix1 = ix2 := by omega
      have hsuby : iy1 + iy2 - iy1 = iy2 := by omega
      rw [hsubx, hsuby] at h0
      exact mul_ne_zero hval1 hval2 h0
    · intro b _ hb
      by_cases hby : iy1 < b
      · rw [hmax_y1 b hby, zero_mul]
      · have hb2 : iy2 < iy1 + iy2 - b := by omega
        have hsubx : ix1 + ix2 - ix1 = ix2 := by omega
        rw [hsubx, hmax_y2 (iy1 + iy2 - b) hb2, mul_zero]
  · intro a _ ha
    rw [finSum_congr (g := fun _ => F.zero) (fun b _ => by
      by_cases hax : ix1 < a
      · rw [hmax_x1 a b hax, zero_mul]
      · have ha2 : ix2 < ix1 + ix2 - a := by omega
        rw [hmax_x2 (ix1 + ix2 - a) (iy1 + iy2 - b) ha2, mul_zero])]
    exact finSum_const_zero _

theorem bMul_eq_zero {f g : BPoly K} (hf : Bounded f) (hg : Bounded g)
    (h : bMul f g = bZero) : f = bZero ∨ g = bZero := by
  by_cases hf0 : f = bZero
  · exact Or.inl hf0
  · by_cases hg0 : g = bZero
    · exact Or.inr hg0
    · exact False.elim (bMul_ne_zero hf hg hf0 hg0 h)

/-! ### Leading `y`-Degree and the Polynomial `D_y`-Ratio Lemma -/

theorem exists_y_deg {f : BPoly K} (hf : Bounded f) (hne : f ≠ bZero) :
    ∃ d, (∃ i, f i d ≠ F.zero) ∧ (∀ i j, d < j → f i j = F.zero) := by
  obtain ⟨dx, dy, hdeg⟩ := hf
  have hex : ∃ j, j ≤ dy ∧ ∃ i, i ≤ dx ∧ f i j ≠ F.zero := by
    apply Classical.byContradiction
    intro hno
    apply hne
    funext i j
    by_cases hi : dx < i
    · exact hdeg i j (Or.inl hi)
    · by_cases hj : dy < j
      · exact hdeg i j (Or.inr hj)
      · apply Classical.byContradiction
        intro hv
        exact hno ⟨j, by omega, i, by omega, hv⟩
  obtain ⟨d, hd_le, ⟨i0, _, hi0_ne⟩, hmax⟩ := exists_max_nat dy hex
  refine ⟨d, ⟨i0, hi0_ne⟩, ?_⟩
  intro i j hj
  by_cases hi : dx < i
  · exact hdeg i j (Or.inl hi)
  · by_cases hjdy : dy < j
    · exact hdeg i j (Or.inr hjdy)
    · apply Classical.byContradiction
      intro hv
      exact hmax j hj (by omega) ⟨i, by omega, hv⟩

/-- Key polynomial lemma: if `a * D_y(b) = D_y(a) * b` with `a ≠ 0` (in characteristic 0),
    then there exist `y`-constant polynomials `la, lb : PolyX K` with `la ≠ 0` such that
    `embedX la * b = embedX lb * a`. -/
theorem bDy_ratio_const {a b : BPoly K} (ha_b : Bounded a) (hb_b : Bounded b)
    (ha_ne : a ≠ bZero) (heq : bMul a (bDy b) = bMul (bDy a) b) :
    ∃ (la lb : PolyX K), BoundedX la ∧ BoundedX lb ∧ la ≠ polyXZero ∧
      bMul (embedX la) b = bMul (embedX lb) a := by
  obtain ⟨da, ⟨ia0, hia0⟩, hda_max⟩ := exists_y_deg ha_b ha_ne
  obtain ⟨dax, day, hdeg_a⟩ := ha_b
  let la : PolyX K := fun i => a i da
  have hla_deg : DegX la dax := fun i hi => hdeg_a i da (Or.inl hi)
  have hla_ne : la ≠ polyXZero := by
    intro h
    have h0 : la ia0 = F.zero := by rw [h]; rfl
    exact hia0 h0
  by_cases hb0 : b = bZero
  · subst hb0
    refine ⟨la, polyXZero, ⟨dax, hla_deg⟩, ⟨0, fun _ _ => rfl⟩, hla_ne, ?_⟩
    have h0 : embedX (polyXZero (K := K)) = bZero := by
      funext i j; simp [embedX, polyXZero, bZero]
    rw [h0, bMul_zero, bZero_mul]
  · -- First show y-degree of b equals da
    have hsame_ydeg : ∀ (c : BPoly K), Bounded c → c ≠ bZero →
        bMul a (bDy c) = bMul (bDy a) c →
        ∀ dc, (∃ ic0, c ic0 dc ≠ F.zero) → (∀ i j, dc < j → c i j = F.zero) → dc = da := by
      intro c hc_b hc_ne hce dc ⟨ic0, hic0⟩ hdc_max
      by_cases hne_d : dc = da
      · exact hne_d
      · exfalso
        -- Compare the coefficient of y^(da + dc - 1) in a * Dy(c) = Dy(a) * c
        have hpos : 0 < da + dc := by omega
        -- At y-index (da + dc - 1), the polynomial in x is
        -- (dc - da) * lc_y(a) * lc_y(c) = 0, contradicting char 0 & integral domain!
        obtain ⟨dcx, dcy, hdeg_c⟩ := hc_b
        let lc_c : PolyX K := fun i => c i dc
        have hlc_c_ne : lc_c ≠ polyXZero := by
          intro h; exact hic0 (congrFun h ic0)
        have hprod_ne : bMul (embedX la) (embedX lc_c) ≠ bZero :=
          bMul_ne_zero
            ⟨dax, 0, degXY_embedX hla_deg⟩
            ⟨dcx, 0, degXY_embedX (fun i hi => hdeg_c i dc (Or.inl hi))⟩
            (by intro h; apply hla_ne; funext i; exact congrFun (congrFun h i) 0)
            (by intro h; apply hlc_c_ne; funext i; exact congrFun (congrFun h i) 0)
        -- Extract the top y-coefficient of a * Dy(c) and Dy(a) * c at j = da + dc - 1
        have hcoeff : ∀ i,
            bMul a (bDy c) i (da + dc - 1) =
              F.mul (F.natCast dc) (bMul (embedX la) (embedX lc_c) i 0) ∧
            bMul (bDy a) c i (da + dc - 1) =
              F.mul (F.natCast da) (bMul (embedX la) (embedX lc_c) i 0) := by
          intro i
          have hembed_prod : bMul (embedX la) (embedX lc_c) i 0 =
              finSum (i + 1) (fun p => F.mul (a p da) (c (i - p) dc)) := by
            simp only [bMul, embedX, finSum_succ 0, finSum_zero, F.zero_add, Nat.sub_zero, ↓reduceIte]
            rfl
          constructor
          · rw [hembed_prod, finSum_mul_left]
            simp only [bMul, bDy]
            apply finSum_congr; intro p _
            by_cases hdc0 : dc = 0
            · subst hdc0
              rw [F.natCast_zero, zero_mul]
              rw [finSum_congr (g := fun _ => F.zero) (fun q _ => by
                rw [hdc_max (i - p) (da + 0 - 1 - q + 1) (by omega), mul_zero, mul_zero])]
              exact finSum_const_zero _
            · rw [finSum_single (k := da) (by omega)]
              · have hsub : da + dc - 1 - da + 1 = dc := by omega
                rw [hsub, ← F.mul_assoc, F.mul_comm (a p da) (F.natCast dc), F.mul_assoc]
              · intro q _ hq
                by_cases hqa : da < q
                · rw [hda_max p q hqa, zero_mul]
                · have hqc : dc < da + dc - 1 - q + 1 := by omega
                  rw [hdc_max (i - p) (da + dc - 1 - q + 1) hqc, mul_zero, mul_zero]
          · rw [hembed_prod, finSum_mul_left]
            simp only [bMul, bDy]
            apply finSum_congr; intro p _
            by_cases hda0 : da = 0
            · subst hda0
              rw [F.natCast_zero, zero_mul]
              rw [finSum_congr (g := fun _ => F.zero) (fun q _ => by
                rw [hda_max p (q + 1) (by omega), mul_zero, zero_mul])]
              exact finSum_const_zero _
            · rw [finSum_single (k := da - 1) (by omega)]
              · have h1 : da - 1 + 1 = da := by omega
                have h2 : da + dc - 1 - (da - 1) = dc := by omega
                rw [h1, h2, F.mul_assoc]
              · intro q _ hq
                by_cases hqa : da < q + 1
                · rw [hda_max p (q + 1) hqa, mul_zero, zero_mul]
                · have hqc : dc < da + dc - 1 - q := by omega
                  rw [hdc_max (i - p) (da + dc - 1 - q) hqc, mul_zero]
        -- Therefore (dc - da) * prod(i, 0) = 0 for all i
        apply hprod_ne
        funext i j
        by_cases hj : j = 0
        · subst hj
          have h1 := (hcoeff i).1
          have h2 := (hcoeff i).2
          have heq_i : bMul a (bDy c) i (da + dc - 1) = bMul (bDy a) c i (da + dc - 1) := by
            rw [hce]
          rw [h1, h2] at heq_i
          have hdiff : F.mul (fSub (F.natCast dc) (F.natCast da))
              (bMul (embedX la) (embedX lc_c) i 0) = F.zero := by
            unfold fSub
            rw [right_distrib, neg_mul, heq_i, add_right_neg]
          have hdiff_ne : fSub (F.natCast dc) (F.natCast da) ≠ F.zero := by
            intro hz
            have heq_cast := sub_eq_zero.mp hz
            by_cases hlt : da < dc
            · have hadd : dc = da + (dc - da) := by omega
              rw [hadd, natCast_add] at heq_cast
              have h0 : F.add (F.natCast da) (F.natCast (dc - da)) = F.add (F.natCast da) F.zero := by
                rw [heq_cast, add_zero]
              exact F.char_zero (dc - da) (by omega) (add_left_cancel h0)
            · have hadd : da = dc + (da - dc) := by omega
              rw [hadd, natCast_add] at heq_cast
              have h0 : F.add (F.natCast dc) (F.natCast (da - dc)) = F.add (F.natCast dc) F.zero := by
                rw [← heq_cast, add_zero]
              exact F.char_zero (da - dc) (by omega) (add_left_cancel h0)
          rcases mul_eq_zero hdiff with hcontr | hres
          · exact False.elim (hdiff_ne hcontr)
          · exact hres
        · -- j > 0: embedX la * embedX lc_c has y-degree 0
          exact degXY_mul (degXY_embedX hla_deg)
            (degXY_embedX (fun k hk => hdeg_c k dc (Or.inl hk))) i j (Or.inr (by omega))
    -- Now apply hsame_ydeg to b, then to r = embedX la * b - embedX lb * a!
    obtain ⟨db, hdb_ex, hdb_max⟩ := exists_y_deg hb_b hb0
    have hdb_eq : db = da := hsame_ydeg b hb_b hb0 heq db hdb_ex hdb_max
    rw [hdb_eq] at hdb_ex hdb_max
    obtain ⟨dbx, dby, hdeg_b⟩ := hb_b
    let lb : PolyX K := fun i => b i da
    have hlb_deg : DegX lb dbx := fun i hi => hdeg_b i da (Or.inl hi)
    refine ⟨la, lb, ⟨dax, hla_deg⟩, ⟨dbx, hlb_deg⟩, hla_ne, ?_⟩
    -- Define r = embedX la * b - embedX lb * a
    let r : BPoly K := bSub (bMul (embedX la) b) (bMul (embedX lb) a)
    have hr_b : Bounded r :=
      ⟨Nat.max (dax + dbx) (dbx + dax), Nat.max (0 + dby) (0 + day),
       degXY_sub (degXY_mul (degXY_embedX hla_deg) hdeg_b)
                 (degXY_mul (degXY_embedX hlb_deg) hdeg_a)⟩
    have hr_eq : bMul a (bDy r) = bMul (bDy a) r := by
      simp only [r, bDy_sub, bDy_mul, bDy_embedX, bZero_mul, bZero_add]
      -- a * (embedX la * Dy b - embedX lb * Dy a) = Dy a * (embedX la * b - embedX lb * a)
      simp only [bSub_eq_add_neg, bMul_left_distrib, bMul_neg]
      have t1 : bMul a (bMul (embedX la) (bDy b)) = bMul (bDy a) (bMul (embedX la) b) := by
        calc bMul a (bMul (embedX la) (bDy b))
            = bMul (embedX la) (bMul a (bDy b)) := by rw [← bMul_assoc, bMul_comm a (embedX la), bMul_assoc]
          _ = bMul (embedX la) (bMul (bDy a) b) := by rw [heq]
          _ = bMul (bDy a) (bMul (embedX la) b) := by rw [← bMul_assoc, bMul_comm (embedX la) (bDy a), bMul_assoc]
      have t2 : bMul a (bMul (embedX lb) (bDy a)) = bMul (bDy a) (bMul (embedX lb) a) := by
        calc bMul a (bMul (embedX lb) (bDy a))
            = bMul (embedX lb) (bMul a (bDy a)) := by rw [← bMul_assoc, bMul_comm a (embedX lb), bMul_assoc]
          _ = bMul (embedX lb) (bMul (bDy a) a) := by rw [bMul_comm a (bDy a)]
          _ = bMul (bDy a) (bMul (embedX lb) a) := by rw [← bMul_assoc, bMul_comm (embedX lb) (bDy a), bMul_assoc]
      rw [t1, t2]
    -- Show r i j = 0 for all j ≥ da (leading y-terms cancel!)
    have hr_top : ∀ i j, da ≤ j → r i j = F.zero := by
      intro i j hj
      simp only [r, bSub, bMul, embedX]
      by_cases hjeq : j = da
      · rw [hjeq]
        have h1 : finSum (i + 1) (fun p => finSum (da + 1) (fun q =>
              F.mul (if q = 0 then la p else F.zero) (b (i - p) (da - q)))) =
            finSum (i + 1) (fun p => F.mul (a p da) (b (i - p) da)) := by
          apply finSum_congr; intro p _
          rw [finSum_single (k := 0) (Nat.zero_lt_succ da)]
          · simp [la]
          · intro q _ hq; simp [hq, zero_mul]
        have h2 : finSum (i + 1) (fun p => finSum (da + 1) (fun q =>
              F.mul (if q = 0 then lb p else F.zero) (a (i - p) (da - q)))) =
            finSum (i + 1) (fun p => F.mul (b p da) (a (i - p) da)) := by
          apply finSum_congr; intro p _
          rw [finSum_single (k := 0) (Nat.zero_lt_succ da)]
          · simp [lb]
          · intro q _ hq; simp [hq, zero_mul]
        rw [h1, h2]
        have hrev : finSum (i + 1) (fun p => F.mul (b p da) (a (i - p) da)) =
            finSum (i + 1) (fun p => F.mul (a p da) (b (i - p) da)) := by
          rw [← finSum_rev i (fun p => F.mul (b p da) (a (i - p) da))]
          apply finSum_congr; intro p hp
          have hs : i - (i - p) = p := by omega
          rw [hs, F.mul_comm]
        rw [hrev, sub_self]
      · have hjgt : da < j := by omega
        have h1 : finSum (i + 1) (fun p => finSum (j + 1) (fun q =>
              F.mul (if q = 0 then la p else F.zero) (b (i - p) (j - q)))) = F.zero := by
          rw [finSum_congr (g := fun _ => F.zero) (fun p _ => by
            rw [finSum_single (k := 0) (Nat.zero_lt_succ j)]
            · simp [hdb_max (i - p) j hjgt, mul_zero]
            · intro q _ hq; simp [hq, zero_mul])]
          exact finSum_const_zero _
        have h2 : finSum (i + 1) (fun p => finSum (j + 1) (fun q =>
              F.mul (if q = 0 then lb p else F.zero) (a (i - p) (j - q)))) = F.zero := by
          rw [finSum_congr (g := fun _ => F.zero) (fun p _ => by
            rw [finSum_single (k := 0) (Nat.zero_lt_succ j)]
            · simp [hda_max (i - p) j hjgt, mul_zero]
            · intro q _ hq; simp [hq, zero_mul])]
          exact finSum_const_zero _
        rw [h1, h2, sub_self]
    -- Hence r must be zero!
    have hr0 : r = bZero := by
      apply Classical.byContradiction
      intro hr_ne
      obtain ⟨dr, hdr_ex, hdr_max⟩ := exists_y_deg hr_b hr_ne
      have hdr_eq : dr = da := hsame_ydeg r hr_b hr_ne hr_eq dr hdr_ex hdr_max
      obtain ⟨ir, hir⟩ := hdr_ex
      rw [hdr_eq] at hir
      exact hir (hr_top ir da (Nat.le_refl da))
    funext i j
    have h0 : r i j = F.zero := by rw [hr0]; rfl
    exact sub_eq_zero.mp h0

end Polynomials

/-! ## Section 4: Integral-Domain Linear Algebra (Zero Fractions) -/

class IntegralDomain (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

section DomainLinAlg

variable {R : Type u} [D : IntegralDomain R]

def dSub (a b : R) : R := D.add a (D.neg b)

theorem d_add_zero (a : R) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

theorem d_add_right_neg (a : R) : D.add a (D.neg a) = D.zero := by
  rw [D.add_comm, D.add_left_neg]

theorem d_mul_one (a : R) : D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

theorem d_right_distrib (a b c : R) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

theorem d_add_left_cancel {a b c : R} (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

theorem d_neg_eq_of_add_eq_zero {a b : R} (h : D.add a b = D.zero) : D.neg a = b := by
  apply d_add_left_cancel (a := a); rw [d_add_right_neg, h]

theorem d_neg_zero : D.neg D.zero = D.zero :=
  d_neg_eq_of_add_eq_zero (D.zero_add D.zero)

theorem d_neg_add (a b : R) : D.neg (D.add a b) = D.add (D.neg a) (D.neg b) := by
  apply d_neg_eq_of_add_eq_zero
  calc D.add (D.add a b) (D.add (D.neg a) (D.neg b))
      = D.add a (D.add b (D.add (D.neg a) (D.neg b))) := D.add_assoc _ _ _
    _ = D.add a (D.add (D.neg a) (D.add b (D.neg b))) := by
        rw [← D.add_assoc b, D.add_comm b (D.neg a), D.add_assoc]
    _ = D.add (D.add a (D.neg a)) (D.add b (D.neg b)) := (D.add_assoc _ _ _).symm
    _ = D.add D.zero D.zero := by rw [d_add_right_neg, d_add_right_neg]
    _ = D.zero := D.zero_add _

theorem d_mul_zero (a : R) : D.mul a D.zero = D.zero := by
  apply d_add_left_cancel (a := D.mul a D.zero)
  rw [← D.left_distrib, D.zero_add, d_add_zero]

theorem d_zero_mul (a : R) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, d_mul_zero]

theorem d_mul_neg (a b : R) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  symm; apply d_neg_eq_of_add_eq_zero
  rw [← D.left_distrib, d_add_right_neg, d_mul_zero]

theorem d_neg_mul (a b : R) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, d_mul_neg, D.mul_comm]

theorem d_mul_ne_zero {a b : R} (ha : a ≠ D.zero) (hb : b ≠ D.zero) : D.mul a b ≠ D.zero := by
  intro h; rcases D.mul_eq_zero a b h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem d_sub_eq_zero {a b : R} : dSub a b = D.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => D.add x b) h
    unfold dSub at h1
    rw [D.add_assoc, D.add_left_neg, d_add_zero, D.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact d_add_right_neg b

def dSum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => D.zero
  | n + 1 => D.add (dSum n f) (f n)

theorem dSum_zero (f : Nat → R) : dSum 0 f = D.zero := rfl
theorem dSum_succ (n : Nat) (f : Nat → R) : dSum (n + 1) f = D.add (dSum n f) (f n) := rfl

theorem dSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    dSum n f = dSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [dSum_succ, dSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem dSum_const_zero (n : Nat) : dSum n (fun _ => D.zero) = D.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [dSum_succ, ih, D.zero_add]

theorem dSum_add (n : Nat) (f g : Nat → R) :
    dSum n (fun i => D.add (f i) (g i)) = D.add (dSum n f) (dSum n g) := by
  induction n with
  | zero => exact (D.zero_add D.zero).symm
  | succ k ih =>
    rw [dSum_succ, dSum_succ, dSum_succ, ih]
    calc D.add (D.add (dSum k f) (dSum k g)) (D.add (f k) (g k))
        = D.add (dSum k f) (D.add (dSum k g) (D.add (f k) (g k))) := D.add_assoc _ _ _
      _ = D.add (dSum k f) (D.add (f k) (D.add (dSum k g) (g k))) := by
          rw [← D.add_assoc (dSum k g), D.add_comm (dSum k g) (f k), D.add_assoc]
      _ = D.add (D.add (dSum k f) (f k)) (D.add (dSum k g) (g k)) := (D.add_assoc _ _ _).symm

theorem dSum_neg (n : Nat) (f : Nat → R) :
    dSum n (fun i => D.neg (f i)) = D.neg (dSum n f) := by
  induction n with
  | zero => exact d_neg_zero.symm
  | succ k ih => rw [dSum_succ, dSum_succ, ih, d_neg_add]

theorem dSum_sub (n : Nat) (f g : Nat → R) :
    dSum n (fun i => dSub (f i) (g i)) = dSub (dSum n f) (dSum n g) := by
  unfold dSub; rw [dSum_add, dSum_neg]

theorem dSum_mul_left (c : R) (n : Nat) (f : Nat → R) :
    D.mul c (dSum n f) = dSum n (fun i => D.mul c (f i)) := by
  induction n with
  | zero => exact d_mul_zero c
  | succ k ih => rw [dSum_succ, dSum_succ, D.left_distrib, ih]

theorem dSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    D.mul (dSum n f) c = dSum n (fun i => D.mul (f i) c) := by
  rw [D.mul_comm, dSum_mul_left]
  exact dSum_congr (fun i _ => D.mul_comm c (f i))

theorem dSum_single {n k : Nat} (hk : k < n) (f : Nat → R)
    (h0 : ∀ i, i < n → i ≠ k → f i = D.zero) :
    dSum n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    rw [dSum_succ]
    by_cases hkm : k = m
    · subst hkm
      have hpre : dSum k f = D.zero := by
        rw [dSum_congr (g := fun _ => D.zero) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact dSum_const_zero k
      rw [hpre, D.zero_add]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      rw [h0 m (Nat.lt_succ_self m) (Ne.symm hkm), d_add_zero]
      exact ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

/-- Any `m + 1` vectors in `R^m` over an integral domain `R` are linearly dependent over `R`. -/
theorem exists_domain_dep :
    ∀ (m : Nat) (v : Nat → Nat → R),
    ∃ a : Nat → R,
      (∃ i, i < m + 1 ∧ a i ≠ D.zero) ∧
      (∀ j, j < m → dSum (m + 1) (fun i => D.mul (a i) (v i j)) = D.zero) := by
  intro m
  induction m with
  | zero =>
    intro v
    refine ⟨fun i => if i = 0 then D.one else D.zero, ⟨0, Nat.zero_lt_succ 0, by simp [D.zero_ne_one.symm]⟩, ?_⟩
    intro j hj; exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    intro v
    -- Look at last coordinate j = m of the (m + 2) vectors v 0 .. v (m + 1)
    by_cases hall : ∀ i, i < m + 2 → v i m = D.zero
    · -- Coordinate m is zero for all vectors; apply IH to first m + 1 vectors on first m coords
      obtain ⟨a, ⟨i0, hi0_lt, hi0_ne⟩, ha_eq⟩ := ih v
      refine ⟨fun i => if i < m + 1 then a i else D.zero, ⟨i0, Nat.lt_succ_of_lt hi0_lt, by simp [hi0_lt, hi0_ne]⟩, ?_⟩
      intro j hj
      rw [dSum_succ (m + 1)]
      have hlast : ¬ (m + 1 < m + 1) := Nat.lt_irrefl _
      simp only [hlast, ↓reduceIte, d_zero_mul, d_add_zero]
      have hcongr : dSum (m + 1) (fun i => D.mul (if i < m + 1 then a i else D.zero) (v i j)) =
          dSum (m + 1) (fun i => D.mul (a i) (v i j)) :=
        dSum_congr (fun i hi => by simp [hi])
      rw [hcongr]
      by_cases hjm : j = m
      · subst hjm
        rw [dSum_congr (g := fun _ => D.zero) (fun i hi => by rw [hall i (Nat.lt_succ_of_lt hi), d_mul_zero])]
        exact dSum_const_zero _
      · exact ha_eq j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)
    · -- Some vector i0 has v i0 m ≠ 0
      have hex : ∃ i0, i0 < m + 2 ∧ v i0 m ≠ D.zero := by
        apply Classical.byContradiction
        intro hno; apply hall; intro i hi
        apply Classical.byContradiction; intro hne; exact hno ⟨i, hi, hne⟩
      obtain ⟨i0, hi0_lt, hi0_ne⟩ := hex
      -- Define m + 1 vectors w_k = v_{i0, m} * v_{skip k} - v_{skip k, m} * v_{i0}
      let skip : Nat → Nat := fun k => if k < i0 then k else k + 1
      let w : Nat → Nat → R := fun k j =>
        dSub (D.mul (v i0 m) (v (skip k) j)) (D.mul (v (skip k) m) (v i0 j))
      obtain ⟨b, ⟨k0, hk0_lt, hk0_ne⟩, hb_eq⟩ := ih w
      -- Reconstruct a on 0 .. m + 1:
      -- a (skip k) = b k * v i0 m,  a i0 = - ∑_{k < m + 1} b k * v (skip k) m
      let ai0 : R := D.neg (dSum (m + 1) (fun k => D.mul (b k) (v (skip k) m)))
      let a : Nat → R := fun i =>
        if i < i0 then D.mul (b i) (v i0 m)
        else if i = i0 then ai0
        else D.mul (b (i - 1)) (v i0 m)
      have ha_skip : ∀ k, k < m + 1 → a (skip k) = D.mul (b k) (v i0 m) := by
        intro k _
        simp only [a, skip]
        split
        · simp
        · rename_i hge
          have h1 : ¬ (k + 1 < i0) := by omega
          have h2 : ¬ (k + 1 = i0) := by omega
          simp [h1, h2]
      have ha_i0 : a i0 = ai0 := by simp [a, Nat.lt_irrefl]
      -- Split dSum (m + 2) g into g i0 + dSum (m + 1) (g ∘ skip)
      have hsplit : ∀ g : Nat → R,
          dSum (m + 2) g = D.add (g i0) (dSum (m + 1) (fun k => g (skip k))) := by
        intro g
        have hstep : ∀ n : Nat,
            dSum n g =
              if n ≤ i0 then dSum n (fun k => g (skip k))
              else D.add (g i0) (dSum (n - 1) (fun k => g (skip k))) := by
          intro n
          induction n with
          | zero => simp [dSum_zero]
          | succ n ihn =>
            by_cases hni : n + 1 ≤ i0
            · have hn1 : n ≤ i0 := Nat.le_of_succ_le hni
              have hnlt : n < i0 := hni
              simp only [hni, hn1, ↓reduceIte] at ihn ⊢
              rw [dSum_succ, ihn, dSum_succ]
              simp [skip, hnlt]
            · simp only [hni, ↓reduceIte]
              by_cases hneq : n = i0
              · subst hneq
                have hle : n ≤ n := Nat.le_refl n
                simp only [hle, ↓reduceIte] at ihn
                rw [dSum_succ, ihn, Nat.add_sub_cancel, D.add_comm]
              · have hngt : ¬ (n ≤ i0) := by omega
                have hge : ¬ (n - 1 < i0) := by omega
                simp only [hngt, ↓reduceIte] at ihn
                rw [dSum_succ, ihn]
                have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
                rw [hsub, dSum_succ]
                have hskipn : skip (n - 1) = n := by simp [skip, hge]; omega
                rw [hskipn, D.add_assoc]
        have h := hstep (m + 2)
        have hnot : ¬ (m + 2 ≤ i0) := by omega
        simp only [hnot, ↓reduceIte] at h
        exact h
      refine ⟨a, ?_, ?_⟩
      · refine ⟨skip k0, ?_, ?_⟩
        · simp only [skip]; split <;> omega
        · rw [ha_skip k0 hk0_lt]; exact d_mul_ne_zero hk0_ne hi0_ne
      · intro j hj
        rw [hsplit (fun i => D.mul (a i) (v i j))]
        rw [ha_i0]
        have hsum_skip : dSum (m + 1) (fun k => D.mul (a (skip k)) (v (skip k) j)) =
            dSum (m + 1) (fun k => D.mul (b k) (D.mul (v i0 m) (v (skip k) j))) :=
          dSum_congr (fun k hk => by rw [ha_skip k hk, D.mul_assoc])
        rw [hsum_skip]
        by_cases hjm : j = m
        · rw [hjm]
          simp only [ai0]
          rw [d_neg_mul, dSum_mul_right]
          have hrew : dSum (m + 1) (fun k => D.mul (b k) (D.mul (v i0 m) (v (skip k) m))) =
              dSum (m + 1) (fun k => D.mul (D.mul (b k) (v (skip k) m)) (v i0 m)) :=
            dSum_congr (fun k _ => by rw [D.mul_comm (v i0 m) (v (skip k) m), D.mul_assoc])
          rw [hrew]
          exact D.add_left_neg _
        · have hj' : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
          have hbj := hb_eq j hj'
          have hrew : dSum (m + 1) (fun k => D.mul (b k) (w k j)) =
              dSub (dSum (m + 1) (fun k => D.mul (b k) (D.mul (v i0 m) (v (skip k) j))))
                   (D.mul (dSum (m + 1) (fun k => D.mul (b k) (v (skip k) m))) (v i0 j)) := by
            rw [dSum_mul_right, ← dSum_sub]
            apply dSum_congr; intro k _
            simp only [w, dSub]
            rw [D.left_distrib, d_mul_neg, D.mul_assoc]
          rw [hrew] at hbj
          have heq := d_sub_eq_zero.mp hbj
          rw [heq]
          simp only [ai0]
          rw [d_neg_mul]
          exact D.add_left_neg _

/-- `R`-linear independence of `k` vectors `u 0, ..., u (k-1)` in `R^N`. -/
def DomLinIndep (k N : Nat) (u : Nat → Nat → R) : Prop :=
  ∀ c : Nat → R,
    (∀ j, j < N → dSum k (fun a => D.mul (c a) (u a j)) = D.zero) →
    (∀ a, a < k → c a = D.zero)

/-- Any `k` `R`-linearly independent vectors in `R^N` remain `R`-linearly independent
    when projected onto some `k` coordinate indices `idx : Nat → Nat` (all `< N`). -/
theorem exists_inj_proj :
    ∀ (k N : Nat) (u : Nat → Nat → R),
    DomLinIndep k N u →
    ∃ idx : Nat → Nat,
      (∀ t, t < k → idx t < N) ∧
      DomLinIndep k k (fun a t => u a (idx t)) := by
  intro k
  induction k with
  | zero =>
    intro N u _
    exact ⟨fun _ => 0, fun t ht => False.elim (Nat.not_lt_zero t ht),
           fun _ _ a ha => False.elim (Nat.not_lt_zero a ha)⟩
  | succ k ih =>
    intro N u hind
    -- First k vectors are also R-linearly independent
    have hind_pre : DomLinIndep k N u := by
      intro c hc a ha
      have hc' : ∀ j, j < N →
          dSum (k + 1) (fun i => D.mul (if i < k then c i else D.zero) (u i j)) = D.zero := by
        intro j hj
        rw [dSum_succ k]
        simp only [Nat.lt_irrefl, ↓reduceIte, d_zero_mul, d_add_zero]
        rw [dSum_congr (g := fun i => D.mul (c i) (u i j)) (fun i hi => by simp [hi])]
        exact hc j hj
      have h0 := hind (fun i => if i < k then c i else D.zero) hc' a (Nat.lt_succ_of_lt ha)
      simp only [ha, ↓reduceIte] at h0
      exact h0
    obtain ⟨idx, hidx_lt, hidx_ind⟩ := ih N u hind_pre
    -- The k+1 projected vectors in R^k are R-linearly dependent
    obtain ⟨c, ⟨a0, ha0_lt, ha0_ne⟩, hc_eq⟩ := exists_domain_dep k (fun a t => u a (idx t))
    -- Note c k ≠ 0, otherwise c 0..k-1 would contradict hidx_ind
    have hck_ne : c k ≠ D.zero := by
      intro hck0
      have hc_pre : ∀ t, t < k → dSum k (fun a => D.mul (c a) (u a (idx t))) = D.zero := by
        intro t ht
        have h := hc_eq t ht
        rw [dSum_succ k, hck0, d_zero_mul, d_add_zero] at h
        exact h
      have hall0 := hidx_ind c hc_pre
      by_cases ha0k : a0 = k
      · subst ha0k; exact ha0_ne hck0
      · exact ha0_ne (hall0 a0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha0_lt) ha0k))
    -- Full linear combination w j = ∑_{a < k+1} c a * u a j must be nonzero at some j* < N
    have hex_j : ∃ jstar, jstar < N ∧ dSum (k + 1) (fun a => D.mul (c a) (u a jstar)) ≠ D.zero := by
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ j, j < N → dSum (k + 1) (fun a => D.mul (c a) (u a j)) = D.zero := by
        intro j hj
        apply Classical.byContradiction
        intro hne; exact hno ⟨j, hj, hne⟩
      exact hck_ne (hind c hall0 k (Nat.lt_succ_self k))
    obtain ⟨jstar, hjstar_lt, hjstar_ne⟩ := hex_j
    let idx' : Nat → Nat := fun t => if t < k then idx t else jstar
    refine ⟨idx', ?_, ?_⟩
    · intro t ht
      simp only [idx']
      split
      · rename_i hlt; exact hidx_lt t hlt
      · exact hjstar_lt
    · intro d hd
      -- On first k coordinates idx t, ∑_{a < k+1} d a * u a (idx t) = 0
      have hd_pre : ∀ t, t < k → dSum (k + 1) (fun a => D.mul (d a) (u a (idx t))) = D.zero := by
        intro t ht
        have h := hd t (Nat.lt_succ_of_lt ht)
        have hrew : dSum (k + 1) (fun a => D.mul (d a) (u a (idx' t))) =
            dSum (k + 1) (fun a => D.mul (d a) (u a (idx t))) :=
          dSum_congr (fun a _ => by simp [idx', ht])
        rw [← hrew]; exact h
      -- Eliminate u k: ∑_{a < k} (c k * d a - d k * c a) * u a (idx t) = 0
      have helim : ∀ t, t < k →
          dSum k (fun a => D.mul (dSub (D.mul (c k) (d a)) (D.mul (d k) (c a))) (u a (idx t))) = D.zero := by
        intro t ht
        have h1 : D.mul (c k) (dSum (k + 1) (fun a => D.mul (d a) (u a (idx t)))) = D.zero := by
          rw [hd_pre t ht, d_mul_zero]
        have h2 : D.mul (d k) (dSum (k + 1) (fun a => D.mul (c a) (u a (idx t)))) = D.zero := by
          rw [hc_eq t ht, d_mul_zero]
        have hdiff : dSub (D.mul (c k) (dSum (k + 1) (fun a => D.mul (d a) (u a (idx t)))))
                          (D.mul (d k) (dSum (k + 1) (fun a => D.mul (c a) (u a (idx t))))) = D.zero := by
          rw [h1, h2]; exact d_add_right_neg D.zero
        rw [dSum_mul_left, dSum_mul_left, ← dSum_sub] at hdiff
        rw [dSum_succ k] at hdiff
        have hlast0 : dSub (D.mul (c k) (D.mul (d k) (u k (idx t))))
                           (D.mul (d k) (D.mul (c k) (u k (idx t)))) = D.zero := by
          rw [← D.mul_assoc, ← D.mul_assoc, D.mul_comm (c k) (d k)]
          exact d_add_right_neg _
        rw [hlast0, d_add_zero] at hdiff
        rw [← hdiff]
        apply dSum_congr; intro a _
        simp only [dSub]
        rw [d_right_distrib, d_neg_mul, D.mul_assoc, D.mul_assoc]
      have hprop : ∀ a, a < k + 1 → D.mul (c k) (d a) = D.mul (d k) (c a) := by
        intro a ha
        by_cases hak : a = k
        · subst hak; exact D.mul_comm (c a) (d a)
        · have ha' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) hak
          exact d_sub_eq_zero.mp (hidx_ind _ helim a ha')
      -- Evaluate at coordinate k (which is jstar): c k * 0 = d k * w(jstar)
      have hdk_eq : D.mul (d k) (dSum (k + 1) (fun a => D.mul (c a) (u a jstar))) = D.zero := by
        have hdj : dSum (k + 1) (fun a => D.mul (d a) (u a jstar)) = D.zero := by
          have h := hd k (Nat.lt_succ_self k)
          have hrew : dSum (k + 1) (fun a => D.mul (d a) (u a (idx' k))) =
              dSum (k + 1) (fun a => D.mul (d a) (u a jstar)) :=
            dSum_congr (fun a _ => by simp [idx', Nat.lt_irrefl])
          rw [← hrew]; exact h
        calc D.mul (d k) (dSum (k + 1) (fun a => D.mul (c a) (u a jstar)))
            = dSum (k + 1) (fun a => D.mul (D.mul (d k) (c a)) (u a jstar)) := by
                rw [dSum_mul_left]; exact dSum_congr (fun a _ => (D.mul_assoc _ _ _).symm)
          _ = dSum (k + 1) (fun a => D.mul (D.mul (c k) (d a)) (u a jstar)) :=
                dSum_congr (fun a ha => by rw [hprop a ha])
          _ = D.mul (c k) (dSum (k + 1) (fun a => D.mul (d a) (u a jstar))) := by
                rw [dSum_mul_left]; exact dSum_congr (fun a _ => D.mul_assoc _ _ _)
          _ = D.zero := by rw [hdj, d_mul_zero]
      have hdk0 : d k = D.zero := by
        rcases D.mul_eq_zero _ _ hdk_eq with h0 | hcontr
        · exact h0
        · exact False.elim (hjstar_ne hcontr)
      intro a ha
      have hprod0 : D.mul (c k) (d a) = D.zero := by
        rw [hprop a ha, hdk0, d_zero_mul]
      rcases D.mul_eq_zero _ _ hprod0 with hcontr | h0
      · exact False.elim (hck_ne hcontr)
      · exact h0

end DomainLinAlg

/-! ### Integral Domain Instances for Bounded Polynomials -/

section PolyDomains

variable {K : Type u} [F : CharZeroField K]

structure BPolyB (K : Type u) [CharZeroField K] where
  val : BPoly K
  bdd : Bounded val

theorem BPolyB.ext {a b : BPolyB K} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance instIDBPolyB : IntegralDomain (BPolyB K) where
  zero := ⟨bZero, ⟨0, 0, degXY_zero 0 0⟩⟩
  one := ⟨bOne, ⟨0, 0, degXY_one 0 0⟩⟩
  add a b := ⟨bAdd a.val b.val, by
    obtain ⟨dx1, dy1, h1⟩ := a.bdd
    obtain ⟨dx2, dy2, h2⟩ := b.bdd
    exact ⟨Nat.max dx1 dx2, Nat.max dy1 dy2, degXY_add h1 h2⟩⟩
  neg a := ⟨bNeg a.val, by
    obtain ⟨dx, dy, h⟩ := a.bdd
    exact ⟨dx, dy, degXY_neg h⟩⟩
  mul a b := ⟨bMul a.val b.val, by
    obtain ⟨dx1, dy1, h1⟩ := a.bdd
    obtain ⟨dx2, dy2, h2⟩ := b.bdd
    exact ⟨dx1 + dx2, dy1 + dy2, degXY_mul h1 h2⟩⟩
  add_assoc a b c := BPolyB.ext (bAdd_assoc a.val b.val c.val)
  add_comm a b := BPolyB.ext (bAdd_comm a.val b.val)
  zero_add a := BPolyB.ext (bZero_add a.val)
  add_left_neg a := BPolyB.ext (bAdd_left_neg a.val)
  mul_assoc a b c := BPolyB.ext (bMul_assoc a.val b.val c.val)
  mul_comm a b := BPolyB.ext (bMul_comm a.val b.val)
  one_mul a := BPolyB.ext (bOne_mul a.val)
  left_distrib a b c := BPolyB.ext (bMul_left_distrib a.val b.val c.val)
  zero_ne_one := by
    intro h
    have h0 : (bZero (K := K)) 0 0 = (bOne (K := K)) 0 0 := congrFun (congrFun (congrArg BPolyB.val h) 0) 0
    simp only [bZero, bOne] at h0
    exact F.zero_ne_one h0
  mul_eq_zero a b h := by
    have hv : bMul a.val b.val = bZero := congrArg BPolyB.val h
    rcases bMul_eq_zero a.bdd b.bdd hv with ha | hb
    · exact Or.inl (BPolyB.ext ha)
    · exact Or.inr (BPolyB.ext hb)

def polyXOne : PolyX K := fun i => if i = 0 then F.one else F.zero
def polyXAdd (p q : PolyX K) : PolyX K := fun i => F.add (p i) (q i)
def polyXNeg (p : PolyX K) : PolyX K := fun i => F.neg (p i)
def polyXMul (p q : PolyX K) : PolyX K :=
  fun i => finSum (i + 1) (fun a => F.mul (p a) (q (i - a)))

theorem embedX_inj {p q : PolyX K} (h : embedX p = embedX q) : p = q := by
  funext i
  have h0 := congrFun (congrFun h i) 0
  simp only [embedX, ↓reduceIte] at h0
  exact h0

theorem embedX_zero : embedX (polyXZero (K := K)) = bZero := by
  funext i j; simp [embedX, polyXZero, bZero]

theorem embedX_one : embedX (polyXOne (K := K)) = bOne := by
  funext i j; simp only [embedX, polyXOne, bOne]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

theorem embedX_add (p q : PolyX K) : embedX (polyXAdd p q) = bAdd (embedX p) (embedX q) := by
  funext i j; simp only [embedX, polyXAdd, bAdd]
  split
  · rfl
  · exact (F.zero_add F.zero).symm

theorem embedX_neg (p : PolyX K) : embedX (polyXNeg p) = bNeg (embedX p) := by
  funext i j; simp only [embedX, polyXNeg, bNeg]
  split
  · rfl
  · exact neg_zero.symm

theorem embedX_mul (p q : PolyX K) : embedX (polyXMul p q) = bMul (embedX p) (embedX q) := by
  funext i j
  simp only [embedX, polyXMul, bMul]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, finSum_succ 0, finSum_zero, F.zero_add, Nat.sub_zero]
  · simp only [hj, ↓reduceIte]
    symm
    rw [finSum_congr (g := fun _ => F.zero) (fun a _ => by
      rw [finSum_congr (g := fun _ => F.zero) (fun b _ => by
        by_cases hb : b = 0
        · subst hb; simp [hj, mul_zero]
        · simp [hb, zero_mul])]
      exact finSum_const_zero _)]
    exact finSum_const_zero _

structure PolyXB (K : Type u) [CharZeroField K] where
  val : PolyX K
  bdd : BoundedX val

theorem PolyXB.ext {a b : PolyXB K} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def PolyXB.toBPolyB (p : PolyXB K) : BPolyB K :=
  ⟨embedX p.val, by obtain ⟨d, hd⟩ := p.bdd; exact ⟨d, 0, degXY_embedX hd⟩⟩

instance instIDPolyXB : IntegralDomain (PolyXB K) where
  zero := ⟨polyXZero, ⟨0, fun _ _ => rfl⟩⟩
  one := ⟨polyXOne, ⟨0, fun i hi => by simp [polyXOne]; omega⟩⟩
  add a b := ⟨polyXAdd a.val b.val, by
    obtain ⟨d1, h1⟩ := a.bdd; obtain ⟨d2, h2⟩ := b.bdd
    refine ⟨Nat.max d1 d2, fun i hi => ?_⟩
    simp only [polyXAdd]
    rw [h1 i (Nat.lt_of_le_of_lt (Nat.le_max_left d1 d2) hi),
        h2 i (Nat.lt_of_le_of_lt (Nat.le_max_right d1 d2) hi), F.zero_add]⟩
  neg a := ⟨polyXNeg a.val, by
    obtain ⟨d, h⟩ := a.bdd
    exact ⟨d, fun i hi => by simp [polyXNeg, h i hi, neg_zero]⟩⟩
  mul a b := ⟨polyXMul a.val b.val, by
    obtain ⟨d1, h1⟩ := a.bdd; obtain ⟨d2, h2⟩ := b.bdd
    refine ⟨d1 + d2, fun i hi => ?_⟩
    have hdeg := degXY_mul (degXY_embedX h1) (degXY_embedX h2) i 0 (Or.inl hi)
    rw [← embedX_mul] at hdeg
    simpa [embedX] using hdeg⟩
  add_assoc a b c := PolyXB.ext (embedX_inj (by rw [embedX_add, embedX_add, embedX_add, embedX_add, bAdd_assoc]))
  add_comm a b := PolyXB.ext (embedX_inj (by rw [embedX_add, embedX_add, bAdd_comm]))
  zero_add a := PolyXB.ext (embedX_inj (by rw [embedX_add, embedX_zero, bZero_add]))
  add_left_neg a := PolyXB.ext (embedX_inj (by rw [embedX_add, embedX_neg, embedX_zero, bAdd_left_neg]))
  mul_assoc a b c := PolyXB.ext (embedX_inj (by rw [embedX_mul, embedX_mul, embedX_mul, embedX_mul, bMul_assoc]))
  mul_comm a b := PolyXB.ext (embedX_inj (by rw [embedX_mul, embedX_mul, bMul_comm]))
  one_mul a := PolyXB.ext (embedX_inj (by rw [embedX_mul, embedX_one, bOne_mul]))
  left_distrib a b c := PolyXB.ext (embedX_inj (by rw [embedX_mul, embedX_add, embedX_add, embedX_mul, embedX_mul, bMul_left_distrib]))
  zero_ne_one := by
    intro h
    have h0 : (polyXZero (K := K)) 0 = (polyXOne (K := K)) 0 := congrFun (congrArg PolyXB.val h) 0
    simp only [polyXZero, polyXOne, ↓reduceIte] at h0
    exact F.zero_ne_one h0
  mul_eq_zero a b h := by
    have hval : polyXMul a.val b.val = polyXZero := congrArg PolyXB.val h
    have hv : bMul (embedX a.val) (embedX b.val) = bZero := by
      rw [← embedX_mul, hval, embedX_zero]
    obtain ⟨d1, h1⟩ := a.bdd; obtain ⟨d2, h2⟩ := b.bdd
    rcases bMul_eq_zero ⟨d1, 0, degXY_embedX h1⟩ ⟨d2, 0, degXY_embedX h2⟩ hv with ha | hb
    · exact Or.inl (PolyXB.ext (embedX_inj (by rw [ha, embedX_zero])))
    · exact Or.inr (PolyXB.ext (embedX_inj (by rw [hb, embedX_zero])))

end PolyDomains

/-! ## Section 5: The Polynomial Wronskian Kernel Bound -/

section WronskianKernel

variable {K : Type u} [F : CharZeroField K]

def bFinSum (n : Nat) (f : Nat → BPoly K) : BPoly K :=
  fun i j => finSum n (fun k => f k i j)

theorem bFinSum_zero (f : Nat → BPoly K) : bFinSum 0 f = bZero := rfl

theorem bFinSum_succ (n : Nat) (f : Nat → BPoly K) :
    bFinSum (n + 1) f = bAdd (bFinSum n f) (f n) := rfl

theorem bFinSum_congr {n : Nat} {f g : Nat → BPoly K} (h : ∀ k, k < n → f k = g k) :
    bFinSum n f = bFinSum n g := by
  funext i j; exact finSum_congr (fun k hk => congrFun (congrFun (h k hk) i) j)

theorem bFinSum_const_zero (n : Nat) : bFinSum n (fun _ => bZero (K := K)) = bZero := by
  funext i j; exact finSum_const_zero n

theorem bFinSum_add (n : Nat) (f g : Nat → BPoly K) :
    bFinSum n (fun k => bAdd (f k) (g k)) = bAdd (bFinSum n f) (bFinSum n g) := by
  funext i j; exact finSum_add n (fun k => f k i j) (fun k => g k i j)

theorem bFinSum_sub (n : Nat) (f g : Nat → BPoly K) :
    bFinSum n (fun k => bSub (f k) (g k)) = bSub (bFinSum n f) (bFinSum n g) := by
  funext i j; exact finSum_sub n (fun k => f k i j) (fun k => g k i j)

theorem bFinSum_mul_left (a : BPoly K) (n : Nat) (f : Nat → BPoly K) :
    bMul a (bFinSum n f) = bFinSum n (fun k => bMul a (f k)) := by
  induction n with
  | zero => exact bMul_zero a
  | succ k ih => rw [bFinSum_succ, bMul_left_distrib, ih, bFinSum_succ]

theorem bFinSum_mul_right (n : Nat) (f : Nat → BPoly K) (a : BPoly K) :
    bMul (bFinSum n f) a = bFinSum n (fun k => bMul (f k) a) := by
  rw [bMul_comm, bFinSum_mul_left]
  exact bFinSum_congr (fun k _ => bMul_comm a (f k))

theorem bDy_bFinSum (n : Nat) (f : Nat → BPoly K) :
    bDy (bFinSum n f) = bFinSum n (fun k => bDy (f k)) := by
  induction n with
  | zero => funext i j; simp only [bDy, bFinSum_zero, bZero]; exact mul_zero _
  | succ k ih => rw [bFinSum_succ, bDy_add, ih, bFinSum_succ]

theorem bounded_bFinSum (n : Nat) (f : Nat → BPoly K) (h : ∀ t, t < n → Bounded (f t)) :
    Bounded (bFinSum n f) := by
  induction n with
  | zero => exact ⟨0, 0, degXY_zero 0 0⟩
  | succ k ih =>
    rw [bFinSum_succ]
    obtain ⟨dx1, dy1, h1⟩ := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    obtain ⟨dx2, dy2, h2⟩ := h k (Nat.lt_succ_self k)
    exact ⟨Nat.max dx1 dx2, Nat.max dy1 dy2, degXY_add h1 h2⟩

theorem dSum_BPolyB_val (n : Nat) (f : Nat → BPolyB K) :
    (dSum n f).val = bFinSum n (fun k => (f k).val) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [dSum_succ, bFinSum_succ]
    change bAdd (dSum k f).val (f k).val = bAdd (bFinSum k fun k => (f k).val) (f k).val
    rw [ih]

/-- The certificate differential operator in polynomial form:
    `L_op q My r m w j = q * D_y(w_j) - (r - 1) * (D_y q) * w_j + ∑_{k < m} w_k * My_{k, j}`. -/
def L_op (q : BPoly K) (My : Nat → Nat → BPoly K) (r m : Nat)
    (w : Nat → BPoly K) (j : Nat) : BPoly K :=
  bAdd
    (bSub (bMul q (bDy (w j))) (bMul (bSmul (F.natCast (r - 1)) (bDy q)) (w j)))
    (bFinSum m (fun k => bMul (w k) (My k j)))

theorem L_op_add (q : BPoly K) (My : Nat → Nat → BPoly K) (r m : Nat)
    (w1 w2 : Nat → BPoly K) (j : Nat) :
    L_op q My r m (fun k => bAdd (w1 k) (w2 k)) j =
    bAdd (L_op q My r m w1 j) (L_op q My r m w2 j) := by
  simp only [L_op, bDy_add, bMul_left_distrib, bSub_eq_add_neg]
  have hsum : bFinSum m (fun k => bMul (bAdd (w1 k) (w2 k)) (My k j)) =
      bAdd (bFinSum m (fun k => bMul (w1 k) (My k j)))
           (bFinSum m (fun k => bMul (w2 k) (My k j))) := by
    rw [← bFinSum_add]
    exact bFinSum_congr (fun k _ => bMul_right_distrib _ _ _)
  rw [hsum]
  funext ix iy
  simp only [bAdd, bNeg]
  rw [neg_add]
  -- Rearrange 6-term sum
  have h4 : ∀ a1 a2 b1 b2 : K,
      F.add (F.add a1 a2) (F.add b1 b2) = F.add (F.add a1 b1) (F.add a2 b2) := by
    intro a1 a2 b1 b2
    calc F.add (F.add a1 a2) (F.add b1 b2)
        = F.add a1 (F.add a2 (F.add b1 b2)) := F.add_assoc _ _ _
      _ = F.add a1 (F.add b1 (F.add a2 b2)) := by
          rw [← F.add_assoc a2, F.add_comm a2 b1, F.add_assoc]
      _ = F.add (F.add a1 b1) (F.add a2 b2) := (F.add_assoc _ _ _).symm
  rw [h4 (bMul q (bDy (w1 j)) ix iy) (bMul q (bDy (w2 j)) ix iy)]
  exact h4 _ _ _ _

theorem L_op_bFinSum (q : BPoly K) (My : Nat → Nat → BPoly K) (r m n : Nat)
    (W : Nat → Nat → BPoly K) (j : Nat) :
    L_op q My r m (fun k => bFinSum n (fun a => W a k)) j =
    bFinSum n (fun a => L_op q My r m (W a) j) := by
  induction n with
  | zero =>
    simp only [L_op, bFinSum_zero]
    have hdy0 : bDy (bZero (K := K)) = bZero := by funext i j; simp [bDy, bZero, mul_zero]
    rw [hdy0, bMul_zero, bMul_zero, bSub_eq_add_neg]
    have hneg0 : bNeg (bZero (K := K)) = bZero := by funext i j; exact neg_zero
    rw [hneg0, bZero_add]
    have hsum0 : bFinSum m (fun k => bMul bZero (My k j)) = bZero := by
      rw [bFinSum_congr (g := fun _ => bZero) (fun k _ => bZero_mul _)]
      exact bFinSum_const_zero m
    rw [hsum0, bZero_add]
  | succ k ih =>
    have hfun : (fun l => bFinSum (k + 1) (fun a => W a l)) =
        (fun l => bAdd (bFinSum k (fun a => W a l)) (W k l)) := rfl
    rw [hfun, L_op_add, ih, bFinSum_succ]

/-- Leibniz rule for `L_op`: `L_op(a * w) = q * (D_y a) * w + a * L_op(w)`. -/
theorem L_op_smul (q : BPoly K) (My : Nat → Nat → BPoly K) (r m : Nat)
    (a : BPoly K) (w : Nat → BPoly K) (j : Nat) :
    L_op q My r m (fun k => bMul a (w k)) j =
    bAdd (bMul (bMul q (bDy a)) (w j)) (bMul a (L_op q My r m w j)) := by
  simp only [L_op, bDy_mul, bMul_left_distrib, bSub_eq_add_neg, bMul_neg]
  have h1 : bMul q (bMul (bDy a) (w j)) = bMul (bMul q (bDy a)) (w j) := (bMul_assoc _ _ _).symm
  have h2 : bMul q (bMul a (bDy (w j))) = bMul a (bMul q (bDy (w j))) := by
    rw [← bMul_assoc, bMul_comm q a, bMul_assoc]
  have h3 : bMul (bSmul (F.natCast (r - 1)) (bDy q)) (bMul a (w j)) =
      bMul a (bMul (bSmul (F.natCast (r - 1)) (bDy q)) (w j)) := by
    rw [← bMul_assoc, bMul_comm _ a, bMul_assoc]
  have h4 : bFinSum m (fun k => bMul (bMul a (w k)) (My k j)) =
      bMul a (bFinSum m (fun k => bMul (w k) (My k j))) := by
    rw [bFinSum_mul_left]
    exact bFinSum_congr (fun k _ => bMul_assoc _ _ _)
  rw [h1, h2, h3, h4, bAdd_assoc, bAdd_assoc, ← bAdd_assoc (bMul a (bMul q (bDy (w j))))]

/-- Polynomial Wronskian Lemma (zero fractions!):
    Any `m + 1` bounded solutions of `L_op q My r m w = 0` are linearly dependent over `PolyXB K`. -/
theorem wronskian_dep_polyX (q : BPoly K) (hq_b : Bounded q) (hq_ne : q ≠ bZero)
    (My : Nat → Nat → BPoly K) (r m : Nat)
    (W : Nat → Nat → BPolyB K)
    (hker : ∀ a, a < m + 1 → ∀ j, j < m → L_op q My r m (fun k => (W a k).val) j = bZero) :
    ∃ p : Nat → PolyXB K,
      (∃ a, a < m + 1 ∧ p a ≠ (instIDPolyXB).zero) ∧
      (∀ j, j < m → bFinSum (m + 1) (fun a => bMul (embedX (p a).val) (W a j).val) = bZero) := by
  -- Helper: minimal-support relation over BPolyB K
  -- By exists_domain_dep over BPolyB K, there exists a nontrivial relation on ≤ m + 1 vectors.
  have hex_rel : ∃ n, n ≤ m + 1 ∧
      ∃ (idx : Nat → Nat) (c : Nat → BPolyB K),
        (∀ t, t < n → idx t < m + 1) ∧
        (∀ t1 t2, t1 < n → t2 < n → idx t1 = idx t2 → t1 = t2) ∧
        (∀ t, t < n → c t ≠ (instIDBPolyB).zero) ∧
        0 < n ∧
        (∀ j, j < m → bFinSum n (fun t => bMul (c t).val (W (idx t) j).val) = bZero) := by
    obtain ⟨c0, ⟨a0, ha0_lt, ha0_ne⟩, hc0_eq⟩ := exists_domain_dep (R := BPolyB K) m (fun a j => W a j)
    -- Extract the subset of indices where c0 a ≠ 0 by induction on a bound N
    have hfilter : ∀ N : Nat,
        ∃ (n : Nat) (idx : Nat → Nat),
          n ≤ N ∧
          (∀ t, t < n → idx t < N ∧ c0 (idx t) ≠ (instIDBPolyB).zero) ∧
          (∀ t1 t2, t1 < n → t2 < n → idx t1 = idx t2 → t1 = t2) ∧
          (∀ j, j < m → bFinSum n (fun t => bMul (c0 (idx t)).val (W (idx t) j).val) =
                        bFinSum N (fun a => bMul (c0 a).val (W a j).val)) ∧
          ((∃ a, a < N ∧ c0 a ≠ (instIDBPolyB).zero) → 0 < n) := by
      intro N
      induction N with
      | zero =>
        exact ⟨0, fun _ => 0, Nat.le_refl 0,
               fun _ ht => False.elim (Nat.not_lt_zero _ ht),
               fun _ _ ht1 _ _ => False.elim (Nat.not_lt_zero _ ht1),
               fun _ _ => rfl,
               fun ⟨a, ha, _⟩ => False.elim (Nat.not_lt_zero a ha)⟩
      | succ N ihN =>
        obtain ⟨n, idx, hn_le, hidx_prop, hidx_inj, hsum_eq, hpos⟩ := ihN
        by_cases hN0 : c0 N = (instIDBPolyB).zero
        · refine ⟨n, idx, Nat.le_succ_of_le hn_le,
                  fun t ht => ⟨Nat.lt_succ_of_lt (hidx_prop t ht).1, (hidx_prop t ht).2⟩,
                  hidx_inj, ?_, ?_⟩
          · intro j hj
            rw [hsum_eq j hj, bFinSum_succ N, hN0]
            change bFinSum N _ = bAdd (bFinSum N _) (bMul bZero _)
            rw [bZero_mul, bAdd_zero]
          · intro ⟨a, ha, hne⟩
            by_cases haN : a = N
            · subst haN; exact False.elim (hne hN0)
            · exact hpos ⟨a, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) haN, hne⟩
        · refine ⟨n + 1, fun t => if t < n then idx t else N, Nat.succ_le_succ hn_le, ?_, ?_, ?_, fun _ => Nat.zero_lt_succ n⟩
          · intro t ht
            by_cases htn : t < n
            · simp only [htn, ↓reduceIte]; exact ⟨Nat.lt_succ_of_lt (hidx_prop t htn).1, (hidx_prop t htn).2⟩
            · simp only [htn, ↓reduceIte]; exact ⟨Nat.lt_succ_self N, hN0⟩
          · intro t1 t2 ht1 ht2 heq
            by_cases h1 : t1 < n <;> by_cases h2 : t2 < n
            · simp only [h1, h2, ↓reduceIte] at heq; exact hidx_inj t1 t2 h1 h2 heq
            · simp only [h1, h2, ↓reduceIte] at heq
              have := (hidx_prop t1 h1).1; omega
            · simp only [h1, h2, ↓reduceIte] at heq
              have := (hidx_prop t2 h2).1; omega
            · omega
          · intro j hj
            rw [bFinSum_succ n, bFinSum_succ N]
            simp only [Nat.lt_irrefl, ↓reduceIte]
            congr 1
            rw [← hsum_eq j hj]
            exact bFinSum_congr (fun t ht => by simp [ht])
    obtain ⟨n, idx, hn_le, hidx_prop, hidx_inj, hsum_eq, hpos⟩ := hfilter (m + 1)
    refine ⟨n, hn_le, idx, fun t => c0 (idx t), fun t ht => (hidx_prop t ht).1, hidx_inj,
            fun t ht => (hidx_prop t ht).2, hpos ⟨a0, ha0_lt, ha0_ne⟩, ?_⟩
    intro j hj
    rw [hsum_eq j hj]
    have h := hc0_eq j hj
    have hv := congrArg BPolyB.val h
    rw [dSum_BPolyB_val] at hv
    exact hv
  -- Pick minimal n ≥ 1 with such an injective-index relation using Nat strong induction
  have hmin : ∀ (n : Nat),
      (∃ (idx : Nat → Nat) (c : Nat → BPolyB K),
        (∀ t, t < n → idx t < m + 1) ∧
        (∀ t1 t2, t1 < n → t2 < n → idx t1 = idx t2 → t1 = t2) ∧
        (∀ t, t < n → c t ≠ (instIDBPolyB).zero) ∧
        0 < n ∧
        (∀ j, j < m → bFinSum n (fun t => bMul (c t).val (W (idx t) j).val) = bZero)) →
      ∃ (n0 : Nat) (idx : Nat → Nat) (c : Nat → BPolyB K),
        (∀ t, t < n0 → idx t < m + 1) ∧
        (∀ t1 t2, t1 < n0 → t2 < n0 → idx t1 = idx t2 → t1 = t2) ∧
        (∀ t, t < n0 → c t ≠ (instIDBPolyB).zero) ∧
        0 < n0 ∧
        (∀ j, j < m → bFinSum n0 (fun t => bMul (c t).val (W (idx t) j).val) = bZero) ∧
        (∀ (k : Nat) (idx' : Nat → Nat) (c' : Nat → BPolyB K),
          k < n0 → 0 < k → (∀ t, t < k → idx' t < m + 1) →
          (∀ t1 t2, t1 < k → t2 < k → idx' t1 = idx' t2 → t1 = t2) →
          (∀ t, t < k → c' t ≠ (instIDBPolyB).zero) →
          ¬ (∀ j, j < m → bFinSum k (fun t => bMul (c' t).val (W (idx' t) j).val) = bZero)) := by
    intro n
    refine Nat.strongRecOn n (fun n ih hex => ?_)
    by_cases hsmaller : ∃ k, k < n ∧
        ∃ (idx' : Nat → Nat) (c' : Nat → BPolyB K),
          (∀ t, t < k → idx' t < m + 1) ∧
          (∀ t1 t2, t1 < k → t2 < k → idx' t1 = idx' t2 → t1 = t2) ∧
          (∀ t, t < k → c' t ≠ (instIDBPolyB).zero) ∧
          0 < k ∧
          (∀ j, j < m → bFinSum k (fun t => bMul (c' t).val (W (idx' t) j).val) = bZero)
    · obtain ⟨k, hkn, hkx⟩ := hsmaller
      exact ih k hkn hkx
    · obtain ⟨idx, c, h1, h1i, h2, h3, h4⟩ := hex
      refine ⟨n, idx, c, h1, h1i, h2, h3, h4, ?_⟩
      intro k idx' c' hkn hk0 hi' hi'i hc' hrel'
      exact hsmaller ⟨k, hkn, idx', c', hi', hi'i, hc', hk0, hrel'⟩
  obtain ⟨n_init, _, hex_init⟩ := hex_rel
  obtain ⟨n0, idx, c, hidx_lt, hidx_inj, hc_ne, hn0_pos, hrel, hminimality⟩ := hmin n_init hex_init
  have hdy_rel : ∀ j, j < m →
      bFinSum n0 (fun t => bMul (bDy (c t).val) (W (idx t) j).val) = bZero := by
    intro j hj
    have hL0 : L_op q My r m (fun k => bFinSum n0 (fun t => bMul (c t).val (W (idx t) k).val)) j = bZero := by
      simp only [L_op]
      rw [hrel j hj]
      have hdy0 : bDy (bZero (K := K)) = bZero := by funext ix iy; simp [bDy, bZero, mul_zero]
      rw [hdy0, bMul_zero, bMul_zero, bSub_eq_add_neg]
      have hneg0 : bNeg (bZero (K := K)) = bZero := by funext ix iy; exact neg_zero
      rw [hneg0, bZero_add]
      rw [bFinSum_congr (g := fun _ => bZero) (fun k hk => by rw [hrel k hk, bZero_mul])]
      rw [bFinSum_const_zero, bZero_add]
    rw [L_op_bFinSum] at hL0
    have hL1 : bFinSum n0 (fun t => L_op q My r m (fun k => bMul (c t).val (W (idx t) k).val) j) =
        bMul q (bFinSum n0 (fun t => bMul (bDy (c t).val) (W (idx t) j).val)) := by
      rw [bFinSum_mul_left]
      apply bFinSum_congr; intro t ht
      rw [L_op_smul, hker (idx t) (hidx_lt t ht) j hj, bMul_zero, bAdd_zero, bMul_assoc]
    rw [hL1] at hL0
    have hsum_bdd : Bounded (bFinSum n0 (fun t => bMul (bDy (c t).val) (W (idx t) j).val)) :=
      bounded_bFinSum n0 _ (fun t _ => by
        obtain ⟨dxc, dyc, hc⟩ := (c t).bdd
        obtain ⟨dxw, dyw, hw⟩ := (W (idx t) j).bdd
        exact ⟨dxc + dxw, (dyc - 1) + dyw, degXY_mul (degXY_dy hc) hw⟩)
    rcases bMul_eq_zero hq_b hsum_bdd hL0 with hq0 | hres
    · exact False.elim (hq_ne hq0)
    · exact hres
  have hwronsk : ∀ t, t < n0 →
      bMul (c 0).val (bDy (c t).val) = bMul (bDy (c 0).val) (c t).val := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact bMul_comm _ _
    · apply Classical.byContradiction
      intro hne_w
      let d_coeff : Nat → BPolyB K := fun s =>
        ⟨bSub (bMul (c 0).val (bDy (c (s + 1)).val)) (bMul (bDy (c 0).val) (c (s + 1)).val), by
          obtain ⟨dx0, dy0, h0⟩ := (c 0).bdd
          obtain ⟨dxs, dys, hs⟩ := (c (s + 1)).bdd
          exact ⟨Nat.max (dx0 + dxs) (dx0 + dxs), Nat.max (dy0 + (dys - 1)) ((dy0 - 1) + dys),
                 degXY_sub (degXY_mul h0 (degXY_dy hs)) (degXY_mul (degXY_dy h0) hs)⟩⟩
      have hd_rel : ∀ j, j < m →
          bFinSum (n0 - 1) (fun s => bMul (d_coeff s).val (W (idx (s + 1)) j).val) = bZero := by
        intro j hj
        have h1 : bMul (c 0).val (bFinSum n0 (fun s => bMul (bDy (c s).val) (W (idx s) j).val)) = bZero := by
          rw [hdy_rel j hj, bMul_zero]
        have h2 : bMul (bDy (c 0).val) (bFinSum n0 (fun s => bMul (c s).val (W (idx s) j).val)) = bZero := by
          rw [hrel j hj, bMul_zero]
        have hsub : bSub (bMul (c 0).val (bFinSum n0 (fun s => bMul (bDy (c s).val) (W (idx s) j).val)))
                         (bMul (bDy (c 0).val) (bFinSum n0 (fun s => bMul (c s).val (W (idx s) j).val))) = bZero := by
          rw [h1, h2]; funext ix iy; exact sub_self F.zero
        rw [bFinSum_mul_left, bFinSum_mul_left, ← bFinSum_sub] at hsub
        have hn0_eq : n0 = (n0 - 1) + 1 := (Nat.sub_add_cancel hn0_pos).symm
        rw [hn0_eq] at hsub
        have hsplit0 : ∀ g : Nat → BPoly K,
            bFinSum ((n0 - 1) + 1) g = bAdd (g 0) (bFinSum (n0 - 1) (fun s => g (s + 1))) := by
          intro g; funext ix iy; exact finSum_split_succ (n0 - 1) (fun s => g s ix iy)
        rw [hsplit0] at hsub
        have hterm0 : bSub (bMul (c 0).val (bMul (bDy (c 0).val) (W (idx 0) j).val))
                           (bMul (bDy (c 0).val) (bMul (c 0).val (W (idx 0) j).val)) = bZero := by
          rw [← bMul_assoc, ← bMul_assoc, bMul_comm (c 0).val (bDy (c 0).val)]
          funext ix iy; exact sub_self _
        rw [hterm0, bZero_add] at hsub
        rw [← hsub]
        apply bFinSum_congr; intro s _
        simp only [d_coeff, bSub_eq_add_neg, bMul_right_distrib, bNeg_mul, bMul_assoc]
      have hd_ne_ex : ∃ s, s < n0 - 1 ∧ d_coeff s ≠ (instIDBPolyB).zero := by
        refine ⟨t - 1, by omega, ?_⟩
        intro hz
        have hv : (d_coeff (t - 1)).val = bZero := congrArg BPolyB.val hz
        apply hne_w
        have hts : t - 1 + 1 = t := by omega
        simp only [d_coeff, hts] at hv
        funext ix iy
        exact sub_eq_zero.mp (congrFun (congrFun hv ix) iy)
      have hfilt : ∀ N : Nat,
          ∃ (k : Nat) (jdx : Nat → Nat),
            k ≤ N ∧
            (∀ u, u < k → jdx u < N ∧ d_coeff (jdx u) ≠ (instIDBPolyB).zero) ∧
            (∀ u1 u2, u1 < k → u2 < k → jdx u1 = jdx u2 → u1 = u2) ∧
            (∀ j, j < m → bFinSum k (fun u => bMul (d_coeff (jdx u)).val (W (idx (jdx u + 1)) j).val) =
                          bFinSum N (fun s => bMul (d_coeff s).val (W (idx (s + 1)) j).val)) ∧
            ((∃ s, s < N ∧ d_coeff s ≠ (instIDBPolyB).zero) → 0 < k) := by
        intro N
        induction N with
        | zero =>
          exact ⟨0, fun _ => 0, Nat.le_refl 0,
                 fun _ hu => False.elim (Nat.not_lt_zero _ hu),
                 fun _ _ hu1 _ _ => False.elim (Nat.not_lt_zero _ hu1),
                 fun _ _ => rfl,
                 fun ⟨s, hs, _⟩ => False.elim (Nat.not_lt_zero s hs)⟩
        | succ N ihN =>
          obtain ⟨k, jdx, hk_le, hjdx_p, hjdx_i, hse, hpos⟩ := ihN
          by_cases hN0 : d_coeff N = (instIDBPolyB).zero
          · refine ⟨k, jdx, Nat.le_succ_of_le hk_le,
                    fun u hu => ⟨Nat.lt_succ_of_lt (hjdx_p u hu).1, (hjdx_p u hu).2⟩,
                    hjdx_i, ?_, ?_⟩
            · intro j hj
              rw [hse j hj, bFinSum_succ N, hN0]
              change bFinSum N _ = bAdd (bFinSum N _) (bMul bZero _)
              rw [bZero_mul, bAdd_zero]
            · intro ⟨s, hs, hne⟩
              by_cases hsN : s = N
              · subst hsN; exact False.elim (hne hN0)
              · exact hpos ⟨s, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) hsN, hne⟩
          · refine ⟨k + 1, fun u => if u < k then jdx u else N, Nat.succ_le_succ hk_le, ?_, ?_, ?_, fun _ => Nat.zero_lt_succ k⟩
            · intro u hu
              by_cases huk : u < k
              · simp only [huk, ↓reduceIte]; exact ⟨Nat.lt_succ_of_lt (hjdx_p u huk).1, (hjdx_p u huk).2⟩
              · simp only [huk, ↓reduceIte]; exact ⟨Nat.lt_succ_self N, hN0⟩
            · intro u1 u2 hu1 hu2 heq
              by_cases h1 : u1 < k <;> by_cases h2 : u2 < k
              · simp only [h1, h2, ↓reduceIte] at heq; exact hjdx_i u1 u2 h1 h2 heq
              · simp only [h1, h2, ↓reduceIte] at heq; have := (hjdx_p u1 h1).1; omega
              · simp only [h1, h2, ↓reduceIte] at heq; have := (hjdx_p u2 h2).1; omega
              · omega
            · intro j hj
              rw [bFinSum_succ k, bFinSum_succ N]
              simp only [Nat.lt_irrefl, ↓reduceIte]
              congr 1
              rw [← hse j hj]
              exact bFinSum_congr (fun u hu => by simp [hu])
      obtain ⟨k, jdx, hk_le, hjdx_p, hjdx_i, hse, hpos⟩ := hfilt (n0 - 1)
      exact hminimality k (fun u => idx (jdx u + 1)) (fun u => d_coeff (jdx u))
        (by omega) (hpos hd_ne_ex)
        (fun u hu => hidx_lt (jdx u + 1) (by have := (hjdx_p u hu).1; omega))
        (fun u1 u2 hu1 hu2 heq =>
          have h1 := hidx_inj (jdx u1 + 1) (jdx u2 + 1)
            (by have := (hjdx_p u1 hu1).1; omega)
            (by have := (hjdx_p u2 hu2).1; omega) heq
          hjdx_i u1 u2 hu1 hu2 (by omega))
        (fun u hu => (hjdx_p u hu).2)
        (fun j hj => by rw [hse j hj, hd_rel j hj])
  -- Now use bDy_ratio_const on each t < n0 to extract la_t, lb_t in PolyXB K
  have hc0_ne_val : (c 0).val ≠ bZero := fun h => hc_ne 0 hn0_pos (BPolyB.ext h)
  -- Uniform denominator: extract the leading y-coefficient la0 of c 0 ONCE, and lb t for each t!
  -- Actually bDy_ratio_const gives la_t, lb_t for each t; since all share c 0, we can just take
  -- L = ∏_{t < n0} la_t and P_t = lb_t * ∏_{s ≠ t} la_s! Even simpler: by induction on t, build
  -- common denominator L_k ≠ 0 and numerators P_t with embedX L_k * c t = embedX P_t * c 0!
  have hcommon : ∀ k, k ≤ n0 →
      ∃ (L : PolyXB K) (P : Nat → PolyXB K),
        L ≠ (instIDPolyXB).zero ∧
        (∀ t, t < k → bMul (embedX L.val) (c t).val = bMul (embedX (P t).val) (c 0).val) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨(instIDPolyXB).one, fun _ => (instIDPolyXB).zero,
             (instIDPolyXB).zero_ne_one.symm, fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
    | succ k ihk =>
      obtain ⟨L, P, hL_ne, hLP⟩ := ihk (Nat.le_of_succ_le hk)
      obtain ⟨la, lb, hla_b, hlb_b, hla_ne, hratio⟩ :=
        bDy_ratio_const (c 0).bdd (c k).bdd hc0_ne_val (hwronsk k hk)
      let La : PolyXB K := ⟨la, hla_b⟩
      let Lb : PolyXB K := ⟨lb, hlb_b⟩
      have hLa_ne : La ≠ (instIDPolyXB).zero := fun h => hla_ne (congrArg PolyXB.val h)
      refine ⟨(instIDPolyXB).mul L La,
              fun t => if t < k then (instIDPolyXB).mul (P t) La else (instIDPolyXB).mul L Lb,
              d_mul_ne_zero hL_ne hLa_ne, ?_⟩
      intro t ht
      by_cases htk : t < k
      · simp only [htk, ↓reduceIte]
        change bMul (embedX (polyXMul L.val La.val)) (c t).val =
               bMul (embedX (polyXMul (P t).val La.val)) (c 0).val
        rw [embedX_mul, embedX_mul, bMul_comm (embedX L.val) (embedX La.val),
            bMul_assoc, hLP t htk, ← bMul_assoc, bMul_comm (embedX La.val) (embedX (P t).val), bMul_assoc]
      · have hteq : t = k := by omega
        subst hteq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        change bMul (embedX (polyXMul L.val La.val)) (c t).val =
               bMul (embedX (polyXMul L.val Lb.val)) (c 0).val
        rw [embedX_mul, embedX_mul, bMul_assoc, hratio, ← bMul_assoc]
  obtain ⟨L, P, hL_ne, hLP⟩ := hcommon n0 (Nat.le_refl n0)
  -- Show P 0 ≠ 0 (since L * c 0 = P 0 * c 0 and c 0 ≠ 0, L ≠ 0)
  have hP0_ne : P 0 ≠ (instIDPolyXB).zero := by
    intro h0
    have h := hLP 0 hn0_pos
    rw [h0] at h
    change bMul (embedX L.val) (c 0).val = bMul (embedX polyXZero) (c 0).val at h
    rw [embedX_zero, bZero_mul] at h
    obtain ⟨dL, hdL⟩ := L.bdd
    rcases bMul_eq_zero ⟨dL, 0, degXY_embedX hdL⟩ (c 0).bdd h with hL0 | hc0
    · exact hL_ne (PolyXB.ext (embedX_inj (by rw [hL0]; exact embedX_zero.symm)))
    · exact hc0_ne_val hc0
  -- Cancel c 0 from ∑_{t < n0} P t * W (idx t) = 0!
  have hP_rel : ∀ j, j < m →
      bFinSum n0 (fun t => bMul (embedX (P t).val) (W (idx t) j).val) = bZero := by
    intro j hj
    have hmul : bMul (c 0).val (bFinSum n0 (fun t => bMul (embedX (P t).val) (W (idx t) j).val)) = bZero := by
      rw [bFinSum_mul_left]
      have hrew : bFinSum n0 (fun t => bMul (c 0).val (bMul (embedX (P t).val) (W (idx t) j).val)) =
          bMul (embedX L.val) (bFinSum n0 (fun t => bMul (c t).val (W (idx t) j).val)) := by
        rw [bFinSum_mul_left]
        apply bFinSum_congr; intro t ht
        rw [← bMul_assoc, bMul_comm (c 0).val (embedX (P t).val), ← hLP t ht, bMul_assoc]
      rw [hrew, hrel j hj, bMul_zero]
    have hsum_bdd : Bounded (bFinSum n0 (fun t => bMul (embedX (P t).val) (W (idx t) j).val)) :=
      bounded_bFinSum n0 _ (fun t _ => by
        obtain ⟨dp, hdp⟩ := (P t).bdd
        obtain ⟨dxw, dyw, hw⟩ := (W (idx t) j).bdd
        exact ⟨dp + dxw, 0 + dyw, degXY_mul (degXY_embedX hdp) hw⟩)
    rcases bMul_eq_zero (c 0).bdd hsum_bdd hmul with hc0 | hres
    · exact False.elim (hc0_ne_val hc0)
    · exact hres
  -- Map back from t < n0 to a < m + 1 using injectivity of idx!
  let p : Nat → PolyXB K := fun a =>
    if h : ∃ t, t < n0 ∧ idx t = a then P (Classical.choose h) else (instIDPolyXB).zero
  have hp_idx : ∀ t, t < n0 → p (idx t) = P t := by
    intro t ht
    have hex : ∃ t', t' < n0 ∧ idx t' = idx t := ⟨t, ht, rfl⟩
    simp only [p, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq := hidx_inj _ t hch.1 ht hch.2
    rw [heq]
  refine ⟨p, ⟨idx 0, hidx_lt 0 hn0_pos, by rw [hp_idx 0 hn0_pos]; exact hP0_ne⟩, ?_⟩
  intro j hj
  -- Show bFinSum (m + 1) (fun a => embedX (p a) * W a j) = bFinSum n0 (fun t => embedX (P t) * W (idx t) j)
  have hreidx : ∀ (N : Nat) (g : Nat → BPoly K),
      (∀ a, a < N → (¬ ∃ t, t < n0 ∧ idx t = a) → g a = bZero) →
      (∀ t, t < n0 → idx t < N) →
      bFinSum N g = bFinSum n0 (fun t => g (idx t)) := by
    intro N g hg0 hltN
    -- Induction on n0! No, simpler: prove for any k ≤ n0, splitting idx (k-1) out!
    have haux : ∀ k, k ≤ n0 →
        ∀ (g : Nat → BPoly K),
        (∀ a, a < N → (¬ ∃ t, t < k ∧ idx t = a) → g a = bZero) →
        bFinSum N g = bFinSum k (fun t => g (idx t)) := by
      intro k hk
      induction k with
      | zero =>
        intro g hg0'
        rw [bFinSum_zero]
        rw [bFinSum_congr (g := fun _ => bZero) (fun a ha => hg0' a ha (fun ⟨t, ht, _⟩ => Nat.not_lt_zero t ht))]
        exact bFinSum_const_zero N
      | succ k ihk =>
        intro g hg0'
        let g' : Nat → BPoly K := fun a => if a = idx k then bZero else g a
        have hg_split : bFinSum N g = bAdd (bFinSum N g') (g (idx k)) := by
          have hadd : ∀ a, a < N → g a = bAdd (g' a) (if a = idx k then g (idx k) else bZero) := by
            intro a _
            simp only [g']
            by_cases ha : a = idx k
            · subst ha; simp [bZero_add]
            · simp [ha, bAdd_zero]
          rw [bFinSum_congr hadd, bFinSum_add]
          congr 1
          funext ix iy
          simp only [bFinSum]
          rw [finSum_single (k := idx k) (hltN k hk)]
          · simp
          · intro a _ hne; simp [hne, bZero]
        rw [hg_split, bFinSum_succ k]
        congr 1
        rw [ihk (Nat.le_of_succ_le hk) g']
        · apply bFinSum_congr; intro t ht
          simp only [g']
          have hne : idx t ≠ idx k := fun heq => by
            have := hidx_inj t k (Nat.lt_of_lt_of_le ht (Nat.le_of_succ_le hk)) hk heq; omega
          simp [hne]
        · intro a ha hno
          simp only [g']
          by_cases hak : a = idx k
          · simp [hak]
          · simp only [hak, ↓reduceIte]
            apply hg0' a ha
            intro ⟨t, ht, hta⟩
            by_cases htk : t = k
            · subst htk; exact hak hta.symm
            · exact hno ⟨t, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) htk, hta⟩
    exact haux n0 (Nat.le_refl n0) g hg0
  rw [hreidx (m + 1) (fun a => bMul (embedX (p a).val) (W a j).val)]
  · rw [bFinSum_congr (fun t ht => by rw [hp_idx t ht])]
    exact hP_rel j hj
  · intro a _ hno
    simp only [p, hno, ↓reduceDIte]
    change bMul (embedX polyXZero) _ = bZero
    rw [embedX_zero, bZero_mul]
  · exact hidx_lt

/-- Kernel Injective Projection Theorem:
    For any `q ≠ 0` (bounded), `My`, `r`, `m`, `e`, `s`, there exist `k ≤ m` and `k` pairs
    `coords : Nat → Nat × Nat` (with `(coords t).1 < m` and `(coords t).2 ≤ s`) such that
    any `w : Nat → BPoly K` with `DegXY (w j) e s` in `ker(L_op q My r m)` that vanishes on
    `w (coords t).1 ix (coords t).2` for all `t < k` and `ix ≤ e` must be identically zero on `j < m`. -/
theorem kernel_inj_proj (q : BPoly K) (hq_b : Bounded q) (hq_ne : q ≠ bZero)
    (My : Nat → Nat → BPoly K) (r m e s : Nat) :
    ∃ (k : Nat) (coords : Nat → Nat × Nat),
      k ≤ m ∧
      (∀ t, t < k → (coords t).1 < m ∧ (coords t).2 ≤ s) ∧
      (∀ w : Nat → BPoly K,
        (∀ j, j < m → DegXY (w j) e s) →
        (∀ j, j < m → L_op q My r m w j = bZero) →
        (∀ t, t < k → ∀ ix, ix ≤ e → w (coords t).1 ix (coords t).2 = F.zero) →
        (∀ j, j < m → w j = bZero)) := by
  -- View each bounded w (DegXY (w j) e s) as a vector in (PolyXB K)^(m * (s + 1))
  -- where coordinate (j * (s + 1) + jy) is the polynomial in x: fun ix => w j ix jy
  let N := m * (s + 1)
  let toVec : (w : Nat → BPoly K) → (∀ j, j < m → DegXY (w j) e s) → Nat → PolyXB K :=
    fun w hw coord =>
      let j := coord / (s + 1)
      let jy := coord % (s + 1)
      if hj : j < m then
        ⟨fun ix => w j ix jy, ⟨e, fun ix hix => hw j hj ix jy (Or.inl hix)⟩⟩
      else
        (instIDPolyXB).zero
  -- Helper: a PolyXB K linear combination of toVec equals the corresponding BPoly combination!
  have htoVec_lin : ∀ (n : Nat) (c : Nat → PolyXB K)
      (W : Nat → Nat → BPoly K) (hW : ∀ a, a < n → ∀ j, j < m → DegXY (W a j) e s),
      (∀ coord, coord < N →
        dSum n (fun a => (instIDPolyXB).mul (c a) (if ha : a < n then toVec (W a) (hW a ha) coord else (instIDPolyXB).zero)) =
        (instIDPolyXB).zero) ↔
      (∀ j, j < m → bFinSum n (fun a => bMul (embedX (c a).val) (W a j)) = bZero) := by
    intro n c W hW
    -- First compute (bMul (embedX p) f) ix jy = polyXMul p (fun i => f i jy) ix
    have hmul_slice : ∀ (p : PolyX K) (f : BPoly K) (ix jy : Nat),
        bMul (embedX p) f ix jy = polyXMul p (fun i => f i jy) ix := by
      intro p f ix jy
      simp only [bMul, embedX, polyXMul]
      apply finSum_congr; intro a _
      rw [finSum_single (k := 0) (Nat.zero_lt_succ jy)]
      · simp
      · intro b _ hb; simp [hb, zero_mul]
    have hdSum_val : ∀ (k : Nat) (g : Nat → PolyXB K) (ix : Nat),
        (dSum k g).val ix = finSum k (fun a => (g a).val ix) := by
      intro k g ix
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [dSum_succ, finSum_succ]
        change F.add ((dSum k g).val ix) ((g k).val ix) = _
        rw [ihk]
    constructor
    · intro hcoord j hj
      funext ix jy
      by_cases hjy : jy ≤ s
      · have hcoord_lt : j * (s + 1) + jy < N := by
          have : j + 1 ≤ m := hj
          have h1 : (j + 1) * (s + 1) ≤ m * (s + 1) := Nat.mul_le_mul_right (s + 1) this
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have h0 := congrFun (congrArg PolyXB.val (hcoord (j * (s + 1) + jy) hcoord_lt)) ix
        rw [hdSum_val] at h0
        change _ = F.zero at h0
        simp only [bFinSum, bZero]
        rw [← h0]
        apply finSum_congr; intro a ha
        rw [hmul_slice]
        simp only [ha, ↓reduceDIte, toVec]
        have hdiv : (j * (s + 1) + jy) / (s + 1) = j := by
          rw [Nat.mul_comm j (s + 1), Nat.mul_add_div (Nat.zero_lt_succ s), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : (j * (s + 1) + jy) % (s + 1) = jy := by
          rw [Nat.mul_comm j (s + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [hdiv, hmod, hj, ↓reduceDIte]
        rfl
      · simp only [bFinSum, bZero]
        rw [finSum_congr (g := fun _ => F.zero) (fun a ha => by
          rw [hmul_slice]
          simp only [polyXMul]
          rw [finSum_congr (g := fun _ => F.zero) (fun p _ => by
            rw [hW a ha j hj (ix - p) jy (Or.inr (by omega)), mul_zero])]
          exact finSum_const_zero _)]
        exact finSum_const_zero _
    · intro hpoly coord hcoord
      apply PolyXB.ext
      funext ix
      rw [hdSum_val]
      let j := coord / (s + 1)
      let jy := coord % (s + 1)
      have hj : j < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcoord)
      have h0 := congrFun (congrFun (hpoly j hj) ix) jy
      simp only [bFinSum, bZero] at h0
      change _ = F.zero
      rw [← h0]
      apply finSum_congr; intro a ha
      rw [hmul_slice]
      simp only [ha, ↓reduceDIte, toVec, j, jy, hj, ↓reduceDIte]
      rfl
  -- Define predicate: there exist k PolyXB-linearly independent solutions in K_{e, s}
  let HasIndep : Nat → Prop := fun k =>
    ∃ (W : Nat → Nat → BPoly K)
      (hWdeg : ∀ a, a < k → ∀ j, j < m → DegXY (W a j) e s)
      (_hWker : ∀ a, a < k → ∀ j, j < m → L_op q My r m (W a) j = bZero),
      DomLinIndep (R := PolyXB K) k N (fun a coord =>
        if ha : a < k then toVec (W a) (hWdeg a ha) coord else (instIDPolyXB).zero)
  have hHas0 : HasIndep 0 :=
    ⟨fun _ _ => bZero, fun _ ha => False.elim (Nat.not_lt_zero _ ha),
     fun _ ha => False.elim (Nat.not_lt_zero _ ha),
     fun _ _ a ha => False.elim (Nat.not_lt_zero a ha)⟩
  -- Pick maximal k ≤ m with HasIndep k
  obtain ⟨k, hk_le, hHask, hk_max⟩ := exists_max_nat m ⟨0, Nat.zero_le m, hHas0⟩
  obtain ⟨W, hWdeg, hWker, hWind⟩ := hHask
  -- Also note ¬ HasIndep (m + 1) by wronskian_dep_polyX!
  have hnot_succ : ¬ HasIndep (k + 1) := by
    by_cases hkm : k < m
    · exact hk_max (k + 1) (Nat.lt_succ_self k) hkm
    · have hkeq : k = m := by omega
      rw [hkeq]
      intro ⟨W', hW'deg, hW'ker, hW'ind⟩
      let WB : Nat → Nat → BPolyB K := fun a j =>
        if h : a < m + 1 ∧ j < m then ⟨W' a j, ⟨e, s, hW'deg a h.1 j h.2⟩⟩
        else (instIDBPolyB).zero
      have hWB_ker : ∀ a, a < m + 1 → ∀ j, j < m → L_op q My r m (fun l => (WB a l).val) j = bZero := by
        intro a ha j hj
        have hrew : L_op q My r m (fun l => (WB a l).val) j = L_op q My r m (W' a) j := by
          simp only [L_op, WB, ha, hj, and_self, ↓reduceDIte]
          congr 1
          apply bFinSum_congr; intro l hl
          simp only [hl, and_self, ↓reduceDIte]
        rw [hrew]; exact hW'ker a ha j hj
      obtain ⟨p, ⟨a0, ha0_lt, ha0_ne⟩, hp_eq⟩ := wronskian_dep_polyX q hq_b hq_ne My r m WB hWB_ker
      have hp_eq' : ∀ j, j < m → bFinSum (m + 1) (fun a => bMul (embedX (p a).val) (W' a j)) = bZero := by
        intro j hj
        rw [← hp_eq j hj]
        apply bFinSum_congr; intro a ha
        simp only [WB, ha, hj, and_self, ↓reduceDIte]
      have hcoord0 := (htoVec_lin (m + 1) p W' hW'deg).mpr hp_eq'
      exact ha0_ne (hW'ind p hcoord0 a0 ha0_lt)
  -- Apply exists_inj_proj to the k linearly independent vectors!
  obtain ⟨idx, hidx_lt, hidx_ind⟩ := exists_inj_proj (R := PolyXB K) k N
    (fun a coord => if ha : a < k then toVec (W a) (hWdeg a ha) coord else (instIDPolyXB).zero) hWind
  refine ⟨k, fun t => (idx t / (s + 1), idx t % (s + 1)), hk_le, ?_, ?_⟩
  · intro t ht
    have hlt := hidx_lt t ht
    exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt),
           Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ s))⟩
  · intro w hw_deg hw_ker hw_zero
    -- Suppose w ≠ 0 on j < m; then w together with W 0..k-1 gives k+1 solutions, so must be dependent!
    -- Extend W with W k := w
    let W' : Nat → Nat → BPoly K := fun a => if a < k then W a else w
    have hW'deg : ∀ a, a < k + 1 → ∀ j, j < m → DegXY (W' a j) e s := by
      intro a ha j hj
      simp only [W']
      split
      · rename_i hlt; exact hWdeg a hlt j hj
      · exact hw_deg j hj
    have hW'ker : ∀ a, a < k + 1 → ∀ j, j < m → L_op q My r m (W' a) j = bZero := by
      intro a ha j hj
      simp only [W']
      split
      · rename_i hlt; exact hWker a hlt j hj
      · exact hw_ker j hj
    -- Since ¬ HasIndep (k + 1), W' 0..k must be PolyXB-linearly dependent!
    have hdep : ∃ c : Nat → PolyXB K,
        (∃ a, a < k + 1 ∧ c a ≠ (instIDPolyXB).zero) ∧
        (∀ coord, coord < N →
          dSum (k + 1) (fun a => (instIDPolyXB).mul (c a)
            (if ha : a < k + 1 then toVec (W' a) (hW'deg a ha) coord else (instIDPolyXB).zero)) =
          (instIDPolyXB).zero) := by
      apply Classical.byContradiction
      intro hno
      apply hnot_succ
      refine ⟨W', hW'deg, hW'ker, ?_⟩
      intro c hc a ha
      apply Classical.byContradiction
      intro hne
      exact hno ⟨c, ⟨a, ha, hne⟩, hc⟩
    obtain ⟨c, ⟨a0, ha0_lt, ha0_ne⟩, hc_eq⟩ := hdep
    -- Project onto the k coordinates idx t: since toVec w (idx t) = 0, the c k term vanishes!
    have hw_idx0 : ∀ t, t < k → toVec w hw_deg (idx t) = (instIDPolyXB).zero := by
      intro t ht
      apply PolyXB.ext
      funext ix
      have hlt := hidx_lt t ht
      have hj : idx t / (s + 1) < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      simp only [toVec, hj, ↓reduceDIte]
      by_cases hix : ix ≤ e
      · exact hw_zero t ht ix hix
      · exact hw_deg _ hj ix _ (Or.inl (by omega))
    have hc_pre : ∀ t, t < k →
        dSum k (fun a => (instIDPolyXB).mul (c a)
          (if ha : a < k then toVec (W a) (hWdeg a ha) (idx t) else (instIDPolyXB).zero)) =
        (instIDPolyXB).zero := by
      intro t ht
      have h := hc_eq (idx t) (hidx_lt t ht)
      rw [dSum_succ k] at h
      have hlast : (instIDPolyXB).mul (c k)
          (if ha : k < k + 1 then toVec (W' k) (hW'deg k ha) (idx t) else (instIDPolyXB).zero) =
          (instIDPolyXB).zero := by
        simp only [Nat.lt_succ_self, ↓reduceDIte]
        have hwk : toVec (W' k) (hW'deg k (Nat.lt_succ_self k)) (idx t) = toVec w hw_deg (idx t) := by
          apply PolyXB.ext; funext ix
          simp only [toVec, W', Nat.lt_irrefl, ↓reduceIte]
        rw [hwk, hw_idx0 t ht, d_mul_zero]
      rw [hlast, d_add_zero] at h
      rw [← h]
      apply dSum_congr; intro a ha
      have ha' : a < k + 1 := Nat.lt_succ_of_lt ha
      simp only [ha, ha', ↓reduceDIte]
      congr 1
      apply PolyXB.ext; funext ix
      simp only [toVec, W', ha, ↓reduceIte]
    have hca0 : ∀ a, a < k → c a = (instIDPolyXB).zero := hidx_ind c hc_pre
    -- Hence c k ≠ 0!
    have hck_ne : c k ≠ (instIDPolyXB).zero := by
      by_cases ha0k : a0 = k
      · subst ha0k; exact ha0_ne
      · exact False.elim (ha0_ne (hca0 a0 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha0_lt) ha0k)))
    -- Therefore c k * w = 0 on all j < m!
    have hpoly := (htoVec_lin (k + 1) c W' hW'deg).mp hc_eq
    intro j hj
    have hj0 := hpoly j hj
    rw [bFinSum_succ k] at hj0
    have hpre0 : bFinSum k (fun a => bMul (embedX (c a).val) (W' a j)) = bZero := by
      rw [bFinSum_congr (g := fun _ => bZero) (fun a ha => by
        rw [hca0 a ha]
        change bMul (embedX polyXZero) _ = bZero
        rw [embedX_zero, bZero_mul])]
      exact bFinSum_const_zero k
    rw [hpre0, bZero_add] at hj0
    simp only [W', Nat.lt_irrefl, ↓reduceIte] at hj0
    obtain ⟨dck, hdck⟩ := (c k).bdd
    rcases bMul_eq_zero ⟨dck, 0, degXY_embedX hdck⟩ ⟨e, s, hw_deg j hj⟩ hj0 with hck0 | hw0
    · exact False.elim (hck_ne (PolyXB.ext (embedX_inj (by rw [hck0]; exact embedX_zero.symm))))
    · exact hw0

end WronskianKernel

/-! ## Section 6: D-Finite Systems and the Order-Degree Curve Theorem -/

section OrderDegreeCurve

variable {K : Type u} [F : CharZeroField K]

/-- A bivariate D-finite system of rank `m` in cleared-denominator matrix form:
    `q * D_x f = Mx * f`, `q * D_y f = My * f`, with `q ≠ 0` and explicit degree bounds. -/
structure DFiniteSystem (K : Type u) [CharZeroField K] (m : Nat) where
  q : BPoly K
  Mx : Nat → Nat → BPoly K
  My : Nat → Nat → BPoly K
  ax : Nat
  ay : Nat
  bx : Nat
  by_ : Nat
  gx : Nat
  gy : Nat
  hq_ne : q ≠ bZero
  hq_deg : DegXY q ax ay
  hMx_deg : ∀ a b, a < m → b < m → DegXY (Mx a b) bx by_
  hMy_deg : ∀ a b, a < m → b < m → DegXY (My a b) gx gy

def DFiniteSystem.Bx {m : Nat} (sys : DFiniteSystem K m) : Nat := Nat.max sys.ax sys.bx
def DFiniteSystem.By {m : Nat} (sys : DFiniteSystem K m) : Nat := Nat.max sys.ay sys.by_
def DFiniteSystem.Gx {m : Nat} (sys : DFiniteSystem K m) : Nat := Nat.max sys.ax sys.gx
def DFiniteSystem.Gy {m : Nat} (sys : DFiniteSystem K m) : Nat := Nat.max (sys.ay - 1) sys.gy

/-- Higher-order derivative numerator matrices `N_mat sys i` satisfying `q^i * D_x^i f = N_mat i * f`. -/
def N_mat {m : Nat} (sys : DFiniteSystem K m) : Nat → Nat → Nat → BPoly K
  | 0, a, b => if a = b then bOne else bZero
  | i + 1, a, b =>
    bAdd
      (bSub (bMul sys.q (bDx (N_mat sys i a b)))
            (bMul (bSmul (F.natCast i) (bDx sys.q)) (N_mat sys i a b)))
      (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b)))

theorem degXY_bFinSum {n dx dy : Nat} {f : Nat → BPoly K}
    (h : ∀ k, k < n → DegXY (f k) dx dy) : DegXY (bFinSum n f) dx dy := by
  intro i j hij
  simp only [bFinSum]
  rw [finSum_congr (g := fun _ => F.zero) (fun k hk => h k hk i j hij)]
  exact finSum_const_zero n

theorem N_mat_deg {m : Nat} (sys : DFiniteSystem K m) :
    ∀ (i a b : Nat), a < m → b < m →
      DegXY (N_mat sys i a b) (i * sys.Bx) (i * sys.By) := by
  intro i
  induction i with
  | zero =>
    intro a b _ _
    simp only [N_mat, Nat.zero_mul]
    split
    · exact degXY_one 0 0
    · exact degXY_zero 0 0
  | succ i ih =>
    intro a b ha hb
    simp only [N_mat]
    have h1 : DegXY (bMul sys.q (bDx (N_mat sys i a b))) ((i + 1) * sys.Bx) ((i + 1) * sys.By) := by
      have h := degXY_mul sys.hq_deg (degXY_dx (ih a b ha hb))
      refine degXY_mono h ?_ ?_
      · have : sys.ax ≤ sys.Bx := Nat.le_max_left _ _
        rw [Nat.succ_mul]; omega
      · have : sys.ay ≤ sys.By := Nat.le_max_left _ _
        rw [Nat.succ_mul]; omega
    have h2 : DegXY (bMul (bSmul (F.natCast i) (bDx sys.q)) (N_mat sys i a b))
        ((i + 1) * sys.Bx) ((i + 1) * sys.By) := by
      have h := degXY_mul (degXY_smul (F.natCast i) (degXY_dx sys.hq_deg)) (ih a b ha hb)
      refine degXY_mono h ?_ ?_
      · have : sys.ax ≤ sys.Bx := Nat.le_max_left _ _
        rw [Nat.succ_mul]; omega
      · have : sys.ay ≤ sys.By := Nat.le_max_left _ _
        rw [Nat.succ_mul]; omega
    have h3 : DegXY (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b)))
        ((i + 1) * sys.Bx) ((i + 1) * sys.By) := by
      apply degXY_bFinSum
      intro k hk
      have h := degXY_mul (ih a k ha hk) (sys.hMx_deg k b hk hb)
      refine degXY_mono h ?_ ?_
      · have : sys.bx ≤ sys.Bx := Nat.le_max_right _ _
        rw [Nat.succ_mul]; omega
      · have : sys.by_ ≤ sys.By := Nat.le_max_right _ _
        rw [Nat.succ_mul]; omega
    have h12 := degXY_sub h1 h2
    have h123 := degXY_add h12 h3
    simp only [Nat.max_self] at h123
    exact h123

/-- Explicit hyperbolic order-degree curve for a general bivariate D-finite system of rank `m`
    and degree parameters `(Bx, By, Gx, Gy)`. -/
def orderDegreeCurve (m Bx By Gx Gy r : Nat) : Nat :=
  if By = 0 then
    (m * r * Bx) / (r + 1 - m)
  else
    (m * (Gy + 1) * r * Bx + m * Gx * r * By - m * Gx * Gy) / (r + 1 - m * (Gy + 1))

/-- Arithmetic inequality for the `By = 0` branch. -/
theorem odc_By_zero_ineq {m Bx r : Nat} (hr : m ≤ r) :
    let d := (m * r * Bx) / (r + 1 - m)
    m * (d + r * Bx + 1) < (r + 1) * (d + 1) := by
  intro d
  have hden_pos : 0 < r + 1 - m := by omega
  have hmul_gt : m * r * Bx < (r + 1 - m) * (d + 1) := by
    have hdiv : (r + 1 - m) * d + (m * r * Bx) % (r + 1 - m) = m * r * Bx :=
      Nat.div_add_mod (m * r * Bx) (r + 1 - m)
    have hmod := Nat.mod_lt (m * r * Bx) hden_pos
    have h1 : (r + 1 - m) * (d + 1) = (r + 1 - m) * d + (r + 1 - m) := Nat.mul_succ _ _
    omega
  have hsplit : (r + 1) * (d + 1) = m * (d + 1) + (r + 1 - m) * (d + 1) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have hlhs : m * (d + r * Bx + 1) = m * (d + 1) + m * r * Bx := by
    have : d + r * Bx + 1 = (d + 1) + r * Bx := by omega
    rw [this, Nat.mul_add, Nat.mul_assoc]
  omega

/-- Arithmetic inequalities for the `By ≥ 1` branch:
    `Gx ≤ d + r * Bx`, `Gy ≤ r * By`, and `E + m * (e + 1) < U`. -/
theorem odc_By_pos_ineq {m Bx By Gx Gy r : Nat}
    (hm : 1 ≤ m) (hBy : 1 ≤ By) (hr : m * (Gy + 1) ≤ r) :
    let d := (m * (Gy + 1) * r * Bx + m * Gx * r * By - m * Gx * Gy) / (r + 1 - m * (Gy + 1))
    Gx ≤ d + r * Bx ∧
    Gy ≤ r * By ∧
    m * (d + r * Bx + 1) * (r * By + 1) + m * (d + r * Bx - Gx + 1) <
      (r + 1) * (d + 1) + m * (d + r * Bx - Gx + 1) * (r * By - Gy + 1) := by
  intro d
  have hden_pos : 0 < r + 1 - m * (Gy + 1) := by omega
  have hrBy_ge : Gy + 1 ≤ r * By := by
    have h1 : Gy + 1 ≤ m * (Gy + 1) := Nat.le_mul_of_pos_left (Gy + 1) (by omega)
    have h2 : r ≤ r * By := Nat.le_mul_of_pos_right r (by omega)
    omega
  have hGy_le : Gy ≤ r * By := by omega
  have hsub_le : m * Gx * Gy ≤ m * Gx * r * By := by
    have h1 : m * Gx * Gy ≤ m * Gx * (r * By) := Nat.mul_le_mul_left (m * Gx) hGy_le
    rwa [← Nat.mul_assoc] at h1
  -- Show Gx ≤ d + r * Bx
  have hGx_le : Gx ≤ d + r * Bx := by
    by_cases hG : Gx ≤ r * Bx
    · exact Nat.le_trans hG (Nat.le_add_left _ _)
    · -- Need (Gx - r * Bx) * den ≤ num
      have hneed : (Gx - r * Bx) * (r + 1 - m * (Gy + 1)) ≤
          m * (Gy + 1) * r * Bx + m * Gx * r * By - m * Gx * Gy := by
        -- Actually Gx * den ≤ num + r * Bx * den!
        have hfull : Gx * (r + 1 - m * (Gy + 1)) + m * Gx * Gy ≤
            m * (Gy + 1) * r * Bx + m * Gx * r * By + r * Bx * (r + 1 - m * (Gy + 1)) := by
          have h1 : Gx * (r + 1 - m * (Gy + 1)) + m * Gx * Gy ≤ m * Gx * r * By := by
            have ha : Gx * (r + 1 - m * (Gy + 1)) + Gx * (m * Gy) =
                Gx * ((r + 1 - m * (Gy + 1)) + m * Gy) := (Nat.mul_add _ _ _).symm
            have hb : m * Gx * Gy = Gx * (m * Gy) := by
              rw [Nat.mul_comm m Gx, Nat.mul_assoc]
            have hc : m * Gx * r * By = Gx * (m * (r * By)) := by
              rw [Nat.mul_comm m Gx, Nat.mul_assoc, Nat.mul_assoc]
            rw [hb, ha, hc]
            apply Nat.mul_le_mul_left Gx
            have hmGy : m * (Gy + 1) = m * Gy + m := Nat.mul_succ m Gy
            have hrb : r ≤ m * (r * By) := by
              have h1' : r ≤ r * By := Nat.le_mul_of_pos_right r (by omega)
              have h2' : r * By ≤ m * (r * By) := Nat.le_mul_of_pos_left _ (by omega)
              omega
            have hmb : 1 ≤ m := hm
            omega
          omega
        have hsub_mul : (Gx - r * Bx) * (r + 1 - m * (Gy + 1)) =
            Gx * (r + 1 - m * (Gy + 1)) - r * Bx * (r + 1 - m * (Gy + 1)) :=
          Nat.sub_mul _ _ _
        omega
      have hdiv_ge : Gx - r * Bx ≤ d := (Nat.le_div_iff_mul_le hden_pos).mpr hneed
      omega
  refine ⟨hGx_le, hGy_le, ?_⟩
  -- Core counting inequality:
  -- Let A = d + r * Bx + 1, B = r * By + 1. Then e + 1 = A - Gx, s + 1 = B - Gy.
  -- RHS - LHS = (r + 1)(d + 1) - m(A*B - (A - Gx)*(B - Gy)) - m*(A - Gx)
  --           = (r + 1 - m*(Gy + 1))*(d + 1) - (m*(Gy+1)*r*Bx + m*Gx*r*By - m*Gx*Gy) > 0!
  let num := m * (Gy + 1) * r * Bx + m * Gx * r * By - m * Gx * Gy
  let den := r + 1 - m * (Gy + 1)
  have hmul_gt : num < den * (d + 1) := by
    have hdiv : den * d + num % den = num := Nat.div_add_mod num den
    have hmod : num % den < den := Nat.mod_lt num hden_pos
    have h1 : den * (d + 1) = den * d + den := Nat.mul_succ _ _
    omega
  -- Prove the algebraic identity in Nat without subtraction underflow:
  -- m * A * B + m * (A - Gx) + num = m * (A - Gx) * (B - Gy) + m * (Gy + 1) * (d + 1) + ...
  -- Actually even simpler: multiply out!
  let A := d + r * Bx + 1
  let B := r * By + 1
  have hGxA : Gx ≤ A := by omega
  have hGyB : Gy ≤ B := by omega
  -- Key product identity: A * B + Gx * Gy = (A - Gx) * (B - Gy) + Gx * B + A * Gy
  have hprod : A * B + Gx * Gy = (A - Gx) * (B - Gy) + Gx * B + A * Gy := by
    have hA : A = (A - Gx) + Gx := (Nat.sub_add_cancel hGxA).symm
    have hB : B = (B - Gy) + Gy := (Nat.sub_add_cancel hGyB).symm
    conv => lhs; lhs; rw [hA, hB]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : (A - Gx) * Gy + Gx * Gy = A * Gy := by
      rw [← Nat.add_mul, ← hA]
    have h2 : Gx * (B - Gy) + Gx * Gy = Gx * B := by
      rw [← Nat.mul_add, ← hB]
    omega
  have hm_prod : m * A * B + m * Gx * Gy = m * (A - Gx) * (B - Gy) + m * Gx * B + m * A * Gy := by
    have h := congrArg (fun x => m * x) hprod
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h
    exact h
  -- Now expand m * A * Gy + m * (A - Gx) + m * Gx * B = m * (Gy + 1) * (d + 1) + m * (Gy + 1) * r * Bx + m * Gx * r * By
  have hexpand : m * A * Gy + m * (A - Gx) + m * Gx * B =
      m * (Gy + 1) * (d + 1) + m * (Gy + 1) * r * Bx + m * Gx * r * By := by
    have hA1 : m * (A - Gx) + m * Gx = m * A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hGxA]
    have hB1 : m * Gx * B = m * Gx * r * By + m * Gx := by
      simp only [B, Nat.mul_succ, Nat.mul_assoc]
    have hAGy : m * A * Gy + m * A = m * (Gy + 1) * (d + 1) + m * (Gy + 1) * r * Bx := by
      have h1 : m * A * Gy + m * A = m * A * (Gy + 1) := (Nat.mul_succ _ _).symm
      have h2 : m * A * (Gy + 1) = m * (Gy + 1) * A := by
        rw [Nat.mul_assoc, Nat.mul_comm A (Gy + 1), ← Nat.mul_assoc]
      have h3 : A = (d + 1) + r * Bx := by simp only [A]; omega
      rw [h1, h2, h3, Nat.mul_add, ← Nat.mul_assoc]
    omega
  have hden_split : (r + 1) * (d + 1) = m * (Gy + 1) * (d + 1) + den * (d + 1) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have he1 : d + r * Bx - Gx + 1 = A - Gx := by simp only [A]; omega
  have hs1 : r * By - Gy + 1 = B - Gy := by simp only [B]; omega
  rw [he1, hs1]
  -- Combine hm_prod, hexpand, hden_split, hmul_gt!
  change m * A * B + m * (A - Gx) < (r + 1) * (d + 1) + m * (A - Gx) * (B - Gy)
  omega

/-- **Main Theorem (Resolution of Problem 3 of Chen & Kauers, arXiv:1609.03768):**
    For every characteristic-zero field `K`, every rank `m ≥ 1`, every bivariate D-finite system
    `q * D_x f = Mx * f`, `q * D_y f = My * f` with degree parameters `(Bx, By, Gx, Gy)`,
    and every order `r ≥ m * (Gy + 1)`, there exists a **nonzero** telescoper
    `P = ∑_{i=0}^r c_i(x) D_x^i ∈ K[x][D_x] \ {0}` of order `≤ r` and `x`-degree
    `≤ orderDegreeCurve m Bx By Gx Gy r` together with a polynomial certificate vector
    `w ∈ K[x, y]^m` satisfying the exact creative telescoping identity
    `∑_{i=0}^r c_i(x) q^{r-i} (N_i)_{0, j} = q D_y(w_j) - (r - 1)(D_y q) w_j + ∑_k w_k (My)_{k, j}`. -/
theorem dfinite_order_degree_curve {m : Nat} (hm : 1 ≤ m) (sys : DFiniteSystem K m)
    (r : Nat) (hr : m * (sys.Gy + 1) ≤ r) :
    let d := orderDegreeCurve m sys.Bx sys.By sys.Gx sys.Gy r
    let e := if sys.By = 0 then 0 else d + r * sys.Bx - sys.Gx
    let s := if sys.By = 0 then 0 else r * sys.By - sys.Gy
    ∃ (c : Nat → PolyX K) (w : Nat → BPoly K),
      (∃ i, i ≤ r ∧ c i ≠ polyXZero) ∧
      (∀ i, i ≤ r → DegX (c i) d) ∧
      (∀ j, j < m → DegXY (w j) e s) ∧
      (∀ j, j < m →
        bFinSum (r + 1) (fun i => bMul (embedX (c i)) (bMul (bPow sys.q (r - i)) (N_mat sys i 0 j))) =
        L_op sys.q sys.My r m w j) := by
  intro d e s
  -- Precompute degree bound on P_term i j = q^{r - i} * N_mat sys i 0 j
  let Pterm : Nat → Nat → BPoly K := fun i j => bMul (bPow sys.q (r - i)) (N_mat sys i 0 j)
  have hPterm_deg : ∀ i j, i ≤ r → j < m → DegXY (Pterm i j) (r * sys.Bx) (r * sys.By) := by
    intro i j hi hj
    have hqpow := degXY_pow sys.hq_deg (r - i)
    have hN := N_mat_deg sys i 0 j (by omega) hj
    have hmul := degXY_mul hqpow hN
    refine degXY_mono hmul ?_ ?_
    · have hax : sys.ax ≤ sys.Bx := Nat.le_max_left _ _
      have h1 : (r - i) * sys.ax ≤ (r - i) * sys.Bx := Nat.mul_le_mul_left (r - i) hax
      have h2 : (r - i) * sys.Bx + i * sys.Bx = r * sys.Bx := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi]
      omega
    · have hay : sys.ay ≤ sys.By := Nat.le_max_left _ _
      have h1 : (r - i) * sys.ay ≤ (r - i) * sys.By := Nat.mul_le_mul_left (r - i) hay
      have h2 : (r - i) * sys.By + i * sys.By = r * sys.By := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi]
      omega
  -- Helper: coefficient (ix, iy) of embedX(c) * P is ∑_{jx ≤ d} c jx * (if jx ≤ ix then P (ix - jx) iy else 0)
  have hembed_mul_coeff : ∀ (p : PolyX K) (dp : Nat), DegX p dp →
      ∀ (P : BPoly K) (ix iy : Nat),
      bMul (embedX p) P ix iy =
      finSum (dp + 1) (fun jx => F.mul (if jx ≤ ix then P (ix - jx) iy else F.zero) (p jx)) := by
    intro p dp hp P ix iy
    simp only [bMul, embedX]
    have hinner : ∀ a, a < ix + 1 →
        finSum (iy + 1) (fun b => F.mul (if b = 0 then p a else F.zero) (P (ix - a) (iy - b))) =
        F.mul (p a) (P (ix - a) iy) := by
      intro a _
      rw [finSum_single (k := 0) (Nat.zero_lt_succ iy)]
      · simp
      · intro b _ hb; simp [hb, zero_mul]
    rw [finSum_congr hinner]
    -- Both sums over a < ix + 1 and jx < dp + 1 agree because p a = 0 for a > dp and (if jx ≤ ix ...) = 0 for jx > ix!
    have hpad : ∀ N : Nat, ix + 1 ≤ N → dp + 1 ≤ N →
        finSum (ix + 1) (fun a => F.mul (p a) (P (ix - a) iy)) =
        finSum N (fun a => F.mul (if a ≤ ix then P (ix - a) iy else F.zero) (p a)) ∧
        finSum (dp + 1) (fun jx => F.mul (if jx ≤ ix then P (ix - jx) iy else F.zero) (p jx)) =
        finSum N (fun a => F.mul (if a ≤ ix then P (ix - a) iy else F.zero) (p a)) := by
      intro N h1 h2
      have htrunc : ∀ (N' M : Nat) (g : Nat → K), M ≤ N' → (∀ a, M ≤ a → a < N' → g a = F.zero) →
          finSum M g = finSum N' g := by
        intro N'
        induction N' with
        | zero => intro M g hMN _; have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN; subst hM0; rfl
        | succ N' ihN =>
          intro M g hMN hg0
          by_cases hMeq : M = N' + 1
          · subst hMeq; rfl
          · rw [finSum_succ N', hg0 N' (by omega) (Nat.lt_succ_self N'), add_zero]
            exact ihN M g (by omega) (fun a ha1 ha2 => hg0 a ha1 (Nat.lt_succ_of_lt ha2))
      constructor
      · rw [← htrunc N (ix + 1) _ h1 (fun a ha _ => by
          have hnot : ¬ (a ≤ ix) := by omega
          simp [hnot, zero_mul])]
        apply finSum_congr; intro a ha
        have hle : a ≤ ix := by omega
        simp [hle, F.mul_comm]
      · exact htrunc N (dp + 1) _ h2 (fun a ha _ => by
          rw [hp a (by omega), mul_zero])
    have h := hpad (Nat.max (ix + 1) (dp + 1)) (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    rw [h.1, h.2]
  -- Split on By = 0 vs By ≥ 1
  by_cases hBy0 : sys.By = 0
  · -- CASE 1: By = 0 (take w = 0!)
    have hd_eq : d = (m * r * sys.Bx) / (r + 1 - m) := by simp only [d, orderDegreeCurve, hBy0, ↓reduceIte]
    have hr_ge_m : m ≤ r := by
      have : m ≤ m * (sys.Gy + 1) := Nat.le_mul_of_pos_right m (Nat.zero_lt_succ _)
      omega
    have hineq := odc_By_zero_ineq (Bx := sys.Bx) hr_ge_m
    rw [← hd_eq] at hineq
    let dx_eq := d + r * sys.Bx
    let R := m * (dx_eq + 1)
    let U := (r + 1) * (d + 1)
    let A : Nat → Nat → K := fun row col =>
      let j := row / (dx_eq + 1)
      let ix := row % (dx_eq + 1)
      let i := col / (d + 1)
      let jx := col % (d + 1)
      if jx ≤ ix then Pterm i j (ix - jx) 0 else F.zero
    obtain ⟨v, ⟨col0, hcol0_lt, hcol0_ne⟩, hv_eq⟩ := exists_nontrivial_kernel R U hineq A
    let c : Nat → PolyX K := fun i jx =>
      if i ≤ r ∧ jx ≤ d then v (i * (d + 1) + jx) else F.zero
    let w : Nat → BPoly K := fun _ => bZero
    have hc_deg : ∀ i, i ≤ r → DegX (c i) d := by
      intro i _ jx hjx; simp only [c]; split
      · rename_i h; omega
      · rfl
    refine ⟨c, w, ?_, hc_deg, fun _ _ => degXY_zero e s, ?_⟩
    · refine ⟨col0 / (d + 1), ?_, ?_⟩
      · have h1 : col0 / (d + 1) < r + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcol0_lt)
        omega
      · intro hz
        have hlt1 : col0 / (d + 1) ≤ r := by
          have : col0 / (d + 1) < r + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcol0_lt)
          omega
        have hlt2 : col0 % (d + 1) ≤ d := Nat.le_of_lt_succ (Nat.mod_lt col0 (Nat.zero_lt_succ d))
        have h0 : c (col0 / (d + 1)) (col0 % (d + 1)) = F.zero := congrFun hz (col0 % (d + 1))
        simp only [c, hlt1, hlt2, and_self, ↓reduceIte] at h0
        have hre : col0 / (d + 1) * (d + 1) + col0 % (d + 1) = col0 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod col0 (d + 1)
        rw [hre] at h0
        exact hcol0_ne h0
    · intro j hj
      -- L_op on w = 0 is bZero
      have hLw0 : L_op sys.q sys.My r m w j = bZero := by
        simp only [L_op, w]
        have hdy0 : bDy (bZero (K := K)) = bZero := by funext ix iy; simp [bDy, bZero, mul_zero]
        rw [hdy0, bMul_zero, bMul_zero, bSub_eq_add_neg]
        have hneg0 : bNeg (bZero (K := K)) = bZero := by funext ix iy; exact neg_zero
        rw [hneg0, bZero_add]
        rw [bFinSum_congr (g := fun _ => bZero) (fun k _ => bZero_mul _), bFinSum_const_zero, bZero_add]
      rw [hLw0]
      funext ix iy
      by_cases hiy : iy = 0
      · subst hiy
        by_cases hix : ix ≤ dx_eq
        · have hrow_lt : j * (dx_eq + 1) + ix < R := by
            have h1 : (j + 1) * (dx_eq + 1) ≤ m * (dx_eq + 1) := Nat.mul_le_mul_right _ hj
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have heq_row := hv_eq (j * (dx_eq + 1) + ix) hrow_lt
          -- Unfold double sum in U = (r + 1) * (d + 1)
          have hdouble : ∀ (M N : Nat) (g : Nat → K),
              finSum (M * N) g = finSum M (fun a => finSum N (fun b => g (a * N + b))) := by
            intro M N g
            induction M with
            | zero => simp [finSum_zero]
            | succ M ihM =>
              rw [Nat.succ_mul, finSum_succ M]
              have hsplit_add : ∀ (a b : Nat) (h : Nat → K),
                  finSum (a + b) h = F.add (finSum a h) (finSum b (fun t => h (a + t))) := by
                intro a b h
                induction b with
                | zero => rw [Nat.add_zero, finSum_zero, add_zero]
                | succ b ihb => rw [Nat.add_succ, finSum_succ, ihb, finSum_succ, F.add_assoc]
              rw [hsplit_add (M * N) N g, ihM]
          rw [hdouble (r + 1) (d + 1)] at heq_row
          simp only [bFinSum, bZero]
          rw [← heq_row]
          apply finSum_congr; intro i hi
          have hi_le : i ≤ r := Nat.le_of_lt_succ hi
          rw [hembed_mul_coeff (c i) d (hc_deg i hi_le) (Pterm i j) ix 0]
          apply finSum_congr; intro jx hjx
          have hjx_le : jx ≤ d := Nat.le_of_lt_succ hjx
          have hdiv_r : (j * (dx_eq + 1) + ix) / (dx_eq + 1) = j := by
            rw [Nat.mul_comm j, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod_r : (j * (dx_eq + 1) + ix) % (dx_eq + 1) = ix := by
            rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdiv_c : (i * (d + 1) + jx) / (d + 1) = i := by
            rw [Nat.mul_comm i, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod_c : (i * (d + 1) + jx) % (d + 1) = jx := by
            rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [A, c, hdiv_r, hmod_r, hdiv_c, hmod_c, hi_le, hjx_le, and_self, ↓reduceIte]
        · -- ix > dx_eq: vanishes by degree bound
          have hdeg_lhs : DegXY (bFinSum (r + 1) (fun i => bMul (embedX (c i)) (Pterm i j))) dx_eq 0 := by
            apply degXY_bFinSum; intro i hi
            have h := degXY_mul (degXY_embedX (hc_deg i (Nat.le_of_lt_succ hi)))
                                (hPterm_deg i j (Nat.le_of_lt_succ hi) hj)
            rw [hBy0, Nat.mul_zero, Nat.add_zero] at h
            exact h
          exact hdeg_lhs ix 0 (Or.inl (by omega))
      · -- iy > 0: vanishes by y-degree 0
        have hdeg_lhs : DegXY (bFinSum (r + 1) (fun i => bMul (embedX (c i)) (Pterm i j))) dx_eq 0 := by
          apply degXY_bFinSum; intro i hi
          have h := degXY_mul (degXY_embedX (hc_deg i (Nat.le_of_lt_succ hi)))
                              (hPterm_deg i j (Nat.le_of_lt_succ hi) hj)
          rw [hBy0, Nat.mul_zero, Nat.add_zero] at h
          exact h
        exact hdeg_lhs ix iy (Or.inr (by omega))
  · -- CASE 2: By ≥ 1 (general hyperbolic order-degree curve!)
    have hBy_pos : 1 ≤ sys.By := by omega
    have hd_eq : d = (m * (sys.Gy + 1) * r * sys.Bx + m * sys.Gx * r * sys.By - m * sys.Gx * sys.Gy) /
                     (r + 1 - m * (sys.Gy + 1)) := by
      simp only [d, orderDegreeCurve, hBy0, ↓reduceIte]
    have he_eq : e = d + r * sys.Bx - sys.Gx := by simp only [e, hBy0, ↓reduceIte]
    have hs_eq : s = r * sys.By - sys.Gy := by simp only [s, hBy0, ↓reduceIte]
    have ⟨hGx_le, hGy_le, hineq⟩ := odc_By_pos_ineq (Bx := sys.Bx) (Gx := sys.Gx) hm hBy_pos hr
    rw [← hd_eq] at hGx_le hineq
    -- Obtain kernel injective projection coordinates
    obtain ⟨k_ker, coords, hk_le, hcoords_lt, hker_inj⟩ :=
      kernel_inj_proj sys.q ⟨sys.ax, sys.ay, sys.hq_deg⟩ sys.hq_ne sys.My r m e s
    -- Dimensions of the combined linear system over K
    let dx_eq := d + r * sys.Bx
    let dy_eq := r * sys.By
    let n_c := (r + 1) * (d + 1)
    let n_w := m * (e + 1) * (s + 1)
    let U := n_c + n_w
    let E := m * (dx_eq + 1) * (dy_eq + 1)
    let D_ker := k_ker * (e + 1)
    let R := E + D_ker
    have hRU : R < U := by
      have hD_le : D_ker ≤ m * (e + 1) := Nat.mul_le_mul_right (e + 1) hk_le
      rw [← he_eq, ← hs_eq] at hineq
      simp only [R, U, E, D_ker, n_c, n_w, dx_eq, dy_eq] at hD_le ⊢
      omega
    -- Monomial basis polynomial: mon jx jy = x^jx * y^jy
    let mon : Nat → Nat → BPoly K := fun jx jy ix iy =>
      if ix = jx ∧ iy = jy then F.one else F.zero
    -- Action of L_op on a single basis vector (k0, jx, jy):
    -- w_{k0, jx, jy}(k) = if k = k0 then mon jx jy else bZero
    let basisW : Nat → Nat → Nat → Nat → BPoly K := fun k0 jx jy k =>
      if k = k0 then mon jx jy else bZero
    -- Matrix A of size R × U:
    -- Row < E encodes (j, ix, iy): coefficient (ix, iy) of component j of LHS(c) - L_op(w)
    -- Row ≥ E encodes (t, jx): coefficient w (coords t).1 jx (coords t).2
    -- Col < n_c encodes (i, jx): c i jx
    -- Col ≥ n_c encodes (k0, jx, jy): w k0 jx jy
    let A : Nat → Nat → K := fun row col =>
      if row < E then
        let j := row / ((dx_eq + 1) * (dy_eq + 1))
        let rem := row % ((dx_eq + 1) * (dy_eq + 1))
        let ix := rem / (dy_eq + 1)
        let iy := rem % (dy_eq + 1)
        if col < n_c then
          let i := col / (d + 1)
          let jx := col % (d + 1)
          if jx ≤ ix then Pterm i j (ix - jx) iy else F.zero
        else
          let wcol := col - n_c
          let k0 := wcol / ((e + 1) * (s + 1))
          let wrem := wcol % ((e + 1) * (s + 1))
          let jx := wrem / (s + 1)
          let jy := wrem % (s + 1)
          F.neg (L_op sys.q sys.My r m (basisW k0 jx jy) j ix iy)
      else
        let krow := row - E
        let t := krow / (e + 1)
        let tx := krow % (e + 1)
        if col < n_c then F.zero
        else
          let wcol := col - n_c
          let k0 := wcol / ((e + 1) * (s + 1))
          let wrem := wcol % ((e + 1) * (s + 1))
          let jx := wrem / (s + 1)
          let jy := wrem % (s + 1)
          if k0 = (coords t).1 ∧ jx = tx ∧ jy = (coords t).2 then F.one else F.zero
    obtain ⟨v, ⟨col0, hcol0_lt, hcol0_ne⟩, hv_eq⟩ := exists_nontrivial_kernel R U hRU A
    -- Extract c and w from v
    let c : Nat → PolyX K := fun i jx =>
      if i ≤ r ∧ jx ≤ d then v (i * (d + 1) + jx) else F.zero
    let w : Nat → BPoly K := fun k0 jx jy =>
      if k0 < m ∧ jx ≤ e ∧ jy ≤ s then
        v (n_c + (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy)))
      else F.zero
    have hc_deg : ∀ i, i ≤ r → DegX (c i) d := by
      intro i _ jx hjx; simp only [c]; split
      · rename_i h; omega
      · rfl
    have hw_deg : ∀ k0, k0 < m → DegXY (w k0) e s := by
      intro k0 _ jx jy hij; simp only [w]; split
      · rename_i h; omega
      · rfl
    -- Helper: splitting sums
    have hsplit_add : ∀ (a b : Nat) (g : Nat → K),
        finSum (a + b) g = F.add (finSum a g) (finSum b (fun t => g (a + t))) := by
      intro a b g
      induction b with
      | zero => rw [Nat.add_zero, finSum_zero, add_zero]
      | succ b ihb => rw [Nat.add_succ, finSum_succ, ihb, finSum_succ, F.add_assoc]
    have hdouble : ∀ (M N : Nat) (g : Nat → K),
        finSum (M * N) g = finSum M (fun a => finSum N (fun b => g (a * N + b))) := by
      intro M N g
      induction M with
      | zero => simp [finSum_zero]
      | succ M ihM => rw [Nat.succ_mul, finSum_succ M, hsplit_add (M * N) N g, ihM]
    -- Helper: w is a linear combination of basisW
    have hw_decomp : ∀ k, w k =
        bFinSum m (fun k0 => bFinSum (e + 1) (fun jx => bFinSum (s + 1) (fun jy =>
          bSmul (v (n_c + (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy))))
                (basisW k0 jx jy k)))) := by
      intro k
      funext ix iy
      simp only [bFinSum, bSmul, basisW, mon]
      by_cases hk : k < m
      · rw [finSum_single (k := k) hk]
        · by_cases hix : ix ≤ e
          · rw [finSum_single (k := ix) (by omega)]
            · by_cases hiy : iy ≤ s
              · rw [finSum_single (k := iy) (by omega)]
                · simp [w, hk, hix, hiy, mul_one]
                · intro jy _ hjy; simp [Ne.symm hjy, mul_zero]
              · simp only [w, hk, hix, hiy, and_false, ↓reduceIte]
                symm
                rw [finSum_congr (g := fun _ => F.zero) (fun jy hjy => by
                  have hne : iy ≠ jy := by omega
                  simp [hne, mul_zero])]
                exact finSum_const_zero _
            · intro jx _ hjx
              rw [finSum_congr (g := fun _ => F.zero) (fun jy _ => by
                simp [Ne.symm hjx, mul_zero])]
              exact finSum_const_zero _
          · simp only [w, hk, hix, false_and, and_false, ↓reduceIte]
            symm
            rw [finSum_congr (g := fun _ => F.zero) (fun jx hjx => by
              rw [finSum_congr (g := fun _ => F.zero) (fun jy _ => by
                have hne : ix ≠ jx := by omega
                simp [hne, mul_zero])]
              exact finSum_const_zero _)]
            exact finSum_const_zero _
        · intro k0 _ hk0
          rw [finSum_congr (g := fun _ => F.zero) (fun jx _ => by
            rw [finSum_congr (g := fun _ => F.zero) (fun jy _ => by
              simp [Ne.symm hk0, bZero, mul_zero])]
            exact finSum_const_zero _)]
          exact finSum_const_zero _
      · simp only [w, hk, false_and, ↓reduceIte]
        symm
        rw [finSum_congr (g := fun _ => F.zero) (fun k0 hk0 => by
          rw [finSum_congr (g := fun _ => F.zero) (fun jx _ => by
            rw [finSum_congr (g := fun _ => F.zero) (fun jy _ => by
              have hne : k ≠ k0 := by omega
              simp [hne, bZero, mul_zero])]
            exact finSum_const_zero _)]
          exact finSum_const_zero _)]
        exact finSum_const_zero _
    -- Linearity of L_op with respect to scalar multiplication by K
    have hL_smulK : ∀ (α : K) (u : Nat → BPoly K) (j : Nat),
        L_op sys.q sys.My r m (fun k => bSmul α (u k)) j = bSmul α (L_op sys.q sys.My r m u j) := by
      intro α u j
      have h1 : ∀ f : BPoly K, bSmul α f = bMul (fun ix iy => if ix = 0 ∧ iy = 0 then α else F.zero) f := by
        intro f; funext ix iy; simp only [bSmul, bMul]
        rw [finSum_single (k := 0) (Nat.zero_lt_succ ix)]
        · rw [finSum_single (k := 0) (Nat.zero_lt_succ iy)]
          · simp
          · intro b _ hb; simp [hb, zero_mul]
        · intro a _ ha
          rw [finSum_congr (g := fun _ => F.zero) (fun b _ => by simp [ha, zero_mul])]
          exact finSum_const_zero _
      let cpoly : BPoly K := fun ix iy => if ix = 0 ∧ iy = 0 then α else F.zero
      have hcpoly_dy : bDy cpoly = bZero := by
        funext ix iy; simp only [bDy, cpoly, bZero]
        have hne : ¬ (ix = 0 ∧ iy + 1 = 0) := by omega
        simp only [hne, ↓reduceIte, mul_zero]
      have hfun : (fun k => bSmul α (u k)) = (fun k => bMul cpoly (u k)) := funext (fun k => h1 (u k))
      rw [hfun, L_op_smul, hcpoly_dy, bMul_zero, bZero_mul, bZero_add, h1]
    -- Therefore L_op w j expands as the triple sum over (k0, jx, jy)!
    have hLw_expand : ∀ j, j < m → ∀ ix iy,
        L_op sys.q sys.My r m w j ix iy =
        finSum m (fun k0 => finSum (e + 1) (fun jx => finSum (s + 1) (fun jy =>
          F.mul (L_op sys.q sys.My r m (basisW k0 jx jy) j ix iy)
                (v (n_c + (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy))))))) := by
      intro j _ ix iy
      have hw_fun : w = fun k =>
          bFinSum m (fun k0 => bFinSum (e + 1) (fun jx => bFinSum (s + 1) (fun jy =>
            bSmul (v (n_c + (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy))))
                  (basisW k0 jx jy k)))) := funext hw_decomp
      rw [hw_fun, L_op_bFinSum]
      simp only [bFinSum]
      apply finSum_congr; intro k0 _
      rw [L_op_bFinSum]
      simp only [bFinSum]
      apply finSum_congr; intro jx _
      rw [L_op_bFinSum]
      simp only [bFinSum]
      apply finSum_congr; intro jy _
      rw [hL_smulK]
      simp only [bSmul, F.mul_comm]
    -- Degree bound on L_op w j: DegXY (L_op w j) dx_eq dy_eq
    have hLw_deg : ∀ j, j < m → DegXY (L_op sys.q sys.My r m w j) dx_eq dy_eq := by
      intro j hj
      simp only [L_op]
      have h1 : DegXY (bMul sys.q (bDy (w j))) dx_eq dy_eq := by
        refine degXY_mono (degXY_mul sys.hq_deg (degXY_dy (hw_deg j hj))) ?_ ?_
        · have : sys.ax ≤ sys.Gx := Nat.le_max_left _ _; omega
        · have h1' : sys.ay - 1 ≤ sys.Gy := Nat.le_max_left _ _
          have h2' : sys.Gy + 1 ≤ m * (sys.Gy + 1) := Nat.le_mul_of_pos_left _ (by omega)
          have h3' : r ≤ r * sys.By := Nat.le_mul_of_pos_right r (by omega)
          have hs_pos : 1 ≤ s := by omega
          omega
      have h2 : DegXY (bMul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (w j)) dx_eq dy_eq := by
        refine degXY_mono (degXY_mul (degXY_smul _ (degXY_dy sys.hq_deg)) (hw_deg j hj)) ?_ ?_
        · have : sys.ax ≤ sys.Gx := Nat.le_max_left _ _; omega
        · have : sys.ay - 1 ≤ sys.Gy := Nat.le_max_left _ _; omega
      have h3 : DegXY (bFinSum m (fun k => bMul (w k) (sys.My k j))) dx_eq dy_eq := by
        apply degXY_bFinSum; intro k hk
        refine degXY_mono (degXY_mul (hw_deg k hk) (sys.hMy_deg k j hk hj)) ?_ ?_
        · have : sys.gx ≤ sys.Gx := Nat.le_max_right _ _; omega
        · have : sys.gy ≤ sys.Gy := Nat.le_max_right _ _; omega
      have h123 := degXY_add (degXY_sub h1 h2) h3
      simp only [Nat.max_self] at h123
      exact h123
    -- 1. Prove the telescoping identity LHS(c) j = L_op(w) j for all j < m!
    have htele : ∀ j, j < m →
        bFinSum (r + 1) (fun i => bMul (embedX (c i)) (Pterm i j)) = L_op sys.q sys.My r m w j := by
      intro j hj
      funext ix iy
      by_cases hbox : ix ≤ dx_eq ∧ iy ≤ dy_eq
      · obtain ⟨hix, hiy⟩ := hbox
        have hrem_lt : ix * (dy_eq + 1) + iy < (dx_eq + 1) * (dy_eq + 1) := by
          have h1 : (ix + 1) * (dy_eq + 1) ≤ (dx_eq + 1) * (dy_eq + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hrow_lt : j * ((dx_eq + 1) * (dy_eq + 1)) + (ix * (dy_eq + 1) + iy) < E := by
          have h1 : (j + 1) * ((dx_eq + 1) * (dy_eq + 1)) ≤ m * ((dx_eq + 1) * (dy_eq + 1)) :=
            Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at h1
          simp only [E, Nat.mul_assoc]; omega
        let row := j * ((dx_eq + 1) * (dy_eq + 1)) + (ix * (dy_eq + 1) + iy)
        have hrow_lt' : row < E := hrow_lt
        have hrow_div : row / ((dx_eq + 1) * (dy_eq + 1)) = j := by
          simp only [row]
          rw [Nat.mul_comm j, Nat.mul_add_div (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)),
              Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        have hrow_mod : row % ((dx_eq + 1) * (dy_eq + 1)) = ix * (dy_eq + 1) + iy := by
          simp only [row]
          rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hix_div : (ix * (dy_eq + 1) + iy) / (dy_eq + 1) = ix := by
          rw [Nat.mul_comm ix, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hiy_mod : (ix * (dy_eq + 1) + iy) % (dy_eq + 1) = iy := by
          rw [Nat.mul_comm ix, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have heq_row := hv_eq row (Nat.lt_of_lt_of_le hrow_lt (Nat.le_add_right E D_ker))
        rw [hsplit_add n_c n_w] at heq_row
        -- First part (col < n_c) = LHS(c) j ix iy
        have hpart1 : finSum n_c (fun col => F.mul (A row col) (v col)) =
            bFinSum (r + 1) (fun i => bMul (embedX (c i)) (Pterm i j)) ix iy := by
          simp only [n_c, bFinSum]
          rw [hdouble (r + 1) (d + 1)]
          apply finSum_congr; intro i hi
          have hi_le : i ≤ r := Nat.le_of_lt_succ hi
          rw [hembed_mul_coeff (c i) d (hc_deg i hi_le) (Pterm i j) ix iy]
          apply finSum_congr; intro jx hjx
          have hjx_le : jx ≤ d := Nat.le_of_lt_succ hjx
          have hcol_lt : i * (d + 1) + jx < n_c := by
            have h1 : (i + 1) * (d + 1) ≤ (r + 1) * (d + 1) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hdiv_c : (i * (d + 1) + jx) / (d + 1) = i := by
            rw [Nat.mul_comm i, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod_c : (i * (d + 1) + jx) % (d + 1) = jx := by
            rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [A, c, hrow_lt', hcol_lt, hrow_div, hrow_mod, hix_div, hiy_mod,
                     hdiv_c, hmod_c, hi_le, hjx_le, and_self, ↓reduceIte]
        -- Second part (col ≥ n_c) = - L_op(w) j ix iy
        have hpart2 : finSum n_w (fun wcol => F.mul (A row (n_c + wcol)) (v (n_c + wcol))) =
            F.neg (L_op sys.q sys.My r m w j ix iy) := by
          rw [hLw_expand j hj ix iy]
          have hnw_eq : n_w = m * ((e + 1) * (s + 1)) := Nat.mul_assoc _ _ _
          rw [hnw_eq, hdouble m ((e + 1) * (s + 1)), ← finSum_neg]
          apply finSum_congr; intro k0 hk0
          rw [hdouble (e + 1) (s + 1), ← finSum_neg]
          apply finSum_congr; intro jx hjx
          rw [← finSum_neg]
          apply finSum_congr; intro jy hjy
          have hnot_lt : ¬ (n_c + (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy)) < n_c) := by omega
          have hsub_nc : n_c + (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy)) - n_c =
              k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy) := Nat.add_sub_cancel_left _ _
          have hwrem_lt : jx * (s + 1) + jy < (e + 1) * (s + 1) := by
            have h1 : (jx + 1) * (s + 1) ≤ (e + 1) * (s + 1) := Nat.mul_le_mul_right _ hjx
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hdiv_k0 : (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy)) / ((e + 1) * (s + 1)) = k0 := by
            rw [Nat.mul_comm k0, Nat.mul_add_div (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)),
                Nat.div_eq_of_lt hwrem_lt, Nat.add_zero]
          have hmod_k0 : (k0 * ((e + 1) * (s + 1)) + (jx * (s + 1) + jy)) % ((e + 1) * (s + 1)) =
              jx * (s + 1) + jy := by
            rw [Nat.mul_comm k0, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrem_lt]
          have hdiv_jx : (jx * (s + 1) + jy) / (s + 1) = jx := by
            rw [Nat.mul_comm jx, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt hjy, Nat.add_zero]
          have hmod_jy : (jx * (s + 1) + jy) % (s + 1) = jy := by
            rw [Nat.mul_comm jx, Nat.mul_add_mod, Nat.mod_eq_of_lt hjy]
          simp only [A, hrow_lt', hnot_lt, hsub_nc, hrow_div, hrow_mod, hix_div, hiy_mod,
                     hdiv_k0, hmod_k0, hdiv_jx, hmod_jy, ↓reduceIte, neg_mul]
        rw [hpart1, hpart2] at heq_row
        exact sub_eq_zero.mp heq_row
      · -- Outside box: both sides vanish by degree bounds!
        have hout : dx_eq < ix ∨ dy_eq < iy := by omega
        have hdeg_lhs : DegXY (bFinSum (r + 1) (fun i => bMul (embedX (c i)) (Pterm i j))) dx_eq dy_eq := by
          apply degXY_bFinSum; intro i hi
          have h := degXY_mul (degXY_embedX (hc_deg i (Nat.le_of_lt_succ hi)))
                              (hPterm_deg i j (Nat.le_of_lt_succ hi) hj)
          rw [Nat.zero_add] at h
          exact h
        rw [hdeg_lhs ix iy hout, hLw_deg j hj ix iy hout]
    -- 2. Prove the kernel projection equations: w (coords t).1 tx (coords t).2 = 0 for t < k_ker, tx ≤ e
    have hw_proj0 : ∀ t, t < k_ker → ∀ tx, tx ≤ e → w (coords t).1 tx (coords t).2 = F.zero := by
      intro t ht tx htx
      have hrow_lt : E + (t * (e + 1) + tx) < R := by
        have h1 : (t + 1) * (e + 1) ≤ k_ker * (e + 1) := Nat.mul_le_mul_right _ ht
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      let row := E + (t * (e + 1) + tx)
      have heq_row := hv_eq row hrow_lt
      rw [hsplit_add n_c n_w] at heq_row
      have hnot_E : ¬ (row < E) := by omega
      have hsub_E : row - E = t * (e + 1) + tx := Nat.add_sub_cancel_left _ _
      have hdiv_t : (t * (e + 1) + tx) / (e + 1) = t := by
        rw [Nat.mul_comm t, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod_tx : (t * (e + 1) + tx) % (e + 1) = tx := by
        rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hpart1 : finSum n_c (fun col => F.mul (A row col) (v col)) = F.zero := by
        rw [finSum_congr (g := fun _ => F.zero) (fun col hcol => by
          simp only [A, hnot_E, hcol, ↓reduceIte, zero_mul])]
        exact finSum_const_zero _
      rw [hpart1, F.zero_add] at heq_row
      have hct := hcoords_lt t ht
      let target_wcol := (coords t).1 * ((e + 1) * (s + 1)) + (tx * (s + 1) + (coords t).2)
      have htarget_lt : target_wcol < n_w := by
        have h1 : (tx + 1) * (s + 1) ≤ (e + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : ((coords t).1 + 1) * ((e + 1) * (s + 1)) ≤ m * ((e + 1) * (s + 1)) :=
          Nat.mul_le_mul_right _ hct.1
        rw [Nat.add_mul, Nat.one_mul] at h2
        simp only [target_wcol, n_w, Nat.mul_assoc]; omega
      rw [finSum_single (k := target_wcol) htarget_lt] at heq_row
      · have hnot_nc : ¬ (n_c + target_wcol < n_c) := by omega
        have hsub_nc : n_c + target_wcol - n_c = target_wcol := Nat.add_sub_cancel_left _ _
        have hwrem_lt : tx * (s + 1) + (coords t).2 < (e + 1) * (s + 1) := by
          have h1 : (tx + 1) * (s + 1) ≤ (e + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hdiv_k0 : target_wcol / ((e + 1) * (s + 1)) = (coords t).1 := by
          simp only [target_wcol]
          rw [Nat.mul_comm (coords t).1,
              Nat.mul_add_div (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)),
              Nat.div_eq_of_lt hwrem_lt, Nat.add_zero]
        have hmod_k0 : target_wcol % ((e + 1) * (s + 1)) = tx * (s + 1) + (coords t).2 := by
          simp only [target_wcol]
          rw [Nat.mul_comm (coords t).1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrem_lt]
        have hdiv_jx : (tx * (s + 1) + (coords t).2) / (s + 1) = tx := by
          rw [Nat.mul_comm tx, Nat.mul_add_div (Nat.zero_lt_succ _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod_jy : (tx * (s + 1) + (coords t).2) % (s + 1) = (coords t).2 := by
          rw [Nat.mul_comm tx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [A, hnot_E, hsub_E, hdiv_t, hmod_tx, hnot_nc, hsub_nc,
                   hdiv_k0, hmod_k0, hdiv_jx, hmod_jy, and_self, ↓reduceIte, F.one_mul] at heq_row
        simp only [w, hct.1, htx, hct.2, and_self, ↓reduceIte]
        exact heq_row
      · intro wcol hwcol hne
        have hnot_nc : ¬ (n_c + wcol < n_c) := by omega
        have hsub_nc : n_c + wcol - n_c = wcol := Nat.add_sub_cancel_left _ _
        simp only [A, hnot_E, hsub_E, hdiv_t, hmod_tx, hnot_nc, hsub_nc, ↓reduceIte]
        have hnot_eq : ¬ (wcol / ((e + 1) * (s + 1)) = (coords t).1 ∧
            wcol % ((e + 1) * (s + 1)) / (s + 1) = tx ∧
            wcol % ((e + 1) * (s + 1)) % (s + 1) = (coords t).2) := by
          intro ⟨h1, h2, h3⟩
          apply hne
          have hd1 := Nat.div_add_mod wcol ((e + 1) * (s + 1))
          have hd2 := Nat.div_add_mod (wcol % ((e + 1) * (s + 1))) (s + 1)
          rw [h1] at hd1; rw [h2, h3] at hd2
          simp only [target_wcol]
          rw [Nat.mul_comm ((e + 1) * (s + 1)) (coords t).1] at hd1
          rw [Nat.mul_comm (s + 1) tx] at hd2
          omega
        simp only [hnot_eq, ↓reduceIte, zero_mul]
    -- 3. Prove c ≠ 0 using hker_inj!
    have hc_ne : ∃ i, i ≤ r ∧ c i ≠ polyXZero := by
      apply Classical.byContradiction
      intro hno
      have hall_c0 : ∀ i, i ≤ r → c i = polyXZero := by
        intro i hi
        apply Classical.byContradiction
        intro hne; exact hno ⟨i, hi, hne⟩
      -- Then L_op w j = 0 for all j < m
      have hLw0 : ∀ j, j < m → L_op sys.q sys.My r m w j = bZero := by
        intro j hj
        rw [← htele j hj]
        rw [bFinSum_congr (g := fun _ => bZero) (fun i hi => by
          rw [hall_c0 i (Nat.le_of_lt_succ hi), embedX_zero, bZero_mul])]
        exact bFinSum_const_zero _
      -- By hker_inj, w j = 0 for all j < m!
      have hw0 : ∀ j, j < m → w j = bZero := hker_inj w hw_deg hLw0 hw_proj0
      -- Contradiction with v col0 ≠ 0!
      by_cases hcol_c : col0 < n_c
      · have hi_le : col0 / (d + 1) ≤ r := by
          have : col0 / (d + 1) < r + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcol_c)
          omega
        have hjx_le : col0 % (d + 1) ≤ d := Nat.le_of_lt_succ (Nat.mod_lt col0 (Nat.zero_lt_succ d))
        have h0 := congrFun (hall_c0 (col0 / (d + 1)) hi_le) (col0 % (d + 1))
        simp only [c, polyXZero, hi_le, hjx_le, and_self, ↓reduceIte] at h0
        have hre : col0 / (d + 1) * (d + 1) + col0 % (d + 1) = col0 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod col0 (d + 1)
        rw [hre] at h0
        exact hcol0_ne h0
      · let wcol := col0 - n_c
        have hwcol_lt : wcol < n_w := by omega
        let k0 := wcol / ((e + 1) * (s + 1))
        let wrem := wcol % ((e + 1) * (s + 1))
        let jx := wrem / (s + 1)
        let jy := wrem % (s + 1)
        have hk0_lt : k0 < m := by
          have : wcol < ((e + 1) * (s + 1)) * m := by
            rw [Nat.mul_comm, ← Nat.mul_assoc]; exact hwcol_lt
          exact Nat.div_lt_of_lt_mul this
        have hjx_le : jx ≤ e := by
          have h1 : wrem < (s + 1) * (e + 1) := by
            rw [Nat.mul_comm]; exact Nat.mod_lt wcol (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h1)
        have hjy_le : jy ≤ s := Nat.le_of_lt_succ (Nat.mod_lt wrem (Nat.zero_lt_succ s))
        have h0 := congrFun (congrFun (hw0 k0 hk0_lt) jx) jy
        simp only [w, bZero, hk0_lt, hjx_le, hjy_le, and_self, ↓reduceIte] at h0
        have hre1 : k0 * ((e + 1) * (s + 1)) + wrem = wcol := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod wcol ((e + 1) * (s + 1))
        have hre2 : jx * (s + 1) + jy = wrem := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod wrem (s + 1)
        have hre3 : n_c + wcol = col0 := by omega
        rw [hre2, hre1, hre3] at h0
        exact hcol0_ne h0
    exact ⟨c, w, hc_ne, hc_deg, hw_deg, htele⟩

end OrderDegreeCurve

/-! ## Section 7: Differential-Module Soundness and Hyperbola Properties -/

section SoundnessAndHyperbola

variable {K : Type u} [F : CharZeroField K]

/-- An abstract differential module over `K[x, y]` with derivations `DxM, DyM`
    satisfying linearity and the Leibniz rule. -/
structure DiffModule (K : Type u) [CharZeroField K] (M : Type v) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : BPoly K → M → M
  DxM : M → M
  DyM : M → M
  add_assoc : ∀ u v w : M, add (add u v) w = add u (add v w)
  add_comm : ∀ u v : M, add u v = add v u
  zero_add : ∀ u : M, add zero u = u
  add_left_neg : ∀ u : M, add (neg u) u = zero
  smul_add : ∀ (p : BPoly K) (u v : M), smul p (add u v) = add (smul p u) (smul p v)
  add_smul : ∀ (p q : BPoly K) (u : M), smul (bAdd p q) u = add (smul p u) (smul q u)
  mul_smul : ∀ (p q : BPoly K) (u : M), smul (bMul p q) u = smul p (smul q u)
  one_smul : ∀ u : M, smul bOne u = u
  zero_smul : ∀ u : M, smul bZero u = zero
  DxM_add : ∀ u v : M, DxM (add u v) = add (DxM u) (DxM v)
  DyM_add : ∀ u v : M, DyM (add u v) = add (DyM u) (DyM v)
  DxM_smul : ∀ (p : BPoly K) (u : M), DxM (smul p u) = add (smul (bDx p) u) (smul p (DxM u))
  DyM_smul : ∀ (p : BPoly K) (u : M), DyM (smul p u) = add (smul (bDy p) u) (smul p (DyM u))

section ModuleLemmas

variable {M : Type v} (DM : DiffModule K M)

def mSub (u v : M) : M := DM.add u (DM.neg v)

def mSum (n : Nat) (f : Nat → M) : M :=
  match n with
  | 0 => DM.zero
  | n + 1 => DM.add (mSum n f) (f n)

def iterDx : Nat → M → M
  | 0, u => u
  | i + 1, u => DM.DxM (iterDx i u)

theorem m_add_zero (u : M) : DM.add u DM.zero = u := by rw [DM.add_comm, DM.zero_add]
theorem m_add_right_neg (u : M) : DM.add u (DM.neg u) = DM.zero := by rw [DM.add_comm, DM.add_left_neg]

theorem m_add_left_cancel {u v w : M} (h : DM.add u v = DM.add u w) : v = w := by
  have h1 := congrArg (DM.add (DM.neg u)) h
  rw [← DM.add_assoc, ← DM.add_assoc, DM.add_left_neg, DM.zero_add, DM.zero_add] at h1
  exact h1

theorem m_neg_eq_of_add_eq_zero {u v : M} (h : DM.add u v = DM.zero) : DM.neg u = v := by
  apply m_add_left_cancel DM (u := u); rw [m_add_right_neg, h]

theorem m_neg_smul (p : BPoly K) (u : M) : DM.smul (bNeg p) u = DM.neg (DM.smul p u) := by
  symm; apply m_neg_eq_of_add_eq_zero DM
  rw [← DM.add_smul, bAdd_comm, bAdd_left_neg, DM.zero_smul]

theorem m_sub_smul (p q : BPoly K) (u : M) :
    DM.smul (bSub p q) u = mSub DM (DM.smul p u) (DM.smul q u) := by
  rw [bSub_eq_add_neg, DM.add_smul, m_neg_smul]; rfl

theorem m_smul_zero (p : BPoly K) : DM.smul p DM.zero = DM.zero := by
  apply m_add_left_cancel DM (u := DM.smul p DM.zero)
  rw [← DM.smul_add, DM.zero_add, m_add_zero]

theorem mSum_zero (f : Nat → M) : mSum DM 0 f = DM.zero := rfl
theorem mSum_succ (n : Nat) (f : Nat → M) : mSum DM (n + 1) f = DM.add (mSum DM n f) (f n) := rfl

theorem mSum_congr {n : Nat} {f g : Nat → M} (h : ∀ i, i < n → f i = g i) :
    mSum DM n f = mSum DM n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [mSum_succ, mSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem mSum_const_zero (n : Nat) : mSum DM n (fun _ => DM.zero) = DM.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [mSum_succ, ih, DM.zero_add]

theorem mSum_add (n : Nat) (f g : Nat → M) :
    mSum DM n (fun i => DM.add (f i) (g i)) = DM.add (mSum DM n f) (mSum DM n g) := by
  induction n with
  | zero => exact (DM.zero_add DM.zero).symm
  | succ k ih =>
    rw [mSum_succ, mSum_succ, mSum_succ, ih]
    calc DM.add (DM.add (mSum DM k f) (mSum DM k g)) (DM.add (f k) (g k))
        = DM.add (mSum DM k f) (DM.add (mSum DM k g) (DM.add (f k) (g k))) := DM.add_assoc _ _ _
      _ = DM.add (mSum DM k f) (DM.add (f k) (DM.add (mSum DM k g) (g k))) := by
          rw [← DM.add_assoc (mSum DM k g), DM.add_comm (mSum DM k g) (f k), DM.add_assoc]
      _ = DM.add (DM.add (mSum DM k f) (f k)) (DM.add (mSum DM k g) (g k)) := (DM.add_assoc _ _ _).symm

theorem mSum_smul_left (p : BPoly K) (n : Nat) (f : Nat → M) :
    DM.smul p (mSum DM n f) = mSum DM n (fun i => DM.smul p (f i)) := by
  induction n with
  | zero => exact m_smul_zero DM p
  | succ k ih => rw [mSum_succ, mSum_succ, DM.smul_add, ih]

theorem mSum_bFinSum_smul (n : Nat) (p : Nat → BPoly K) (u : M) :
    DM.smul (bFinSum n p) u = mSum DM n (fun i => DM.smul (p i) u) := by
  induction n with
  | zero => exact DM.zero_smul u
  | succ k ih => rw [bFinSum_succ, DM.add_smul, ih, mSum_succ]

theorem mSum_swap (m n : Nat) (f : Nat → Nat → M) :
    mSum DM m (fun i => mSum DM n (fun j => f i j)) = mSum DM n (fun j => mSum DM m (fun i => f i j)) := by
  induction m with
  | zero => rw [mSum_zero]; symm; exact mSum_const_zero DM n
  | succ k ih =>
    rw [mSum_succ, ih]
    symm
    rw [← mSum_add]
    exact mSum_congr DM (fun j _ => mSum_succ DM k (fun i => f i j))

theorem mSum_single {n k : Nat} (hk : k < n) (f : Nat → M)
    (h0 : ∀ i, i < n → i ≠ k → f i = DM.zero) :
    mSum DM n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    rw [mSum_succ]
    by_cases hkm : k = m
    · subst hkm
      have hpre : mSum DM k f = DM.zero := by
        rw [mSum_congr DM (g := fun _ => DM.zero) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact mSum_const_zero DM k
      rw [hpre, DM.zero_add]
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      rw [h0 m (Nat.lt_succ_self m) (Ne.symm hkm), m_add_zero]
      exact ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)

theorem DxM_mSum (n : Nat) (f : Nat → M) :
    DM.DxM (mSum DM n f) = mSum DM n (fun i => DM.DxM (f i)) := by
  induction n with
  | zero =>
    have h0 : DM.DxM DM.zero = DM.zero := by
      apply m_add_left_cancel DM (u := DM.DxM DM.zero)
      rw [← DM.DxM_add, DM.zero_add, m_add_zero]
    exact h0
  | succ k ih => rw [mSum_succ, DM.DxM_add, ih, mSum_succ]

theorem DyM_mSum (n : Nat) (f : Nat → M) :
    DM.DyM (mSum DM n f) = mSum DM n (fun i => DM.DyM (f i)) := by
  induction n with
  | zero =>
    have h0 : DM.DyM DM.zero = DM.zero := by
      apply m_add_left_cancel DM (u := DM.DyM DM.zero)
      rw [← DM.DyM_add, DM.zero_add, m_add_zero]
    exact h0
  | succ k ih => rw [mSum_succ, DM.DyM_add, ih, mSum_succ]

theorem bDx_pow (q : BPoly K) (i : Nat) :
    bDx (bPow q i) = bMul (bSmul (F.natCast i) (bDx q)) (bPow q (i - 1)) := by
  induction i with
  | zero =>
    funext ix iy
    simp only [bPow, bDx, bOne, bMul, bSmul, F.natCast_zero, zero_mul]
    have h1 : ¬ (ix + 1 = 0 ∧ iy = 0) := by omega
    simp only [h1, ↓reduceIte, mul_zero]
    symm
    rw [finSum_congr (g := fun _ => F.zero) (fun a _ => finSum_const_zero _)]
    exact finSum_const_zero _
  | succ i ih =>
    simp only [bPow, Nat.add_sub_cancel]
    rw [bDx_mul, ih]
    cases i with
    | zero =>
      simp only [bPow, F.natCast_zero, F.natCast_succ, F.zero_add]
      have hsm0 : bSmul (F.zero (K := K)) (bDx q) = bZero := by funext ix iy; exact zero_mul _
      have hsm1 : bSmul (F.one (K := K)) (bDx q) = bDx q := by funext ix iy; exact F.one_mul _
      rw [hsm0, bZero_mul, bZero_mul, bZero_add, hsm1, bOne_mul, bMul_one]
    | succ k =>
      have hpow : bMul (bPow q k) q = bPow q (k + 1) := rfl
      rw [Nat.add_sub_cancel, bMul_assoc, hpow]
      have hsm_add : bAdd (bSmul (F.natCast (k + 1)) (bDx q)) (bDx q) =
          bSmul (F.natCast (k + 2)) (bDx q) := by
        funext ix iy
        simp only [bAdd, bSmul, F.natCast_succ, right_distrib, F.one_mul]
      rw [bMul_comm (bPow q (k + 1)) (bDx q), ← bMul_right_distrib, hsm_add]

theorem bPow_add (q : BPoly K) (a b : Nat) : bPow q (a + b) = bMul (bPow q a) (bPow q b) := by
  induction b with
  | zero => rw [Nat.add_zero, bPow, bMul_one]
  | succ k ih => rw [Nat.add_succ, bPow, bPow, ih, bMul_assoc]

/-- Soundness of `N_mat`: for any solution `f` of `q • D_x f = Mx • f`,
    we have `q^i • D_x^i(f_a) = ∑_b (N_mat sys i a b) • f_b`. -/
theorem N_mat_soundness {m : Nat} (sys : DFiniteSystem K m) (f : Nat → M)
    (hf_x : ∀ a, a < m → DM.smul sys.q (DM.DxM (f a)) = mSum DM m (fun b => DM.smul (sys.Mx a b) (f b))) :
    ∀ (i a : Nat), a < m →
      DM.smul (bPow sys.q i) (iterDx DM i (f a)) = mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b)) := by
  intro i
  induction i with
  | zero =>
    intro a ha
    simp only [bPow, iterDx, DM.one_smul, N_mat]
    symm
    rw [mSum_single DM ha]
    · simp [DM.one_smul]
    · intro b _ hne; simp [Ne.symm hne, DM.zero_smul]
  | succ i ih =>
    intro a ha
    have hstep := congrArg (fun u => DM.smul sys.q (DM.DxM u)) (ih a ha)
    rw [DM.DxM_smul, DM.smul_add, ← DM.mul_smul, ← DM.mul_smul] at hstep
    have hqpow : bMul sys.q (bPow sys.q i) = bPow sys.q (i + 1) := by
      rw [bMul_comm]; rfl
    rw [hqpow] at hstep
    have hqdx : bMul sys.q (bDx (bPow sys.q i)) = bMul (bSmul (F.natCast i) (bDx sys.q)) (bPow sys.q i) := by
      rw [bDx_pow]
      cases i with
      | zero =>
        have hsm0 : bSmul (F.zero (K := K)) (bDx sys.q) = bZero := by funext ix iy; exact zero_mul _
        simp only [F.natCast_zero, hsm0, bZero_mul, bMul_zero]
      | succ k =>
        rw [Nat.add_sub_cancel, ← bMul_assoc, bMul_comm sys.q _, bMul_assoc, bMul_comm sys.q (bPow sys.q k)]
        rfl
    rw [hqdx, DM.mul_smul, ih a ha] at hstep
    rw [DxM_mSum, mSum_smul_left DM sys.q] at hstep
    have hrhs : mSum DM m (fun b => DM.smul sys.q (DM.DxM (DM.smul (N_mat sys i a b) (f b)))) =
        DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
               (mSum DM m (fun b => DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b))) := by
      have h1 : mSum DM m (fun b => DM.smul sys.q (DM.DxM (DM.smul (N_mat sys i a b) (f b)))) =
          DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
                 (mSum DM m (fun k => DM.smul (N_mat sys i a k) (DM.smul sys.q (DM.DxM (f k))))) := by
        rw [← mSum_add]
        apply mSum_congr DM; intro b _
        rw [DM.DxM_smul, DM.smul_add, ← DM.mul_smul, ← DM.mul_smul, bMul_comm sys.q (N_mat sys i a b)]
        congr 1
        exact DM.mul_smul _ _ _
      rw [h1]
      congr 1
      have h2 : mSum DM m (fun k => DM.smul (N_mat sys i a k) (DM.smul sys.q (DM.DxM (f k)))) =
          mSum DM m (fun k => mSum DM m (fun b => DM.smul (bMul (N_mat sys i a k) (sys.Mx k b)) (f b))) := by
        apply mSum_congr DM; intro k hk
        rw [hf_x k hk, mSum_smul_left]
        exact mSum_congr DM (fun b _ => (DM.mul_smul _ _ _).symm)
      rw [h2, mSum_swap]
      apply mSum_congr DM; intro b _
      rw [mSum_bFinSum_smul]
    rw [hrhs] at hstep
    have hgoal : DM.smul (bPow sys.q (i + 1)) (iterDx DM (i + 1) (f a)) =
        mSub DM (DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
                     (mSum DM m (fun b => DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b))))
             (DM.smul (bSmul (F.natCast i) (bDx sys.q)) (mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b)))) := by
      unfold mSub
      rw [← hstep, DM.add_comm (DM.smul (bSmul _ _) _), DM.add_assoc, m_add_right_neg, m_add_zero]
      rfl
    rw [hgoal]
    have hfin : ∀ b, DM.smul (N_mat sys (i + 1) a b) (f b) =
        DM.add (DM.add (DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b))
                       (DM.neg (DM.smul (bMul (bSmul (F.natCast i) (bDx sys.q)) (N_mat sys i a b)) (f b))))
               (DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b)) := by
      intro b
      simp only [N_mat, DM.add_smul, m_sub_smul]; rfl
    rw [mSum_congr DM (fun b _ => hfin b), mSum_add, mSum_add]
    have hneg_sum : mSum DM m (fun b => DM.neg (DM.smul (bMul (bSmul (F.natCast i) (bDx sys.q)) (N_mat sys i a b)) (f b))) =
        DM.neg (DM.smul (bSmul (F.natCast i) (bDx sys.q)) (mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b)))) := by
      rw [mSum_smul_left]
      symm
      apply m_neg_eq_of_add_eq_zero DM
      rw [← mSum_add]
      rw [mSum_congr DM (g := fun _ => DM.zero) (fun b _ => by
        rw [← DM.mul_smul, m_add_right_neg])]
      exact mSum_const_zero DM m
    rw [hneg_sum]
    unfold mSub
    calc DM.add (DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
                        (mSum DM m (fun b => DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b))))
                (DM.neg (DM.smul (bSmul (F.natCast i) (bDx sys.q)) (mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b)))))
        = DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
                 (DM.add (mSum DM m (fun b => DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b)))
                         (DM.neg (DM.smul (bSmul (F.natCast i) (bDx sys.q)) (mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b)))))) :=
            DM.add_assoc _ _ _
      _ = DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
                 (DM.add (DM.neg (DM.smul (bSmul (F.natCast i) (bDx sys.q)) (mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b)))))
                         (mSum DM m (fun b => DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b)))) := by
            rw [DM.add_comm (mSum DM m (fun b => DM.smul (bFinSum _ _) _))]
      _ = DM.add (DM.add (mSum DM m (fun b => DM.smul (bMul sys.q (bDx (N_mat sys i a b))) (f b)))
                         (DM.neg (DM.smul (bSmul (F.natCast i) (bDx sys.q)) (mSum DM m (fun b => DM.smul (N_mat sys i a b) (f b))))))
                 (mSum DM m (fun b => DM.smul (bFinSum m (fun k => bMul (N_mat sys i a k) (sys.Mx k b))) (f b))) :=
            (DM.add_assoc _ _ _).symm

/-- **Telescoper Soundness Theorem:**
    Any `(c, w)` produced by `dfinite_order_degree_curve` yields an exact creative telescoping
    relation in every differential module `M` over `K[x, y]` for every solution `f` of `sys`:
    `q^r • (∑_{i=0}^r c_i(x) • D_x^i f_0) = q • D_y(∑_k w_k • f_k) - (r - 1)(D_y q) • (∑_k w_k • f_k)`. -/
theorem telescoper_soundness {m : Nat} (hm : 1 ≤ m) (sys : DFiniteSystem K m) (r : Nat)
    (c : Nat → PolyX K) (w : Nat → BPoly K)
    (htele : ∀ j, j < m →
      bFinSum (r + 1) (fun i => bMul (embedX (c i)) (bMul (bPow sys.q (r - i)) (N_mat sys i 0 j))) =
      L_op sys.q sys.My r m w j)
    (f : Nat → M)
    (hf_x : ∀ a, a < m → DM.smul sys.q (DM.DxM (f a)) = mSum DM m (fun b => DM.smul (sys.Mx a b) (f b)))
    (hf_y : ∀ a, a < m → DM.smul sys.q (DM.DyM (f a)) = mSum DM m (fun b => DM.smul (sys.My a b) (f b))) :
    DM.smul (bPow sys.q r) (mSum DM (r + 1) (fun i => DM.smul (embedX (c i)) (iterDx DM i (f 0)))) =
    mSub DM (DM.smul sys.q (DM.DyM (mSum DM m (fun k => DM.smul (w k) (f k)))))
         (DM.smul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (mSum DM m (fun k => DM.smul (w k) (f k)))) := by
  have hlhs : DM.smul (bPow sys.q r) (mSum DM (r + 1) (fun i => DM.smul (embedX (c i)) (iterDx DM i (f 0)))) =
      mSum DM m (fun j => DM.smul (bFinSum (r + 1) (fun i => bMul (embedX (c i)) (bMul (bPow sys.q (r - i)) (N_mat sys i 0 j)))) (f j)) := by
    rw [mSum_smul_left]
    have h1 : mSum DM (r + 1) (fun i => DM.smul (bPow sys.q r) (DM.smul (embedX (c i)) (iterDx DM i (f 0)))) =
        mSum DM (r + 1) (fun i => mSum DM m (fun j => DM.smul (bMul (embedX (c i)) (bMul (bPow sys.q (r - i)) (N_mat sys i 0 j))) (f j))) := by
      apply mSum_congr DM; intro i hi
      have hi_le : i ≤ r := Nat.le_of_lt_succ hi
      have hpow_split : bPow sys.q r = bMul (bPow sys.q (r - i)) (bPow sys.q i) := by
        rw [← bPow_add, Nat.sub_add_cancel hi_le]
      rw [← DM.mul_smul, hpow_split, bMul_comm (bMul (bPow sys.q (r - i)) (bPow sys.q i)) (embedX (c i)),
          ← bMul_assoc, DM.mul_smul, N_mat_soundness DM sys f hf_x i 0 (by omega), mSum_smul_left]
      apply mSum_congr DM; intro j _
      rw [← DM.mul_smul, bMul_assoc]
    rw [h1, mSum_swap]
    apply mSum_congr DM; intro j _
    rw [mSum_bFinSum_smul]
  rw [hlhs, mSum_congr DM (fun j hj => by rw [htele j hj])]
  symm
  rw [DyM_mSum, mSum_smul_left, mSum_smul_left]
  have h1 : mSum DM m (fun k => DM.smul sys.q (DM.DyM (DM.smul (w k) (f k)))) =
      DM.add (mSum DM m (fun j => DM.smul (bMul sys.q (bDy (w j))) (f j)))
             (mSum DM m (fun j => DM.smul (bFinSum m (fun k => bMul (w k) (sys.My k j))) (f j))) := by
    have h1a : mSum DM m (fun k => DM.smul sys.q (DM.DyM (DM.smul (w k) (f k)))) =
        DM.add (mSum DM m (fun k => DM.smul (bMul sys.q (bDy (w k))) (f k)))
               (mSum DM m (fun k => DM.smul (w k) (DM.smul sys.q (DM.DyM (f k))))) := by
      rw [← mSum_add]
      apply mSum_congr DM; intro k _
      rw [DM.DyM_smul, DM.smul_add, ← DM.mul_smul, ← DM.mul_smul, bMul_comm sys.q (w k)]
      congr 1
      exact DM.mul_smul _ _ _
    rw [h1a]
    congr 1
    have h1b : mSum DM m (fun k => DM.smul (w k) (DM.smul sys.q (DM.DyM (f k)))) =
        mSum DM m (fun k => mSum DM m (fun j => DM.smul (bMul (w k) (sys.My k j)) (f j))) := by
      apply mSum_congr DM; intro k hk
      rw [hf_y k hk, mSum_smul_left]
      exact mSum_congr DM (fun j _ => (DM.mul_smul _ _ _).symm)
    rw [h1b, mSum_swap]
    apply mSum_congr DM; intro j _
    rw [mSum_bFinSum_smul]
  rw [h1]
  have hL_exp : ∀ j, DM.smul (L_op sys.q sys.My r m w j) (f j) =
      DM.add (DM.add (DM.smul (bMul sys.q (bDy (w j))) (f j))
                     (DM.neg (DM.smul (bMul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (w j)) (f j))))
             (DM.smul (bFinSum m (fun k => bMul (w k) (sys.My k j))) (f j)) := by
    intro j; simp only [L_op, DM.add_smul, m_sub_smul]; rfl
  rw [mSum_congr DM (fun j _ => hL_exp j), mSum_add, mSum_add]
  have hneg_sum : mSum DM m (fun j => DM.neg (DM.smul (bMul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (w j)) (f j))) =
      DM.neg (mSum DM m (fun k => DM.smul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (DM.smul (w k) (f k)))) := by
    symm
    apply m_neg_eq_of_add_eq_zero DM
    rw [← mSum_add]
    rw [mSum_congr DM (g := fun _ => DM.zero) (fun j _ => by
      rw [← DM.mul_smul, m_add_right_neg])]
    exact mSum_const_zero DM m
  rw [hneg_sum]
  unfold mSub
  calc DM.add (DM.add (mSum DM m (fun j => DM.smul (bMul sys.q (bDy (w j))) (f j)))
                      (mSum DM m (fun j => DM.smul (bFinSum m (fun k => bMul (w k) (sys.My k j))) (f j))))
              (DM.neg (mSum DM m (fun k => DM.smul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (DM.smul (w k) (f k)))))
      = DM.add (mSum DM m (fun j => DM.smul (bMul sys.q (bDy (w j))) (f j)))
               (DM.add (mSum DM m (fun j => DM.smul (bFinSum m (fun k => bMul (w k) (sys.My k j))) (f j)))
                       (DM.neg (mSum DM m (fun k => DM.smul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (DM.smul (w k) (f k)))))) :=
          DM.add_assoc _ _ _
    _ = DM.add (mSum DM m (fun j => DM.smul (bMul sys.q (bDy (w j))) (f j)))
               (DM.add (DM.neg (mSum DM m (fun k => DM.smul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (DM.smul (w k) (f k)))))
                       (mSum DM m (fun j => DM.smul (bFinSum m (fun k => bMul (w k) (sys.My k j))) (f j)))) := by
          rw [DM.add_comm (mSum DM m (fun j => DM.smul (bFinSum _ _) _))]
    _ = DM.add (DM.add (mSum DM m (fun j => DM.smul (bMul sys.q (bDy (w j))) (f j)))
                       (DM.neg (mSum DM m (fun k => DM.smul (bSmul (F.natCast (r - 1)) (bDy sys.q)) (DM.smul (w k) (f k))))))
               (mSum DM m (fun j => DM.smul (bFinSum m (fun k => bMul (w k) (sys.My k j))) (f j))) :=
          (DM.add_assoc _ _ _).symm

end ModuleLemmas

/-! ### Hyperbolic Asymptotics and Monotonicity of `orderDegreeCurve` -/

/-- Horizontal asymptote `d_inf = m * (Gy + 1) * Bx + m * Gx * By` of the order-degree curve
    (when `By ≥ 1`). -/
def horizontalAsymptote (m Bx By Gx Gy : Nat) : Nat :=
  m * (Gy + 1) * Bx + m * Gx * By

/-- **Hyperbola Decomposition Theorem:**
    For `m ≥ 1`, `By ≥ 1`, `r ≥ m * (Gy + 1)`, the order-degree curve satisfies the exact
    hyperbolic form:
    `orderDegreeCurve m Bx By Gx Gy r = d_inf + (d_inf * (m * (Gy + 1) - 1) - m * Gx * Gy) / (r + 1 - m * (Gy + 1))`
    whenever `m * Gx * Gy ≤ d_inf * (m * (Gy + 1) - 1)` (in particular whenever `m * (Gy + 1) ≥ 2`). -/
theorem order_degree_curve_hyperbola {m Bx By Gx Gy r : Nat}
    (hm : 1 ≤ m) (hBy : 1 ≤ By) (hr : m * (Gy + 1) ≤ r)
    (hnonneg : m * Gx * Gy ≤ horizontalAsymptote m Bx By Gx Gy * (m * (Gy + 1) - 1)) :
    orderDegreeCurve m Bx By Gx Gy r =
      horizontalAsymptote m Bx By Gx Gy +
      (horizontalAsymptote m Bx By Gx Gy * (m * (Gy + 1) - 1) - m * Gx * Gy) /
        (r + 1 - m * (Gy + 1)) := by
  have hBy_ne : By ≠ 0 := by omega
  simp only [orderDegreeCurve, hBy_ne, ↓reduceIte]
  let d_inf := horizontalAsymptote m Bx By Gx Gy
  let den := r + 1 - m * (Gy + 1)
  have hden_pos : 0 < den := by omega
  have hr_eq : r = den + (m * (Gy + 1) - 1) := by
    have h1 : 1 ≤ m * (Gy + 1) := Nat.mul_pos (by omega) (Nat.zero_lt_succ Gy)
    omega
  have hnum_eq : m * (Gy + 1) * r * Bx + m * Gx * r * By = d_inf * r := by
    simp only [d_inf, horizontalAsymptote, Nat.add_mul]
    congr 1
    · rw [Nat.mul_assoc (m * (Gy + 1)) r Bx, Nat.mul_comm r Bx, ← Nat.mul_assoc]
    · rw [Nat.mul_assoc (m * Gx) r By, Nat.mul_comm r By, ← Nat.mul_assoc]
  rw [hnum_eq]
  have hsplit : d_inf * r - m * Gx * Gy =
      den * d_inf + (d_inf * (m * (Gy + 1) - 1) - m * Gx * Gy) := by
    have hnonneg' : m * Gx * Gy ≤ d_inf * (m * (Gy + 1) - 1) := hnonneg
    conv => lhs; lhs; rw [hr_eq]
    rw [Nat.mul_add, Nat.mul_comm d_inf den]
    omega
  rw [hsplit, Nat.mul_add_div hden_pos]

/-- **Monotonicity Theorem:**
    For `m ≥ 1`, `By ≥ 1`, and `m * Gx * Gy ≤ d_inf * (m * (Gy + 1) - 1)`,
    the order-degree curve is monotonically non-increasing in `r` for all `r ≥ m * (Gy + 1)`. -/
theorem order_degree_curve_antitone {m Bx By Gx Gy r1 r2 : Nat}
    (hm : 1 ≤ m) (hBy : 1 ≤ By) (hr1 : m * (Gy + 1) ≤ r1) (hle : r1 ≤ r2)
    (hnonneg : m * Gx * Gy ≤ horizontalAsymptote m Bx By Gx Gy * (m * (Gy + 1) - 1)) :
    orderDegreeCurve m Bx By Gx Gy r2 ≤ orderDegreeCurve m Bx By Gx Gy r1 := by
  have hr2 : m * (Gy + 1) ≤ r2 := Nat.le_trans hr1 hle
  rw [order_degree_curve_hyperbola hm hBy hr1 hnonneg,
      order_degree_curve_hyperbola hm hBy hr2 hnonneg]
  apply Nat.add_le_add_left
  apply Nat.div_le_div_left (by omega) (by omega)

end SoundnessAndHyperbola

end DFiniteODC

#print axioms DFiniteODC.dfinite_order_degree_curve
#print axioms DFiniteODC.telescoper_soundness
#print axioms DFiniteODC.order_degree_curve_hyperbola
#print axioms DFiniteODC.order_degree_curve_antitone


