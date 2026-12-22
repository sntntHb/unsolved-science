/-!
# Complete Resolution of Open Problem 21 (Basheer–Ahmad–Ali, 2022)
## Fermat and Pythagorean Triples in n-Cyclic Refined Neutrosophic Rings

Standalone pure Lean 4 (`Init`-only, zero external imports, zero custom axioms)
formalization resolving Open Problem 21 of:

  A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
  DOI: 10.54216/jnfs.030204.

Open Problem 21 asks:
  "Find an algorithm to find Fermat's triples (especially Pythagoras triples)
   in the n-cyclic refined neutrosophic rings?"

### Main Results Formalized
1. **Universal Ring Decomposition (`phi`, `psi`, `phi_mul`, `phi_rpow`)**:
   For every commutative ring `R` and every `n >= 1`, the n-cyclic refined neutrosophic
   ring `R_n(I)` is canonically isomorphic to `R x R[C_n]`, where `R[C_n]` is the cyclic
   group ring of order `n`. We verify the exact cyclic basis multiplication law
   `I_i * I_j = I_{i + j (mod n)}` (`basis_mul`, `I_elem_mul`).
2. **Exact Fermat & Pythagorean Splitting (`fermat_iff_split`, `pythagorean_iff_split`)**:
   `(X, Y, Z)` is an `m`-th Fermat triple (or Pythagorean triple for `m = 2`) in `R_n(I)`
   if and only if its classical part is one in `R` and its cyclic part is one in `R[C_n]`.
3. **Constructive Pythagorean Algorithm & Universal Parametrization**:
   - `pythagoreanGen` + `pythagoreanGen_sound`: constructive split Euclid-Brahmagupta
     generator producing Pythagorean triples in `R_n(I)` for all `n >= 1`.
   - `pythagorean_universal_param`: universal completeness scaling identity
     `2*(X+Z)*(X, Y, Z) = ((X+Z)^2 - Y^2, 2*(X+Z)*Y, (X+Z)^2 + Y^2)` holding for EVERY
     Pythagorean triple in ANY commutative ring `S` (hence every `R_n(I)`).
   - `pythagorean_iff_of_unit_sum` and `pythagorean_field_classification`: exact
     classification whenever `2` and `X + Z` are units, and complete dichotomy over fields
     of characteristic != 2.
   - `fermat_n2_iff` and `pythagorean_n2_iff`: exact integer projection theorem for `n = 2`,
     recovering the 2-cyclic case (Alfahal et al., 2023) as a special case.
4. **Three Constructive General-n Fermat Triple Algorithms (all `m >= 1`)**:
   - `fermatIdempotentGen` + `fermatIdempotentGen_sound` + `fermatIdempotentGen_nontrivial`:
     orthogonal idempotent family `(1 - I_n, I_n)` for all `n >= 1`, all `m >= 1`.
   - `fermatNormKernelGen` + `fermatNormKernelGen_sound` + `fermatNormKernelGen_nontrivial`:
     cyclic norm-kernel family inside `R[C_n]` for all `n >= 2`, all `m >= 1`.
   - `fermatCyclotomic6Gen` + `fermatCyclotomic6Gen_sound` + `fermatCyclotomic6Gen_nonorthogonal`:
     genuinely non-orthogonal cyclotomic Fermat triples for all `6 | n` and all `m = 6*k + 1`.
5. **Zero-Divisor Obstruction (`fermat_zero_divisor_obstruction`, `no_regular_fermat_triple`)**:
   Whenever `R` has no nontrivial `m`-th Fermat triples (such as `Z` for `m >= 3`),
   every Fermat triple `(X, Y, Z)` in `R_n(I)` must have at least one component with
   `a0 = 0` (annihilated by `1 - I_n != 0`) AND at least one component with total
   augmentation `0` (annihilated by `I_1 + ... + I_n != 0`); in particular, no regular
   (non-zero-divisor) Fermat triple exists in `R_n(I)`.
-/

namespace FermatTriplesCyclicNeutrosophic

-- ============================================================================
-- Section 1: Commutative Ring Infrastructure
-- ============================================================================

class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingLemmas

variable {R : Type u} [CommRing R]

def rsub (a b : R) : R := CommRing.add a (CommRing.neg b)

def rpow (a : R) : Nat → R
  | 0 => CommRing.one
  | m + 1 => CommRing.mul (rpow a m) a

def rtwo : R := CommRing.add CommRing.one CommRing.one

theorem add_zero (a : R) : CommRing.add a CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem neg_add (a : R) : CommRing.add (CommRing.neg a) a = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_neg]

theorem mul_one (a : R) : CommRing.mul a CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib (a b c : R) :
    CommRing.mul (CommRing.add a b) c = CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CommRing.add a b = CommRing.add a c) : b = c := by
  have h1 := congrArg (CommRing.add (CommRing.neg a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, neg_add, CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CommRing.add a c = CommRing.add b c) : a = b := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : R} (h : CommRing.add a b = CommRing.zero) : b = CommRing.neg a := by
  apply add_left_cancel (a := a)
  rw [h, CommRing.add_neg]

theorem neg_zero : CommRing.neg (CommRing.zero : R) = CommRing.zero := by
  symm
  exact neg_unique (CommRing.zero_add CommRing.zero)

theorem neg_neg (a : R) : CommRing.neg (CommRing.neg a) = a := by
  symm
  exact neg_unique (neg_add a)

theorem neg_add_rev (a b : R) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  symm
  apply neg_unique
  rw [CommRing.add_assoc, ← CommRing.add_assoc b, CommRing.add_comm b (CommRing.neg a),
      CommRing.add_assoc (CommRing.neg a), CommRing.add_neg, add_zero, CommRing.add_neg]

theorem mul_zero (a : R) : CommRing.mul a CommRing.zero = CommRing.zero := by
  apply add_left_cancel (a := CommRing.mul a CommRing.zero)
  rw [← CommRing.left_distrib, CommRing.zero_add, add_zero]

theorem zero_mul (a : R) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem mul_neg (a b : R) :
    CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  apply neg_unique
  rw [← CommRing.left_distrib, CommRing.add_neg, mul_zero]

theorem neg_mul (a b : R) :
    CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, mul_neg, CommRing.mul_comm]

theorem neg_mul_neg (a b : R) :
    CommRing.mul (CommRing.neg a) (CommRing.neg b) = CommRing.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem rsub_self (a : R) : rsub a a = CommRing.zero := CommRing.add_neg a

theorem rsub_zero (a : R) : rsub a CommRing.zero = a := by
  unfold rsub; rw [neg_zero, add_zero]

theorem zero_rsub (a : R) : rsub CommRing.zero a = CommRing.neg a := by
  unfold rsub; rw [CommRing.zero_add]

theorem add_rsub_cancel (a b : R) : rsub (CommRing.add a b) b = a := by
  unfold rsub; rw [CommRing.add_assoc, CommRing.add_neg, add_zero]

theorem rsub_add_cancel (a b : R) : CommRing.add (rsub a b) b = a := by
  unfold rsub; rw [CommRing.add_assoc, neg_add, add_zero]

theorem mul_rsub (a b c : R) :
    CommRing.mul a (rsub b c) = rsub (CommRing.mul a b) (CommRing.mul a c) := by
  unfold rsub; rw [CommRing.left_distrib, mul_neg]

theorem rsub_mul (a b c : R) :
    CommRing.mul (rsub a b) c = rsub (CommRing.mul a c) (CommRing.mul b c) := by
  unfold rsub; rw [right_distrib, neg_mul]

theorem rpow_zero (a : R) : rpow a 0 = CommRing.one := rfl

theorem rpow_one (a : R) : rpow a 1 = a := CommRing.one_mul a

theorem rpow_two (a : R) : rpow a 2 = CommRing.mul a a := by
  simp only [rpow, CommRing.one_mul]

theorem rpow_succ (a : R) (m : Nat) : rpow a (m + 1) = CommRing.mul (rpow a m) a := rfl

theorem rpow_add (a : R) (m k : Nat) :
    rpow a (m + k) = CommRing.mul (rpow a m) (rpow a k) := by
  induction k with
  | zero => rw [Nat.add_zero, rpow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rpow_succ, ih, rpow_succ, CommRing.mul_assoc]

theorem rpow_mul (a : R) (m k : Nat) : rpow a (m * k) = rpow (rpow a m) k := by
  induction k with
  | zero => rw [Nat.mul_zero, rpow_zero, rpow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow_succ]

theorem mul_rpow (a b : R) (m : Nat) :
    rpow (CommRing.mul a b) m = CommRing.mul (rpow a m) (rpow b m) := by
  induction m with
  | zero => simp only [rpow, CommRing.one_mul]
  | succ m ih =>
    simp only [rpow, ih]
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (rpow b m) a b,
        CommRing.mul_comm (rpow b m) a, CommRing.mul_assoc a (rpow b m) b,
        ← CommRing.mul_assoc]

theorem zero_rpow {m : Nat} (hm : 0 < m) : rpow (CommRing.zero : R) m = CommRing.zero := by
  cases m with
  | zero => contradiction
  | succ k => simp only [rpow, mul_zero]

theorem one_rpow (m : Nat) : rpow (CommRing.one : R) m = CommRing.one := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [rpow, ih, CommRing.one_mul]

theorem add_rpow_of_mul_zero {a b : R} (h : CommRing.mul a b = CommRing.zero)
    {m : Nat} (hm : 0 < m) :
    rpow (CommRing.add a b) m = CommRing.add (rpow a m) (rpow b m) := by
  cases m with
  | zero => contradiction
  | succ k =>
    induction k with
    | zero => simp only [rpow, CommRing.one_mul]
    | succ k ih =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      have ih' := ih hk
      rw [rpow_succ, ih', CommRing.left_distrib, right_distrib, right_distrib]
      have h1 : CommRing.mul (rpow a (k + 1)) b = CommRing.zero := by
        rw [rpow_succ, CommRing.mul_assoc, h, mul_zero]
      have h2 : CommRing.mul (rpow b (k + 1)) a = CommRing.zero := by
        rw [rpow_succ, CommRing.mul_assoc, CommRing.mul_comm b a, h, mul_zero]
      rw [h1, h2, add_zero, CommRing.zero_add]
      rfl

/-- Fermat triple of exponent `m`: `x^m + y^m = z^m`. -/
def IsFermatTriple (m : Nat) (x y z : R) : Prop :=
  CommRing.add (rpow x m) (rpow y m) = rpow z m

/-- Pythagorean triple: `x^2 + y^2 = z^2`. -/
def IsPythagoreanTriple (x y z : R) : Prop :=
  IsFermatTriple 2 x y z

/-- Zero divisor predicate in a commutative ring. -/
def IsZeroDivisor (x : R) : Prop :=
  ∃ y : R, y ≠ CommRing.zero ∧ CommRing.mul x y = CommRing.zero

end RingLemmas

instance : CommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

-- ============================================================================
-- Section 2: Finite Sums and Modular Index Arithmetic on `Fin n`
-- ============================================================================

section FinArithmetic

theorem neZero_pos (n : Nat) [NeZero n] : 0 < n :=
  Nat.pos_of_ne_zero (NeZero.ne n)

def finAdd {n : Nat} [NeZero n] (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ (neZero_pos n)⟩

def finSub {n : Nat} [NeZero n] (i j : Fin n) : Fin n :=
  ⟨(i.val + n - j.val) % n, Nat.mod_lt _ (neZero_pos n)⟩

def finZero {n : Nat} [NeZero n] : Fin n :=
  ⟨0, neZero_pos n⟩

theorem finAdd_comm {n : Nat} [NeZero n] (i j : Fin n) : finAdd i j = finAdd j i := by
  apply Fin.ext
  simp only [finAdd, Nat.add_comm]

theorem finAdd_zero {n : Nat} [NeZero n] (i : Fin n) : finAdd i finZero = i := by
  apply Fin.ext
  simp only [finAdd, finZero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

theorem finZero_add {n : Nat} [NeZero n] (i : Fin n) : finAdd finZero i = i := by
  rw [finAdd_comm, finAdd_zero]

theorem finSub_zero {n : Nat} [NeZero n] (i : Fin n) : finSub i finZero = i := by
  apply Fin.ext
  simp only [finSub, finZero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem finSub_self {n : Nat} [NeZero n] (i : Fin n) : finSub i i = finZero := by
  apply Fin.ext
  simp only [finSub, finZero]
  have h : i.val + n - i.val = n := by omega
  rw [h, Nat.mod_self]

theorem finSub_eq_zero_iff {n : Nat} [NeZero n] (i j : Fin n) :
    finSub i j = finZero ↔ i = j := by
  constructor
  · intro h
    have hv : (i.val + n - j.val) % n = 0 := by
      simpa only [finSub, finZero] using congrArg Fin.val h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : j.val ≤ i.val
    · have h1 : (i.val + n - j.val) % n = i.val - j.val := by
        rw [show i.val + n - j.val = (i.val - j.val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.val + n - j.val) % n = i.val + n - j.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · intro h; subst h; exact finSub_self i

theorem finSub_finSub_cancel {n : Nat} [NeZero n] (k i : Fin n) :
    finSub k (finSub k i) = i := by
  apply Fin.ext
  simp only [finSub]
  have hk := k.isLt
  have hi := i.isLt
  by_cases h : i.val ≤ k.val
  · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
      have : k.val + n - i.val = (k.val - i.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : k.val + n - (k.val - i.val) = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : (k.val + n - i.val) % n = k.val + n - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : k.val + n - (k.val + n - i.val) = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem finSub_finAdd {n : Nat} [NeZero n] (k i j : Fin n) :
    finSub k (finAdd i j) = finSub (finSub k i) j := by
  apply Fin.ext
  simp only [finSub, finAdd]
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : i.val + j.val < n
  · rw [Nat.mod_eq_of_lt hij]
    by_cases hki : i.val ≤ k.val
    · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
        have : k.val + n - i.val = (k.val - i.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : k.val + n - (i.val + j.val) = k.val - i.val + n - j.val := by omega
      rw [h2]
    · have h1 : (k.val + n - i.val) % n = k.val + n - i.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      by_cases hkj : i.val + j.val ≤ k.val + n
      · have h2 : k.val + n - i.val + n - j.val = (k.val + n - (i.val + j.val)) + n := by omega
        rw [h2, Nat.add_mod_right]
      · omega
  · have hmod : (i.val + j.val) % n = i.val + j.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hki : i.val ≤ k.val
    · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
        have : k.val + n - i.val = (k.val - i.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : k.val + n - (i.val + j.val - n) = (k.val - i.val + n - j.val) + n := by omega
      rw [h2, Nat.add_mod_right]
    · have h1 : (k.val + n - i.val) % n = k.val + n - i.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : k.val + n - (i.val + j.val - n) = k.val + n - i.val + n - j.val := by omega
      rw [h2]

theorem finAdd_finSub_cancel {n : Nat} [NeZero n] (k i : Fin n) :
    finAdd (finSub k i) i = k := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have hk := k.isLt
  have hi := i.isLt
  by_cases h : i.val ≤ k.val
  · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
      have : k.val + n - i.val = (k.val - i.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : k.val - i.val + i.val = k.val := by omega
    rw [h2, Nat.mod_eq_of_lt hk]
  · have h1 : (k.val + n - i.val) % n = k.val + n - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : k.val + n - i.val + i.val = k.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

end FinArithmetic

section FinSums

variable {R : Type u} [CommRing R]

def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => CommRing.zero
  | n + 1, f => CommRing.add (finSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (CommRing.zero : R)) = CommRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, CommRing.zero_add]

theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => CommRing.add (f i) (g i)) = CommRing.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp only [finSum, CommRing.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (finSum n (fun i => g i.castSucc)),
        CommRing.add_comm (finSum n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        CommRing.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← CommRing.add_assoc]

theorem finSum_neg (n : Nat) (f : Fin n → R) :
    finSum n (fun i => CommRing.neg (f i)) = CommRing.neg (finSum n f) := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ n ih =>
    simp only [finSum, ih, neg_add_rev]

theorem finSum_mul_left (n : Nat) (a : R) (f : Fin n → R) :
    CommRing.mul a (finSum n f) = finSum n (fun i => CommRing.mul a (f i)) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, CommRing.left_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Fin n → R) (a : R) :
    CommRing.mul (finSum n f) a = finSum n (fun i => CommRing.mul (f i) a) := by
  rw [CommRing.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => CommRing.mul_comm a (f i))

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

theorem finSum_single {n : Nat} (j : Fin n) (a : R) :
    finSum n (fun i => if i = j then a else CommRing.zero) = a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hjn : j.val = n
    · have hj : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn
      subst hj
      have h0 : finSum n (fun i : Fin n =>
          if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then a else CommRing.zero) = CommRing.zero := by
        rw [finSum_congr (g := fun _ => CommRing.zero)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have : i.val = n := congrArg Fin.val heq
            omega
          simp only [hne, ite_false]
      rw [h0]
      simp only [ite_true, CommRing.zero_add]
    · have hjlt : j.val < n := by have := j.isLt; omega
      let j' : Fin n := ⟨j.val, hjlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro heq; exact hjn (congrArg Fin.val heq).symm
      simp only [hne, ite_false, add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = j then a else CommRing.zero) =
          finSum n (fun i : Fin n => if i = j' then a else CommRing.zero) := by
        apply finSum_congr
        intro i
        have hiff : (i.castSucc = j) ↔ (i = j') := by
          constructor
          · intro h; apply Fin.ext; exact (congrArg Fin.val h : i.val = j.val)
          · intro h; apply Fin.ext; exact (congrArg Fin.val h : i.val = j.val)
        by_cases hi : i = j'
        · subst hi
          have hi' : j'.castSucc = j := Fin.ext rfl
          simp only [hi', ite_true]
        · have hi' : i.castSucc ≠ j := fun h => hi (hiff.mp h)
          simp only [hi, hi', ite_false]
      rw [hcongr, ih j']

theorem finSum_succ_first (n : Nat) (f : Fin (n + 1) → R) :
    finSum (n + 1) f = CommRing.add (f ⟨0, Nat.succ_pos n⟩) (finSum n (fun i => f i.succ)) := by
  induction n with
  | zero =>
    simp only [finSum, CommRing.zero_add, add_zero]
  | succ n ih =>
    change CommRing.add (finSum (n + 1) (fun i => f i.castSucc)) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = _
    rw [ih (fun i => f i.castSucc), CommRing.add_assoc]
    rfl

/-- Cyclic shift by +1 mod n preserves `finSum`. -/
theorem finSum_shift1 {n : Nat} [NeZero n] (f : Fin n → R) :
    finSum n (fun i => f ⟨(i.val + 1) % n, Nat.mod_lt _ (neZero_pos n)⟩) = finSum n f := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [finSum_succ_first m f]
    simp only [finSum]
    rw [CommRing.add_comm]
    congr 1
    · congr 1
      apply Fin.ext
      simp only [Nat.mod_self]
    · apply finSum_congr
      intro i
      congr 1
      apply Fin.ext
      simp only [Fin.castSucc, Fin.succ]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

/-- Arbitrary cyclic shift preserves `finSum`. -/
theorem finSum_shift {n : Nat} [NeZero n] (s : Nat) (f : Fin n → R) :
    finSum n (fun i => f ⟨(i.val + s) % n, Nat.mod_lt _ (neZero_pos n)⟩) = finSum n f := by
  induction s with
  | zero =>
    apply finSum_congr
    intro i
    congr 1
    apply Fin.ext
    simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ s ih =>
    have h1 := finSum_shift1 (fun i : Fin n => f ⟨(i.val + s) % n, Nat.mod_lt _ (neZero_pos n)⟩)
    rw [ih] at h1
    rw [← h1]
    apply finSum_congr
    intro i
    congr 1
    apply Fin.ext
    simp only [Nat.mod_add_mod]
    have : i.val + 1 + s = i.val + (s + 1) := by omega
    rw [this]

/-- Reflection `i ↦ n - 1 - i` preserves `finSum`. -/
theorem finSum_reflect (n : Nat) (f : Fin n → R) :
    finSum n (fun i => f ⟨n - 1 - i.val, by have := i.isLt; omega⟩) = finSum n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [finSum_succ_first m f]
    simp only [finSum]
    rw [CommRing.add_comm]
    congr 1
    · congr 1; apply Fin.ext; simp only; omega
    · have ih' := ih (fun j => f j.succ)
      rw [← ih']
      apply finSum_congr
      intro i
      congr 1
      apply Fin.ext
      simp only [Fin.castSucc, Fin.succ, Fin.castAdd, Fin.castLE]
      have := i.isLt
      omega

/-- Index reversal `i ↦ finSub k i` preserves `finSum`. -/
theorem finSum_sub_left {n : Nat} [NeZero n] (k : Fin n) (f : Fin n → R) :
    finSum n (fun i => f (finSub k i)) = finSum n f := by
  have h1 := finSum_shift (k.val + 1) f
  have h2 := finSum_reflect n (fun i : Fin n => f ⟨(i.val + (k.val + 1)) % n, Nat.mod_lt _ (neZero_pos n)⟩)
  rw [h1] at h2
  rw [← h2]
  apply finSum_congr
  intro i
  congr 1
  apply Fin.ext
  simp only [finSub]
  have hn := neZero_pos n
  have hi := i.isLt
  have hk := k.isLt
  have h : n - 1 - i.val + (k.val + 1) = k.val + n - i.val := by omega
  rw [h]

end FinSums

-- ============================================================================
-- Section 3: Cyclic Group Ring `R[C_n]` and n-Cyclic Refined Neutrosophic Ring `R_n(I)`
-- ============================================================================

/-- Cyclic group ring `R[C_n]` represented by coefficient vectors `Fin n → R`. -/
structure CyclicGroupRing (R : Type u) (n : Nat) where
  coeff : Fin n → R

namespace CyclicGroupRing

variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem ext {n : Nat} {u v : CyclicGroupRing R n} (h : ∀ k, u.coeff k = v.coeff k) : u = v := by
  cases u; cases v; congr; funext k; exact h k

def cgZero (n : Nat) : CyclicGroupRing R n := ⟨fun _ => CommRing.zero⟩

def cgOne (n : Nat) [NeZero n] : CyclicGroupRing R n :=
  ⟨fun k => if k = finZero then CommRing.one else CommRing.zero⟩

def cgBasis {n : Nat} (j : Fin n) : CyclicGroupRing R n :=
  ⟨fun k => if k = j then CommRing.one else CommRing.zero⟩

def cgAdd {n : Nat} (u v : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => CommRing.add (u.coeff k) (v.coeff k)⟩

def cgNeg {n : Nat} (u : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => CommRing.neg (u.coeff k)⟩

def cgMul {n : Nat} [NeZero n] (u v : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => finSum n (fun i => CommRing.mul (u.coeff i) (v.coeff (finSub k i)))⟩

def cgSmul {n : Nat} (a : R) (u : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => CommRing.mul a (u.coeff k)⟩

theorem cgMul_comm {n : Nat} [NeZero n] (u v : CyclicGroupRing R n) :
    cgMul u v = cgMul v u := by
  apply ext; intro k
  simp only [cgMul]
  rw [← finSum_sub_left k (fun i => CommRing.mul (u.coeff i) (v.coeff (finSub k i)))]
  apply finSum_congr; intro i
  rw [finSub_finSub_cancel, CommRing.mul_comm]

theorem cgMul_assoc {n : Nat} [NeZero n] (u v w : CyclicGroupRing R n) :
    cgMul (cgMul u v) w = cgMul u (cgMul v w) := by
  apply ext; intro k
  simp only [cgMul]
  have lhs_eq :
      finSum n (fun j => CommRing.mul (finSum n (fun i => CommRing.mul (u.coeff i) (v.coeff (finSub j i))))
        (w.coeff (finSub k j))) =
      finSum n (fun i => CommRing.mul (u.coeff i)
        (finSum n (fun j => CommRing.mul (v.coeff (finSub j i)) (w.coeff (finSub k j))))) := by
    rw [finSum_congr (fun j => finSum_mul_right n _ _)]
    rw [finSum_swap]
    apply finSum_congr; intro i
    rw [finSum_mul_left]
    apply finSum_congr; intro j
    exact CommRing.mul_assoc _ _ _
  rw [lhs_eq]
  apply finSum_congr; intro i
  congr 1
  -- Reindex j ↦ finAdd j i on the LHS inner sum
  have hshift := finSum_shift i.val (fun j : Fin n =>
    CommRing.mul (v.coeff (finSub j i)) (w.coeff (finSub k j)))
  rw [← hshift]
  apply finSum_congr; intro j
  have h1 : finSub (finAdd j i) i = j := by
    apply Fin.ext
    simp only [finSub, finAdd]
    have hj := j.isLt
    have hi := i.isLt
    by_cases hji : j.val + i.val < n
    · rw [Nat.mod_eq_of_lt hji]
      have : j.val + i.val + n - i.val = j.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hmod : (j.val + i.val) % n = j.val + i.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : j.val + i.val - n + n - i.val = j.val := by omega
      rw [this, Nat.mod_eq_of_lt hj]
  have h2 : finSub k (finAdd j i) = finSub (finSub k i) j := by
    rw [finAdd_comm, finSub_finAdd]
  have h3 : (⟨(j.val + i.val) % n, Nat.mod_lt _ (neZero_pos n)⟩ : Fin n) = finAdd j i := rfl
  rw [h3, h1, h2]

theorem cgOne_mul {n : Nat} [NeZero n] (u : CyclicGroupRing R n) :
    cgMul (cgOne n) u = u := by
  apply ext; intro k
  simp only [cgMul, cgOne]
  have hcongr : finSum n (fun i => CommRing.mul (if i = finZero then CommRing.one else CommRing.zero)
      (u.coeff (finSub k i))) =
      finSum n (fun i => if i = finZero then u.coeff k else CommRing.zero) := by
    apply finSum_congr; intro i
    by_cases hi : i = finZero
    · subst hi; simp only [ite_true, CommRing.one_mul, finSub_zero]
    · simp only [hi, ite_false, zero_mul]
  rw [hcongr, finSum_single]

theorem cgLeft_distrib {n : Nat} [NeZero n] (u v w : CyclicGroupRing R n) :
    cgMul u (cgAdd v w) = cgAdd (cgMul u v) (cgMul u w) := by
  apply ext; intro k
  simp only [cgMul, cgAdd]
  rw [← finSum_add]
  apply finSum_congr; intro i
  exact CommRing.left_distrib _ _ _

instance {n : Nat} [NeZero n] : CommRing (CyclicGroupRing R n) where
  zero := cgZero n
  one := cgOne n
  add := cgAdd
  neg := cgNeg
  mul := cgMul
  add_assoc a b c := ext fun k => CommRing.add_assoc (a.coeff k) (b.coeff k) (c.coeff k)
  add_comm a b := ext fun k => CommRing.add_comm (a.coeff k) (b.coeff k)
  zero_add a := ext fun k => CommRing.zero_add (a.coeff k)
  add_neg a := ext fun k => CommRing.add_neg (a.coeff k)
  mul_assoc := cgMul_assoc
  mul_comm := cgMul_comm
  one_mul := cgOne_mul
  left_distrib := cgLeft_distrib

theorem cgBasis_mul {n : Nat} [NeZero n] (i j : Fin n) :
    CommRing.mul (cgBasis (R := R) i) (cgBasis (R := R) j) = cgBasis (finAdd i j) := by
  apply ext; intro k
  change finSum n (fun t => CommRing.mul (if t = i then (CommRing.one : R) else CommRing.zero)
      (if finSub k t = j then (CommRing.one : R) else CommRing.zero)) =
    if k = finAdd i j then (CommRing.one : R) else CommRing.zero
  have hcongr : finSum n (fun t => CommRing.mul (if t = i then (CommRing.one : R) else CommRing.zero)
      (if finSub k t = j then (CommRing.one : R) else CommRing.zero)) =
      finSum n (fun t => if t = i then (if finSub k i = j then (CommRing.one : R) else CommRing.zero)
        else CommRing.zero) := by
    apply finSum_congr; intro t
    by_cases ht : t = i
    · subst ht; simp only [ite_true, CommRing.one_mul]
    · simp only [ht, ite_false, zero_mul]
  rw [hcongr, finSum_single]
  have hiff : finSub k i = j ↔ k = finAdd i j := by
    constructor
    · intro h
      rw [← finAdd_finSub_cancel k i, h, finAdd_comm]
    · intro h
      subst h
      rw [finAdd_comm]
      have h1 : finSub (finAdd j i) i = j := by
        apply Fin.ext; simp only [finSub, finAdd]
        have hj := j.isLt; have hi := i.isLt
        by_cases hji : j.val + i.val < n
        · rw [Nat.mod_eq_of_lt hji]
          have : j.val + i.val + n - i.val = j.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hmod : (j.val + i.val) % n = j.val + i.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : j.val + i.val - n + n - i.val = j.val := by omega
          rw [this, Nat.mod_eq_of_lt hj]
      exact h1
  by_cases h : k = finAdd i j
  · have h' : finSub k i = j := hiff.mpr h
    rw [h']
    simp only [h, ite_true]
  · have h' : finSub k i ≠ j := fun hh => h (hiff.mp hh)
    simp only [h, h', ite_false]

theorem cgBasis_rpow {n : Nat} [NeZero n] (j : Fin n) (m : Nat) :
    rpow (cgBasis (R := R) j) m =
      cgBasis ⟨(j.val * m) % n, Nat.mod_lt _ (neZero_pos n)⟩ := by
  induction m with
  | zero =>
    apply ext; intro k
    change (if k = finZero then CommRing.one else CommRing.zero) =
      if k = ⟨(j.val * 0) % n, _⟩ then CommRing.one else CommRing.zero
    have h0 : (⟨(j.val * 0) % n, Nat.mod_lt _ (neZero_pos n)⟩ : Fin n) = finZero := by
      apply Fin.ext; simp only [finZero, Nat.mul_zero, Nat.zero_mod]
    rw [h0]
  | succ m ih =>
    rw [rpow_succ, ih, cgBasis_mul]
    congr 1
    apply Fin.ext
    simp only [finAdd, Nat.mod_add_mod, Nat.mul_succ]

/-- Augmentation homomorphism `aug : R[C_n] → R`, summing all coefficients. -/
def aug {n : Nat} (u : CyclicGroupRing R n) : R := finSum n u.coeff

theorem aug_zero (n : Nat) : aug (cgZero (R := R) n) = CommRing.zero := finSum_zero n

theorem aug_one (n : Nat) [NeZero n] : aug (cgOne (R := R) n) = CommRing.one :=
  finSum_single finZero CommRing.one

theorem aug_add {n : Nat} (u v : CyclicGroupRing R n) :
    aug (cgAdd u v) = CommRing.add (aug u) (aug v) :=
  finSum_add n u.coeff v.coeff

theorem aug_mul {n : Nat} [NeZero n] (u v : CyclicGroupRing R n) :
    aug (cgMul u v) = CommRing.mul (aug u) (aug v) := by
  simp only [aug, cgMul]
  rw [finSum_swap]
  have h1 : finSum n (fun i => finSum n (fun k => CommRing.mul (u.coeff i) (v.coeff (finSub k i)))) =
      finSum n (fun i => CommRing.mul (u.coeff i) (finSum n v.coeff)) := by
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
    congr 1
    have hshift := finSum_shift (n - i.val) v.coeff
    rw [← hshift]
    apply finSum_congr; intro k
    congr 1
    apply Fin.ext
    simp only [finSub]
    have hk := k.isLt; have hi := i.isLt
    have : k.val + (n - i.val) = k.val + n - i.val := by omega
    rw [this]
  rw [h1, ← finSum_mul_right]

theorem aug_rpow {n : Nat} [NeZero n] (u : CyclicGroupRing R n) (m : Nat) :
    aug (rpow u m) = rpow (aug u) m := by
  induction m with
  | zero => exact aug_one n
  | succ m ih =>
    rw [rpow_succ, rpow_succ]
    change aug (cgMul (rpow u m) u) = CommRing.mul (rpow (aug u) m) (aug u)
    rw [aug_mul, ih]

/-- Norm element `N = sum_{k=0}^{n-1} e_k` in `R[C_n]`. -/
def cgNorm (n : Nat) : CyclicGroupRing R n := ⟨fun _ => CommRing.one⟩

theorem cgNorm_mul {n : Nat} [NeZero n] (w : CyclicGroupRing R n) :
    cgMul (cgNorm (R := R) n) w = cgSmul (aug w) (cgNorm n) := by
  apply ext; intro k
  simp only [cgMul, cgNorm, cgSmul, aug]
  rw [mul_one]
  have h1 : finSum n (fun i => CommRing.mul CommRing.one (w.coeff (finSub k i))) =
      finSum n (fun i => w.coeff (finSub k i)) :=
    finSum_congr (fun i => CommRing.one_mul _)
  rw [h1, finSum_sub_left]

theorem cgNorm_mul_kernel {n : Nat} [NeZero n] {w : CyclicGroupRing R n}
    (hw : aug w = CommRing.zero) :
    CommRing.mul (cgNorm (R := R) n) w = CommRing.zero := by
  change cgMul (cgNorm n) w = cgZero n
  rw [cgNorm_mul, hw]
  apply ext; intro k
  simp only [cgSmul, cgNorm, cgZero, zero_mul]

theorem cgSmul_mul {n : Nat} [NeZero n] (a : R) (u v : CyclicGroupRing R n) :
    CommRing.mul (cgSmul a u) v = cgSmul a (CommRing.mul u v) := by
  apply ext; intro k
  change finSum n (fun i => CommRing.mul (CommRing.mul a (u.coeff i)) (v.coeff (finSub k i))) =
    CommRing.mul a (finSum n (fun i => CommRing.mul (u.coeff i) (v.coeff (finSub k i))))
  rw [finSum_mul_left]
  apply finSum_congr; intro i
  exact CommRing.mul_assoc _ _ _

end CyclicGroupRing

/--
The n-cyclic refined neutrosophic ring `R_n(I)` over a commutative ring `R`.
An element represents `a0 + ind(1)*I_1 + ... + ind(n-1)*I_{n-1} + ind(0)*I_n`,
where `ind(0)` is the coefficient of `I_n` (residue `0 mod n`), so that
`I_i * I_j = I_{(i+j) mod n}` directly corresponds to `finAdd` on `Fin n`.
-/
structure CyclicNeutrosophic (R : Type u) (n : Nat) where
  a0 : R
  ind : Fin n → R

namespace CyclicNeutrosophic

variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem ext {n : Nat} {x y : CyclicNeutrosophic R n}
    (h0 : x.a0 = y.a0) (hf : ∀ k, x.ind k = y.ind k) : x = y := by
  cases x; cases y; simp only at h0 hf; subst h0; congr; funext k; exact hf k

def rnZero (n : Nat) : CyclicNeutrosophic R n :=
  ⟨CommRing.zero, fun _ => CommRing.zero⟩

def rnOne (n : Nat) : CyclicNeutrosophic R n :=
  ⟨CommRing.one, fun _ => CommRing.zero⟩

def rnAdd {n : Nat} (x y : CyclicNeutrosophic R n) : CyclicNeutrosophic R n :=
  ⟨CommRing.add x.a0 y.a0, fun k => CommRing.add (x.ind k) (y.ind k)⟩

def rnNeg {n : Nat} (x : CyclicNeutrosophic R n) : CyclicNeutrosophic R n :=
  ⟨CommRing.neg x.a0, fun k => CommRing.neg (x.ind k)⟩

def rnMul {n : Nat} [NeZero n] (x y : CyclicNeutrosophic R n) : CyclicNeutrosophic R n :=
  ⟨CommRing.mul x.a0 y.a0,
   fun k => CommRing.add
     (CommRing.add (CommRing.mul x.a0 (y.ind k)) (CommRing.mul y.a0 (x.ind k)))
     (finSum n (fun i => CommRing.mul (x.ind i) (y.ind (finSub k i))))⟩

/-- Canonical isomorphism `phi : R_n(I) → R × R[C_n]`. -/
def phi {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) : R × CyclicGroupRing R n :=
  (x.a0, ⟨fun k => if k = finZero then CommRing.add x.a0 (x.ind k) else x.ind k⟩)

/-- Canonical inverse isomorphism `psi : R × R[C_n] → R_n(I)`. -/
def psi {n : Nat} [NeZero n] (p : R × CyclicGroupRing R n) : CyclicNeutrosophic R n :=
  ⟨p.1, fun k => if k = finZero then rsub (p.2.coeff k) p.1 else p.2.coeff k⟩

theorem phi_psi {n : Nat} [NeZero n] (p : R × CyclicGroupRing R n) : phi (psi p) = p := by
  cases p with
  | mk a u =>
    simp only [phi, psi]
    congr 1
    apply CyclicGroupRing.ext; intro k
    simp only
    by_cases hk : k = finZero
    · simp only [hk, ite_true]
      rw [CommRing.add_comm, rsub_add_cancel]
    · simp only [hk, ite_false]

theorem psi_phi {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) : psi (phi x) = x := by
  apply ext
  · rfl
  · intro k
    simp only [phi, psi]
    by_cases hk : k = finZero
    · simp only [hk, ite_true]
      rw [CommRing.add_comm, add_rsub_cancel]
    · simp only [hk, ite_false]

theorem phi_injective {n : Nat} [NeZero n] {x y : CyclicNeutrosophic R n}
    (h : phi x = phi y) : x = y := by
  rw [← psi_phi x, ← psi_phi y, h]

theorem phi_zero (n : Nat) [NeZero n] :
    phi (rnZero (R := R) n) = (CommRing.zero, CommRing.zero) := by
  simp only [phi, rnZero]
  congr 1
  apply CyclicGroupRing.ext; intro k
  change (if k = finZero then CommRing.add CommRing.zero CommRing.zero else CommRing.zero) =
    CommRing.zero
  by_cases hk : k = finZero
  · simp only [hk, ite_true, CommRing.zero_add]
  · simp only [hk, ite_false]

theorem phi_one (n : Nat) [NeZero n] :
    phi (rnOne (R := R) n) = (CommRing.one, CommRing.one) := by
  simp only [phi, rnOne]
  congr 1
  apply CyclicGroupRing.ext; intro k
  change (if k = finZero then CommRing.add CommRing.one CommRing.zero else CommRing.zero) =
    if k = finZero then CommRing.one else CommRing.zero
  by_cases hk : k = finZero
  · simp only [hk, ite_true, add_zero]
  · simp only [hk, ite_false]

theorem phi_add {n : Nat} [NeZero n] (x y : CyclicNeutrosophic R n) :
    phi (rnAdd x y) = (CommRing.add (phi x).1 (phi y).1, CommRing.add (phi x).2 (phi y).2) := by
  simp only [phi, rnAdd]
  congr 1
  apply CyclicGroupRing.ext; intro k
  change (if k = finZero then CommRing.add (CommRing.add x.a0 y.a0) (CommRing.add (x.ind k) (y.ind k))
          else CommRing.add (x.ind k) (y.ind k)) =
    CommRing.add (if k = finZero then CommRing.add x.a0 (x.ind k) else x.ind k)
                 (if k = finZero then CommRing.add y.a0 (y.ind k) else y.ind k)
  by_cases hk : k = finZero
  · simp only [hk, ite_true]
    rw [CommRing.add_assoc, ← CommRing.add_assoc y.a0, CommRing.add_comm y.a0 (x.ind finZero),
        CommRing.add_assoc (x.ind finZero), ← CommRing.add_assoc]
  · simp only [hk, ite_false]

theorem phi_neg {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) :
    phi (rnNeg x) = (CommRing.neg (phi x).1, CommRing.neg (phi x).2) := by
  simp only [phi, rnNeg]
  congr 1
  apply CyclicGroupRing.ext; intro k
  change (if k = finZero then CommRing.add (CommRing.neg x.a0) (CommRing.neg (x.ind k))
          else CommRing.neg (x.ind k)) =
    CommRing.neg (if k = finZero then CommRing.add x.a0 (x.ind k) else x.ind k)
  by_cases hk : k = finZero
  · simp only [hk, ite_true, neg_add_rev]
  · simp only [hk, ite_false]

theorem phi_mul {n : Nat} [NeZero n] (x y : CyclicNeutrosophic R n) :
    phi (rnMul x y) = (CommRing.mul (phi x).1 (phi y).1, CommRing.mul (phi x).2 (phi y).2) := by
  simp only [phi, rnMul]
  congr 1
  apply CyclicGroupRing.ext; intro k
  change (if k = finZero then
            CommRing.add (CommRing.mul x.a0 y.a0)
              (CommRing.add
                (CommRing.add (CommRing.mul x.a0 (y.ind k)) (CommRing.mul y.a0 (x.ind k)))
                (finSum n (fun i => CommRing.mul (x.ind i) (y.ind (finSub k i)))))
          else
            CommRing.add
              (CommRing.add (CommRing.mul x.a0 (y.ind k)) (CommRing.mul y.a0 (x.ind k)))
              (finSum n (fun i => CommRing.mul (x.ind i) (y.ind (finSub k i))))) =
    finSum n (fun i =>
      CommRing.mul
        (if i = finZero then CommRing.add x.a0 (x.ind i) else x.ind i)
        (if finSub k i = finZero then CommRing.add y.a0 (y.ind (finSub k i)) else y.ind (finSub k i)))
  -- Rewrite the RHS sum by splitting `if i = 0 then x.a0 else 0` + `x.ind i`
  -- and `if finSub k i = 0 then y.a0 else 0` + `y.ind (finSub k i)`
  let dx : Fin n → R := fun i => if i = finZero then x.a0 else CommRing.zero
  let dy : Fin n → R := fun i => if finSub k i = finZero then y.a0 else CommRing.zero
  have hrhs :
      finSum n (fun i =>
        CommRing.mul
          (if i = finZero then CommRing.add x.a0 (x.ind i) else x.ind i)
          (if finSub k i = finZero then CommRing.add y.a0 (y.ind (finSub k i)) else y.ind (finSub k i))) =
      finSum n (fun i =>
        CommRing.add
          (CommRing.add (CommRing.mul (dx i) (dy i))
            (CommRing.add (CommRing.mul (dx i) (y.ind (finSub k i)))
                          (CommRing.mul (x.ind i) (dy i))))
          (CommRing.mul (x.ind i) (y.ind (finSub k i)))) := by
    apply finSum_congr; intro i
    have hx : (if i = finZero then CommRing.add x.a0 (x.ind i) else x.ind i) =
        CommRing.add (dx i) (x.ind i) := by
      simp only [dx]; by_cases hi : i = finZero
      · simp only [hi, ite_true]
      · simp only [hi, ite_false, CommRing.zero_add]
    have hy : (if finSub k i = finZero then CommRing.add y.a0 (y.ind (finSub k i))
               else y.ind (finSub k i)) =
        CommRing.add (dy i) (y.ind (finSub k i)) := by
      simp only [dy]; by_cases hi : finSub k i = finZero
      · simp only [hi, ite_true]
      · simp only [hi, ite_false, CommRing.zero_add]
    rw [hx, hy, CommRing.left_distrib, right_distrib, right_distrib]
    rw [CommRing.add_assoc, CommRing.add_assoc]
    congr 1
    rw [← CommRing.add_assoc, CommRing.add_comm (CommRing.mul (x.ind i) (dy i)),
        CommRing.add_assoc]
  rw [hrhs, finSum_add, finSum_add, finSum_add]
  -- Evaluate the three delta sums
  have hsum1 : finSum n (fun i => CommRing.mul (dx i) (dy i)) =
      if k = finZero then CommRing.mul x.a0 y.a0 else CommRing.zero := by
    have hcongr : finSum n (fun i => CommRing.mul (dx i) (dy i)) =
        finSum n (fun i => if i = finZero then
          (if k = finZero then CommRing.mul x.a0 y.a0 else CommRing.zero)
          else CommRing.zero) := by
      apply finSum_congr; intro i
      simp only [dx, dy]
      by_cases hi : i = finZero
      · subst hi; simp only [ite_true, finSub_zero]
        by_cases hk : k = finZero
        · simp only [hk, ite_true]
        · simp only [hk, ite_false, mul_zero]
      · simp only [hi, ite_false, zero_mul]
    rw [hcongr, finSum_single]
  have hsum2 : finSum n (fun i => CommRing.mul (dx i) (y.ind (finSub k i))) =
      CommRing.mul x.a0 (y.ind k) := by
    have hcongr : finSum n (fun i => CommRing.mul (dx i) (y.ind (finSub k i))) =
        finSum n (fun i => if i = finZero then CommRing.mul x.a0 (y.ind k) else CommRing.zero) := by
      apply finSum_congr; intro i
      simp only [dx]
      by_cases hi : i = finZero
      · subst hi; simp only [ite_true, finSub_zero]
      · simp only [hi, ite_false, zero_mul]
    rw [hcongr, finSum_single]
  have hsum3 : finSum n (fun i => CommRing.mul (x.ind i) (dy i)) =
      CommRing.mul y.a0 (x.ind k) := by
    have hcongr : finSum n (fun i => CommRing.mul (x.ind i) (dy i)) =
        finSum n (fun i => if i = k then CommRing.mul y.a0 (x.ind k) else CommRing.zero) := by
      apply finSum_congr; intro i
      simp only [dy]
      have hiff : finSub k i = finZero ↔ i = k := by
        rw [finSub_eq_zero_iff]; exact eq_comm
      by_cases hi : i = k
      · subst hi; have h1 : finSub i i = finZero := finSub_self i
        simp only [h1, ite_true, CommRing.mul_comm]
      · have h1 : finSub k i ≠ finZero := fun h => hi (hiff.mp h)
        simp only [h1, hi, ite_false, mul_zero]
    rw [hcongr, finSum_single]
  rw [hsum1, hsum2, hsum3]
  by_cases hk : k = finZero
  · simp only [hk, ite_true, CommRing.add_assoc]
  · simp only [hk, ite_false, CommRing.zero_add]

instance {n : Nat} [NeZero n] : CommRing (CyclicNeutrosophic R n) where
  zero := rnZero n
  one := rnOne n
  add := rnAdd
  neg := rnNeg
  mul := rnMul
  add_assoc a b c := by
    apply phi_injective
    simp only [phi_add, CommRing.add_assoc]
  add_comm a b := by
    apply phi_injective
    simp only [phi_add, CommRing.add_comm]
  zero_add a := by
    apply phi_injective
    simp only [phi_add, phi_zero, CommRing.zero_add]
  add_neg a := by
    apply phi_injective
    simp only [phi_add, phi_neg, phi_zero, CommRing.add_neg]
  mul_assoc a b c := by
    apply phi_injective
    simp only [phi_mul, CommRing.mul_assoc]
  mul_comm a b := by
    apply phi_injective
    simp only [phi_mul, CommRing.mul_comm]
  one_mul a := by
    apply phi_injective
    simp only [phi_mul, phi_one, CommRing.one_mul]
  left_distrib a b c := by
    apply phi_injective
    simp only [phi_mul, phi_add, CommRing.left_distrib]

theorem phi_rpow {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) (m : Nat) :
    phi (rpow x m) = (rpow (phi x).1 m, rpow (phi x).2 m) := by
  induction m with
  | zero => exact phi_one n
  | succ m ih =>
    rw [rpow_succ, rpow_succ, rpow_succ]
    change phi (rnMul (rpow x m) x) = _
    rw [phi_mul, ih]

theorem phi_zero_ring (n : Nat) [NeZero n] :
    phi (CommRing.zero : CyclicNeutrosophic R n) = (CommRing.zero, CommRing.zero) :=
  phi_zero n

/-- Explicit neutrosophic basis elements `I_k` (`k : Fin n`, with `0` representing `I_n`). -/
def rnBasis {n : Nat} (j : Fin n) : CyclicNeutrosophic R n :=
  ⟨CommRing.zero, fun k => if k = j then CommRing.one else CommRing.zero⟩

/-- Basis element `I_i` indexed by positive/natural integers `i` via `i mod n`. -/
def I_elem (R : Type u) [CommRing R] (n : Nat) [NeZero n] (i : Nat) : CyclicNeutrosophic R n :=
  rnBasis ⟨i % n, Nat.mod_lt i (neZero_pos n)⟩

/-- Verification of the exact Basheer–Ahmad–Ali cyclic multiplication law `I_i * I_j = I_{i+j}`. -/
theorem basis_mul {n : Nat} [NeZero n] (i j : Fin n) :
    CommRing.mul (rnBasis (R := R) i) (rnBasis (R := R) j) = rnBasis (finAdd i j) := by
  apply phi_injective
  have hphi : ∀ t : Fin n, phi (rnBasis (R := R) t) = (CommRing.zero, CyclicGroupRing.cgBasis t) := by
    intro t
    simp only [phi, rnBasis]
    congr 1
    apply CyclicGroupRing.ext; intro k
    change (if k = finZero then CommRing.add CommRing.zero (if k = t then CommRing.one else CommRing.zero)
            else if k = t then CommRing.one else CommRing.zero) =
      if k = t then CommRing.one else CommRing.zero
    by_cases hk : k = finZero
    · simp only [hk, ite_true, CommRing.zero_add]
    · simp only [hk, ite_false]
  change phi (rnMul (rnBasis i) (rnBasis j)) = phi (rnBasis (finAdd i j))
  rw [phi_mul, hphi, hphi, hphi]
  simp only [mul_zero, CyclicGroupRing.cgBasis_mul]

theorem I_elem_mul {n : Nat} [NeZero n] (i j : Nat) :
    CommRing.mul (I_elem R n i) (I_elem R n j) = I_elem R n (i + j) := by
  simp only [I_elem]
  rw [basis_mul]
  congr 1
  apply Fin.ext
  simp only [finAdd, Nat.mod_add_mod, Nat.add_mod_mod]

-- ============================================================================
-- Theorem 1: Exact Fermat & Pythagorean Splitting in `R_n(I)`
-- ============================================================================

/--
**Theorem 1 (Exact Fermat Triple Decomposition):**
For every commutative ring `R`, every `n >= 1`, and every exponent `m >= 0`,
`(X, Y, Z)` is an `m`-th Fermat triple in `R_n(I)` if and only if
its classical component is an `m`-th Fermat triple in `R` and its cyclic
component is an `m`-th Fermat triple in `R[C_n]`.
-/
theorem fermat_iff_split {n : Nat} [NeZero n] (m : Nat)
    (X Y Z : CyclicNeutrosophic R n) :
    IsFermatTriple m X Y Z ↔
      IsFermatTriple m (phi X).1 (phi Y).1 (phi Z).1 ∧
      IsFermatTriple m (phi X).2 (phi Y).2 (phi Z).2 := by
  unfold IsFermatTriple
  constructor
  · intro h
    have hphi := congrArg phi h
    change phi (rnAdd (rpow X m) (rpow Y m)) = phi (rpow Z m) at hphi
    rw [phi_add, phi_rpow, phi_rpow, phi_rpow] at hphi
    exact ⟨congrArg Prod.fst hphi, congrArg Prod.snd hphi⟩
  · rintro ⟨h1, h2⟩
    apply phi_injective
    change phi (rnAdd (rpow X m) (rpow Y m)) = phi (rpow Z m)
    rw [phi_add, phi_rpow, phi_rpow, phi_rpow]
    exact Prod.ext h1 h2

/-- Special case `m = 2`: Exact Pythagorean triple decomposition in `R_n(I)`. -/
theorem pythagorean_iff_split {n : Nat} [NeZero n]
    (X Y Z : CyclicNeutrosophic R n) :
    IsPythagoreanTriple X Y Z ↔
      IsPythagoreanTriple (phi X).1 (phi Y).1 (phi Z).1 ∧
      IsPythagoreanTriple (phi X).2 (phi Y).2 (phi Z).2 :=
  fermat_iff_split 2 X Y Z

-- ============================================================================
-- Section 4: Pythagorean Triples — Constructive Algorithm & Complete Theory
-- ============================================================================

/-- Ring-level Euclid-Brahmagupta Pythagorean identity holding in any commutative ring. -/
theorem euclid_pythagorean {S : Type u} [CommRing S] (k p q : S) :
    IsPythagoreanTriple
      (CommRing.mul k (rsub (rpow p 2) (rpow q 2)))
      (CommRing.mul rtwo (CommRing.mul k (CommRing.mul p q)))
      (CommRing.mul k (CommRing.add (rpow p 2) (rpow q 2))) := by
  unfold IsPythagoreanTriple IsFermatTriple
  simp only [rpow_two, rtwo, rsub]
  -- Expand k^2 * ((p^2 - q^2)^2 + (2*p*q)^2) = k^2 * (p^2 + q^2)^2
  -- First prove the base identity (p^2 - q^2)^2 + (2*p*q)^2 = (p^2 + q^2)^2
  have hbase : ∀ a b : S,
      CommRing.add
        (CommRing.mul (CommRing.add a (CommRing.neg b)) (CommRing.add a (CommRing.neg b)))
        (CommRing.mul (CommRing.add CommRing.one CommRing.one)
          (CommRing.mul (CommRing.add CommRing.one CommRing.one) (CommRing.mul a b))) =
      CommRing.mul (CommRing.add a b) (CommRing.add a b) := by
    intro a b
    -- (a - b)^2 = a^2 - 2ab + b^2 and 4ab + (a^2 - 2ab + b^2) = a^2 + 2ab + b^2 = (a + b)^2
    have h1 : CommRing.mul (CommRing.add a (CommRing.neg b)) (CommRing.add a (CommRing.neg b)) =
        CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
          (CommRing.neg (CommRing.add (CommRing.mul a b) (CommRing.mul a b))) := by
      rw [CommRing.left_distrib, right_distrib, right_distrib,
          mul_neg, neg_mul, neg_mul_neg, CommRing.mul_comm b a, neg_add_rev]
      rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.neg (CommRing.mul a b))
          (CommRing.neg (CommRing.mul a b)),
          CommRing.add_comm (CommRing.add (CommRing.neg (CommRing.mul a b))
            (CommRing.neg (CommRing.mul a b))) (CommRing.mul b b),
          ← CommRing.add_assoc]
    have h2 : CommRing.mul (CommRing.add CommRing.one CommRing.one)
          (CommRing.mul (CommRing.add CommRing.one CommRing.one) (CommRing.mul a b)) =
        CommRing.add (CommRing.add (CommRing.mul a b) (CommRing.mul a b))
          (CommRing.add (CommRing.mul a b) (CommRing.mul a b)) := by
      rw [right_distrib, CommRing.one_mul, right_distrib, CommRing.one_mul]
    have h3 : CommRing.mul (CommRing.add a b) (CommRing.add a b) =
        CommRing.add (CommRing.add (CommRing.mul a a) (CommRing.mul b b))
          (CommRing.add (CommRing.mul a b) (CommRing.mul a b)) := by
      rw [CommRing.left_distrib, right_distrib, right_distrib, CommRing.mul_comm b a]
      rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.mul a b) (CommRing.mul a b),
          CommRing.add_comm (CommRing.add (CommRing.mul a b) (CommRing.mul a b)) (CommRing.mul b b),
          ← CommRing.add_assoc]
    rw [h1, h2, h3, CommRing.add_assoc, ← CommRing.add_assoc (CommRing.neg _),
        neg_add, CommRing.zero_add]
  have h4 : ∀ a b c d : S,
      CommRing.mul (CommRing.mul a b) (CommRing.mul c d) =
      CommRing.mul (CommRing.mul a c) (CommRing.mul b d) := by
    intro a b c d
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc b c d, CommRing.mul_comm b c,
        CommRing.mul_assoc c b d, ← CommRing.mul_assoc]
  have hpq : CommRing.mul (CommRing.mul p p) (CommRing.mul q q) =
      CommRing.mul (CommRing.mul p q) (CommRing.mul p q) := h4 p p q q
  have hmul_k : ∀ u v : S,
      CommRing.mul (CommRing.mul k u) (CommRing.mul k v) =
      CommRing.mul (CommRing.mul k k) (CommRing.mul u v) :=
    fun u v => h4 k u k v
  have h2k :
      CommRing.mul (CommRing.mul (CommRing.add CommRing.one CommRing.one) (CommRing.mul k (CommRing.mul p q)))
        (CommRing.mul (CommRing.add CommRing.one CommRing.one) (CommRing.mul k (CommRing.mul p q))) =
      CommRing.mul (CommRing.mul k k)
        (CommRing.mul (CommRing.add CommRing.one CommRing.one)
          (CommRing.mul (CommRing.add CommRing.one CommRing.one)
            (CommRing.mul (CommRing.mul p p) (CommRing.mul q q)))) := by
    rw [hpq]
    let twoS := CommRing.add (CommRing.one : S) CommRing.one
    let pq := CommRing.mul p q
    change CommRing.mul (CommRing.mul twoS (CommRing.mul k pq))
        (CommRing.mul twoS (CommRing.mul k pq)) =
      CommRing.mul (CommRing.mul k k) (CommRing.mul twoS (CommRing.mul twoS (CommRing.mul pq pq)))
    rw [h4 twoS (CommRing.mul k pq) twoS (CommRing.mul k pq),
        h4 k pq k pq, CommRing.mul_comm (CommRing.mul twoS twoS),
        CommRing.mul_assoc, CommRing.mul_comm (CommRing.mul pq pq),
        CommRing.mul_assoc twoS twoS]
  rw [hmul_k, hmul_k, h2k, ← CommRing.left_distrib, hbase]

/--
**Algorithm 1 (`pythagoreanGen`)**:
Constructive split Euclid-Brahmagupta algorithm generating Pythagorean triples
in `R_n(I)` from arbitrary independent parameters `(k0, p0, q0) ∈ R^3` and
`(K, P, Q) ∈ R[C_n]^3`.
-/
def pythagoreanGen {n : Nat} [NeZero n]
    (k0 p0 q0 : R) (K P Q : CyclicGroupRing R n) :
    CyclicNeutrosophic R n × CyclicNeutrosophic R n × CyclicNeutrosophic R n :=
  (psi (CommRing.mul k0 (rsub (rpow p0 2) (rpow q0 2)),
        CommRing.mul K (rsub (rpow P 2) (rpow Q 2))),
   psi (CommRing.mul rtwo (CommRing.mul k0 (CommRing.mul p0 q0)),
        CommRing.mul rtwo (CommRing.mul K (CommRing.mul P Q))),
   psi (CommRing.mul k0 (CommRing.add (rpow p0 2) (rpow q0 2)),
        CommRing.mul K (CommRing.add (rpow P 2) (rpow Q 2))))

/-- **Theorem 2 (Soundness of Algorithm 1):** Every output of `pythagoreanGen` is a Pythagorean triple. -/
theorem pythagoreanGen_sound {n : Nat} [NeZero n]
    (k0 p0 q0 : R) (K P Q : CyclicGroupRing R n) :
    let t := pythagoreanGen k0 p0 q0 K P Q
    IsPythagoreanTriple t.1 t.2.1 t.2.2 := by
  simp only [pythagoreanGen]
  rw [pythagorean_iff_split, phi_psi, phi_psi, phi_psi]
  exact ⟨euclid_pythagorean k0 p0 q0, euclid_pythagorean K P Q⟩

/--
**Theorem 3A (Universal Completeness Scaling Identity):**
For EVERY Pythagorean triple `(X, Y, Z)` in ANY commutative ring `S` (and hence in
every `R_n(I)` for all `n >= 1`), setting `P = X + Z`, `Q = Y`, and `D = 2*(X + Z)`
ALWAYS satisfies:
  `D * X = P^2 - Q^2`, `D * Y = 2 * P * Q`, `D * Z = P^2 + Q^2`.
-/
theorem pythagorean_universal_param {S : Type u} [CommRing S] {X Y Z : S}
    (h : IsPythagoreanTriple X Y Z) :
    let P := CommRing.add X Z
    let Q := Y
    let D := CommRing.mul rtwo P
    CommRing.mul D X = rsub (rpow P 2) (rpow Q 2) ∧
    CommRing.mul D Y = CommRing.mul rtwo (CommRing.mul P Q) ∧
    CommRing.mul D Z = CommRing.add (rpow P 2) (rpow Q 2) := by
  unfold IsPythagoreanTriple IsFermatTriple at h
  simp only [rpow_two] at h ⊢
  have hY2 : CommRing.mul Y Y = rsub (CommRing.mul Z Z) (CommRing.mul X X) := by
    rw [← h, CommRing.add_comm (CommRing.mul X X), add_rsub_cancel]
  have hXZ2 : CommRing.mul (CommRing.add X Z) (CommRing.add X Z) =
      CommRing.add (CommRing.add (CommRing.mul X X) (CommRing.mul Z Z))
        (CommRing.add (CommRing.mul X Z) (CommRing.mul X Z)) := by
    rw [CommRing.left_distrib, right_distrib, right_distrib, CommRing.mul_comm Z X]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.mul X Z) (CommRing.mul X Z),
        CommRing.add_comm (CommRing.add (CommRing.mul X Z) (CommRing.mul X Z)) (CommRing.mul Z Z),
        ← CommRing.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · -- D * X = (X+Z)^2 - Y^2
    rw [hY2, hXZ2]
    simp only [rtwo, rsub]
    rw [right_distrib, CommRing.one_mul, right_distrib, right_distrib,
        CommRing.mul_comm Z X, neg_add_rev, neg_neg]
    rw [CommRing.add_assoc (CommRing.add (CommRing.mul X X) (CommRing.mul Z Z)),
        CommRing.add_comm (CommRing.add (CommRing.mul X Z) (CommRing.mul X Z)),
        ← CommRing.add_assoc (CommRing.add (CommRing.mul X X) (CommRing.mul Z Z)),
        CommRing.add_assoc (CommRing.mul X X) (CommRing.mul Z Z),
        ← CommRing.add_assoc (CommRing.mul Z Z) (CommRing.neg (CommRing.mul Z Z)),
        CommRing.add_neg, CommRing.zero_add]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.mul X Z) (CommRing.mul X X),
        CommRing.add_comm (CommRing.mul X Z) (CommRing.mul X X),
        CommRing.add_assoc (CommRing.mul X X), ← CommRing.add_assoc]
  · -- D * Y = 2 * (X+Z) * Y
    exact CommRing.mul_assoc _ _ _
  · -- D * Z = (X+Z)^2 + Y^2
    rw [hY2, hXZ2]
    simp only [rtwo, rsub]
    rw [right_distrib, CommRing.one_mul, right_distrib, right_distrib]
    -- LHS: (X*Z + Z*Z) + (X*Z + Z*Z)
    -- RHS: ((X*X + Z*Z) + (X*Z + X*Z)) + (Z*Z + -(X*X))
    rw [CommRing.add_assoc (CommRing.add (CommRing.mul X X) (CommRing.mul Z Z)),
        CommRing.add_comm (CommRing.add (CommRing.mul X Z) (CommRing.mul X Z)),
        ← CommRing.add_assoc (CommRing.add (CommRing.mul X X) (CommRing.mul Z Z)),
        CommRing.add_comm (CommRing.mul Z Z) (CommRing.neg (CommRing.mul X X)),
        CommRing.add_comm (CommRing.mul X X) (CommRing.mul Z Z),
        CommRing.add_assoc (CommRing.mul Z Z) (CommRing.mul X X),
        ← CommRing.add_assoc (CommRing.mul X X) (CommRing.neg (CommRing.mul X X)),
        CommRing.add_neg, CommRing.zero_add]
    rw [CommRing.add_assoc (CommRing.mul X Z),
        ← CommRing.add_assoc (CommRing.mul Z Z) (CommRing.mul X Z),
        CommRing.add_comm (CommRing.mul Z Z) (CommRing.mul X Z),
        CommRing.add_assoc (CommRing.mul X Z) (CommRing.mul Z Z),
        ← CommRing.add_assoc (CommRing.mul X Z) (CommRing.mul X Z),
        CommRing.add_comm (CommRing.add (CommRing.mul X Z) (CommRing.mul X Z))]

/--
**Theorem 3B (Exact Classification for Unit-Sum Pythagorean Triples):**
In any commutative ring `S` where `2` is a unit (`2 * inv2 = 1`) and `X + Z` is a unit
(`(X + Z) * u = 1`), `(X, Y, Z)` is a Pythagorean triple if and only if it equals
`(k*(1 - q^2), 2*k*q, k*(1 + q^2))` with `k = inv2*(X + Z)` and `q = Y*u`.
-/
theorem pythagorean_iff_of_unit_sum {S : Type u} [CommRing S]
    {inv2 u X Y Z : S}
    (h2 : CommRing.mul rtwo inv2 = CommRing.one)
    (hu : CommRing.mul (CommRing.add X Z) u = CommRing.one) :
    IsPythagoreanTriple X Y Z ↔
      let k := CommRing.mul inv2 (CommRing.add X Z)
      let q := CommRing.mul Y u
      X = CommRing.mul k (rsub (rpow CommRing.one 2) (rpow q 2)) ∧
      Y = CommRing.mul rtwo (CommRing.mul k (CommRing.mul CommRing.one q)) ∧
      Z = CommRing.mul k (CommRing.add (rpow CommRing.one 2) (rpow q 2)) := by
  constructor
  · intro h
    have hparam := pythagorean_universal_param h
    rcases hparam with ⟨hX, hY, hZ⟩
    have hDinv : CommRing.mul (CommRing.mul rtwo (CommRing.add X Z)) (CommRing.mul inv2 u) = CommRing.one := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (CommRing.add X Z) inv2 u,
          CommRing.mul_comm (CommRing.add X Z) inv2, CommRing.mul_assoc inv2,
          hu, mul_one, h2]
    have hcancel : ∀ a b : S, CommRing.mul (CommRing.mul rtwo (CommRing.add X Z)) a = b →
        a = CommRing.mul (CommRing.mul inv2 u) b := by
      intro a b hab
      have h1 := congrArg (CommRing.mul (CommRing.mul inv2 u)) hab
      rw [← CommRing.mul_assoc, CommRing.mul_comm (CommRing.mul inv2 u), hDinv, CommRing.one_mul] at h1
      exact h1
    have hX' := hcancel X _ hX
    have hZ' := hcancel Z _ hZ
    -- Factor out (X+Z)^2 using (X+Z)*u = 1
    have hP2 : CommRing.mul (CommRing.mul inv2 u) (rpow (CommRing.add X Z) 2) =
        CommRing.mul (CommRing.mul inv2 (CommRing.add X Z)) (rpow CommRing.one 2) := by
      simp only [rpow_two, mul_one]
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc u (CommRing.add X Z),
          CommRing.mul_comm u (CommRing.add X Z), hu, CommRing.one_mul]
    have hQ2 : CommRing.mul (CommRing.mul inv2 u) (rpow Y 2) =
        CommRing.mul (CommRing.mul inv2 (CommRing.add X Z)) (rpow (CommRing.mul Y u) 2) := by
      simp only [rpow_two]
      have hu2 : CommRing.mul (CommRing.add X Z) (CommRing.mul (CommRing.mul Y u) (CommRing.mul Y u)) =
          CommRing.mul u (CommRing.mul Y Y) := by
        have hYu : CommRing.mul (CommRing.mul Y u) (CommRing.mul Y u) =
            CommRing.mul (CommRing.mul Y Y) (CommRing.mul u u) := by
          rw [CommRing.mul_assoc, ← CommRing.mul_assoc u Y u, CommRing.mul_comm u Y,
              CommRing.mul_assoc Y u u, ← CommRing.mul_assoc]
        rw [hYu, CommRing.mul_comm (CommRing.mul Y Y), ← CommRing.mul_assoc,
            ← CommRing.mul_assoc (CommRing.add X Z) u u, hu, CommRing.one_mul]
      rw [CommRing.mul_assoc, CommRing.mul_assoc, hu2]
    refine ⟨?_, ?_, ?_⟩
    · calc X = CommRing.mul (CommRing.mul inv2 u) (rsub (rpow (CommRing.add X Z) 2) (rpow Y 2)) := hX'
        _ = rsub (CommRing.mul (CommRing.mul inv2 u) (rpow (CommRing.add X Z) 2))
                 (CommRing.mul (CommRing.mul inv2 u) (rpow Y 2)) := mul_rsub _ _ _
        _ = rsub (CommRing.mul (CommRing.mul inv2 (CommRing.add X Z)) (rpow CommRing.one 2))
                 (CommRing.mul (CommRing.mul inv2 (CommRing.add X Z)) (rpow (CommRing.mul Y u) 2)) := by
            rw [hP2, hQ2]
        _ = CommRing.mul (CommRing.mul inv2 (CommRing.add X Z))
              (rsub (rpow CommRing.one 2) (rpow (CommRing.mul Y u) 2)) := (mul_rsub _ _ _).symm
    · rw [CommRing.one_mul, ← CommRing.mul_assoc rtwo, CommRing.mul_comm rtwo,
          CommRing.mul_assoc inv2, CommRing.mul_comm (CommRing.add X Z) rtwo,
          ← CommRing.mul_assoc inv2 rtwo, CommRing.mul_comm inv2 rtwo, h2, CommRing.one_mul,
          ← CommRing.mul_assoc, CommRing.mul_comm (CommRing.add X Z) Y,
          CommRing.mul_assoc Y, hu, mul_one]
    · calc Z = CommRing.mul (CommRing.mul inv2 u) (CommRing.add (rpow (CommRing.add X Z) 2) (rpow Y 2)) := hZ'
        _ = CommRing.add (CommRing.mul (CommRing.mul inv2 u) (rpow (CommRing.add X Z) 2))
                         (CommRing.mul (CommRing.mul inv2 u) (rpow Y 2)) := CommRing.left_distrib _ _ _
        _ = CommRing.add (CommRing.mul (CommRing.mul inv2 (CommRing.add X Z)) (rpow CommRing.one 2))
                         (CommRing.mul (CommRing.mul inv2 (CommRing.add X Z)) (rpow (CommRing.mul Y u) 2)) := by
            rw [hP2, hQ2]
        _ = CommRing.mul (CommRing.mul inv2 (CommRing.add X Z))
              (CommRing.add (rpow CommRing.one 2) (rpow (CommRing.mul Y u) 2)) := (CommRing.left_distrib _ _ _).symm
  · rintro ⟨hX, hY, hZ⟩
    have hpyth := euclid_pythagorean (CommRing.mul inv2 (CommRing.add X Z)) CommRing.one (CommRing.mul Y u)
    rw [← hX, ← hY, ← hZ] at hpyth
    exact hpyth

/--
**Theorem 3C (Complete Field Dichotomy):**
Over any commutative ring `F` in which every nonzero element has an inverse
(a field) and `2 != 0`, EVERY Pythagorean triple `(x, y, z)` in `F` is either
degenerate (`x + z = 0 ∧ y = 0`) or of the exact form `(k*(1 - q^2), 2*k*q, k*(1 + q^2))`.
-/
theorem pythagorean_field_classification {F : Type u} [CommRing F]
    (hinv : ∀ a : F, a ≠ CommRing.zero → ∃ b : F, CommRing.mul a b = CommRing.one)
    (h2ne : (rtwo : F) ≠ CommRing.zero)
    (x y z : F) (h : IsPythagoreanTriple x y z) :
    (CommRing.add x z = CommRing.zero ∧ y = CommRing.zero) ∨
    ∃ k q : F,
      x = CommRing.mul k (rsub CommRing.one (rpow q 2)) ∧
      y = CommRing.mul rtwo (CommRing.mul k q) ∧
      z = CommRing.mul k (CommRing.add CommRing.one (rpow q 2)) := by
  by_cases hxz : CommRing.add x z = CommRing.zero
  · left
    refine ⟨hxz, ?_⟩
    unfold IsPythagoreanTriple IsFermatTriple at h
    simp only [rpow_two] at h
    have hx : x = CommRing.neg z := by
      have := neg_unique (CommRing.add_comm x z ▸ hxz); exact this
    rw [hx, neg_mul_neg] at h
    have hy2 : CommRing.mul y y = CommRing.zero := by
      apply add_left_cancel (a := CommRing.mul z z)
      rw [h, add_zero]
    by_cases hy : y = CommRing.zero
    · exact hy
    · exfalso
      rcases hinv y hy with ⟨u, hu⟩
      have h1 : CommRing.mul (CommRing.mul y y) u = CommRing.zero := by rw [hy2, zero_mul]
      rw [CommRing.mul_assoc, hu, mul_one] at h1
      exact hy h1
  · right
    rcases hinv rtwo h2ne with ⟨inv2, h2⟩
    rcases hinv (CommRing.add x z) hxz with ⟨u, hu⟩
    have hiff := (pythagorean_iff_of_unit_sum h2 hu).mp h
    refine ⟨CommRing.mul inv2 (CommRing.add x z), CommRing.mul y u, ?_⟩
    simp only [rpow_two, CommRing.one_mul] at hiff ⊢
    exact hiff

/--
**Theorem 3D (Recovery of the `n = 2` Case — Alfahal et al., 2023):**
For `n = 2` over `Int`, the canonical ring embedding `emb2 : Z_2(I) → Z × Z × Z`
maps `a0 + a1*I_1 + a2*I_2` (stored as `(a0, ind 0 = a2, ind 1 = a1)`) to
`(a0, a0 + a2 + a1, a0 + a2 - a1)`, and `(X, Y, Z)` is an `m`-th Fermat triple
in `Z_2(I)` if and only if all three integer components are classical `m`-th
Fermat triples in `Z`.
-/
def emb2 (x : CyclicNeutrosophic Int 2) : Int × Int × Int :=
  (x.a0, x.a0 + x.ind ⟨0, by decide⟩ + x.ind ⟨1, by decide⟩,
         x.a0 + x.ind ⟨0, by decide⟩ - x.ind ⟨1, by decide⟩)

theorem emb2_injective {x y : CyclicNeutrosophic Int 2} (h : emb2 x = emb2 y) : x = y := by
  have h1 : x.a0 = y.a0 := congrArg Prod.fst h
  have h2 : x.a0 + x.ind ⟨0, by decide⟩ + x.ind ⟨1, by decide⟩ =
            y.a0 + y.ind ⟨0, by decide⟩ + y.ind ⟨1, by decide⟩ := congrArg (fun p => p.2.1) h
  have h3 : x.a0 + x.ind ⟨0, by decide⟩ - x.ind ⟨1, by decide⟩ =
            y.a0 + y.ind ⟨0, by decide⟩ - y.ind ⟨1, by decide⟩ := congrArg (fun p => p.2.2) h
  apply ext h1
  intro k
  match k with
  | ⟨0, _⟩ => omega
  | ⟨1, _⟩ => omega

theorem emb2_add (x y : CyclicNeutrosophic Int 2) :
    emb2 (CommRing.add x y) =
      ((emb2 x).1 + (emb2 y).1, (emb2 x).2.1 + (emb2 y).2.1, (emb2 x).2.2 + (emb2 y).2.2) := by
  simp only [emb2]
  change (x.a0 + y.a0, (x.a0 + y.a0) + (x.ind ⟨0, by decide⟩ + y.ind ⟨0, by decide⟩) + (x.ind ⟨1, by decide⟩ + y.ind ⟨1, by decide⟩),
          (x.a0 + y.a0) + (x.ind ⟨0, by decide⟩ + y.ind ⟨0, by decide⟩) - (x.ind ⟨1, by decide⟩ + y.ind ⟨1, by decide⟩)) =
         (x.a0 + y.a0, (x.a0 + x.ind ⟨0, by decide⟩ + x.ind ⟨1, by decide⟩) + (y.a0 + y.ind ⟨0, by decide⟩ + y.ind ⟨1, by decide⟩),
          (x.a0 + x.ind ⟨0, by decide⟩ - x.ind ⟨1, by decide⟩) + (y.a0 + y.ind ⟨0, by decide⟩ - y.ind ⟨1, by decide⟩))
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (dsimp only; omega)

theorem emb2_one : emb2 (CommRing.one : CyclicNeutrosophic Int 2) = (1, 1, 1) := by
  simp only [emb2]
  change (1, 1 + 0 + 0, 1 + 0 - 0) = (1, 1, 1)
  rfl

theorem emb2_mul (x y : CyclicNeutrosophic Int 2) :
    emb2 (CommRing.mul x y) =
      ((emb2 x).1 * (emb2 y).1, (emb2 x).2.1 * (emb2 y).2.1, (emb2 x).2.2 * (emb2 y).2.2) := by
  simp only [emb2]
  let a0 := x.a0; let a2 := x.ind ⟨0, by decide⟩; let a1 := x.ind ⟨1, by decide⟩
  let b0 := y.a0; let b2 := y.ind ⟨0, by decide⟩; let b1 := y.ind ⟨1, by decide⟩
  change (a0 * b0,
    a0 * b0 + ((a0 * b2 + b0 * a2) + ((0 + a2 * b2) + a1 * b1)) +
              ((a0 * b1 + b0 * a1) + ((0 + a2 * b1) + a1 * b2)),
    a0 * b0 + ((a0 * b2 + b0 * a2) + ((0 + a2 * b2) + a1 * b1)) -
              ((a0 * b1 + b0 * a1) + ((0 + a2 * b1) + a1 * b2))) =
    (a0 * b0, (a0 + a2 + a1) * (b0 + b2 + b1), (a0 + a2 - a1) * (b0 + b2 - b1))
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have h : (a0 + a2 + a1) * (b0 + b2 + b1) =
        a0 * b0 + (a0 * b2 + b0 * a2 + (a2 * b2 + a1 * b1)) +
        (a0 * b1 + b0 * a1 + (a2 * b1 + a1 * b2)) := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm a2 b0, Int.mul_comm a1 b0]
      omega
    rw [h, Int.zero_add, Int.zero_add]
  · have h : (a0 + a2 - a1) * (b0 + b2 - b1) =
        a0 * b0 + (a0 * b2 + b0 * a2 + (a2 * b2 + a1 * b1)) -
        (a0 * b1 + b0 * a1 + (a2 * b1 + a1 * b2)) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      rw [Int.mul_comm a2 b0, Int.mul_comm a1 b0]
      omega
    rw [h, Int.zero_add, Int.zero_add]

theorem emb2_rpow (x : CyclicNeutrosophic Int 2) (m : Nat) :
    emb2 (rpow x m) = (rpow (emb2 x).1 m, rpow (emb2 x).2.1 m, rpow (emb2 x).2.2 m) := by
  induction m with
  | zero => exact emb2_one
  | succ m ih =>
    rw [rpow_succ, rpow_succ, rpow_succ, rpow_succ, emb2_mul, ih]
    rfl

theorem fermat_n2_iff (m : Nat) (X Y Z : CyclicNeutrosophic Int 2) :
    IsFermatTriple m X Y Z ↔
      IsFermatTriple m (emb2 X).1 (emb2 Y).1 (emb2 Z).1 ∧
      IsFermatTriple m (emb2 X).2.1 (emb2 Y).2.1 (emb2 Z).2.1 ∧
      IsFermatTriple m (emb2 X).2.2 (emb2 Y).2.2 (emb2 Z).2.2 := by
  unfold IsFermatTriple
  constructor
  · intro h
    have he := congrArg emb2 h
    rw [emb2_add, emb2_rpow, emb2_rpow, emb2_rpow] at he
    exact ⟨congrArg Prod.fst he, congrArg (fun p => p.2.1) he, congrArg (fun p => p.2.2) he⟩
  · rintro ⟨h1, h2, h3⟩
    apply emb2_injective
    rw [emb2_add, emb2_rpow, emb2_rpow, emb2_rpow]
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem pythagorean_n2_iff (X Y Z : CyclicNeutrosophic Int 2) :
    IsPythagoreanTriple X Y Z ↔
      IsPythagoreanTriple (emb2 X).1 (emb2 Y).1 (emb2 Z).1 ∧
      IsPythagoreanTriple (emb2 X).2.1 (emb2 Y).2.1 (emb2 Z).2.1 ∧
      IsPythagoreanTriple (emb2 X).2.2 (emb2 Y).2.2 (emb2 Z).2.2 :=
  fermat_n2_iff 2 X Y Z

-- ============================================================================
-- Section 5: Three Constructive General-n Fermat Triple Algorithms (all m >= 1)
-- ============================================================================

/--
**Algorithm 2 (`fermatIdempotentGen`) — Orthogonal Idempotent Family (all `n >= 1`, all `m >= 1`):**
Uses the orthogonal idempotents `1 - I_n` and `I_n` to generate Fermat triples
`X = psi (a, 0)`, `Y = psi (0, u)`, `Z = psi (a, u)` for every `m >= 1`.
-/
def fermatIdempotentGen {n : Nat} [NeZero n] (a : R) (u : CyclicGroupRing R n) :
    CyclicNeutrosophic R n × CyclicNeutrosophic R n × CyclicNeutrosophic R n :=
  (psi (a, CommRing.zero), psi (CommRing.zero, u), psi (a, u))

theorem fermatIdempotentGen_sound {n : Nat} [NeZero n] (a : R) (u : CyclicGroupRing R n)
    {m : Nat} (hm : 0 < m) :
    let t := fermatIdempotentGen a u
    IsFermatTriple m t.1 t.2.1 t.2.2 := by
  simp only [fermatIdempotentGen]
  rw [fermat_iff_split, phi_psi, phi_psi, phi_psi]
  unfold IsFermatTriple
  exact ⟨by rw [zero_rpow hm, add_zero], by rw [zero_rpow hm, CommRing.zero_add]⟩

theorem fermatIdempotentGen_nontrivial {n : Nat} [NeZero n] {a : R} {u : CyclicGroupRing R n}
    (ha : a ≠ CommRing.zero) (hu : u ≠ CommRing.zero) :
    let t := fermatIdempotentGen a u
    t.1 ≠ CommRing.zero ∧ t.2.1 ≠ CommRing.zero ∧ t.2.2 ≠ CommRing.zero := by
  simp only [fermatIdempotentGen]
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply ha
    have := congrArg (fun x => (phi x).1) h
    rw [phi_psi, phi_zero_ring] at this; exact this
  · intro h; apply hu
    have := congrArg (fun x => (phi x).2) h
    rw [phi_psi, phi_zero_ring] at this; exact this
  · intro h; apply ha
    have := congrArg (fun x => (phi x).1) h
    rw [phi_psi, phi_zero_ring] at this; exact this

/--
**Algorithm 3 (`fermatNormKernelGen`) — Cyclic Norm-Kernel Family (all `n >= 2`, all `m >= 1`):**
Inside `R[C_n]` itself, for any `a : R` and any `w ∈ ker(aug)`, `a*N * w = 0`, so
`(a*N)^m + w^m = (a*N + w)^m` for EVERY `m >= 1`.
-/
def fermatNormKernelGen {n : Nat} [NeZero n]
    (b0 c0 d0 a : R) (w : CyclicGroupRing R n) :
    CyclicNeutrosophic R n × CyclicNeutrosophic R n × CyclicNeutrosophic R n :=
  let aN := CyclicGroupRing.cgSmul a (CyclicGroupRing.cgNorm n)
  (psi (b0, aN), psi (c0, w), psi (d0, CommRing.add aN w))

theorem fermatNormKernelGen_sound {n : Nat} [NeZero n]
    {b0 c0 d0 a : R} {w : CyclicGroupRing R n} {m : Nat} (hm : 0 < m)
    (h0 : IsFermatTriple m b0 c0 d0)
    (hw : CyclicGroupRing.aug w = CommRing.zero) :
    let t := fermatNormKernelGen b0 c0 d0 a w
    IsFermatTriple m t.1 t.2.1 t.2.2 := by
  simp only [fermatNormKernelGen]
  rw [fermat_iff_split, phi_psi, phi_psi, phi_psi]
  refine ⟨h0, ?_⟩
  unfold IsFermatTriple
  have horth : CommRing.mul (CyclicGroupRing.cgSmul a (CyclicGroupRing.cgNorm n)) w = CommRing.zero := by
    rw [CyclicGroupRing.cgSmul_mul, CyclicGroupRing.cgNorm_mul_kernel hw]
    apply CyclicGroupRing.ext; intro k
    change CommRing.mul a CommRing.zero = CommRing.zero
    exact mul_zero a
  exact (add_rpow_of_mul_zero horth hm).symm

/-- Canonical kernel element `e_0 - e_1` in `R[C_n]` for `n >= 2`. -/
def kernelDiff (R : Type u) [CommRing R] (n : Nat) [NeZero n] (hn : 2 ≤ n) : CyclicGroupRing R n :=
  rsub (CyclicGroupRing.cgBasis ⟨0, by omega⟩) (CyclicGroupRing.cgBasis ⟨1, by omega⟩)

theorem aug_kernelDiff {n : Nat} [NeZero n] (hn : 2 ≤ n) :
    CyclicGroupRing.aug (kernelDiff R n hn) = CommRing.zero := by
  simp only [kernelDiff, CyclicGroupRing.aug]
  change finSum n (fun k => CommRing.add
      (if k = ⟨0, by omega⟩ then CommRing.one else CommRing.zero)
      (CommRing.neg (if k = ⟨1, by omega⟩ then CommRing.one else CommRing.zero))) = CommRing.zero
  rw [finSum_add, finSum_neg, finSum_single, finSum_single, CommRing.add_neg]

theorem fermatNormKernelGen_nontrivial {n : Nat} [NeZero n] (hn : 2 ≤ n)
    (h01 : (CommRing.zero : R) ≠ CommRing.one)
    (h2ne : (rtwo : R) ≠ CommRing.zero) :
    let w := kernelDiff R n hn
    let t := fermatNormKernelGen (CommRing.zero : R) CommRing.zero CommRing.zero CommRing.one w
    t.1 ≠ CommRing.zero ∧ t.2.1 ≠ CommRing.zero ∧ t.2.2 ≠ CommRing.zero := by
  simp only [fermatNormKernelGen]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun x => (phi x).2.coeff ⟨0, by omega⟩) h
    rw [phi_psi, phi_zero_ring] at hc
    change CommRing.mul CommRing.one CommRing.one = CommRing.zero at hc
    rw [CommRing.one_mul] at hc
    exact h01 hc.symm
  · intro h
    have hc := congrArg (fun x => (phi x).2.coeff ⟨0, by omega⟩) h
    rw [phi_psi, phi_zero_ring] at hc
    change CommRing.add (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then CommRing.one else CommRing.zero)
      (CommRing.neg (if (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ then CommRing.one else CommRing.zero)) =
      CommRing.zero at hc
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro he; cases he
    simp only [hne, ite_true, ite_false, neg_zero, add_zero] at hc
    exact h01 hc.symm
  · intro h
    have hc := congrArg (fun x => (phi x).2.coeff ⟨0, by omega⟩) h
    rw [phi_psi, phi_zero_ring] at hc
    change CommRing.add (CommRing.mul CommRing.one CommRing.one)
      (CommRing.add (if (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ then CommRing.one else CommRing.zero)
        (CommRing.neg (if (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ then CommRing.one else CommRing.zero))) =
      CommRing.zero at hc
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro he; cases he
    simp only [hne, CommRing.one_mul, ite_true, ite_false, neg_zero, add_zero] at hc
    exact h2ne hc

def cyclo6H (R : Type u) [CommRing R] (q : Nat) (hq : 0 < q) : CyclicGroupRing R (6 * q) :=
  CyclicGroupRing.cgBasis ⟨q, by omega⟩

def cyclo6P (R : Type u) [CommRing R] (q : Nat) (hq : 0 < q) [NeZero (6 * q)] : CyclicGroupRing R (6 * q) :=
  let h := cyclo6H R q hq
  rsub (rsub (CommRing.add (rpow h 4) (rpow h 3)) h) CommRing.one

theorem cyclo6H_pow_six (q : Nat) (hq : 0 < q) [NeZero (6 * q)] :
    rpow (cyclo6H R q hq) 6 = CommRing.one := by
  unfold cyclo6H
  rw [CyclicGroupRing.cgBasis_rpow]
  apply CyclicGroupRing.ext; intro k
  change (if k = ⟨(q * 6) % (6 * q), _⟩ then CommRing.one else CommRing.zero) =
    if k = finZero then CommRing.one else CommRing.zero
  have h0 : (⟨(q * 6) % (6 * q), Nat.mod_lt _ (neZero_pos (6 * q))⟩ : Fin (6 * q)) = finZero := by
    apply Fin.ext
    simp only [finZero]
    rw [Nat.mul_comm q 6, Nat.mod_self]
  rw [h0]

theorem cyclo6H_pow_six_mul_add_one (q : Nat) (hq : 0 < q) [NeZero (6 * q)] (k : Nat) :
    rpow (cyclo6H R q hq) (6 * k + 1) = cyclo6H R q hq := by
  rw [rpow_add, rpow_mul, cyclo6H_pow_six q hq, one_rpow, CommRing.one_mul, rpow_one]

theorem cyclo6P_annihilate (q : Nat) (hq : 0 < q) [NeZero (6 * q)] :
    CommRing.mul (cyclo6P R q hq)
      (rsub (CommRing.add CommRing.one (rpow (cyclo6H R q hq) 2)) (cyclo6H R q hq)) =
    CommRing.zero := by
  let h := cyclo6H R q hq
  have h6 : rpow h 6 = CommRing.one := cyclo6H_pow_six q hq
  change CommRing.mul (rsub (rsub (CommRing.add (rpow h 4) (rpow h 3)) h) CommRing.one)
      (rsub (CommRing.add CommRing.one (rpow h 2)) h) = CommRing.zero
  have hmul_pow : ∀ a b : Nat, CommRing.mul (rpow h a) (rpow h b) = rpow h (a + b) :=
    fun a b => (rpow_add h a b).symm
  have h1 : CommRing.mul (rsub (rsub (CommRing.add (rpow h 4) (rpow h 3)) h) CommRing.one)
      (rsub (CommRing.add CommRing.one (rpow h 2)) h) =
      rsub (rpow h 6) CommRing.one := by
    rw [rsub_mul, rsub_mul, right_distrib]
    rw [mul_rsub, mul_rsub, mul_rsub, mul_rsub]
    rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib]
    rw [mul_one, mul_one, mul_one, mul_one, CommRing.one_mul, CommRing.one_mul]
    have h42 : CommRing.mul (rpow h 4) (rpow h 2) = rpow h 6 := hmul_pow 4 2
    have h41 : CommRing.mul (rpow h 4) h = rpow h 5 := rfl
    have h32 : CommRing.mul (rpow h 3) (rpow h 2) = rpow h 5 := hmul_pow 3 2
    have h31 : CommRing.mul (rpow h 3) h = rpow h 4 := rfl
    have h12 : CommRing.mul h (rpow h 2) = rpow h 3 := by
      rw [CommRing.mul_comm]; rfl
    have h11 : CommRing.mul h h = rpow h 2 := (rpow_two h).symm
    rw [h42, h41, h32, h31, h12, h11]
    let a1 := h
    let a2 := rpow h 2
    let a3 := rpow h 3
    let a4 := rpow h 4
    let a5 := rpow h 5
    let a6 := rpow h 6
    simp only [rsub, neg_add_rev, neg_neg]
    have g1 : CommRing.add (CommRing.add (CommRing.add a4 a6) (CommRing.neg a5))
        (CommRing.add (CommRing.add a3 a5) (CommRing.neg a4)) = CommRing.add a6 a3 := by
      rw [CommRing.add_comm a4 a6, CommRing.add_assoc a6 a4,
          CommRing.add_assoc a6, ← CommRing.add_assoc (CommRing.add a4 (CommRing.neg a5)),
          CommRing.add_assoc a4 (CommRing.neg a5), CommRing.add_comm (CommRing.neg a5) (CommRing.add a3 a5),
          CommRing.add_assoc a3 a5 (CommRing.neg a5), CommRing.add_neg, add_zero,
          CommRing.add_assoc a4 a3 (CommRing.neg a4), CommRing.add_comm a3 (CommRing.neg a4),
          ← CommRing.add_assoc a4 (CommRing.neg a4) a3, CommRing.add_neg, CommRing.zero_add]
    change CommRing.add (CommRing.add (CommRing.add (CommRing.add (CommRing.add a4 a6) (CommRing.neg a5))
        (CommRing.add (CommRing.add a3 a5) (CommRing.neg a4)))
        (CommRing.add (CommRing.add (CommRing.neg a1) (CommRing.neg a3)) a2))
        (CommRing.add (CommRing.add (CommRing.neg CommRing.one) (CommRing.neg a2)) a1) =
        CommRing.add a6 (CommRing.neg CommRing.one)
    rw [g1]
    have g2 : CommRing.add (CommRing.add a6 a3)
        (CommRing.add (CommRing.add (CommRing.neg a1) (CommRing.neg a3)) a2) =
        CommRing.add (CommRing.add a6 a2) (CommRing.neg a1) := by
      rw [CommRing.add_assoc a6 a3, ← CommRing.add_assoc a3,
          CommRing.add_comm (CommRing.neg a1) (CommRing.neg a3),
          ← CommRing.add_assoc a3 (CommRing.neg a3) (CommRing.neg a1),
          CommRing.add_neg, CommRing.zero_add,
          CommRing.add_comm (CommRing.neg a1) a2, ← CommRing.add_assoc]
    rw [g2]
    rw [CommRing.add_assoc (CommRing.add a6 a2) (CommRing.neg a1),
        CommRing.add_comm (CommRing.add (CommRing.neg CommRing.one) (CommRing.neg a2)) a1,
        ← CommRing.add_assoc (CommRing.neg a1) a1, neg_add, CommRing.zero_add,
        CommRing.add_comm (CommRing.neg CommRing.one) (CommRing.neg a2),
        ← CommRing.add_assoc (CommRing.add a6 a2) (CommRing.neg a2),
        CommRing.add_assoc a6 a2 (CommRing.neg a2), CommRing.add_neg, add_zero]
  rw [h1, h6, rsub_self]

def fermatCyclotomic6Gen (R : Type u) [CommRing R] (q : Nat) (hq : 0 < q) [NeZero (6 * q)] :
    CyclicNeutrosophic R (6 * q) × CyclicNeutrosophic R (6 * q) × CyclicNeutrosophic R (6 * q) :=
  let h := cyclo6H R q hq
  let P := cyclo6P R q hq
  (psi (CommRing.zero, P),
   psi (CommRing.zero, CommRing.mul (rpow h 2) P),
   psi (CommRing.zero, CommRing.mul h P))

theorem fermatCyclotomic6Gen_sound (q : Nat) (hq : 0 < q) [NeZero (6 * q)] (k : Nat) :
    let t := fermatCyclotomic6Gen R q hq
    IsFermatTriple (6 * k + 1) t.1 t.2.1 t.2.2 := by
  simp only [fermatCyclotomic6Gen]
  rw [fermat_iff_split, phi_psi, phi_psi, phi_psi]
  have hm : 0 < 6 * k + 1 := Nat.succ_pos _
  refine ⟨?_, ?_⟩
  · unfold IsFermatTriple; rw [zero_rpow hm, CommRing.zero_add]
  · unfold IsFermatTriple
    let h := cyclo6H R q hq
    let P := cyclo6P R q hq
    change CommRing.add (rpow P (6 * k + 1)) (rpow (CommRing.mul (rpow h 2) P) (6 * k + 1)) =
      rpow (CommRing.mul h P) (6 * k + 1)
    have hh : rpow h (6 * k + 1) = h := cyclo6H_pow_six_mul_add_one q hq k
    have hh2 : rpow (rpow h 2) (6 * k + 1) = rpow h 2 := by
      rw [← rpow_mul, Nat.mul_comm 2 (6 * k + 1), rpow_mul, hh]
    rw [mul_rpow, mul_rpow, hh2, hh]
    have hrel : CommRing.mul P (CommRing.add CommRing.one (rpow h 2)) = CommRing.mul P h := by
      have hann := cyclo6P_annihilate (R := R) q hq
      change CommRing.mul P (rsub (CommRing.add CommRing.one (rpow h 2)) h) = CommRing.zero at hann
      rw [mul_rsub] at hann
      have h2 := congrArg (fun x => CommRing.add x (CommRing.mul P h)) hann
      rw [rsub_add_cancel, CommRing.zero_add] at h2
      exact h2
    rw [rpow_succ P (6 * k)]
    have hfactor : CommRing.add (CommRing.mul (rpow P (6 * k)) P)
        (CommRing.mul (rpow h 2) (CommRing.mul (rpow P (6 * k)) P)) =
        CommRing.mul (rpow P (6 * k)) (CommRing.mul P (CommRing.add CommRing.one (rpow h 2))) := by
      rw [CommRing.left_distrib, mul_one, CommRing.left_distrib,
          ← CommRing.mul_assoc (rpow P (6 * k)) P (rpow h 2),
          CommRing.mul_comm (CommRing.mul (rpow P (6 * k)) P) (rpow h 2)]
    rw [hfactor, hrel, CommRing.mul_comm h (CommRing.mul (rpow P (6 * k)) P),
        CommRing.mul_assoc]

theorem cyclo6H_rpow_coeff_zero (q : Nat) (hq : 0 < q) [NeZero (6 * q)]
    (m : Nat) (hm1 : 0 < m) (hm6 : m < 6) :
    (rpow (cyclo6H Int q hq) m).coeff finZero = 0 := by
  unfold cyclo6H
  rw [CyclicGroupRing.cgBasis_rpow]
  change (if (finZero : Fin (6 * q)) = ⟨(q * m) % (6 * q), _⟩ then (1 : Int) else 0) = 0
  have hne : (finZero : Fin (6 * q)) ≠ ⟨(q * m) % (6 * q), Nat.mod_lt _ (neZero_pos (6 * q))⟩ := by
    intro heq
    have hv : 0 = (q * m) % (6 * q) := congrArg Fin.val heq
    have hlt : q * m < 6 * q := by
      rw [Nat.mul_comm q m]
      exact Nat.mul_lt_mul_of_pos_right hm6 hq
    rw [Nat.mod_eq_of_lt hlt] at hv
    have hpos : 0 < q * m := Nat.mul_pos hq hm1
    omega
  simp only [hne, ite_false]

/-- Verification that the Cyclotomic-6 family is genuinely non-orthogonal over `Int`:
    `(P * (h^2 * P)).coeff 0 = -4 != 0` for EVERY `q >= 1`. -/
theorem fermatCyclotomic6Gen_nonorthogonal (q : Nat) (hq : 0 < q) [NeZero (6 * q)] :
    CommRing.mul (cyclo6P Int q hq) (CommRing.mul (rpow (cyclo6H Int q hq) 2) (cyclo6P Int q hq)) ≠
      CommRing.zero := by
  intro heq
  let h := cyclo6H Int q hq
  let P := cyclo6P Int q hq
  have h6 : rpow h 6 = CommRing.one := cyclo6H_pow_six q hq
  have hmul_pow : ∀ a b : Nat, CommRing.mul (rpow h a) (rpow h b) = rpow h (a + b) :=
    fun a b => (rpow_add h a b).symm
  have h7 : rpow h 7 = h := by rw [show 7 = 6 + 1 from rfl, rpow_add, h6, CommRing.one_mul, rpow_one]
  have h8 : rpow h 8 = rpow h 2 := by rw [show 8 = 6 + 2 from rfl, rpow_add, h6, CommRing.one_mul]
  have h9 : rpow h 9 = rpow h 3 := by rw [show 9 = 6 + 3 from rfl, rpow_add, h6, CommRing.one_mul]
  have h2P : CommRing.mul (rpow h 2) P =
      rsub (rsub (CommRing.add CommRing.one (rpow h 5)) (rpow h 3)) (rpow h 2) := by
    change CommRing.mul (rpow h 2) (rsub (rsub (CommRing.add (rpow h 4) (rpow h 3)) h) CommRing.one) = _
    rw [mul_rsub, mul_rsub, CommRing.left_distrib, mul_one,
        hmul_pow 2 4, h6, hmul_pow 2 3]
    rfl
  change CommRing.mul P (CommRing.mul (rpow h 2) P) = CommRing.zero at heq
  rw [h2P] at heq
  change CommRing.mul (rsub (rsub (CommRing.add (rpow h 4) (rpow h 3)) h) CommRing.one)
    (rsub (rsub (CommRing.add CommRing.one (rpow h 5)) (rpow h 3)) (rpow h 2)) = CommRing.zero at heq
  rw [rsub_mul, rsub_mul, right_distrib] at heq
  rw [mul_rsub, mul_rsub, mul_rsub, mul_rsub, mul_rsub, mul_rsub, mul_rsub, mul_rsub] at heq
  rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib] at heq
  rw [mul_one, mul_one, mul_one, mul_one, CommRing.one_mul, CommRing.one_mul, CommRing.one_mul,
      hmul_pow 4 5, h9, hmul_pow 4 3, h7, hmul_pow 4 2, h6,
      hmul_pow 3 5, h8, hmul_pow 3 3, h6, hmul_pow 3 2] at heq
  have h15 : CommRing.mul h (rpow h 5) = CommRing.one := by
    rw [CommRing.mul_comm, ← rpow_succ]; exact h6
  have h13 : CommRing.mul h (rpow h 3) = rpow h 4 := by
    rw [CommRing.mul_comm]; rfl
  have h12 : CommRing.mul h (rpow h 2) = rpow h 3 := by
    rw [CommRing.mul_comm]; rfl
  rw [h15, h13, h12] at heq
  have h0 := congrArg (fun u => u.coeff finZero) heq
  have hc1 : h.coeff finZero = 0 := by
    have := cyclo6H_rpow_coeff_zero q hq 1 (by omega) (by omega)
    rw [rpow_one] at this; exact this
  have hc2 : (rpow h 2).coeff finZero = 0 := cyclo6H_rpow_coeff_zero q hq 2 (by omega) (by omega)
  have hc3 : (rpow h 3).coeff finZero = 0 := cyclo6H_rpow_coeff_zero q hq 3 (by omega) (by omega)
  have hc4 : (rpow h 4).coeff finZero = 0 := cyclo6H_rpow_coeff_zero q hq 4 (by omega) (by omega)
  have hc5 : (rpow h 5).coeff finZero = 0 := cyclo6H_rpow_coeff_zero q hq 5 (by omega) (by omega)
  have hc0 : (CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero = 1 := by
    change (if (finZero : Fin (6 * q)) = finZero then (1 : Int) else 0) = 1
    simp only [ite_true]
  simp only [rsub] at h0
  change (((((((rpow h 4).coeff finZero + (rpow h 3).coeff finZero) + -(h.coeff finZero)) +
              -((CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero)) +
             ((((rpow h 3).coeff finZero + (rpow h 2).coeff finZero) +
              -((CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero)) + -((rpow h 5).coeff finZero))) +
            -((((h.coeff finZero + (CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero) +
              -((rpow h 4).coeff finZero)) + -((rpow h 3).coeff finZero)))) +
           -((((CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero + (rpow h 5).coeff finZero) +
              -((rpow h 3).coeff finZero)) + -((rpow h 2).coeff finZero))) = 0 at h0
  rw [hc0, hc1, hc2, hc3, hc4, hc5] at h0
  omega

theorem fermatCyclotomic6Gen_nontrivial (q : Nat) (hq : 0 < q) [NeZero (6 * q)] :
    let t := fermatCyclotomic6Gen Int q hq
    t.1 ≠ CommRing.zero ∧ t.2.1 ≠ CommRing.zero ∧ t.2.2 ≠ CommRing.zero := by
  simp only [fermatCyclotomic6Gen]
  let h := cyclo6H Int q hq
  let P := cyclo6P Int q hq
  have hc1 : h.coeff finZero = 0 := by
    have := cyclo6H_rpow_coeff_zero q hq 1 (by omega) (by omega)
    rw [rpow_one] at this; exact this
  have hc3 : (rpow h 3).coeff finZero = 0 := cyclo6H_rpow_coeff_zero q hq 3 (by omega) (by omega)
  have hc4 : (rpow h 4).coeff finZero = 0 := cyclo6H_rpow_coeff_zero q hq 4 (by omega) (by omega)
  have hc0 : (CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero = 1 := by
    change (if (finZero : Fin (6 * q)) = finZero then (1 : Int) else 0) = 1
    simp only [ite_true]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun x => (phi x).2.coeff finZero) heq
    rw [phi_psi, phi_zero_ring (6 * q)] at h0
    change ((((rpow h 4).coeff finZero + (rpow h 3).coeff finZero) + -(h.coeff finZero)) +
      -((CommRing.one : CyclicGroupRing Int (6 * q)).coeff finZero)) = 0 at h0
    rw [hc0, hc1, hc3, hc4] at h0
    omega
  · intro heq
    have h0 := congrArg (fun x => (phi x).2) heq
    rw [phi_psi, phi_zero_ring (6 * q)] at h0
    have hmul : CommRing.mul P (CommRing.mul (rpow h 2) P) = CommRing.zero := by
      change CommRing.mul (rpow h 2) P = CommRing.zero at h0
      rw [h0, mul_zero]
    exact fermatCyclotomic6Gen_nonorthogonal q hq hmul
  · intro heq
    have h0 := congrArg (fun x => (phi x).2) heq
    rw [phi_psi, phi_zero_ring (6 * q)] at h0
    change CommRing.mul h P = CommRing.zero at h0
    have hmul : CommRing.mul h (CommRing.mul h P) = CommRing.zero := by
      rw [h0, mul_zero]
    rw [← CommRing.mul_assoc, ← rpow_two] at hmul
    have hmul2 : CommRing.mul P (CommRing.mul (rpow h 2) P) = CommRing.zero := by
      rw [hmul, mul_zero]
    exact fermatCyclotomic6Gen_nonorthogonal q hq hmul2

-- ============================================================================
-- Section 6: Total Augmentation & Zero-Divisor Obstruction Theorem
-- ============================================================================

/-- Total augmentation homomorphism `augTotal : R_n(I) → R`, mapping `a0 + sum a_k I_k` to `a0 + sum a_k`. -/
def augTotal {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) : R :=
  CyclicGroupRing.aug (phi x).2

theorem augTotal_eq_sum {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) :
    augTotal x = CommRing.add x.a0 (finSum n x.ind) := by
  simp only [augTotal, CyclicGroupRing.aug, phi]
  have hcongr : finSum n (fun k => if k = finZero then CommRing.add x.a0 (x.ind k) else x.ind k) =
      finSum n (fun k => CommRing.add (if k = finZero then x.a0 else CommRing.zero) (x.ind k)) := by
    apply finSum_congr; intro k
    by_cases hk : k = finZero
    · simp only [hk, ite_true]
    · simp only [hk, ite_false, CommRing.zero_add]
  rw [hcongr, finSum_add, finSum_single]

theorem augTotal_add {n : Nat} [NeZero n] (x y : CyclicNeutrosophic R n) :
    augTotal (CommRing.add x y) = CommRing.add (augTotal x) (augTotal y) := by
  simp only [augTotal]
  change CyclicGroupRing.aug (phi (rnAdd x y)).2 = _
  rw [phi_add]
  exact CyclicGroupRing.aug_add _ _

theorem augTotal_mul {n : Nat} [NeZero n] (x y : CyclicNeutrosophic R n) :
    augTotal (CommRing.mul x y) = CommRing.mul (augTotal x) (augTotal y) := by
  simp only [augTotal]
  change CyclicGroupRing.aug (phi (rnMul x y)).2 = _
  rw [phi_mul]
  exact CyclicGroupRing.aug_mul _ _

theorem augTotal_rpow {n : Nat} [NeZero n] (x : CyclicNeutrosophic R n) (m : Nat) :
    augTotal (rpow x m) = rpow (augTotal x) m := by
  simp only [augTotal, phi_rpow, CyclicGroupRing.aug_rpow]

/-- Classical Fermat non-existence property on a base ring `R` for exponent `m`. -/
def NoNontrivialFermat (R : Type u) [CommRing R] (m : Nat) : Prop :=
  ∀ a b c : R, IsFermatTriple m a b c → a = CommRing.zero ∨ b = CommRing.zero ∨ c = CommRing.zero

/-- Any element with `a0 = 0` is a zero divisor in `R_n(I)` (annihilated by `1 - I_n != 0`). -/
theorem isZeroDivisor_of_a0_zero {n : Nat} [NeZero n] (h01 : (CommRing.zero : R) ≠ CommRing.one)
    {x : CyclicNeutrosophic R n} (hx : x.a0 = CommRing.zero) :
    IsZeroDivisor x := by
  refine ⟨psi (CommRing.one, CommRing.zero), ?_, ?_⟩
  · intro h
    have := congrArg (fun z => (phi z).1) h
    rw [phi_psi, phi_zero_ring] at this
    exact h01 this.symm
  · apply phi_injective
    change phi (rnMul x (psi (CommRing.one, CommRing.zero))) = phi (rnZero n)
    rw [phi_mul, phi_psi, phi_zero]
    have hx1 : (phi x).1 = CommRing.zero := hx
    rw [hx1, zero_mul, mul_zero]

/-- Any element with `augTotal x = 0` is a zero divisor in `R_n(I)` (annihilated by `sum I_k != 0`). -/
theorem isZeroDivisor_of_augTotal_zero {n : Nat} [NeZero n]
    (h01 : (CommRing.zero : R) ≠ CommRing.one)
    {x : CyclicNeutrosophic R n} (hx : augTotal x = CommRing.zero) :
    IsZeroDivisor x := by
  refine ⟨psi (CommRing.zero, CyclicGroupRing.cgNorm n), ?_, ?_⟩
  · intro h
    have hc := congrArg (fun z => (phi z).2.coeff finZero) h
    rw [phi_psi, phi_zero_ring] at hc
    exact h01 hc.symm
  · apply phi_injective
    change phi (rnMul x (psi (CommRing.zero, CyclicGroupRing.cgNorm n))) = phi (rnZero n)
    rw [phi_mul, phi_psi, phi_zero]
    rw [mul_zero, CommRing.mul_comm (phi x).2, CyclicGroupRing.cgNorm_mul_kernel hx]

/--
**Theorem 7 (Zero-Divisor Obstruction for General Fermat Triples):**
For ANY nontrivial commutative ring `R`, ANY `n >= 1`, and ANY exponent `m`,
if `R` has no nontrivial `m`-th Fermat triples (e.g. `R = Z` for `m >= 3`),
then EVERY Fermat triple `(X, Y, Z)` in `R_n(I)` satisfies BOTH:
  1. `X.a0 = 0 ∨ Y.a0 = 0 ∨ Z.a0 = 0`, AND
  2. `augTotal X = 0 ∨ augTotal Y = 0 ∨ augTotal Z = 0`.
In particular, at least one of `X, Y, Z` is a zero divisor in `R_n(I)` (`no_regular_fermat_triple`).
-/
theorem fermat_zero_divisor_obstruction {n : Nat} [NeZero n] {m : Nat}
    (hflt : NoNontrivialFermat R m)
    {X Y Z : CyclicNeutrosophic R n} (h : IsFermatTriple m X Y Z) :
    (X.a0 = CommRing.zero ∨ Y.a0 = CommRing.zero ∨ Z.a0 = CommRing.zero) ∧
    (augTotal X = CommRing.zero ∨ augTotal Y = CommRing.zero ∨ augTotal Z = CommRing.zero) := by
  have hsplit := (fermat_iff_split m X Y Z).mp h
  refine ⟨hflt X.a0 Y.a0 Z.a0 hsplit.1, ?_⟩
  apply hflt (augTotal X) (augTotal Y) (augTotal Z)
  unfold IsFermatTriple at h ⊢
  have haug := congrArg augTotal h
  rw [augTotal_add, augTotal_rpow, augTotal_rpow, augTotal_rpow] at haug
  exact haug

theorem no_regular_fermat_triple {n : Nat} [NeZero n] {m : Nat}
    (h01 : (CommRing.zero : R) ≠ CommRing.one)
    (hflt : NoNontrivialFermat R m)
    {X Y Z : CyclicNeutrosophic R n} (h : IsFermatTriple m X Y Z) :
    IsZeroDivisor X ∨ IsZeroDivisor Y ∨ IsZeroDivisor Z := by
  rcases (fermat_zero_divisor_obstruction hflt h).1 with hX | hY | hZ
  · exact Or.inl (isZeroDivisor_of_a0_zero h01 hX)
  · exact Or.inr (Or.inl (isZeroDivisor_of_a0_zero h01 hY))
  · exact Or.inr (Or.inr (isZeroDivisor_of_a0_zero h01 hZ))

end CyclicNeutrosophic
end FermatTriplesCyclicNeutrosophic

-- ============================================================================
-- Section 7: Axiom Audit of Main Theorems
-- ============================================================================

#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.I_elem_mul
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermat_iff_split
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.pythagorean_iff_split
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.pythagoreanGen_sound
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.pythagorean_universal_param
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.pythagorean_iff_of_unit_sum
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.pythagorean_field_classification
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermat_n2_iff
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.pythagorean_n2_iff
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatIdempotentGen_sound
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatIdempotentGen_nontrivial
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatNormKernelGen_sound
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatNormKernelGen_nontrivial
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatCyclotomic6Gen_sound
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatCyclotomic6Gen_nonorthogonal
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermatCyclotomic6Gen_nontrivial
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.fermat_zero_divisor_obstruction
#print axioms FermatTriplesCyclicNeutrosophic.CyclicNeutrosophic.no_regular_fermat_triple


