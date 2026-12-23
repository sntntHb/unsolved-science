/-!
# Resolution of Problem 22 of K. Drakakis (2011), *Open problems in Costas arrays* (arXiv:1102.5727)

Drakakis's Problem 22 asks for a necessary property, analogous to anti-reflective symmetry
for Welch arrays and equation (13) for odd-characteristic Golomb `G_2` arrays:

  `f(mu + i) - f(mu - i) = i * [f(mu + 1) - f(mu - 1)] (mod q - 1)`,  `mu = (q - 1) / 2`,

for Golomb `G_2` Costas arrays constructed in finite fields of characteristic 2 (`q = 2^m`, `m >= 2`).

In this standalone Lean 4 file (zero external imports), we prove that EVERY `G_2` Costas
permutation `f : {1, ..., q - 2} -> {1, ..., q - 2}` constructed in ANY finite field `F` of
characteristic 2 of order `q = 2^m` (`m >= 2`) via `alpha^(f i) + beta^i = 1` satisfies three
intrinsic modular congruence laws (none of which depend on `alpha`, `beta`, or the field `F`):

1. **Reciprocal Linear Congruence** (`g2_char2_reciprocal_congruence`):
   For all `1 <= i < q - 1`,
     `((f i : Int) - f (q - 1 - i)) % (q - 1) = (i * ((f 1 : Int) - f (q - 2))) % (q - 1)`,
   with multiplier `c = (f 1 + (q - 1) - f (q - 2)) % (q - 1)` coprime to `q - 1`
   (`g2_char2_multiplier_coprime`) and recovering the discrete logarithm `alpha^c = beta`.

2. **Frobenius Doubling Equivariance** (`g2_char2_frobenius_equivariance` and `g2_char2_frobenius_iter`):
   For all `1 <= i < q - 1` and all `k : Nat`,
     `f ((2 * i) % (q - 1)) = (2 * f i) % (q - 1)`,
     `f ((2^k * i) % (q - 1)) = (2^k * f i) % (q - 1)`.

3. **Twisted Involution Law** (`g2_char2_twisted_involution`):
   There exists `c_inv` with `1 <= c_inv < q - 1` and `(c * c_inv) % (q - 1) = 1` such that
   for all `1 <= i < q - 1`,
     `f ((c_inv * f i) % (q - 1)) = (c * i) % (q - 1)`.
   In particular, `alpha = beta` iff `c = 1`, in which case `f` is an involution (`g2_char2_symmetric_iff`).

We also prove that every `G_2` map is a bijection with the Costas property (`g2_char2_bijection`,
`g2_char2_costas`), instantiate the abstract theory on the explicit finite field `F_8`, and
prove strict non-triviality via an explicit order-6 Costas permutation that violates both
the reciprocal linear congruence and Frobenius equivariance (`non_g2_costas_order6_witness`).
-/

namespace DrakakisProblem22

/-! ## Section 1: Abstract Field of Characteristic 2 -/

/-- A commutative field of characteristic 2. The axiom `add_self` encodes both additive
    inverses (`-x = x`) and characteristic 2 (`1 + 1 = 0`). -/
structure CharTwoField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  inv : F → F
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_inv_cancel : ∀ x, x ≠ zero → mul x (inv x) = one
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  one_ne_zero : one ≠ zero

namespace CharTwoField

variable {F : Type} (K : CharTwoField F)

theorem add_zero (x : F) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (x : F) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib (x y z : F) : K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]

theorem add_cancel_left {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h1 : K.add a (K.add a b) = K.add a (K.add a c) := congrArg (K.add a) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_self, K.zero_add, K.zero_add] at h1
  exact h1

theorem add_eq_zero_iff {a b : F} : K.add a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : K.add a b = K.add a a := by rw [h, K.add_self]
    exact (K.add_cancel_left h1).symm
  · intro h
    rw [h, K.add_self]

theorem mul_zero (x : F) : K.mul x K.zero = K.zero := by
  have h : K.add (K.mul x K.zero) (K.mul x K.zero) = K.add (K.mul x K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, K.add_zero]
  exact K.add_cancel_left h

theorem zero_mul (x : F) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem mul_ne_zero {a b : F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  have h1 : K.mul (K.inv a) (K.mul a b) = K.mul (K.inv a) K.zero := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, K.mul_zero] at h1
  exact hb h1

theorem mul_cancel_left {a b c : F} (ha : a ≠ K.zero) (h : K.mul a b = K.mul a c) : b = c := by
  have h1 : K.mul (K.inv a) (K.mul a b) = K.mul (K.inv a) (K.mul a c) :=
    congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, ← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha,
      K.one_mul, K.one_mul] at h1
  exact h1

/-- Freshman's dream in characteristic 2: `(x + y)^2 = x^2 + y^2`. -/
theorem frob_add (x y : F) :
    K.mul (K.add x y) (K.add x y) = K.add (K.mul x x) (K.mul y y) := by
  rw [K.left_distrib, K.right_distrib, K.right_distrib]
  rw [K.add_assoc, ← K.add_assoc (K.mul y x) (K.mul x y), K.mul_comm y x, K.add_self, K.zero_add]

/-- Natural number exponentiation in `K`. -/
def pow (x : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul (pow x n) x

theorem pow_zero (x : F) : K.pow x 0 = K.one := rfl

theorem pow_succ (x : F) (n : Nat) : K.pow x (n + 1) = K.mul (K.pow x n) x := rfl

theorem pow_one (x : F) : K.pow x 1 = x := by
  simp [pow, K.one_mul]

theorem pow_two (x : F) : K.pow x 2 = K.mul x x := by
  simp [pow, K.one_mul]

theorem pow_add (x : F) (m n : Nat) : K.pow x (m + n) = K.mul (K.pow x m) (K.pow x n) := by
  induction n with
  | zero => simp [pow, K.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, pow_succ, pow_succ, ih, K.mul_assoc]

theorem pow_mul (x : F) (m n : Nat) : K.pow x (m * n) = K.pow (K.pow x m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem pow_ne_zero {x : F} (hx : x ≠ K.zero) (n : Nat) : K.pow x n ≠ K.zero := by
  induction n with
  | zero => exact K.one_ne_zero
  | succ n ih => exact K.mul_ne_zero ih hx

theorem pow_frob (x : F) (n : Nat) : K.pow x (2 * n) = K.mul (K.pow x n) (K.pow x n) := by
  rw [Nat.two_mul, K.pow_add]

end CharTwoField

/-! ## Section 2: Primitive Roots and Multiplicative Order -/

/-- `α` is a primitive element of order `M` in `K` (i.e. generates the cyclic group `F^\times`
    of order `M`). For `F = F_{2^m}`, `M = 2^m - 1`. -/
structure IsPrimitiveRoot {F : Type} (K : CharTwoField F) (M : Nat) (α : F) : Prop where
  ne_zero : α ≠ K.zero
  pow_M : K.pow α M = K.one
  order_minimal : ∀ k, k < M → K.pow α k = K.one → k = 0
  surj : ∀ x, x ≠ K.zero → ∃ k, k < M ∧ K.pow α k = x

namespace IsPrimitiveRoot

variable {F : Type} {K : CharTwoField F} {M : Nat} {α : F}

theorem pow_mul_M (hα : IsPrimitiveRoot K M α) (k : Nat) : K.pow α (M * k) = K.one := by
  induction k with
  | zero => simp [CharTwoField.pow]
  | succ k ih =>
    rw [Nat.mul_succ, K.pow_add, ih, hα.pow_M, K.one_mul]

theorem pow_mod (hα : IsPrimitiveRoot K M α) (n : Nat) : K.pow α n = K.pow α (n % M) := by
  have h : K.pow α (M * (n / M) + n % M) = K.pow α (n % M) := by
    rw [K.pow_add, hα.pow_mul_M, K.one_mul]
  rw [Nat.div_add_mod] at h
  exact h

theorem pow_eq_iff_mod_eq (hα : IsPrimitiveRoot K M α) (hM : 0 < M) (a b : Nat) :
    K.pow α a = K.pow α b ↔ a % M = b % M := by
  constructor
  · intro h
    rw [hα.pow_mod a, hα.pow_mod b] at h
    have ha : a % M < M := Nat.mod_lt a hM
    have hb : b % M < M := Nat.mod_lt b hM
    by_cases hle : a % M ≤ b % M
    · have hd : b % M - a % M < M := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb
      have hsum : a % M + (b % M - a % M) = b % M := Nat.add_sub_of_le hle
      have hmul : K.mul (K.pow α (a % M)) K.one = K.mul (K.pow α (a % M)) (K.pow α (b % M - a % M)) := by
        rw [K.mul_one, ← K.pow_add, hsum, h]
      have h1 : K.pow α (b % M - a % M) = K.one :=
        (K.mul_cancel_left (K.pow_ne_zero hα.ne_zero _) hmul).symm
      have h0 : b % M - a % M = 0 := hα.order_minimal _ hd h1
      omega
    · have hle' : b % M ≤ a % M := by omega
      have hd : a % M - b % M < M := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
      have hsum : b % M + (a % M - b % M) = a % M := Nat.add_sub_of_le hle'
      have hmul : K.mul (K.pow α (b % M)) K.one = K.mul (K.pow α (b % M)) (K.pow α (a % M - b % M)) := by
        rw [K.mul_one, ← K.pow_add, hsum, h.symm]
      have h1 : K.pow α (a % M - b % M) = K.one :=
        (K.mul_cancel_left (K.pow_ne_zero hα.ne_zero _) hmul).symm
      have h0 : a % M - b % M = 0 := hα.order_minimal _ hd h1
      omega
  · intro h
    rw [hα.pow_mod a, hα.pow_mod b, h]

/-- If `α` and `β` are both primitive roots of order `M >= 2`, then there exist `r, s` in
    `{1, ..., M - 1}` with `α^r = β`, `β^s = α`, `(r * s) % M = 1`, and `gcd(r, M) = 1`. -/
theorem exists_log_and_inv {β : F} (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hM : 2 ≤ M) :
    ∃ r s, 1 ≤ r ∧ r < M ∧ 1 ≤ s ∧ s < M ∧
      K.pow α r = β ∧ K.pow β s = α ∧ (r * s) % M = 1 ∧ Nat.gcd r M = 1 := by
  have hM0 : 0 < M := by omega
  obtain ⟨r, hrM, hαr⟩ := hα.surj β hβ.ne_zero
  obtain ⟨s, hsM, hβs⟩ := hβ.surj α hα.ne_zero
  have hr1 : 1 ≤ r := by
    cases r with
    | zero =>
      rw [K.pow_zero] at hαr
      have hβ1 : K.pow β 1 = K.one := by rw [K.pow_one, ← hαr]
      have h10 : 1 = 0 := hβ.order_minimal 1 (by omega) hβ1
      omega
    | succ _ => omega
  have hs1 : 1 ≤ s := by
    cases s with
    | zero =>
      rw [K.pow_zero] at hβs
      have hα1 : K.pow α 1 = K.one := by rw [K.pow_one, ← hβs]
      have h10 : 1 = 0 := hα.order_minimal 1 (by omega) hα1
      omega
    | succ _ => omega
  have hrs : (r * s) % M = 1 := by
    have hpow : K.pow α (r * s) = K.pow α 1 := by
      rw [K.pow_mul, hαr, hβs, K.pow_one]
    have hmod := (hα.pow_eq_iff_mod_eq hM0 (r * s) 1).mp hpow
    rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at hmod
    exact hmod
  have hgcd : Nat.gcd r M = 1 := by
    let d := Nat.gcd r M
    have hdr : d ∣ r := Nat.gcd_dvd_left r M
    have hdM : d ∣ M := Nat.gcd_dvd_right r M
    have hdrs : d ∣ r * s := Nat.dvd_trans hdr (Nat.dvd_mul_right r s)
    have hdq : d ∣ M * (r * s / M) := Nat.dvd_trans hdM (Nat.dvd_mul_right M _)
    have hrem : M * (r * s / M) + 1 = r * s := by
      rw [← hrs]
      exact Nat.div_add_mod (r * s) M
    have hd1 : d ∣ 1 := (Nat.dvd_add_right hdq).mp (by rw [hrem]; exact hdrs)
    exact Nat.eq_one_of_dvd_one hd1
  exact ⟨r, s, hr1, hrM, hs1, hsM, hαr, hβs, hrs, hgcd⟩

end IsPrimitiveRoot

/-! ## Section 3: Golomb `G_2` Permutations and Costas Property -/

/-- A function `f : Nat → Nat` is a Golomb `G_2(2, m, α, β)` permutation of order `n = M - 1`
    (where `M = q - 1 = 2^m - 1`) if it maps `{1, ..., M - 1}` into itself and satisfies
    `α^(f i) + β^i = 1` for every `i ∈ {1, ..., M - 1}`. -/
structure IsG2Perm {F : Type} (K : CharTwoField F) (M : Nat) (α β : F) (f : Nat → Nat) : Prop where
  maps_to : ∀ i, 1 ≤ i → i < M → 1 ≤ f i ∧ f i < M
  g2_eq : ∀ i, 1 ≤ i → i < M → K.add (K.pow α (f i)) (K.pow β i) = K.one

/-- Standard Costas property for a function `f : {1, ..., n} → {1, ..., n}`:
    for every horizontal displacement `d >= 1`, all vertical differences `f(i + d) - f(i)`
    are pairwise distinct. -/
def IsCostasPerm (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → 1 ≤ f i ∧ f i ≤ n) ∧
  (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → f i = f j → i = j) ∧
  (∀ d i j, 1 ≤ d → 1 ≤ i → i + d ≤ n → 1 ≤ j → j + d ≤ n →
    (f (i + d) : Int) - (f i : Int) = (f (j + d) : Int) - (f j : Int) → i = j)

/-- Helper: in characteristic 2, `a + b = 1 ↔ a = 1 + b`. -/
theorem eq_one_add_of_add_eq_one {F : Type} (K : CharTwoField F) {a b : F}
    (h : K.add a b = K.one) : a = K.add K.one b := by
  have h1 : K.add (K.add a b) b = K.add K.one b := congrArg (fun z => K.add z b) h
  rw [K.add_assoc, K.add_self, K.add_zero] at h1
  exact h1

/-- Every `G_2` map is a bijection on `{1, ..., M - 1}`. -/
theorem g2_char2_bijection {F : Type} {K : CharTwoField F} {M : Nat} {α β : F} {f : Nat → Nat}
    (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    (∀ i j, 1 ≤ i → i < M → 1 ≤ j → j < M → f i = f j → i = j) ∧
    (∀ y, 1 ≤ y → y < M → ∃ i, 1 ≤ i ∧ i < M ∧ f i = y) := by
  have hM0 : 0 < M := by omega
  constructor
  · intro i j hi1 hiM hj1 hjM hfi
    have hi := hf.g2_eq i hi1 hiM
    have hj := hf.g2_eq j hj1 hjM
    rw [hfi] at hi
    have heq : K.add (K.pow α (f j)) (K.pow β i) = K.add (K.pow α (f j)) (K.pow β j) := by
      rw [hi, hj]
    have hβeq : K.pow β i = K.pow β j := K.add_cancel_left heq
    have hmod := (hβ.pow_eq_iff_mod_eq hM0 i j).mp hβeq
    rw [Nat.mod_eq_of_lt hiM, Nat.mod_eq_of_lt hjM] at hmod
    exact hmod
  · intro y hy1 hyM
    have hne1 : K.pow α y ≠ K.one := by
      intro h1
      have hy0 := hα.order_minimal y hyM h1
      omega
    have hne0 : K.add K.one (K.pow α y) ≠ K.zero := by
      intro h0
      exact hne1 ((K.add_eq_zero_iff.mp h0).symm)
    obtain ⟨i, hiM, hβi⟩ := hβ.surj (K.add K.one (K.pow α y)) hne0
    have hi1 : 1 ≤ i := by
      cases i with
      | zero =>
        rw [K.pow_zero] at hβi
        have hαy0 : K.pow α y = K.zero := by
          have h1 : K.add K.one K.zero = K.add K.one (K.pow α y) :=
            Eq.trans (K.add_zero K.one) hβi
          exact (K.add_cancel_left h1).symm
        exact False.elim (K.pow_ne_zero hα.ne_zero y hαy0)
      | succ _ => omega
    have hfi : K.pow α (f i) = K.pow α y := by
      have h1 := eq_one_add_of_add_eq_one K (hf.g2_eq i hi1 hiM)
      rw [h1, hβi, ← K.add_assoc, K.add_self, K.zero_add]
    have hmod := (hα.pow_eq_iff_mod_eq hM0 (f i) y).mp hfi
    have hfM := (hf.maps_to i hi1 hiM).2
    rw [Nat.mod_eq_of_lt hfM, Nat.mod_eq_of_lt hyM] at hmod
    exact ⟨i, hi1, hiM, hmod⟩

/-- Every `G_2` permutation in characteristic 2 has the Costas property of order `n = M - 1`. -/
theorem g2_char2_costas {F : Type} {K : CharTwoField F} {M : Nat} {α β : F} {f : Nat → Nat}
    (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    IsCostasPerm (M - 1) f := by
  have hM0 : 0 < M := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hin
    have ⟨h1, h2⟩ := hf.maps_to i hi1 (by omega)
    exact ⟨h1, by omega⟩
  · intro i j hi1 hin hj1 hjn hEq
    exact (g2_char2_bijection hM hα hβ hf).1 i j hi1 (by omega) hj1 (by omega) hEq
  · intro d i j hd hi1 hid hj1 hjd hdiff
    have hsum : f (i + d) + f j = f (j + d) + f i := by omega
    have hαeq : K.mul (K.pow α (f (i + d))) (K.pow α (f j)) =
                K.mul (K.pow α (f (j + d))) (K.pow α (f i)) := by
      rw [← K.pow_add, ← K.pow_add, hsum]
    have hi_d := eq_one_add_of_add_eq_one K (hf.g2_eq (i + d) (by omega) (by omega))
    have hj_d := eq_one_add_of_add_eq_one K (hf.g2_eq (j + d) (by omega) (by omega))
    have hi_0 := eq_one_add_of_add_eq_one K (hf.g2_eq i hi1 (by omega))
    have hj_0 := eq_one_add_of_add_eq_one K (hf.g2_eq j hj1 (by omega))
    rw [hi_d, hj_0, hj_d, hi_0] at hαeq
    -- Expand `(1 + β^(i+d))(1 + β^j) = (1 + β^(j+d))(1 + β^i)`
    have hexp : ∀ a b : F,
        K.mul (K.add K.one a) (K.add K.one b) =
        K.add K.one (K.add (K.add a b) (K.mul a b)) := by
      intro a b
      rw [K.left_distrib, K.right_distrib, K.right_distrib, K.one_mul, K.mul_one, K.one_mul]
      rw [K.add_assoc, K.add_assoc]
    rw [hexp, hexp] at hαeq
    have h1 := K.add_cancel_left hαeq
    -- Note `β^(i+d) * β^j = β^(i+j+d) = β^(j+d) * β^i`
    have hprod : K.mul (K.pow β (i + d)) (K.pow β j) = K.mul (K.pow β (j + d)) (K.pow β i) := by
      rw [← K.pow_add, ← K.pow_add]
      congr 1
      omega
    rw [hprod] at h1
    have h2 : K.add (K.pow β (i + d)) (K.pow β j) = K.add (K.pow β (j + d)) (K.pow β i) := by
      rw [K.add_comm _ (K.mul _ _), K.add_comm (K.add (K.pow β (j + d)) _) (K.mul _ _)] at h1
      exact K.add_cancel_left h1
    -- Rearrange in char 2: `β^i (β^d + 1) = β^j (β^d + 1)`
    have h3 : K.add (K.pow β (i + d)) (K.pow β i) = K.add (K.pow β (j + d)) (K.pow β j) := by
      have ha := congrArg (fun z => K.add z (K.add (K.pow β i) (K.pow β j))) h2
      -- LHS: `(β^(i+d) + β^j) + (β^i + β^j) = β^(i+d) + β^i`
      have hl : K.add (K.add (K.pow β (i + d)) (K.pow β j)) (K.add (K.pow β i) (K.pow β j)) =
                K.add (K.pow β (i + d)) (K.pow β i) := by
        rw [K.add_assoc, K.add_comm (K.pow β j), K.add_assoc, K.add_self, K.add_zero]
      -- RHS: `(β^(j+d) + β^i) + (β^i + β^j) = β^(j+d) + β^j`
      have hr : K.add (K.add (K.pow β (j + d)) (K.pow β i)) (K.add (K.pow β i) (K.pow β j)) =
                K.add (K.pow β (j + d)) (K.pow β j) := by
        rw [K.add_assoc, ← K.add_assoc (K.pow β i) (K.pow β i), K.add_self, K.zero_add]
      rw [hl, hr] at ha
      exact ha
    have hfac : ∀ k, K.add (K.pow β (k + d)) (K.pow β k) =
                     K.mul (K.add (K.pow β d) K.one) (K.pow β k) := by
      intro k
      rw [K.pow_add, K.right_distrib, K.one_mul, K.mul_comm (K.pow β d)]
    rw [hfac i, hfac j] at h3
    have hdM : d < M := by omega
    have hβd_ne1 : K.pow β d ≠ K.one := by
      intro h1'
      have hd0 := hβ.order_minimal d hdM h1'
      omega
    have hβd_ne0 : K.add (K.pow β d) K.one ≠ K.zero := by
      intro h0'
      exact hβd_ne1 (K.add_eq_zero_iff.mp h0')
    have hβij : K.pow β i = K.pow β j := K.mul_cancel_left hβd_ne0 h3
    have hmod := (hβ.pow_eq_iff_mod_eq hM0 i j).mp hβij
    rw [Nat.mod_eq_of_lt (by omega : i < M), Nat.mod_eq_of_lt (by omega : j < M)] at hmod
    exact hmod

/-! ## Section 4: Resolution of Problem 22 — Necessary Properties in Characteristic 2 -/

/-- Core algebraic identity: if `α^r = β`, then for every `1 <= i < M`,
    `f(i) = (f(M - i) + i * r) % M`. -/
theorem g2_char2_reciprocal_core {F : Type} {K : CharTwoField F} {M r : Nat} {α β : F}
    {f : Nat → Nat} (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hαr : K.pow α r = β) (hf : IsG2Perm K M α β f) :
    ∀ i, 1 ≤ i → i < M → f i = (f (M - i) + i * r) % M := by
  intro i hi1 hiM
  have hM0 : 0 < M := by omega
  have hMi1 : 1 ≤ M - i := by omega
  have hMiM : M - i < M := by omega
  have hfi := eq_one_add_of_add_eq_one K (hf.g2_eq i hi1 hiM)
  have hfMi := eq_one_add_of_add_eq_one K (hf.g2_eq (M - i) hMi1 hMiM)
  -- `β^i * α^(f(M - i)) = β^i * (1 + β^(M - i)) = β^i + β^M = β^i + 1 = α^(f i)`
  have hkey : K.mul (K.pow β i) (K.pow α (f (M - i))) = K.pow α (f i) := by
    rw [hfMi, hfi, K.left_distrib, K.mul_one, ← K.pow_add]
    have hadd : i + (M - i) = M := Nat.add_sub_of_le (Nat.le_of_lt hiM)
    rw [hadd, hβ.pow_M, K.add_comm]
  have hpow : K.pow α (f i) = K.pow α (f (M - i) + i * r) := by
    rw [← hkey, K.pow_add, K.mul_comm, Nat.mul_comm i r, K.pow_mul, hαr]
  have hmod := (hα.pow_eq_iff_mod_eq hM0 (f i) (f (M - i) + i * r)).mp hpow
  rw [Nat.mod_eq_of_lt (hf.maps_to i hi1 hiM).2] at hmod
  exact hmod

/-- **Theorem 1A (Recovery of Coprime Multiplier):**
    The quantity `c = (f 1 + M - f (M - 1)) % M` depends only on the permutation `f`,
    satisfies `1 <= c < M`, `gcd(c, M) = 1`, and recovers `α^c = β`. -/
theorem g2_char2_multiplier_coprime {F : Type} {K : CharTwoField F} {M : Nat} {α β : F}
    {f : Nat → Nat} (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    let c := (f 1 + M - f (M - 1)) % M
    1 ≤ c ∧ c < M ∧ Nat.gcd c M = 1 ∧ K.pow α c = β := by
  obtain ⟨r, s, hr1, hrM, _, _, hαr, _, _, hgcd⟩ := hα.exists_log_and_inv hβ hM
  have h1 := g2_char2_reciprocal_core hM hα hβ hαr hf 1 (by omega) (by omega)
  have hfM1 := (hf.maps_to (M - 1) (by omega) (by omega)).2
  have hc_eq : (f 1 + M - f (M - 1)) % M = r := by
    rw [h1, Nat.one_mul]
    have hlt : f (M - 1) < M := hfM1
    have hsum : (f (M - 1) + r) % M + M - f (M - 1) =
                if f (M - 1) + r < M then r + M else r := by
      split
      · rename_i h
        rw [Nat.mod_eq_of_lt h]
        omega
      · rename_i h
        have hmod : (f (M - 1) + r) % M = f (M - 1) + r - M := by
          have hge : M ≤ f (M - 1) + r := by omega
          calc (f (M - 1) + r) % M
            _ = ((f (M - 1) + r - M) + M) % M := by rw [Nat.sub_add_cancel hge]
            _ = (f (M - 1) + r - M) % M := Nat.add_mod_right _ _
            _ = f (M - 1) + r - M := Nat.mod_eq_of_lt (by omega)
        omega
    rw [hsum]
    split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrM]
    · rw [Nat.mod_eq_of_lt hrM]
  dsimp only
  rw [hc_eq]
  exact ⟨hr1, hrM, hgcd, hαr⟩

/-- **Theorem 1B (Problem 22 — Reciprocal Linear Congruence, Exact Char-2 Analogue of Eq. (13)):**
    For EVERY `G_2` permutation `f` in ANY finite field of characteristic 2 of order `q = M + 1`
    (`M >= 2`), and for EVERY `i ∈ {1, ..., M - 1}`:

      `f(i) - f(M - i) ≡ i * [f(1) - f(M - 1)] (mod M)`.

    In Drakakis's notation (`M = q - 1`, `M - 1 = q - 2`):
      `f(i) - f(q - 1 - i) ≡ i * [f(1) - f(q - 2)] (mod q - 1)`. -/
theorem g2_char2_reciprocal_congruence {F : Type} {K : CharTwoField F} {M : Nat} {α β : F}
    {f : Nat → Nat} (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    ∀ i, 1 ≤ i → i < M →
      ((f i : Int) - (f (M - i) : Int)) % (M : Int) =
      ((i : Int) * ((f 1 : Int) - (f (M - 1) : Int))) % (M : Int) := by
  intro i hi1 hiM
  have ⟨_, hcM, _, hαc⟩ := g2_char2_multiplier_coprime hM hα hβ hf
  let c := (f 1 + M - f (M - 1)) % M
  have hcore := g2_char2_reciprocal_core hM hα hβ hαc hf i hi1 hiM
  have hMi := hf.maps_to (M - i) (by omega) (by omega)
  have hfM1 := hf.maps_to (M - 1) (by omega) (by omega)
  -- Express `((f 1 : Int) - f (M - 1)) % M = (c : Int)`
  have hc_int : ((f 1 : Int) - (f (M - 1) : Int)) % (M : Int) = (c : Int) := by
    have hfM1_le : f (M - 1) ≤ f 1 + M := by omega
    have h1 : (f 1 : Int) - (f (M - 1) : Int) + (M : Int) =
              ((f 1 + M - f (M - 1) : Nat) : Int) := by omega
    have h2 : (((f 1 : Int) - (f (M - 1) : Int)) + (M : Int)) % (M : Int) =
              ((f 1 : Int) - (f (M - 1) : Int)) % (M : Int) := Int.add_emod_right _ _
    rw [← h2, h1]
    exact (Int.natCast_emod (f 1 + M - f (M - 1)) M).symm
  -- Express `((f i : Int) - f (M - i)) % M = ((i * c : Nat) : Int) % M`
  have hlhs : ((f i : Int) - (f (M - i) : Int)) % (M : Int) = ((i * c : Nat) : Int) % (M : Int) := by
    have hfi_int : (f i : Int) = (((f (M - i) + i * c) % M : Nat) : Int) := by
      exact congrArg Nat.cast hcore
    rw [hfi_int, Int.natCast_emod]
    have hsub : ((((f (M - i) + i * c : Nat) : Int) % (M : Int)) - (f (M - i) : Int)) % (M : Int) =
                (((f (M - i) + i * c : Nat) : Int) - (f (M - i) : Int)) % (M : Int) := by
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    rw [hsub]
    have hsimp : ((f (M - i) + i * c : Nat) : Int) - (f (M - i) : Int) = ((i * c : Nat) : Int) := by
      omega
    rw [hsimp]
  rw [hlhs, Int.natCast_mul]
  calc ((i : Int) * (c : Int)) % (M : Int)
    _ = ((i : Int) % (M : Int) * ((c : Int) % (M : Int))) % (M : Int) := Int.mul_emod _ _ _
    _ = ((i : Int) % (M : Int) * ((((f 1 : Int) - (f (M - 1) : Int)) % (M : Int)) % (M : Int))) % (M : Int) := by
          rw [hc_int]
    _ = ((i : Int) % (M : Int) * (((f 1 : Int) - (f (M - 1) : Int)) % (M : Int))) % (M : Int) := by
          rw [Int.emod_emod]
    _ = ((i : Int) * ((f 1 : Int) - (f (M - 1) : Int))) % (M : Int) := (Int.mul_emod _ _ _).symm

/-- Helper: when `M` is odd (`M % 2 = 1`) and `1 <= i < M`, we have `1 <= (2 * i) % M < M`. -/
theorem two_mul_mod_pos {M i : Nat} (hodd : M % 2 = 1) (hi1 : 1 ≤ i) (hiM : i < M) :
    1 ≤ (2 * i) % M ∧ (2 * i) % M < M := by
  have hM0 : 0 < M := by omega
  refine ⟨?_, Nat.mod_lt _ hM0⟩
  cases h : (2 * i) % M with
  | zero =>
    have hdvd : M ∣ 2 * i := Nat.dvd_of_mod_eq_zero h
    obtain ⟨k, hk⟩ := hdvd
    match k with
    | 0 => omega
    | 1 => omega
    | _ + 2 =>
      have : M * 2 ≤ 2 * i := by
        rw [hk]
        exact Nat.mul_le_mul_left M (by omega)
      omega
  | succ _ => omega

/-- **Theorem 2A (Problem 22 — Frobenius Doubling Equivariance, Unique to Characteristic 2):**
    For EVERY `G_2` permutation `f` in ANY finite field of characteristic 2 of order `q = M + 1`
    (so `M = q - 1 = 2^m - 1` is odd and `>= 3`), and for EVERY `i ∈ {1, ..., M - 1}`:

      `f((2 * i) % M) = (2 * f i) % M`. -/
theorem g2_char2_frobenius_equivariance {F : Type} {K : CharTwoField F} {M : Nat} {α β : F}
    {f : Nat → Nat} (hodd : M % 2 = 1) (hM : 2 ≤ M)
    (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    ∀ i, 1 ≤ i → i < M → f ((2 * i) % M) = (2 * f i) % M := by
  intro i hi1 hiM
  have hM0 : 0 < M := by omega
  have ⟨h2i1, h2iM⟩ := two_mul_mod_pos hodd hi1 hiM
  have h1 := hf.g2_eq i hi1 hiM
  have h2 := hf.g2_eq ((2 * i) % M) h2i1 h2iM
  -- Square `α^(f i) + β^i = 1` using Freshman's dream in characteristic 2:
  have hsq : K.add (K.pow α (2 * f i)) (K.pow β (2 * i)) = K.one := by
    have hmul : K.mul (K.add (K.pow α (f i)) (K.pow β i)) (K.add (K.pow α (f i)) (K.pow β i)) =
                K.mul K.one K.one := by rw [h1]
    rw [K.frob_add, K.one_mul, ← K.pow_frob, ← K.pow_frob] at hmul
    exact hmul
  rw [hβ.pow_mod (2 * i)] at hsq
  -- Both `α^(f ((2 * i) % M))` and `α^(2 * f i)` equal `1 + β^((2 * i) % M)`
  have heq : K.pow α (f ((2 * i) % M)) = K.pow α (2 * f i) := by
    rw [eq_one_add_of_add_eq_one K h2, eq_one_add_of_add_eq_one K hsq]
  have hmod := (hα.pow_eq_iff_mod_eq hM0 _ _).mp heq
  rw [Nat.mod_eq_of_lt (hf.maps_to _ h2i1 h2iM).2] at hmod
  exact hmod

/-- **Theorem 2B (Iterated Frobenius Equivariance):**
    For every `k : Nat` and `1 <= i < M`,
      `f((2^k * i) % M) = (2^k * f i) % M`. -/
theorem g2_char2_frobenius_iter {F : Type} {K : CharTwoField F} {M : Nat} {α β : F}
    {f : Nat → Nat} (hodd : M % 2 = 1) (hM : 2 ≤ M)
    (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    ∀ k i, 1 ≤ i → i < M → f ((2 ^ k * i) % M) = (2 ^ k * f i) % M := by
  intro k
  induction k with
  | zero =>
    intro i hi1 hiM
    simp only [Nat.pow_zero, Nat.one_mul]
    rw [Nat.mod_eq_of_lt hiM, Nat.mod_eq_of_lt (hf.maps_to i hi1 hiM).2]
  | succ k ih =>
    intro i hi1 hiM
    have hstep := g2_char2_frobenius_equivariance hodd hM hα hβ hf
    have hpow_step : (2 ^ (k + 1) * i) % M = (2 * ((2 ^ k * i) % M)) % M := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      rw [Nat.mul_mod 2 (2 ^ k * i) M, Nat.mul_mod 2 ((2 ^ k * i) % M) M, Nat.mod_mod]
    have hpow_f : (2 ^ (k + 1) * f i) % M = (2 * ((2 ^ k * f i) % M)) % M := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      rw [Nat.mul_mod 2 (2 ^ k * f i) M, Nat.mul_mod 2 ((2 ^ k * f i) % M) M, Nat.mod_mod]
    -- Show `1 <= (2^k * i) % M < M` by induction on `k`
    have hki_bounds : 1 ≤ (2 ^ k * i) % M ∧ (2 ^ k * i) % M < M := by
      clear ih hstep hpow_step hpow_f
      induction k with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul]
        rw [Nat.mod_eq_of_lt hiM]
        exact ⟨hi1, hiM⟩
      | succ k' ih' =>
        have h1 : (2 ^ (k' + 1) * i) % M = (2 * ((2 ^ k' * i) % M)) % M := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
          rw [Nat.mul_mod 2 (2 ^ k' * i) M, Nat.mul_mod 2 ((2 ^ k' * i) % M) M, Nat.mod_mod]
        rw [h1]
        exact two_mul_mod_pos hodd ih'.1 ih'.2
    rw [hpow_step, hstep _ hki_bounds.1 hki_bounds.2, ih i hi1 hiM, hpow_f]

/-- **Theorem 3 (Problem 22 — Twisted Involution Law):**
    Let `c = (f 1 + M - f (M - 1)) % M`. Then there exists `c_inv ∈ {1, ..., M - 1}` with
    `(c * c_inv) % M = 1` such that for every `i ∈ {1, ..., M - 1}`:
      `1 <= (c_inv * f i) % M < M`  and  `f ((c_inv * f i) % M) = (c * i) % M`. -/
theorem g2_char2_twisted_involution {F : Type} {K : CharTwoField F} {M : Nat} {α β : F}
    {f : Nat → Nat} (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    let c := (f 1 + M - f (M - 1)) % M
    ∃ c_inv, 1 ≤ c_inv ∧ c_inv < M ∧ (c * c_inv) % M = 1 ∧
      ∀ i, 1 ≤ i → i < M →
        1 ≤ (c_inv * f i) % M ∧ (c_inv * f i) % M < M ∧
        f ((c_inv * f i) % M) = (c * i) % M := by
  have hM0 : 0 < M := by omega
  obtain ⟨r, s, hr1, hrM, hs1, hsM, hαr, hβs, hrs, _⟩ := hα.exists_log_and_inv hβ hM
  have ⟨hc1, hcM, _, hαc⟩ := g2_char2_multiplier_coprime hM hα hβ hf
  let c := (f 1 + M - f (M - 1)) % M
  have hcr : (f 1 + M - f (M - 1)) % M = r := by
    have hpow : K.pow α c = K.pow α r := by rw [hαc, hαr]
    have hmod := (hα.pow_eq_iff_mod_eq hM0 c r).mp hpow
    rw [Nat.mod_eq_of_lt hcM, Nat.mod_eq_of_lt hrM] at hmod
    exact hmod
  refine ⟨s, hs1, hsM, by rw [hcr]; exact hrs, ?_⟩
  intro i hi1 hiM
  have ⟨hfi1, hfiM⟩ := hf.maps_to i hi1 hiM
  have hsf_lt : (s * f i) % M < M := Nat.mod_lt _ hM0
  have hsf_pos : 1 ≤ (s * f i) % M := by
    cases hmod0 : (s * f i) % M with
    | zero =>
      -- Then `β^(s * f i) = 1`, i.e. `α^(f i) = 1`, contradicting `1 <= f i < M`
      have h1 : K.pow α (f i) = K.one := by
        rw [← hβs, ← K.pow_mul, hβ.pow_mod, hmod0, K.pow_zero]
      have hfi0 := hα.order_minimal (f i) hfiM h1
      omega
    | succ _ => omega
  refine ⟨hsf_pos, hsf_lt, ?_⟩
  -- Compute `α^(f ((s * f i) % M))`:
  -- `β^((s * f i) % M) = β^(s * f i) = (β^s)^(f i) = α^(f i)`
  have hβ_eq : K.pow β ((s * f i) % M) = K.pow α (f i) := by
    rw [← hβ.pow_mod, K.pow_mul, hβs]
  have h2 := eq_one_add_of_add_eq_one K (hf.g2_eq ((s * f i) % M) hsf_pos hsf_lt)
  have h1 := eq_one_add_of_add_eq_one K (hf.g2_eq i hi1 hiM)
  -- `α^(f ((s * f i) % M)) = 1 + α^(f i) = 1 + (1 + β^i) = β^i = α^(c * i)`
  have hα_eq : K.pow α (f ((s * f i) % M)) = K.pow α (c * i) := by
    rw [h2, hβ_eq, h1, ← K.add_assoc, K.add_self, K.zero_add, K.pow_mul, hαc]
  have hmod := (hα.pow_eq_iff_mod_eq hM0 _ _).mp hα_eq
  rw [Nat.mod_eq_of_lt (hf.maps_to _ hsf_pos hsf_lt).2] at hmod
  exact hmod

/-- **Theorem 4 (Characterization of Lempel Symmetric `G_2` Arrays in Characteristic 2):**
    `α = β` holds if and only if `(f 1 + M - f (M - 1)) % M = 1`; and in that case,
    `f` is an involution (`f (f i) = i`) satisfying `f i = (f (M - i) + i) % M`. -/
theorem g2_char2_symmetric_iff {F : Type} {K : CharTwoField F} {M : Nat} {α β : F}
    {f : Nat → Nat} (hM : 2 ≤ M) (hα : IsPrimitiveRoot K M α) (hβ : IsPrimitiveRoot K M β)
    (hf : IsG2Perm K M α β f) :
    (α = β ↔ (f 1 + M - f (M - 1)) % M = 1) ∧
    (α = β → ∀ i, 1 ≤ i → i < M → f (f i) = i ∧ f i = (f (M - i) + i) % M) := by
  have hM0 : 0 < M := by omega
  have ⟨_, hcM, _, hαc⟩ := g2_char2_multiplier_coprime hM hα hβ hf
  let c := (f 1 + M - f (M - 1)) % M
  constructor
  · constructor
    · intro hab
      have hpow : K.pow α c = K.pow α 1 := by rw [hαc, hab, K.pow_one]
      have hmod := (hα.pow_eq_iff_mod_eq hM0 c 1).mp hpow
      rw [Nat.mod_eq_of_lt hcM, Nat.mod_eq_of_lt (by omega : 1 < M)] at hmod
      exact hmod
    · intro hc1
      rw [← hαc, hc1, K.pow_one]
  · intro hab i hi1 hiM
    have hα1 : K.pow α 1 = β := by rw [K.pow_one, hab]
    have hrec := g2_char2_reciprocal_core hM hα hβ hα1 hf i hi1 hiM
    rw [Nat.mul_one] at hrec
    have ⟨hfi1, hfiM⟩ := hf.maps_to i hi1 hiM
    have h1 := eq_one_add_of_add_eq_one K (hf.g2_eq i hi1 hiM)
    have h2 := eq_one_add_of_add_eq_one K (hf.g2_eq (f i) hfi1 hfiM)
    rw [← hab] at h1 h2
    have hffi : K.pow α (f (f i)) = K.pow α i := by
      rw [h2, h1, ← K.add_assoc, K.add_self, K.zero_add]
    have hmod := (hα.pow_eq_iff_mod_eq hM0 _ _).mp hffi
    rw [Nat.mod_eq_of_lt (hf.maps_to (f i) hfi1 hfiM).2, Nat.mod_eq_of_lt hiM] at hmod
    exact ⟨hmod, hrec⟩

/-! ## Section 5: Concrete Instantiation on `F_8` and Strict Non-Triviality Witness -/

/-- Addition in `F_8 = F_2[x]/(x^3 + x + 1)` represented as `Fin 8` (bitwise XOR). -/
def f8Add (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Multiplication in `F_8 = F_2[x]/(x^3 + x + 1)` (irreducible polynomial `0b1011 = 11`). -/
def f8Mul (a b : Fin 8) : Fin 8 :=
  let step (acc x : Nat) (bit : Nat) : Nat :=
    if (b.val >>> bit) &&& 1 == 1 then acc ^^^ x else acc
  let x0 := a.val
  let x1 := let t := x0 <<< 1; if t &&& 8 == 8 then t ^^^ 11 else t
  let x2 := let t := x1 <<< 1; if t &&& 8 == 8 then t ^^^ 11 else t
  let r := step (step (step 0 x0 0) x1 1) x2 2
  ⟨r % 8, Nat.mod_lt _ (by decide)⟩

/-- Multiplicative inverse in `F_8` (`0 ↦ 0`, `x ↦ x^6` for `x ≠ 0`). -/
def f8Inv (a : Fin 8) : Fin 8 :=
  match a.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨3, by decide⟩
  | _ => ⟨4, by decide⟩

/-- The finite field `F_8` as an explicit `CharTwoField (Fin 8)`. -/
def F8 : CharTwoField (Fin 8) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f8Add
  mul := f8Mul
  inv := f8Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_inv_cancel := by decide
  left_distrib := by decide
  one_ne_zero := by decide

/-- `x` (`2 : Fin 8`) is a primitive root of order `7` in `F_8`. -/
theorem f8_x_primitive : IsPrimitiveRoot F8 7 ⟨2, by decide⟩ where
  ne_zero := by decide
  pow_M := by decide
  order_minimal := by
    intro k hk hpow
    match k with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 => exact absurd hpow (by decide)
    | n + 7 => omega
  surj := by
    intro x hx
    match x with
    | ⟨0, _⟩ => exact False.elim (hx rfl)
    | ⟨1, _⟩ => exact ⟨0, by decide, rfl⟩
    | ⟨2, _⟩ => exact ⟨1, by decide, rfl⟩
    | ⟨3, _⟩ => exact ⟨3, by decide, rfl⟩
    | ⟨4, _⟩ => exact ⟨2, by decide, rfl⟩
    | ⟨5, _⟩ => exact ⟨6, by decide, rfl⟩
    | ⟨6, _⟩ => exact ⟨4, by decide, rfl⟩
    | ⟨7, _⟩ => exact ⟨5, by decide, rfl⟩

/-- The Lempel `G_2(2, 3, x, x)` permutation `[3, 6, 1, 5, 4, 2]` of order `6`. -/
def g2F8Example (i : Nat) : Nat :=
  match i with
  | 1 => 3
  | 2 => 6
  | 3 => 1
  | 4 => 5
  | 5 => 4
  | 6 => 2
  | _ => 0

theorem g2F8Example_is_G2 : IsG2Perm F8 7 ⟨2, by decide⟩ ⟨2, by decide⟩ g2F8Example where
  maps_to := by
    intro i hi1 hi7
    match i with
    | 1 | 2 | 3 | 4 | 5 | 6 => decide
    | 0 | _ + 7 => omega
  g2_eq := by
    intro i hi1 hi7
    match i with
    | 1 | 2 | 3 | 4 | 5 | 6 => decide
    | 0 | _ + 7 => omega

/-- An explicit non-`G_2` Costas permutation `[1, 3, 2, 5, 6, 4]` of order `6`. -/
def nonG2Order6 (i : Nat) : Nat :=
  match i with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 6
  | 6 => 4
  | _ => 0

/-- **Theorem 5 (Strict Non-Triviality on Costas Arrays):**
    `nonG2Order6` is a genuine Costas permutation of order `6 = 2^3 - 2`, yet it violates
    BOTH the reciprocal linear congruence (Theorem 1B) AND Frobenius equivariance (Theorem 2A).
    Consequently, `nonG2Order6` cannot be a `G_2` permutation for ANY finite field `F` of
    characteristic 2 and ANY primitive elements `α, β ∈ F`. -/
theorem non_g2_costas_order6_witness :
    IsCostasPerm 6 nonG2Order6 ∧
    ¬ (∀ i, 1 ≤ i → i < 7 →
        ((nonG2Order6 i : Int) - (nonG2Order6 (7 - i) : Int)) % 7 =
        ((i : Int) * ((nonG2Order6 1 : Int) - (nonG2Order6 6 : Int))) % 7) ∧
    ¬ (∀ i, 1 ≤ i → i < 7 → nonG2Order6 ((2 * i) % 7) = (2 * nonG2Order6 i) % 7) ∧
    (∀ (F : Type) (K : CharTwoField F) (α β : F),
      IsPrimitiveRoot K 7 α → IsPrimitiveRoot K 7 β → ¬ IsG2Perm K 7 α β nonG2Order6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Verify `IsCostasPerm 6 nonG2Order6`
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi6
      match i with
      | 1 | 2 | 3 | 4 | 5 | 6 => decide
      | 0 | _ + 7 => omega
    · intro i j hi1 hi6 hj1 hj6 hEq
      match i, j with
      | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => rfl
      | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
      | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
      | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
      | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
      | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
      | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 => simp [nonG2Order6] at hEq
      | 0, _ | _, 0 | _ + 7, _ | _, _ + 7 => omega
    · intro d i j hd hi1 hid hj1 hjd hdiff
      -- Bound `d ∈ {1..5}`, `i ∈ {1..6}`, `j ∈ {1..6}`
      match d with
      | 0 => omega
      | 1 =>
        match i, j with
        | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
        | 1, 2 | 1, 3 | 1, 4 | 1, 5
        | 2, 1 | 2, 3 | 2, 4 | 2, 5
        | 3, 1 | 3, 2 | 3, 4 | 3, 5
        | 4, 1 | 4, 2 | 4, 3 | 4, 5
        | 5, 1 | 5, 2 | 5, 3 | 5, 4 => simp [nonG2Order6] at hdiff
        | 0, _ | _, 0 | _ + 6, _ | _, _ + 6 => omega
      | 2 =>
        match i, j with
        | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
        | 1, 2 | 1, 3 | 1, 4
        | 2, 1 | 2, 3 | 2, 4
        | 3, 1 | 3, 2 | 3, 4
        | 4, 1 | 4, 2 | 4, 3 => simp [nonG2Order6] at hdiff
        | 0, _ | _, 0 | _ + 5, _ | _, _ + 5 => omega
      | 3 =>
        match i, j with
        | 1, 1 | 2, 2 | 3, 3 => rfl
        | 1, 2 | 1, 3 | 2, 1 | 2, 3 | 3, 1 | 3, 2 => simp [nonG2Order6] at hdiff
        | 0, _ | _, 0 | _ + 4, _ | _, _ + 4 => omega
      | 4 =>
        match i, j with
        | 1, 1 | 2, 2 => rfl
        | 1, 2 | 2, 1 => simp [nonG2Order6] at hdiff
        | 0, _ | _, 0 | _ + 3, _ | _, _ + 3 => omega
      | 5 => omega
      | _ + 6 => omega
  · -- Violates reciprocal linear congruence at `i = 2`: `(3 - 6) % 7 = 4 ≠ (2 * (1 - 4)) % 7 = 1`
    intro h
    have h2 := h 2 (by decide) (by decide)
    simp [nonG2Order6] at h2
  · -- Violates Frobenius equivariance at `i = 1`: `nonG2Order6 2 = 3 ≠ 2`
    intro h
    have h1 := h 1 (by decide) (by decide)
    simp [nonG2Order6] at h1
  · -- Therefore cannot be a `G_2` permutation in ANY characteristic-2 field
    intro F K α β hα hβ hg2
    have hfrob := g2_char2_frobenius_equivariance (by decide : 7 % 2 = 1) (by decide : 2 ≤ 7) hα hβ hg2
    have h1 := hfrob 1 (by decide) (by decide)
    simp [nonG2Order6] at h1

/-! ## Section 6: Unified Main Resolution Theorem & Axiom Audit -/

/-- **Main Theorem (Complete Resolution of Drakakis 2011, Problem 22):**
    For every `m >= 2`, every finite field `F` of characteristic 2 of order `q = 2^m`,
    every pair of primitive elements `α, β ∈ F^\times` (order `M = 2^m - 1`), and every
    Golomb `G_2(2, m, α, β)` permutation `f`, `f` is a Costas permutation of order `2^m - 2`
    satisfying:
    1. Reciprocal linear congruence with coprime multiplier `c = (f 1 + M - f (M - 1)) % M`;
    2. Frobenius doubling equivariance (and all its iterates `2^k`);
    3. Twisted involution law with `c_inv`. -/
theorem drakakis_problem_22_resolution {F : Type} {K : CharTwoField F} {m : Nat} {α β : F}
    {f : Nat → Nat} (hm : 2 ≤ m)
    (hα : IsPrimitiveRoot K (2 ^ m - 1) α) (hβ : IsPrimitiveRoot K (2 ^ m - 1) β)
    (hf : IsG2Perm K (2 ^ m - 1) α β f) :
    let M := 2 ^ m - 1
    let c := (f 1 + M - f (M - 1)) % M
    IsCostasPerm (M - 1) f ∧
    (1 ≤ c ∧ c < M ∧ Nat.gcd c M = 1) ∧
    (∀ i, 1 ≤ i → i < M →
      ((f i : Int) - (f (M - i) : Int)) % (M : Int) =
      ((i : Int) * ((f 1 : Int) - (f (M - 1) : Int))) % (M : Int)) ∧
    (∀ k i, 1 ≤ i → i < M → f ((2 ^ k * i) % M) = (2 ^ k * f i) % M) ∧
    (∃ c_inv, 1 ≤ c_inv ∧ c_inv < M ∧ (c * c_inv) % M = 1 ∧
      ∀ i, 1 ≤ i → i < M → f ((c_inv * f i) % M) = (c * i) % M) := by
  have h2m : 4 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    simpa using this
  have hM : 2 ≤ 2 ^ m - 1 := by omega
  have hodd : (2 ^ m - 1) % 2 = 1 := by
    have heven : 2 ∣ 2 ^ m := by
      cases m with
      | zero => omega
      | succ m' => exact ⟨2 ^ m', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    omega
  have hcostas := g2_char2_costas hM hα hβ hf
  have ⟨hc1, hcM, hgcd, _⟩ := g2_char2_multiplier_coprime hM hα hβ hf
  have hrec := g2_char2_reciprocal_congruence hM hα hβ hf
  have hfrob := g2_char2_frobenius_iter hodd hM hα hβ hf
  obtain ⟨c_inv, hci1, hciM, hcc, hinv⟩ := g2_char2_twisted_involution hM hα hβ hf
  refine ⟨hcostas, ⟨hc1, hcM, hgcd⟩, hrec, hfrob, ⟨c_inv, hci1, hciM, hcc, ?_⟩⟩
  intro i hi1 hiM
  exact (hinv i hi1 hiM).2.2

end DrakakisProblem22

#print axioms DrakakisProblem22.g2_char2_bijection
#print axioms DrakakisProblem22.g2_char2_costas
#print axioms DrakakisProblem22.g2_char2_multiplier_coprime
#print axioms DrakakisProblem22.g2_char2_reciprocal_congruence
#print axioms DrakakisProblem22.g2_char2_frobenius_equivariance
#print axioms DrakakisProblem22.g2_char2_frobenius_iter
#print axioms DrakakisProblem22.g2_char2_twisted_involution
#print axioms DrakakisProblem22.g2_char2_symmetric_iff
#print axioms DrakakisProblem22.f8_x_primitive
#print axioms DrakakisProblem22.g2F8Example_is_G2
#print axioms DrakakisProblem22.non_g2_costas_order6_witness
#print axioms DrakakisProblem22.drakakis_problem_22_resolution
