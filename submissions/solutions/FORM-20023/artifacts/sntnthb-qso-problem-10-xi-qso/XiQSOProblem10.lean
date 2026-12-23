/-!
# Resolution of Problem 10 of Ganikhodzhaev, Mukhamedov, and Rozikov (arXiv:0902.4207)

This standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports) formalization
completely resolves **Problem 10** from:

  R. N. Ganikhodzhaev, F. M. Mukhamedov, and U. A. Rozikov,
  "Quadratic Stochastic Operators and Processes: Results and Open Problems",
  arXiv:0902.4207 (Section 7, Problem 10).

## Main Results Formalized (for any Archimedean ordered field `F`, including `ℝ` and `ℚ`):

1. **Exact One-Step Quadratic Contraction (`xiQSO_one_step_contraction`)**:
   For any `m ≥ 0`, `q ≥ 1`, any partition `ξ : Fin m → Fin q` of `E = {1, ..., m}`,
   and any `ξ`-QSO `V : S^m → S^m` satisfying the empty-body condition
   `P_{ij,k} = 0` for `k ≠ 0` whenever `i, j ∈ E_p ∪ {0}`:
   `nonEmptyMass (V.apply x) ≤ ((q - 1) / q) * (nonEmptyMass x)^2` for all `x ∈ S^m`.

2. **Doubly-Exponential and Exponential Convergence Bounds
   (`xiQSO_doubly_exponential_bound`, `xiQSO_exponential_l1_bound`)**:
   For all `x ∈ S^m` and all `n : Nat`:
   - `nonEmptyMass (V.iter n x) ≤ ((q - 1) / q)^(2^n - 1) * (nonEmptyMass x)^(2^n)`
   - `l1DistToE0 (V.iter n x) ≤ 2 * ((q - 1) / q)^n`

3. **Unique Fixed Point (`xiQSO_unique_fixed_point`)**:
   `e_0 = (1, 0, ..., 0)` is the unique fixed point of `V` in `S^m`.

4. **Global Convergence (`xiQSO_converges_to_e0`)**:
   For every `x ∈ S^m` and every `ε > 0`, there exists `N` such that
   `l1DistToE0 (V.iter n x) < ε` for all `n ≥ N`.

5. **Exact Sharpness (`xiQSO_sharpness`)**:
   For every `q ≥ 1`, `m : Nat`, and surjective partition `ξ : Fin m → Fin q`
   (witnessed by `rep : Fin q → Fin m` with `ξ (rep p) = p`), there exists a
   `ξ`-QSO `V` and initial state `x₀ ∈ S^m` achieving exact equality
   `nonEmptyMass (V.iter n x₀) = ((q - 1) / q)^(2^n - 1)` for all `n : Nat`.

6. **Necessity of the Empty-Body Interaction Condition (`empty_body_interaction_necessary`)**:
   If `P_{0j,k} = 0` (`k ≠ 0`) is dropped while keeping `P_{ij,k} = 0` for `i, j ∈ E_p`
   and `P_{00,0} = 1`, Theorem 5 fails already for `m = 1, q = 1`: the explicit QSO
   `V(x₀, x₁) = (x₀² + x₁², 2 x₀ x₁)` on `S¹` has two distinct fixed points `(1, 0)`
   and `(1/2, 1/2)`, and satisfies `1 - 2 (V^n x)₁ = (1 - 2 x₁)^(2^n)` for all `n`.

7. **Non-Vacuity (`RatF`)**:
   An explicit self-contained construction of the rational field `RatF` as a quotient
   of `Int × {d : Nat // 0 < d}` instantiating `ArchimedeanOrderedField`.
-/

namespace Problem10

/-! ## Section 1: Archimedean Ordered Field Abstraction -/

class ArchimedeanOrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : F, le a a
  le_trans : ∀ a b c : F, le a b → le b c → le a c
  le_antisymm : ∀ a b : F, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : F, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b : F, le a b → ∀ c : F, le (add c a) (add c b)
  mul_nonneg : ∀ a b : F, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ a : F, ∃ k : Nat, lt a (Nat.rec zero (fun _ acc => add acc one) k)

section FieldBasics

variable {F : Type} [ArchimedeanOrderedField F]

def fzero : F := ArchimedeanOrderedField.zero
def fone : F := ArchimedeanOrderedField.one
def fadd (a b : F) : F := ArchimedeanOrderedField.add a b
def fneg (a : F) : F := ArchimedeanOrderedField.neg a
def fsub (a b : F) : F := fadd a (fneg b)
def fmul (a b : F) : F := ArchimedeanOrderedField.mul a b
def finv (a : F) : F := ArchimedeanOrderedField.inv a
def fdiv (a b : F) : F := fmul a (finv b)
def fle (a b : F) : Prop := ArchimedeanOrderedField.le a b
def flt (a b : F) : Prop := ArchimedeanOrderedField.lt a b

def ofNatF : Nat → F
  | 0 => fzero
  | n + 1 => fadd (ofNatF n) fone

def fpow (a : F) : Nat → F
  | 0 => fone
  | n + 1 => fmul (fpow a n) a

local infixl:65 " ⊞ " => fadd
local infixl:65 " ⊟ " => fsub
local infixl:70 " ⊠ " => fmul
local infixl:70 " ⊘ " => fdiv
local infix:50 " ≼ " => fle
local infix:50 " ≺ " => flt

theorem fadd_comm (a b : F) : a ⊞ b = b ⊞ a := ArchimedeanOrderedField.add_comm a b
theorem fadd_assoc (a b c : F) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := ArchimedeanOrderedField.add_assoc a b c
theorem fzero_add (a : F) : fzero ⊞ a = a := ArchimedeanOrderedField.zero_add a
theorem fadd_zero (a : F) : a ⊞ fzero = a := by rw [fadd_comm, fzero_add]
theorem fadd_left_neg (a : F) : fneg a ⊞ a = fzero := ArchimedeanOrderedField.add_left_neg a
theorem fadd_right_neg (a : F) : a ⊞ fneg a = fzero := by rw [fadd_comm, fadd_left_neg]
theorem fsub_self (a : F) : a ⊟ a = fzero := fadd_right_neg a
theorem fmul_comm (a b : F) : a ⊠ b = b ⊠ a := ArchimedeanOrderedField.mul_comm a b
theorem fmul_assoc (a b c : F) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := ArchimedeanOrderedField.mul_assoc a b c
theorem fone_mul (a : F) : fone ⊠ a = a := ArchimedeanOrderedField.one_mul a
theorem fmul_one (a : F) : a ⊠ fone = a := by rw [fmul_comm, fone_mul]
theorem fleft_distrib (a b c : F) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) :=
  ArchimedeanOrderedField.left_distrib a b c
theorem fright_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun t => fneg c ⊞ t) h
  simpa only [← fadd_assoc, fadd_left_neg, fzero_add] using h1

theorem fadd_right_cancel {a b c : F} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [fadd_comm a c, fadd_comm b c] at h
  exact fadd_left_cancel h

theorem fmul_zero (a : F) : a ⊠ fzero = fzero := by
  have h : (a ⊠ fzero) ⊞ (a ⊠ fzero) = (a ⊠ fzero) ⊞ fzero := by
    rw [← fleft_distrib, fzero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : F) : fzero ⊠ a = fzero := by rw [fmul_comm, fmul_zero]

theorem fneg_eq_of_add_eq_zero {a b : F} (h : a ⊞ b = fzero) : b = fneg a := by
  apply fadd_left_cancel (c := a)
  rw [h, fadd_right_neg]

theorem fneg_neg (a : F) : fneg (fneg a) = a := by
  symm
  exact fneg_eq_of_add_eq_zero (fadd_left_neg a)

theorem fneg_zero : fneg (fzero : F) = fzero := by
  symm
  exact fneg_eq_of_add_eq_zero (fzero_add fzero)

theorem fneg_add (a b : F) : fneg (a ⊞ b) = fneg a ⊞ fneg b := by
  symm
  apply fneg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ (fneg a ⊞ fneg b)
      = a ⊞ (b ⊞ (fneg a ⊞ fneg b)) := fadd_assoc _ _ _
    _ = a ⊞ (fneg a ⊞ (b ⊞ fneg b)) := by rw [← fadd_assoc b, fadd_comm b (fneg a), fadd_assoc]
    _ = (a ⊞ fneg a) ⊞ (b ⊞ fneg b) := by rw [← fadd_assoc]
    _ = fzero ⊞ fzero := by rw [fadd_right_neg, fadd_right_neg]
    _ = fzero := fzero_add _

theorem fmul_neg (a b : F) : a ⊠ fneg b = fneg (a ⊠ b) := by
  apply fneg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : F) : fneg a ⊠ b = fneg (a ⊠ b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fneg_mul_neg (a b : F) : fneg a ⊠ fneg b = a ⊠ b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fleft_distrib_sub (a b c : F) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  change a ⊠ (b ⊞ fneg c) = (a ⊠ b) ⊞ fneg (a ⊠ c)
  rw [fleft_distrib, fmul_neg]

theorem fright_distrib_sub (a b c : F) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [fmul_comm, fleft_distrib_sub, fmul_comm c a, fmul_comm c b]

theorem fsub_add_cancel (a b : F) : (a ⊟ b) ⊞ b = a := by
  change (a ⊞ fneg b) ⊞ b = a
  rw [fadd_assoc, fadd_left_neg, fadd_zero]

theorem fadd_sub_cancel (a b : F) : (a ⊞ b) ⊟ b = a := by
  change (a ⊞ b) ⊞ fneg b = a
  rw [fadd_assoc, fadd_right_neg, fadd_zero]

theorem fsub_zero (a : F) : a ⊟ fzero = a := by
  change a ⊞ fneg fzero = a
  rw [fneg_zero, fadd_zero]

theorem fmul_inv_cancel {a : F} (ha : a ≠ fzero) : a ⊠ finv a = fone :=
  ArchimedeanOrderedField.mul_inv_cancel a ha

theorem finv_mul_cancel {a : F} (ha : a ≠ fzero) : finv a ⊠ a = fone := by
  rw [fmul_comm]; exact fmul_inv_cancel ha

theorem fdiv_mul_cancel {a b : F} (hb : b ≠ fzero) : (a ⊘ b) ⊠ b = a := by
  change (a ⊠ finv b) ⊠ b = a
  rw [fmul_assoc, finv_mul_cancel hb, fmul_one]

theorem fmul_div_cancel {a b : F} (hb : b ≠ fzero) : (a ⊠ b) ⊘ b = a := by
  change (a ⊠ b) ⊠ finv b = a
  rw [fmul_assoc, fmul_inv_cancel hb, fmul_one]

/-! ### Order Lemmas -/

theorem fle_refl (a : F) : a ≼ a := ArchimedeanOrderedField.le_refl a
theorem fle_trans {a b c : F} (h1 : a ≼ b) (h2 : b ≼ c) : a ≼ c :=
  ArchimedeanOrderedField.le_trans a b c h1 h2
theorem fle_antisymm {a b : F} (h1 : a ≼ b) (h2 : b ≼ a) : a = b :=
  ArchimedeanOrderedField.le_antisymm a b h1 h2
theorem fle_total (a b : F) : a ≼ b ∨ b ≼ a := ArchimedeanOrderedField.le_total a b
theorem flt_iff (a b : F) : a ≺ b ↔ a ≼ b ∧ ¬ b ≼ a :=
  ArchimedeanOrderedField.lt_iff_le_not_le a b

theorem flt_irrefl (a : F) : ¬ (a ≺ a) := by
  rw [flt_iff]; intro h; exact h.2 h.1

theorem flt_of_le_of_ne {a b : F} (h1 : a ≼ b) (h2 : a ≠ b) : a ≺ b := by
  rw [flt_iff]; refine ⟨h1, ?_⟩
  intro hba; exact h2 (fle_antisymm h1 hba)

theorem fle_of_lt {a b : F} (h : a ≺ b) : a ≼ b := (flt_iff a b).mp h |>.1
theorem fne_of_lt {a b : F} (h : a ≺ b) : a ≠ b := by
  intro heq; subst heq; exact flt_irrefl a h

theorem flt_of_le_of_lt {a b c : F} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [flt_iff] at h2 ⊢
  refine ⟨fle_trans h1 h2.1, ?_⟩
  intro hca; exact h2.2 (fle_trans hca h1)

theorem flt_of_lt_of_le {a b c : F} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [flt_iff] at h1 ⊢
  refine ⟨fle_trans h1.1 h2, ?_⟩
  intro hca; exact h1.2 (fle_trans h2 hca)

theorem flt_trans {a b c : F} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c :=
  flt_of_lt_of_le h1 (fle_of_lt h2)

theorem fadd_le_add_left {a b : F} (h : a ≼ b) (c : F) : c ⊞ a ≼ c ⊞ b :=
  ArchimedeanOrderedField.add_le_add_left a b h c

theorem fadd_le_add_right {a b : F} (h : a ≼ b) (c : F) : a ⊞ c ≼ b ⊞ c := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_le_add_left h c

theorem fadd_le_add {a b c d : F} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  fle_trans (fadd_le_add_right h1 c) (fadd_le_add_left h2 b)

theorem fle_of_add_le_add_left {a b c : F} (h : c ⊞ a ≼ c ⊞ b) : a ≼ b := by
  have h1 := fadd_le_add_left h (fneg c)
  simpa only [← fadd_assoc, fadd_left_neg, fzero_add] using h1

theorem fsub_nonneg {a b : F} : fzero ≼ a ⊟ b ↔ b ≼ a := by
  constructor
  · intro h
    have h1 := fadd_le_add_right h b
    rw [fzero_add, fsub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := fadd_le_add_right h (fneg b)
    rw [fadd_right_neg] at h1
    exact h1

theorem fneg_nonneg_of_nonpos {a : F} (h : a ≼ fzero) : fzero ≼ fneg a := by
  have h1 := fadd_le_add_right h (fneg a)
  rw [fadd_right_neg, fzero_add] at h1
  exact h1

theorem fneg_le_neg {a b : F} (h : a ≼ b) : fneg b ≼ fneg a := by
  have h1 := fadd_le_add_left h (fneg b)
  rw [fadd_left_neg] at h1
  have h2 := fadd_le_add_right h1 (fneg a)
  rw [fzero_add, fadd_assoc, fadd_right_neg, fadd_zero] at h2
  exact h2

theorem fmul_nonneg {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) : fzero ≼ a ⊠ b :=
  ArchimedeanOrderedField.mul_nonneg a b ha hb

theorem fsq_nonneg (a : F) : fzero ≼ a ⊠ a := by
  cases fle_total fzero a with
  | inl h => exact fmul_nonneg h h
  | inr h =>
    have hneg := fneg_nonneg_of_nonpos h
    rw [← fneg_mul_neg]
    exact fmul_nonneg hneg hneg

theorem fzero_lt_one : (fzero : F) ≺ fone := by
  have hle : (fzero : F) ≼ fone := by
    have h := fsq_nonneg (fone : F)
    rw [fone_mul] at h
    exact h
  exact flt_of_le_of_ne hle ArchimedeanOrderedField.zero_ne_one

theorem fzero_le_one : (fzero : F) ≼ fone := fle_of_lt fzero_lt_one

theorem fmul_le_mul_of_nonneg_left {a b c : F} (hab : a ≼ b) (hc : fzero ≼ c) :
    c ⊠ a ≼ c ⊠ b := by
  have h1 : fzero ≼ b ⊟ a := fsub_nonneg.mpr hab
  have h2 : fzero ≼ c ⊠ (b ⊟ a) := fmul_nonneg hc h1
  rw [fleft_distrib_sub] at h2
  exact fsub_nonneg.mp h2

theorem fmul_le_mul_of_nonneg_right {a b c : F} (hab : a ≼ b) (hc : fzero ≼ c) :
    a ⊠ c ≼ b ⊠ c := by
  rw [fmul_comm a c, fmul_comm b c]
  exact fmul_le_mul_of_nonneg_left hab hc

theorem fmul_le_mul {a b c d : F} (hab : a ≼ b) (hcd : c ≼ d)
    (hc : fzero ≼ c) (hb : fzero ≼ b) : a ⊠ c ≼ b ⊠ d :=
  fle_trans (fmul_le_mul_of_nonneg_right hab hc) (fmul_le_mul_of_nonneg_left hcd hb)

theorem fmul_pos {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) : fzero ≺ a ⊠ b := by
  have hle := fmul_nonneg (fle_of_lt ha) (fle_of_lt hb)
  refine flt_of_le_of_ne hle ?_
  intro hzero
  have h1 : finv a ⊠ (a ⊠ b) = finv a ⊠ fzero := congrArg (fun t => finv a ⊠ t) hzero.symm
  rw [← fmul_assoc, finv_mul_cancel (fne_of_lt ha).symm, fone_mul, fmul_zero] at h1
  exact (fne_of_lt hb).symm h1

theorem finv_pos {a : F} (ha : fzero ≺ a) : fzero ≺ finv a := by
  cases fle_total fzero (finv a) with
  | inl hle =>
    refine flt_of_le_of_ne hle ?_
    intro hz
    have h1 := fmul_inv_cancel (fne_of_lt ha).symm
    rw [← hz, fmul_zero] at h1
    exact ArchimedeanOrderedField.zero_ne_one h1
  | inr hle =>
    have hneg : fzero ≼ fneg (finv a) := fneg_nonneg_of_nonpos hle
    have hprod := fmul_nonneg (fle_of_lt ha) hneg
    rw [fmul_neg, fmul_inv_cancel (fne_of_lt ha).symm] at hprod
    have h1 := fadd_le_add_left hprod fone
    rw [fadd_zero, fadd_right_neg] at h1
    exact False.elim (((flt_iff fzero fone).mp fzero_lt_one).2 h1)

theorem fle_of_mul_le_mul_left {a b c : F} (hc : fzero ≺ c) (h : c ⊠ a ≼ c ⊠ b) : a ≼ b := by
  have h1 := fmul_le_mul_of_nonneg_left h (fle_of_lt (finv_pos hc))
  rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel (fne_of_lt hc).symm, fone_mul, fone_mul] at h1
  exact h1

theorem fle_div_iff {a b c : F} (hc : fzero ≺ c) : a ≼ b ⊘ c ↔ a ⊠ c ≼ b := by
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hc)
    rw [fdiv_mul_cancel (fne_of_lt hc).symm] at h1
    exact h1
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hc))
    rw [fmul_assoc, fmul_inv_cancel (fne_of_lt hc).symm, fmul_one] at h1
    exact h1

theorem fdiv_le_iff {a b c : F} (hc : fzero ≺ c) : a ⊘ c ≼ b ↔ a ≼ b ⊠ c := by
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hc)
    rw [fdiv_mul_cancel (fne_of_lt hc).symm] at h1
    exact h1
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hc))
    rw [fmul_assoc, fmul_inv_cancel (fne_of_lt hc).symm, fmul_one] at h1
    exact h1

theorem fdiv_lt_iff {a b c : F} (hc : fzero ≺ c) : a ⊘ c ≺ b ↔ a ≺ b ⊠ c := by
  rw [flt_iff, flt_iff, fdiv_le_iff hc, fle_div_iff hc]

theorem fdiv_nonneg {a b : F} (ha : fzero ≼ a) (hb : fzero ≺ b) : fzero ≼ a ⊘ b :=
  fmul_nonneg ha (fle_of_lt (finv_pos hb))

theorem fdiv_self {a : F} (ha : a ≠ fzero) : a ⊘ a = fone := fmul_inv_cancel ha

theorem ofNatF_zero : ofNatF (F := F) 0 = fzero := rfl
theorem ofNatF_succ (n : Nat) : ofNatF (F := F) (n + 1) = ofNatF n ⊞ fone := rfl
theorem ofNatF_one : ofNatF (F := F) 1 = fone := fzero_add fone

theorem ofNatF_add (m n : Nat) : ofNatF (F := F) (m + n) = ofNatF m ⊞ ofNatF n := by
  induction n with
  | zero => simp [ofNatF_zero, fadd_zero]
  | succ k ih =>
    rw [Nat.add_succ, ofNatF_succ, ofNatF_succ, ih, fadd_assoc]

theorem ofNatF_nonneg (n : Nat) : fzero ≼ ofNatF (F := F) n := by
  induction n with
  | zero => exact fle_refl fzero
  | succ k ih =>
    rw [ofNatF_succ]
    have h := fadd_le_add ih fzero_le_one
    rwa [fzero_add] at h

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : fzero ≺ ofNatF (F := F) n := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [ofNatF_succ]
    have h1 : (fzero : F) ⊞ fone ≼ ofNatF k ⊞ fone := fadd_le_add_right (ofNatF_nonneg k) fone
    rw [fzero_add] at h1
    exact flt_of_lt_of_le fzero_lt_one h1

theorem ofNatF_sub_one {q : Nat} (hq : 1 ≤ q) : ofNatF (F := F) (q - 1) ⊞ fone = ofNatF q := by
  cases q with
  | zero => cases hq
  | succ k => rfl

theorem fpow_zero (a : F) : fpow a 0 = fone := rfl
theorem fpow_succ (a : F) (n : Nat) : fpow a (n + 1) = fpow a n ⊠ a := rfl
theorem fpow_one (a : F) : fpow a 1 = a := fone_mul a

theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = fpow a m ⊠ fpow a n := by
  induction n with
  | zero => rw [Nat.add_zero, fpow_zero, fmul_one]
  | succ k ih => rw [Nat.add_succ, fpow_succ, fpow_succ, ih, fmul_assoc]

theorem fpow_mul (a : F) (m n : Nat) : fpow a (m * n) = fpow (fpow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, fpow_zero, fpow_zero]
  | succ k ih => rw [Nat.mul_succ, fpow_add, fpow_succ, ih]

theorem fpow_nonneg {a : F} (ha : fzero ≼ a) (n : Nat) : fzero ≼ fpow a n := by
  induction n with
  | zero => exact fzero_le_one
  | succ k ih => exact fmul_nonneg ih ha

theorem fpow_le_fpow_left {a b : F} (ha : fzero ≼ a) (hab : a ≼ b) (n : Nat) :
    fpow a n ≼ fpow b n := by
  induction n with
  | zero => exact fle_refl fone
  | succ k ih =>
    exact fmul_le_mul ih hab ha (fpow_nonneg (fle_trans ha hab) k)

theorem fpow_le_one {a : F} (ha0 : fzero ≼ a) (ha1 : a ≼ fone) (n : Nat) :
    fpow a n ≼ fone := by
  induction n with
  | zero => exact fle_refl fone
  | succ k ih =>
    have h := fmul_le_mul ih ha1 ha0 fzero_le_one
    rwa [fone_mul] at h

theorem fpow_le_fpow_of_le_one {a : F} (ha0 : fzero ≼ a) (ha1 : a ≼ fone)
    {m n : Nat} (hmn : m ≤ n) : fpow a n ≼ fpow a m := by
  have hk : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
  rw [hk, fpow_add]
  have h1 := fmul_le_mul_of_nonneg_left (fpow_le_one ha0 ha1 (n - m)) (fpow_nonneg ha0 m)
  rwa [fmul_one] at h1

theorem fpow_mul_distrib (a b : F) (n : Nat) : fpow (a ⊠ b) n = fpow a n ⊠ fpow b n := by
  induction n with
  | zero => rw [fpow_zero, fpow_zero, fpow_zero, fone_mul]
  | succ k ih =>
    rw [fpow_succ, fpow_succ, fpow_succ, ih]
    calc (fpow a k ⊠ fpow b k) ⊠ (a ⊠ b)
        = fpow a k ⊠ (fpow b k ⊠ (a ⊠ b)) := fmul_assoc _ _ _
      _ = fpow a k ⊠ ((fpow b k ⊠ a) ⊠ b) := by rw [← fmul_assoc (fpow b k)]
      _ = fpow a k ⊠ ((a ⊠ fpow b k) ⊠ b) := by rw [fmul_comm (fpow b k) a]
      _ = fpow a k ⊠ (a ⊠ (fpow b k ⊠ b)) := by rw [fmul_assoc a]
      _ = (fpow a k ⊠ a) ⊠ (fpow b k ⊠ b) := by rw [← fmul_assoc]

theorem finv_zero : finv (fzero : F) = fzero := ArchimedeanOrderedField.inv_zero

theorem fpow_div_distrib {a b : F} (n : Nat) : fpow (a ⊘ b) n = fpow a n ⊘ fpow b n := by
  change fpow (a ⊠ finv b) n = fpow a n ⊠ finv (fpow b n)
  rw [fpow_mul_distrib]
  congr 1
  induction n with
  | zero =>
    rw [fpow_zero, fpow_zero]
    have h := fmul_inv_cancel (fne_of_lt (fzero_lt_one (F := F))).symm
    rw [fone_mul] at h
    exact h.symm
  | succ k ih =>
    rw [fpow_succ, fpow_succ, ih]
    by_cases hb : b = fzero
    · subst hb
      rw [finv_zero, fmul_zero, fmul_zero, finv_zero]
    · have hbk : fpow b k ≠ fzero := by
        clear ih
        induction k with
        | zero => rw [fpow_zero]; exact (fne_of_lt fzero_lt_one).symm
        | succ j ihj =>
          rw [fpow_succ]
          intro hzero
          have h1 := congrArg (fun t => t ⊠ finv b) hzero
          rw [fmul_assoc, fmul_inv_cancel hb, fmul_one, fzero_mul] at h1
          exact ihj h1
      have hprod : (fpow b k ⊠ b) ⊠ (finv (fpow b k) ⊠ finv b) = fone := by
        calc (fpow b k ⊠ b) ⊠ (finv (fpow b k) ⊠ finv b)
            = (fpow b k ⊠ finv (fpow b k)) ⊠ (b ⊠ finv b) := by
              rw [fmul_assoc, ← fmul_assoc b, fmul_comm b (finv (fpow b k)), fmul_assoc, ← fmul_assoc]
          _ = fone ⊠ fone := by rw [fmul_inv_cancel hbk, fmul_inv_cancel hb]
          _ = fone := fone_mul fone
      have hbk_ne : fpow b k ⊠ b ≠ fzero := by
        intro hz
        rw [hz, fzero_mul] at hprod
        exact ArchimedeanOrderedField.zero_ne_one hprod
      have h2 := congrArg (fun t => finv (fpow b k ⊠ b) ⊠ t) hprod
      rw [← fmul_assoc, finv_mul_cancel hbk_ne, fone_mul, fmul_one] at h2
      exact h2

theorem bernoulli_ineq {x : F} (hx : fzero ≼ x) (n : Nat) :
    fone ⊞ (ofNatF n ⊠ x) ≼ fpow (fone ⊞ x) n := by
  induction n with
  | zero =>
    rw [ofNatF_zero, fzero_mul, fadd_zero, fpow_zero]
    exact fle_refl fone
  | succ k ih =>
    rw [fpow_succ, ofNatF_succ, fright_distrib, fone_mul]
    have h1x : fzero ≼ fone ⊞ x := by
      have h := fadd_le_add fzero_le_one hx
      rwa [fzero_add] at h
    have h1 := fmul_le_mul_of_nonneg_right ih h1x
    have h2 : (fone ⊞ (ofNatF k ⊠ x)) ⊠ (fone ⊞ x) =
        (fone ⊞ ((ofNatF k ⊠ x) ⊞ x)) ⊞ ((ofNatF k ⊠ x) ⊠ x) := by
      rw [fleft_distrib, fright_distrib, fright_distrib, fone_mul, fmul_one, fone_mul]
      rw [fadd_assoc, fadd_assoc]
      congr 1
      rw [← fadd_assoc]
    rw [h2] at h1
    have hsq : fzero ≼ (ofNatF k ⊠ x) ⊠ x :=
      fmul_nonneg (fmul_nonneg (ofNatF_nonneg k) hx) hx
    have h3 : fone ⊞ ((ofNatF k ⊠ x) ⊞ x) ≼
        (fone ⊞ ((ofNatF k ⊠ x) ⊞ x)) ⊞ ((ofNatF k ⊠ x) ⊠ x) := by
      have h := fadd_le_add_left hsq (fone ⊞ ((ofNatF k ⊠ x) ⊞ x))
      rwa [fadd_zero] at h
    exact fle_trans h3 h1

theorem geom_tendsto_zero {r : F} (hr0 : fzero ≼ r) (hr1 : r ≺ fone) :
    ∀ ε : F, fzero ≺ ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → fpow r n ≺ ε := by
  intro ε hε
  by_cases hrz : r = fzero
  · refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => cases hn
    | succ k => rw [fpow_succ, hrz, fmul_zero]; exact hε
  · have hrpos : fzero ≺ r := flt_of_le_of_ne hr0 (Ne.symm hrz)
    let x := (fone ⊟ r) ⊘ r
    have h1mr : fzero ≺ fone ⊟ r := by
      have hle : fzero ≼ fone ⊟ r := fsub_nonneg.mpr (fle_of_lt hr1)
      refine flt_of_le_of_ne hle ?_
      intro hz
      have h1 := congrArg (fun t => t ⊞ r) hz.symm
      rw [fsub_add_cancel, fzero_add] at h1
      exact (fne_of_lt hr1).symm h1
    have hxpos : fzero ≺ x := fmul_pos h1mr (finv_pos hrpos)
    have h1px : fone ⊞ x = finv r := by
      have h1 : (fone ⊞ x) ⊠ r = fone := by
        rw [fright_distrib, fone_mul]
        change r ⊞ (((fone ⊟ r) ⊘ r) ⊠ r) = fone
        rw [fdiv_mul_cancel hrz, fadd_comm, fsub_add_cancel]
      have h2 := congrArg (fun t => t ⊠ finv r) h1
      rw [fmul_assoc, fmul_inv_cancel hrz, fmul_one, fone_mul] at h2
      exact h2
    obtain ⟨N, hN⟩ := ArchimedeanOrderedField.archimedean ((fone ⊘ ε) ⊘ x)
    have hrec : ∀ k : Nat, Nat.rec (motive := fun _ => F) ArchimedeanOrderedField.zero
        (fun _ acc => ArchimedeanOrderedField.add acc ArchimedeanOrderedField.one) k = ofNatF k := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih => exact congrArg (fun t => t ⊞ fone) ih
    rw [hrec N] at hN
    refine ⟨N, fun n hn => ?_⟩
    have hNle : ofNatF (F := F) N ≼ ofNatF n := by
      have hk : n = N + (n - N) := (Nat.add_sub_cancel' hn).symm
      rw [hk, ofNatF_add]
      have h := fadd_le_add_left (ofNatF_nonneg (F := F) (n - N)) (ofNatF N)
      rwa [fadd_zero] at h
    have h_arch : (fone ⊘ ε) ⊘ x ≺ ofNatF n := flt_of_lt_of_le hN hNle
    have h_mul : fone ⊘ ε ≺ ofNatF n ⊠ x := (fdiv_lt_iff hxpos).mp h_arch
    have h_add : fone ⊘ ε ≺ fone ⊞ (ofNatF n ⊠ x) := by
      have h01 : ofNatF n ⊠ x ≼ fone ⊞ (ofNatF n ⊠ x) := by
        have h := fadd_le_add_right fzero_le_one (ofNatF n ⊠ x)
        rwa [fzero_add] at h
      exact flt_of_lt_of_le h_mul h01
    have h_bern := bernoulli_ineq (fle_of_lt hxpos) n
    rw [h1px] at h_bern
    have h_inv_gt : fone ⊘ ε ≺ fpow (finv r) n := flt_of_lt_of_le h_add h_bern
    have hrn_pos : fzero ≺ fpow r n := by
      clear h_inv_gt h_bern h_add h_mul h_arch hNle hN hn
      induction n with
      | zero => rw [fpow_zero]; exact fzero_lt_one
      | succ k ih => rw [fpow_succ]; exact fmul_pos ih hrpos
    have h_prod_one : fpow r n ⊠ fpow (finv r) n = fone := by
      rw [← fpow_mul_distrib, fmul_inv_cancel hrz]
      clear h_inv_gt h_bern h_add h_mul h_arch hNle hN hrn_pos hn
      induction n with
      | zero => rfl
      | succ k ih => rw [fpow_succ, ih, fone_mul]
    have h_step := (fdiv_lt_iff hε).mp h_inv_gt
    -- h_step : fone ≺ fpow (finv r) n ⊠ ε
    -- multiply both sides by fpow r n > 0:
    have h_lt : fpow r n ⊠ fone ≺ fpow r n ⊠ (fpow (finv r) n ⊠ ε) := by
      have hle := fmul_le_mul_of_nonneg_left (fle_of_lt h_step) (fle_of_lt hrn_pos)
      refine flt_of_le_of_ne hle ?_
      intro heq
      have hcancel := congrArg (fun t => finv (fpow r n) ⊠ t) heq
      rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel (fne_of_lt hrn_pos).symm,
          fone_mul, fone_mul] at hcancel
      exact fne_of_lt h_step hcancel
    rw [fmul_one, ← fmul_assoc, h_prod_one, fone_mul] at h_lt
    exact h_lt

/-! ## Section 2: Finite Sums over `Fin n` and the Algebraic Turán / Cauchy-Schwarz Inequality -/

def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => fzero
  | _ + 1, f => f 0 ⊞ finSum (fun i => f i.succ)

theorem finSum_zero_dim (f : Fin 0 → F) : finSum f = fzero := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → F) :
    finSum f = f 0 ⊞ finSum (fun i => f i.succ) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, h 0, ih (fun i => h i.succ)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (fzero : F)) = fzero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, fzero_add]

theorem finSum_const {n : Nat} (c : F) : finSum (fun _ : Fin n => c) = ofNatF n ⊠ c := by
  induction n with
  | zero => rw [finSum_zero_dim, ofNatF_zero, fzero_mul]
  | succ k ih =>
    rw [finSum_succ, ih, ofNatF_succ, fright_distrib, fone_mul, fadd_comm]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i ⊞ g i) = finSum f ⊞ finSum g := by
  induction n with
  | zero => rw [finSum_zero_dim, finSum_zero_dim, finSum_zero_dim, fzero_add]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    calc (f 0 ⊞ g 0) ⊞ (finSum (fun i => f i.succ) ⊞ finSum (fun i => g i.succ))
        = f 0 ⊞ (g 0 ⊞ (finSum (fun i => f i.succ) ⊞ finSum (fun i => g i.succ))) := fadd_assoc _ _ _
      _ = f 0 ⊞ ((g 0 ⊞ finSum (fun i => f i.succ)) ⊞ finSum (fun i => g i.succ)) := by
            rw [← fadd_assoc (g 0)]
      _ = f 0 ⊞ ((finSum (fun i => f i.succ) ⊞ g 0) ⊞ finSum (fun i => g i.succ)) := by
            rw [fadd_comm (g 0)]
      _ = f 0 ⊞ (finSum (fun i => f i.succ) ⊞ (g 0 ⊞ finSum (fun i => g i.succ))) := by
            rw [fadd_assoc (finSum (fun i => f i.succ))]
      _ = (f 0 ⊞ finSum (fun i => f i.succ)) ⊞ (g 0 ⊞ finSum (fun i => g i.succ)) := by
            rw [← fadd_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => fneg (f i)) = fneg (finSum f) := by
  induction n with
  | zero => exact fneg_zero.symm
  | succ k ih => rw [finSum_succ, finSum_succ, ih, fneg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i ⊟ g i) = finSum f ⊟ finSum g := by
  change finSum (fun i => f i ⊞ fneg (g i)) = finSum f ⊞ fneg (finSum g)
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c ⊠ f i) = c ⊠ finSum f := by
  induction n with
  | zero => rw [finSum_zero_dim, finSum_zero_dim, fmul_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, fleft_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i ⊠ c) = finSum f ⊠ c := by
  induction n with
  | zero => rw [finSum_zero_dim, finSum_zero_dim, fzero_mul]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, fright_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero_dim]
    symm
    exact finSum_zero
  | succ k ih =>
    rw [finSum_succ, ih]
    rw [← finSum_add]
    exact finSum_congr (fun j => (finSum_succ (fun i => f i j)).symm)

theorem finSum_le_finSum {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≼ g i) :
    finSum f ≼ finSum g := by
  induction n with
  | zero => exact fle_refl fzero
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact fadd_le_add (h 0) (ih (fun i => h i.succ))

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, fzero ≼ f i) :
    fzero ≼ finSum f := by
  rw [← finSum_zero (n := n)]
  exact finSum_le_finSum h

theorem finSum_single {n : Nat} (j : Fin n) (c : F) :
    finSum (fun i : Fin n => if i = j then c else fzero) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [finSum_succ]
    cases j using Fin.cases with
    | zero =>
      simp only [ite_true]
      have hrest : finSum (fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then c else fzero) = fzero := by
        calc finSum (fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then c else fzero)
            = finSum (fun _ : Fin k => (fzero : F)) := by
              apply finSum_congr; intro i
              have hne : i.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero i
              simp [hne]
          _ = fzero := finSum_zero
      rw [hrest, fadd_zero]
    | succ j' =>
      have hne0 : (0 : Fin (k + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne0, ite_false, fzero_add]
      have heq : finSum (fun i : Fin k => if i.succ = j'.succ then c else fzero) =
          finSum (fun i : Fin k => if i = j' then c else fzero) := by
        apply finSum_congr
        intro i
        have hiff : i.succ = j'.succ ↔ i = j' := ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
        by_cases h : i = j'
        · simp [h]
        · have h' : i.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, h']
      rw [heq, ih j']

theorem finSum_eq_zero_iff {n : Nat} {f : Fin n → F} (h : ∀ i, fzero ≼ f i) :
    finSum f = fzero ↔ ∀ i, f i = fzero := by
  constructor
  · intro hsum i
    induction n with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      rw [finSum_succ] at hsum
      have hrest_nn : fzero ≼ finSum (fun j => f j.succ) := finSum_nonneg (fun j => h j.succ)
      have h0_le : f 0 ≼ fzero := by
        have hle := fadd_le_add_left hrest_nn (f 0)
        rw [fadd_zero, hsum] at hle
        exact hle
      have h0_eq : f 0 = fzero := fle_antisymm h0_le (h 0)
      rw [h0_eq, fzero_add] at hsum
      cases i using Fin.cases with
      | zero => exact h0_eq
      | succ i' => exact ih (fun j => h j.succ) hsum i'
  · intro hall
    rw [finSum_congr hall, finSum_zero]

theorem finSum_partition {m q : Nat} (ξ : Fin m → Fin q) (f : Fin m → F) :
    finSum f = finSum (fun p : Fin q => finSum (fun i : Fin m => if ξ i = p then f i else fzero)) := by
  rw [finSum_comm]
  apply finSum_congr
  intro i
  have h : finSum (fun p : Fin q => if ξ i = p then f i else fzero) =
      finSum (fun p : Fin q => if p = ξ i then f i else fzero) := by
    apply finSum_congr
    intro p
    by_cases hp : p = ξ i
    · subst hp; simp
    · have hp' : ξ i ≠ p := Ne.symm hp
      simp [hp, hp']
  rw [h, finSum_single (ξ i) (f i)]

/-- Exact algebraic identity:
    `∑_p ∑_r (s p - s r)^2 = 2 * (q * ∑_p s p^2 - (∑_p s p)^2)`.
    This proves Cauchy-Schwarz / Turán's inequality in any ordered field with zero square roots. -/
theorem sum_sq_diff_identity {q : Nat} (s : Fin q → F) :
    finSum (fun p => finSum (fun r => (s p ⊟ s r) ⊠ (s p ⊟ s r))) =
    (ofNatF 2) ⊠ ((ofNatF q ⊠ finSum (fun p => s p ⊠ s p)) ⊟ (finSum s ⊠ finSum s)) := by
  have h_expand : ∀ p r : Fin q,
      (s p ⊟ s r) ⊠ (s p ⊟ s r) =
      ((s p ⊠ s p) ⊞ (s r ⊠ s r)) ⊟ ((s p ⊠ s r) ⊞ (s p ⊠ s r)) := by
    intro p r
    rw [fright_distrib_sub, fleft_distrib_sub, fleft_distrib_sub, fmul_comm (s r) (s p)]
    change ((s p ⊠ s p) ⊞ fneg (s p ⊠ s r)) ⊞ fneg ((s p ⊠ s r) ⊞ fneg (s r ⊠ s r)) =
           ((s p ⊠ s p) ⊞ (s r ⊠ s r)) ⊞ fneg ((s p ⊠ s r) ⊞ (s p ⊠ s r))
    rw [fneg_add, fneg_neg, fneg_add]
    calc ((s p ⊠ s p) ⊞ fneg (s p ⊠ s r)) ⊞ (fneg (s p ⊠ s r) ⊞ (s r ⊠ s r))
        = (s p ⊠ s p) ⊞ (fneg (s p ⊠ s r) ⊞ (fneg (s p ⊠ s r) ⊞ (s r ⊠ s r))) := fadd_assoc _ _ _
      _ = (s p ⊠ s p) ⊞ ((fneg (s p ⊠ s r) ⊞ fneg (s p ⊠ s r)) ⊞ (s r ⊠ s r)) := by
            congr 1; rw [← fadd_assoc]
      _ = (s p ⊠ s p) ⊞ ((s r ⊠ s r) ⊞ (fneg (s p ⊠ s r) ⊞ fneg (s p ⊠ s r))) := by
            rw [fadd_comm (fneg (s p ⊠ s r) ⊞ fneg (s p ⊠ s r))]
      _ = ((s p ⊠ s p) ⊞ (s r ⊠ s r)) ⊞ (fneg (s p ⊠ s r) ⊞ fneg (s p ⊠ s r)) := by rw [← fadd_assoc]
  have h1 : finSum (fun p => finSum (fun r => (s p ⊟ s r) ⊠ (s p ⊟ s r))) =
      finSum (fun p => finSum (fun r => (s p ⊠ s p) ⊞ (s r ⊠ s r))) ⊟
      finSum (fun p => finSum (fun r => (s p ⊠ s r) ⊞ (s p ⊠ s r))) := by
    rw [← finSum_sub]
    apply finSum_congr; intro p
    rw [← finSum_sub]
    apply finSum_congr; intro r
    exact h_expand p r
  have hA : finSum (fun p => finSum (fun r => (s p ⊠ s p) ⊞ (s r ⊠ s r))) =
      (ofNatF q ⊠ finSum (fun p => s p ⊠ s p)) ⊞ (ofNatF q ⊠ finSum (fun r => s r ⊠ s r)) := by
    have hinner : ∀ p, finSum (fun r => (s p ⊠ s p) ⊞ (s r ⊠ s r)) =
        (ofNatF q ⊠ (s p ⊠ s p)) ⊞ finSum (fun r => s r ⊠ s r) := by
      intro p
      rw [finSum_add, finSum_const]
    rw [finSum_congr hinner, finSum_add, finSum_mul_left, finSum_const]
  have hB : finSum (fun p => finSum (fun r => (s p ⊠ s r) ⊞ (s p ⊠ s r))) =
      (finSum s ⊠ finSum s) ⊞ (finSum s ⊠ finSum s) := by
    have hpair : finSum (fun p => finSum (fun r => s p ⊠ s r)) = finSum s ⊠ finSum s := by
      have hinner : ∀ p, finSum (fun r => s p ⊠ s r) = s p ⊠ finSum s :=
        fun p => finSum_mul_left (s p) s
      rw [finSum_congr hinner, finSum_mul_right]
    have hinner2 : ∀ p, finSum (fun r => (s p ⊠ s r) ⊞ (s p ⊠ s r)) =
        finSum (fun r => s p ⊠ s r) ⊞ finSum (fun r => s p ⊠ s r) :=
      fun p => finSum_add _ _
    rw [finSum_congr hinner2, finSum_add, hpair]
  have h2_eq : ofNatF (F := F) 2 = fone ⊞ fone := by
    rw [ofNatF_succ, ofNatF_one]
  rw [h1, hA, hB, h2_eq, fright_distrib, fone_mul]
  change ((ofNatF q ⊠ finSum (fun p => s p ⊠ s p)) ⊞ (ofNatF q ⊠ finSum (fun p => s p ⊠ s p))) ⊞
      fneg ((finSum s ⊠ finSum s) ⊞ (finSum s ⊠ finSum s)) =
      ((ofNatF q ⊠ finSum (fun p => s p ⊠ s p)) ⊞ fneg (finSum s ⊠ finSum s)) ⊞
      ((ofNatF q ⊠ finSum (fun p => s p ⊠ s p)) ⊞ fneg (finSum s ⊠ finSum s))
  rw [fneg_add]
  let A := ofNatF q ⊠ finSum (fun p => s p ⊠ s p)
  let B := fneg (finSum s ⊠ finSum s)
  calc (A ⊞ A) ⊞ (B ⊞ B)
      = A ⊞ (A ⊞ (B ⊞ B)) := fadd_assoc _ _ _
    _ = A ⊞ ((A ⊞ B) ⊞ B) := by rw [← fadd_assoc A B B]
    _ = A ⊞ ((B ⊞ A) ⊞ B) := by rw [fadd_comm A B]
    _ = A ⊞ (B ⊞ (A ⊞ B)) := by rw [fadd_assoc B A B]
    _ = (A ⊞ B) ⊞ (A ⊞ B) := by rw [← fadd_assoc]

/-- Algebraic Cauchy-Schwarz inequality: `(∑_p s p)^2 ≤ q * ∑_p s p^2`. -/
theorem cauchy_schwarz_fin {q : Nat} (s : Fin q → F) :
    finSum s ⊠ finSum s ≼ ofNatF q ⊠ finSum (fun p => s p ⊠ s p) := by
  have hnn : fzero ≼ finSum (fun p => finSum (fun r => (s p ⊟ s r) ⊠ (s p ⊟ s r))) :=
    finSum_nonneg (fun p => finSum_nonneg (fun r => fsq_nonneg _))
  rw [sum_sq_diff_identity s] at hnn
  have h2pos : fzero ≺ ofNatF (F := F) 2 := ofNatF_pos (by decide)
  have hdiff : fzero ≼ (ofNatF q ⊠ finSum (fun p => s p ⊠ s p)) ⊟ (finSum s ⊠ finSum s) := by
    apply fle_of_mul_le_mul_left h2pos
    rwa [fmul_zero]
  exact fsub_nonneg.mp hdiff

/-- Turán / off-diagonal quadratic bound:
    `∑_{p ≠ r} s_p s_r ≤ ((q - 1) / q) * (∑_p s_p)^2` for all `q ≥ 1`. -/
theorem off_diag_sum_le {q : Nat} (hq : 1 ≤ q) (s : Fin q → F) :
    finSum (fun p => finSum (fun r => if p = r then fzero else s p ⊠ s r)) ≼
    (ofNatF (q - 1) ⊘ ofNatF q) ⊠ (finSum s ⊠ finSum s) := by
  have hsplit : finSum (fun p => finSum (fun r => if p = r then fzero else s p ⊠ s r)) =
      (finSum s ⊠ finSum s) ⊟ finSum (fun p => s p ⊠ s p) := by
    have h1 : ∀ p, finSum (fun r => if p = r then fzero else s p ⊠ s r) ⊞ (s p ⊠ s p) =
        s p ⊠ finSum s := by
      intro p
      have hdiag : s p ⊠ s p = finSum (fun r => if r = p then s p ⊠ s r else fzero) := by
        have h := finSum_single p (s p ⊠ s p)
        rw [← h]
        apply finSum_congr
        intro r
        by_cases hr : r = p
        · subst hr; simp
        · simp [hr]
      rw [hdiag, ← finSum_add, ← finSum_mul_left]
      apply finSum_congr
      intro r
      by_cases hr : r = p
      · subst hr; simp [fzero_add]
      · have hr' : p ≠ r := Ne.symm hr
        simp [hr, hr', fadd_zero]
    have h2 : finSum (fun p => finSum (fun r => if p = r then fzero else s p ⊠ s r)) ⊞
        finSum (fun p => s p ⊠ s p) = finSum s ⊠ finSum s := by
      rw [← finSum_add, finSum_congr h1, finSum_mul_right]
    have h3 := congrArg (fun t => t ⊟ finSum (fun p => s p ⊠ s p)) h2
    rw [fadd_sub_cancel] at h3
    exact h3
  rw [hsplit]
  have hqpos : fzero ≺ ofNatF (F := F) q := ofNatF_pos hq
  -- Equivalently multiply both sides by ofNatF q > 0
  apply fle_of_mul_le_mul_left hqpos
  rw [fleft_distrib_sub]
  have hrhs : ofNatF q ⊠ ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (finSum s ⊠ finSum s)) =
      ofNatF (q - 1) ⊠ (finSum s ⊠ finSum s) := by
    rw [← fmul_assoc, fmul_comm (ofNatF q), fdiv_mul_cancel (fne_of_lt hqpos).symm]
  rw [hrhs]
  have hcs := cauchy_schwarz_fin s
  -- Need: q * S^2 - q * ∑ s_p^2 ≤ (q - 1) * S^2, i.e., S^2 ≤ q * ∑ s_p^2
  have hsub : fzero ≼ (ofNatF (q - 1) ⊠ (finSum s ⊠ finSum s)) ⊟
      ((ofNatF q ⊠ (finSum s ⊠ finSum s)) ⊟ (ofNatF q ⊠ finSum (fun p => s p ⊠ s p))) := by
    have hq_eq : ofNatF (F := F) q = ofNatF (q - 1) ⊞ fone := (ofNatF_sub_one hq).symm
    let S2 := finSum s ⊠ finSum s
    let Q := ofNatF q ⊠ finSum (fun p => s p ⊠ s p)
    have hid : (ofNatF (q - 1) ⊠ S2) ⊟ ((ofNatF q ⊠ S2) ⊟ Q) = Q ⊟ S2 := by
      rw [hq_eq, fright_distrib, fone_mul]
      change (ofNatF (q - 1) ⊠ S2) ⊞ fneg (((ofNatF (q - 1) ⊠ S2) ⊞ S2) ⊞ fneg Q) =
             Q ⊞ fneg S2
      rw [fneg_add, fneg_add, fneg_neg]
      calc (ofNatF (q - 1) ⊠ S2) ⊞ ((fneg (ofNatF (q - 1) ⊠ S2) ⊞ fneg S2) ⊞ Q)
          = (ofNatF (q - 1) ⊠ S2) ⊞ (fneg (ofNatF (q - 1) ⊠ S2) ⊞ (fneg S2 ⊞ Q)) := by
              rw [fadd_assoc]
        _ = ((ofNatF (q - 1) ⊠ S2) ⊞ fneg (ofNatF (q - 1) ⊠ S2)) ⊞ (fneg S2 ⊞ Q) := by
              rw [← fadd_assoc]
        _ = fzero ⊞ (fneg S2 ⊞ Q) := by rw [fadd_right_neg]
        _ = fneg S2 ⊞ Q := fzero_add _
        _ = Q ⊞ fneg S2 := fadd_comm _ _
    rw [hid]
    exact fsub_nonneg.mpr hcs
  exact fsub_nonneg.mp hsub

/-! ## Section 3: Simplex, Quadratic Stochastic Operators, and ξ-QSOs -/

/-- A point `x : Fin (m + 1) → F` lies in the standard simplex `S^m`.
    Index `0` represents the empty-body state, and indices `1, ..., m` represent `E`. -/
def InSimplex {m : Nat} (x : Fin (m + 1) → F) : Prop :=
  (∀ i : Fin (m + 1), fzero ≼ x i) ∧ finSum x = fone

/-- The empty-body vertex `e₀ = (1, 0, ..., 0) ∈ S^m`. -/
def e0 {m : Nat} : Fin (m + 1) → F :=
  fun i => if i = (0 : Fin (m + 1)) then fone else fzero

theorem e0_mem_simplex {m : Nat} : InSimplex (e0 (F := F) (m := m)) := by
  constructor
  · intro i
    by_cases h : i = 0
    · simp [e0, h, fzero_le_one]
    · simp [e0, h, fle_refl]
  · exact finSum_single (0 : Fin (m + 1)) fone

/-- The non-empty population mass `S(x) = ∑_{k=1}^m x_k`. -/
def nonEmptyMass {m : Nat} (x : Fin (m + 1) → F) : F :=
  finSum (fun k : Fin m => x k.succ)

theorem nonEmptyMass_eq_one_sub {m : Nat} {x : Fin (m + 1) → F} (hx : InSimplex x) :
    nonEmptyMass x = fone ⊟ x 0 := by
  have hsum := hx.2
  rw [finSum_succ] at hsum
  have h := congrArg (fun t => t ⊟ x 0) hsum
  rw [fadd_comm (x 0), fadd_sub_cancel] at h
  exact h

theorem nonEmptyMass_nonneg {m : Nat} {x : Fin (m + 1) → F} (hx : InSimplex x) :
    fzero ≼ nonEmptyMass x :=
  finSum_nonneg (fun k => hx.1 k.succ)

theorem nonEmptyMass_le_one {m : Nat} {x : Fin (m + 1) → F} (hx : InSimplex x) :
    nonEmptyMass x ≼ fone := by
  rw [nonEmptyMass_eq_one_sub hx]
  have h := fadd_le_add_left (fneg_le_neg (hx.1 0)) fone
  rw [fneg_zero, fadd_zero] at h
  exact h

theorem eq_e0_of_nonEmptyMass_zero {m : Nat} {x : Fin (m + 1) → F}
    (hx : InSimplex x) (hS : nonEmptyMass x = fzero) : x = e0 := by
  have hall : ∀ k : Fin m, x k.succ = fzero :=
    (finSum_eq_zero_iff (fun k => hx.1 k.succ)).mp hS
  have hx0 : x 0 = fone := by
    have h := hx.2
    rw [finSum_succ] at h
    change x 0 ⊞ nonEmptyMass x = fone at h
    rw [hS, fadd_zero] at h
    exact h
  funext i
  cases i using Fin.cases with
  | zero => simp [e0, hx0]
  | succ k =>
    have hne : k.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero k
    simp [e0, hne, hall k]

/-- Exact `ℓ¹` distance from `x ∈ S^m` to `e₀ = (1, 0, ..., 0)`:
    `|x₀ - 1| + ∑_{k=1}^m |x_k| = (1 - x₀) + ∑_{k=1}^m x_k = 2 S(x)`. -/
def l1DistToE0 {m : Nat} (x : Fin (m + 1) → F) : F :=
  (fone ⊟ x 0) ⊞ nonEmptyMass x

theorem l1DistToE0_eq_two_mul {m : Nat} {x : Fin (m + 1) → F} (hx : InSimplex x) :
    l1DistToE0 x = ofNatF 2 ⊠ nonEmptyMass x := by
  unfold l1DistToE0
  rw [← nonEmptyMass_eq_one_sub hx, ofNatF_succ, ofNatF_one, fright_distrib, fone_mul]

/-- A Quadratic Stochastic Operator on `S^m` (indexed by `E₀ = {0, 1, ..., m}`). -/
structure QSO (F : Type) [ArchimedeanOrderedField F] (m : Nat) where
  P : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F
  nonneg : ∀ i j k, fzero ≼ P i j k
  symm : ∀ i j k, P i j k = P j i k
  stochastic : ∀ i j, finSum (fun k => P i j k) = fone

def QSO.apply {m : Nat} (V : QSO F m) (x : Fin (m + 1) → F) : Fin (m + 1) → F :=
  fun k => finSum (fun i => finSum (fun j => (V.P i j k ⊠ x i) ⊠ x j))

def QSO.iter {m : Nat} (V : QSO F m) : Nat → (Fin (m + 1) → F) → (Fin (m + 1) → F)
  | 0, x => x
  | n + 1, x => V.apply (V.iter n x)

theorem QSO.apply_mem_simplex {m : Nat} (V : QSO F m) {x : Fin (m + 1) → F}
    (hx : InSimplex x) : InSimplex (V.apply x) := by
  constructor
  · intro k
    exact finSum_nonneg (fun i => finSum_nonneg (fun j =>
      fmul_nonneg (fmul_nonneg (V.nonneg i j k) (hx.1 i)) (hx.1 j)))
  · unfold QSO.apply
    rw [finSum_comm]
    have h1 : ∀ i, finSum (fun k => finSum (fun j => (V.P i j k ⊠ x i) ⊠ x j)) =
        x i ⊠ finSum x := by
      intro i
      rw [finSum_comm]
      have h2 : ∀ j, finSum (fun k => (V.P i j k ⊠ x i) ⊠ x j) = x i ⊠ x j := by
        intro j
        rw [finSum_mul_right, finSum_mul_right, V.stochastic i j, fone_mul]
      rw [finSum_congr h2, finSum_mul_left]
    rw [finSum_congr h1, finSum_mul_right, hx.2, fmul_one]

theorem QSO.iter_mem_simplex {m : Nat} (V : QSO F m) (n : Nat) {x : Fin (m + 1) → F}
    (hx : InSimplex x) : InSimplex (V.iter n x) := by
  induction n with
  | zero => exact hx
  | succ k ih => exact V.apply_mem_simplex ih

/-- Predicate characterizing when two indices `i, j ∈ E₀ = {0, 1, ..., m}` belong to
    the same class `E_p ∪ {0}` under the partition `ξ : Fin m → Fin q`. -/
def SameClassOrZero {m q : Nat} (ξ : Fin m → Fin q) (i j : Fin (m + 1)) : Prop :=
  match i, j with
  | ⟨0, _⟩, _ => True
  | _, ⟨0, _⟩ => True
  | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ => ξ ⟨i', Nat.lt_of_succ_lt_succ hi⟩ = ξ ⟨j', Nat.lt_of_succ_lt_succ hj⟩

/-- A `ξ`-QSO associated with a partition `ξ = {E₁, ..., E_q}` of `E = {1, ..., m}`
    (the exact `q`-class generalization of eq. (12) in Section 7 of arXiv:0902.4207):
    `P_{ij,k} = 0` for all `k ∈ E` whenever `i, j ∈ E_p ∪ {0}` for some `p`. -/
def IsXiQSO {m q : Nat} (V : QSO F m) (ξ : Fin m → Fin q) : Prop :=
  ∀ i j : Fin (m + 1), SameClassOrZero ξ i j → ∀ k : Fin m, V.P i j k.succ = fzero

/-! ## Section 4: Main Theorems Resolving Problem 10 -/

/-- **Theorem 1 (Exact One-Step Quadratic Contraction)**:
    For any `q ≥ 1`, any partition `ξ : Fin m → Fin q`, any `ξ`-QSO `V`, and any `x ∈ S^m`:
    `S(V(x)) ≤ ((q - 1) / q) * S(x)²`. -/
theorem xiQSO_one_step_contraction {m q : Nat} (hq : 1 ≤ q)
    (ξ : Fin m → Fin q) (V : QSO F m) (hV : IsXiQSO V ξ)
    {x : Fin (m + 1) → F} (hx : InSimplex x) :
    nonEmptyMass (V.apply x) ≼
    (ofNatF (q - 1) ⊘ ofNatF q) ⊠ (nonEmptyMass x ⊠ nonEmptyMass x) := by
  -- Step 1: Swap sums to write S(V(x)) = ∑_{i,j} (∑_{k=1}^m P_{ij,k}) x_i x_j
  have hS_eq : nonEmptyMass (V.apply x) =
      finSum (fun i : Fin m => finSum (fun j : Fin m =>
        (finSum (fun k : Fin m => V.P i.succ j.succ k.succ) ⊠ x i.succ) ⊠ x j.succ)) := by
    unfold nonEmptyMass QSO.apply
    rw [finSum_comm]
    rw [finSum_succ]
    have h0i : finSum (fun k : Fin m => finSum (fun j : Fin (m + 1) =>
        (V.P 0 j k.succ ⊠ x 0) ⊠ x j)) = fzero := by
      rw [← finSum_zero (n := m)]
      apply finSum_congr; intro k
      rw [← finSum_zero (n := m + 1)]
      apply finSum_congr; intro j
      have hz : V.P 0 j k.succ = fzero := hV 0 j trivial k
      rw [hz, fzero_mul, fzero_mul]
    rw [h0i, fzero_add]
    apply finSum_congr; intro i
    rw [finSum_comm]
    rw [finSum_succ]
    have hj0 : finSum (fun k : Fin m => (V.P i.succ 0 k.succ ⊠ x i.succ) ⊠ x 0) = fzero := by
      rw [← finSum_zero (n := m)]
      apply finSum_congr; intro k
      have hz : V.P i.succ 0 k.succ = fzero := hV i.succ 0 trivial k
      rw [hz, fzero_mul, fzero_mul]
    rw [hj0, fzero_add]
    apply finSum_congr; intro j
    rw [finSum_mul_right, finSum_mul_right]
  -- Step 2: Bound ∑_{k=1}^m P_{ij,k} ≤ (if ξ i = ξ j then 0 else 1)
  have hcoeff_le : ∀ i j : Fin m,
      (finSum (fun k : Fin m => V.P i.succ j.succ k.succ) ⊠ x i.succ) ⊠ x j.succ ≼
      (if ξ i = ξ j then fzero else x i.succ ⊠ x j.succ) := by
    intro i j
    by_cases hsame : ξ i = ξ j
    · simp only [hsame, ite_true]
      have hz : finSum (fun k : Fin m => V.P i.succ j.succ k.succ) = fzero := by
        rw [← finSum_zero (n := m)]
        apply finSum_congr; intro k
        exact hV i.succ j.succ hsame k
      rw [hz, fzero_mul, fzero_mul]
      exact fle_refl fzero
    · simp only [hsame, ite_false]
      have hsum_le : finSum (fun k : Fin m => V.P i.succ j.succ k.succ) ≼ fone := by
        have hst := V.stochastic i.succ j.succ
        rw [finSum_succ] at hst
        have hle := fadd_le_add_right (V.nonneg i.succ j.succ 0)
          (finSum (fun k : Fin m => V.P i.succ j.succ k.succ))
        rw [fzero_add, hst] at hle
        exact hle
      have h1 := fmul_le_mul_of_nonneg_right hsum_le (hx.1 i.succ)
      rw [fone_mul] at h1
      exact fmul_le_mul_of_nonneg_right h1 (hx.1 j.succ)
  -- Step 3: Group by partition classes s_p = ∑_{i ∈ E_p} x_i
  let s : Fin q → F := fun p => finSum (fun i : Fin m => if ξ i = p then x i.succ else fzero)
  have hs_sum : finSum s = nonEmptyMass x := (finSum_partition ξ (fun i : Fin m => x i.succ)).symm
  have hgroup : finSum (fun i : Fin m => finSum (fun j : Fin m =>
      if ξ i = ξ j then fzero else x i.succ ⊠ x j.succ)) =
      finSum (fun p : Fin q => finSum (fun r : Fin q => if p = r then fzero else s p ⊠ s r)) := by
    rw [finSum_partition ξ]
    apply finSum_congr; intro p
    have hinner : ∀ i : Fin m,
        (if ξ i = p then finSum (fun j : Fin m => if ξ i = ξ j then fzero else x i.succ ⊠ x j.succ) else fzero) =
        finSum (fun r : Fin q => if p = r then fzero else (if ξ i = p then x i.succ else fzero) ⊠ s r) := by
      intro i
      by_cases hip : ξ i = p
      · simp only [hip, ite_true]
        rw [finSum_partition ξ]
        apply finSum_congr; intro r
        by_cases hpr : p = r
        · subst hpr
          simp only [ite_true]
          calc finSum (fun j : Fin m => if ξ j = p then (if p = ξ j then fzero else x i.succ ⊠ x j.succ) else fzero)
              = finSum (fun _ : Fin m => (fzero : F)) := by
                apply finSum_congr; intro j
                by_cases hjp : ξ j = p
                · simp [hjp]
                · simp [hjp]
            _ = fzero := finSum_zero
        · simp only [hpr, ite_false]
          change finSum (fun j : Fin m => if ξ j = r then (if p = ξ j then fzero else x i.succ ⊠ x j.succ) else fzero) =
                 x i.succ ⊠ finSum (fun j : Fin m => if ξ j = r then x j.succ else fzero)
          rw [← finSum_mul_left]
          apply finSum_congr; intro j
          by_cases hjr : ξ j = r
          · simp [hjr, hpr]
          · simp [hjr, fmul_zero]
      · simp only [hip, ite_false]
        symm
        calc finSum (fun r : Fin q => if p = r then fzero else fzero ⊠ s r)
            = finSum (fun _ : Fin q => (fzero : F)) := by
              apply finSum_congr; intro r
              by_cases hpr : p = r
              · simp [hpr]
              · simp [hpr, fzero_mul]
          _ = fzero := finSum_zero
    rw [finSum_congr hinner, finSum_comm]
    apply finSum_congr; intro r
    by_cases hpr : p = r
    · simp [hpr, finSum_zero]
    · simp only [hpr, ite_false]
      rw [finSum_mul_right]
  -- Step 4: Combine with Turán's inequality `off_diag_sum_le`
  rw [hS_eq]
  have hle1 : finSum (fun i : Fin m => finSum (fun j : Fin m =>
      (finSum (fun k : Fin m => V.P i.succ j.succ k.succ) ⊠ x i.succ) ⊠ x j.succ)) ≼
      finSum (fun i : Fin m => finSum (fun j : Fin m =>
        if ξ i = ξ j then fzero else x i.succ ⊠ x j.succ)) :=
    finSum_le_finSum (fun i => finSum_le_finSum (fun j => hcoeff_le i j))
  rw [hgroup] at hle1
  have hle2 := off_diag_sum_le hq s
  rw [hs_sum] at hle2
  exact fle_trans hle1 hle2

/-- **Theorem 2 (Doubly-Exponential Decay Bound)**:
    For every `n : Nat` and `x ∈ S^m`:
    `S(V^n(x)) ≤ ((q - 1) / q)^(2^n - 1) * S(x)^(2^n)`. -/
theorem xiQSO_doubly_exponential_bound {m q : Nat} (hq : 1 ≤ q)
    (ξ : Fin m → Fin q) (V : QSO F m) (hV : IsXiQSO V ξ)
    {x : Fin (m + 1) → F} (hx : InSimplex x) (n : Nat) :
    nonEmptyMass (V.iter n x) ≼
    fpow (ofNatF (q - 1) ⊘ ofNatF q) (2 ^ n - 1) ⊠ fpow (nonEmptyMass x) (2 ^ n) := by
  let c := ofNatF (F := F) (q - 1) ⊘ ofNatF q
  have hc0 : fzero ≼ c := fdiv_nonneg (ofNatF_nonneg (q - 1)) (ofNatF_pos hq)
  have hS0 : fzero ≼ nonEmptyMass x := nonEmptyMass_nonneg hx
  induction n with
  | zero =>
    simp only [QSO.iter, Nat.pow_zero, Nat.sub_self, fpow_zero, fone_mul, fpow_one]
    exact fle_refl _
  | succ k ih =>
    have hstep := xiQSO_one_step_contraction hq ξ V hV (V.iter_mem_simplex k hx)
    have hSk0 : fzero ≼ nonEmptyMass (V.iter k x) := nonEmptyMass_nonneg (V.iter_mem_simplex k hx)
    have hsq : nonEmptyMass (V.iter k x) ⊠ nonEmptyMass (V.iter k x) ≼
        (fpow c (2 ^ k - 1) ⊠ fpow (nonEmptyMass x) (2 ^ k)) ⊠
        (fpow c (2 ^ k - 1) ⊠ fpow (nonEmptyMass x) (2 ^ k)) :=
      fmul_le_mul ih ih hSk0 (fmul_nonneg (fpow_nonneg hc0 _) (fpow_nonneg hS0 _))
    have hmul := fmul_le_mul_of_nonneg_left hsq hc0
    have hcomb := fle_trans hstep hmul
    -- Simplify RHS algebraically: c * (c^(2^k-1) * S^(2^k))^2 = c^(2^(k+1)-1) * S^(2^(k+1))
    have hexp1 : 1 + ((2 ^ k - 1) + (2 ^ k - 1)) = 2 ^ (k + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]
      omega
    have hexp2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    have hrhs : c ⊠ ((fpow c (2 ^ k - 1) ⊠ fpow (nonEmptyMass x) (2 ^ k)) ⊠
        (fpow c (2 ^ k - 1) ⊠ fpow (nonEmptyMass x) (2 ^ k))) =
        fpow c (2 ^ (k + 1) - 1) ⊠ fpow (nonEmptyMass x) (2 ^ (k + 1)) := by
      let A := fpow c (2 ^ k - 1)
      let B := fpow (nonEmptyMass x) (2 ^ k)
      calc c ⊠ ((A ⊠ B) ⊠ (A ⊠ B))
          = c ⊠ ((A ⊠ A) ⊠ (B ⊠ B)) := by
              congr 1
              rw [fmul_assoc, ← fmul_assoc B A B, fmul_comm B A, fmul_assoc A B B, ← fmul_assoc]
        _ = (c ⊠ (A ⊠ A)) ⊠ (B ⊠ B) := by rw [← fmul_assoc]
        _ = (fpow c 1 ⊠ fpow c ((2 ^ k - 1) + (2 ^ k - 1))) ⊠ fpow (nonEmptyMass x) (2 ^ k + 2 ^ k) := by
              rw [fpow_one, fpow_add, fpow_add]
        _ = fpow c (1 + ((2 ^ k - 1) + (2 ^ k - 1))) ⊠ fpow (nonEmptyMass x) (2 ^ k + 2 ^ k) := by
              rw [← fpow_add]
        _ = fpow c (2 ^ (k + 1) - 1) ⊠ fpow (nonEmptyMass x) (2 ^ (k + 1)) := by
              rw [hexp1, hexp2]
    rw [hrhs] at hcomb
    exact hcomb

theorem nat_le_two_pow_sub_one (n : Nat) : n ≤ 2 ^ n - 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.pow_succ]
    omega

/-- **Theorem 3 (Exponential `ℓ¹` Convergence Bound)**:
    For every `n : Nat` and `x ∈ S^m`:
    `‖V^n(x) - e₀‖₁ ≤ 2 * ((q - 1) / q)^n`. -/
theorem xiQSO_exponential_l1_bound {m q : Nat} (hq : 1 ≤ q)
    (ξ : Fin m → Fin q) (V : QSO F m) (hV : IsXiQSO V ξ)
    {x : Fin (m + 1) → F} (hx : InSimplex x) (n : Nat) :
    l1DistToE0 (V.iter n x) ≼ ofNatF 2 ⊠ fpow (ofNatF (q - 1) ⊘ ofNatF q) n := by
  let c := ofNatF (F := F) (q - 1) ⊘ ofNatF q
  have hc0 : fzero ≼ c := fdiv_nonneg (ofNatF_nonneg (q - 1)) (ofNatF_pos hq)
  have hc1 : c ≼ fone := by
    rw [fdiv_le_iff (ofNatF_pos hq), fone_mul]
    rw [← ofNatF_sub_one hq]
    have h := fadd_le_add_left fzero_le_one (ofNatF (F := F) (q - 1))
    rwa [fadd_zero] at h
  have h1 := xiQSO_doubly_exponential_bound hq ξ V hV hx n
  have hS1 : fpow (nonEmptyMass x) (2 ^ n) ≼ fone :=
    fpow_le_one (nonEmptyMass_nonneg hx) (nonEmptyMass_le_one hx) (2 ^ n)
  have h2 : fpow c (2 ^ n - 1) ⊠ fpow (nonEmptyMass x) (2 ^ n) ≼ fpow c (2 ^ n - 1) := by
    have h := fmul_le_mul_of_nonneg_left hS1 (fpow_nonneg hc0 (2 ^ n - 1))
    rwa [fmul_one] at h
  have h3 : fpow c (2 ^ n - 1) ≼ fpow c n :=
    fpow_le_fpow_of_le_one hc0 hc1 (nat_le_two_pow_sub_one n)
  have hSbound : nonEmptyMass (V.iter n x) ≼ fpow c n := fle_trans h1 (fle_trans h2 h3)
  rw [l1DistToE0_eq_two_mul (V.iter_mem_simplex n hx)]
  exact fmul_le_mul_of_nonneg_left hSbound (ofNatF_nonneg 2)

/-- **Theorem 4 (Unique Fixed Point)**:
    `e₀ = (1, 0, ..., 0)` is the unique fixed point of any `ξ`-QSO in `S^m`. -/
theorem xiQSO_unique_fixed_point {m q : Nat} (hq : 1 ≤ q)
    (ξ : Fin m → Fin q) (V : QSO F m) (hV : IsXiQSO V ξ) :
    V.apply e0 = e0 ∧ ∀ x : Fin (m + 1) → F, InSimplex x → V.apply x = x → x = e0 := by
  have he0_mass : nonEmptyMass (e0 (F := F) (m := m)) = fzero := by
    unfold nonEmptyMass
    rw [← finSum_zero (n := m)]
    apply finSum_congr; intro k
    have hne : k.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero k
    simp [e0, hne]
  constructor
  · have hstep := xiQSO_one_step_contraction hq ξ V hV (e0_mem_simplex (m := m))
    rw [he0_mass, fmul_zero, fmul_zero] at hstep
    have hzero : nonEmptyMass (V.apply e0) = fzero :=
      fle_antisymm hstep (nonEmptyMass_nonneg (V.apply_mem_simplex e0_mem_simplex))
    exact eq_e0_of_nonEmptyMass_zero (V.apply_mem_simplex e0_mem_simplex) hzero
  · intro x hx hfix
    have hstep := xiQSO_one_step_contraction hq ξ V hV hx
    rw [hfix] at hstep
    have hS0 : fzero ≼ nonEmptyMass x := nonEmptyMass_nonneg hx
    have hS1 : nonEmptyMass x ≼ fone := nonEmptyMass_le_one hx
    have hsq : nonEmptyMass x ⊠ nonEmptyMass x ≼ nonEmptyMass x := by
      have h := fmul_le_mul_of_nonneg_left hS1 hS0
      rwa [fmul_one] at h
    have hc0 : fzero ≼ ofNatF (F := F) (q - 1) ⊘ ofNatF q :=
      fdiv_nonneg (ofNatF_nonneg (q - 1)) (ofNatF_pos hq)
    have hle : nonEmptyMass x ≼ (ofNatF (q - 1) ⊘ ofNatF q) ⊠ nonEmptyMass x :=
      fle_trans hstep (fmul_le_mul_of_nonneg_left hsq hc0)
    -- Multiply by ofNatF q > 0: q * S(x) ≤ (q - 1) * S(x) ⇒ S(x) ≤ 0
    have hqpos : fzero ≺ ofNatF (F := F) q := ofNatF_pos hq
    have hmul := fmul_le_mul_of_nonneg_left hle (fle_of_lt hqpos)
    rw [← fmul_assoc, fmul_comm (ofNatF q) (ofNatF (q - 1) ⊘ ofNatF q),
        fdiv_mul_cancel (fne_of_lt hqpos).symm] at hmul
    rw [← ofNatF_sub_one hq, fright_distrib, fone_mul] at hmul
    have hle0 : nonEmptyMass x ≼ fzero := by
      have h := fadd_le_add_left hmul (fneg (ofNatF (q - 1) ⊠ nonEmptyMass x))
      rw [← fadd_assoc, fadd_left_neg, fzero_add] at h
      exact h
    exact eq_e0_of_nonEmptyMass_zero hx (fle_antisymm hle0 hS0)

/-- **Theorem 5 (Global Convergence to `e₀`)**:
    For every `x ∈ S^m` and every `ε > 0`, `‖V^n(x) - e₀‖₁ < ε` for all sufficiently large `n`. -/
theorem xiQSO_converges_to_e0 {m q : Nat} (hq : 1 ≤ q)
    (ξ : Fin m → Fin q) (V : QSO F m) (hV : IsXiQSO V ξ)
    {x : Fin (m + 1) → F} (hx : InSimplex x) :
    ∀ ε : F, fzero ≺ ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → l1DistToE0 (V.iter n x) ≺ ε := by
  intro ε hε
  let c := ofNatF (F := F) (q - 1) ⊘ ofNatF q
  have hqpos : fzero ≺ ofNatF (F := F) q := ofNatF_pos hq
  have hc0 : fzero ≼ c := fdiv_nonneg (ofNatF_nonneg (q - 1)) hqpos
  have hc1 : c ≺ fone := by
    rw [fdiv_lt_iff hqpos, fone_mul, ← ofNatF_sub_one hq]
    have h := fadd_le_add_left fzero_le_one (ofNatF (F := F) (q - 1))
    rw [fadd_zero] at h
    refine flt_of_le_of_ne h ?_
    intro heq
    have h1 := congrArg (fun t => fneg (ofNatF (q - 1)) ⊞ t) heq
    rw [fadd_left_neg, ← fadd_assoc, fadd_left_neg, fzero_add] at h1
    exact ArchimedeanOrderedField.zero_ne_one h1
  have h2pos : fzero ≺ ofNatF (F := F) 2 := ofNatF_pos (by decide)
  have hε2 : fzero ≺ ε ⊘ ofNatF 2 := fmul_pos hε (finv_pos h2pos)
  obtain ⟨N, hN⟩ := geom_tendsto_zero hc0 hc1 (ε ⊘ ofNatF 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  have hbound := xiQSO_exponential_l1_bound hq ξ V hV hx n
  have hcn := hN n hn
  have h2cn : ofNatF 2 ⊠ fpow c n ≺ ε := by
    have hle := fmul_le_mul_of_nonneg_left (fle_of_lt hcn) (fle_of_lt h2pos)
    rw [fmul_comm (ofNatF 2) (ε ⊘ ofNatF 2), fdiv_mul_cancel (fne_of_lt h2pos).symm] at hle
    refine flt_of_le_of_ne hle ?_
    intro heq
    have h1 := congrArg (fun t => t ⊘ ofNatF 2) heq
    rw [fmul_comm (ofNatF 2), fmul_div_cancel (fne_of_lt h2pos).symm] at h1
    exact fne_of_lt hcn h1
  exact flt_of_le_of_lt hbound h2cn

/-- **Corollary (`q = 1` One-Step Extinction)**:
    When `q = 1`, every trajectory hits `e₀` in a single step: `V^n(x) = e₀` for all `n ≥ 1`. -/
theorem xiQSO_q1_one_step_extinction {m : Nat}
    (ξ : Fin m → Fin 1) (V : QSO F m) (hV : IsXiQSO V ξ)
    {x : Fin (m + 1) → F} (hx : InSimplex x) {n : Nat} (hn : 1 ≤ n) :
    V.iter n x = e0 := by
  have hbound := xiQSO_exponential_l1_bound (Nat.le_refl 1) ξ V hV hx n
  cases n with
  | zero => cases hn
  | succ k =>
    have h0 : ofNatF (F := F) (1 - 1) ⊘ ofNatF 1 = fzero := by
      simp [ofNatF_zero, fdiv, fzero_mul]
    rw [h0, fpow_succ, fmul_zero, fmul_zero, l1DistToE0_eq_two_mul (V.iter_mem_simplex (k + 1) hx)] at hbound
    have h2pos : fzero ≺ ofNatF (F := F) 2 := ofNatF_pos (by decide)
    have hle0 : nonEmptyMass (V.iter (k + 1) x) ≼ fzero := by
      apply fle_of_mul_le_mul_left h2pos
      rwa [fmul_zero]
    have hS0 := fle_antisymm hle0 (nonEmptyMass_nonneg (V.iter_mem_simplex (k + 1) hx))
    exact eq_e0_of_nonEmptyMass_zero (V.iter_mem_simplex (k + 1) hx) hS0

/-! ## Section 5: Exact Sharpness for Every `q ≥ 1` and Surjective Partition `ξ` -/

/-- **Theorem 6 (Exact Sharpness)**:
    For every `q ≥ 1`, every `m : Nat`, and every partition `ξ : Fin m → Fin q`
    whose `q` classes are nonempty (witnessed by `rep : Fin q → Fin m` with `ξ (rep p) = p`),
    there exists a `ξ`-QSO `V` and an initial state `x₀ ∈ S^m` such that for EVERY `n : Nat`,
    `S(V^n(x₀)) = ((q - 1) / q)^(2^n - 1)` with exact equality. -/
theorem xiQSO_sharpness {m q : Nat} (hq : 1 ≤ q)
    (ξ : Fin m → Fin q) (rep : Fin q → Fin m) (hrep : ∀ p : Fin q, ξ (rep p) = p) :
    ∃ (V : QSO F m) (x0 : Fin (m + 1) → F),
      IsXiQSO V ξ ∧ InSimplex x0 ∧
      ∀ n : Nat, nonEmptyMass (V.iter n x0) = fpow (ofNatF (q - 1) ⊘ ofNatF q) (2 ^ n - 1) := by
  have hqpos : fzero ≺ ofNatF (F := F) q := ofNatF_pos hq
  have hqne : ofNatF (F := F) q ≠ fzero := (fne_of_lt hqpos).symm
  -- Helper: `isRep k` iff `rep (ξ k) = k`
  let isRep (k : Fin m) : Bool := decide (rep (ξ k) = k)
  have hisRep_true : ∀ p : Fin q, isRep (rep p) = true := by
    intro p; simp [isRep, hrep p]
  have hsum_isRep : ∀ c : F,
      finSum (fun k : Fin m => if isRep k then c else fzero) = ofNatF q ⊠ c := by
    intro c
    rw [finSum_partition ξ]
    have hinner : ∀ p : Fin q,
        finSum (fun k : Fin m => if ξ k = p then (if isRep k then c else fzero) else fzero) = c := by
      intro p
      have heq : finSum (fun k : Fin m => if ξ k = p then (if isRep k then c else fzero) else fzero) =
          finSum (fun k : Fin m => if k = rep p then c else fzero) := by
        apply finSum_congr; intro k
        by_cases hkp : k = rep p
        · subst hkp; simp [hrep p, hisRep_true p]
        · by_cases hξ : ξ k = p
          · have hfalse : isRep k = false := by
              simp only [isRep, hξ, decide_eq_false_iff_not]
              exact Ne.symm hkp
            simp [hkp, hξ, hfalse]
          · simp [hkp, hξ]
      rw [heq, finSum_single (rep p) c]
    rw [finSum_congr hinner, finSum_const]
  -- Define the witness QSO `V`
  let sameB (i j : Fin (m + 1)) : Bool :=
    Fin.cases true (fun i' => Fin.cases true (fun j' => decide (ξ i' = ξ j')) j) i
  let P_wit (i j k : Fin (m + 1)) : F :=
    if sameB i j then
      if k = 0 then fone else fzero
    else
      Fin.cases fzero (fun k' => if isRep k' then fone ⊘ ofNatF q else fzero) k
  have hP_nn : ∀ i j k, fzero ≼ P_wit i j k := by
    intro i j k
    dsimp only [P_wit]
    split
    · split
      · exact fzero_le_one
      · exact fle_refl fzero
    · cases k using Fin.cases with
      | zero => exact fle_refl fzero
      | succ k' =>
        simp only [Fin.cases_succ]
        split
        · exact fdiv_nonneg fzero_le_one hqpos
        · exact fle_refl fzero
  have hP_symm : ∀ i j k, P_wit i j k = P_wit j i k := by
    intro i j k
    have hsb : sameB i j = sameB j i := by
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ _ => rfl
      | succ i' =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [sameB, Fin.cases_succ]
          by_cases h : ξ i' = ξ j'
          · simp [h]
          · have h' : ξ j' ≠ ξ i' := Ne.symm h
            simp [h, h']
    dsimp only [P_wit]
    rw [hsb]
  have hP_stoch : ∀ i j, finSum (fun k => P_wit i j k) = fone := by
    intro i j
    dsimp only [P_wit]
    by_cases hsb : sameB i j = true
    · simp only [hsb, ite_true]
      exact finSum_single (0 : Fin (m + 1)) fone
    · rw [finSum_succ]
      simp only [hsb, ite_false, Bool.false_eq_true, Fin.cases_zero, Fin.cases_succ, fzero_add]
      have h := hsum_isRep (fone ⊘ ofNatF (F := F) q)
      rw [h, fmul_comm, fdiv_mul_cancel hqne]
  let V : QSO F m := ⟨P_wit, hP_nn, hP_symm, hP_stoch⟩
  have hV_xi : IsXiQSO V ξ := by
    intro i j hsame k
    have hsb : sameB i j = true := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          dsimp only [SameClassOrZero] at hsame
          simp only [sameB, Fin.cases_succ]
          exact decide_eq_true hsame
    have hne : k.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero k
    dsimp only [V, P_wit]
    rw [hsb]
    simp [hne]
  -- Define balanced state `bal t`: `x_0 = 1 - t`, `x_{rep p + 1} = t / q`, else `0`.
  let bal (t : F) : Fin (m + 1) → F :=
    Fin.cases (fone ⊟ t) (fun k' => if isRep k' then t ⊘ ofNatF q else fzero)
  have hbal_mass : ∀ t : F, nonEmptyMass (bal t) = t := by
    intro t
    unfold nonEmptyMass
    simp only [bal, Fin.cases_succ]
    rw [hsum_isRep (t ⊘ ofNatF q), fmul_comm, fdiv_mul_cancel hqne]
  have hbal_step : ∀ t : F, V.apply (bal t) = bal ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t)) := by
    intro t
    -- First compute off-diagonal sum of `bal t`
    have hoff : finSum (fun i : Fin m => finSum (fun j : Fin m =>
        if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ)) =
        (ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t) := by
      have h1 : ∀ i : Fin m, finSum (fun j : Fin m =>
          if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ) =
          if isRep i then (t ⊘ ofNatF q) ⊠ (ofNatF (q - 1) ⊠ (t ⊘ ofNatF q)) else fzero := by
        intro i
        by_cases hi : isRep i = true
        · simp only [hi, ite_true]
          have hinner : finSum (fun j : Fin m =>
              if ξ i = ξ j then fzero else (t ⊘ ofNatF q) ⊠ bal t j.succ) =
              (t ⊘ ofNatF q) ⊠ finSum (fun j : Fin m =>
                if ξ i = ξ j then fzero else if isRep j then t ⊘ ofNatF q else fzero) := by
            rw [← finSum_mul_left]
            apply finSum_congr; intro j
            by_cases hξ : ξ i = ξ j
            · simp [hξ, fmul_zero]
            · simp [hξ, bal]
          have hbal_i : bal t i.succ = t ⊘ ofNatF q := by simp [bal, hi]
          have hcongr : finSum (fun j : Fin m => if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ) =
              finSum (fun j : Fin m => if ξ i = ξ j then fzero else (t ⊘ ofNatF q) ⊠ bal t j.succ) := by
            apply finSum_congr; intro j; rw [hbal_i]
          rw [hcongr, hinner]
          congr 1
          -- Sum over j with ξ j ≠ ξ i of (if isRep j then t/q else 0) = (q - 1) * (t / q)
          have hadd : finSum (fun j : Fin m => if ξ i = ξ j then fzero else if isRep j then t ⊘ ofNatF q else fzero) ⊞
              (t ⊘ ofNatF q) = ofNatF q ⊠ (t ⊘ ofNatF q) := by
            rw [← hsum_isRep (t ⊘ ofNatF q)]
            have hsingle : t ⊘ ofNatF q = finSum (fun j : Fin m => if j = rep (ξ i) then t ⊘ ofNatF q else fzero) :=
              (finSum_single (rep (ξ i)) (t ⊘ ofNatF q)).symm
            calc finSum (fun j : Fin m => if ξ i = ξ j then fzero else if isRep j then t ⊘ ofNatF q else fzero) ⊞ (t ⊘ ofNatF q)
                = finSum (fun j : Fin m => if ξ i = ξ j then fzero else if isRep j then t ⊘ ofNatF q else fzero) ⊞
                  finSum (fun j : Fin m => if j = rep (ξ i) then t ⊘ ofNatF q else fzero) := by
                    exact congrArg (fun u => _ ⊞ u) hsingle
              _ = finSum (fun j : Fin m =>
                    (if ξ i = ξ j then fzero else if isRep j then t ⊘ ofNatF q else fzero) ⊞
                    (if j = rep (ξ i) then t ⊘ ofNatF q else fzero)) := (finSum_add _ _).symm
              _ = finSum (fun j : Fin m => if isRep j then t ⊘ ofNatF q else fzero) := by
                    apply finSum_congr; intro j
                    by_cases hj : j = rep (ξ i)
                    · subst hj; simp [hrep (ξ i), hisRep_true (ξ i), fzero_add]
                    · by_cases hξ : ξ i = ξ j
                      · have hfalse : isRep j = false := by
                          simp only [isRep, ← hξ, decide_eq_false_iff_not]
                          exact Ne.symm hj
                        have hj' : j ≠ rep (ξ j) := by rw [← hξ]; exact hj
                        simp [hξ, hfalse, hj', fzero_add]
                      · simp [hj, hξ, fadd_zero]
          have hqsplit : ofNatF (F := F) q ⊠ (t ⊘ ofNatF q) =
              (ofNatF (q - 1) ⊠ (t ⊘ ofNatF q)) ⊞ (t ⊘ ofNatF q) := by
            calc ofNatF (F := F) q ⊠ (t ⊘ ofNatF q)
                = (ofNatF (q - 1) ⊞ fone) ⊠ (t ⊘ ofNatF q) :=
                    congrArg (fun u => u ⊠ (t ⊘ ofNatF q)) (ofNatF_sub_one hq).symm
              _ = (ofNatF (q - 1) ⊠ (t ⊘ ofNatF q)) ⊞ (t ⊘ ofNatF q) := by
                    rw [fright_distrib, fone_mul]
          rw [hqsplit] at hadd
          exact fadd_right_cancel hadd
        · simp only [hi]
          calc finSum (fun j : Fin m => if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ)
              = finSum (fun _ : Fin m => (fzero : F)) := by
                apply finSum_congr; intro j
                by_cases hξ : ξ i = ξ j
                · simp [hξ]
                · simp [hξ, bal, hi, fzero_mul]
            _ = fzero := finSum_zero
      rw [finSum_congr h1, hsum_isRep]
      -- Simplify: q * ((t / q) * ((q - 1) * (t / q))) = ((q - 1) / q) * (t * t)
      calc ofNatF q ⊠ ((t ⊘ ofNatF q) ⊠ (ofNatF (q - 1) ⊠ (t ⊘ ofNatF q)))
          = (ofNatF q ⊠ (t ⊘ ofNatF q)) ⊠ (ofNatF (q - 1) ⊠ (t ⊘ ofNatF q)) := by rw [← fmul_assoc]
        _ = t ⊠ (ofNatF (q - 1) ⊠ (t ⊘ ofNatF q)) := by
              rw [fmul_comm (ofNatF q), fdiv_mul_cancel hqne]
        _ = ofNatF (q - 1) ⊠ (t ⊠ (t ⊠ finv (ofNatF q))) := by
              rw [← fmul_assoc, fmul_comm t (ofNatF (q - 1)), fmul_assoc]; rfl
        _ = (ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t) := by
              change ofNatF (q - 1) ⊠ (t ⊠ (t ⊠ finv (ofNatF q))) =
                     (ofNatF (q - 1) ⊠ finv (ofNatF q)) ⊠ (t ⊠ t)
              rw [← fmul_assoc t t, fmul_comm (t ⊠ t), ← fmul_assoc]
    -- Compute `V.apply (bal t) k.succ` for each `k : Fin m`
    have hsucc_eq : ∀ k : Fin m,
        V.apply (bal t) k.succ =
        bal ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t)) k.succ := by
      intro k
      unfold QSO.apply
      rw [finSum_succ]
      have h0i : finSum (fun j : Fin (m + 1) => (V.P 0 j k.succ ⊠ bal t 0) ⊠ bal t j) = fzero := by
        calc finSum (fun j : Fin (m + 1) => (V.P 0 j k.succ ⊠ bal t 0) ⊠ bal t j)
            = finSum (fun _ : Fin (m + 1) => (fzero : F)) := by
              apply finSum_congr; intro j
              rw [hV_xi 0 j trivial k, fzero_mul, fzero_mul]
          _ = fzero := finSum_zero
      rw [h0i, fzero_add]
      have hinner : ∀ i : Fin m,
          finSum (fun j : Fin (m + 1) => (V.P i.succ j k.succ ⊠ bal t i.succ) ⊠ bal t j) =
          finSum (fun j : Fin m =>
            (if isRep k then fone ⊘ ofNatF q else fzero) ⊠
            (if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ)) := by
        intro i
        rw [finSum_succ]
        have hj0 : (V.P i.succ 0 k.succ ⊠ bal t i.succ) ⊠ bal t 0 = fzero := by
          rw [hV_xi i.succ 0 trivial k, fzero_mul, fzero_mul]
        rw [hj0, fzero_add]
        apply finSum_congr; intro j
        by_cases hξ : ξ i = ξ j
        · simp only [hξ, ite_true, fmul_zero]
          rw [hV_xi i.succ j.succ hξ k, fzero_mul, fzero_mul]
        · simp only [hξ, ite_false]
          have hsb : sameB i.succ j.succ = false := by
            simp only [sameB, Fin.cases_succ]
            exact decide_eq_false hξ
          have hPk : V.P i.succ j.succ k.succ = if isRep k then fone ⊘ ofNatF q else fzero := by
            dsimp only [V, P_wit]
            rw [hsb]
            simp only [Fin.cases_succ, ite_false, Bool.false_eq_true]
          rw [hPk, fmul_assoc]
      rw [finSum_congr hinner]
      have hpull : finSum (fun i : Fin m => finSum (fun j : Fin m =>
          (if isRep k then fone ⊘ ofNatF q else fzero) ⊠
          (if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ))) =
          (if isRep k then fone ⊘ ofNatF q else fzero) ⊠
          finSum (fun i : Fin m => finSum (fun j : Fin m =>
            if ξ i = ξ j then fzero else bal t i.succ ⊠ bal t j.succ)) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro i
        rw [finSum_mul_left]
      rw [hpull, hoff]
      simp only [bal, Fin.cases_succ]
      by_cases hk : isRep k = true
      · simp only [hk, ite_true]
        change (fone ⊠ finv (ofNatF q)) ⊠ ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t)) =
               ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t)) ⊠ finv (ofNatF q)
        rw [fone_mul, fmul_comm]
      · simp only [hk, ite_false, Bool.false_eq_true, fzero_mul]
    -- Also `V.apply (bal t) 0` is determined by sum = 1
    have hbal_sum : finSum (bal t) = fone := by
      rw [finSum_succ]
      change (fone ⊟ t) ⊞ nonEmptyMass (bal t) = fone
      rw [hbal_mass, fsub_add_cancel]
    have hV_sum : finSum (V.apply (bal t)) = fone := by
      unfold QSO.apply
      rw [finSum_comm]
      have h1 : ∀ i, finSum (fun k => finSum (fun j => (V.P i j k ⊠ bal t i) ⊠ bal t j)) =
          bal t i ⊠ finSum (bal t) := by
        intro i
        rw [finSum_comm]
        have h2 : ∀ j, finSum (fun k => (V.P i j k ⊠ bal t i) ⊠ bal t j) = bal t i ⊠ bal t j := by
          intro j
          rw [finSum_mul_right, finSum_mul_right, V.stochastic i j, fone_mul]
        rw [finSum_congr h2, finSum_mul_left]
      rw [finSum_congr h1, finSum_mul_right, hbal_sum, fmul_one]
    have h0_eq : V.apply (bal t) 0 = bal ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t)) 0 := by
      rw [finSum_succ] at hV_sum
      have hrest : finSum (fun k : Fin m => V.apply (bal t) k.succ) =
          (ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t) := by
        rw [finSum_congr hsucc_eq]
        exact hbal_mass _
      rw [hrest] at hV_sum
      have hsub := congrArg (fun u => u ⊟ ((ofNatF (q - 1) ⊘ ofNatF q) ⊠ (t ⊠ t))) hV_sum
      rw [fadd_sub_cancel] at hsub
      exact hsub
    funext k
    cases k using Fin.cases with
    | zero => exact h0_eq
    | succ k' => exact hsucc_eq k'
  -- Initial state `x0 = bal 1 ∈ S^m`
  refine ⟨V, bal fone, hV_xi, ?_, ?_⟩
  · constructor
    · intro k
      cases k using Fin.cases with
      | zero => simp [bal, fsub_self, fle_refl]
      | succ k' =>
        simp only [bal, Fin.cases_succ]
        split
        · exact fdiv_nonneg fzero_le_one hqpos
        · exact fle_refl fzero
    · rw [finSum_succ]
      change (fone ⊟ fone) ⊞ nonEmptyMass (bal fone) = fone
      rw [fsub_self, fzero_add, hbal_mass]
  · intro n
    have hiter : V.iter n (bal fone) = bal (fpow (ofNatF (q - 1) ⊘ ofNatF q) (2 ^ n - 1)) := by
      induction n with
      | zero => simp [QSO.iter, fpow_zero]
      | succ k ih =>
        rw [QSO.iter, ih, hbal_step]
        congr 1
        let c := ofNatF (F := F) (q - 1) ⊘ ofNatF q
        have hexp : 1 + ((2 ^ k - 1) + (2 ^ k - 1)) = 2 ^ (k + 1) - 1 := by
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [Nat.pow_succ]; omega
        calc c ⊠ (fpow c (2 ^ k - 1) ⊠ fpow c (2 ^ k - 1))
            = fpow c 1 ⊠ fpow c ((2 ^ k - 1) + (2 ^ k - 1)) := by rw [fpow_one, fpow_add]
          _ = fpow c (1 + ((2 ^ k - 1) + (2 ^ k - 1))) := (fpow_add c _ _).symm
          _ = fpow c (2 ^ (k + 1) - 1) := by rw [hexp]
    rw [hiter, hbal_mass]

/-! ## Section 6: Necessity of the Empty-Body Interaction Condition -/

/-- **Theorem 7 (Sharp Boundary / Necessity of `P_{0j,k} = 0` for `k ≠ 0`)**:
    On `S¹` (`m = 1, q = 1, E₁ = {1}`), if we keep `P_{11,1} = 0` (the partition
    condition `P_{ij,k} = 0` for `i, j ∈ E₁, k ≠ 0`) and `P_{00,1} = 0`, but drop
    `P_{01,1} = 0`, then Theorem 5 FAILS:
    The QSO `V(x₀, x₁) = (x₀² + x₁², 2 x₀ x₁)` has two distinct fixed points
    `e₀ = (1, 0)` and `x* = (1/2, 1/2)`, and satisfies the exact closed form
    `1 - 2 (V^n x)₁ = (1 - 2 x₁)^(2^n)` for every `x ∈ S¹` and `n : Nat`. -/
theorem empty_body_interaction_necessary :
    ∃ (V : QSO F 1) (xstar : Fin 2 → F),
      V.P 1 1 1 = fzero ∧
      V.P 0 0 1 = fzero ∧
      InSimplex xstar ∧
      xstar ≠ e0 ∧
      V.apply e0 = e0 ∧
      V.apply xstar = xstar ∧
      ∀ (x : Fin 2 → F), InSimplex x → ∀ n : Nat,
        fone ⊟ (ofNatF 2 ⊠ V.iter n x 1) = fpow (fone ⊟ (ofNatF 2 ⊠ x 1)) (2 ^ n) := by
  let P_ce (i j k : Fin 2) : F :=
    if i = j then
      if k = 0 then fone else fzero
    else
      if k = 1 then fone else fzero
  have hP_nn : ∀ i j k, fzero ≼ P_ce i j k := by
    intro i j k; dsimp only [P_ce]; split <;> split <;> first | exact fzero_le_one | exact fle_refl fzero
  have hP_symm : ∀ i j k, P_ce i j k = P_ce j i k := by
    intro i j k; dsimp only [P_ce]
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  have hP_stoch : ∀ i j, finSum (fun k => P_ce i j k) = fone := by
    intro i j; dsimp only [P_ce]
    split
    · exact finSum_single (0 : Fin 2) fone
    · exact finSum_single (1 : Fin 2) fone
  let V : QSO F 1 := ⟨P_ce, hP_nn, hP_symm, hP_stoch⟩
  have h2pos : fzero ≺ ofNatF (F := F) 2 := ofNatF_pos (by decide)
  have h2ne : ofNatF (F := F) 2 ≠ fzero := (fne_of_lt h2pos).symm
  let half : F := fone ⊘ ofNatF 2
  have hhalf_add : half ⊞ half = fone := by
    have h : ofNatF 2 ⊠ half = fone := by
      rw [fmul_comm]
      exact fdiv_mul_cancel h2ne
    rw [ofNatF_succ, ofNatF_one, fright_distrib, fone_mul] at h
    exact h
  let xstar : Fin 2 → F := fun _ => half
  have hfinSum2 : ∀ f : Fin 2 → F, finSum f = f 0 ⊞ f 1 := by
    intro f
    rw [finSum_succ, finSum_succ, finSum_zero_dim, fadd_zero]
    rfl
  have hV_apply1 : ∀ x : Fin 2 → F, V.apply x 1 = ofNatF 2 ⊠ (x 0 ⊠ x 1) := by
    intro x
    unfold QSO.apply
    rw [hfinSum2, hfinSum2, hfinSum2]
    simp only [V, P_ce, Fin.isValue, ite_true, ite_false,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
    rw [fzero_mul, fzero_mul, fzero_mul, fzero_mul, fone_mul, fone_mul,
        fadd_zero, fzero_add, fmul_comm (x 1) (x 0)]
    rw [ofNatF_succ, ofNatF_one, fright_distrib, fone_mul]
  have hV_apply0 : ∀ x : Fin 2 → F, InSimplex x → V.apply x 0 = fone ⊟ V.apply x 1 := by
    intro x hx
    have hsum := (V.apply_mem_simplex hx).2
    rw [hfinSum2] at hsum
    have h := congrArg (fun t => t ⊟ V.apply x 1) hsum
    rw [fadd_sub_cancel] at h
    exact h
  have hstep_id : ∀ x : Fin 2 → F, InSimplex x →
      fone ⊟ (ofNatF 2 ⊠ V.apply x 1) = (fone ⊟ (ofNatF 2 ⊠ x 1)) ⊠ (fone ⊟ (ofNatF 2 ⊠ x 1)) := by
    intro x hx
    have hx0 : x 0 = fone ⊟ x 1 := by
      have hsum := hx.2
      rw [hfinSum2] at hsum
      have h := congrArg (fun t => t ⊟ x 1) hsum
      rw [fadd_sub_cancel] at h
      exact h
    rw [hV_apply1 x, hx0]
    let t := x 1
    have h2 : ofNatF (F := F) 2 = fone ⊞ fone := by rw [ofNatF_succ, ofNatF_one]
    have hL : ofNatF 2 ⊠ (ofNatF 2 ⊠ ((fone ⊟ t) ⊠ t)) =
        ((ofNatF 2 ⊠ t) ⊞ (ofNatF 2 ⊠ t)) ⊟ ((ofNatF 2 ⊠ t) ⊠ (ofNatF 2 ⊠ t)) := by
      rw [fright_distrib_sub, fone_mul, fleft_distrib_sub, fleft_distrib_sub]
      congr 1
      · calc ofNatF 2 ⊠ (ofNatF 2 ⊠ t)
            = (fone ⊞ fone) ⊠ (ofNatF 2 ⊠ t) := by rw [h2]
          _ = (ofNatF 2 ⊠ t) ⊞ (ofNatF 2 ⊠ t) := by rw [fright_distrib, fone_mul]
      · calc ofNatF 2 ⊠ (ofNatF 2 ⊠ (t ⊠ t))
            = (ofNatF 2 ⊠ ofNatF 2) ⊠ (t ⊠ t) := by rw [← fmul_assoc]
          _ = ofNatF 2 ⊠ ((ofNatF 2 ⊠ t) ⊠ t) := by rw [fmul_assoc, ← fmul_assoc (ofNatF 2) t t]
          _ = ofNatF 2 ⊠ ((t ⊠ ofNatF 2) ⊠ t) := by rw [fmul_comm (ofNatF 2) t]
          _ = ofNatF 2 ⊠ (t ⊠ (ofNatF 2 ⊠ t)) := by rw [fmul_assoc t (ofNatF 2) t]
          _ = (ofNatF 2 ⊠ t) ⊠ (ofNatF 2 ⊠ t) := by rw [← fmul_assoc]
    have hR : (fone ⊟ (ofNatF 2 ⊠ t)) ⊠ (fone ⊟ (ofNatF 2 ⊠ t)) =
        fone ⊟ (((ofNatF 2 ⊠ t) ⊞ (ofNatF 2 ⊠ t)) ⊟ ((ofNatF 2 ⊠ t) ⊠ (ofNatF 2 ⊠ t))) := by
      let u := ofNatF 2 ⊠ t
      calc (fone ⊟ u) ⊠ (fone ⊟ u)
          = (fone ⊠ (fone ⊟ u)) ⊟ (u ⊠ (fone ⊟ u)) := fright_distrib_sub _ _ _
        _ = (fone ⊟ u) ⊟ (u ⊟ (u ⊠ u)) := by rw [fone_mul, fleft_distrib_sub, fmul_one]
        _ = (fone ⊞ fneg u) ⊞ fneg (u ⊞ fneg (u ⊠ u)) := rfl
        _ = (fone ⊞ fneg u) ⊞ (fneg u ⊞ (u ⊠ u)) := by rw [fneg_add, fneg_neg]
        _ = fone ⊞ (fneg u ⊞ (fneg u ⊞ (u ⊠ u))) := fadd_assoc _ _ _
        _ = fone ⊞ ((fneg u ⊞ fneg u) ⊞ (u ⊠ u)) := by congr 1; rw [← fadd_assoc]
        _ = fone ⊞ fneg ((u ⊞ u) ⊞ fneg (u ⊠ u)) := by rw [fneg_add, fneg_add, fneg_neg]
    rw [hL, ← hR]
  refine ⟨V, xstar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [V, P_ce]
  · simp [V, P_ce]
  · constructor
    · intro _; exact fdiv_nonneg fzero_le_one h2pos
    · rw [hfinSum2]; exact hhalf_add
  · intro heq
    have h1 := congrFun heq 1
    simp only [xstar, e0, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h1
    exact fne_of_lt (fmul_pos fzero_lt_one (finv_pos h2pos)) h1.symm
  · funext k
    have h1 : V.apply e0 1 = fzero := by
      rw [hV_apply1]; simp [e0, fmul_zero]
    have h0 : V.apply e0 0 = fone := by
      rw [hV_apply0 e0 e0_mem_simplex, h1, fsub_zero]
    cases k using Fin.cases with
    | zero => simpa [e0] using h0
    | succ k' =>
      cases k' using Fin.cases with
      | zero => simpa [e0] using h1
      | succ k'' => exact Fin.elim0 k''
  · have hxstar_mem : InSimplex xstar := by
      constructor
      · intro _; exact fdiv_nonneg fzero_le_one h2pos
      · rw [hfinSum2]; exact hhalf_add
    have h1 : V.apply xstar 1 = half := by
      rw [hV_apply1]
      dsimp only [xstar]
      rw [← fmul_assoc, fmul_comm (ofNatF 2), fdiv_mul_cancel h2ne, fone_mul]
    have h0 : V.apply xstar 0 = half := by
      rw [hV_apply0 xstar hxstar_mem, h1]
      have h := congrArg (fun t => t ⊟ half) hhalf_add
      rw [fadd_sub_cancel] at h
      exact h.symm
    funext k
    cases k using Fin.cases with
    | zero => exact h0
    | succ k' =>
      cases k' using Fin.cases with
      | zero => exact h1
      | succ k'' => exact Fin.elim0 k''
  · intro x hx n
    induction n with
    | zero => simp [QSO.iter, fpow_one]
    | succ k ih =>
      rw [QSO.iter, hstep_id (V.iter k x) (V.iter_mem_simplex k hx), ih]
      rw [← fpow_add, Nat.pow_succ]
      congr 1
      omega

end FieldBasics

/-! ## Section 7: Non-Vacuity — Concrete Instance `RatF` (`ℚ`) -/

/-- Pre-rational pairs `(num, den)` with `den > 0`. -/
structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreRat.equiv_refl (a : PreRat) : PreRat.equiv a a := rfl
theorem PreRat.equiv_symm {a b : PreRat} (h : PreRat.equiv a b) : PreRat.equiv b a := h.symm
theorem PreRat.equiv_trans {a b c : PreRat}
    (h1 : PreRat.equiv a b) (h2 : PreRat.equiv b c) : PreRat.equiv a c := by
  unfold PreRat.equiv at *
  have hbd : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd hmul

instance preRatSetoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨PreRat.equiv_refl, PreRat.equiv_symm, PreRat.equiv_trans⟩

def RatF : Type := Quotient preRatSetoid

def RatF.mk (n : Int) (d : Nat) (hd : 0 < d) : RatF := Quotient.mk preRatSetoid ⟨n, d, hd⟩
def RatF.zero : RatF := RatF.mk 0 1 (by decide)
def RatF.one : RatF := RatF.mk 1 1 (by decide)

def PreRat.add (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreRat.neg (a : PreRat) : PreRat := ⟨-a.num, a.den, a.den_pos⟩

def PreRat.mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreRat.inv (a : PreRat) : PreRat :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else
    ⟨0, 1, by decide⟩

def PreRat.le (a b : PreRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def PreRat.lt (a b : PreRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem int_mul_le_mul_of_pos_right {x y z : Int} (hz : 0 < z) :
    x * z ≤ y * z ↔ x ≤ y := by
  constructor
  · intro h
    cases Int.le_total x y with
    | inl hxy => exact hxy
    | inr hyx =>
      by_cases heq : x = y
      · rw [heq]; exact Int.le_refl y
      · have hlt : y < x := by omega
        have hsub : 0 < x - y := by omega
        have hprod : 0 < (x - y) * z := Int.mul_pos hsub hz
        rw [Int.sub_mul] at hprod
        omega
  · intro h
    have hsub : 0 ≤ y - x := by omega
    have hprod : 0 ≤ (y - x) * z := Int.mul_nonneg hsub (Int.le_of_lt hz)
    rw [Int.sub_mul] at hprod
    omega

def RatF.add : RatF → RatF → RatF :=
  Quotient.lift₂ (fun a b => Quotient.mk preRatSetoid (PreRat.add a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change PreRat.equiv (PreRat.add a₁ b₁) (PreRat.add a₂ b₂)
    unfold PreRat.equiv PreRat.add at *
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
              a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b₁.den : Int),
                  Int.mul_comm (b₁.den : Int) (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc]
        _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
        _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b₁.den : Int) (b₂.den : Int),
                  ← Int.mul_assoc (a₁.den : Int), Int.mul_comm (a₁.den : Int) (b₂.den : Int),
                  Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
    have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
              b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
          = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₂.den : Int) (b₂.den : Int),
                  ← Int.mul_assoc (a₁.den : Int), Int.mul_comm (a₁.den : Int) (b₂.den : Int),
                  Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
        _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
        _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₁.den : Int) (a₂.den : Int),
                  ← Int.mul_assoc (b₁.den : Int), Int.mul_comm (b₁.den : Int) (a₂.den : Int),
                  Int.mul_assoc (a₂.den : Int), Int.mul_comm (b₁.den : Int) (a₁.den : Int), ← Int.mul_assoc]
    rw [h1, h2])

def RatF.neg : RatF → RatF :=
  Quotient.lift (fun a => Quotient.mk preRatSetoid (PreRat.neg a)) (by
    intro a b h
    apply Quotient.sound
    change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    rw [Int.neg_mul, Int.neg_mul, h])

def RatF.mul : RatF → RatF → RatF :=
  Quotient.lift₂ (fun a b => Quotient.mk preRatSetoid (PreRat.mul a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
    simp only [Int.natCast_mul]
    calc (a₁.num * b₁.num) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b₁.num, Int.mul_comm b₁.num (a₂.den : Int),
                Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
      _ = (a₂.num * b₂.num) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (a₁.den : Int), Int.mul_comm (a₁.den : Int) b₂.num,
                Int.mul_assoc b₂.num, ← Int.mul_assoc])

def RatF.inv : RatF → RatF :=
  Quotient.lift (fun a => Quotient.mk preRatSetoid (PreRat.inv a)) (by
    intro a b h
    apply Quotient.sound
    change PreRat.equiv (PreRat.inv a) (PreRat.inv b)
    change PreRat.equiv a b at h
    unfold PreRat.equiv PreRat.inv at *
    have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
    have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    by_cases ha : a.num > 0
    · have hb : b.num > 0 := by
        have hpos : 0 < a.num * (b.den : Int) := Int.mul_pos ha hbd
        rw [h] at hpos
        by_cases hbn : b.num > 0
        · exact hbn
        · have hle : b.num ≤ 0 := by omega
          have hprod : b.num * (a.den : Int) ≤ 0 := by
            have h0 := Int.mul_nonneg (show 0 ≤ -b.num by omega) (Int.le_of_lt had)
            rw [Int.neg_mul] at h0; omega
          omega
      simp only [ha, hb, dite_true]
      have ha_abs : (a.num.natAbs : Int) = a.num := by omega
      have hb_abs : (b.num.natAbs : Int) = b.num := by omega
      rw [ha_abs, hb_abs, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
    · by_cases ha2 : a.num < 0
      · have hb1 : ¬ b.num > 0 := by
          intro hbp
          have hpos : 0 < b.num * (a.den : Int) := Int.mul_pos hbp had
          rw [← h] at hpos
          have hneg : a.num * (b.den : Int) < 0 := by
            have h0 := Int.mul_pos (show 0 < -a.num by omega) hbd
            rw [Int.neg_mul] at h0; omega
          omega
        have hb2 : b.num < 0 := by
          have hneg : a.num * (b.den : Int) < 0 := by
            have h0 := Int.mul_pos (show 0 < -a.num by omega) hbd
            rw [Int.neg_mul] at h0; omega
          rw [h] at hneg
          by_cases hbn : b.num < 0
          · exact hbn
          · have hge : 0 ≤ b.num := by omega
            have hprod : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hge (Int.le_of_lt had)
            omega
        simp only [ha, ha2, hb1, hb2, dite_false, dite_true]
        have ha_abs : (a.num.natAbs : Int) = -a.num := by omega
        have hb_abs : (b.num.natAbs : Int) = -b.num := by omega
        rw [ha_abs, hb_abs, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
            Int.neg_neg, Int.neg_neg, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at h
          have hne : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
          cases Int.mul_eq_zero.mp h.symm with
          | inl hz => exact hz
          | inr hz => exact absurd hz hne
        simp [ha0, hb0])

def RatF.le : RatF → RatF → Prop :=
  Quotient.lift₂ PreRat.le (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply propext
    change PreRat.equiv a₁ a₂ at ha
    change PreRat.equiv b₁ b₂ at hb
    unfold PreRat.le PreRat.equiv at *
    have hpos1 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
      Int.mul_pos (by have := a₂.den_pos; omega) (by have := b₂.den_pos; omega)
    have hpos2 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
      Int.mul_pos (by have := a₁.den_pos; omega) (by have := b₁.den_pos; omega)
    have hL : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
              a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
        _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
        _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
    have hR : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
              b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
          = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
        _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
        _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
    rw [← int_mul_le_mul_of_pos_right hpos1, hL, hR, int_mul_le_mul_of_pos_right hpos2])

def RatF.lt (a b : RatF) : Prop := RatF.le a b ∧ ¬ RatF.le b a

private theorem ratF_nat_rec (k : Nat) :
    Nat.rec RatF.zero (fun _ acc => RatF.add acc RatF.one) k = RatF.mk (k : Int) 1 (by decide) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change RatF.add (Nat.rec RatF.zero (fun _ acc => RatF.add acc RatF.one) n) RatF.one = _
    rw [ih]
    apply Quotient.sound
    change ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * (1 * 1 : Nat)
    omega

instance : ArchimedeanOrderedField RatF where
  zero := RatF.zero
  one := RatF.one
  add := RatF.add
  neg := RatF.neg
  mul := RatF.mul
  inv := RatF.inv
  le := RatF.le
  lt := RatF.lt
  add_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int) =
           (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * (y.den : Int)), Nat.mul_comm y.den x.den]
  add_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
            z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * ((y.den * z.den : Nat) : Int) +
            (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)) *
           (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul, Nat.mul_assoc]
    rw [Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1
      · ac_rfl
      · ac_rfl
  zero_add := by
    intro a; refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (0 * (x.den : Int) + x.num * (1 : Int)) * (x.den : Int) =
           x.num * ((1 * x.den : Nat) : Int)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_left_neg := by
    intro a; refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change ((-x.num) * (x.den : Int) + x.num * (x.den : Int)) * (1 : Int) =
           0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]
  mul_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc]
  one_mul := by
    intro a; refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change (x.num * (y.num * (z.den : Int) + z.num * (y.den : Int))) *
           (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
           ((x.num * y.num) * ((x.den * z.den : Nat) : Int) +
            (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
           ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  zero_ne_one := by
    intro h
    have heq : PreRat.equiv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    change (0 : Int) * ((1 : Nat) : Int) = (1 : Int) * ((1 : Nat) : Int) at heq
    omega
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hxne : x.num ≠ 0 := by
      intro hz
      apply hx
      apply Quotient.sound
      change x.num * (1 : Int) = 0 * (x.den : Int)
      rw [hz, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    change PreRat.equiv (PreRat.mul x (PreRat.inv x)) ⟨1, 1, by decide⟩
    unfold PreRat.equiv PreRat.mul PreRat.inv
    by_cases hpos : x.num > 0
    · simp only [hpos, dite_true, Int.natCast_mul]
      have habs : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
      rw [habs]
      change (x.num * (x.den : Int)) * (1 : Int) = 1 * ((x.den : Int) * x.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hneg : x.num < 0 := by omega
      simp only [hpos, hneg, dite_false, dite_true, Int.natCast_mul]
      have habs : (x.num.natAbs : Int) = -x.num := by omega
      rw [habs]
      change (x.num * (-(x.den : Int))) * (1 : Int) = 1 * ((x.den : Int) * (-x.num))
      rw [Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]
  inv_zero := by
    apply Quotient.sound
    change PreRat.equiv (PreRat.inv ⟨0, 1, by decide⟩) ⟨0, 1, by decide⟩
    rfl
  le_refl := by
    intro a; refine Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
    change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
    change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at h2
    have hyd : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    have hxd : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
    have hzd : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
    rw [← int_mul_le_mul_of_pos_right hyd]
    have h1' := (int_mul_le_mul_of_pos_right hzd).mpr h1
    have h2' := (int_mul_le_mul_of_pos_right hxd).mpr h2
    have heq1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by ac_rfl
    have heq2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have heq3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
    rw [heq1, ← heq3]
    exact Int.le_trans h1' (heq2 ▸ h2')
  le_antisymm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_)
    apply Quotient.sound
    exact Int.le_antisymm h1 h2
  le_total := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y => Int.le_total _ _)
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b hab c
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) hab
    change (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den * y.den : Nat) : Int) ≤
           (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den * x.den : Nat) : Int)
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h
    simp only [Int.natCast_mul, Int.add_mul]
    have heq : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int)) =
               z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by ac_rfl
    rw [heq]
    have hpos : (0 : Int) < (z.den : Int) * (z.den : Int) :=
      Int.mul_pos (by have := z.den_pos; omega) (by have := z.den_pos; omega)
    have hmul := (int_mul_le_mul_of_pos_right hpos).mpr h
    have hL : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) =
              x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    have hR : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) =
              y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    rw [hL, hR]
    omega
  mul_nonneg := by
    intro a b ha hb
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
    change 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * (1 : Int)
    change 0 * (x.den : Int) ≤ x.num * (1 : Int) at hx
    change 0 * (y.den : Int) ≤ y.num * (1 : Int) at hy
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_nonneg hx hy
  archimedean := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    refine ⟨x.num.natAbs + 1, ?_⟩
    have hrec : (Nat.rec RatF.zero (fun _ acc => RatF.add acc RatF.one) (x.num.natAbs + 1) : RatF) =
        RatF.mk ((x.num.natAbs + 1 : Nat) : Int) 1 (by decide) := ratF_nat_rec (x.num.natAbs + 1)
    change RatF.lt (Quotient.mk preRatSetoid x : RatF)
        (Nat.rec RatF.zero (fun _ acc => RatF.add acc RatF.one) (x.num.natAbs + 1))
    rw [hrec]
    constructor
    · change x.num * (1 : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int)
      have hd : (1 : Int) ≤ (x.den : Int) := Int.ofNat_le.mpr x.den_pos
      have h1 : x.num ≤ ((x.num.natAbs + 1 : Nat) : Int) := by omega
      have h2 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
        have hnn : (0 : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int) := by omega
        have hsub : 0 ≤ ((x.num.natAbs + 1 : Nat) : Int) * ((x.den : Int) - 1) :=
          Int.mul_nonneg hnn (by omega)
        rw [Int.mul_sub, Int.mul_one] at hsub
        omega
      omega
    · intro hle
      change ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) ≤ x.num * (1 : Int) at hle
      have hd : (1 : Int) ≤ (x.den : Int) := Int.ofNat_le.mpr x.den_pos
      have h2 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
        have hnn : (0 : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int) := by omega
        have hsub : 0 ≤ ((x.num.natAbs + 1 : Nat) : Int) * ((x.den : Int) - 1) :=
          Int.mul_nonneg hnn (by omega)
        rw [Int.mul_sub, Int.mul_one] at hsub
        omega
      omega

end Problem10

#print axioms Problem10.xiQSO_one_step_contraction
#print axioms Problem10.xiQSO_doubly_exponential_bound
#print axioms Problem10.xiQSO_exponential_l1_bound
#print axioms Problem10.xiQSO_unique_fixed_point
#print axioms Problem10.xiQSO_converges_to_e0
#print axioms Problem10.xiQSO_q1_one_step_extinction
#print axioms Problem10.xiQSO_sharpness
#print axioms Problem10.empty_body_interaction_necessary
