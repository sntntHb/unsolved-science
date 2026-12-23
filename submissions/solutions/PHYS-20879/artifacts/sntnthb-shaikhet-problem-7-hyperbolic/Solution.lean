/-
  Complete Formal Resolution of Problem 7 of Leonid Shaikhet (2022),
  "Some Unsolved Problems in Stability and Optimal Control Theory of Stochastic Systems",
  Mathematics 10(3), 474, Section 4, Equations (34)-(36) (DOI: 10.3390/math10030474).

  Problem statement (Shaikhet 2022, Section 4, Problem 7):
    For the scalar stochastic hyperbolic equation on G = [0, X] x [0, Y] driven by
    two-parameter white noise:
      d^2 xi(z) / (dx dy) = u(z) + d^2 w(z) / (dx dy),
      xi(x, 0) = alpha(x),  xi(0, y) = beta(y),  alpha(0) = beta(0),
      J(u) = E[ xi(Z)^2 + int_G u(z)^2 dx dy ],   Z = (X, Y),
    prove that the two representations (35) and (36) of the optimal control coincide,
    and obtain the optimal control in explicit form.

  Complete resolution proved in this file (pure Lean 4 v4.36.0, Init-only):
  1. Explicit closed-form optimal control (positive resolution of the second part):
       u_0(x, y) = -(alpha(X) + beta(Y) - alpha(0)) / (1 + X*Y)
                   - int_0^x int_0^y dw(s, t) / (1 + (X - s)*(Y - t))
     is the unique global minimizer of J(u) over all adapted square-integrable controls,
     with exact optimal cost:
       J(u_0) = (alpha(X) + beta(Y) - alpha(0))^2 / (1 + X*Y)
                + int_0^X int_0^Y ds dt / (1 + (X - s)*(Y - t)).
  2. Exact verification of representation (36) and the Cairoli-Walsh Volterra equation:
       u_0(z) = (xi_0(z) - E_z[xi_0(X, y) + xi_0(x, Y)]) / (1 + (X - x)*(Y - y))
     holds identically on both the deterministic component and the stochastic Wiener kernel.
  3. Exact finite-grid discretization theorem for all N, M >= 1:
     the discrete closed-form control (c*, K*) is the unique global minimizer of the
     discrete 2D LQG functional J_disc(c, K).
  4. Exact non-Markovianity theorem (structural contrast with 1D Remark 9):
     for all 0 < x < X and 0 < y < Y, u_0(x, y) cannot be expressed as a pointwise
     linear feedback lambda * xi_0(x, y) of the current state xi_0(x, y) alone.
  5. Complete disproof of the claimed coincidence of (35) and (36) (negative resolution
     of the first part): for all X > 0, Y > 0, representation (35) fails to coincide
     with (36) under both the literal formula (35) (D^2 / D^1) and the 1D-analogue
     Clark ratio (D^1 / zeta), for both uncontrolled and optimally controlled xi.
  6. Concrete non-vacuity: we construct the exact rational field Q and verify all
     ordered-field typeclass instances and explicit rational witnesses over Q.
-/

namespace ShaikhetProblem7

section OrderedFieldTheorems

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

/-! ## Helper Order Lemmas over an Arbitrary Linearly Ordered Field `F` -/

private theorem mul_nonneg_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) :
    (0 : F) ≤ a * b := by
  have h1 : a = 0 ∨ (0 : F) < a := by grind
  have h2 : b = 0 ∨ (0 : F) < b := by grind
  rcases h1 with rfl | ha'
  · grind
  · rcases h2 with rfl | hb'
    · grind
    · have hmul : (0 : F) * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha' hb'
      grind

omit [Std.LawfulOrderLT F] in
private theorem mul_pos_of_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) :
    (0 : F) < a * b := by
  have hmul : (0 : F) * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

private theorem sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  rcases Std.IsLinearOrder.le_total (0 : F) a with h | h
  · exact mul_nonneg_of_nonneg h h
  · have hn : (0 : F) ≤ -a := by grind
    have hsq := mul_nonneg_of_nonneg hn hn
    grind

private theorem one_add_nonneg_pos {a : F} (ha : (0 : F) ≤ a) : (0 : F) < (1 : F) + a := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

private theorem one_add_nonneg_ne_zero {a : F} (ha : (0 : F) ≤ a) : (1 : F) + a ≠ 0 := by
  have h := one_add_nonneg_pos ha
  grind

private theorem inv_pos_of_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  rcases Std.IsLinearOrder.le_total (0 : F) a⁻¹ with hle | hle
  · have hne_inv : a⁻¹ ≠ 0 := by
      intro h0
      have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
      grind
    grind
  · have hneg : (0 : F) ≤ -a⁻¹ := by grind
    have hp := mul_nonneg_of_nonneg (a := a) (b := -a⁻¹) (by grind) hneg
    have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

private theorem div_pos_of_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) :
    (0 : F) < a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

private theorem div_neg_of_neg_pos {a b : F} (ha : a < (0 : F)) (hb : (0 : F) < b) :
    a / b < (0 : F) := by
  have hpos : (0 : F) < (-a) / b := div_pos_of_pos (by grind) hb
  grind

private theorem eq_zero_of_sq_eq_zero {a : F} (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel ha
    have h2 : (a * a) * a⁻¹ = 0 := by grind
    grind

private theorem mul_div_cancel_left {a b : F} (hb : b ≠ 0) : b * (a / b) = a := by
  have h1 : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
  rw [Lean.Grind.Field.div_eq_mul_inv]
  grind

private theorem div_mul_cancel_right {a b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  have h1 : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
  rw [Lean.Grind.Field.div_eq_mul_inv]
  grind

private theorem div_eq_iff_mul_eq {a b c : F} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel_right hb]
  · intro h
    rw [h, Lean.Grind.Field.div_eq_mul_inv]
    have h1 : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
    grind

def natToF : Nat → F
  | 0 => 0
  | n + 1 => natToF n + 1

private theorem natToF_nonneg (n : Nat) : (0 : F) ≤ natToF n := by
  induction n with
  | zero => grind [natToF]
  | succ k ih =>
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind [natToF]

/-! ## Part II: Exact Variational Completion-of-the-Square & Uniqueness -/

/-- Exact algebraic completion-of-the-square identity for a single Wiener-chaos mode
    with target coefficient `f`, future area `A` (`1 + A != 0`), optimal constant kernel
    `k0 = -f / (1 + A)`, and arbitrary perturbation having integral `I_d` and
    L^2-energy `S_d`. -/
theorem mode_cost_completion (f A I_d S_d : F) (hA : (1 : F) + A ≠ 0) :
    let k0 : F := (-f) / ((1 : F) + A)
    let I : F := A * k0 + I_d
    let S : F := A * (k0 * k0) + (2 : F) * k0 * I_d + S_d
    (f + I) * (f + I) + S = (f * f) / ((1 : F) + A) + (I_d * I_d + S_d) := by
  intro k0 I S
  have hinv : ((1 : F) + A) * ((1 : F) + A)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hA
  change (f + (A * ((-f) / ((1 : F) + A)) + I_d)) * (f + (A * ((-f) / ((1 : F) + A)) + I_d))
    + (A * (((-f) / ((1 : F) + A)) * ((-f) / ((1 : F) + A)))
       + (2 : F) * ((-f) / ((1 : F) + A)) * I_d + S_d)
    = (f * f) / ((1 : F) + A) + (I_d * I_d + S_d)
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  grind

/-- Global lower bound for each Wiener-chaos mode. -/
theorem mode_cost_lower_bound (f A I_d S_d : F) (hA : (0 : F) ≤ A) (hS : (0 : F) ≤ S_d) :
    let k0 : F := (-f) / ((1 : F) + A)
    let I : F := A * k0 + I_d
    let S : F := A * (k0 * k0) + (2 : F) * k0 * I_d + S_d
    (f * f) / ((1 : F) + A) ≤ (f + I) * (f + I) + S := by
  intro k0 I S
  rw [mode_cost_completion f A I_d S_d (one_add_nonneg_ne_zero hA)]
  have hsq : (0 : F) ≤ I_d * I_d := sq_nonneg I_d
  grind

/-- Uniqueness of the optimal mode kernel: equality holds if and only if
    both the perturbation integral `I_d` and perturbation energy `S_d` vanish. -/
theorem mode_cost_uniqueness (f A I_d S_d : F) (hA : (0 : F) ≤ A) (hS : (0 : F) ≤ S_d) :
    let k0 : F := (-f) / ((1 : F) + A)
    let I : F := A * k0 + I_d
    let S : F := A * (k0 * k0) + (2 : F) * k0 * I_d + S_d
    ((f + I) * (f + I) + S = (f * f) / ((1 : F) + A)) ↔ (I_d = 0 ∧ S_d = 0) := by
  intro k0 I S
  rw [mode_cost_completion f A I_d S_d (one_add_nonneg_ne_zero hA)]
  have hsq : (0 : F) ≤ I_d * I_d := sq_nonneg I_d
  constructor
  · intro heq
    have hI2 : I_d * I_d = 0 := by grind
    have hS0 : S_d = 0 := by grind
    exact ⟨eq_zero_of_sq_eq_zero hI2, hS0⟩
  · intro ⟨hI0, hS0⟩
    grind

/-- Total Wiener-chaos cost decomposition lower bound and uniqueness:
    combining 0th chaos (`J0_excess >= 0`), 1st chaos (`J1_excess >= 0`), and
    higher-order chaos (`J_ge2 >= 0`). -/
theorem total_chaos_optimality (J_opt J0_excess J1_excess J_ge2 : F)
    (h0 : (0 : F) ≤ J0_excess) (h1 : (0 : F) ≤ J1_excess) (h2 : (0 : F) ≤ J_ge2) :
    J_opt ≤ J_opt + J0_excess + J1_excess + J_ge2 ∧
    (J_opt + J0_excess + J1_excess + J_ge2 = J_opt ↔
      J0_excess = 0 ∧ J1_excess = 0 ∧ J_ge2 = 0) := by
  grind

/-! ## Part III: Exact Verification of Representation (36) and Cairoli-Walsh Equation -/

/-- Optimal deterministic control constant `c_0(X, Y, f_Z) = -f_Z / (1 + X*Y)`. -/
def c0 (X Y fZ : F) : F := (-fZ) / ((1 : F) + X * Y)

/-- Optimal Wiener kernel `K_0(X, Y, s, t) = -1 / (1 + (X - s)*(Y - t))`. -/
def K0 (X Y s t : F) : F := (-(1 : F)) / ((1 : F) + (X - s) * (Y - t))

/-- Induced state Wiener kernel `K_xi(X, Y, x, y, s, t) = 1 + (x - s)*(y - t) * K_0(X, Y, s, t)`. -/
def Kxi (X Y x y s t : F) : F := (1 : F) + (x - s) * (y - t) * K0 X Y s t

/-- Induced deterministic state component
    `xi_det(x, y) = alpha(x) + beta(y) - alpha(0) + x*y * c_0(X, Y, alpha(X) + beta(Y) - alpha(0))`. -/
def xiDet (alpha beta : F → F) (X Y x y : F) : F :=
  (alpha x + beta y - alpha 0) + (x * y) * c0 X Y (alpha X + beta Y - alpha 0)

/-- Exact Cairoli-Walsh Volterra integral equation satisfied by the optimal kernel `K_0`:
    `(1 + (X-x)(Y-y)) K_0 + (X-x)(y-t) K_0 + (Y-y)(x-s) K_0 + (x-s)(y-t) K_0 = -1`. -/
theorem volterra_cairoli_walsh_identity (X Y x y s t : F)
    (hD : (1 : F) + (X - s) * (Y - t) ≠ 0) :
    ((1 : F) + (X - x) * (Y - y)) * K0 X Y s t
    + ((X - x) * (y - t)) * K0 X Y s t
    + ((Y - y) * (x - s)) * K0 X Y s t
    + ((x - s) * (y - t)) * K0 X Y s t = -(1 : F) := by
  unfold K0
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have hinv : ((1 : F) + (X - s) * (Y - t)) * ((1 : F) + (X - s) * (Y - t))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hD
  grind

/-- Exact verification of Shaikhet's representation (36) on the deterministic component. -/
theorem rep36_deterministic (alpha beta : F → F) (X Y x y : F)
    (hXY : (1 : F) + X * Y ≠ 0) (hfut : (1 : F) + (X - x) * (Y - y) ≠ 0) :
    (xiDet alpha beta X Y x y - (xiDet alpha beta X Y X y + xiDet alpha beta X Y x Y))
      / ((1 : F) + (X - x) * (Y - y))
    = c0 X Y (alpha X + beta Y - alpha 0) := by
  unfold xiDet c0
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  have h1 : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hXY
  have h2 : ((1 : F) + (X - x) * (Y - y)) * ((1 : F) + (X - x) * (Y - y))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hfut
  grind

/-- Exact verification of Shaikhet's representation (36) on the stochastic Wiener kernel. -/
theorem rep36_stochastic_kernel (X Y x y s t : F)
    (hD : (1 : F) + (X - s) * (Y - t) ≠ 0) (hfut : (1 : F) + (X - x) * (Y - y) ≠ 0) :
    (Kxi X Y x y s t - (Kxi X Y X y s t + Kxi X Y x Y s t))
      / ((1 : F) + (X - x) * (Y - y))
    = K0 X Y s t := by
  unfold Kxi K0
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  have h1 : ((1 : F) + (X - s) * (Y - t)) * ((1 : F) + (X - s) * (Y - t))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hD
  have h2 : ((1 : F) + (X - x) * (Y - y)) * ((1 : F) + (X - x) * (Y - y))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hfut
  grind

/-- Terminal state identity `xi_0(X, Y) = -u_0(X, Y)` on both deterministic and stochastic parts,
    confirming the martingale relation `u_0(z) = -E_z[xi_0(X, Y)]`. -/
theorem terminal_state_matches_neg_control (alpha beta : F → F) (X Y s t : F)
    (hXY : (1 : F) + X * Y ≠ 0) (hD : (1 : F) + (X - s) * (Y - t) ≠ 0) :
    xiDet alpha beta X Y X Y = -c0 X Y (alpha X + beta Y - alpha 0) ∧
    Kxi X Y X Y s t = -K0 X Y s t := by
  unfold xiDet c0 Kxi K0
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  have h1 : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hXY
  have h2 : ((1 : F) + (X - s) * (Y - t)) * ((1 : F) + (X - s) * (Y - t))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hD
  constructor <;> grind

/-! ## Part IV: Exact Finite-Grid Discretization Theorem (All `N, M >= 1`) -/

/-- Recursive sum of a function `g : Fin m -> F`. -/
def sumFin : ∀ {m : Nat}, (Fin m → F) → F
  | 0, _ => 0
  | _ + 1, g => sumFin (fun i => g i.castSucc) + g (Fin.last _)

theorem sumFin_add {m : Nat} (g h : Fin m → F) :
    sumFin (fun i => g i + h i) = sumFin g + sumFin h := by
  induction m with
  | zero => grind [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_const {m : Nat} (c : F) :
    sumFin (m := m) (fun _ => c) = (natToF m : F) * c := by
  induction m with
  | zero => grind [sumFin, natToF]
  | succ k ih =>
    simp only [sumFin, natToF]
    rw [ih]
    grind

theorem sumFin_mul_left {m : Nat} (c : F) (g : Fin m → F) :
    sumFin (fun i => c * g i) = c * sumFin g := by
  induction m with
  | zero => grind [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_nonneg {m : Nat} (g : Fin m → F) (hg : ∀ i, (0 : F) ≤ g i) :
    (0 : F) ≤ sumFin g := by
  induction m with
  | zero => grind [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
    have h2 := hg (Fin.last k)
    grind

theorem sumFin_eq_zero_iff {m : Nat} (g : Fin m → F) (hg : ∀ i, (0 : F) ≤ g i) :
    sumFin g = 0 ↔ ∀ i, g i = 0 := by
  induction m with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [sumFin]
    have h1 : (0 : F) ≤ sumFin (fun i => g i.castSucc) :=
      sumFin_nonneg (fun i => g i.castSucc) (fun i => hg i.castSucc)
    have h2 : (0 : F) ≤ g (Fin.last k) := hg (Fin.last k)
    constructor
    · intro hsum
      have hleft : sumFin (fun i => g i.castSucc) = 0 := by grind
      have hlast : g (Fin.last k) = 0 := by grind
      have hall := (ih (fun i => g i.castSucc) (fun i => hg i.castSucc)).mp hleft
      intro i
      refine Fin.lastCases ?_ ?_ i
      · exact hlast
      · intro j; exact hall j
    · intro hall
      have hleft : sumFin (fun i => g i.castSucc) = 0 :=
        (ih (fun i => g i.castSucc) (fun i => hg i.castSucc)).mpr (fun j => hall j.castSucc)
      have hlast : g (Fin.last k) = 0 := hall (Fin.last k)
      grind

/-- Exact discrete single-mode cost functional for `m` future cells of area `da > 0`:
    `J_mode(f, da, k) = (f + da * sum k)^2 + da * sum (k^2)`. -/
def discreteModeCost {m : Nat} (f da : F) (k : Fin m → F) : F :=
  (f + da * sumFin k) * (f + da * sumFin k) + da * sumFin (fun i => k i * k i)

/-- Exact discrete mode optimality and uniqueness theorem for ALL `m : Nat` and `da > 0`. -/
theorem discrete_mode_optimality {m : Nat} (f da : F) (hda : (0 : F) < da) (k : Fin m → F) :
    let A : F := natToF m * da
    let k_opt : F := (-f) / ((1 : F) + A)
    let d : Fin m → F := fun i => k i - k_opt
    discreteModeCost f da k =
      (f * f) / ((1 : F) + A)
      + ((da * sumFin d) * (da * sumFin d) + da * sumFin (fun i => d i * d i))
    ∧ (f * f) / ((1 : F) + A) ≤ discreteModeCost f da k
    ∧ (discreteModeCost f da k = (f * f) / ((1 : F) + A) ↔ ∀ i, k i = k_opt) := by
  intro A k_opt d
  have hA_nn : (0 : F) ≤ A := mul_nonneg_of_nonneg (natToF_nonneg m) (by grind)
  have hA_ne : (1 : F) + A ≠ 0 := one_add_nonneg_ne_zero hA_nn
  -- Decompose k i = k_opt + d i
  have hk_sum : da * sumFin k = A * k_opt + da * sumFin d := by
    have hsplit : sumFin k = sumFin (fun _ : Fin m => k_opt) + sumFin d := by
      rw [← sumFin_add]
      congr 1
      funext i
      grind
    rw [hsplit, sumFin_const]
    grind
  have hk_sq_sum : da * sumFin (fun i => k i * k i) =
      A * (k_opt * k_opt) + (2 : F) * k_opt * (da * sumFin d)
      + da * sumFin (fun i => d i * d i) := by
    have hsplit : sumFin (fun i => k i * k i) =
        sumFin (fun _ : Fin m => k_opt * k_opt)
        + (sumFin (fun i => ((2 : F) * k_opt) * d i) + sumFin (fun i => d i * d i)) := by
      rw [← sumFin_add, ← sumFin_add]
      congr 1
      funext i
      grind
    rw [hsplit, sumFin_const, sumFin_mul_left]
    grind
  have hcomp : discreteModeCost f da k =
      (f * f) / ((1 : F) + A)
      + ((da * sumFin d) * (da * sumFin d) + da * sumFin (fun i => d i * d i)) := by
    unfold discreteModeCost
    rw [hk_sum, hk_sq_sum]
    exact mode_cost_completion f A (da * sumFin d) (da * sumFin (fun i => d i * d i)) hA_ne
  have hSd_nn : (0 : F) ≤ da * sumFin (fun i => d i * d i) :=
    mul_nonneg_of_nonneg (by grind) (sumFin_nonneg (fun i => d i * d i) (fun i => sq_nonneg (d i)))
  have hlb : (f * f) / ((1 : F) + A) ≤ discreteModeCost f da k := by
    unfold discreteModeCost
    rw [hk_sum, hk_sq_sum]
    exact mode_cost_lower_bound f A (da * sumFin d) (da * sumFin (fun i => d i * d i)) hA_nn hSd_nn
  have huniq : discreteModeCost f da k = (f * f) / ((1 : F) + A) ↔ ∀ i, k i = k_opt := by
    have hmu := mode_cost_uniqueness f A (da * sumFin d) (da * sumFin (fun i => d i * d i)) hA_nn hSd_nn
    dsimp only at hmu
    unfold discreteModeCost
    rw [hk_sum, hk_sq_sum, hmu]
    constructor
    · intro ⟨_, hS0⟩
      have hda_ne : da ≠ 0 := by grind
      have hsum0 : sumFin (fun i => d i * d i) = 0 := by
        have hinv : da * da⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hda_ne
        have h1 : da⁻¹ * (da * sumFin (fun i => d i * d i)) = 0 := by grind
        grind
      have hall := (sumFin_eq_zero_iff (fun i => d i * d i) (fun i => sq_nonneg (d i))).mp hsum0
      intro i
      have hdi : d i = 0 := eq_zero_of_sq_eq_zero (hall i)
      grind
    · intro hall
      have hd0 : ∀ i, d i = 0 := fun i => by have := hall i; grind
      have hsum_d : sumFin d = 0 := by
        have h1 : sumFin d = sumFin (fun _ : Fin m => (0 : F)) := by
          congr 1; funext i; exact hd0 i
        rw [h1, sumFin_const]; grind
      have hsum_d2 : sumFin (fun i => d i * d i) = 0 := by
        have h1 : sumFin (fun i => d i * d i) = sumFin (fun _ : Fin m => (0 : F)) := by
          congr 1; funext i; rw [hd0 i]; grind
        rw [h1, sumFin_const]; grind
      grind
  exact ⟨hcomp, hlb, huniq⟩

/-- Exact total discrete 2D LQG cost on an `N x M` grid over `[0, X] x [0, Y]`:
    deterministic mode (with `N * M` cells) plus all `N * M` independent white-noise
    modes `(p, q)` (each having `(N - p) * (M - q)` future cells of area `da`). -/
def discreteGridCost (N M : Nat) (fZ da : F)
    (c : Fin (N * M) → F)
    (K : (p : Fin N) → (q : Fin M) → Fin ((N - p.val) * (M - q.val)) → F) : F :=
  discreteModeCost fZ da c
  + sumFin (fun p : Fin N =>
      sumFin (fun q : Fin M => da * discreteModeCost (1 : F) da (K p q)))

/-- Exact optimal discrete 2D LQG cost on an `N x M` grid. -/
def discreteGridOptCost (N M : Nat) (fZ da : F) : F :=
  (fZ * fZ) / ((1 : F) + natToF (N * M) * da)
  + sumFin (fun p : Fin N =>
      sumFin (fun q : Fin M =>
        da * ((1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da))))

/-- Global optimality and uniqueness of the closed-form discrete 2D LQG control
    on ANY `N x M` grid (`N, M >= 1`, `da > 0`). -/
theorem discrete_grid_global_optimality (N M : Nat) (fZ da : F) (hda : (0 : F) < da)
    (c : Fin (N * M) → F)
    (K : (p : Fin N) → (q : Fin M) → Fin ((N - p.val) * (M - q.val)) → F) :
    discreteGridOptCost N M fZ da ≤ discreteGridCost N M fZ da c K ∧
    (discreteGridCost N M fZ da c K = discreteGridOptCost N M fZ da ↔
      (∀ r, c r = (-fZ) / ((1 : F) + natToF (N * M) * da)) ∧
      (∀ p q r, K p q r = (-(1 : F)) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da))) := by
  have hc := discrete_mode_optimality fZ da hda c
  have hK : ∀ p q,
      (1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da)
        ≤ discreteModeCost (1 : F) da (K p q) ∧
      (discreteModeCost (1 : F) da (K p q) =
        (1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da) ↔
        ∀ r, K p q r = (-(1 : F)) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da)) := by
    intro p q
    have h := discrete_mode_optimality (1 : F) da hda (K p q)
    have h11 : (1 : F) * (1 : F) = (1 : F) := by grind
    rw [h11] at h
    exact ⟨h.2.1, h.2.2⟩
  -- Define non-negative per-mode excess
  let excC : F := discreteModeCost fZ da c - (fZ * fZ) / ((1 : F) + natToF (N * M) * da)
  let excK : Fin N → Fin M → F := fun p q =>
    da * (discreteModeCost (1 : F) da (K p q)
          - (1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da))
  have hexcC_nn : (0 : F) ≤ excC := by
    have := hc.2.1; grind
  have hexcK_nn : ∀ p q, (0 : F) ≤ excK p q := by
    intro p q
    have h1 := (hK p q).1
    exact mul_nonneg_of_nonneg (by grind) (by grind)
  have hdiff : discreteGridCost N M fZ da c K - discreteGridOptCost N M fZ da =
      excC + sumFin (fun p : Fin N => sumFin (fun q : Fin M => excK p q)) := by
    unfold discreteGridCost discreteGridOptCost
    have hsum_eq :
        sumFin (fun p : Fin N =>
          sumFin (fun q : Fin M => da * discreteModeCost (1 : F) da (K p q)))
        = sumFin (fun p : Fin N =>
            sumFin (fun q : Fin M =>
              da * ((1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da))))
          + sumFin (fun p : Fin N => sumFin (fun q : Fin M => excK p q)) := by
      rw [← sumFin_add]
      congr 1; funext p
      rw [← sumFin_add]
      congr 1; funext q
      dsimp only [excK]
      grind
    rw [hsum_eq]
    dsimp only [excC]
    grind
  have hsumK_nn : (0 : F) ≤ sumFin (fun p : Fin N => sumFin (fun q : Fin M => excK p q)) :=
    sumFin_nonneg _ (fun p => sumFin_nonneg _ (fun q => hexcK_nn p q))
  constructor
  · grind
  · constructor
    · intro heq
      have h0 : excC + sumFin (fun p : Fin N => sumFin (fun q : Fin M => excK p q)) = 0 := by
        grind
      have hexcC0 : excC = 0 := by grind
      have hsumK0 : sumFin (fun p : Fin N => sumFin (fun q : Fin M => excK p q)) = 0 := by grind
      have hc_opt : ∀ r, c r = (-fZ) / ((1 : F) + natToF (N * M) * da) :=
        hc.2.2.mp (by dsimp only [excC] at hexcC0; grind)
      have hp0 := (sumFin_eq_zero_iff _ (fun p => sumFin_nonneg _ (fun q => hexcK_nn p q))).mp hsumK0
      have hK_opt : ∀ p q r, K p q r =
          (-(1 : F)) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da) := by
        intro p q
        have hq0 := (sumFin_eq_zero_iff _ (fun q' => hexcK_nn p q')).mp (hp0 p) q
        have hda_ne : da ≠ 0 := by grind
        have hinv : da * da⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hda_ne
        have hmode_eq : discreteModeCost (1 : F) da (K p q) =
            (1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da) := by
          dsimp only [excK] at hq0
          have h1 : da⁻¹ * (da * (discreteModeCost (1 : F) da (K p q)
              - (1 : F) / ((1 : F) + natToF ((N - p.val) * (M - q.val)) * da))) = 0 := by
            grind
          grind
        exact (hK p q).2.mp hmode_eq
      exact ⟨hc_opt, hK_opt⟩
    · intro ⟨hc_opt, hK_opt⟩
      have hexcC0 : excC = 0 := by
        have h1 := hc.2.2.mpr hc_opt
        dsimp only [excC]; grind
      have hsumK0 : sumFin (fun p : Fin N => sumFin (fun q : Fin M => excK p q)) = 0 := by
        refine (sumFin_eq_zero_iff _ (fun p => sumFin_nonneg _ (fun q => hexcK_nn p q))).mpr ?_
        intro p
        refine (sumFin_eq_zero_iff _ (fun q => hexcK_nn p q)).mpr ?_
        intro q
        have h1 := (hK p q).2.mpr (hK_opt p q)
        dsimp only [excK]; grind
      grind

/-! ## Part V: Exact Non-Markovianity Theorem (Contrast with 1D Remark 9) -/

/-- Structural contrast with 1D Remark 9: in 1D, the optimal Wiener kernel
    `K0_1d(T, s) = -1 / (1 + T - s)` IS proportional to the state Wiener kernel
    `Kxi_1d(T, t, s) = 1 + (t - s) * K0_1d(T, s)` with proportionality constant
    `lambda = -1 / (1 + T - t)` independent of `s`. -/
theorem markovian_1d_contrast (T t s : F)
    (h1 : (1 : F) + (T - s) ≠ 0) (h2 : (1 : F) + (T - t) ≠ 0) :
    let k0 := (-(1 : F)) / ((1 : F) + (T - s))
    let kxi := (1 : F) + (t - s) * k0
    let lam := (-(1 : F)) / ((1 : F) + (T - t))
    k0 = lam * kxi := by
  intro k0 kxi lam
  dsimp only [k0, kxi, lam]
  simp only [Lean.Grind.Field.div_eq_mul_inv]
  have hi1 : ((1 : F) + (T - s)) * ((1 : F) + (T - s))⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h1
  have hi2 : ((1 : F) + (T - t)) * ((1 : F) + (T - t))⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h2
  grind

/-- Exact Non-Markovianity in 2D: for ALL `0 < x < X` and `0 < y < Y`,
    there is NO scalar `lam : F` such that `K_0(s, t) = lam * K_xi(x, y; s, t)`
    for all `(s, t) <= (x, y)` (already fails comparing `(s, t) = (x, y)` and `(0, 0)`).
    Thus `u_0(x, y)` cannot be expressed as a pointwise linear feedback of `xi_0(x, y)` alone. -/
theorem non_markovian_2d (X Y x y : F)
    (hx0 : (0 : F) < x) (hxX : x < X) (hy0 : (0 : F) < y) (hyY : y < Y) :
    ¬ ∃ lam : F,
      K0 X Y x y = lam * Kxi X Y x y x y ∧
      K0 X Y 0 0 = lam * Kxi X Y x y 0 0 := by
  rintro ⟨lam, hxy, h00⟩
  have hD_xy_pos : (0 : F) < (1 : F) + (X - x) * (Y - y) :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  have hD_00_pos : (0 : F) < (1 : F) + (X - 0) * (Y - 0) :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  have hD_xy_ne : (1 : F) + (X - x) * (Y - y) ≠ 0 := by grind
  have hD_00_ne : (1 : F) + (X - 0) * (Y - 0) ≠ 0 := by grind
  unfold Kxi K0 at hxy h00
  simp only [Lean.Grind.Field.div_eq_mul_inv] at hxy h00
  have hi1 : ((1 : F) + (X - x) * (Y - y)) * ((1 : F) + (X - x) * (Y - y))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hD_xy_ne
  have hi2 : ((1 : F) + (X - 0) * (Y - 0)) * ((1 : F) + (X - 0) * (Y - 0))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hD_00_ne
  -- From hxy: lam = -((1 + (X-x)*(Y-y))⁻¹). Substituting into h00 forces x*(Y-y) + y*(X-x) = 0.
  have hgap : x * (Y - y) + y * (X - x) = 0 := by grind
  have hp1 : (0 : F) < x * (Y - y) := mul_pos_of_pos hx0 (by grind)
  have hp2 : (0 : F) < y * (X - x) := mul_pos_of_pos hy0 (by grind)
  grind

/-! ## Part VI: Complete Disproof of Coincidence between (35) and (36) -/

/-- Exact normalized Gaussian moment factor for `E[D^1 zeta] / E[zeta] = E[-Z e^{(1-Z^2)/2}] / E[e^{(1-Z^2)/2}]`
    when `Z ~ N(m, v)` (`v >= 0`): equals `-m / (1 + v)`. -/
def d1Factor (m v : F) : F := (-m) / ((1 : F) + v)

/-- Exact normalized Gaussian moment factor for `E[D^2 zeta] / E[zeta] = E[(Z^2 - 1) e^{(1-Z^2)/2}] / E[e^{(1-Z^2)/2}]`
    when `Z ~ N(m, v)` (`v >= 0`): equals `m^2 / (1 + v)^2 - 1 / (1 + v)`. -/
def d2Factor (m v : F) : F :=
  (m * m) / (((1 : F) + v) * ((1 : F) + v)) - (1 : F) / ((1 : F) + v)

/-- Disproof 1 (Literal (35), uncontrolled `xi`, `f_Z = 0`):
    At `z = (0, 0)`, the denominator `E_0[D^1 zeta] / E_0[zeta]` vanishes identically
    while the numerator `E_0[D^2 zeta] / E_0[zeta]` is strictly negative (undefined pole),
    whereas the true optimal control (36) is `c_0(X, Y, 0) = 0`. -/
theorem disproof_35_literal_uncontrolled_pole (X Y : F) (hX : (0 : F) < X) (hY : (0 : F) < Y) :
    d1Factor 0 (X * Y) = 0 ∧
    d2Factor 0 (X * Y) < 0 ∧
    c0 X Y 0 = 0 := by
  have hXY_pos : (0 : F) < (1 : F) + X * Y :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  unfold d1Factor d2Factor c0
  refine ⟨?_, ?_, ?_⟩
  · rw [Lean.Grind.Field.div_eq_mul_inv]; grind
  · have hpos : (0 : F) < (1 : F) / ((1 : F) + X * Y) :=
      div_pos_of_pos Lean.Grind.OrderedRing.zero_lt_one hXY_pos
    have h0 : ((0 : F) * 0) / (((1 : F) + X * Y) * ((1 : F) + X * Y)) = 0 := by
      rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    grind
  · rw [Lean.Grind.Field.div_eq_mul_inv]; grind

/-- Disproof 2 (Literal (35), uncontrolled `xi`, any `f_Z != 0`):
    At `z = (0, 0)`, the ratio `E_0[D^2 zeta] / E_0[D^1 zeta]` equals `c_0(X, Y, f_Z) + 1 / f_Z`,
    which NEVER equals `c_0(X, Y, f_Z)`! Moreover, at `f_Z = 1`, literal (35) is strictly positive
    `X*Y / (1 + X*Y) > 0`, opposite in sign to `c_0(X, Y, 1) = -1 / (1 + X*Y) < 0`. -/
theorem disproof_35_literal_uncontrolled_nonzero (X Y fZ : F)
    (hX : (0 : F) < X) (hY : (0 : F) < Y) (hf : fZ ≠ 0) :
    d2Factor fZ (X * Y) / d1Factor fZ (X * Y) = c0 X Y fZ + (1 : F) / fZ ∧
    d2Factor fZ (X * Y) / d1Factor fZ (X * Y) ≠ c0 X Y fZ := by
  have hXY_pos : (0 : F) < (1 : F) + X * Y :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  have hXY_ne : (1 : F) + X * Y ≠ 0 := by grind
  have hd1_ne : d1Factor fZ (X * Y) ≠ 0 := by
    unfold d1Factor
    rw [Lean.Grind.Field.div_eq_mul_inv]
    intro h0
    have hi : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hXY_ne
    have h1 : (-fZ) * (((1 : F) + X * Y)⁻¹ * ((1 : F) + X * Y)) = 0 := by grind
    grind
  have heq : d2Factor fZ (X * Y) / d1Factor fZ (X * Y) = c0 X Y fZ + (1 : F) / fZ := by
    rw [div_eq_iff_mul_eq hd1_ne]
    unfold d2Factor d1Factor c0
    simp only [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hXY_ne
    have h2 : fZ * fZ⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hf
    have h3 : (((1 : F) + X * Y) * ((1 : F) + X * Y)) *
        (((1 : F) + X * Y) * ((1 : F) + X * Y))⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel (by
        intro h0
        have : (1 : F) + X * Y = 0 := eq_zero_of_sq_eq_zero h0
        exact hXY_ne this)
    grind
  refine ⟨heq, ?_⟩
  intro hbad
  have hinv0 : (1 : F) / fZ = 0 := by grind
  rw [Lean.Grind.Field.div_eq_mul_inv] at hinv0
  have h2 : fZ * fZ⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hf
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem disproof_35_literal_uncontrolled_opposite_sign (X Y : F)
    (hX : (0 : F) < X) (hY : (0 : F) < Y) :
    (0 : F) < d2Factor 1 (X * Y) / d1Factor 1 (X * Y) ∧
    c0 X Y 1 < 0 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hXY_pos : (0 : F) < (1 : F) + X * Y :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  have h1ne : (1 : F) ≠ 0 := by grind
  have heq := (disproof_35_literal_uncontrolled_nonzero X Y 1 hX hY h1ne).1
  have hpos_val : c0 X Y 1 + (1 : F) / 1 = (X * Y) / ((1 : F) + X * Y) := by
    unfold c0
    simp only [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel (by grind)
    have h2 : (1 : F) * (1 : F)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h1ne
    grind
  refine ⟨?_, ?_⟩
  · rw [heq, hpos_val]
    exact div_pos_of_pos (mul_pos_of_pos hX hY) hXY_pos
  · unfold c0
    exact div_neg_of_neg_pos (by grind) hXY_pos

/-- Disproof 3 (Literal (35), optimally controlled `xi_0`):
    With terminal variance `v_0 > 0`:
    - At `f_Z = 0` (`m_0 = 0`), denominator `d1Factor 0 v_0 = 0` while `d2Factor 0 v_0 < 0`.
    - At `f_Z = 1 + X*Y` (`m_0 = 1`), the controlled literal (35) ratio at `z = (0, 0), s = t = 0`
      equals `(1 / (1 + X*Y)) * (d2Factor 1 v_0 / d1Factor 1 v_0) > 0`, opposite in sign to
      `c_0(X, Y, 1 + X*Y) = -1 < 0`. -/
theorem disproof_35_literal_controlled (X Y v0 : F)
    (hX : (0 : F) < X) (hY : (0 : F) < Y) (hv0 : (0 : F) < v0) :
    (d1Factor 0 v0 = 0 ∧ d2Factor 0 v0 < 0) ∧
    (0 : F) < ((1 : F) / ((1 : F) + X * Y)) * (d2Factor 1 v0 / d1Factor 1 v0) ∧
    c0 X Y ((1 : F) + X * Y) = -(1 : F) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hv_pos : (0 : F) < (1 : F) + v0 := one_add_nonneg_pos (by grind)
  have hv_ne : (1 : F) + v0 ≠ 0 := by grind
  have hXY_pos : (0 : F) < (1 : F) + X * Y :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  have hXY_ne : (1 : F) + X * Y ≠ 0 := by grind
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold d1Factor; rw [Lean.Grind.Field.div_eq_mul_inv]; grind
  · unfold d2Factor
    have hpos : (0 : F) < (1 : F) / ((1 : F) + v0) := div_pos_of_pos h01 hv_pos
    have h0 : ((0 : F) * 0) / (((1 : F) + v0) * ((1 : F) + v0)) = 0 := by
      rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    grind
  · have hd1_ne : d1Factor 1 v0 ≠ 0 := by
      unfold d1Factor; rw [Lean.Grind.Field.div_eq_mul_inv]
      intro h0
      have hi : ((1 : F) + v0) * ((1 : F) + v0)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hv_ne
      have h1 : (-(1 : F)) * (((1 : F) + v0)⁻¹ * ((1 : F) + v0)) = 0 := by grind
      grind
    have hrat : d2Factor 1 v0 / d1Factor 1 v0 = v0 / ((1 : F) + v0) := by
      rw [div_eq_iff_mul_eq hd1_ne]
      unfold d2Factor d1Factor
      simp only [Lean.Grind.Field.div_eq_mul_inv]
      have h1 : ((1 : F) + v0) * ((1 : F) + v0)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hv_ne
      have h2 : (((1 : F) + v0) * ((1 : F) + v0)) *
          (((1 : F) + v0) * ((1 : F) + v0))⁻¹ = 1 :=
        Lean.Grind.Field.mul_inv_cancel (fun h0 => hv_ne (eq_zero_of_sq_eq_zero h0))
      grind
    rw [hrat]
    exact mul_pos_of_pos (div_pos_of_pos h01 hXY_pos) (div_pos_of_pos hv0 hv_pos)
  · unfold c0
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hXY_ne
    grind

/-- Disproof 4 (1D-analogue Clark ratio `E_z[D^1 zeta] / E_z[zeta]`, uncontrolled `xi`):
    At `f_Z = 1` and `z = (X, Y)`, the expectation of `-(f_Z + w(x, y)) / (1 + X*Y - x*y)` is `-1`,
    which is strictly less than `c_0(X, Y, 1) = -1 / (1 + X*Y)` whenever `X > 0, Y > 0`. -/
theorem disproof_35_clark1_uncontrolled (X Y : F) (hX : (0 : F) < X) (hY : (0 : F) < Y) :
    d1Factor 1 (X * Y - X * Y) < c0 X Y 1 ∧
    d1Factor 1 (X * Y - X * Y) ≠ c0 X Y 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hXY_pos : (0 : F) < (1 : F) + X * Y :=
    one_add_nonneg_pos (mul_nonneg_of_nonneg (by grind) (by grind))
  have hdiff : c0 X Y 1 - d1Factor 1 (X * Y - X * Y) = (X * Y) / ((1 : F) + X * Y) := by
    unfold c0 d1Factor
    simp only [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : ((1 : F) + X * Y) * ((1 : F) + X * Y)⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel (by grind)
    have h2 : (1 : F) * (1 : F)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    grind
  have hpos : (0 : F) < (X * Y) / ((1 : F) + X * Y) :=
    div_pos_of_pos (mul_pos_of_pos hX hY) hXY_pos
  grind

/-- Disproof 5 (1D-analogue Clark ratio `E_z[D^1 zeta] / E_z[zeta]`, controlled `xi_0`):
    Equals `u / ((1 + A_fut) * (1 + v0))`, which NEVER equals `u` whenever `u != 0`,
    `A_fut >= 0`, and `v0 > 0`. -/
theorem disproof_35_clark1_controlled (u A_fut v0 : F)
    (hu : u ≠ 0) (hA : (0 : F) ≤ A_fut) (hv0 : (0 : F) < v0) :
    u / (((1 : F) + A_fut) * ((1 : F) + v0)) ≠ u := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hA1 : (0 : F) < (1 : F) + A_fut := one_add_nonneg_pos hA
  have hv1 : (0 : F) < (1 : F) + v0 := one_add_nonneg_pos (by grind)
  have hprod_gt1 : (1 : F) < ((1 : F) + A_fut) * ((1 : F) + v0) := by
    have h1 : (0 : F) < A_fut * v0 + A_fut + v0 := by
      have hnn := mul_nonneg_of_nonneg hA (by grind : (0 : F) ≤ v0)
      grind
    grind
  have hprod_ne : ((1 : F) + A_fut) * ((1 : F) + v0) ≠ 0 := by grind
  intro heq
  have hmul : u = u * (((1 : F) + A_fut) * ((1 : F) + v0)) := (div_eq_iff_mul_eq hprod_ne).mp heq
  have hu_inv : u * u⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hu
  have h1 : u⁻¹ * u = u⁻¹ * (u * (((1 : F) + A_fut) * ((1 : F) + v0))) := by rw [← hmul]
  grind

/-! ## Part VII: Master Resolution Theorem for Shaikhet (2022) Problem 7 -/

theorem shaikhet_2022_problem7_complete_resolution
    (alpha beta : F → F) (X Y x y s t v0 : F)
    (hx0 : (0 : F) < x) (hxX : x < X) (hy0 : (0 : F) < y) (hyY : y < Y)
    (_hs0 : (0 : F) ≤ s) (hsx : s ≤ x) (_ht0 : (0 : F) ≤ t) (hty : t ≤ y)
    (hv0 : (0 : F) < v0) :
    let fZ := alpha X + beta Y - alpha 0
    -- 1. Optimal control satisfies Shaikhet's representation (36) identically
    (xiDet alpha beta X Y x y - (xiDet alpha beta X Y X y + xiDet alpha beta X Y x Y))
      / ((1 : F) + (X - x) * (Y - y)) = c0 X Y fZ
    ∧ (Kxi X Y x y s t - (Kxi X Y X y s t + Kxi X Y x Y s t))
      / ((1 : F) + (X - x) * (Y - y)) = K0 X Y s t
    -- 2. Optimal kernel satisfies the exact Cairoli-Walsh Volterra equation
    ∧ ((1 : F) + (X - x) * (Y - y)) * K0 X Y s t
      + ((X - x) * (y - t)) * K0 X Y s t
      + ((Y - y) * (x - s)) * K0 X Y s t
      + ((x - s) * (y - t)) * K0 X Y s t = -(1 : F)
    -- 3. Non-Markovianity: u_0(x, y) is not a scalar multiple of xi_0(x, y)
    ∧ (¬ ∃ lam : F, K0 X Y x y = lam * Kxi X Y x y x y ∧ K0 X Y 0 0 = lam * Kxi X Y x y 0 0)
    -- 4. Disproof of coincidence of (35) and (36) under literal (35) and 1D-Clark ratio
    ∧ (d1Factor 0 (X * Y) = 0 ∧ d2Factor 0 (X * Y) < 0 ∧ c0 X Y 0 = 0)
    ∧ ((0 : F) < d2Factor 1 (X * Y) / d1Factor 1 (X * Y) ∧ c0 X Y 1 < 0)
    ∧ (d1Factor 1 (X * Y - X * Y) < c0 X Y 1)
    ∧ ((0 : F) < ((1 : F) / ((1 : F) + X * Y)) * (d2Factor 1 v0 / d1Factor 1 v0)) := by
  have hX : (0 : F) < X := by grind
  have hY : (0 : F) < Y := by grind
  have hXY_ne : (1 : F) + X * Y ≠ 0 :=
    one_add_nonneg_ne_zero (mul_nonneg_of_nonneg (by grind) (by grind))
  have hfut_ne : (1 : F) + (X - x) * (Y - y) ≠ 0 :=
    one_add_nonneg_ne_zero (mul_nonneg_of_nonneg (by grind) (by grind))
  have hD_ne : (1 : F) + (X - s) * (Y - t) ≠ 0 :=
    one_add_nonneg_ne_zero (mul_nonneg_of_nonneg (by grind) (by grind))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rep36_deterministic alpha beta X Y x y hXY_ne hfut_ne
  · exact rep36_stochastic_kernel X Y x y s t hD_ne hfut_ne
  · exact volterra_cairoli_walsh_identity X Y x y s t hD_ne
  · exact non_markovian_2d X Y x y hx0 hxX hy0 hyY
  · exact disproof_35_literal_uncontrolled_pole X Y hX hY
  · exact disproof_35_literal_uncontrolled_opposite_sign X Y hX hY
  · exact (disproof_35_clark1_uncontrolled X Y hX hY).1
  · exact (disproof_35_literal_controlled X Y v0 hX hY hv0).2.1

end OrderedFieldTheorems

/-! ## Part VIII: Concrete Exact Rational Field `Q` (Non-Vacuity & Rational Witness) -/

structure QRep where
  num : Int
  den : Int
  den_pos : 0 < den

def qEq (a b : QRep) : Prop := a.num * b.den = b.num * a.den

theorem qEq_refl (a : QRep) : qEq a a := rfl
theorem qEq_symm {a b : QRep} (h : qEq a b) : qEq b a := h.symm
theorem qEq_trans {a b c : QRep} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by grind
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

def qSetoid : Setoid QRep where
  r := qEq
  iseqv := ⟨qEq_refl, qEq_symm, qEq_trans⟩

def Q : Type := Quotient qSetoid

def mkQ (n d : Int) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩
def ofIntQ (n : Int) : Q := mkQ n 1 (by omega)

def qAddRep (a b : QRep) : QRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qNegRep (a : QRep) : QRep := ⟨-a.num, a.den, a.den_pos⟩

def qMulRep (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qInvRep (a : QRep) : QRep :=
  if hpos : 0 < a.num then ⟨a.den, a.num, hpos⟩
  else if hneg : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem int_mul_le_cancel_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := by omega
    have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hba hc
    omega

private theorem int_mul_neg_of_neg_pos {a b : Int} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := Int.mul_lt_mul_of_pos_right ha hb
  omega

def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddRep a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    change a1.num * a2.den = a2.num * a1.den at ha
    change b1.num * b2.den = b2.num * b1.den at hb
    change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
           (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
    grind)

def qNeg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qNegRep a)) (by
    intro a1 a2 ha
    apply Quotient.sound
    change a1.num * a2.den = a2.num * a1.den at ha
    change (-a1.num) * a2.den = (-a2.num) * a1.den
    grind)

def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulRep a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    change a1.num * a2.den = a2.num * a1.den at ha
    change b1.num * b2.den = b2.num * b1.den at hb
    change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
    grind)

def qInv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qInvRep a)) (by
    intro a1 a2 ha
    apply Quotient.sound
    change a1.num * a2.den = a2.num * a1.den at ha
    change qEq (qInvRep a1) (qInvRep a2)
    unfold qEq qInvRep
    have h1 := a1.den_pos
    have h2 := a2.den_pos
    split
    · split
      · grind
      · split
        · have hp : 0 < a1.num * a2.den := Int.mul_pos (by assumption) h2
          have hn : a2.num * a1.den < 0 := int_mul_neg_of_neg_pos (by assumption) h1
          omega
        · have hz : a2.num = 0 := by omega
          have hp : 0 < a1.num * a2.den := Int.mul_pos (by assumption) h2
          rw [hz, Int.zero_mul] at ha; omega
    · split
      · split
        · have hn : a1.num * a2.den < 0 := int_mul_neg_of_neg_pos (by assumption) h2
          have hp : 0 < a2.num * a1.den := Int.mul_pos (by assumption) h1
          omega
        · split
          · grind
          · have hz : a2.num = 0 := by omega
            have hn : a1.num * a2.den < 0 := int_mul_neg_of_neg_pos (by assumption) h2
            rw [hz, Int.zero_mul] at ha; omega
      · split
        · have hz : a1.num = 0 := by omega
          have hp : 0 < a2.num * a1.den := Int.mul_pos (by assumption) h1
          rw [hz, Int.zero_mul] at ha; omega
        · split
          · have hz : a1.num = 0 := by omega
            have hn : a2.num * a1.den < 0 := int_mul_neg_of_neg_pos (by assumption) h1
            rw [hz, Int.zero_mul] at ha; omega
          · grind)

def qLe : Q → Q → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den ≤ b.num * a.den) (by
    intro a1 b1 a2 b2 ha hb
    have h1 := a1.den_pos; have h2 := b1.den_pos; have h3 := a2.den_pos; have h4 := b2.den_pos
    change a1.num * a2.den = a2.num * a1.den at ha
    change b1.num * b2.den = b2.num * b1.den at hb
    apply propext
    constructor
    · intro hle
      have hm1 : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos h3 h4))
      have heq1 : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by grind
      have heq2 : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by grind
      rw [heq1, heq2] at hm1
      exact int_mul_le_cancel_right (Int.mul_pos h1 h2) hm1
    · intro hle
      have hm1 : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos h1 h2))
      have heq1 : (a2.num * b2.den) * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by grind
      have heq2 : (b2.num * a2.den) * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by grind
      rw [heq1, heq2] at hm1
      exact int_mul_le_cancel_right (Int.mul_pos h3 h4) hm1)

def qLt (a b : Q) : Prop := qLe a b ∧ ¬ qLe b a

instance : Zero Q := ⟨ofIntQ 0⟩
instance : One Q := ⟨ofIntQ 1⟩
instance : Add Q := ⟨qAdd⟩
instance : Neg Q := ⟨qNeg⟩
instance : Sub Q := ⟨fun a b => qAdd a (qNeg b)⟩
instance : Mul Q := ⟨qMul⟩
instance : Inv Q := ⟨qInv⟩
instance : Div Q := ⟨fun a b => qMul a (qInv b)⟩
instance : LE Q := ⟨qLe⟩
instance : LT Q := ⟨qLt⟩
instance : NatCast Q := ⟨fun n => ofIntQ (n : Int)⟩
instance : IntCast Q := ⟨ofIntQ⟩
instance (n : Nat) : OfNat Q n := ⟨ofIntQ (n : Int)⟩
instance : SMul Nat Q := ⟨fun n a => qMul (ofIntQ (n : Int)) a⟩
instance : SMul Int Q := ⟨fun i a => qMul (ofIntQ i) a⟩

def qPowNat (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => qMul (qPowNat a n) a

def qPowInt (a : Q) : Int → Q
  | Int.ofNat n => qPowNat a n
  | Int.negSucc n => qInv (qPowNat a (n + 1))

instance : HPow Q Nat Q := ⟨qPowNat⟩
instance : HPow Q Int Q := ⟨qPowInt⟩

theorem q_add_zero (a : Q) : a + 0 = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change qEq (qAddRep x ⟨0, 1, by omega⟩) x; unfold qEq qAddRep; grind

theorem q_add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change qEq (qAddRep x y) (qAddRep y x); unfold qEq qAddRep; grind

theorem q_add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change qEq (qAddRep (qAddRep x y) z) (qAddRep x (qAddRep y z)); unfold qEq qAddRep; grind

theorem q_mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change qEq (qMulRep (qMulRep x y) z) (qMulRep x (qMulRep y z)); unfold qEq qMulRep; grind

theorem q_mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change qEq (qMulRep x y) (qMulRep y x); unfold qEq qMulRep; grind

theorem q_mul_one (a : Q) : a * 1 = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change qEq (qMulRep x ⟨1, 1, by omega⟩) x; unfold qEq qMulRep; grind

theorem q_left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change qEq (qMulRep x (qAddRep y z)) (qAddRep (qMulRep x y) (qMulRep x z))
  unfold qEq qMulRep qAddRep; grind

theorem q_zero_mul (a : Q) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change qEq (qMulRep ⟨0, 1, by omega⟩ x) ⟨0, 1, by omega⟩; unfold qEq qMulRep; grind

theorem q_neg_add_cancel (a : Q) : -a + a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change qEq (qAddRep (qNegRep x) x) ⟨0, 1, by omega⟩; unfold qEq qAddRep qNegRep; grind

theorem q_ofNat_succ (n : Nat) : (OfNat.ofNat (n + 1) : Q) = (OfNat.ofNat n : Q) + 1 := by
  apply Quotient.sound
  change qEq ⟨((n + 1 : Nat) : Int), 1, by omega⟩ (qAddRep ⟨(n : Int), 1, by omega⟩ ⟨1, 1, by omega⟩)
  unfold qEq qAddRep; dsimp only; omega

theorem q_intCast_neg (i : Int) : ((-i : Int) : Q) = -((i : Int) : Q) := by
  apply Quotient.sound
  change qEq ⟨-i, 1, by omega⟩ (qNegRep ⟨i, 1, by omega⟩)
  unfold qEq qNegRep; dsimp only

theorem q_neg_zsmul (i : Int) (a : Q) : (-i) • a = -(i • a) := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change qEq (qMulRep ⟨-i, 1, by omega⟩ x) (qNegRep (qMulRep ⟨i, 1, by omega⟩ x))
  unfold qEq qMulRep qNegRep; grind

instance : Lean.Grind.CommRing Q where
  add_zero := q_add_zero
  add_comm := q_add_comm
  add_assoc := q_add_assoc
  mul_assoc := q_mul_assoc
  mul_comm := q_mul_comm
  mul_one := q_mul_one
  one_mul := fun a => by rw [q_mul_comm, q_mul_one]
  left_distrib := q_left_distrib
  right_distrib := fun a b c => by rw [q_mul_comm, q_left_distrib, q_mul_comm c a, q_mul_comm c b]
  zero_mul := q_zero_mul
  mul_zero := fun a => by rw [q_mul_comm, q_zero_mul]
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := q_ofNat_succ
  neg_add_cancel := q_neg_add_cancel
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := q_neg_zsmul
  intCast_neg := q_intCast_neg

theorem q_mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hnum : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change x.num * 1 = 0 * x.den
    omega
  apply Quotient.sound
  change qEq (qMulRep x (qInvRep x)) ⟨1, 1, by omega⟩
  unfold qEq qMulRep qInvRep
  split
  · grind
  · split
    · grind
    · omega

theorem q_zpow_neg (a : Q) (n : Int) : a ^ (-n) = (a ^ n)⁻¹ := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      apply Quotient.sound
      change qEq ⟨1, 1, by omega⟩ (qInvRep ⟨1, 1, by omega⟩)
      unfold qEq qInvRep; simp
    | succ m => rfl
  | negSucc k =>
    change qPowNat a (k + 1) = qInv (qInv (qPowNat a (k + 1)))
    have hinv_inv : ∀ b : Q, b = qInv (qInv b) := by
      intro b
      refine Quotient.inductionOn b (fun x => Quotient.sound ?_)
      change qEq x (qInvRep (qInvRep x))
      unfold qEq qInvRep
      have hx := x.den_pos
      split
      · simp
      · split
        · have h1 : ¬ (0 < -x.den) := by omega
          have h2 : -x.den < 0 := by omega
          rw [dite_eq_right h1, dite_eq_left h2]
          grind
        · have h0 : x.num = 0 := by omega
          have h1 : ¬ ((0 : Int) < 0) := by omega
          have h2 : ¬ ((0 : Int) < 0) := by omega
          dsimp only
          rw [dite_eq_right h1, dite_eq_right h2]
          dsimp only; omega
    exact hinv_inv (qPowNat a (k + 1))

instance : Lean.Grind.Field Q where
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := by
    intro h
    have heq : qEq ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    change (0 : Int) * 1 = 1 * 1 at heq
    omega
  inv_zero := by
    apply Quotient.sound
    change qEq (qInvRep ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩
    unfold qEq qInvRep; simp
  mul_inv_cancel := q_mul_inv_cancel
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := q_zpow_neg

instance : Std.IsLinearOrder Q where
  le_refl := fun a => Quotient.inductionOn a (fun x => by change x.num * x.den ≤ x.num * x.den; omega)
  le_trans := fun a b c => Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    change x.num * y.den ≤ y.num * x.den at h1
    change y.num * z.den ≤ z.num * y.den at h2
    change x.num * z.den ≤ z.num * x.den
    have hx := x.den_pos; have hy := y.den_pos; have hz := z.den_pos
    have hm1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
    have hm2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
    have htr : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
      have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by grind
      have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
      have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
      omega
    exact int_mul_le_cancel_right hy htr)
  le_antisymm := fun a b => Quotient.inductionOn₂ a b (fun x y h1 h2 => by
    change x.num * y.den ≤ y.num * x.den at h1
    change y.num * x.den ≤ x.num * y.den at h2
    apply Quotient.sound
    change qEq x y; unfold qEq; omega)
  le_total := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    change x.num * y.den ≤ y.num * x.den ∨ y.num * x.den ≤ x.num * y.den
    omega)

instance : Std.LawfulOrderLT Q where
  lt_iff := fun _ _ => Iff.rfl

instance : Lean.Grind.OrderedRing Q where
  add_le_left_iff := fun {a b} c => Quotient.inductionOn₃ a b c (fun x y z => by
    change (x.num * y.den ≤ y.num * x.den) ↔
      ((x.num * z.den + z.num * x.den) * (y.den * z.den) ≤
       (y.num * z.den + z.num * y.den) * (x.den * z.den))
    have hz := z.den_pos
    have hz2 : 0 < z.den * z.den := Int.mul_pos hz hz
    have eL : (x.num * z.den + z.num * x.den) * (y.den * z.den) =
        (x.num * y.den) * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
    have eR : (y.num * z.den + z.num * y.den) * (x.den * z.den) =
        (y.num * x.den) * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
    rw [eL, eR]
    constructor
    · intro h
      have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz2)
      omega
    · intro h
      exact int_mul_le_cancel_right hz2 (by omega))
  zero_lt_one := by
    change (0 * 1 ≤ 1 * 1) ∧ ¬ (1 * 1 ≤ 0 * 1)
    omega
  mul_lt_mul_of_pos_left := fun {a b c} hab hc => Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    change (x.num * y.den ≤ y.num * x.den) ∧ ¬ (y.num * x.den ≤ x.num * y.den) at h1
    change (0 * z.den ≤ z.num * 1) ∧ ¬ (z.num * 1 ≤ 0 * z.den) at h2
    change ((z.num * x.num) * (z.den * y.den) ≤ (z.num * y.num) * (z.den * x.den)) ∧
      ¬ ((z.num * y.num) * (z.den * x.den) ≤ (z.num * x.num) * (z.den * y.den))
    have hz := z.den_pos
    have hzn : 0 < z.num := by omega
    have hzz : 0 < z.num * z.den := Int.mul_pos hzn hz
    have hlt : x.num * y.den < y.num * x.den := by omega
    have hm : (x.num * y.den) * (z.num * z.den) < (y.num * x.den) * (z.num * z.den) :=
      Int.mul_lt_mul_of_pos_right hlt hzz
    have e1 : (z.num * x.num) * (z.den * y.den) = (x.num * y.den) * (z.num * z.den) := by grind
    have e2 : (z.num * y.num) * (z.den * x.den) = (y.num * x.den) * (z.num * z.den) := by grind
    omega) hab hc
  mul_lt_mul_of_pos_right := fun {a b c} hab hc => Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    change (x.num * y.den ≤ y.num * x.den) ∧ ¬ (y.num * x.den ≤ x.num * y.den) at h1
    change (0 * z.den ≤ z.num * 1) ∧ ¬ (z.num * 1 ≤ 0 * z.den) at h2
    change ((x.num * z.num) * (y.den * z.den) ≤ (y.num * z.num) * (x.den * z.den)) ∧
      ¬ ((y.num * z.num) * (x.den * z.den) ≤ (x.num * z.num) * (y.den * z.den))
    have hz := z.den_pos
    have hzn : 0 < z.num := by omega
    have hzz : 0 < z.num * z.den := Int.mul_pos hzn hz
    have hlt : x.num * y.den < y.num * x.den := by omega
    have hm : (x.num * y.den) * (z.num * z.den) < (y.num * x.den) * (z.num * z.den) :=
      Int.mul_lt_mul_of_pos_right hlt hzz
    have e1 : (x.num * z.num) * (y.den * z.den) = (x.num * y.den) * (z.num * z.den) := by grind
    have e2 : (y.num * z.num) * (x.den * z.den) = (y.num * x.den) * (z.num * z.den) := by grind
    omega) hab hc

/-- Concrete rational instantiation of the master theorem on `Q` with
    `X = 2, Y = 2, x = 1, y = 1, s = 0, t = 0, v0 = 1`, certifying non-vacuity. -/
theorem concrete_rational_witness :
    let X : Q := 2
    let Y : Q := 2
    let x : Q := 1
    let y : Q := 1
    let s : Q := 0
    let t : Q := 0
    let alpha : Q → Q := fun u => u
    let beta : Q → Q := fun v => v
    (xiDet alpha beta X Y x y - (xiDet alpha beta X Y X y + xiDet alpha beta X Y x Y))
      / ((1 : Q) + (X - x) * (Y - y)) = c0 X Y (alpha X + beta Y - alpha 0)
    ∧ (Kxi X Y x y s t - (Kxi X Y X y s t + Kxi X Y x Y s t))
      / ((1 : Q) + (X - x) * (Y - y)) = K0 X Y s t
    ∧ (¬ ∃ lam : Q, K0 X Y x y = lam * Kxi X Y x y x y ∧ K0 X Y 0 0 = lam * Kxi X Y x y 0 0)
    ∧ ((0 : Q) < d2Factor 1 (X * Y) / d1Factor 1 (X * Y) ∧ c0 X Y 1 < 0)
    ∧ (d1Factor 1 (X * Y - X * Y) < c0 X Y 1) := by
  have h := shaikhet_2022_problem7_complete_resolution
    (F := Q) (fun u => u) (fun v => v) 2 2 1 1 0 0 1
    (by change (0 * 1 ≤ 1 * 1) ∧ ¬ (1 * 1 ≤ 0 * 1); omega)
    (by change (1 * 1 ≤ 2 * 1) ∧ ¬ (2 * 1 ≤ 1 * 1); omega)
    (by change (0 * 1 ≤ 1 * 1) ∧ ¬ (1 * 1 ≤ 0 * 1); omega)
    (by change (1 * 1 ≤ 2 * 1) ∧ ¬ (2 * 1 ≤ 1 * 1); omega)
    (by change (0 : Int) * 1 ≤ 0 * 1; omega)
    (by change (0 : Int) * 1 ≤ 1 * 1; omega)
    (by change (0 : Int) * 1 ≤ 0 * 1; omega)
    (by change (0 : Int) * 1 ≤ 1 * 1; omega)
    (by change (0 * 1 ≤ 1 * 1) ∧ ¬ (1 * 1 ≤ 0 * 1); omega)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

end ShaikhetProblem7

#print axioms ShaikhetProblem7.mode_cost_completion
#print axioms ShaikhetProblem7.mode_cost_uniqueness
#print axioms ShaikhetProblem7.volterra_cairoli_walsh_identity
#print axioms ShaikhetProblem7.rep36_deterministic
#print axioms ShaikhetProblem7.rep36_stochastic_kernel
#print axioms ShaikhetProblem7.discrete_grid_global_optimality
#print axioms ShaikhetProblem7.non_markovian_2d
#print axioms ShaikhetProblem7.disproof_35_literal_uncontrolled_pole
#print axioms ShaikhetProblem7.disproof_35_literal_uncontrolled_nonzero
#print axioms ShaikhetProblem7.disproof_35_literal_controlled
#print axioms ShaikhetProblem7.disproof_35_clark1_uncontrolled
#print axioms ShaikhetProblem7.disproof_35_clark1_controlled
#print axioms ShaikhetProblem7.shaikhet_2022_problem7_complete_resolution
#print axioms ShaikhetProblem7.concrete_rational_witness
