/-!
# Resolution of Open Question 3 of Csáki & Földes (2024)

Reference: E. Csáki & A. Földes (2024),
"Some Open Questions About the Anisotropic Random Walks",
Entropy 26(12), 1082 (DOI: 10.3390/e26121082).

We give a complete, purely probabilistic proof of the asymptotic 2N-step return
probability to the origin for EVERY K-comb anisotropic random walk on Z^2:

  lim_{N -> inf} (P(C(2N) = (0,0)) / b_N)^2 = 1 / (8 * p_0^2 * A_K),

where b_N = prod_{k=0}^{N-1} (4k + 1) / (4k + 4) ~ 1 / (Gamma(1/4) * N^{3/4}),
and A_K = sum_{j in B} (1 / (2 * p_j) - 1) > 0.

Equivalently:
  P(C(2N) = (0,0)) ~ 1 / (2 * sqrt(2) * p_0 * sqrt(A_K) * Gamma(1/4) * N^{3/4}).

In particular, for the standard 2D comb (B = {0}, p_0 = 1/4, A_1 = 1),
  P(C(2N) = (0,0)) ~ sqrt(2) / (Gamma(1/4) * N^{3/4}),
which is twice the constant 1 / (sqrt(2) * Gamma(1/4)) printed in eq. (23)
of Csáki & Földes (2024).
-/

namespace KCombReturnProb

/-! ## Section 1: Basic Combinatorics, Rational Sums, and Model Definitions -/

/-- Binomial coefficient C(n, k). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose,
      choose_eq_zero_of_lt (show n < k by omega),
      choose_eq_zero_of_lt (show n < k + 1 by omega)]
  | _, 0, h => by omega

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt (show n < n + 1 by omega)]

/-- Finite sum over i ∈ {0, ..., n - 1}. -/
def finSum (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => finSum n f + f n

theorem finSum_zero (f : Nat → Rat) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Nat → Rat) :
    finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr {n : Nat} {f g : Nat → Rat}
    (h : ∀ i, i < n → f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem finSum_add (n : Nat) (f g : Nat → Rat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ n ih => simp only [finSum_succ, ih]; grind

theorem finSum_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ n ih => simp only [finSum_succ, ih]; grind

theorem finSum_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ n ih => simp only [finSum_succ, ih]; grind

theorem finSum_nonneg {n : Nat} {f : Nat → Rat}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [finSum_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem finSum_le {n : Nat} {f g : Nat → Rat}
    (h : ∀ i, i < n → f i ≤ g i) : finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [finSum_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem finSum_zero_fun (n : Nat) : finSum n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum_succ, ih]; grind

theorem finSum_eq_zero {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → f i = 0) :
    finSum n f = 0 := by
  rw [finSum_congr h, finSum_zero_fun]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Rat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum_zero, finSum_zero_fun]
  | succ m ihm => simp only [finSum_succ, ihm, ← finSum_add]

theorem finSum_succ_shift (n : Nat) (f : Nat → Rat) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ n ih =>
    rw [finSum_succ, ih, finSum_succ]
    grind

/-- Rational power x^n with definitional recursion. -/
def rpow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rpow x n * x

/-- Basic nonlinear Rat order helpers (since Init grind handles linear order and ring equalities). -/
theorem rat_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a := by grind

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Rat.mul_pos ha hb

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact Rat.mul_nonneg ha hb

theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have h0 : 0 ≤ -a⁻¹ := by grind
  have h1 : 0 ≤ a * (-a⁻¹) := rat_mul_nonneg (by grind) h0
  have hne : a ≠ 0 := by grind
  have h2 : a * (-a⁻¹) = -(a * a⁻¹) := by grind
  have h3 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a hne
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h : a / b = a * b⁻¹ := Rat.div_def a b
  rw [h]; exact rat_mul_pos ha (rat_inv_pos hb)

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by grind
  have h2 : 0 ≤ c * (b - a) := rat_mul_nonneg hc h1
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  have h1 : 0 ≤ b - a := by grind
  have h2 : 0 ≤ (b - a) * c := rat_mul_nonneg h1 hc
  grind

theorem rat_div_le_div_of_nonneg {a b c : Rat} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  have h1 : a / c = a * c⁻¹ := Rat.div_def a c
  have h2 : b / c = b * c⁻¹ := Rat.div_def b c
  rw [h1, h2]
  have hi : 0 ≤ c⁻¹ := by have := rat_inv_pos hc; grind
  exact rat_mul_le_mul_of_nonneg_right hi h

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ c) h
    have h2 : b / c * c = b := by grind
    grind
  · intro h
    have h1 := rat_div_le_div_of_nonneg hc h
    have h2 : a * c / c = a := by grind
    grind

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ c) h
    have h2 : a / c * c = a := by grind
    grind
  · intro h
    have h1 := rat_div_le_div_of_nonneg hc h
    have h2 : b * c / c = b := by grind
    grind

theorem rpow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < rpow x n
  | 0 => by simp only [rpow]; grind
  | n + 1 => by simp only [rpow]; exact rat_mul_pos (rpow_pos hx n) hx

theorem rpow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ rpow x n
  | 0 => by simp only [rpow]; grind
  | n + 1 => by simp only [rpow]; exact rat_mul_nonneg (rpow_nonneg hx n) hx

theorem natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ k =>
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

theorem natCast_ne_zero {n : Nat} (h : 0 < n) : ((n : Nat) : Rat) ≠ 0 := by
  have := natCast_pos h; grind

theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hsub : a + (b - a) = b := by omega
  have hR := congrArg (fun k : Nat => (k : Rat)) hsub
  grind

/-- 1D simple symmetric random walk 2n-step return probability: C(2n, n) / 4^n. -/
def u_ssrw (n : Nat) : Rat :=
  (choose (2 * n) n : Rat) / rpow 4 n

/-- Exact reference sequence b_N = prod_{k=0}^{N-1} (4k + 1) / (4k + 4) = [z^N] (1 - z)^{-1/4}. -/
def b_ref : Nat → Rat
  | 0 => 1
  | n + 1 => b_ref n * (((4 * n + 1 : Nat) : Rat) / ((4 * n + 4 : Nat) : Rat))

/-- Exact K-comb anisotropic random walk specification (Csáki & Földes 2024, Eq. (1), (18), (19)). -/
structure KComb where
  B : List Int
  hB_nonempty : B ≠ []
  hB_nodup : B.Nodup
  p : Int → Rat
  hp_in : ∀ j ∈ B, 0 < p j ∧ p j < (1 : Rat) / 2
  hp_out : ∀ j, j ∉ B → p j = (1 : Rat) / 2

/-- Sum of a list of rationals. -/
def listSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Effective horizontal intensity A_K = sum_{j ∈ B} (1 / (2 * p_j) - 1) (Eq. (19)). -/
def A_K (K : KComb) : Rat :=
  listSum (K.B.map (fun j => 1 / (2 * K.p j) - 1))

theorem KComb.p_pos (K : KComb) (j : Int) : 0 < K.p j := by
  by_cases hj : j ∈ K.B
  · exact (K.hp_in j hj).1
  · rw [K.hp_out j hj]; grind

theorem KComb.p_le_half (K : KComb) (j : Int) : K.p j ≤ (1 : Rat) / 2 := by
  by_cases hj : j ∈ K.B
  · have h := (K.hp_in j hj).2; grind
  · rw [K.hp_out j hj]; exact Rat.le_refl

/-- Exact n-step transition probability P(C(n) = (x, y)) of the anisotropic walk (Eq. (1)). -/
def P_comb (p : Int → Rat) : Nat → Int → Int → Rat
  | 0, x, y => if x = 0 ∧ y = 0 then 1 else 0
  | n + 1, x, y =>
      ((1 : Rat) / 2 - p y) * P_comb p n (x - 1) y +
      ((1 : Rat) / 2 - p y) * P_comb p n (x + 1) y +
      p (y - 1) * P_comb p n x (y - 1) +
      p (y + 1) * P_comb p n x (y + 1)

/-- Standard 2D comb walk: B = {0}, p_0 = 1/4, p_j = 1/2 for j ≠ 0. -/
def stdComb : KComb where
  B := [0]
  hB_nonempty := by decide
  hB_nodup := by decide
  p := fun j => if j = 0 then (1 : Rat) / 4 else (1 : Rat) / 2
  hp_in := by
    intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    grind
  hp_out := by
    intro j hj
    simp only [List.mem_singleton] at hj
    simp [hj]

theorem A_K_stdComb : A_K stdComb = 1 := by
  simp only [A_K, stdComb, List.map, listSum]
  grind

/-! ## Section 2: Exact Probabilistic Decomposition for ALL Anisotropic Walks -/

/-- Exact 1D simple symmetric random walk m-step transition probability P(S_m = x). -/
def P_ssrw : Nat → Int → Rat
  | 0, x => if x = 0 then 1 else 0
  | m + 1, x => ((1 : Rat) / 2) * P_ssrw m (x - 1) + ((1 : Rat) / 2) * P_ssrw m (x + 1)

theorem P_ssrw_eq_choose : ∀ (n k : Nat),
    P_ssrw n ((2 * (k : Int)) - (n : Int)) = (choose n k : Rat) / rpow 2 n
  | 0, 0 => by simp only [P_ssrw, choose, rpow]; grind
  | 0, k + 1 => by
    simp only [P_ssrw, choose, rpow]
    have hne : (2 * ((k + 1 : Nat) : Int) - ((0 : Nat) : Int)) ≠ 0 := by omega
    rw [ite_eq_right (fun h => absurd h hne)]; grind
  | n + 1, 0 => by
    simp only [P_ssrw, choose, rpow]
    have h1 : (2 * ((0 : Nat) : Int) - ((n + 1 : Nat) : Int) - 1) = -((n + 2 : Nat) : Int) := by omega
    have h2 : (2 * ((0 : Nat) : Int) - ((n + 1 : Nat) : Int) + 1) =
              (2 * ((0 : Nat) : Int) - (n : Int)) := by omega
    have hlt : ∀ (m : Nat) (x : Int), x < -(m : Int) → P_ssrw m x = 0 := by
      intro m
      induction m with
      | zero =>
        intro x hx
        simp only [P_ssrw]
        have : x ≠ 0 := by omega
        rw [ite_eq_right (fun h => absurd h this)]
      | succ m ih =>
        intro x hx
        simp only [P_ssrw, ih (x - 1) (by omega), ih (x + 1) (by omega)]
        grind
    rw [h1, h2, hlt n _ (by omega), P_ssrw_eq_choose n 0]
    simp only [choose_zero_right]
    grind
  | n + 1, k + 1 => by
    simp only [P_ssrw, choose, rpow]
    have h1 : (2 * ((k + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) - 1) =
              (2 * (k : Int) - (n : Int)) := by omega
    have h2 : (2 * ((k + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) + 1) =
              (2 * ((k + 1 : Nat) : Int) - (n : Int)) := by omega
    rw [h1, h2, P_ssrw_eq_choose n k, P_ssrw_eq_choose n (k + 1)]
    have hcast : ((choose n k + choose n (k + 1) : Nat) : Rat) =
                 (choose n k : Rat) + (choose n (k + 1) : Rat) := by grind
    rw [hcast]; grind

theorem rpow_two_even (m : Nat) : rpow 2 (2 * m) = rpow 4 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h]
    simp only [rpow, ih]
    grind

theorem P_ssrw_even_zero (m : Nat) : P_ssrw (2 * m) 0 = u_ssrw m := by
  have h := P_ssrw_eq_choose (2 * m) m
  have hz : (2 * (m : Int) - ((2 * m : Nat) : Int)) = 0 := by omega
  rw [hz] at h
  rw [h, u_ssrw, rpow_two_even]

/-- Joint probability P(C_2(n) = y, H_n = h) that the walk is at vertical level y
    after n steps, having taken exactly h horizontal steps. -/
def P_yh (p : Int → Rat) : Nat → Int → Nat → Rat
  | 0, y, h => if y = 0 ∧ h = 0 then 1 else 0
  | n + 1, y, h =>
      (match h with
       | 0 => 0
       | h' + 1 => (1 - 2 * p y) * P_yh p n y h') +
      p (y - 1) * P_yh p n (y - 1) h +
      p (y + 1) * P_yh p n (y + 1) h

theorem P_yh_eq_zero_of_gt (p : Int → Rat) : ∀ n y h, n < h → P_yh p n y h = 0
  | 0, y, h, hh => by
    simp only [P_yh]
    have : h ≠ 0 := by omega
    simp [this]
  | n + 1, y, 0, hh => by omega
  | n + 1, y, h + 1, hh => by
    simp only [P_yh]
    rw [P_yh_eq_zero_of_gt p n y h (by omega),
        P_yh_eq_zero_of_gt p n (y - 1) (h + 1) (by omega),
        P_yh_eq_zero_of_gt p n (y + 1) (h + 1) (by omega)]
    grind

/-- Parity invariant of P_yh: vertical steps (n - h) must have the same parity as y. -/
theorem P_yh_parity (p : Int → Rat) :
    ∀ (n : Nat) (y : Int) (h : Nat), (y + (n : Int) - (h : Int)) % 2 ≠ 0 → P_yh p n y h = 0
  | 0, y, h, hp => by
    simp only [P_yh]
    by_cases h0 : y = 0 ∧ h = 0
    · omega
    · simp [h0]
  | n + 1, y, 0, hp => by
    simp only [P_yh]
    rw [P_yh_parity p n (y - 1) 0 (by omega), P_yh_parity p n (y + 1) 0 (by omega)]
    grind
  | n + 1, y, h + 1, hp => by
    simp only [P_yh]
    rw [P_yh_parity p n y h (by omega),
        P_yh_parity p n (y - 1) (h + 1) (by omega),
        P_yh_parity p n (y + 1) (h + 1) (by omega)]
    grind

/-- Exact horizontal-vertical independence decomposition for EVERY anisotropic walk:
    P(C(n) = (x, y)) = sum_{h=0}^n P(C_2(n) = y, H_n = h) * P(S_h = x). -/
theorem prob_decomp_horiz_vert (p : Int → Rat) :
    ∀ n x y, P_comb p n x y = finSum (n + 1) (fun h => P_yh p n y h * P_ssrw h x)
  | 0, x, y => by
    simp only [P_comb, finSum, P_yh, P_ssrw]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy] <;> grind
  | n + 1, x, y => by
    simp only [P_comb, prob_decomp_horiz_vert p n]
    have h_vert :
        p (y - 1) * finSum (n + 1) (fun h => P_yh p n (y - 1) h * P_ssrw h x) +
        p (y + 1) * finSum (n + 1) (fun h => P_yh p n (y + 1) h * P_ssrw h x) =
        finSum (n + 2) (fun h =>
          (p (y - 1) * P_yh p n (y - 1) h + p (y + 1) * P_yh p n (y + 1) h) * P_ssrw h x) := by
      have hstep :
          finSum (n + 2) (fun h =>
            (p (y - 1) * P_yh p n (y - 1) h + p (y + 1) * P_yh p n (y + 1) h) * P_ssrw h x) =
          finSum (n + 1) (fun h =>
            (p (y - 1) * P_yh p n (y - 1) h + p (y + 1) * P_yh p n (y + 1) h) * P_ssrw h x) +
          (p (y - 1) * P_yh p n (y - 1) (n + 1) + p (y + 1) * P_yh p n (y + 1) (n + 1)) * P_ssrw (n + 1) x :=
        finSum_succ (n + 1) _
      rw [hstep]
      have hz1 : P_yh p n (y - 1) (n + 1) = 0 := P_yh_eq_zero_of_gt p n (y - 1) (n + 1) (by omega)
      have hz2 : P_yh p n (y + 1) (n + 1) = 0 := P_yh_eq_zero_of_gt p n (y + 1) (n + 1) (by omega)
      rw [hz1, hz2]
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      have hcongr : finSum (n + 1) (fun h =>
          p (y - 1) * (P_yh p n (y - 1) h * P_ssrw h x) +
          p (y + 1) * (P_yh p n (y + 1) h * P_ssrw h x)) =
          finSum (n + 1) (fun h =>
          (p (y - 1) * P_yh p n (y - 1) h + p (y + 1) * P_yh p n (y + 1) h) * P_ssrw h x) := by
        apply finSum_congr; intro h _; grind
      rw [hcongr]; grind
    have h_horiz :
        ((1 : Rat) / 2 - p y) * finSum (n + 1) (fun h => P_yh p n y h * P_ssrw h (x - 1)) +
        ((1 : Rat) / 2 - p y) * finSum (n + 1) (fun h => P_yh p n y h * P_ssrw h (x + 1)) =
        finSum (n + 2) (fun h =>
          (match h with | 0 => 0 | h' + 1 => (1 - 2 * p y) * P_yh p n y h') * P_ssrw h x) := by
      rw [finSum_succ_shift (n + 1)]
      simp only []
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      have hcongr : finSum (n + 1) (fun h =>
          ((1 : Rat) / 2 - p y) * (P_yh p n y h * P_ssrw h (x - 1)) +
          ((1 : Rat) / 2 - p y) * (P_yh p n y h * P_ssrw h (x + 1))) =
          finSum (n + 1) (fun h => ((1 - 2 * p y) * P_yh p n y h) * P_ssrw (h + 1) x) := by
        apply finSum_congr; intro h _
        simp only [P_ssrw]; grind
      rw [hcongr]; grind
    have hsum :
        finSum (n + 2) (fun h => P_yh p (n + 1) y h * P_ssrw h x) =
        finSum (n + 2) (fun h =>
          (match h with | 0 => 0 | h' + 1 => (1 - 2 * p y) * P_yh p n y h') * P_ssrw h x) +
        finSum (n + 2) (fun h =>
          (p (y - 1) * P_yh p n (y - 1) h + p (y + 1) * P_yh p n (y + 1) h) * P_ssrw h x) := by
      rw [← finSum_add]
      apply finSum_congr; intro h _
      simp only [P_yh]; grind
    rw [hsum, ← h_horiz, ← h_vert]; grind

/-- Specialization to 2N-step return probability to (0, 0):
    P(C(2N) = (0,0)) = sum_{m=0}^N P(C_2(2N) = 0, H_{2N} = 2m) * u_ssrw(m). -/
theorem return_prob_even_decomp (p : Int → Rat) (N : Nat) :
    P_comb p (2 * N) 0 0 = finSum (N + 1) (fun m => P_yh p (2 * N) 0 (2 * m) * u_ssrw m) := by
  rw [prob_decomp_horiz_vert]
  -- Split finSum (2*N + 1) into even and odd terms; odd terms vanish by P_yh_parity
  have hsplit : ∀ k (f : Nat → Rat),
      (∀ m, m < k → f (2 * m + 1) = 0) →
      finSum (2 * k + 1) f = finSum (k + 1) (fun m => f (2 * m)) := by
    intro k f hodd
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1, finSum_succ, finSum_succ, ih (fun m hm => hodd m (by omega))]
      rw [hodd k (by omega)]
      have h2 : finSum (k + 1 + 1) (fun m => f (2 * m)) =
                finSum (k + 1) (fun m => f (2 * m)) + f (2 * (k + 1)) := finSum_succ (k + 1) _
      rw [h2]
      have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h3]; grind
  rw [hsplit N (fun h => P_yh p (2 * N) 0 h * P_ssrw h 0)]
  · apply finSum_congr; intro m _
    rw [P_ssrw_even_zero]
  · intro m _
    rw [P_yh_parity p (2 * N) 0 (2 * m + 1) (by omega)]
    grind

/-- Exact embedded 1D SSRW + Geometric holding times distribution:
    P_vert p r y h = P(Y(r) = y and sum_{k=0}^r G_k = h),
    where Y is 1D SSRW starting at 0 and G_k ~ Geom_0(2 * p_{Y(k)}). -/
def P_vert (p : Int → Rat) : Nat → Int → Nat → Rat
  | 0, y, h => if y = 0 then (2 * p 0) * rpow (1 - 2 * p 0) h else 0
  | r + 1, y, h =>
      finSum (h + 1) (fun g =>
        ((2 * p y) * rpow (1 - 2 * p y) g) *
        (((1 : Rat) / 2) * P_vert p r (y - 1) (h - g) +
         ((1 : Rat) / 2) * P_vert p r (y + 1) (h - g)))

theorem P_vert_step_h (p : Int → Rat) (r : Nat) (y : Int) (h : Nat) :
    P_vert p (r + 1) y (h + 1) =
    (1 - 2 * p y) * P_vert p (r + 1) y h +
    (2 * p y) * (((1 : Rat) / 2) * P_vert p r (y - 1) (h + 1) +
                 ((1 : Rat) / 2) * P_vert p r (y + 1) (h + 1)) := by
  simp only [P_vert]
  rw [finSum_succ_shift (h + 1)]
  rw [← finSum_mul_left]
  have hcongr : finSum (h + 1) (fun g =>
      ((2 * p y) * rpow (1 - 2 * p y) (g + 1)) *
      (((1 : Rat) / 2) * P_vert p r (y - 1) (h + 1 - (g + 1)) +
       ((1 : Rat) / 2) * P_vert p r (y + 1) (h + 1 - (g + 1)))) =
      finSum (h + 1) (fun g =>
      (1 - 2 * p y) *
      (((2 * p y) * rpow (1 - 2 * p y) g) *
       (((1 : Rat) / 2) * P_vert p r (y - 1) (h - g) +
        ((1 : Rat) / 2) * P_vert p r (y + 1) (h - g)))) := by
    apply finSum_congr; intro g _
    simp only [rpow]
    have hsub : h + 1 - (g + 1) = h - g := by omega
    rw [hsub]; grind
  rw [hcongr]
  simp only [rpow]
  have hsub0 : h + 1 - 0 = h + 1 := by omega
  rw [hsub0]; grind

/-- Exact relation between P_yh and the embedded 1D SSRW + Geometric holding times:
    2 * p_y * P(C_2(r + h) = y, H_{r+h} = h) = P(Y(r) = y, sum_{k=0}^r G_k = h). -/
theorem prob_decomp_embedded_ssrw (p : Int → Rat) :
    ∀ (r h : Nat) (y : Int), 2 * p y * P_yh p (r + h) y h = P_vert p r y h
  | 0, 0, y => by
    simp only [P_yh, P_vert, rpow]
    by_cases hy : y = 0
    · subst hy; simp
    · simp [hy]
  | 0, h + 1, y => by
    have hadd : 0 + (h + 1) = h + 1 := by omega
    rw [hadd]
    simp only [P_yh, P_vert]
    rw [P_yh_eq_zero_of_gt p h (y - 1) (h + 1) (by omega),
        P_yh_eq_zero_of_gt p h (y + 1) (h + 1) (by omega)]
    have ih := prob_decomp_embedded_ssrw p 0 h y
    simp only [Nat.zero_add, P_vert] at ih
    by_cases hy : y = 0
    · subst hy
      simp only [ite_true] at ih ⊢
      simp only [rpow]; grind
    · simp only [hy, ite_false] at ih ⊢
      grind
  | r + 1, 0, y => by
    simp only [P_yh, P_vert, finSum, rpow]
    have ih1 := prob_decomp_embedded_ssrw p r 0 (y - 1)
    have ih2 := prob_decomp_embedded_ssrw p r 0 (y + 1)
    simp only [Nat.add_zero] at ih1 ih2
    grind
  | r + 1, h + 1, y => by
    rw [P_vert_step_h]
    have hadd : r + 1 + (h + 1) = (r + 1 + h) + 1 := by omega
    rw [hadd]
    simp only [P_yh]
    have ih0 := prob_decomp_embedded_ssrw p (r + 1) h y
    have ih1 := prob_decomp_embedded_ssrw p r (h + 1) (y - 1)
    have ih2 := prob_decomp_embedded_ssrw p r (h + 1) (y + 1)
    have hadd2 : r + 1 + h = r + (h + 1) := by omega
    rw [← hadd2] at ih1 ih2
    grind

/-- Master Exact Probabilistic Decomposition for ANY anisotropic walk (with p_0 ≠ 0):
    P(C(2N) = (0, 0)) = (1 / (2 * p_0)) * sum_{m=0}^N P_vert(2N - 2m, 0, 2m) * u_ssrw(m). -/
theorem master_prob_decomp (p : Int → Rat) (hp0 : p 0 ≠ 0) (N : Nat) :
    P_comb p (2 * N) 0 0 =
    (1 / (2 * p 0)) * finSum (N + 1) (fun m => P_vert p (2 * N - 2 * m) 0 (2 * m) * u_ssrw m) := by
  rw [return_prob_even_decomp, ← finSum_mul_left]
  apply finSum_congr; intro m hm
  have hrel := prob_decomp_embedded_ssrw p (2 * N - 2 * m) (2 * m) 0
  have hsum : 2 * N - 2 * m + 2 * m = 2 * N := by omega
  rw [hsum] at hrel
  rw [← hrel]
  have h2p0 : 2 * p 0 ≠ 0 := by grind
  grind

/-! ## Section 3: Generalized Binomials, Wallis Inequalities, and Exact Ballot-Gamma Identity -/

/-- Absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k). -/
theorem choose_absorption : ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h1 : choose (n + 2) 1 = choose (n + 1) 0 + choose (n + 1) 1 := rfl
    have h2 : choose (n + 1) 0 = 1 := choose_zero_right (n + 1)
    have ih := choose_absorption n 0
    rw [choose_zero_right] at ih
    rw [h1, h2]; grind
  | n + 1, k + 1 => by
    have h1 : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have h2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    have ih1 := choose_absorption n k
    have ih2 := choose_absorption n (k + 1)
    rw [h1]; grind

/-- Symmetry of binomial coefficients: k ≤ n → C(n, n - k) = C(n, k). -/
theorem choose_symm : ∀ (n k : Nat), k ≤ n → choose n (n - k) = choose n k
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp only [Nat.sub_zero, choose_self, choose_zero_right]
  | n + 1, k + 1, h => by
    by_cases hk : k = n
    · subst hk; simp only [Nat.sub_self, choose_zero_right, choose_self]
    · have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [choose]
      have hsub2 : n - (k + 1) + 1 = n - k := by omega
      rw [hsub2, choose_symm n (k + 1) (by omega), choose_symm n k (by omega)]
      omega

/-- Exact recurrence for u_ssrw(n) = C(2n, n) / 4^n. -/
theorem u_ssrw_succ (n : Nat) :
    u_ssrw (n + 1) = u_ssrw n * (((2 * n + 1 : Nat) : Rat) / ((2 * n + 2 : Nat) : Rat)) := by
  simp only [u_ssrw]
  have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2n]
  have hcho : choose ((2 * n + 1) + 1) (n + 1) = choose (2 * n + 1) n + choose (2 * n + 1) (n + 1) := rfl
  have hsym : choose (2 * n + 1) n = choose (2 * n + 1) (n + 1) := by
    have h := choose_symm (2 * n + 1) (n + 1) (by omega)
    have hs : 2 * n + 1 - (n + 1) = n := by omega
    rw [hs] at h; exact h
  have habs := choose_absorption (2 * n) n
  have hrel : (n + 1) * choose ((2 * n + 1) + 1) (n + 1) = 2 * (2 * n + 1) * choose (2 * n) n := by
    rw [hcho, hsym]; grind
  have hrelR : (((n + 1 : Nat) : Rat) * (choose ((2 * n + 1) + 1) (n + 1) : Rat)) =
               (2 : Rat) * ((2 * n + 1 : Nat) : Rat) * (choose (2 * n) n : Rat) := by
    have := congrArg (fun m : Nat => (m : Rat)) hrel
    grind
  have hpow : rpow 4 (n + 1) = rpow 4 n * 4 := rfl
  have hpow_ne : rpow 4 n ≠ 0 := by
    have hp := rpow_pos (show (0 : Rat) < 4 by grind) n; grind
  rw [hpow]
  have hn1 : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
  have h2n2 : ((2 * n + 2 : Nat) : Rat) = 2 * ((n + 1 : Nat) : Rat) := by grind
  rw [h2n2]
  grind

theorem u_ssrw_zero : u_ssrw 0 = 1 := by simp only [u_ssrw, choose, rpow]; grind

theorem u_ssrw_pos : ∀ n : Nat, 0 < u_ssrw n
  | 0 => by rw [u_ssrw_zero]; grind
  | n + 1 => by
    rw [u_ssrw_succ]
    exact rat_mul_pos (u_ssrw_pos n) (rat_div_pos (by grind) (by grind))

theorem u_ssrw_antitone_step (n : Nat) : u_ssrw (n + 1) ≤ u_ssrw n := by
  rw [u_ssrw_succ]
  have hu := u_ssrw_pos n
  have hle : (((2 * n + 1 : Nat) : Rat) / ((2 * n + 2 : Nat) : Rat)) ≤ 1 := by
    rw [rat_div_le_iff (by grind)]; grind
  have h := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ u_ssrw n) hle
  grind

theorem u_ssrw_antitone {m n : Nat} (h : m ≤ n) : u_ssrw n ≤ u_ssrw m := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans (u_ssrw_antitone_step _) ih

theorem u_ssrw_le_one (n : Nat) : u_ssrw n ≤ 1 := by
  rw [← u_ssrw_zero]; exact u_ssrw_antitone (Nat.zero_le n)

/-- Wallis upper monotonicity: (2n + 1) * u(n)^2 is strictly decreasing. -/
theorem u_wallis_upper_step (n : Nat) :
    ((2 * (n + 1) + 1 : Nat) : Rat) * u_ssrw (n + 1) * u_ssrw (n + 1) ≤
    ((2 * n + 1 : Nat) : Rat) * u_ssrw n * u_ssrw n := by
  rw [u_ssrw_succ]
  have hu := u_ssrw_pos n
  have hu2 : 0 ≤ u_ssrw n * u_ssrw n := rat_mul_nonneg (by grind) (by grind)
  have hden_pos : (0 : Rat) < ((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat) :=
    rat_mul_pos (by grind) (by grind)
  have hfrac : (((2 * (n + 1) + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat)) /
               (((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat)) ≤
               ((2 * n + 1 : Nat) : Rat) := by
    rw [rat_div_le_iff hden_pos]
    have hdiff : ((2 * n + 1 : Nat) : Rat) * (((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat)) -
                 ((2 * (n + 1) + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) =
                 ((2 * n + 1 : Nat) : Rat) := by grind
    grind
  have hmul := rat_mul_le_mul_of_nonneg_right hu2 hfrac
  have hden_ne : ((2 * n + 2 : Nat) : Rat) ≠ 0 := by grind
  have hlhs : ((2 * (n + 1) + 1 : Nat) : Rat) *
      (u_ssrw n * (((2 * n + 1 : Nat) : Rat) / ((2 * n + 2 : Nat) : Rat))) *
      (u_ssrw n * (((2 * n + 1 : Nat) : Rat) / ((2 * n + 2 : Nat) : Rat))) =
      (((2 * (n + 1) + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat)) /
      (((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat)) * (u_ssrw n * u_ssrw n) := by grind
  grind

/-- Wallis lower monotonicity: (2n) * u(n)^2 is strictly increasing for n ≥ 1. -/
theorem u_wallis_lower_step (n : Nat) :
    ((2 * n : Nat) : Rat) * u_ssrw n * u_ssrw n ≤
    ((2 * (n + 1) : Nat) : Rat) * u_ssrw (n + 1) * u_ssrw (n + 1) := by
  rw [u_ssrw_succ]
  have hu := u_ssrw_pos n
  have hu2 : 0 ≤ u_ssrw n * u_ssrw n := rat_mul_nonneg (by grind) (by grind)
  have hden_pos : (0 : Rat) < ((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat) :=
    rat_mul_pos (by grind) (by grind)
  have hfrac : ((2 * n : Nat) : Rat) ≤
               (((2 * (n + 1) : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat)) /
               (((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat)) := by
    rw [rat_le_div_iff hden_pos]
    have hdiff : ((2 * (n + 1) : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) -
                 ((2 * n : Nat) : Rat) * (((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat)) =
                 ((2 * n + 2 : Nat) : Rat) := by grind
    grind
  have hmul := rat_mul_le_mul_of_nonneg_right hu2 hfrac
  have hden_ne : ((2 * n + 2 : Nat) : Rat) ≠ 0 := by grind
  have hrhs : ((2 * (n + 1) : Nat) : Rat) *
      (u_ssrw n * (((2 * n + 1 : Nat) : Rat) / ((2 * n + 2 : Nat) : Rat))) *
      (u_ssrw n * (((2 * n + 1 : Nat) : Rat) / ((2 * n + 2 : Nat) : Rat))) =
      (((2 * (n + 1) : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat)) /
      (((2 * n + 2 : Nat) : Rat) * ((2 * n + 2 : Nat) : Rat)) * (u_ssrw n * u_ssrw n) := by grind
  grind

/-- Wallis upper bound: (2n + 1) * u(n)^2 ≤ 1 for all n. -/
theorem u_wallis_upper : ∀ n : Nat, ((2 * n + 1 : Nat) : Rat) * u_ssrw n * u_ssrw n ≤ 1
  | 0 => by rw [u_ssrw_zero]; grind
  | n + 1 => Rat.le_trans (u_wallis_upper_step n) (u_wallis_upper n)

/-- Wallis lower bound: 1/2 ≤ (2n) * u(n)^2 for all n ≥ 1. -/
theorem u_wallis_lower : ∀ n : Nat, 1 ≤ n → (1 : Rat) / 2 ≤ ((2 * n : Nat) : Rat) * u_ssrw n * u_ssrw n
  | 0, h => by omega
  | 1, _ => by
    have hu1 : u_ssrw 1 = (1 : Rat) / 2 := by
      rw [u_ssrw_succ 0, u_ssrw_zero]; grind
    rw [hu1]; grind
  | n + 2, _ => Rat.le_trans (u_wallis_lower (n + 1) (by omega)) (u_wallis_lower_step (n + 1))

/-- Wallis ratio bounds for all m, n ≥ 1:
    (2n) / (2m + 1) ≤ (u(m) / u(n))^2 ≤ (2n + 1) / (2m). -/
theorem u_wallis_ratio_upper {m n : Nat} (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    ((2 * m : Nat) : Rat) * u_ssrw m * u_ssrw m ≤
    ((2 * n + 1 : Nat) : Rat) * u_ssrw n * u_ssrw n := by
  by_cases hle : m ≤ n
  · have h1 : ∀ k, m ≤ k → ((2 * m : Nat) : Rat) * u_ssrw m * u_ssrw m ≤
              ((2 * k : Nat) : Rat) * u_ssrw k * u_ssrw k := by
      intro k hk
      induction hk with
      | refl => exact Rat.le_refl
      | step _ ih => exact Rat.le_trans ih (u_wallis_lower_step _)
    have h2 := h1 n hle
    have hu2 : 0 ≤ u_ssrw n * u_ssrw n := rat_mul_nonneg (by have := u_ssrw_pos n; grind) (by have := u_ssrw_pos n; grind)
    grind
  · have hge : n ≤ m := by omega
    have h1 : ∀ k, n ≤ k → ((2 * k + 1 : Nat) : Rat) * u_ssrw k * u_ssrw k ≤
              ((2 * n + 1 : Nat) : Rat) * u_ssrw n * u_ssrw n := by
      intro k hk
      induction hk with
      | refl => exact Rat.le_refl
      | step _ ih => exact Rat.le_trans (u_wallis_upper_step _) ih
    have h2 := h1 m hge
    have hu2 : 0 ≤ u_ssrw m * u_ssrw m := rat_mul_nonneg (by have := u_ssrw_pos m; grind) (by have := u_ssrw_pos m; grind)
    grind

/-- Reference sequence b_ref positivity and fourth-power Wallis bounds. -/
theorem b_ref_pos : ∀ n : Nat, 0 < b_ref n
  | 0 => by simp only [b_ref]; grind
  | n + 1 => by
    simp only [b_ref]
    exact rat_mul_pos (b_ref_pos n) (rat_div_pos (by grind) (by grind))

theorem b_ref_lower_step (n : Nat) :
    rpow ((4 * n : Nat) : Rat) 3 * rpow (b_ref n) 4 ≤
    rpow ((4 * (n + 1) : Nat) : Rat) 3 * rpow (b_ref (n + 1)) 4 := by
  simp only [b_ref, rpow]
  have hb := b_ref_pos n
  have hb4 : 0 ≤ b_ref n * b_ref n * b_ref n * b_ref n :=
    rat_mul_nonneg (rat_mul_nonneg (rat_mul_nonneg (by grind) (by grind)) (by grind)) (by grind)
  have hden_pos : (0 : Rat) < ((4 * n + 4 : Nat) : Rat) := by grind
  have h1 : ((4 * (n + 1) : Nat) : Rat) = ((4 * n + 4 : Nat) : Rat) := by grind
  rw [h1]
  have hfrac : ((4 * n : Nat) : Rat) * ((4 * n : Nat) : Rat) * ((4 * n : Nat) : Rat) ≤
               (((4 * n + 1 : Nat) : Rat) * ((4 * n + 1 : Nat) : Rat) *
                ((4 * n + 1 : Nat) : Rat) * ((4 * n + 1 : Nat) : Rat)) / ((4 * n + 4 : Nat) : Rat) := by
    rw [rat_le_div_iff hden_pos]
    have hdiff : ((4 * n + 1 : Nat) : Rat) * ((4 * n + 1 : Nat) : Rat) *
                 ((4 * n + 1 : Nat) : Rat) * ((4 * n + 1 : Nat) : Rat) -
                 ((4 * n : Nat) : Rat) * ((4 * n : Nat) : Rat) * ((4 * n : Nat) : Rat) *
                 ((4 * n + 4 : Nat) : Rat) =
                 96 * ((n : Rat) * (n : Rat)) + 16 * (n : Rat) + 1 := by grind
    have hn2 : 0 ≤ (n : Rat) * (n : Rat) := rat_mul_nonneg (by grind) (by grind)
    grind
  have hmul := rat_mul_le_mul_of_nonneg_right hb4 hfrac
  have hden_ne : ((4 * n + 4 : Nat) : Rat) ≠ 0 := by grind
  grind

theorem b_ref_lower : ∀ n : Nat, 1 ≤ n →
    (1 : Rat) / 4 ≤ rpow ((4 * n : Nat) : Rat) 3 * rpow (b_ref n) 4
  | 0, h => by omega
  | 1, _ => by
    simp only [b_ref, rpow]
    grind
  | n + 2, _ => Rat.le_trans (b_ref_lower (n + 1) (by omega)) (b_ref_lower_step (n + 1))

/-- Generalized binomial coefficient gchoose(a, n) = a(a-1)...(a-n+1) / n!. -/
def gchoose (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => gchoose a n * ((a - (n : Rat)) / ((n + 1 : Nat) : Rat))

/-- Pascal identity for generalized binomial coefficients:
    gchoose(a + 1, n + 1) = gchoose(a, n + 1) + gchoose(a, n). -/
theorem gchoose_pascal (a : Rat) : ∀ n : Nat,
    gchoose (a + 1) (n + 1) = gchoose a (n + 1) + gchoose a n
  | 0 => by simp only [gchoose]; grind
  | n + 1 => by
    simp only [gchoose]
    have ih := gchoose_pascal a n
    simp only [gchoose] at ih
    have hn1 : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
    have hn2 : ((n + 2 : Nat) : Rat) ≠ 0 := by grind
    grind

/-- Chu-Vandermonde identity for generalized binomial coefficients:
    sum_{k=0}^n gchoose(a, k) * gchoose(b, n - k) = gchoose(a + b, n). -/
theorem gchoose_vandermonde : ∀ (n : Nat) (a b : Rat),
    finSum (n + 1) (fun k => gchoose a k * gchoose b (n - k)) = gchoose (a + b) n
  | 0, a, b => by simp only [finSum, Nat.sub_zero, gchoose]; grind
  | n + 1, a, b => by
    have habs : ∀ (x : Rat) (m : Nat),
        ((m + 1 : Nat) : Rat) * gchoose x (m + 1) = x * gchoose (x - 1) m := by
      intro x m
      induction m with
      | zero => simp only [gchoose]; grind
      | succ m ih =>
        have hp := gchoose_pascal (x - 1) m
        have hx : x - 1 + 1 = x := by grind
        rw [hx] at hp
        have hstep : gchoose x (m + 2) = gchoose x (m + 1) * ((x - ((m + 1 : Nat) : Rat)) / ((m + 2 : Nat) : Rat)) := rfl
        have hstep2 : gchoose (x - 1) (m + 1) = gchoose (x - 1) m * (((x - 1) - (m : Rat)) / ((m + 1 : Nat) : Rat)) := rfl
        have hgoal : ((m + 2 : Nat) : Rat) * gchoose x (m + 2) = x * gchoose (x - 1) (m + 1) := by
          rw [hstep, hstep2]
          have hm1 : ((m + 1 : Nat) : Rat) ≠ 0 := by grind
          have hm2 : ((m + 2 : Nat) : Rat) ≠ 0 := by grind
          have hm1c : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
          have hm2c : ((m + 2 : Nat) : Rat) = (m : Rat) + 2 := by grind
          rw [hm1c] at ih
          rw [hm1c, hm2c]
          grind
        exact hgoal
    have hlhs : ((n + 1 : Nat) : Rat) *
        finSum (n + 2) (fun k => gchoose a k * gchoose b (n + 1 - k)) =
        finSum (n + 2) (fun k => (k : Rat) * gchoose a k * gchoose b (n + 1 - k)) +
        finSum (n + 2) (fun k => gchoose a k * (((n + 1 - k : Nat) : Rat) * gchoose b (n + 1 - k))) := by
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_congr; intro k hk
      have hnat : k + (n + 1 - k) = n + 1 := by omega
      have hsum : (k : Rat) + ((n + 1 - k : Nat) : Rat) = ((n + 1 : Nat) : Rat) := by
        have := congrArg (fun m : Nat => (m : Rat)) hnat
        grind
      grind
    -- First sum: shift k = j + 1
    have hs1 : finSum (n + 2) (fun k => (k : Rat) * gchoose a k * gchoose b (n + 1 - k)) =
               a * finSum (n + 1) (fun j => gchoose (a - 1) j * gchoose b (n - j)) := by
      rw [finSum_succ_shift (n + 1), ← finSum_mul_left]
      have hz : ((0 : Nat) : Rat) * gchoose a 0 * gchoose b (n + 1 - 0) = 0 := by grind
      rw [hz]
      have hc : finSum (n + 1) (fun j => ((j + 1 : Nat) : Rat) * gchoose a (j + 1) * gchoose b (n + 1 - (j + 1))) =
                finSum (n + 1) (fun j => a * (gchoose (a - 1) j * gchoose b (n - j))) := by
        apply finSum_congr; intro j _
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hsub, habs a j]; grind
      rw [hc]; grind
    -- Second sum: drop k = n + 1
    have hs2 : finSum (n + 2) (fun k => gchoose a k * (((n + 1 - k : Nat) : Rat) * gchoose b (n + 1 - k))) =
               b * finSum (n + 1) (fun k => gchoose a k * gchoose (b - 1) (n - k)) := by
      rw [finSum_succ (n + 1), ← finSum_mul_left]
      have hz : gchoose a (n + 1) * (((n + 1 - (n + 1) : Nat) : Rat) * gchoose b (n + 1 - (n + 1))) = 0 := by
        have : n + 1 - (n + 1) = 0 := by omega
        rw [this]; grind
      rw [hz]
      have hc : finSum (n + 1) (fun k => gchoose a k * (((n + 1 - k : Nat) : Rat) * gchoose b (n + 1 - k))) =
                finSum (n + 1) (fun k => b * (gchoose a k * gchoose (b - 1) (n - k))) := by
        apply finSum_congr; intro k hk
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, habs b (n - k)]; grind
      rw [hc]; grind
    rw [hs1, hs2, gchoose_vandermonde n (a - 1) b, gchoose_vandermonde n a (b - 1)] at hlhs
    have heq1 : a - 1 + b = a + b - 1 := by grind
    have heq2 : a + (b - 1) = a + b - 1 := by grind
    rw [heq1, heq2] at hlhs
    have hrhs := habs (a + b) n
    have hn1 : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
    grind

/-- Exact signed representation of u_ssrw, b_ref, and (1 - F_cat) via gchoose. -/
theorem u_ssrw_eq_gchoose : ∀ n : Nat, u_ssrw n = rpow (-1) n * gchoose (-((1 : Rat) / 2)) n
  | 0 => by rw [u_ssrw_zero]; simp [rpow, gchoose]
  | n + 1 => by
    rw [u_ssrw_succ, u_ssrw_eq_gchoose n]
    simp only [rpow, gchoose]
    have h2n2 : ((2 * n + 2 : Nat) : Rat) = 2 * ((n + 1 : Nat) : Rat) := by grind
    have h2n1 : ((2 * n + 1 : Nat) : Rat) = 2 * (n : Rat) + 1 := by grind
    have hn1 : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
    rw [h2n2, h2n1]; grind

theorem b_ref_eq_gchoose : ∀ n : Nat, b_ref n = rpow (-1) n * gchoose (-((1 : Rat) / 4)) n
  | 0 => by simp [b_ref, rpow, gchoose]
  | n + 1 => by
    simp only [b_ref, rpow, gchoose]
    rw [b_ref_eq_gchoose n]
    have h4n4 : ((4 * n + 4 : Nat) : Rat) = 4 * ((n + 1 : Nat) : Rat) := by grind
    have h4n1 : ((4 * n + 1 : Nat) : Rat) = 4 * (n : Rat) + 1 := by grind
    have hn1 : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
    rw [h4n4, h4n1]; grind

/-- Formal power series multiplication (Cauchy product). -/
def fpsMul (f g : Nat → Rat) (n : Nat) : Rat :=
  finSum (n + 1) (fun k => f k * g (n - k))

def fpsOne (n : Nat) : Rat := if n = 0 then 1 else 0

def fpsPow (f : Nat → Rat) : Nat → (Nat → Rat)
  | 0 => fpsOne
  | k + 1 => fpsMul (fpsPow f k) f

theorem fpsMul_comm (f g : Nat → Rat) (n : Nat) : fpsMul f g n = fpsMul g f n := by
  simp only [fpsMul]
  -- Reverse finSum (n + 1)
  have hrev : ∀ m (h : Nat → Rat), finSum (m + 1) h = finSum (m + 1) (fun k => h (m - k)) := by
    intro m
    induction m with
    | zero => intro h; simp [finSum]
    | succ m ih =>
      intro h
      rw [finSum_succ (m + 1), ih h]
      rw [finSum_succ_shift (m + 1)]
      have h0 : m + 1 - 0 = m + 1 := by omega
      rw [h0]
      have hc : finSum (m + 1) (fun k => h (m + 1 - (k + 1))) = finSum (m + 1) (fun k => h (m - k)) := by
        apply finSum_congr; intro k _
        have : m + 1 - (k + 1) = m - k := by omega
        rw [this]
      rw [hc]; grind
  rw [hrev n (fun k => f k * g (n - k))]
  apply finSum_congr; intro k hk
  have hsub : n - (n - k) = k := by omega
  rw [hsub]; grind

theorem fpsMul_assoc (f g h : Nat → Rat) (n : Nat) :
    fpsMul (fpsMul f g) h n = fpsMul f (fpsMul g h) n := by
  simp only [fpsMul]
  -- Pad both double sums to finSum (n + 1) x finSum (n + 1) with zero outside triangle
  have hL : finSum (n + 1) (fun k => finSum (k + 1) (fun j => f j * g (k - j)) * h (n - k)) =
            finSum (n + 1) (fun k => finSum (n + 1) (fun j =>
              if j ≤ k then f j * g (k - j) * h (n - k) else 0)) := by
    apply finSum_congr; intro k hk
    rw [← finSum_mul_right]
    have hpad : ∀ m (a : Nat → Rat), k ≤ m →
        finSum (k + 1) a = finSum (m + 1) (fun j => if j ≤ k then a j else 0) := by
      intro m a hkm
      induction m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; simp [finSum]
      | succ m ih =>
        by_cases hle : k ≤ m
        · rw [finSum_succ (m + 1), ← ih hle]
          have hgt : ¬(m + 1 ≤ k) := by omega
          simp only [hgt, ite_false]; grind
        · have heq : k = m + 1 := by omega
          subst heq
          apply finSum_congr; intro j hj
          have : j ≤ m + 1 := by omega
          simp [this]
    exact hpad n (fun j => f j * g (k - j) * h (n - k)) (by omega)
  have hR : finSum (n + 1) (fun j => f j * finSum (n - j + 1) (fun i => g i * h (n - j - i))) =
            finSum (n + 1) (fun j => finSum (n + 1) (fun k =>
              if j ≤ k then f j * g (k - j) * h (n - k) else 0)) := by
    apply finSum_congr; intro j hj
    rw [← finSum_mul_left]
    have hshift : ∀ m (a : Nat → Rat), j ≤ m →
        finSum (m - j + 1) (fun i => a (i + j)) = finSum (m + 1) (fun k => if j ≤ k then a k else 0) := by
      intro m a hjm
      induction m with
      | zero =>
        have hj0 : j = 0 := by omega
        subst hj0; simp [finSum]
      | succ m ih =>
        by_cases hle : j ≤ m
        · have hs : m + 1 - j + 1 = (m - j + 1) + 1 := by omega
          rw [hs, finSum_succ, ih hle]
          have hr : finSum (m + 1 + 1) (fun k => if j ≤ k then a k else 0) =
                    finSum (m + 1) (fun k => if j ≤ k then a k else 0) +
                    (if j ≤ m + 1 then a (m + 1) else 0) := finSum_succ (m + 1) _
          rw [hr]
          have hge : j ≤ m + 1 := by omega
          have hadd : m - j + 1 + j = m + 1 := by omega
          simp only [hge, ite_true, hadd]
        · have heq : j = m + 1 := by omega
          subst heq
          have hs : m + 1 - (m + 1) = 0 := by omega
          rw [hs, finSum_succ, finSum_zero, finSum_succ]
          have hz : finSum (m + 1) (fun k => if m + 1 ≤ k then a k else 0) = 0 :=
            finSum_eq_zero (fun k hk => by
              have hlt : ¬(m + 1 ≤ k) := by omega
              simp [hlt])
          rw [hz]; simp only [Nat.le_refl, ite_true, Nat.zero_add]
    have hsub := hshift n (fun k => f j * g (k - j) * h (n - k)) (by omega)
    rw [← hsub]
    apply finSum_congr; intro i hi
    have h1 : i + j - j = i := by omega
    have h2 : n - (i + j) = n - j - i := by omega
    rw [h1, h2]; grind
  rw [hL, hR, finSum_swap]

theorem fpsMul_one_left (f : Nat → Rat) (n : Nat) : fpsMul fpsOne f n = f n := by
  simp only [fpsMul, fpsOne]
  rw [finSum_succ_shift n]
  have hz : finSum n (fun i => (if i + 1 = 0 then (1 : Rat) else 0) * f (n - (i + 1))) = 0 :=
    finSum_eq_zero (fun i _ => by simp)
  rw [hz]
  simp only [ite_true, Nat.sub_zero]; grind

theorem fpsMul_one_right (f : Nat → Rat) (n : Nat) : fpsMul f fpsOne n = f n := by
  rw [fpsMul_comm, fpsMul_one_left]

/-- Exact Chu-Vandermonde consequences for u_ssrw and b_ref:
    (1) sum_{k=0}^n u(k) * u(n - k) = 1
    (2) sum_{k=0}^n b_ref(k) * b_ref(n - k) = u(n). -/
theorem u_conv_sq (n : Nat) : fpsMul u_ssrw u_ssrw n = 1 := by
  simp only [fpsMul]
  have h1 : finSum (n + 1) (fun k => u_ssrw k * u_ssrw (n - k)) =
            rpow (-1) n * finSum (n + 1) (fun k => gchoose (-((1 : Rat) / 2)) k * gchoose (-((1 : Rat) / 2)) (n - k)) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro k hk
    rw [u_ssrw_eq_gchoose k, u_ssrw_eq_gchoose (n - k)]
    have hpow : ∀ a b, rpow (-1 : Rat) a * rpow (-1 : Rat) b = rpow (-1 : Rat) (a + b) := by
      intro a b
      induction b with
      | zero => simp [rpow]
      | succ b ih => simp only [rpow, ← ih, Nat.add_assoc]; grind
    have hadd : k + (n - k) = n := by omega
    have hp := hpow k (n - k)
    rw [hadd] at hp
    grind
  rw [h1, gchoose_vandermonde n (-((1 : Rat) / 2)) (-((1 : Rat) / 2))]
  have hsum : -((1 : Rat) / 2) + -((1 : Rat) / 2) = -1 := by grind
  rw [hsum]
  -- Show rpow (-1) n * gchoose (-1) n = 1
  have hneg1 : ∀ m, rpow (-1 : Rat) m * gchoose (-1 : Rat) m = 1 := by
    intro m
    induction m with
    | zero => simp only [rpow, gchoose]; grind
    | succ m ih =>
      simp only [rpow, gchoose]
      have hm1 : ((m + 1 : Nat) : Rat) ≠ 0 := by grind
      have hnum : (-1 : Rat) - (m : Rat) = -((m + 1 : Nat) : Rat) := by grind
      rw [hnum]; grind
  exact hneg1 n

theorem b_conv_sq (n : Nat) : fpsMul b_ref b_ref n = u_ssrw n := by
  simp only [fpsMul]
  have h1 : finSum (n + 1) (fun k => b_ref k * b_ref (n - k)) =
            rpow (-1) n * finSum (n + 1) (fun k => gchoose (-((1 : Rat) / 4)) k * gchoose (-((1 : Rat) / 4)) (n - k)) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro k hk
    rw [b_ref_eq_gchoose k, b_ref_eq_gchoose (n - k)]
    have hpow : ∀ a b, rpow (-1 : Rat) a * rpow (-1 : Rat) b = rpow (-1 : Rat) (a + b) := by
      intro a b
      induction b with
      | zero => simp [rpow]
      | succ b ih => simp only [rpow, ← ih, Nat.add_assoc]; grind
    have hadd : k + (n - k) = n := by omega
    have hp := hpow k (n - k)
    rw [hadd] at hp
    grind
  rw [h1, gchoose_vandermonde n (-((1 : Rat) / 4)) (-((1 : Rat) / 4))]
  have hsum : -((1 : Rat) / 4) + -((1 : Rat) / 4) = -((1 : Rat) / 2) := by grind
  rw [hsum, u_ssrw_eq_gchoose]

/-- First-return generating function F_cat(N) = P(first return of 1D SSRW to 0 is at time 2N):
    1 - F_cat = [z^N] (1 - z)^{1/2} = (-1)^N * gchoose(1/2, N). -/
def F_cat (n : Nat) : Rat :=
  if n = 0 then 0 else -(rpow (-1) n * gchoose ((1 : Rat) / 2) n)

def oneMinusF (n : Nat) : Rat := rpow (-1) n * gchoose ((1 : Rat) / 2) n

theorem oneMinusF_eq (n : Nat) : oneMinusF n = fpsOne n - F_cat n := by
  cases n with
  | zero => simp only [oneMinusF, fpsOne, F_cat, rpow, gchoose]; grind
  | succ n => simp only [oneMinusF, fpsOne, F_cat]; grind

/-- (1 - F_cat) * (1 - F_cat) = 1 - z. -/
theorem oneMinusF_sq (n : Nat) :
    fpsMul oneMinusF oneMinusF n = if n = 0 then 1 else if n = 1 then -1 else 0 := by
  simp only [fpsMul, oneMinusF]
  have h1 : finSum (n + 1) (fun k =>
      (rpow (-1) k * gchoose ((1 : Rat) / 2) k) *
      (rpow (-1) (n - k) * gchoose ((1 : Rat) / 2) (n - k))) =
      rpow (-1) n * finSum (n + 1) (fun k => gchoose ((1 : Rat) / 2) k * gchoose ((1 : Rat) / 2) (n - k)) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro k hk
    have hpow : ∀ a b, rpow (-1 : Rat) a * rpow (-1 : Rat) b = rpow (-1 : Rat) (a + b) := by
      intro a b
      induction b with
      | zero => simp [rpow]
      | succ b ih => simp only [rpow, ← ih, Nat.add_assoc]; grind
    have hadd : k + (n - k) = n := by omega
    have hp := hpow k (n - k)
    rw [hadd] at hp
    grind
  rw [h1, gchoose_vandermonde n ((1 : Rat) / 2) ((1 : Rat) / 2)]
  have hsum : ((1 : Rat) / 2) + ((1 : Rat) / 2) = 1 := by grind
  rw [hsum]
  match n with
  | 0 => simp only [rpow, gchoose]; grind
  | 1 => simp only [rpow, gchoose]; grind
  | m + 2 =>
    have hg : ∀ k, gchoose 1 (k + 2) = 0 := by
      intro k
      induction k with
      | zero => simp only [gchoose]; grind
      | succ k ih =>
        have hstep : gchoose 1 (k + 1 + 2) = gchoose 1 (k + 2) * ((1 - ((k + 2 : Nat) : Rat)) / ((k + 3 : Nat) : Rat)) := rfl
        rw [hstep, ih]; grind
    rw [hg m]; grind

/-- Exact ballot probability: phi(ell, 2N) = [z^N] F_cat(z)^ell
    = P(1D SSRW is at 0 at time 2N with exactly ell returns to 0 in {1..2N}). -/
def phi_fps (ell N : Nat) : Rat := fpsPow F_cat ell N

/-- Exact finite-N identity (valid for ALL N ≥ 0):
    sum_{ell=0}^N phi_fps(ell, N) * u_ssrw(ell) = b_ref(N).
    (For N ≥ 1, phi_fps(0, N) = 0, so the sum runs over ell = 1..N.) -/
def S_phi_u (N : Nat) : Rat := finSum (N + 1) (fun ell => phi_fps ell N * u_ssrw ell)

theorem F_cat_zero : F_cat 0 = 0 := rfl

theorem fpsPow_F_eq_zero_of_lt : ∀ (ell N : Nat), N < ell → fpsPow F_cat ell N = 0
  | 0, N, h => by omega
  | ell + 1, N, h => by
    simp only [fpsPow, fpsMul]
    apply finSum_eq_zero; intro k hk
    by_cases hk0 : k = N
    · rw [hk0, Nat.sub_self, F_cat_zero]; grind
    · have hlt : k < ell := by omega
      rw [fpsPow_F_eq_zero_of_lt ell k hlt]; grind

theorem fpsPow_add (f : Nat → Rat) : ∀ a b n, fpsPow f (a + b) n = fpsMul (fpsPow f a) (fpsPow f b) n
  | a, 0, n => by simp only [Nat.add_zero, fpsPow, fpsMul_one_right]
  | a, b + 1, n => by
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [fpsPow]
    have ih : fpsPow f (a + b) = fpsMul (fpsPow f a) (fpsPow f b) := by
      funext k; exact fpsPow_add f a b k
    rw [ih, fpsMul_assoc]

/-- Exact identity: S_phi_u^2 * (1 - F_cat) = 1. -/
theorem S_phi_u_sq_mul_oneMinusF (N : Nat) :
    fpsMul (fpsMul S_phi_u S_phi_u) oneMinusF N = fpsOne N := by
  -- First show fpsMul S_phi_u S_phi_u n = finSum (n + 1) (fun m => phi_fps m n)
  have hsq : ∀ n, fpsMul S_phi_u S_phi_u n = finSum (n + 1) (fun m => phi_fps m n) := by
    intro n
    simp only [fpsMul, S_phi_u]
    -- Expand double sum over k, ell1, ell2
    -- Since phi_fps ell k = 0 for ell > k, we can pad both inner sums to n + 1!
    have hpad : ∀ k, k ≤ n →
        finSum (k + 1) (fun ell => phi_fps ell k * u_ssrw ell) =
        finSum (n + 1) (fun ell => phi_fps ell k * u_ssrw ell) := by
      intro k hk
      have hp : ∀ m, k ≤ m →
          finSum (k + 1) (fun ell => phi_fps ell k * u_ssrw ell) =
          finSum (m + 1) (fun ell => phi_fps ell k * u_ssrw ell) := by
        intro m hm
        induction m with
        | zero =>
          have hk0 : k = 0 := by omega
          rw [hk0]
        | succ m ih =>
          by_cases hle : k ≤ m
          · rw [finSum_succ (m + 1), ← ih hle]
            have hz : phi_fps (m + 1) k = 0 := fpsPow_F_eq_zero_of_lt (m + 1) k (by omega)
            rw [hz]; grind
          · have hkeq : k = m + 1 := by omega
            rw [hkeq]
      exact hp n hk
    have h1 : finSum (n + 1) (fun k =>
        finSum (k + 1) (fun l1 => phi_fps l1 k * u_ssrw l1) *
        finSum (n - k + 1) (fun l2 => phi_fps l2 (n - k) * u_ssrw l2)) =
        finSum (n + 1) (fun l1 => finSum (n + 1) (fun l2 =>
          (u_ssrw l1 * u_ssrw l2) * fpsMul (phi_fps l1) (phi_fps l2) n)) := by
      have h1a : finSum (n + 1) (fun k =>
          finSum (k + 1) (fun l1 => phi_fps l1 k * u_ssrw l1) *
          finSum (n - k + 1) (fun l2 => phi_fps l2 (n - k) * u_ssrw l2)) =
          finSum (n + 1) (fun k =>
            finSum (n + 1) (fun l1 => finSum (n + 1) (fun l2 =>
              (u_ssrw l1 * u_ssrw l2) * (phi_fps l1 k * phi_fps l2 (n - k))))) := by
        apply finSum_congr; intro k hk
        rw [hpad k (by omega), hpad (n - k) (by omega)]
        rw [← finSum_mul_right]
        apply finSum_congr; intro l1 _
        rw [← finSum_mul_left]
        apply finSum_congr; intro l2 _; grind
      rw [h1a, finSum_swap]
      apply finSum_congr; intro l1 _
      rw [finSum_swap]
      apply finSum_congr; intro l2 _
      simp only [fpsMul]
      rw [← finSum_mul_left]
    rw [h1]
    have h2 : finSum (n + 1) (fun l1 => finSum (n + 1) (fun l2 =>
        (u_ssrw l1 * u_ssrw l2) * fpsMul (phi_fps l1) (phi_fps l2) n)) =
        finSum (n + 1) (fun l1 => finSum (n + 1) (fun l2 =>
          if l1 + l2 ≤ n then (u_ssrw l1 * u_ssrw l2) * phi_fps (l1 + l2) n else 0)) := by
      apply finSum_congr; intro l1 _
      apply finSum_congr; intro l2 _
      have hmul : fpsMul (phi_fps l1) (phi_fps l2) n = phi_fps (l1 + l2) n :=
        (fpsPow_add F_cat l1 l2 n).symm
      rw [hmul]
      by_cases hle : l1 + l2 ≤ n
      · simp [hle]
      · simp only [hle, ite_false]
        have hz : phi_fps (l1 + l2) n = 0 := fpsPow_F_eq_zero_of_lt (l1 + l2) n (by omega)
        rw [hz]; grind
    rw [h2]
    have hgroup : ∀ (f : Nat → Nat → Rat),
        finSum (n + 1) (fun l1 => finSum (n + 1) (fun l2 => if l1 + l2 ≤ n then f l1 l2 else 0)) =
        finSum (n + 1) (fun m => finSum (m + 1) (fun l1 => f l1 (m - l1))) := by
      intro f
      have hR : finSum (n + 1) (fun m => finSum (m + 1) (fun l1 => f l1 (m - l1))) =
                finSum (n + 1) (fun l1 => finSum (n + 1) (fun m => if l1 ≤ m then f l1 (m - l1) else 0)) := by
        have hpadM : finSum (n + 1) (fun m => finSum (m + 1) (fun l1 => f l1 (m - l1))) =
                     finSum (n + 1) (fun m => finSum (n + 1) (fun l1 => if l1 ≤ m then f l1 (m - l1) else 0)) := by
          apply finSum_congr; intro m hm
          have hp : ∀ t, m ≤ t → finSum (m + 1) (fun l1 => f l1 (m - l1)) =
                    finSum (t + 1) (fun l1 => if l1 ≤ m then f l1 (m - l1) else 0) := by
            intro t hmt
            induction t with
            | zero =>
              have hm0 : m = 0 := by omega
              rw [hm0]; simp [finSum]
            | succ t ih =>
              by_cases hle : m ≤ t
              · rw [finSum_succ (t + 1), ← ih hle]
                have hgt : ¬(t + 1 ≤ m) := by omega
                simp only [hgt, ite_false]; grind
              · have hmeq : m = t + 1 := by omega
                rw [hmeq]
                apply finSum_congr; intro l1 hl1
                have hle1 : l1 ≤ t + 1 := by omega
                simp [hle1]
          exact hp n (by omega)
        rw [hpadM, finSum_swap]
      rw [hR]
      apply finSum_congr; intro l1 hl1
      have hsh : ∀ t, l1 ≤ t →
          finSum (t + 1) (fun l2 => if l1 + l2 ≤ t then f l1 l2 else 0) =
          finSum (t + 1) (fun m => if l1 ≤ m then f l1 (m - l1) else 0) := by
        intro t ht
        have hA : finSum (t - l1 + 1) (fun l2 => f l1 l2) =
                  finSum (t + 1) (fun l2 => if l1 + l2 ≤ t then f l1 l2 else 0) := by
          have hp : ∀ s, t - l1 ≤ s →
              finSum (t - l1 + 1) (fun l2 => f l1 l2) =
              finSum (s + 1) (fun l2 => if l1 + l2 ≤ t then f l1 l2 else 0) := by
            intro s hs
            induction s with
            | zero =>
              have h0 : t - l1 = 0 := by omega
              rw [h0]; simp only [finSum]
              have hle0 : l1 + 0 ≤ t := by omega
              simp only [hle0, ite_true]
            | succ s ih =>
              by_cases hle : t - l1 ≤ s
              · rw [finSum_succ (s + 1), ← ih hle]
                have hgt : ¬(l1 + (s + 1) ≤ t) := by omega
                simp only [hgt, ite_false]; grind
              · have heq : t - l1 = s + 1 := by omega
                rw [heq]
                apply finSum_congr; intro l2 hl2
                have : l1 + l2 ≤ t := by omega
                simp [this]
          exact hp t (by omega)
        have hB : ∀ s, l1 ≤ s →
                  finSum (s - l1 + 1) (fun l2 => f l1 l2) =
                  finSum (s + 1) (fun m => if l1 ≤ m then f l1 (m - l1) else 0) := by
          intro s hs_le
          induction s with
          | zero =>
            have hl0 : l1 = 0 := by omega
            rw [hl0]; simp [finSum]
          | succ s ih =>
            by_cases hle : l1 ≤ s
            · have hs : s + 1 - l1 + 1 = (s - l1 + 1) + 1 := by omega
              rw [hs, finSum_succ, ih hle]
              have hr : finSum (s + 1 + 1) (fun m => if l1 ≤ m then f l1 (m - l1) else 0) =
                        finSum (s + 1) (fun m => if l1 ≤ m then f l1 (m - l1) else 0) +
                        (if l1 ≤ s + 1 then f l1 (s + 1 - l1) else 0) := finSum_succ (s + 1) _
              rw [hr]
              have hge : l1 ≤ s + 1 := by omega
              have hsub : s + 1 - l1 = s - l1 + 1 := by omega
              simp only [hge, ite_true, hsub]
            · have heq : l1 = s + 1 := by omega
              rw [heq]
              have hs : s + 1 - (s + 1) = 0 := by omega
              rw [hs, finSum_succ, finSum_zero, finSum_succ]
              have hz : finSum (s + 1) (fun m => if s + 1 ≤ m then f (s + 1) (m - (s + 1)) else 0) = 0 :=
                finSum_eq_zero (fun m hm => by
                  have hlt : ¬(s + 1 ≤ m) := by omega
                  simp [hlt])
              rw [hz]; simp only [Nat.le_refl, ite_true, Nat.sub_self]
        rw [← hA, hB t ht]
      exact hsh n (by omega)
    rw [hgroup (fun l1 l2 => (u_ssrw l1 * u_ssrw l2) * phi_fps (l1 + l2) n)]
    apply finSum_congr; intro m _
    have hc : finSum (m + 1) (fun l1 => (u_ssrw l1 * u_ssrw (m - l1)) * phi_fps (l1 + (m - l1)) n) =
              finSum (m + 1) (fun l1 => u_ssrw l1 * u_ssrw (m - l1)) * phi_fps m n := by
      rw [← finSum_mul_right]
      apply finSum_congr; intro l1 hl1
      have hadd : l1 + (m - l1) = m := by omega
      rw [hadd]
    rw [hc]
    have hu := u_conv_sq m
    simp only [fpsMul] at hu
    rw [hu]; grind
  -- Now multiply (sum_{m=0}^n phi_fps m n) by oneMinusF = 1 - F_cat: telescopes to fpsOne!
  have hfn : fpsMul S_phi_u S_phi_u = fun n => finSum (n + 1) (fun m => phi_fps m n) := by
    funext n; exact hsq n
  rw [hfn]
  -- Telescoping: (sum_{m=0}^N F^m) * (1 - F) = 1 - F^{N+1}, and [z^N] F^{N+1} = 0!
  have htel : ∀ n, fpsMul (fun k => finSum (k + 1) (fun m => phi_fps m k)) oneMinusF n = fpsOne n := by
    intro n
    simp only [fpsMul]
    have hpad : finSum (n + 1) (fun k => finSum (k + 1) (fun m => phi_fps m k) * oneMinusF (n - k)) =
                finSum (n + 1) (fun m => fpsMul (phi_fps m) oneMinusF n) := by
      have ha : finSum (n + 1) (fun k => finSum (k + 1) (fun m => phi_fps m k) * oneMinusF (n - k)) =
                finSum (n + 1) (fun k => finSum (n + 1) (fun m => phi_fps m k * oneMinusF (n - k))) := by
        apply finSum_congr; intro k hk
        rw [← finSum_mul_right]
        have hp : ∀ t, k ≤ t →
            finSum (k + 1) (fun m => phi_fps m k * oneMinusF (n - k)) =
            finSum (t + 1) (fun m => phi_fps m k * oneMinusF (n - k)) := by
          intro t hkt
          induction t with
          | zero =>
            have hk0 : k = 0 := by omega
            rw [hk0]
          | succ t ih =>
            by_cases hle : k ≤ t
            · rw [finSum_succ (t + 1), ← ih hle]
              have hz : phi_fps (t + 1) k = 0 := fpsPow_F_eq_zero_of_lt (t + 1) k (by omega)
              rw [hz]; grind
            · have hkeq : k = t + 1 := by omega
              rw [hkeq]
        exact hp n (by omega)
      rw [ha, finSum_swap]; rfl
    rw [hpad]
    have hstep : ∀ m, fpsMul (phi_fps m) oneMinusF n = phi_fps m n - phi_fps (m + 1) n := by
      intro m
      simp only [fpsMul, phi_fps, fpsPow]
      have hc : finSum (n + 1) (fun k => fpsPow F_cat m k * oneMinusF (n - k)) =
                finSum (n + 1) (fun k => fpsPow F_cat m k * fpsOne (n - k)) -
                finSum (n + 1) (fun k => fpsPow F_cat m k * F_cat (n - k)) := by
        have hsub : finSum (n + 1) (fun k => fpsPow F_cat m k * oneMinusF (n - k)) +
                    finSum (n + 1) (fun k => fpsPow F_cat m k * F_cat (n - k)) =
                    finSum (n + 1) (fun k => fpsPow F_cat m k * fpsOne (n - k)) := by
          rw [← finSum_add]
          apply finSum_congr; intro k _
          rw [oneMinusF_eq]; grind
        grind
      rw [hc]
      have h1 := fpsMul_one_right (fpsPow F_cat m) n
      simp only [fpsMul] at h1
      rw [h1]
    have htel2 : ∀ M (a : Nat → Rat), finSum M (fun m => a m - a (m + 1)) = a 0 - a M := by
      intro M a
      induction M with
      | zero => simp only [finSum]; grind
      | succ M ih => simp only [finSum_succ, ih]; grind
    have hc2 : finSum (n + 1) (fun m => fpsMul (phi_fps m) oneMinusF n) =
               finSum (n + 1) (fun m => phi_fps m n - phi_fps (m + 1) n) := by
      apply finSum_congr; intro m _; exact hstep m
    rw [hc2, htel2 (n + 1) (fun m => phi_fps m n)]
    have hz : phi_fps (n + 1) n = 0 := fpsPow_F_eq_zero_of_lt (n + 1) n (by omega)
    rw [hz]; simp only [phi_fps, fpsPow]; grind
  exact htel N

/-- Exact finite-N identity (valid for ALL N ≥ 0):
    sum_{ell=0}^N phi_fps(ell, N) * u_ssrw(ell) = b_ref(N). -/
theorem sum_phi_u_eq_b (N : Nat) : S_phi_u N = b_ref N := by
  -- Both S_phi_u and b_ref satisfy f^4 * (1 - z) = 1 and f(0) = 1!
  have hS4 : ∀ n, fpsMul (fpsMul (fpsMul S_phi_u S_phi_u) (fpsMul S_phi_u S_phi_u))
                    (fpsMul oneMinusF oneMinusF) n = fpsOne n := by
    intro n
    have hA : fpsMul (fpsMul S_phi_u S_phi_u) oneMinusF = fpsOne := by
      funext k; exact S_phi_u_sq_mul_oneMinusF k
    -- Rearrange (S^2 * S^2) * (M * M) = (S^2 * M) * (S^2 * M) = 1 * 1 = 1
    have hcomm : ∀ a b c d, fpsMul (fpsMul a b) (fpsMul c d) n = fpsMul (fpsMul a c) (fpsMul b d) n := by
      intro a b c d
      rw [fpsMul_assoc a b (fpsMul c d)]
      have h1 : fpsMul b (fpsMul c d) = fpsMul c (fpsMul b d) := by
        funext k
        rw [← fpsMul_assoc b c d]
        have hbc : fpsMul b c = fpsMul c b := by funext j; exact fpsMul_comm b c j
        rw [hbc, fpsMul_assoc c b d]
      rw [h1, ← fpsMul_assoc a c (fpsMul b d)]
    rw [hcomm, hA, fpsMul_one_left]
  have hB4 : ∀ n, fpsMul (fpsMul (fpsMul b_ref b_ref) (fpsMul b_ref b_ref))
                    (fpsMul oneMinusF oneMinusF) n = fpsOne n := by
    intro n
    have hbb : fpsMul b_ref b_ref = u_ssrw := by funext k; exact b_conv_sq k
    have huu : fpsMul u_ssrw u_ssrw = fun _ => 1 := by funext k; exact u_conv_sq k
    rw [hbb, huu]
    change finSum (n + 1) (fun k => (1 : Rat) * fpsMul oneMinusF oneMinusF (n - k)) = fpsOne n
    have h1 : finSum (n + 1) (fun k => (1 : Rat) * fpsMul oneMinusF oneMinusF (n - k)) =
              finSum (n + 1) (fun k => if n - k = 0 then (1 : Rat) else if n - k = 1 then -1 else 0) := by
      apply finSum_congr; intro k _
      rw [oneMinusF_sq]; grind
    rw [h1]
    cases n with
    | zero => simp only [finSum, fpsOne]; grind
    | succ m =>
      rw [finSum_succ (m + 1), finSum_succ m]
      have hz : finSum m (fun k => if m + 1 - k = 0 then (1 : Rat) else if m + 1 - k = 1 then -1 else 0) = 0 :=
        finSum_eq_zero (fun k hk => by
          have hne0 : m + 1 - k ≠ 0 := by omega
          have hne1 : m + 1 - k ≠ 1 := by omega
          simp [hne0, hne1])
      rw [hz]
      have hsub1 : m + 1 - m = 1 := by omega
      have hsub0 : m + 1 - (m + 1) = 0 := by omega
      rw [hsub1, hsub0]
      simp only [fpsOne]; grind
  have h4eq : ∀ n, fpsMul (fpsMul S_phi_u S_phi_u) (fpsMul S_phi_u S_phi_u) n =
                   fpsMul (fpsMul b_ref b_ref) (fpsMul b_ref b_ref) n := by
    intro n
    induction n with
    | zero =>
      have hS := hS4 0; have hB := hB4 0
      change finSum 1 (fun k => fpsMul (fpsMul S_phi_u S_phi_u) (fpsMul S_phi_u S_phi_u) k * fpsMul oneMinusF oneMinusF (0 - k)) = fpsOne 0 at hS
      change finSum 1 (fun k => fpsMul (fpsMul b_ref b_ref) (fpsMul b_ref b_ref) k * fpsMul oneMinusF oneMinusF (0 - k)) = fpsOne 0 at hB
      simp only [finSum, Nat.sub_zero, oneMinusF_sq, fpsOne] at hS hB
      grind
    | succ n ih =>
      have hS := hS4 (n + 1); have hB := hB4 (n + 1)
      have heval : ∀ f : Nat → Rat,
          fpsMul f (fpsMul oneMinusF oneMinusF) (n + 1) = f (n + 1) - f n := by
        intro f
        change finSum (n + 2) (fun k => f k * fpsMul oneMinusF oneMinusF (n + 1 - k)) = f (n + 1) - f n
        rw [finSum_succ (n + 1), finSum_succ n]
        have hz : finSum n (fun k => f k * fpsMul oneMinusF oneMinusF (n + 1 - k)) = 0 :=
          finSum_eq_zero (fun k hk => by
            rw [oneMinusF_sq]
            have hne0 : n + 1 - k ≠ 0 := by omega
            have hne1 : n + 1 - k ≠ 1 := by omega
            simp [hne0, hne1])
        rw [hz, oneMinusF_sq, oneMinusF_sq]
        have hsub1 : n + 1 - n = 1 := by omega
        have hsub0 : n + 1 - (n + 1) = 0 := by omega
        rw [hsub1, hsub0]; grind
      rw [heval] at hS hB
      grind
  have hS0 : S_phi_u 0 = 1 := by
    simp only [S_phi_u, finSum, phi_fps, fpsPow, fpsOne, u_ssrw_zero]; grind
  have hB0 : b_ref 0 = 1 := rfl
  have huniq_sq : ∀ (f g : Nat → Rat), f 0 = 1 → g 0 = 1 →
      (∀ k, fpsMul f f k = fpsMul g g k) → ∀ n, f n = g n := by
    intro f g hf0 hg0 heq n
    suffices ∀ m, m ≤ n → f m = g m from this n (Nat.le_refl n)
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      rw [hm0, hf0, hg0]
    | succ n ih =>
      intro m hm
      by_cases hle : m ≤ n
      · exact ih m hle
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        have h := heq (n + 1)
        simp only [fpsMul] at h
        rw [finSum_succ (n + 1), finSum_succ_shift n] at h
        rw [finSum_succ (n + 1), finSum_succ_shift n] at h
        have hmid : finSum n (fun i => f (i + 1) * f (n + 1 - (i + 1))) =
                    finSum n (fun i => g (i + 1) * g (n + 1 - (i + 1))) := by
          apply finSum_congr; intro i hi
          rw [ih (i + 1) (by omega), ih (n + 1 - (i + 1)) (by omega)]
        rw [hmid] at h
        have hsub0 : n + 1 - 0 = n + 1 := by omega
        have hsub1 : n + 1 - (n + 1) = 0 := by omega
        rw [hsub0, hsub1, hf0, hg0] at h
        grind
  have h2eq : ∀ n, fpsMul S_phi_u S_phi_u n = fpsMul b_ref b_ref n :=
    huniq_sq (fpsMul S_phi_u S_phi_u) (fpsMul b_ref b_ref)
      (by simp only [fpsMul, finSum, hS0]; grind)
      (by simp only [fpsMul, finSum, hB0]; grind) h4eq
  exact huniq_sq S_phi_u b_ref hS0 hB0 h2eq N

/-! ## Section 4A: Exact Ballot Formula and Rational Ratio/Tail Bounds for phi_fps -/

/-- Closed-form ballot probability phi(ell, 2N) = (ell / (2N - ell)) * C(2N - ell, N) / 2^(2N - ell). -/
def ballot_phi (ell N : Nat) : Rat :=
  if ell = 0 then (if N = 0 then 1 else 0)
  else if N < ell then 0
  else ((ell : Rat) / ((2 * N - ell : Nat) : Rat)) *
       (choose (2 * N - ell) N : Rat) / rpow 2 (2 * N - ell)

/-- Fundamental Catalan recurrence: 2 * F_cat(n) = (if n = 1 then 1 else 0) + (F_cat * F_cat)(n). -/
theorem F_cat_recurrence (n : Nat) :
    2 * F_cat n = (if n = 1 then 1 else 0) + fpsMul F_cat F_cat n := by
  have hsq := oneMinusF_sq n
  have hexp : fpsMul oneMinusF oneMinusF n =
      fpsOne n - 2 * F_cat n + fpsMul F_cat F_cat n := by
    simp only [fpsMul]
    have hc : finSum (n + 1) (fun k => oneMinusF k * oneMinusF (n - k)) =
              finSum (n + 1) (fun k => fpsOne k * fpsOne (n - k)) -
              finSum (n + 1) (fun k => fpsOne k * F_cat (n - k)) -
              finSum (n + 1) (fun k => F_cat k * fpsOne (n - k)) +
              finSum (n + 1) (fun k => F_cat k * F_cat (n - k)) := by
      have hsum : finSum (n + 1) (fun k => oneMinusF k * oneMinusF (n - k)) +
                  finSum (n + 1) (fun k => fpsOne k * F_cat (n - k)) +
                  finSum (n + 1) (fun k => F_cat k * fpsOne (n - k)) =
                  finSum (n + 1) (fun k => fpsOne k * fpsOne (n - k)) +
                  finSum (n + 1) (fun k => F_cat k * F_cat (n - k)) := by
        rw [← finSum_add, ← finSum_add, ← finSum_add]
        apply finSum_congr; intro k _
        rw [oneMinusF_eq k, oneMinusF_eq (n - k)]; grind
      grind
    rw [hc]
    have h1 := fpsMul_one_left fpsOne n
    have h2 := fpsMul_one_left F_cat n
    have h3 := fpsMul_one_right F_cat n
    simp only [fpsMul] at h1 h2 h3
    rw [h1, h2, h3]; grind
  rw [hexp] at hsq
  match n with
  | 0 => simp only [fpsOne] at hsq; grind
  | 1 => simp only [fpsOne] at hsq; grind
  | m + 2 => simp only [fpsOne] at hsq; grind

/-- Recurrence for phi_fps: for ell ≥ 1 and N ≥ 1,
    2 * phi_fps ell N = phi_fps (ell - 1) (N - 1) + phi_fps (ell + 1) N. -/
theorem phi_fps_recurrence (ell N : Nat) (hell : 1 ≤ ell) (hN : 1 ≤ N) :
    2 * phi_fps ell N = phi_fps (ell - 1) (N - 1) + phi_fps (ell + 1) N := by
  have heq : ell = (ell - 1) + 1 := by omega
  have h1 : phi_fps ell N = fpsMul (phi_fps (ell - 1)) F_cat N := by
    conv => lhs; rw [heq]
    rfl
  have h2 : phi_fps (ell + 1) N = fpsMul (phi_fps (ell - 1)) (fpsMul F_cat F_cat) N := by
    have heq2 : ell + 1 = (ell - 1) + 2 := by omega
    rw [heq2]
    change fpsPow F_cat ((ell - 1) + 2) N = fpsMul (fpsPow F_cat (ell - 1)) (fpsMul F_cat F_cat) N
    rw [fpsPow_add F_cat (ell - 1) 2 N]
    have hf2 : fpsPow F_cat 2 = fpsMul F_cat F_cat := by
      funext k
      simp only [fpsPow]
      have h1f : fpsMul fpsOne F_cat = F_cat := by funext j; exact fpsMul_one_left F_cat j
      rw [h1f]
    rw [hf2]
  rw [h1, h2]
  change 2 * finSum (N + 1) (fun k => phi_fps (ell - 1) k * F_cat (N - k)) =
         phi_fps (ell - 1) (N - 1) +
         finSum (N + 1) (fun k => phi_fps (ell - 1) k * fpsMul F_cat F_cat (N - k))
  rw [← finSum_mul_left]
  have hcomb : finSum (N + 1) (fun k => 2 * (phi_fps (ell - 1) k * F_cat (N - k))) =
               finSum (N + 1) (fun k => phi_fps (ell - 1) k * (if N - k = 1 then 1 else 0)) +
               finSum (N + 1) (fun k => phi_fps (ell - 1) k * fpsMul F_cat F_cat (N - k)) := by
    rw [← finSum_add]
    apply finSum_congr; intro k _
    have hr := F_cat_recurrence (N - k)
    grind
  rw [hcomb]
  have hpick : finSum (N + 1) (fun k => phi_fps (ell - 1) k * (if N - k = 1 then 1 else 0)) =
               phi_fps (ell - 1) (N - 1) := by
    have hN1 : N = (N - 1) + 1 := by omega
    conv => lhs; rw [hN1]
    rw [finSum_succ (N - 1 + 1), finSum_succ (N - 1)]
    have hz : finSum (N - 1) (fun k => phi_fps (ell - 1) k * (if (N - 1) + 1 - k = 1 then 1 else 0)) = 0 :=
      finSum_eq_zero (fun k hk => by
        have hne : (N - 1) + 1 - k ≠ 1 := by omega
        simp [hne])
    rw [hz]
    have hs1 : (N - 1) + 1 - (N - 1) = 1 := by omega
    have hs2 : (N - 1) + 1 - ((N - 1) + 1) = 0 := by omega
    rw [hs1, hs2]; simp; grind
  rw [hpick]

/-- Closed-form ballot_phi satisfies the exact same recurrence. -/
theorem ballot_phi_recurrence (ell N : Nat) (hell : 1 ≤ ell) (hN : 1 ≤ N) :
    2 * ballot_phi ell N = ballot_phi (ell - 1) (N - 1) + ballot_phi (ell + 1) N := by
  by_cases hle : N < ell
  · have hlt1 : N - 1 < ell - 1 ∨ ell - 1 = 0 := by omega
    have hlt2 : N < ell + 1 := by omega
    simp only [ballot_phi]
    have hne : ell ≠ 0 := by omega
    have hne2 : ell + 1 ≠ 0 := by omega
    simp only [hne, hne2, hle, hlt2, ite_false, ite_true]
    rcases hlt1 with h1 | h1
    · by_cases he0 : ell - 1 = 0
      · omega
      · simp only [he0, h1, ite_false, ite_true]; grind
    · omega
  · by_cases heq : ell = N
    · rw [heq]
      simp only [ballot_phi]
      have hne : N ≠ 0 := by omega
      have hne2 : N + 1 ≠ 0 := by omega
      have hlt2 : N < N + 1 := by omega
      have hnotlt : ¬(N < N) := by omega
      simp only [hne, hne2, hlt2, hnotlt, ite_false, ite_true]
      have hsub : 2 * N - N = N := by omega
      rw [hsub, choose_self]
      have hNpos : (N : Rat) ≠ 0 := natCast_ne_zero (by omega)
      by_cases hN1 : N = 1
      · rw [hN1]; simp only [Nat.sub_self, ite_true, rpow]; grind
      · have hne1 : N - 1 ≠ 0 := by omega
        have hnotlt1 : ¬(N - 1 < N - 1) := by omega
        simp only [hne1, hnotlt1, ite_false]
        have hsub1 : 2 * (N - 1) - (N - 1) = N - 1 := by omega
        rw [hsub1, choose_self]
        have hN1pos : ((N - 1 : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
        have hpow : rpow 2 N = rpow 2 (N - 1) * 2 := by
          have : N = (N - 1) + 1 := by omega
          conv => lhs; rw [this]
          rfl
        have hpne : rpow 2 (N - 1) ≠ 0 := by
          have := rpow_pos (show (0 : Rat) < 2 by grind) (N - 1); grind
        rw [hpow]; grind
    · -- 1 ≤ ell < N
      have hlt : ell < N := by omega
      have hnotlt : ¬(N < ell) := by omega
      have hnotlt2 : ¬(N < ell + 1) := by omega
      have hne : ell ≠ 0 := by omega
      have hne2 : ell + 1 ≠ 0 := by omega
      by_cases hell1 : ell = 1
      · subst hell1
        simp only [ballot_phi, hne, hne2, hnotlt, hnotlt2, ite_false, Nat.sub_self, ite_true]
        have hNm1 : N - 1 ≠ 0 := by omega
        simp only [hNm1, ite_false]
        have hm : 2 * N - 1 = (2 * N - 2) + 1 := by omega
        have hpow : rpow 2 (2 * N - 1) = rpow 2 (2 * N - 2) * 2 := by rw [hm]; rfl
        have hpne : rpow 2 (2 * N - 2) ≠ 0 := by
          have := rpow_pos (show (0 : Rat) < 2 by grind) (2 * N - 2); grind
        have habs : (N - 1) * choose (2 * N - 1) N = (2 * N - 1) * choose (2 * N - 2) N := by
          have hsym1 := choose_symm (2 * N - 1) (N - 1) (by omega)
          have hsym2 := choose_symm (2 * N - 2) (N - 2) (by omega)
          have hs1 : 2 * N - 1 - (N - 1) = N := by omega
          have hs2 : 2 * N - 2 - (N - 2) = N := by omega
          rw [hs1] at hsym1; rw [hs2] at hsym2
          rw [hsym1, hsym2]
          have h1 : 2 * N - 1 = (2 * N - 2) + 1 := by omega
          have h2 : N - 1 = (N - 2) + 1 := by omega
          have ha := choose_absorption (2 * N - 2) (N - 2)
          rw [← h1, ← h2] at ha; exact ha
        have habsR : (((N - 1 : Nat) : Rat) * (choose (2 * N - 1) N : Rat)) =
                     (((2 * N - 1 : Nat) : Rat) * (choose (2 * N - 2) N : Rat)) := by
          have := congrArg (fun k : Nat => (k : Rat)) habs; grind
        have h2N2 : ((2 * N - 2 : Nat) : Rat) = 2 * ((N - 1 : Nat) : Rat) := by
          have : 2 * N - 2 = 2 * (N - 1) := by omega
          have := congrArg (fun k : Nat => (k : Rat)) this; grind
        have hne_a : ((2 * N - 1 : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
        have hne_b : ((N - 1 : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
        rw [hpow, h2N2]; grind
      · -- 2 ≤ ell < N
        have hne1 : ell - 1 ≠ 0 := by omega
        have hnotlt1 : ¬(N - 1 < ell - 1) := by omega
        simp only [ballot_phi, hne, hne1, hne2, hnotlt, hnotlt1, hnotlt2, ite_false]
        have hm1 : 2 * (N - 1) - (ell - 1) = 2 * N - ell - 1 := by omega
        have hm2 : 2 * N - (ell + 1) = 2 * N - ell - 1 := by omega
        have hm : 2 * N - ell = (2 * N - ell - 1) + 1 := by omega
        rw [hm1, hm2]
        have hpow : rpow 2 (2 * N - ell) = rpow 2 (2 * N - ell - 1) * 2 := by rw [hm]; rfl
        have hpne : rpow 2 (2 * N - ell - 1) ≠ 0 := by
          have := rpow_pos (show (0 : Rat) < 2 by grind) (2 * N - ell - 1); grind
        have habs1 : N * choose (2 * N - ell) N = (2 * N - ell) * choose (2 * N - ell - 1) (N - 1) := by
          have hN' : N = (N - 1) + 1 := by omega
          have ha := choose_absorption (2 * N - ell - 1) (N - 1)
          rw [← hm, ← hN'] at ha; exact ha
        have habs2 : (N - ell) * choose (2 * N - ell) N = (2 * N - ell) * choose (2 * N - ell - 1) N := by
          have hsym1 := choose_symm (2 * N - ell) (N - ell) (by omega)
          have hsym2 := choose_symm (2 * N - ell - 1) (N - ell - 1) (by omega)
          have hs1 : 2 * N - ell - (N - ell) = N := by omega
          have hs2 : 2 * N - ell - 1 - (N - ell - 1) = N := by omega
          rw [hs1] at hsym1; rw [hs2] at hsym2
          rw [hsym1, hsym2]
          have hne_sub : N - ell = (N - ell - 1) + 1 := by omega
          have ha := choose_absorption (2 * N - ell - 1) (N - ell - 1)
          rw [← hm, ← hne_sub] at ha; exact ha
        have habs1R : (N : Rat) * (choose (2 * N - ell) N : Rat) =
                      ((2 * N - ell : Nat) : Rat) * (choose (2 * N - ell - 1) (N - 1) : Rat) := by
          have := congrArg (fun k : Nat => (k : Rat)) habs1; grind
        have habs2R : ((N - ell : Nat) : Rat) * (choose (2 * N - ell) N : Rat) =
                      ((2 * N - ell : Nat) : Rat) * (choose (2 * N - ell - 1) N : Rat) := by
          have := congrArg (fun k : Nat => (k : Rat)) habs2; grind
        have hcast1 : ((ell - 1 : Nat) : Rat) = (ell : Rat) - 1 := by
          have : ell = (ell - 1) + 1 := by omega
          have := congrArg (fun k : Nat => (k : Rat)) this; grind
        have hcast2 : ((N - ell : Nat) : Rat) = (N : Rat) - (ell : Rat) := by
          have : (N - ell) + ell = N := by omega
          have := congrArg (fun k : Nat => (k : Rat)) this; grind
        have hcast3 : ((2 * N - ell - 1 : Nat) : Rat) = ((2 * N - ell : Nat) : Rat) - 1 := by
          have := congrArg (fun k : Nat => (k : Rat)) hm; grind
        have hcast4 : ((2 * N - ell : Nat) : Rat) = 2 * (N : Rat) - (ell : Rat) := by
          have : (2 * N - ell) + ell = 2 * N := by omega
          have := congrArg (fun k : Nat => (k : Rat)) this; grind
        have hne_m : ((2 * N - ell : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
        have hne_m1 : ((2 * N - ell - 1 : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
        rw [hpow]; grind

/-- Exact equality: phi_fps ell N = ballot_phi ell N for ALL ell, N : Nat! -/
theorem phi_fps_eq_ballot : ∀ ell N : Nat, phi_fps ell N = ballot_phi ell N := by
  -- Strong induction on m = 2 * N - ell
  suffices ∀ m ell N : Nat, 2 * N - ell ≤ m → phi_fps ell N = ballot_phi ell N from
    fun ell N => this (2 * N - ell) ell N (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro ell N hm
    by_cases h0 : ell = 0
    · subst h0
      have hN0 : N = 0 := by omega
      subst hN0
      simp [phi_fps, fpsPow, fpsOne, ballot_phi]
    · by_cases hlt : N < ell
      · change fpsPow F_cat ell N = ballot_phi ell N
        rw [fpsPow_F_eq_zero_of_lt ell N hlt]
        simp [ballot_phi, h0, hlt]
      · omega
  | succ m ih =>
    intro ell N hm
    by_cases h0 : ell = 0
    · subst h0
      simp only [phi_fps, fpsPow, fpsOne, ballot_phi, ite_true]
    · by_cases hlt : N < ell
      · change fpsPow F_cat ell N = ballot_phi ell N
        rw [fpsPow_F_eq_zero_of_lt ell N hlt]
        simp [ballot_phi, h0, hlt]
      · have hN1 : 1 ≤ N := by omega
        have hell1 : 1 ≤ ell := by omega
        have hr1 := phi_fps_recurrence ell N hell1 hN1
        have hr2 := ballot_phi_recurrence ell N hell1 hN1
        have ih1 := ih (ell - 1) (N - 1) (by omega)
        have ih2 := ih (ell + 1) N (by omega)
        grind

theorem phi_fps_nonneg (ell N : Nat) : 0 ≤ phi_fps ell N := by
  rw [phi_fps_eq_ballot]
  simp only [ballot_phi]
  by_cases h0 : ell = 0
  · simp only [h0, ite_true]
    by_cases hN : N = 0 <;> simp only [hN, ite_true, ite_false] <;> grind
  · simp only [h0, ite_false]
    by_cases hlt : N < ell
    · simp only [hlt, ite_true]; exact Rat.le_refl
    · simp only [hlt, ite_false]
      have h1 : (0 : Rat) ≤ (ell : Rat) / ((2 * N - ell : Nat) : Rat) := by
        have := rat_div_pos (natCast_pos (by omega : 0 < ell)) (natCast_pos (by omega : 0 < 2 * N - ell))
        grind
      have h2 : (0 : Rat) ≤ (choose (2 * N - ell) N : Rat) := by grind
      have h3 : 0 ≤ ((ell : Rat) / ((2 * N - ell : Nat) : Rat)) * (choose (2 * N - ell) N : Rat) :=
        rat_mul_nonneg h1 h2
      have h4 := rat_div_le_div_of_nonneg (rpow_pos (show (0 : Rat) < 2 by grind) (2 * N - ell)) h3
      grind

/-- Exact 1-step ratio of phi_fps in N:
    for 1 ≤ ell < N,
    phi_fps ell (N - 1) * ((2N - ell - 1) * (2N - ell - 2)) = phi_fps ell N * (4 * N * (N - ell)). -/
theorem phi_fps_step_N (ell N : Nat) (hell : 1 ≤ ell) (hlt : ell < N) :
    phi_fps ell (N - 1) * (((2 * N - ell - 1 : Nat) : Rat) * ((2 * N - ell - 2 : Nat) : Rat)) =
    phi_fps ell N * (4 * (N : Rat) * ((N - ell : Nat) : Rat)) := by
  rw [phi_fps_eq_ballot, phi_fps_eq_ballot]
  simp only [ballot_phi]
  have hne : ell ≠ 0 := by omega
  have hnot1 : ¬(N < ell) := by omega
  have hnot2 : ¬(N - 1 < ell) := by omega
  simp only [hne, hnot1, hnot2, ite_false]
  have hm_eq : 2 * (N - 1) - ell = 2 * N - ell - 2 := by omega
  rw [hm_eq]
  -- Two absorption identities relating C(2N - ell, N) and C(2N - ell - 2, N - 1):
  -- (1) N * C(m, N) = m * C(m - 1, N - 1)
  -- (2) (m - N) * C(m - 1, N - 1) = (m - 1) * C(m - 2, N - 1)   (note m - N = N - ell)
  have hm1 : 2 * N - ell = (2 * N - ell - 1) + 1 := by omega
  have hm2 : 2 * N - ell - 1 = (2 * N - ell - 2) + 1 := by omega
  have hN1 : N = (N - 1) + 1 := by omega
  have habs1 : N * choose (2 * N - ell) N = (2 * N - ell) * choose (2 * N - ell - 1) (N - 1) := by
    have ha := choose_absorption (2 * N - ell - 1) (N - 1)
    rw [← hm1, ← hN1] at ha; exact ha
  have habs2 : (N - ell) * choose (2 * N - ell - 1) (N - 1) =
               (2 * N - ell - 1) * choose (2 * N - ell - 2) (N - 1) := by
    have hsym1 := choose_symm (2 * N - ell - 1) (N - ell) (by omega)
    have hsym2 := choose_symm (2 * N - ell - 2) (N - ell - 1) (by omega)
    have hs1 : 2 * N - ell - 1 - (N - ell) = N - 1 := by omega
    have hs2 : 2 * N - ell - 2 - (N - ell - 1) = N - 1 := by omega
    rw [hs1] at hsym1; rw [hs2] at hsym2
    rw [hsym1, hsym2]
    have hne_sub : N - ell = (N - ell - 1) + 1 := by omega
    have ha := choose_absorption (2 * N - ell - 2) (N - ell - 1)
    rw [← hm2, ← hne_sub] at ha; exact ha
  have habs1R : (N : Rat) * (choose (2 * N - ell) N : Rat) =
                ((2 * N - ell : Nat) : Rat) * (choose (2 * N - ell - 1) (N - 1) : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) habs1; grind
  have habs2R : ((N - ell : Nat) : Rat) * (choose (2 * N - ell - 1) (N - 1) : Rat) =
                ((2 * N - ell - 1 : Nat) : Rat) * (choose (2 * N - ell - 2) (N - 1) : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) habs2; grind
  have hpow : rpow 2 (2 * N - ell) = rpow 2 (2 * N - ell - 2) * 4 := by
    rw [hm1, hm2]; simp only [rpow]; grind
  have hpne : rpow 2 (2 * N - ell - 2) ≠ 0 := by
    have := rpow_pos (show (0 : Rat) < 2 by grind) (2 * N - ell - 2); grind
  have hne_m : ((2 * N - ell : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
  have hne_m2 : ((2 * N - ell - 2 : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
  rw [hpow]; grind

/-- Upper bound on C(2N - ell, N) / 2^(2N - ell) via 1-step decrease in ell:
    C(2N - (ell + 1), N) / 2^(2N - ell - 1) = ((2N - 2ell) / (2N - ell)) * C(2N - ell, N) / 2^(2N - ell). -/
def binomTail (ell N : Nat) : Rat :=
  (choose (2 * N - ell) N : Rat) / rpow 2 (2 * N - ell)

theorem binomTail_zero (N : Nat) : binomTail 0 N = u_ssrw N := by
  simp only [binomTail, Nat.sub_zero, u_ssrw, rpow_two_even]

theorem binomTail_step (ell N : Nat) (hlt : ell < N) :
    binomTail (ell + 1) N =
    binomTail ell N * (((2 * (N - ell) : Nat) : Rat) / ((2 * N - ell : Nat) : Rat)) := by
  simp only [binomTail]
  have hm : 2 * N - ell = (2 * N - (ell + 1)) + 1 := by omega
  have hpow : rpow 2 (2 * N - ell) = rpow 2 (2 * N - (ell + 1)) * 2 := by rw [hm]; rfl
  have hpne : rpow 2 (2 * N - (ell + 1)) ≠ 0 := by
    have := rpow_pos (show (0 : Rat) < 2 by grind) (2 * N - (ell + 1)); grind
  have habs : (N - ell) * choose (2 * N - ell) N = (2 * N - ell) * choose (2 * N - (ell + 1)) N := by
    have hsym1 := choose_symm (2 * N - ell) (N - ell) (by omega)
    have hsym2 := choose_symm (2 * N - (ell + 1)) (N - ell - 1) (by omega)
    have hs1 : 2 * N - ell - (N - ell) = N := by omega
    have hs2 : 2 * N - (ell + 1) - (N - ell - 1) = N := by omega
    rw [hs1] at hsym1; rw [hs2] at hsym2
    rw [hsym1, hsym2]
    have hne_sub : N - ell = (N - ell - 1) + 1 := by omega
    have ha := choose_absorption (2 * N - (ell + 1)) (N - ell - 1)
    rw [← hm, ← hne_sub] at ha; exact ha
  have habsR : ((N - ell : Nat) : Rat) * (choose (2 * N - ell) N : Rat) =
               ((2 * N - ell : Nat) : Rat) * (choose (2 * N - (ell + 1)) N : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) habs; grind
  have hne_m : ((2 * N - ell : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
  have h2ne : ((2 * (N - ell) : Nat) : Rat) = 2 * ((N - ell : Nat) : Rat) := by grind
  rw [hpow, h2ne]; grind

theorem binomTail_nonneg (ell N : Nat) : 0 ≤ binomTail ell N := by
  simp only [binomTail]
  have h := rat_div_le_div_of_nonneg (rpow_pos (show (0 : Rat) < 2 by grind) (2 * N - ell))
              (show (0 : Rat) ≤ (choose (2 * N - ell) N : Rat) by grind)
  grind

theorem binomTail_antitone_step (ell N : Nat) (hlt : ell < N) :
    binomTail (ell + 1) N ≤ binomTail ell N := by
  rw [binomTail_step ell N hlt]
  have hle : (((2 * (N - ell) : Nat) : Rat) / ((2 * N - ell : Nat) : Rat)) ≤ 1 := by
    rw [rat_div_le_iff (natCast_pos (by omega))]
    have h1 := natCast_le (show 2 * (N - ell) ≤ 2 * N - ell by omega)
    grind
  have h := rat_mul_le_mul_of_nonneg_left (binomTail_nonneg ell N) hle
  grind

theorem binomTail_le_u : ∀ (ell N : Nat), ell ≤ N → binomTail ell N ≤ u_ssrw N
  | 0, N, _ => by rw [binomTail_zero]; exact Rat.le_refl
  | ell + 1, N, h =>
    Rat.le_trans (binomTail_antitone_step ell N (by omega)) (binomTail_le_u ell N (by omega))

/-- Elementary upper bound: for 1 ≤ ell ≤ N, phi_fps ell N ≤ (ell / N) * u_ssrw N. -/
theorem phi_fps_le_ell_div_N_mul_u (ell N : Nat) (hell : 1 ≤ ell) (hle : ell ≤ N) :
    phi_fps ell N ≤ ((ell : Rat) / (N : Rat)) * u_ssrw N := by
  rw [phi_fps_eq_ballot]
  simp only [ballot_phi]
  have hne : ell ≠ 0 := by omega
  have hnot : ¬(N < ell) := by omega
  simp only [hne, hnot, ite_false]
  have hbt : ((ell : Rat) / ((2 * N - ell : Nat) : Rat)) * (choose (2 * N - ell) N : Rat) /
             rpow 2 (2 * N - ell) =
             ((ell : Rat) / ((2 * N - ell : Nat) : Rat)) * binomTail ell N := by
    simp only [binomTail]; grind
  rw [hbt]
  have h1 : ((ell : Rat) / ((2 * N - ell : Nat) : Rat)) ≤ (ell : Rat) / (N : Rat) := by
    rw [rat_div_le_iff (natCast_pos (by omega))]
    have hmul : (ell : Rat) / (N : Rat) * ((2 * N - ell : Nat) : Rat) =
                ((ell : Rat) * ((2 * N - ell : Nat) : Rat)) / (N : Rat) := by grind
    rw [hmul, rat_le_div_iff (natCast_pos (by omega))]
    exact rat_mul_le_mul_of_nonneg_left (by grind : (0 : Rat) ≤ (ell : Rat))
      (natCast_le (show N ≤ 2 * N - ell by omega))
  have h2 := binomTail_le_u ell N hle
  have hstep1 := rat_mul_le_mul_of_nonneg_right (binomTail_nonneg ell N) h1
  have hstep2 := rat_mul_le_mul_of_nonneg_left
    (show (0 : Rat) ≤ (ell : Rat) / (N : Rat) from by
      have := rat_div_pos (natCast_pos (by omega : 0 < ell)) (natCast_pos (by omega : 0 < N)); grind) h2
  exact Rat.le_trans hstep1 hstep2

/-- Bernoulli inequality on Rat: for 0 ≤ x ≤ 1, (1 - x)^k * (1 + k * x) ≤ 1. -/
theorem rat_bernoulli_inv {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : Nat, rpow (1 - x) k * (1 + (k : Rat) * x) ≤ 1
  | 0 => by simp only [rpow]; grind
  | k + 1 => by
    simp only [rpow]
    have ih := rat_bernoulli_inv hx0 hx1 k
    have h1x : 0 ≤ 1 - x := by grind
    have hpow_nn : 0 ≤ rpow (1 - x) k := rpow_nonneg h1x k
    have hstep : (1 - x) * (1 + ((k + 1 : Nat) : Rat) * x) ≤ 1 + (k : Rat) * x := by
      have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      rw [hk1]
      have hx2 : 0 ≤ ((k : Rat) + 1) * (x * x) :=
        rat_mul_nonneg (by grind) (rat_mul_nonneg hx0 hx0)
      grind
    have hmul := rat_mul_le_mul_of_nonneg_left hpow_nn hstep
    have hre : rpow (1 - x) k * (1 - x) * (1 + ((k + 1 : Nat) : Rat) * x) =
               rpow (1 - x) k * ((1 - x) * (1 + ((k + 1 : Nat) : Rat) * x)) := by grind
    rw [hre]
    exact Rat.le_trans hmul ih

/-- Polynomial decay bound on binomTail(ell, N) for ell ≤ N:
    for any k with 2 * k ≤ ell ≤ N,
    binomTail ell N * (1 + k^2 / (2 * N)) ≤ u_ssrw N. -/
theorem binomTail_poly_decay (ell N k : Nat) (h2k : 2 * k ≤ ell) (hle : ell ≤ N) (hN : 1 ≤ N) :
    binomTail ell N * (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) ≤ u_ssrw N := by
  -- For j ∈ [k, 2k - 1], each step multiplies by (2(N - j))/(2N - j) ≤ 1 - k / (2N).
  have hstep_k : ∀ j, k ≤ j → j < N →
      binomTail (j + 1) N ≤ binomTail j N * (1 - (k : Rat) / ((2 * N : Nat) : Rat)) := by
    intro j hkj hjN
    rw [binomTail_step j N hjN]
    apply rat_mul_le_mul_of_nonneg_left (binomTail_nonneg j N)
    -- (2(N - j)) / (2N - j) = 1 - j / (2N - j) ≤ 1 - k / (2N)
    have h2Nj : 0 < 2 * N - j := by omega
    have h2N : 0 < 2 * N := by omega
    have h1 : ((2 * (N - j) : Nat) : Rat) / ((2 * N - j : Nat) : Rat) =
              1 - (j : Rat) / ((2 * N - j : Nat) : Rat) := by
      have hnat : 2 * (N - j) + j = 2 * N - j := by omega
      have hR := congrArg (fun m : Nat => (m : Rat)) hnat
      have hne : ((2 * N - j : Nat) : Rat) ≠ 0 := natCast_ne_zero h2Nj
      grind
    rw [h1]
    have h2 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ (j : Rat) / ((2 * N - j : Nat) : Rat) := by
      rw [rat_div_le_iff (natCast_pos h2N)]
      have hmul : (j : Rat) / ((2 * N - j : Nat) : Rat) * ((2 * N : Nat) : Rat) =
                  ((j : Rat) * ((2 * N : Nat) : Rat)) / ((2 * N - j : Nat) : Rat) := by grind
      rw [hmul, rat_le_div_iff (natCast_pos h2Nj)]
      have h1a : (k : Rat) * ((2 * N - j : Nat) : Rat) ≤ (j : Rat) * ((2 * N - j : Nat) : Rat) :=
        rat_mul_le_mul_of_nonneg_right (by grind) (natCast_le hkj)
      have h1b : (j : Rat) * ((2 * N - j : Nat) : Rat) ≤ (j : Rat) * ((2 * N : Nat) : Rat) :=
        rat_mul_le_mul_of_nonneg_left (by grind) (natCast_le (show 2 * N - j ≤ 2 * N by omega))
      exact Rat.le_trans h1a h1b
    grind
  -- Apply k steps from k to 2k: binomTail (2k) N ≤ binomTail k N * (1 - k/(2N))^k
  have hpow_le : ∀ t, t ≤ k →
      binomTail (k + t) N ≤ binomTail k N * rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) t := by
    intro t ht
    induction t with
    | zero => simp only [Nat.add_zero, rpow]; grind
    | succ t ih =>
      have hlt : k + t < N := by omega
      have h1 := hstep_k (k + t) (by omega) hlt
      have h2 := ih (by omega)
      have h1x : 0 ≤ 1 - (k : Rat) / ((2 * N : Nat) : Rat) := by
        have hle1 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ 1 := by
          rw [rat_div_le_iff (natCast_pos (by omega))]
          have hle' := natCast_le (show k ≤ 2 * N by omega)
          grind
        grind
      have h3 := rat_mul_le_mul_of_nonneg_right h1x h2
      have hadd : k + (t + 1) = (k + t) + 1 := by omega
      rw [hadd]
      simp only [rpow]
      have h4 := Rat.le_trans h1 h3
      grind
  -- Chain binomTail ell N ≤ binomTail (2k) N ≤ binomTail k N * (1 - k/(2N))^k ≤ u_ssrw N * (1 - k/(2N))^k
  have hmono : ∀ a b, a ≤ b → b ≤ N → binomTail b N ≤ binomTail a N := by
    intro a b hab hbN
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact Rat.le_refl
    | succ b ih =>
      by_cases hle' : a ≤ b
      · exact Rat.le_trans (binomTail_antitone_step b N (by omega)) (ih hle' (by omega))
      · have heq : a = b + 1 := by omega
        rw [heq]; exact Rat.le_refl
  have hA := hmono (2 * k) ell h2k hle
  have hB := hpow_le k (Nat.le_refl k)
  have hkk : k + k = 2 * k := by omega
  rw [hkk] at hB
  have hC := binomTail_le_u k N (by omega)
  have hx0 : 0 ≤ (k : Rat) / ((2 * N : Nat) : Rat) := by
    have := rat_div_le_div_of_nonneg (natCast_pos (by omega : 0 < 2 * N)) (show (0 : Rat) ≤ (k : Rat) by grind)
    grind
  have hx1 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ 1 := by
    rw [rat_div_le_iff (natCast_pos (by omega))]
    have hle' := natCast_le (show k ≤ 2 * N by omega)
    grind
  have hpow_nn : 0 ≤ rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k := rpow_nonneg (by grind) k
  have hD := Rat.le_trans (Rat.le_trans hA hB) (rat_mul_le_mul_of_nonneg_right hpow_nn hC)
  have hfac_nn : 0 ≤ 1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) := by
    have := rat_div_le_div_of_nonneg (natCast_pos (by omega : 0 < 2 * N))
              (natCast_le (Nat.zero_le (k * k)))
    grind
  have hmul := rat_mul_le_mul_of_nonneg_right hfac_nn hD
  have hbern := rat_bernoulli_inv hx0 hx1 k
  have hcast_kk : ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) =
                  (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)) := by
    have hmul_k : ((k * k : Nat) : Rat) = (k : Rat) * (k : Rat) := Rat.natCast_mul k k
    have hne2N : ((2 * N : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
    rw [hmul_k]; grind
  rw [hcast_kk] at hmul
  have hu_nn : 0 ≤ u_ssrw N := by have := u_ssrw_pos N; grind
  have hfin := rat_mul_le_mul_of_nonneg_left hu_nn hbern
  have hre : u_ssrw N * rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
             (1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat))) =
             u_ssrw N * (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
             (1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)))) := by grind
  rw [hre] at hmul
  have hfin2 := Rat.le_trans hmul hfin
  grind

/-! ## Section 4B: Geometric Sums — Exact Tail, Parity, Exponential Tail, and Chebyshev -/

/-- Sum of independent Geom_0(2 * p_i) random variables for p_i ∈ ps. -/
def geomSumProb : List Rat → Nat → Rat
  | [], h => if h = 0 then 1 else 0
  | p :: ps, h =>
      finSum (h + 1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))

def listProd : List Rat → Rat
  | [] => 1
  | x :: xs => x * listProd xs

theorem geomSumProb_nonneg (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2) :
    ∀ h : Nat, 0 ≤ geomSumProb ps h := by
  induction ps with
  | nil => intro h; simp only [geomSumProb]; by_cases h0 : h = 0 <;> simp only [h0, ite_true, ite_false] <;> grind
  | cons p ps ih =>
    intro h
    simp only [geomSumProb]
    apply finSum_nonneg; intro g _
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => hps q (by simp [hq])
    have h1 : 0 ≤ (2 * p) * rpow (1 - 2 * p) g :=
      rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g)
    exact rat_mul_nonneg h1 (ih hps' (h - g))

/-- Exact geometric sum: sum_{g=0}^{M-1} (2p) * (1 - 2p)^g = 1 - (1 - 2p)^M. -/
theorem geom_partial_sum (p : Rat) :
    ∀ M : Nat, finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) = 1 - rpow (1 - 2 * p) M
  | 0 => by simp only [finSum, rpow]; grind
  | M + 1 => by
    rw [finSum_succ, geom_partial_sum p M]
    simp only [rpow]; grind

/-- Exact alternating geometric sum:
    sum_{g=0}^{M-1} (-1)^g * (2p) * (1 - 2p)^g = (p / (1 - p)) * (1 - (-(1 - 2p))^M). -/
theorem geom_alt_partial_sum (p : Rat) (hp : p ≠ 1) :
    ∀ M : Nat, finSum M (fun g => rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) =
               (p / (1 - p)) * (1 - rpow (-(1 - 2 * p)) M)
  | 0 => by simp only [finSum, rpow]; grind
  | M + 1 => by
    rw [finSum_succ, geom_alt_partial_sum p hp M]
    have hpow : ∀ k, rpow (-1 : Rat) k * rpow (1 - 2 * p) k = rpow (-(1 - 2 * p)) k := by
      intro k
      induction k with
      | zero => simp [rpow]
      | succ k ih => simp only [rpow]; grind
    have h1m : 1 - p ≠ 0 := by grind
    simp only [rpow]
    have hM := hpow M
    grind

/-- Tail probability: tail(ps, M) = 1 - sum_{h < M} geomSumProb ps h. -/
def geomTail (ps : List Rat) (M : Nat) : Rat :=
  1 - finSum M (geomSumProb ps)

/-- Exact recursion for geomTail (p :: ps) M:
    geomTail (p :: ps) M = (1 - 2p)^M + sum_{g < M} (2p)*(1-2p)^g * geomTail ps (M - g). -/
theorem geomTail_cons (p : Rat) (ps : List Rat) (M : Nat) :
    geomTail (p :: ps) M =
    rpow (1 - 2 * p) M +
    finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g)) := by
  simp only [geomTail]
  -- Swap sums in finSum M (geomSumProb (p :: ps)):
  have hswap : finSum M (geomSumProb (p :: ps)) =
               finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * finSum (M - g) (geomSumProb ps)) := by
    simp only [geomSumProb]
    -- Pad inner sum to M with if g ≤ h then ... else 0
    have hL : finSum M (fun h => finSum (h + 1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
              finSum M (fun h => finSum M (fun g => if g ≤ h then ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0)) := by
      apply finSum_congr; intro h hh
      have hp : ∀ t, h + 1 ≤ t →
          finSum (h + 1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g)) =
          finSum t (fun g => if g ≤ h then ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases hle : h + 1 ≤ t
          · have hr : finSum (t + 1) (fun g => if g ≤ h then ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) =
                      finSum t (fun g => if g ≤ h then ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) +
                      (if t ≤ h then ((2 * p) * rpow (1 - 2 * p) t) * geomSumProb ps (h - t) else 0) := finSum_succ t _
            rw [hr, ← ih hle]
            have hgt : ¬(t ≤ h) := by omega
            simp only [hgt, ite_false]; grind
          · have heq : h + 1 = t + 1 := by omega
            rw [heq]
            apply finSum_congr; intro g hg
            have hle' : g ≤ h := by omega
            simp [hle']
      exact hp M (by omega)
    rw [hL, finSum_swap]
    apply finSum_congr; intro g hg
    rw [← finSum_mul_left]
    -- Show finSum M (fun h => if g ≤ h then c * geomSumProb ps (h - g) else 0) = finSum (M - g) (fun k => c * geomSumProb ps k)
    have hsh : ∀ t, g ≤ t →
        finSum t (fun h => if g ≤ h then ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) =
        finSum (t - g) (fun k => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k) := by
      intro t ht
      induction t with
      | zero =>
        have hg0 : g = 0 := by omega
        rw [hg0]; simp [finSum]
      | succ t ih =>
        by_cases hle : g ≤ t
        · have hs : t + 1 - g = (t - g) + 1 := by omega
          rw [finSum_succ, ih hle, hs, finSum_succ]
          have hge : g ≤ t := hle
          simp only [hge, ite_true]
        · have heq : g = t + 1 := by omega
          rw [heq, Nat.sub_self, finSum_zero]
          apply finSum_eq_zero; intro h hh
          have hlt : ¬(t + 1 ≤ h) := by omega
          simp [hlt]
    exact hsh M (by omega)
  rw [hswap]
  have h1 : finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * (1 - finSum (M - g) (geomSumProb ps))) +
            finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * finSum (M - g) (geomSumProb ps)) =
            finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) := by
    rw [← finSum_add]
    apply finSum_congr; intro g _; grind
  rw [geom_partial_sum] at h1
  grind

theorem geomTail_nonneg (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2) :
    ∀ M : Nat, 0 ≤ geomTail ps M := by
  induction ps with
  | nil =>
    intro M
    simp only [geomTail, geomSumProb]
    cases M with
    | zero => simp only [finSum]; grind
    | succ M =>
      rw [finSum_succ_shift]
      have hz : finSum M (fun i => if i + 1 = 0 then (1 : Rat) else 0) = 0 :=
        finSum_eq_zero (fun i _ => by simp)
      rw [hz]; simp only [ite_true]; grind
  | cons p ps ih =>
    intro M
    rw [geomTail_cons]
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => hps q (by simp [hq])
    have h1 : 0 ≤ rpow (1 - 2 * p) M := rpow_nonneg (by grind) M
    have h2 : 0 ≤ finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g)) := by
      apply finSum_nonneg; intro g _
      exact rat_mul_nonneg (rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g)) (ih hps' (M - g))
    grind

/-- Exact parity bound for ANY sum of independent Geometric random variables:
    |sum_{h < M} (-1)^h geomSumProb ps h - prod_{p ∈ ps} (p / (1 - p))| ≤ geomTail ps M. -/
def geomAltSum (ps : List Rat) (M : Nat) : Rat :=
  finSum M (fun h => rpow (-1) h * geomSumProb ps h)

def geomParityProd (ps : List Rat) : Rat :=
  listProd (ps.map (fun p => p / (1 - p)))

theorem geomParityProd_bounds (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2) :
    0 ≤ geomParityProd ps ∧ geomParityProd ps ≤ 1 := by
  induction ps with
  | nil => simp only [geomParityProd, List.map, listProd]; grind
  | cons p ps ih =>
    simp only [geomParityProd, List.map, listProd]
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => hps q (by simp [hq])
    have ⟨h0, h1⟩ := ih hps'
    have hp0 : 0 ≤ p / (1 - p) := by
      have := rat_div_pos hp.1 (by grind : 0 < 1 - p); grind
    have hp1 : p / (1 - p) ≤ 1 := by
      rw [rat_div_le_iff (by grind : 0 < 1 - p)]; grind
    exact ⟨rat_mul_nonneg hp0 h0, Rat.le_trans (rat_mul_le_mul_of_nonneg_left hp0 h1) (by grind)⟩

theorem geomAltSum_bound (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2) :
    ∀ M : Nat,
      -(geomTail ps M) ≤ geomAltSum ps M - geomParityProd ps ∧
      geomAltSum ps M - geomParityProd ps ≤ geomTail ps M := by
  induction ps with
  | nil =>
    intro M
    simp only [geomAltSum, geomParityProd, List.map, listProd, geomTail, geomSumProb]
    cases M with
    | zero => simp only [finSum]; grind
    | succ M =>
      rw [finSum_succ_shift, finSum_succ_shift]
      have hz1 : finSum M (fun i => rpow (-1) (i + 1) * if i + 1 = 0 then (1 : Rat) else 0) = 0 :=
        finSum_eq_zero (fun i _ => by simp)
      have hz2 : finSum M (fun i => if i + 1 = 0 then (1 : Rat) else 0) = 0 :=
        finSum_eq_zero (fun i _ => by simp)
      rw [hz1, hz2]; simp only [rpow, ite_true]; grind
  | cons p ps ih =>
    intro M
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => hps q (by simp [hq])
    have ⟨hR0, hR1⟩ := geomParityProd_bounds ps hps'
    -- Swap sums in geomAltSum (p :: ps) M:
    have hswap : geomAltSum (p :: ps) M =
        finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * geomAltSum ps (M - g)) := by
      simp only [geomAltSum, geomSumProb]
      have hpow : ∀ a b, rpow (-1 : Rat) a * rpow (-1 : Rat) b = rpow (-1 : Rat) (a + b) := by
        intro a b
        induction b with
        | zero => simp [rpow]
        | succ b ihb =>
          have h1 : a + (b + 1) = (a + b) + 1 := by omega
          rw [h1]; simp only [rpow]; grind
      have hL : finSum M (fun h => rpow (-1) h * finSum (h + 1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
                finSum M (fun h => finSum M (fun g =>
                  if g ≤ h then (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow (-1) (h - g) * geomSumProb ps (h - g)) else 0)) := by
        apply finSum_congr; intro h hh
        rw [← finSum_mul_left]
        have hp_pad : ∀ t, h + 1 ≤ t →
            finSum (h + 1) (fun g => rpow (-1) h * (((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
            finSum t (fun g => if g ≤ h then (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow (-1) (h - g) * geomSumProb ps (h - g)) else 0) := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            by_cases hle : h + 1 ≤ t
            · have hr : finSum (t + 1) (fun g => if g ≤ h then (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow (-1) (h - g) * geomSumProb ps (h - g)) else 0) =
                        finSum t (fun g => if g ≤ h then (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow (-1) (h - g) * geomSumProb ps (h - g)) else 0) +
                        (if t ≤ h then (rpow (-1) t * ((2 * p) * rpow (1 - 2 * p) t)) * (rpow (-1) (h - t) * geomSumProb ps (h - t)) else 0) := finSum_succ t _
              rw [hr, ← iht hle]
              have hgt : ¬(t ≤ h) := by omega
              simp only [hgt, ite_false]; grind
            · have heq : h + 1 = t + 1 := by omega
              rw [heq]
              apply finSum_congr; intro g hg
              have hle' : g ≤ h := by omega
              simp only [hle', ite_true]
              have hadd : g + (h - g) = h := by omega
              have hp' := hpow g (h - g)
              rw [hadd] at hp'
              grind
        exact hp_pad M (by omega)
      rw [hL, finSum_swap]
      apply finSum_congr; intro g hg
      rw [← finSum_mul_left]
      have hsh : ∀ t, g ≤ t →
          finSum t (fun h => if g ≤ h then (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow (-1) (h - g) * geomSumProb ps (h - g)) else 0) =
          finSum (t - g) (fun k => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow (-1) k * geomSumProb ps k)) := by
        intro t ht
        induction t with
        | zero =>
        have hg0 : g = 0 := by omega
        rw [hg0]; simp [finSum]
        | succ t iht =>
          by_cases hle : g ≤ t
          · have hs : t + 1 - g = (t - g) + 1 := by omega
            rw [finSum_succ, iht hle, hs, finSum_succ]
            simp only [hle, ite_true]
          · have heq : g = t + 1 := by omega
            rw [heq, Nat.sub_self, finSum_zero]
            apply finSum_eq_zero; intro h hh
            have hlt : ¬(t + 1 ≤ h) := by omega
            simp [hlt]
      exact hsh M (by omega)
    rw [hswap, geomTail_cons]
    have hPcons : geomParityProd (p :: ps) = (p / (1 - p)) * geomParityProd ps := rfl
    rw [hPcons]
    -- Split: sum_{g<M} (-1)^g w_g A'(M-g) - (p/(1-p)) R'
    -- = sum_{g<M} (-1)^g w_g (A'(M-g) - R') + R' * (sum_{g<M} (-1)^g w_g - p/(1-p))
    have hdecomp :
        finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * geomAltSum ps (M - g)) -
        p / (1 - p) * geomParityProd ps =
        finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (geomAltSum ps (M - g) - geomParityProd ps)) +
        geomParityProd ps * (finSum M (fun g => rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) - p / (1 - p)) := by
      have h1 : finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (geomAltSum ps (M - g) - geomParityProd ps)) +
                geomParityProd ps * finSum M (fun g => rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) =
                finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * geomAltSum ps (M - g)) := by
        rw [← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro g _; grind
      grind
    rw [hdecomp, geom_alt_partial_sum p (by grind) M]
    -- Term 2 bound: |R' * (p/(1-p)) * (-(1-2p))^M| ≤ (1 - 2p)^M
    have hpow_abs : ∀ k, -(rpow (1 - 2 * p) k) ≤ rpow (-(1 - 2 * p)) k ∧
                         rpow (-(1 - 2 * p)) k ≤ rpow (1 - 2 * p) k := by
      intro k
      induction k with
      | zero => simp only [rpow]; grind
      | succ k ihk =>
        simp only [rpow]
        have hq : 0 ≤ 1 - 2 * p := by grind
        have h1 := rat_mul_le_mul_of_nonneg_right hq ihk.1
        have h2 := rat_mul_le_mul_of_nonneg_right hq ihk.2
        grind
    have ⟨hM1, hM2⟩ := hpow_abs M
    have hp0 : 0 ≤ p / (1 - p) := by have := rat_div_pos hp.1 (by grind : 0 < 1 - p); grind
    have hp1 : p / (1 - p) ≤ 1 := by rw [rat_div_le_iff (by grind : 0 < 1 - p)]; grind
    have hRp0 : 0 ≤ geomParityProd ps * (p / (1 - p)) := rat_mul_nonneg hR0 hp0
    have hRp1 : geomParityProd ps * (p / (1 - p)) ≤ 1 :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left hR0 hp1) (by grind)
    have hqM : 0 ≤ rpow (1 - 2 * p) M := rpow_nonneg (by grind) M
    have ht2_lo : -(rpow (1 - 2 * p) M) ≤
                  geomParityProd ps * (p / (1 - p) * (1 - rpow (-(1 - 2 * p)) M) - p / (1 - p)) := by
      have h1 := rat_mul_le_mul_of_nonneg_left hRp0 hM2
      have h2 := rat_mul_le_mul_of_nonneg_right hqM hRp1
      grind
    have ht2_hi : geomParityProd ps * (p / (1 - p) * (1 - rpow (-(1 - 2 * p)) M) - p / (1 - p)) ≤
                  rpow (1 - 2 * p) M := by
      have h1 := rat_mul_le_mul_of_nonneg_left hRp0 hM1
      have h2 := rat_mul_le_mul_of_nonneg_right hqM hRp1
      grind
    -- Term 1 bound: |sum_{g<M} (-1)^g w_g (A'(M-g) - R')| ≤ sum_{g<M} w_g * tail(ps, M-g)
    have hpm : ∀ g, rpow (-1 : Rat) g = 1 ∨ rpow (-1 : Rat) g = -1 := by
      intro g
      induction g with
      | zero => left; rfl
      | succ g ihg =>
        simp only [rpow]
        rcases ihg with h | h
        · right; grind
        · left; grind
    have ht1_lo : -(finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g))) ≤
                  finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (geomAltSum ps (M - g) - geomParityProd ps)) := by
      have hneg : -(finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g))) =
                  finSum M (fun g => -(((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g))) := by
        have := finSum_mul_left M (-1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g))
        have hc : finSum M (fun g => (-1) * (((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g))) =
                  finSum M (fun g => -(((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g))) := by
          apply finSum_congr; intro g _; grind
        grind
      rw [hneg]
      apply finSum_le; intro g _
      have hw : 0 ≤ (2 * p) * rpow (1 - 2 * p) g := rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g)
      have ⟨hlo, hhi⟩ := ih hps' (M - g)
      rcases hpm g with h1 | h1
      · rw [h1]; have := rat_mul_le_mul_of_nonneg_left hw hlo; grind
      · rw [h1]; have := rat_mul_le_mul_of_nonneg_left hw hhi; grind
    have ht1_hi : finSum M (fun g => (rpow (-1) g * ((2 * p) * rpow (1 - 2 * p) g)) * (geomAltSum ps (M - g) - geomParityProd ps)) ≤
                  finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g)) := by
      apply finSum_le; intro g _
      have hw : 0 ≤ (2 * p) * rpow (1 - 2 * p) g := rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g)
      have ⟨hlo, hhi⟩ := ih hps' (M - g)
      rcases hpm g with h1 | h1
      · rw [h1]; have := rat_mul_le_mul_of_nonneg_left hw hhi; grind
      · rw [h1]; have := rat_mul_le_mul_of_nonneg_left hw hlo; grind
    exact ⟨by grind, by grind⟩

/-- Mean and variance of sum of independent Geom_0(2 * p_i) random variables. -/
def geomMean (ps : List Rat) : Rat :=
  listSum (ps.map (fun p => (1 - 2 * p) / (2 * p)))

def geomVar (ps : List Rat) : Rat :=
  listSum (ps.map (fun p => (1 - 2 * p) / (4 * p * p)))

/-- Exact first-moment partial sum for a single Geom_0(2p):
    sum_{g < M} (g - mu_1(p)) * (2p) * (1 - 2p)^g = -M * (1 - 2p)^M. -/
theorem geom_first_central_partial (p : Rat) (hp : p ≠ 0) :
    ∀ M : Nat, finSum M (fun g => ((g : Rat) - (1 - 2 * p) / (2 * p)) * ((2 * p) * rpow (1 - 2 * p) g)) =
               -(M : Rat) * rpow (1 - 2 * p) M
  | 0 => by simp only [finSum, rpow]; grind
  | M + 1 => by
    rw [finSum_succ, geom_first_central_partial p hp M]
    simp only [rpow]
    have hM1 : ((M + 1 : Nat) : Rat) = (M : Rat) + 1 := by grind
    rw [hM1]; grind

/-- Exact second-moment partial sum for a single Geom_0(2p):
    sum_{g < M} (g - mu_1(p))^2 * (2p) * (1 - 2p)^g = V_1(p) * (1 - (1 - 2p)^M) - M^2 * (1 - 2p)^M. -/
theorem geom_second_central_partial (p : Rat) (hp : p ≠ 0) :
    ∀ M : Nat,
      finSum M (fun g => ((g : Rat) - (1 - 2 * p) / (2 * p)) * ((g : Rat) - (1 - 2 * p) / (2 * p)) *
                         ((2 * p) * rpow (1 - 2 * p) g)) =
      ((1 - 2 * p) / (4 * p * p)) * (1 - rpow (1 - 2 * p) M) - (M : Rat) * (M : Rat) * rpow (1 - 2 * p) M
  | 0 => by simp only [finSum, rpow]; grind
  | M + 1 => by
    rw [finSum_succ, geom_second_central_partial p hp M]
    simp only [rpow]
    have hM1 : ((M + 1 : Nat) : Rat) = (M : Rat) + 1 := by grind
    rw [hM1]; grind

/-- Rational exponential MGF bound for geomSumProb:
    if t ≥ 1 and ∀ p ∈ ps, t * (1 - 2p) ≤ 1 - p, then
    sum_{h < M} t^h * geomSumProb ps h ≤ 2^(ps.length). -/
theorem geomSumProb_mgf_bound (ps : List Rat) (t : Rat) (ht : 1 ≤ t)
    (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2 ∧ t * (1 - 2 * p) ≤ 1 - p) :
    ∀ M : Nat, finSum M (fun h => rpow t h * geomSumProb ps h) ≤ rpow 2 ps.length := by
  induction ps with
  | nil =>
    intro M
    simp only [List.length, rpow, geomSumProb]
    cases M with
    | zero => simp only [finSum]; grind
    | succ M =>
      rw [finSum_succ_shift]
      have hz : finSum M (fun i => rpow t (i + 1) * if i + 1 = 0 then (1 : Rat) else 0) = 0 :=
        finSum_eq_zero (fun i _ => by simp)
      rw [hz]; simp only [rpow, ite_true]; grind
  | cons p ps ih =>
    intro M
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 ∧ t * (1 - 2 * q) ≤ 1 - q :=
      fun q hq => hps q (by simp [hq])
    -- Swap sum: sum_{h<M} t^h sum_{g<=h} w_g P'(h-g) = sum_{g<M} t^g w_g sum_{k<M-g} t^k P'(k)
    have hpow : ∀ a b, rpow t a * rpow t b = rpow t (a + b) := by
      intro a b
      induction b with
      | zero => simp [rpow]
      | succ b ihb =>
        have h1 : a + (b + 1) = (a + b) + 1 := by omega
        rw [h1]; simp only [rpow]; grind
    have hswap : finSum M (fun h => rpow t h * geomSumProb (p :: ps) h) =
        finSum M (fun g => (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) *
                           finSum (M - g) (fun k => rpow t k * geomSumProb ps k)) := by
      simp only [geomSumProb]
      have hL : finSum M (fun h => rpow t h * finSum (h + 1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
                finSum M (fun h => finSum M (fun g =>
                  if g ≤ h then (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow t (h - g) * geomSumProb ps (h - g)) else 0)) := by
        apply finSum_congr; intro h hh
        rw [← finSum_mul_left]
        have hp_pad : ∀ s, h + 1 ≤ s →
            finSum (h + 1) (fun g => rpow t h * (((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
            finSum s (fun g => if g ≤ h then (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow t (h - g) * geomSumProb ps (h - g)) else 0) := by
          intro s hs
          induction s with
          | zero => omega
          | succ s ihs =>
            by_cases hle : h + 1 ≤ s
            · have hr : finSum (s + 1) (fun g => if g ≤ h then (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow t (h - g) * geomSumProb ps (h - g)) else 0) =
                        finSum s (fun g => if g ≤ h then (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow t (h - g) * geomSumProb ps (h - g)) else 0) +
                        (if s ≤ h then (rpow t s * ((2 * p) * rpow (1 - 2 * p) s)) * (rpow t (h - s) * geomSumProb ps (h - s)) else 0) := finSum_succ s _
              rw [hr, ← ihs hle]
              have hgt : ¬(s ≤ h) := by omega
              simp only [hgt, ite_false]; grind
            · have heq : h + 1 = s + 1 := by omega
              rw [heq]
              apply finSum_congr; intro g hg
              have hle' : g ≤ h := by omega
              simp only [hle', ite_true]
              have hadd : g + (h - g) = h := by omega
              have hp' := hpow g (h - g)
              rw [hadd] at hp'
              grind
        exact hp_pad M (by omega)
      rw [hL, finSum_swap]
      apply finSum_congr; intro g hg
      rw [← finSum_mul_left]
      have hsh : ∀ s, g ≤ s →
          finSum s (fun h => if g ≤ h then (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow t (h - g) * geomSumProb ps (h - g)) else 0) =
          finSum (s - g) (fun k => (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (rpow t k * geomSumProb ps k)) := by
        intro s hs
        induction s with
        | zero =>
          have hg0 : g = 0 := by omega
          rw [hg0]; simp [finSum]
        | succ s ihs =>
          by_cases hle : g ≤ s
          · have hsub : s + 1 - g = (s - g) + 1 := by omega
            rw [finSum_succ, ihs hle, hsub, finSum_succ]
            simp only [hle, ite_true]
          · have heq : g = s + 1 := by omega
            rw [heq, Nat.sub_self, finSum_zero]
            apply finSum_eq_zero; intro h hh
            have hlt : ¬(s + 1 ≤ h) := by omega
            simp [hlt]
      exact hsh M (by omega)
    rw [hswap]
    have hbound1 : finSum M (fun g => (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) *
                       finSum (M - g) (fun k => rpow t k * geomSumProb ps k)) ≤
                   finSum M (fun g => (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * rpow 2 ps.length) := by
      apply finSum_le; intro g _
      have hw : 0 ≤ rpow t g * ((2 * p) * rpow (1 - 2 * p) g) :=
        rat_mul_nonneg (rpow_nonneg (by grind) g) (rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g))
      exact rat_mul_le_mul_of_nonneg_left hw (ih hps' (M - g))
    rw [finSum_mul_right] at hbound1
    -- Bound single geometric MGF: sum_{g<M} (2p) * (t*(1-2p))^g ≤ 2
    have hsingle : finSum M (fun g => rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) ≤ 2 := by
      have hgeom : ∀ K, finSum K (fun g => rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) =
                        ((2 * p) / (1 - t * (1 - 2 * p))) * (1 - rpow (t * (1 - 2 * p)) K) := by
        intro K
        induction K with
        | zero => simp only [finSum, rpow]; grind
        | succ K ihK =>
          rw [finSum_succ, ihK]
          have hpK : rpow t K * rpow (1 - 2 * p) K = rpow (t * (1 - 2 * p)) K := by
            clear ihK
            induction K with
            | zero => simp [rpow]
            | succ k ihk => simp only [rpow]; grind
          have hne : 1 - t * (1 - 2 * p) ≠ 0 := by grind
          simp only [rpow]
          grind
      rw [hgeom M]
      have hqnn : 0 ≤ rpow (t * (1 - 2 * p)) M := rpow_nonneg (rat_mul_nonneg (by grind) (by grind)) M
      have h1m : 1 - rpow (t * (1 - 2 * p)) M ≤ 1 := by grind
      have hden_pos : 0 < 1 - t * (1 - 2 * p) := by grind
      have hfrac_pos : 0 ≤ (2 * p) / (1 - t * (1 - 2 * p)) := by
        have := rat_div_pos (by grind : 0 < 2 * p) hden_pos; grind
      have hfrac_le : (2 * p) / (1 - t * (1 - 2 * p)) ≤ 2 := by
        rw [rat_div_le_iff hden_pos]; grind
      have hstep := rat_mul_le_mul_of_nonneg_left hfrac_pos h1m
      grind
    have hr2_nn : 0 ≤ rpow 2 ps.length := rpow_nonneg (by grind) ps.length
    have hbound2 := rat_mul_le_mul_of_nonneg_right hr2_nn hsingle
    have hlen : rpow 2 (p :: ps).length = 2 * rpow 2 ps.length := by
      simp only [List.length, rpow]; grind
    rw [hlen]
    exact Rat.le_trans hbound1 (by grind)

/-- Exponential tail bound for geomTail ps M:
    geomTail ps M ≤ rpow 2 ps.length / rpow t M. -/
theorem rpow_le_one {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, rpow x n ≤ 1
  | 0 => by simp only [rpow]; grind
  | n + 1 => by
    simp only [rpow]
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right h0 (rpow_le_one h0 h1 n)) (by grind)

theorem rpow_two_ge_one : ∀ n : Nat, (1 : Rat) ≤ rpow 2 n
  | 0 => by simp only [rpow]; grind
  | n + 1 => by
    simp only [rpow]
    have h := rpow_two_ge_one n
    grind

theorem geomTail_exp_bound (ps : List Rat) (t : Rat) (ht : 1 < t)
    (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2 ∧ t * (1 - 2 * p) ≤ 1 - p) (M : Nat) :
    geomTail ps M ≤ rpow 2 ps.length / rpow t M := by
  -- For any L ≥ M, finSum L (geomSumProb ps) - finSum M (geomSumProb ps) ≤ rpow 2 ps.length / rpow t M,
  -- and geomTail ps L → 0 as L → ∞!
  -- Even cleaner: prove directly by induction on ps that
  -- rpow t M * geomTail ps M ≤ rpow 2 ps.length!
  rw [rat_le_div_iff (rpow_pos (by grind) M)]
  -- Induction on ps using geomTail_cons!
  revert M
  induction ps with
  | nil =>
    intro M
    simp only [List.length, rpow, geomTail, geomSumProb]
    cases M with
    | zero => simp only [finSum, rpow]; grind
    | succ M =>
      rw [finSum_succ_shift]
      have hz : finSum M (fun i => if i + 1 = 0 then (1 : Rat) else 0) = 0 :=
        finSum_eq_zero (fun i _ => by simp)
      rw [hz]; simp only [ite_true]; grind
  | cons p ps ih =>
    intro M
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 ∧ t * (1 - 2 * q) ≤ 1 - q :=
      fun q hq => hps q (by simp [hq])
    rw [geomTail_cons]
    have hpow : ∀ a b, rpow t a * rpow t b = rpow t (a + b) := by
      intro a b
      induction b with
      | zero => simp [rpow]
      | succ b ihb =>
        have h1 : a + (b + 1) = (a + b) + 1 := by omega
        rw [h1]; simp only [rpow]; grind
    -- Multiply by t^M:
    -- t^M * (1 - 2p)^M + sum_{g<M} t^g * (2p)*(1-2p)^g * (t^(M-g) * geomTail ps (M-g))
    -- ≤ (t*(1-2p))^M + (sum_{g<M} (2p)*(t*(1-2p))^g) * 2^|ps|
    -- ≤ 2^|ps| * ( (t*(1-2p))^M + (2p)/(1 - t*(1-2p)) * (1 - (t*(1-2p))^M) )
    -- ≤ 2^|ps| * 2 = 2^(|ps|+1)!!
    have hterm2 :
        finSum M (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g)) * rpow t M ≤
        finSum M (fun g => rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * rpow 2 ps.length := by
      rw [← finSum_mul_right, ← finSum_mul_right]
      apply finSum_le; intro g hg
      have hadd : g + (M - g) = M := by omega
      have hsp := hpow g (M - g)
      rw [hadd] at hsp
      have hih := ih hps' (M - g)
      have hw : 0 ≤ rpow t g * ((2 * p) * rpow (1 - 2 * p) g) :=
        rat_mul_nonneg (rpow_nonneg (by grind) g) (rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g))
      have hmul := rat_mul_le_mul_of_nonneg_left hw hih
      have hre : ((2 * p) * rpow (1 - 2 * p) g) * geomTail ps (M - g) * rpow t M =
                 (rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) * (geomTail ps (M - g) * rpow t (M - g)) := by
        rw [← hsp]; grind
      rw [hre]; exact hmul
    have hgeom : finSum M (fun g => rpow t g * ((2 * p) * rpow (1 - 2 * p) g)) =
                 ((2 * p) / (1 - t * (1 - 2 * p))) * (1 - rpow (t * (1 - 2 * p)) M) := by
      clear hterm2 ih
      induction M with
      | zero => simp only [finSum, rpow]; grind
      | succ K ihK =>
        rw [finSum_succ, ihK]
        have hpK : rpow t K * rpow (1 - 2 * p) K = rpow (t * (1 - 2 * p)) K := by
          clear ihK
          induction K with
          | zero => simp [rpow]
          | succ k ihk => simp only [rpow]; grind
        have hne : 1 - t * (1 - 2 * p) ≠ 0 := by grind
        simp only [rpow]; grind
    have hpowM : rpow (1 - 2 * p) M * rpow t M = rpow (t * (1 - 2 * p)) M := by
      clear hterm2 hgeom ih
      induction M with
      | zero => simp [rpow]
      | succ k ihk => simp only [rpow]; grind
    have h1_le_2p : (1 : Rat) ≤ rpow 2 ps.length := rpow_two_ge_one ps.length
    have hqM_nn : 0 ≤ rpow (t * (1 - 2 * p)) M := rpow_nonneg (rat_mul_nonneg (by grind) (by grind)) M
    have hqM_le1 : rpow (t * (1 - 2 * p)) M ≤ 1 :=
      rpow_le_one (rat_mul_nonneg (by grind) (by grind)) (by grind) M
    have hden_pos : 0 < 1 - t * (1 - 2 * p) := by grind
    have hfrac_le : (2 * p) / (1 - t * (1 - 2 * p)) ≤ 2 := by
      rw [rat_div_le_iff hden_pos]; grind
    have hcomb : rpow (t * (1 - 2 * p)) M +
                 ((2 * p) / (1 - t * (1 - 2 * p))) * (1 - rpow (t * (1 - 2 * p)) M) ≤ 2 := by
      have h1 : ((2 * p) / (1 - t * (1 - 2 * p))) * (1 - rpow (t * (1 - 2 * p)) M) ≤
                2 * (1 - rpow (t * (1 - 2 * p)) M) :=
        rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ 1 - rpow (t * (1 - 2 * p)) M) hfrac_le
      grind
    have hterm1 : rpow (1 - 2 * p) M * rpow t M ≤ rpow (t * (1 - 2 * p)) M * rpow 2 ps.length := by
      rw [hpowM]
      have h := rat_mul_le_mul_of_nonneg_left hqM_nn h1_le_2p
      grind
    have hlen : rpow 2 (p :: ps).length = 2 * rpow 2 ps.length := by
      simp only [List.length, rpow]; grind
    rw [hlen]
    have htot := rat_mul_le_mul_of_nonneg_right (rpow_nonneg (show (0 : Rat) ≤ 2 by grind) ps.length) hcomb
    rw [hgeom] at hterm2
    clear hpow ih hps hps'
    grind

/-- Inserting p = 1/2 into ps does not change geomSumProb (since Geom_0(1) = delta_0). -/
theorem geomSumProb_cons_half (ps : List Rat) (h : Nat) :
    geomSumProb (((1 : Rat) / 2) :: ps) h = geomSumProb ps h := by
  simp only [geomSumProb]
  rw [finSum_succ_shift h]
  have hz : finSum h (fun i => ((2 * ((1 : Rat) / 2)) * rpow (1 - 2 * ((1 : Rat) / 2)) (i + 1)) * geomSumProb ps (h - (i + 1))) = 0 :=
    finSum_eq_zero (fun i _ => by simp only [rpow]; grind)
  rw [hz]; simp only [rpow, Nat.sub_zero]; grind

/-- Convolution bound on a square: for any f ≥ 0,
    sum_{h < M} f(h) * geomSumProb (p :: ps) h ≤ sum_{g < L} sum_{k < L} f(g + k) * w_g * geomSumProb ps k
    whenever M ≤ L. -/
theorem geomSumProb_cons_le_square (p : Rat) (ps : List Rat) (hp : 0 < p ∧ p ≤ (1 : Rat) / 2)
    (hps : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2)
    (f : Nat → Rat) (hf : ∀ h, 0 ≤ f h) (M L : Nat) (hML : M ≤ L) :
    finSum M (fun h => f h * geomSumProb (p :: ps) h) ≤
    finSum L (fun g => finSum L (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) := by
  -- First rewrite LHS by swapping g and h, getting sum_{g < M} sum_{k < M - g} f(g+k) * w_g * P'(k)
  have hswap : finSum M (fun h => f h * geomSumProb (p :: ps) h) =
      finSum M (fun g => finSum (M - g) (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) := by
    simp only [geomSumProb]
    have hL : finSum M (fun h => f h * finSum (h + 1) (fun g => ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
              finSum M (fun h => finSum M (fun g =>
                if g ≤ h then f h * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0)) := by
      apply finSum_congr; intro h hh
      rw [← finSum_mul_left]
      have hp_pad : ∀ s, h + 1 ≤ s →
          finSum (h + 1) (fun g => f h * (((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g))) =
          finSum s (fun g => if g ≤ h then f h * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) := by
        intro s hs
        induction s with
        | zero => omega
        | succ s ihs =>
          by_cases hle : h + 1 ≤ s
          · have hr : finSum (s + 1) (fun g => if g ≤ h then f h * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) =
                      finSum s (fun g => if g ≤ h then f h * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) +
                      (if s ≤ h then f h * ((2 * p) * rpow (1 - 2 * p) s) * geomSumProb ps (h - s) else 0) := finSum_succ s _
            rw [hr, ← ihs hle]
            have hgt : ¬(s ≤ h) := by omega
            simp only [hgt, ite_false]; grind
          · have heq : h + 1 = s + 1 := by omega
            rw [heq]
            apply finSum_congr; intro g hg
            have hle' : g ≤ h := by omega
            simp only [hle', ite_true]; grind
      exact hp_pad M (by omega)
    rw [hL, finSum_swap]
    apply finSum_congr; intro g hg
    have hsh : ∀ s, g ≤ s →
        finSum s (fun h => if g ≤ h then f h * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps (h - g) else 0) =
        finSum (s - g) (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k) := by
      intro s hs
      induction s with
      | zero =>
        have hg0 : g = 0 := by omega
        rw [hg0]; simp [finSum]
      | succ s ihs =>
        by_cases hle : g ≤ s
        · have hsub : s + 1 - g = (s - g) + 1 := by omega
          rw [finSum_succ, ihs hle, hsub, finSum_succ]
          have hadd : g + (s - g) = s := by omega
          simp only [hle, ite_true, hadd]
        · have heq : g = s + 1 := by omega
          rw [heq, Nat.sub_self, finSum_zero]
          apply finSum_eq_zero; intro h hh
          have hlt : ¬(s + 1 ≤ h) := by omega
          simp [hlt]
    exact hsh M (by omega)
  rw [hswap]
  -- Monotonicity of finSum of nonnegative terms: M ≤ L and M - g ≤ L
  have hmono_sum : ∀ {a b : Nat} (u : Nat → Rat), a ≤ b → (∀ i, 0 ≤ u i) → finSum a u ≤ finSum b u := by
    intro a b u hab hu
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact Rat.le_refl
    | succ b ihb =>
      by_cases hle : a ≤ b
      · rw [finSum_succ]
        have h1 := ihb hle
        have h2 := hu b
        grind
      · have heq : a = b + 1 := by omega
        rw [heq]; exact Rat.le_refl
  have hterm_nn : ∀ g k, 0 ≤ f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k := fun g k =>
    rat_mul_nonneg (rat_mul_nonneg (hf (g + k)) (rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g)))
      (geomSumProb_nonneg ps hps k)
  have h1 : finSum M (fun g => finSum (M - g) (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) ≤
            finSum M (fun g => finSum L (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) := by
    apply finSum_le; intro g _
    exact hmono_sum _ (by omega) (fun k => hterm_nn g k)
  have h2 : finSum M (fun g => finSum L (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) ≤
            finSum L (fun g => finSum L (fun k => f (g + k) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) :=
    hmono_sum _ hML (fun g => finSum_nonneg (fun k _ => hterm_nn g k))
  exact Rat.le_trans h1 h2

/-- First moment upper bound: sum_{h < M} h * geomSumProb ps h ≤ geomMean ps. -/
theorem geomSumProb_first_le (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2) :
    ∀ M : Nat, finSum M (fun h => (h : Rat) * geomSumProb ps h) ≤ geomMean ps := by
  induction ps with
  | nil =>
    intro M
    simp only [geomMean, List.map, listSum, geomSumProb]
    have hz : finSum M (fun h => (h : Rat) * if h = 0 then (1 : Rat) else 0) = 0 :=
      finSum_eq_zero (fun h _ => by by_cases h0 : h = 0 <;> simp [h0])
    rw [hz]; exact Rat.le_refl
  | cons p ps ih =>
    intro M
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => hps q (by simp [hq])
    have hsq := geomSumProb_cons_le_square p ps hp hps' (fun h => (h : Rat)) (fun h => natCast_le (Nat.zero_le h)) M M (Nat.le_refl M)
    have hsplit : finSum M (fun g => finSum M (fun k => ((g + k : Nat) : Rat) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) =
        finSum M (fun g => (g : Rat) * ((2 * p) * rpow (1 - 2 * p) g)) * finSum M (geomSumProb ps) +
        finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) * finSum M (fun k => (k : Rat) * geomSumProb ps k) := by
      have h1 : finSum M (fun g => finSum M (fun k => ((g + k : Nat) : Rat) * ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) =
                finSum M (fun g => ((g : Rat) * ((2 * p) * rpow (1 - 2 * p) g)) * finSum M (geomSumProb ps) +
                                   ((2 * p) * rpow (1 - 2 * p) g) * finSum M (fun k => (k : Rat) * geomSumProb ps k)) := by
        apply finSum_congr; intro g _
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro k _
        have hcast : ((g + k : Nat) : Rat) = (g : Rat) + (k : Rat) := by grind
        rw [hcast]; grind
      rw [h1, finSum_add, finSum_mul_right, finSum_mul_right]
    have h1_single : finSum M (fun g => (g : Rat) * ((2 * p) * rpow (1 - 2 * p) g)) ≤ (1 - 2 * p) / (2 * p) := by
      have hcent := geom_first_central_partial p (by grind) M
      have hps_sum := geom_partial_sum p M
      have hdecomp : finSum M (fun g => (g : Rat) * ((2 * p) * rpow (1 - 2 * p) g)) -
                     ((1 - 2 * p) / (2 * p)) * finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) =
                     -(M : Rat) * rpow (1 - 2 * p) M := by
        rw [← finSum_mul_left]
        have hc : finSum M (fun g => (g : Rat) * ((2 * p) * rpow (1 - 2 * p) g)) =
                  finSum M (fun g => ((g : Rat) - (1 - 2 * p) / (2 * p)) * ((2 * p) * rpow (1 - 2 * p) g)) +
                  finSum M (fun g => ((1 - 2 * p) / (2 * p)) * ((2 * p) * rpow (1 - 2 * p) g)) := by
          rw [← finSum_add]
          apply finSum_congr; intro g _; grind
        rw [hc, hcent]; grind
      rw [hps_sum] at hdecomp
      have hqnn : 0 ≤ rpow (1 - 2 * p) M := rpow_nonneg (by grind) M
      have hmu_nn : 0 ≤ (1 - 2 * p) / (2 * p) := by
        have := rat_div_le_div_of_nonneg (by grind : 0 < 2 * p) (by grind : (0 : Rat) ≤ 1 - 2 * p); grind
      have hm1 : 0 ≤ (M : Rat) * rpow (1 - 2 * p) M := rat_mul_nonneg (natCast_le (Nat.zero_le M)) hqnn
      have hm2 : 0 ≤ ((1 - 2 * p) / (2 * p)) * rpow (1 - 2 * p) M := rat_mul_nonneg hmu_nn hqnn
      grind
    have hsumP_le1 : finSum M (geomSumProb ps) ≤ 1 := by
      have := geomTail_nonneg ps hps' M; simp only [geomTail] at this; grind
    have hsumP_nn : 0 ≤ finSum M (geomSumProb ps) := finSum_nonneg (fun k _ => geomSumProb_nonneg ps hps' k)
    have hsumW_le1 : finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) ≤ 1 := by
      rw [geom_partial_sum]; have := rpow_nonneg (by grind : 0 ≤ 1 - 2 * p) M; grind
    have hsumW_nn : 0 ≤ finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) :=
      finSum_nonneg (fun g _ => rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g))
    have hterm1 : finSum M (fun g => (g : Rat) * ((2 * p) * rpow (1 - 2 * p) g)) * finSum M (geomSumProb ps) ≤
                  (1 - 2 * p) / (2 * p) := by
      have hmu_nn : 0 ≤ (1 - 2 * p) / (2 * p) := by
        have := rat_div_le_div_of_nonneg (by grind : 0 < 2 * p) (by grind : (0 : Rat) ≤ 1 - 2 * p); grind
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hsumP_nn h1_single)
        (Rat.le_trans (rat_mul_le_mul_of_nonneg_left hmu_nn hsumP_le1) (by grind))
    have hterm2 : finSum M (fun g => (2 * p) * rpow (1 - 2 * p) g) * finSum M (fun k => (k : Rat) * geomSumProb ps k) ≤
                  geomMean ps := by
      have hgm_nn : 0 ≤ geomMean ps := by
        have h0 := ih hps' 0; simp only [finSum] at h0; exact h0
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hsumW_nn (ih hps' M))
        (Rat.le_trans (rat_mul_le_mul_of_nonneg_right hgm_nn hsumW_le1) (by grind))
    have hm_cons : geomMean (p :: ps) = (1 - 2 * p) / (2 * p) + geomMean ps := rfl
    rw [hm_cons]
    rw [hsplit] at hsq
    grind

/-- Every rational number is bounded above by a natural number. -/
theorem rat_exists_nat_ge (r : Rat) : ∃ N : Nat, r ≤ (N : Rat) := by
  refine ⟨r.num.natAbs, ?_⟩
  have hden : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  have h1 : r.num ≤ (r.num.natAbs : Int) := by
    cases h : r.num with
    | ofNat m => omega
    | negSucc m => omega
  have h2 : (r.num.natAbs : Int) ≤ (r.num.natAbs : Int) * (r.den : Int) := by
    have hm : r.num.natAbs ≤ r.num.natAbs * r.den := Nat.le_mul_of_pos_right r.num.natAbs hden
    have hmI : ((r.num.natAbs : Nat) : Int) ≤ ((r.num.natAbs * r.den : Nat) : Int) := Int.ofNat_le.mpr hm
    have hmul : ((r.num.natAbs * r.den : Nat) : Int) = (r.num.natAbs : Int) * (r.den : Int) := Int.natCast_mul _ _
    omega
  have h3 : r.num ≤ (r.num.natAbs : Int) * (r.den : Int) := Int.le_trans h1 h2
  apply Classical.byContradiction
  intro hnot
  have hlt : (r.num.natAbs : Rat) < r := by grind
  have hblt : (r.num.natAbs : Rat).blt r = true := hlt
  simp only [Rat.blt] at hblt
  have hnumN : ((r.num.natAbs : Rat)).num = (r.num.natAbs : Int) := rfl
  have hdenN : ((r.num.natAbs : Rat)).den = 1 := rfl
  rw [hnumN, hdenN] at hblt
  grind

/-- Elementary bound: for 0 ≤ q < 1 and any eps > 0, there exists L such that L * q^L ≤ eps. -/
theorem nat_mul_rpow_vanish {q : Rat} (hq0 : 0 ≤ q) (hq1 : q < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ L : Nat, 1 ≤ L ∧ (L : Rat) * rpow q L ≤ eps := by
  by_cases hqz : q = 0
  · refine ⟨1, by omega, ?_⟩
    rw [hqz]; simp only [rpow]; grind
  · have hqp : 0 < q := by grind
    let d : Rat := (1 - q) / q
    have hd_pos : 0 < d := rat_div_pos (by grind) hqp
    have h1d : 1 + d = 1 / q := by
      have hqne : q ≠ 0 := hqz
      change 1 + (1 - q) / q = 1 / q
      grind
    have hquad : ∀ n : Nat, (1 : Rat) + (n : Rat) * d + ((n * (n - 1) : Nat) : Rat) / 2 * (d * d) ≤ rpow (1 + d) n := by
      intro n
      induction n with
      | zero => simp only [rpow]; grind
      | succ n ihn =>
        simp only [rpow]
        have h1d_nn : 0 ≤ 1 + d := by grind
        have hstep := rat_mul_le_mul_of_nonneg_right h1d_nn ihn
        have hnat : (n + 1) * n = n * (n - 1) + 2 * n := by
          cases n with
          | zero => simp
          | succ m => grind
        have hnatR : (((n + 1) * n : Nat) : Rat) = ((n * (n - 1) : Nat) : Rat) + 2 * (n : Rat) := by
          have := congrArg (fun k : Nat => (k : Rat)) hnat; grind
        have hextra : 0 ≤ ((n * (n - 1) : Nat) : Rat) / 2 * (d * d) * d :=
          rat_mul_nonneg (rat_mul_nonneg (by
            have := rat_div_le_div_of_nonneg (by grind : (0 : Rat) < 2) (natCast_le (Nat.zero_le (n * (n - 1)))); grind)
            (rat_mul_nonneg (by grind) (by grind))) (by grind)
        have hsub : (n + 1) - 1 = n := by omega
        rw [hsub, hnatR]
        have hn1 : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
        rw [hn1]
        have hd2 : 0 ≤ (n : Rat) * (d * d) := rat_mul_nonneg (natCast_le (Nat.zero_le n)) (rat_mul_nonneg (by grind) (by grind))
        grind
    have hden_pos : 0 < eps * (d * d) := rat_mul_pos heps (rat_mul_pos hd_pos hd_pos)
    let target : Rat := 2 / (eps * (d * d))
    have hexN : ∃ N : Nat, target ≤ (N : Rat) := rat_exists_nat_ge target
    rcases hexN with ⟨N, hN⟩
    refine ⟨N + 2, by omega, ?_⟩
    let L : Nat := N + 2
    have hq_inv : ∀ k, rpow q k * rpow (1 + d) k = 1 := by
      intro k
      rw [h1d]
      induction k with
      | zero => simp [rpow]
      | succ k ihk =>
        simp only [rpow]
        have hqne : q ≠ 0 := hqz
        grind
    have hq_invL := hq_inv L
    have hqL_pos : 0 < rpow q L := rpow_pos hqp L
    have h1dL_pos : 0 < rpow (1 + d) L := rpow_pos (by grind) L
    have h1dL_ge : ((L * (L - 1) : Nat) : Rat) / 2 * (d * d) ≤ rpow (1 + d) L := by
      have hq := hquad L
      have hLd : 0 ≤ (L : Rat) * d := rat_mul_nonneg (natCast_le (Nat.zero_le L)) (by grind)
      grind
    have hL_le : (L : Rat) ≤ eps * rpow (1 + d) L := by
      have hL1 : target ≤ ((L - 1 : Nat) : Rat) := by
        have : N ≤ L - 1 := by omega
        exact Rat.le_trans hN (natCast_le this)
      have h2_le : 2 ≤ ((L - 1 : Nat) : Rat) * (eps * (d * d)) := by
        have h := (rat_div_le_iff hden_pos).mp hL1
        grind
      have hL_pos : (0 : Rat) ≤ (L : Rat) := natCast_le (Nat.zero_le L)
      have hmul := rat_mul_le_mul_of_nonneg_left hL_pos h2_le
      have hcast_mul : ((L * (L - 1) : Nat) : Rat) = (L : Rat) * ((L - 1 : Nat) : Rat) := Rat.natCast_mul L (L - 1)
      have hstep1 : (L : Rat) ≤ eps * (((L * (L - 1) : Nat) : Rat) / 2 * (d * d)) := by
        rw [hcast_mul]; grind
      have hstep2 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ eps) h1dL_ge
      exact Rat.le_trans hstep1 hstep2
    have hmul_q := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ rpow q L) hL_le
    grind

/-- Exact Chebyshev second central moment bound for ANY sum of independent Geometric random variables:
    sum_{h < M} (h - geomMean ps)^2 * geomSumProb ps h ≤ geomVar ps. -/
theorem geomSumProb_second_central_le (ps : List Rat)
    (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2) :
    ∀ M : Nat,
      finSum M (fun h => ((h : Rat) - geomMean ps) * ((h : Rat) - geomMean ps) * geomSumProb ps h) ≤
      geomVar ps := by
  induction ps with
  | nil =>
    intro M
    simp only [geomMean, geomVar, List.map, listSum, geomSumProb]
    have hz : finSum M (fun h => ((h : Rat) - 0) * ((h : Rat) - 0) * if h = 0 then (1 : Rat) else 0) = 0 :=
      finSum_eq_zero (fun h _ => by by_cases h0 : h = 0 <;> simp [h0] <;> grind)
    rw [hz]; exact Rat.le_refl
  | cons p ps ih =>
    intro M
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => hps q (by simp [hq])
    apply Classical.byContradiction
    intro hnot
    let eps : Rat := (finSum M (fun h => ((h : Rat) - geomMean (p :: ps)) * ((h : Rat) - geomMean (p :: ps)) * geomSumProb (p :: ps) h) - geomVar (p :: ps)) / 2
    have heps_pos : 0 < eps := by
      have hgt : geomVar (p :: ps) < finSum M (fun h => ((h : Rat) - geomMean (p :: ps)) * ((h : Rat) - geomMean (p :: ps)) * geomSumProb (p :: ps) h) := by grind
      exact rat_div_pos (by grind) (by grind)
    have hgm_nn : 0 ≤ geomMean ps := by
      have h0 := geomSumProb_first_le ps hps' 0; simp only [finSum] at h0; exact h0
    let B1 : Rat := 4 * geomMean ps + 2
    have hB1_pos : 0 < B1 := by grind
    have hvan := nat_mul_rpow_vanish (show 0 ≤ 1 - 2 * p by grind) (show 1 - 2 * p < 1 by grind)
                   (rat_div_pos heps_pos (rat_mul_pos hB1_pos (natCast_pos (by omega : 0 < M + 1))))
    rcases hvan with ⟨L0, hL0_pos, hL0_le⟩
    let L : Nat := (M + 1) * L0
    have hML : M ≤ L := by
      have : M + 1 ≤ (M + 1) * L0 := Nat.le_mul_of_pos_right (M + 1) hL0_pos
      omega
    have hLqL : (L : Rat) * rpow (1 - 2 * p) L ≤ eps / B1 := by
      have hq_le : rpow (1 - 2 * p) L ≤ rpow (1 - 2 * p) L0 := by
        have hle_L : L0 ≤ L := Nat.le_mul_of_pos_left L0 (by omega : 0 < M + 1)
        have hpow_mono : ∀ a b, a ≤ b → rpow (1 - 2 * p) b ≤ rpow (1 - 2 * p) a := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            rw [ha0]; exact Rat.le_refl
          | succ b ihb =>
            by_cases hle' : a ≤ b
            · simp only [rpow]
              exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left (rpow_nonneg (by grind) b) (by grind : 1 - 2 * p ≤ 1))
                (by have := ihb hle'; grind)
            · have heq : a = b + 1 := by omega
              rw [heq]; exact Rat.le_refl
        exact hpow_mono L0 L hle_L
      have h1 : (L : Rat) * rpow (1 - 2 * p) L ≤ (L : Rat) * rpow (1 - 2 * p) L0 :=
        rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le L)) hq_le
      have hcastL : (L : Rat) = ((M + 1 : Nat) : Rat) * (L0 : Rat) := Rat.natCast_mul (M + 1) L0
      have h2 : ((M + 1 : Nat) : Rat) * ((L0 : Rat) * rpow (1 - 2 * p) L0) ≤
                ((M + 1 : Nat) : Rat) * (eps / (B1 * ((M + 1 : Nat) : Rat))) :=
        rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le (M + 1))) hL0_le
      have hneM1 : ((M + 1 : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
      have hneB1 : B1 ≠ 0 := by grind
      have h3 : ((M + 1 : Nat) : Rat) * (eps / (B1 * ((M + 1 : Nat) : Rat))) = eps / B1 := by grind
      have h1' : (L : Rat) * rpow (1 - 2 * p) L ≤ ((M + 1 : Nat) : Rat) * ((L0 : Rat) * rpow (1 - 2 * p) L0) := by
        have h1a : (L : Rat) * rpow (1 - 2 * p) L0 = ((M + 1 : Nat) : Rat) * ((L0 : Rat) * rpow (1 - 2 * p) L0) := by
          rw [hcastL]; grind
        rw [← h1a]; exact h1
      exact Rat.le_trans (Rat.le_trans h1' h2) (by rw [h3]; exact Rat.le_refl)
    have hsq := geomSumProb_cons_le_square p ps hp hps'
      (fun h => ((h : Rat) - geomMean (p :: ps)) * ((h : Rat) - geomMean (p :: ps)))
      (fun h => by
        by_cases hsign : 0 ≤ (h : Rat) - geomMean (p :: ps)
        · exact rat_mul_nonneg hsign hsign
        · have hneg : 0 ≤ -((h : Rat) - geomMean (p :: ps)) := by grind
          have := rat_mul_nonneg hneg hneg; grind)
      M L hML
    let mu1 : Rat := (1 - 2 * p) / (2 * p)
    let mu2 : Rat := geomMean ps
    have hm_cons : geomMean (p :: ps) = mu1 + mu2 := rfl
    have hv_cons : geomVar (p :: ps) = (1 - 2 * p) / (4 * p * p) + geomVar ps := rfl
    -- Expand square sum into 3 terms:
    have hexp :
        finSum L (fun g => finSum L (fun k =>
          (((g + k : Nat) : Rat) - (mu1 + mu2)) * (((g + k : Nat) : Rat) - (mu1 + mu2)) *
          ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) =
        finSum L (fun g => ((g : Rat) - mu1) * ((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g)) *
          finSum L (geomSumProb ps) +
        2 * (finSum L (fun g => ((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g)) *
             finSum L (fun k => ((k : Rat) - mu2) * geomSumProb ps k)) +
        finSum L (fun g => (2 * p) * rpow (1 - 2 * p) g) *
          finSum L (fun k => ((k : Rat) - mu2) * ((k : Rat) - mu2) * geomSumProb ps k) := by
      have h1 : finSum L (fun g => finSum L (fun k =>
          (((g + k : Nat) : Rat) - (mu1 + mu2)) * (((g + k : Nat) : Rat) - (mu1 + mu2)) *
          ((2 * p) * rpow (1 - 2 * p) g) * geomSumProb ps k)) =
          finSum L (fun g =>
            (((g : Rat) - mu1) * ((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g)) * finSum L (geomSumProb ps) +
            (2 * (((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g))) * finSum L (fun k => ((k : Rat) - mu2) * geomSumProb ps k) +
            ((2 * p) * rpow (1 - 2 * p) g) * finSum L (fun k => ((k : Rat) - mu2) * ((k : Rat) - mu2) * geomSumProb ps k)) := by
        apply finSum_congr; intro g _
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
        apply finSum_congr; intro k _
        have hcast : ((g + k : Nat) : Rat) = (g : Rat) + (k : Rat) := by grind
        rw [hcast]; grind
      rw [h1, finSum_add, finSum_add, finSum_mul_right, finSum_mul_right, finSum_mul_right, finSum_mul_left]
      grind
    rw [hm_cons] at hsq
    rw [hexp] at hsq
    -- Bound each of the 3 terms:
    have hsumP_le1 : finSum L (geomSumProb ps) ≤ 1 := by
      have := geomTail_nonneg ps hps' L; simp only [geomTail] at this; grind
    have hsumP_nn : 0 ≤ finSum L (geomSumProb ps) := finSum_nonneg (fun k _ => geomSumProb_nonneg ps hps' k)
    have hsumW_le1 : finSum L (fun g => (2 * p) * rpow (1 - 2 * p) g) ≤ 1 := by
      rw [geom_partial_sum]; have := rpow_nonneg (by grind : 0 ≤ 1 - 2 * p) L; grind
    have hsumW_nn : 0 ≤ finSum L (fun g => (2 * p) * rpow (1 - 2 * p) g) :=
      finSum_nonneg (fun g _ => rat_mul_nonneg (by grind) (rpow_nonneg (by grind) g))
    -- Term 1 ≤ (1 - 2p) / (4 p^2)
    have ht1 : finSum L (fun g => ((g : Rat) - mu1) * ((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g)) *
               finSum L (geomSumProb ps) ≤ (1 - 2 * p) / (4 * p * p) := by
      have hsec := geom_second_central_partial p (by grind) L
      have hv1_nn : 0 ≤ (1 - 2 * p) / (4 * p * p) := by
        have := rat_div_le_div_of_nonneg (rat_mul_pos (by grind : 0 < 4 * p) hp.1) (by grind : (0 : Rat) ≤ 1 - 2 * p)
        grind
      have hqnn : 0 ≤ rpow (1 - 2 * p) L := rpow_nonneg (by grind) L
      have hL2q : 0 ≤ (L : Rat) * (L : Rat) * rpow (1 - 2 * p) L :=
        rat_mul_nonneg (rat_mul_nonneg (natCast_le (Nat.zero_le L)) (natCast_le (Nat.zero_le L))) hqnn
      have h1m : 1 - rpow (1 - 2 * p) L ≤ 1 := by grind
      have hsec_le : finSum L (fun g => ((g : Rat) - mu1) * ((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g)) ≤
                     (1 - 2 * p) / (4 * p * p) := by
        rw [hsec]
        have := rat_mul_le_mul_of_nonneg_left hv1_nn h1m
        grind
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hsumP_nn hsec_le)
        (Rat.le_trans (rat_mul_le_mul_of_nonneg_left hv1_nn hsumP_le1) (by grind))
    -- Term 3 ≤ geomVar ps
    have ht3 : finSum L (fun g => (2 * p) * rpow (1 - 2 * p) g) *
               finSum L (fun k => ((k : Rat) - mu2) * ((k : Rat) - mu2) * geomSumProb ps k) ≤
               geomVar ps := by
      have hgv_nn : 0 ≤ geomVar ps := by
        have h0 := ih hps' 0; simp only [finSum] at h0; exact h0
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hsumW_nn (ih hps' L))
        (Rat.le_trans (rat_mul_le_mul_of_nonneg_right hgv_nn hsumW_le1) (by grind))
    -- Term 2 ≤ eps:
    have ht2 : 2 * (finSum L (fun g => ((g : Rat) - mu1) * ((2 * p) * rpow (1 - 2 * p) g)) *
                    finSum L (fun k => ((k : Rat) - mu2) * geomSumProb ps k)) ≤ eps := by
      rw [geom_first_central_partial p (by grind) L]
      -- Bound -finSum L (fun k => (k - mu2) * P'(k)) ≤ mu2 * 1 = mu2 ≤ B1 / 2
      have h1_nn : 0 ≤ finSum L (fun k => (k : Rat) * geomSumProb ps k) :=
        finSum_nonneg (fun k _ => rat_mul_nonneg (natCast_le (Nat.zero_le k)) (geomSumProb_nonneg ps hps' k))
      have hsplit2 : finSum L (fun k => ((k : Rat) - mu2) * geomSumProb ps k) =
                     finSum L (fun k => (k : Rat) * geomSumProb ps k) - mu2 * finSum L (geomSumProb ps) := by
        have h : finSum L (fun k => ((k : Rat) - mu2) * geomSumProb ps k) +
                 mu2 * finSum L (geomSumProb ps) =
                 finSum L (fun k => (k : Rat) * geomSumProb ps k) := by
          rw [← finSum_mul_left, ← finSum_add]
          apply finSum_congr; intro k _; grind
        grind
      have hneg_le : -(finSum L (fun k => ((k : Rat) - mu2) * geomSumProb ps k)) ≤ B1 / 2 := by
        rw [hsplit2]
        have hmuP : mu2 * finSum L (geomSumProb ps) ≤ mu2 :=
          Rat.le_trans (rat_mul_le_mul_of_nonneg_left hgm_nn hsumP_le1) (by grind)
        grind
      have hLq_nn : 0 ≤ (L : Rat) * rpow (1 - 2 * p) L :=
        rat_mul_nonneg (natCast_le (Nat.zero_le L)) (rpow_nonneg (by grind) L)
      have hprod1 := rat_mul_le_mul_of_nonneg_left hLq_nn hneg_le
      have hprod2 := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ B1) hLqL
      have hB1_ne : B1 ≠ 0 := by grind
      have hsimp : eps / B1 * B1 = eps := by grind
      grind
    have htot_le : finSum M (fun h => ((h : Rat) - geomMean (p :: ps)) * ((h : Rat) - geomMean (p :: ps)) * geomSumProb (p :: ps) h) ≤
                   geomVar (p :: ps) + eps := by
      rw [hm_cons, hv_cons]; grind
    grind

/-! ## Section 4C: 1D SSRW Path Space, Exact P_vert Sum, and Local-Time Moments -/

def stepDelta (b : Bool) : Int := if b then 1 else -1

/-- End position of a 1D SSRW path (head is the most recent step). -/
def endPos : List Bool → Int
  | [] => 0
  | b :: w => endPos w + stepDelta b

/-- Visited positions along a path (including start 0 and end endPos w). -/
def visitPos : List Bool → List Int
  | [] => [0]
  | b :: w => endPos (b :: w) :: visitPos w

/-- Local time at site j along path w (number of visits in {0, ..., |w|}). -/
def locTime (w : List Bool) (j : Int) : Nat :=
  ((visitPos w).filter (fun y => decide (y = j))).length

/-- All 2^r paths of length r. -/
def allPaths : Nat → List (List Bool)
  | 0 => [[]]
  | r + 1 => (allPaths r).map (true :: ·) ++ (allPaths r).map (false :: ·)

theorem listSum_append (l1 l2 : List Rat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, listSum]; grind
  | cons x xs ih => simp only [List.cons_append, listSum, ih]; grind

theorem listSum_mul_left (c : Rat) (l : List Rat) :
    listSum (l.map (fun x => c * x)) = c * listSum l := by
  induction l with
  | nil => simp only [List.map, listSum]; grind
  | cons x xs ih => simp only [List.map, listSum, ih]; grind

theorem listSum_congr {α : Type} (l : List α) (f g : α → Rat) (h : ∀ x ∈ l, f x = g x) :
    listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_nonneg {α : Type} (l : List α) (f : α → Rat) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ listSum (l.map f) := by
  induction l with
  | nil => simp only [List.map, listSum]; exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map, listSum]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    grind

theorem listSum_le {α : Type} (l : List α) (f g : α → Rat) (h : ∀ x ∈ l, f x ≤ g x) :
    listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => simp only [List.map, listSum]; exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map, listSum]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    grind

theorem listSum_add {α : Type} (l : List α) (f g : α → Rat) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp only [List.map, listSum]; grind
  | cons x xs ih => simp only [List.map, listSum, ih]; grind

theorem listSum_finSum_swap {α : Type} (l : List α) (n : Nat) (f : α → Nat → Rat) :
    listSum (l.map (fun x => finSum n (fun k => f x k))) =
    finSum n (fun k => listSum (l.map (fun x => f x k))) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map, listSum, ih]; grind
  | succ n ih =>
    simp only [finSum_succ, ← ih, ← listSum_add]

/-- Exact path-space representation of P_ssrw:
    P_ssrw r y = (1 / 2^r) * #{w ∈ allPaths r | endPos w = y}. -/
theorem P_ssrw_eq_path_sum : ∀ (r : Nat) (y : Int),
    P_ssrw r y = (1 / rpow 2 r) * listSum ((allPaths r).map (fun w => if endPos w = y then (1 : Rat) else 0))
  | 0, y => by
    simp only [P_ssrw, rpow, allPaths, List.map, listSum, endPos]
    by_cases hy : y = 0
    · subst hy; simp only [ite_true]; grind
    · have hne : (0 : Int) ≠ y := fun h => hy h.symm
      simp only [hy, hne, ite_false]; grind
  | r + 1, y => by
    simp only [P_ssrw, allPaths, List.map_append, listSum_append, List.map_map]
    rw [P_ssrw_eq_path_sum r (y - 1), P_ssrw_eq_path_sum r (y + 1)]
    have h1 : listSum ((allPaths r).map (fun w => if endPos (true :: w) = y then (1 : Rat) else 0)) =
              listSum ((allPaths r).map (fun w => if endPos w = y - 1 then (1 : Rat) else 0)) := by
      apply listSum_congr; intro w _
      change (if endPos w + 1 = y then (1 : Rat) else 0) = if endPos w = y - 1 then 1 else 0
      by_cases h : endPos w = y - 1
      · have h' : endPos w + 1 = y := by omega
        rw [if_pos h', if_pos h]
      · have h' : endPos w + 1 ≠ y := by omega
        rw [if_neg h', if_neg h]
    have h2 : listSum ((allPaths r).map (fun w => if endPos (false :: w) = y then (1 : Rat) else 0)) =
              listSum ((allPaths r).map (fun w => if endPos w = y + 1 then (1 : Rat) else 0)) := by
      apply listSum_congr; intro w _
      change (if endPos w + (-1) = y then (1 : Rat) else 0) = if endPos w = y + 1 then 1 else 0
      by_cases h : endPos w = y + 1
      · have h' : endPos w + (-1) = y := by omega
        rw [if_pos h', if_pos h]
      · have h' : endPos w + (-1) ≠ y := by omega
        rw [if_neg h', if_neg h]
    have hcomp1 : (fun x => if endPos x = y then (1 : Rat) else 0) ∘ (fun x => true :: x) =
                  (fun w => if endPos (true :: w) = y then (1 : Rat) else 0) := rfl
    have hcomp2 : (fun x => if endPos x = y then (1 : Rat) else 0) ∘ (fun x => false :: x) =
                  (fun w => if endPos (false :: w) = y then (1 : Rat) else 0) := rfl
    rw [hcomp1, hcomp2, h1, h2]
    have hpow : rpow 2 (r + 1) = rpow 2 r * 2 := rfl
    have hpne : rpow 2 r ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) r; grind
    rw [hpow]; grind

/-- Exact path-space representation of P_vert:
    P_vert p r y h = (1 / 2^r) * sum_{w ∈ allPaths r, endPos w = y} geomSumProb ((visitPos w).map p) h. -/
theorem P_vert_eq_path_sum (p : Int → Rat) : ∀ (r : Nat) (y : Int) (h : Nat),
    P_vert p r y h =
    (1 / rpow 2 r) * listSum ((allPaths r).map (fun w =>
      if endPos w = y then geomSumProb ((visitPos w).map p) h else 0))
  | 0, y, h => by
    simp only [P_vert, rpow, allPaths, List.map, listSum, endPos, visitPos, geomSumProb]
    by_cases hy : y = 0
    · subst hy
      simp only [ite_true]
      -- finSum (h+1) (fun g => (2p0)*(1-2p0)^g * (if h - g = 0 then 1 else 0)) = (2p0)*(1-2p0)^h
      rw [finSum_succ]
      have hz : finSum h (fun g => ((2 * p 0) * rpow (1 - 2 * p 0) g) * (if h - g = 0 then (1 : Rat) else 0)) = 0 :=
        finSum_eq_zero (fun g hg => by
          have hne : h - g ≠ 0 := by omega
          simp [hne])
      rw [hz, Nat.sub_self]; simp only [ite_true]; grind
    · have hne : (0 : Int) ≠ y := fun h => hy h.symm
      simp only [hy, hne, ite_false]; grind
  | r + 1, y, h => by
    simp only [P_vert, allPaths, List.map_append, listSum_append, List.map_map]
    -- Expand geomSumProb ((visitPos (b :: w)).map p) h when endPos (b :: w) = y:
    have h1 : listSum ((allPaths r).map (fun w =>
        if endPos (true :: w) = y then geomSumProb ((visitPos (true :: w)).map p) h else 0)) =
        finSum (h + 1) (fun g => ((2 * p y) * rpow (1 - 2 * p y) g) *
          listSum ((allPaths r).map (fun w =>
            if endPos w = y - 1 then geomSumProb ((visitPos w).map p) (h - g) else 0))) := by
      have hc : listSum ((allPaths r).map (fun w =>
          if endPos (true :: w) = y then geomSumProb ((visitPos (true :: w)).map p) h else 0)) =
          listSum ((allPaths r).map (fun w =>
            finSum (h + 1) (fun g => ((2 * p y) * rpow (1 - 2 * p y) g) *
              (if endPos w = y - 1 then geomSumProb ((visitPos w).map p) (h - g) else 0)))) := by
        apply listSum_congr; intro w _
        by_cases hpos : endPos w = y - 1
        · have hpos' : endPos (true :: w) = y := by change endPos w + 1 = y; omega
          simp only [hpos, hpos', ite_true, visitPos, List.map, geomSumProb]
        · have hpos' : endPos (true :: w) ≠ y := by change endPos w + 1 ≠ y; omega
          simp only [hpos, hpos', ite_false]
          exact (finSum_eq_zero (fun g _ => by grind)).symm
      rw [hc, listSum_finSum_swap]
      apply finSum_congr; intro g _
      have hm := listSum_mul_left ((2 * p y) * rpow (1 - 2 * p y) g)
        ((allPaths r).map (fun w => if endPos w = y - 1 then geomSumProb ((visitPos w).map p) (h - g) else 0))
      rw [List.map_map] at hm
      exact hm
    have h2 : listSum ((allPaths r).map (fun w =>
        if endPos (false :: w) = y then geomSumProb ((visitPos (false :: w)).map p) h else 0)) =
        finSum (h + 1) (fun g => ((2 * p y) * rpow (1 - 2 * p y) g) *
          listSum ((allPaths r).map (fun w =>
            if endPos w = y + 1 then geomSumProb ((visitPos w).map p) (h - g) else 0))) := by
      have hc : listSum ((allPaths r).map (fun w =>
          if endPos (false :: w) = y then geomSumProb ((visitPos (false :: w)).map p) h else 0)) =
          listSum ((allPaths r).map (fun w =>
            finSum (h + 1) (fun g => ((2 * p y) * rpow (1 - 2 * p y) g) *
              (if endPos w = y + 1 then geomSumProb ((visitPos w).map p) (h - g) else 0)))) := by
        apply listSum_congr; intro w _
        by_cases hpos : endPos w = y + 1
        · have hpos' : endPos (false :: w) = y := by change endPos w + (-1) = y; omega
          simp only [hpos, hpos', ite_true, visitPos, List.map, geomSumProb]
        · have hpos' : endPos (false :: w) ≠ y := by change endPos w + (-1) ≠ y; omega
          simp only [hpos, hpos', ite_false]
          exact (finSum_eq_zero (fun g _ => by grind)).symm
      rw [hc, listSum_finSum_swap]
      apply finSum_congr; intro g _
      have hm := listSum_mul_left ((2 * p y) * rpow (1 - 2 * p y) g)
        ((allPaths r).map (fun w => if endPos w = y + 1 then geomSumProb ((visitPos w).map p) (h - g) else 0))
      rw [List.map_map] at hm
      exact hm
    have hcomp1 : (fun x => if endPos x = y then geomSumProb ((visitPos x).map p) h else 0) ∘ (fun x => true :: x) =
                  (fun w => if endPos (true :: w) = y then geomSumProb ((visitPos (true :: w)).map p) h else 0) := rfl
    have hcomp2 : (fun x => if endPos x = y then geomSumProb ((visitPos x).map p) h else 0) ∘ (fun x => false :: x) =
                  (fun w => if endPos (false :: w) = y then geomSumProb ((visitPos (false :: w)).map p) h else 0) := rfl
    rw [hcomp1, hcomp2, h1, h2, ← finSum_add, ← finSum_mul_left]
    apply finSum_congr; intro g _
    rw [P_vert_eq_path_sum p r (y - 1) (h - g), P_vert_eq_path_sum p r (y + 1) (h - g)]
    have hpow : rpow 2 (r + 1) = rpow 2 r * 2 := rfl
    have hpne : rpow 2 r ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) r; grind
    rw [hpow]; grind

/-- Dropping all 1/2 entries from ps does not change geomSumProb ps h. -/
theorem geomSumProb_filter_ne_half (ps : List Rat) :
    ∀ h : Nat, geomSumProb ps h = geomSumProb (ps.filter (fun p => decide (p ≠ (1 : Rat) / 2))) h := by
  induction ps with
  | nil => intro h; rfl
  | cons p ps ih =>
    intro h
    by_cases hp : p = (1 : Rat) / 2
    · rw [hp, geomSumProb_cons_half]
      simp only [List.filter]
      have hd : decide ((1 : Rat) / 2 ≠ (1 : Rat) / 2) = false := by simp
      rw [hd]
      exact ih h
    · simp only [List.filter]
      have hd : decide (p ≠ (1 : Rat) / 2) = true := by
        simp [hp]
      rw [hd]
      simp only [geomSumProb]
      apply finSum_congr; intro g _
      rw [ih (h - g)]

/-- Exact path-space bridge local-time distribution:
    bridgeCount r ell = P(Y(2r) = 0 and locTime(Y, 0) = ell + 1). -/
def bridgeCount (r ell : Nat) : Rat :=
  (1 / rpow 2 (2 * r)) *
  listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0))

/-- First-return probability at time 2k: firstRet 0 = 0, firstRet k = bridgeCount k 1 for k ≥ 1. -/
def firstRet (k : Nat) : Rat :=
  if k = 0 then 0 else bridgeCount k 1

theorem endPos_append (w2 w1 : List Bool) : endPos (w2 ++ w1) = endPos w2 + endPos w1 := by
  induction w2 with
  | nil => simp [endPos]
  | cons b w2 ih => simp only [List.cons_append, endPos, ih]; omega

theorem zero_mem_visitPos : ∀ w : List Bool, (0 : Int) ∈ visitPos w
  | [] => by simp [visitPos]
  | b :: w => by simp [visitPos, zero_mem_visitPos w]

theorem length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 1 ≤ l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem visitPos_append_of_endPos_zero (w2 w1 : List Bool) (h1 : endPos w1 = 0) :
    visitPos (w2 ++ w1) = (visitPos w2).dropLast ++ visitPos w1 := by
  induction w2 with
  | nil => simp [visitPos]
  | cons b w2 ih =>
    have he : endPos (b :: (w2 ++ w1)) = endPos (b :: w2) := by
      have : b :: (w2 ++ w1) = (b :: w2) ++ w1 := rfl
      rw [this, endPos_append, h1]; omega
    simp only [List.cons_append, visitPos, he]
    have hne : visitPos w2 ≠ [] := by cases w2 <;> simp [visitPos]
    have hdrop : (endPos (b :: w2) :: visitPos w2).dropLast = endPos (b :: w2) :: (visitPos w2).dropLast := by
      cases h : visitPos w2 with
      | nil => exact absurd h hne
      | cons x xs => rfl
    rw [hdrop, List.cons_append, ih]

theorem locTime_append_of_endPos_zero (w2 w1 : List Bool) (h1 : endPos w1 = 0) (j : Int) :
    locTime (w2 ++ w1) j + (if j = 0 then 1 else 0) = locTime w2 j + locTime w1 j := by
  simp only [locTime]
  rw [visitPos_append_of_endPos_zero w2 w1 h1, List.filter_append, List.length_append]
  -- visitPos w2 = (visitPos w2).dropLast ++ [0]
  have hlast : ∀ w : List Bool, visitPos w = (visitPos w).dropLast ++ [0] := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [visitPos]
      have hne : visitPos w ≠ [] := by cases w <;> simp [visitPos]
      have hdrop : (endPos (b :: w) :: visitPos w).dropLast = endPos (b :: w) :: (visitPos w).dropLast := by
        cases h : visitPos w with
        | nil => exact absurd h hne
        | cons x xs => rfl
      rw [hdrop, List.cons_append, ← ih]
  conv => rhs; rw [hlast w2, List.filter_append, List.length_append]
  by_cases hj : j = 0
  · subst hj; simp; omega
  · have hd : decide ((0 : Int) = j) = false := by
      have : (0 : Int) ≠ j := fun h => hj h.symm
      simp [this]
    simp [hj, hd]

/-- Path parity: endPos w has the same parity as w.length. -/
theorem endPos_parity (w : List Bool) : (endPos w + (w.length : Int)) % 2 = 0 := by
  induction w with
  | nil => simp [endPos]
  | cons b w ih =>
    simp only [endPos, List.length]
    cases b <;> simp only [stepDelta] <;> omega

/-- All paths in allPaths n have length n. -/
theorem allPaths_length : ∀ n w, w ∈ allPaths n → w.length = n
  | 0, w, hw => by simp only [allPaths, List.mem_singleton] at hw; subst hw; rfl
  | n + 1, w, hw => by
    simp only [allPaths, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · simp only [List.length, allPaths_length n w' hw']
    · simp only [List.length, allPaths_length n w' hw']

/-- Decomposition of allPaths (a + b) as Cartesian product of allPaths a and allPaths b. -/
theorem allPaths_add (a b : Nat) (f : List Bool → Rat) :
    listSum ((allPaths (a + b)).map f) =
    listSum ((allPaths a).map (fun w2 => listSum ((allPaths b).map (fun w1 => f (w2 ++ w1))))) := by
  revert f
  induction a with
  | zero =>
    intro f
    simp only [Nat.zero_add, allPaths, List.map, List.nil_append, listSum]
    grind
  | succ a ih =>
    intro f
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [allPaths, List.map_append, listSum_append, List.map_map]
    have hcomp1 : f ∘ (fun x => true :: x) = fun w => f (true :: w) := rfl
    have hcomp2 : f ∘ (fun x => false :: x) = fun w => f (false :: w) := rfl
    rw [hcomp1, hcomp2, ih (fun w => f (true :: w)), ih (fun w => f (false :: w))]
    rfl

/-- Exact unique-last-return recurrence for bridgeCount:
    for all r, ell : Nat,
    bridgeCount r (ell + 1) = fpsMul (fun j => bridgeCount j ell) firstRet r. -/
theorem bridgeCount_succ_ell (r ell : Nat) :
    bridgeCount r (ell + 1) = fpsMul (fun j => bridgeCount j ell) firstRet r := by
  -- Helper: split a path w (with endPos w = 0 and locTime w 0 ≥ 2) at its first return from head!
  -- Actually, since w = w2 ++ w1 with endPos w1 = 0, w2 ≠ [], locTime w2 0 = 2:
  -- For any w ∈ allPaths (2*r), the predicate (endPos w = 0 ∧ locTime w 0 = ell + 2)
  -- holds for at most ONE split length 2*k (1 ≤ k ≤ r) with w = w2 ++ w1, w2.length = 2*k,
  -- endPos w2 = 0, locTime w2 0 = 2, endPos w1 = 0, locTime w1 0 = ell + 1!
  -- Let's prove this directly by summing over k = 1..r via allPaths_add (2*k) (2*(r - k))!
  have huniq : ∀ (w : List Bool), w.length = 2 * r →
      (if endPos w = 0 ∧ locTime w 0 = ell + 2 then (1 : Rat) else 0) =
      finSum (r + 1) (fun j =>
        if j < r then
          let w2 := w.take (2 * (r - j))
          let w1 := w.drop (2 * (r - j))
          if (endPos w1 = 0 ∧ locTime w1 0 = ell + 1) ∧ (endPos w2 = 0 ∧ locTime w2 0 = 2)
          then (1 : Rat) else 0
        else 0) := by
    intro w hlen
    -- Key fact: if w = w2 ++ w1 with endPos w1 = 0 and w2 ≠ [], then locTime w2 0 = 2
    -- iff w2 has NO proper non-empty prefix with endPos = 0, i.e., 2*(r - j) is the
    -- SMALLEST positive length L such that (w.take L) has endPos = 0!
    have hsplit_char : ∀ (j : Nat), j < r →
        (((endPos (w.drop (2 * (r - j))) = 0 ∧ locTime (w.drop (2 * (r - j))) 0 = ell + 1) ∧
          (endPos (w.take (2 * (r - j))) = 0 ∧ locTime (w.take (2 * (r - j))) 0 = 2)) ↔
         (endPos w = 0 ∧ locTime w 0 = ell + 2 ∧
          endPos (w.take (2 * (r - j))) = 0 ∧ locTime (w.take (2 * (r - j))) 0 = 2)) := by
      intro j hj
      have hw : w.take (2 * (r - j)) ++ w.drop (2 * (r - j)) = w := List.take_append_drop _ _
      constructor
      · rintro ⟨⟨h1e, h1l⟩, ⟨h2e, h2l⟩⟩
        have hwe : endPos w = 0 := by rw [← hw, endPos_append, h1e, h2e]; omega
        have hwl := locTime_append_of_endPos_zero (w.take (2 * (r - j))) (w.drop (2 * (r - j))) h1e 0
        rw [hw] at hwl
        simp only [ite_true] at hwl
        exact ⟨hwe, by omega, h2e, h2l⟩
      · rintro ⟨hwe, hwl, h2e, h2l⟩
        have h1e : endPos (w.drop (2 * (r - j))) = 0 := by
          rw [← hw, endPos_append, h2e] at hwe; omega
        have hloc := locTime_append_of_endPos_zero (w.take (2 * (r - j))) (w.drop (2 * (r - j))) h1e 0
        rw [hw] at hloc
        simp only [ite_true] at hloc
        exact ⟨⟨h1e, by omega⟩, ⟨h2e, h2l⟩⟩
    -- Helper: if w2 is a strict non-empty prefix of w2' and endPos w2 = 0 and endPos w2' = 0,
    -- then locTime w2' 0 ≥ 3!
    have hstrict : ∀ (u v : List Bool), u ≠ [] → v ≠ [] → endPos u = 0 → endPos v = 0 →
        3 ≤ locTime (u ++ v) 0 := by
      intro u v hu hv heu hev
      have hloc := locTime_append_of_endPos_zero u v hev 0
      simp only [ite_true] at hloc
      have hge2 : ∀ x : List Bool, x ≠ [] → endPos x = 0 → 2 ≤ locTime x 0 := by
        intro x hx hex
        cases x with
        | nil => exact absurd rfl hx
        | cons b x' =>
          simp only [locTime, visitPos, hex, decide_true, List.filter, List.length]
          have hmem : (0 : Int) ∈ visitPos x' := zero_mem_visitPos x'
          have hpos : 1 ≤ ((visitPos x').filter (fun y => decide (y = 0))).length := by
            have hmemf : (0 : Int) ∈ (visitPos x').filter (fun y => decide (y = 0)) :=
              List.mem_filter.mpr ⟨hmem, by decide⟩
            exact List.length_pos_of_mem hmemf
          omega
      have hu2 := hge2 u hu heu
      have hv2 := hge2 v hv hev
      omega
    have hex_min : endPos w = 0 → locTime w 0 = ell + 2 →
        ∃ j0 : Nat, j0 < r ∧ endPos (w.take (2 * (r - j0))) = 0 ∧ locTime (w.take (2 * (r - j0))) 0 = 2 := by
      intro hwe hwl
      have hex_k : ∃ k : Nat, 1 ≤ k ∧ k ≤ w.length ∧ endPos (w.take k) = 0 := by
        have hwne : w ≠ [] := by
          intro hnil; subst hnil; simp [locTime, visitPos] at hwl
        refine ⟨w.length, length_pos_of_ne_nil hwne, Nat.le_refl _, ?_⟩
        rw [List.take_length]; exact hwe
      have hmin : ∀ (P : Nat → Prop) [DecidablePred P] (M : Nat),
          (∃ k, k ≤ M ∧ P k) → ∃ m, m ≤ M ∧ P m ∧ ∀ t, t < m → ¬P t := by
        intro P _ M
        induction M with
        | zero =>
          rintro ⟨k, hk, hPk⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨0, Nat.le_refl 0, hPk, fun t ht => by omega⟩
        | succ M ih =>
          intro hex
          by_cases hle : ∃ k, k ≤ M ∧ P k
          · rcases ih hle with ⟨m, hm, hPm, hmin_m⟩
            exact ⟨m, by omega, hPm, hmin_m⟩
          · rcases hex with ⟨k, hk, hPk⟩
            have hkeq : k = M + 1 := by
              by_cases h : k ≤ M
              · exact absurd ⟨k, h, hPk⟩ hle
              · omega
            subst hkeq
            exact ⟨M + 1, Nat.le_refl _, hPk, fun t ht hPt => hle ⟨t, by omega, hPt⟩⟩
      rcases hmin (fun k => 1 ≤ k ∧ k ≤ w.length ∧ endPos (w.take k) = 0) w.length
        (by rcases hex_k with ⟨k, h1, h2, h3⟩; exact ⟨k, h2, h1, h2, h3⟩) with
        ⟨k0, _, ⟨hk0_pos, hk0_le, hk0_end⟩, hk0_min⟩
      -- k0 is even because endPos (w.take k0) = 0 and (w.take k0).length = k0!
      have hlen_k0 : (w.take k0).length = k0 := List.length_take_of_le hk0_le
      have hpar := endPos_parity (w.take k0)
      rw [hk0_end, hlen_k0] at hpar
      have hk0_even : k0 % 2 = 0 := by omega
      let j0 : Nat := r - k0 / 2
      have hj0_lt : j0 < r := by omega
      have h2eq : 2 * (r - j0) = k0 := by omega
      refine ⟨j0, hj0_lt, by rw [h2eq]; exact hk0_end, ?_⟩
      rw [h2eq]
      -- Show locTime (w.take k0) 0 = 2 (no intermediate visit to 0 by minimality of k0!)
      have hge2 : 2 ≤ locTime (w.take k0) 0 := by
        have hne : w.take k0 ≠ [] := by intro h; rw [h] at hlen_k0; simp at hlen_k0; omega
        cases hx : w.take k0 with
        | nil => exact absurd hx hne
        | cons b x' =>
          rw [hx] at hk0_end
          simp only [locTime, visitPos, hk0_end, decide_true, List.filter, List.length]
          have hmem : (0 : Int) ∈ visitPos x' := zero_mem_visitPos x'
          have hpos : 1 ≤ ((visitPos x').filter (fun y => decide (y = 0))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, by decide⟩)
          omega
      have hle2 : locTime (w.take k0) 0 ≤ 2 := by
        -- Every non-empty proper suffix of (w.take k0) has endPos ≠ 0 (because if drop t has endPos 0, then take t has endPos 0!)
        have hno_mid : ∀ (x : List Bool), endPos x = 0 → x ≠ [] →
            (∀ t, 1 ≤ t → t < x.length → endPos (x.take t) ≠ 0) → locTime x 0 ≤ 2 := by
          intro x hex hxne hno
          cases x with
          | nil => exact absurd rfl hxne
          | cons b x' =>
            simp only [locTime, visitPos, hex, decide_true, List.filter, List.length]
            -- Show ((visitPos x').filter (· == 0)).length ≤ 1, because every non-empty suffix of x' has endPos ≠ 0!
            have hdrop_ne : ∀ (y : List Bool), (∀ t, 1 ≤ t → t ≤ y.length → endPos (b :: y) - endPos (y.drop (y.length - t)) ≠ 0) → True := fun _ _ => trivial
            -- Direct: for any y, if every non-empty suffix of y has endPos ≠ 0, then ((visitPos y).filter (· == 0)).length = 1
            have hsuf : ∀ (y : List Bool), (∀ u v, u ++ v = y → v ≠ [] → endPos v ≠ 0) →
                ((visitPos y).filter (fun z => decide (z = 0))).length = 1 := by
              intro y hy
              induction y with
              | nil => simp [visitPos]
              | cons c y' ihy =>
                have hne_cy : endPos (c :: y') ≠ 0 := hy [] (c :: y') rfl (by simp)
                simp only [visitPos, List.filter]
                have hd : decide (endPos (c :: y') = 0) = false := by simp [hne_cy]
                rw [hd]
                exact ihy (fun u v huv hv => hy (c :: u) v (by simp [huv]) hv)
            have h1 := hsuf x' (fun u v huv hv hve => by
              -- b :: x' = (b :: u) ++ v, and (b :: u).length = u.length + 1 ∈ [1, (b :: x').length - 1]
              have hlen_u : u.length + 1 < (b :: x').length := by
                have hv_pos : 1 ≤ v.length := length_pos_of_ne_nil hv
                have : (u ++ v).length = x'.length := congrArg List.length huv
                rw [List.length_append] at this
                simp only [List.length]; omega
              have htake : (b :: x').take (u.length + 1) = b :: u := by
                rw [← huv]
                simp only [List.take_succ_cons]
                rw [List.take_left]
              have he_bu : endPos (b :: u) = 0 := by
                have hfull : (b :: u) ++ v = b :: x' := by simp [huv]
                rw [← hfull, endPos_append, hve] at hex
                omega
              exact hno (u.length + 1) (by omega) hlen_u (by rw [htake]; exact he_bu))
            omega
        have hne : w.take k0 ≠ [] := by intro h; rw [h] at hlen_k0; simp at hlen_k0; omega
        exact hno_mid (w.take k0) hk0_end hne (fun t ht1 ht2 ht_end => by
          have htake_take : (w.take k0).take t = w.take t := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [htake_take] at ht_end
          exact hk0_min t (by omega) ⟨ht1, by omega, ht_end⟩)
      omega
    -- Now combine uniqueness + existence!
    by_cases hcond : endPos w = 0 ∧ locTime w 0 = ell + 2
    · simp only [hcond, ite_true]
      rcases hex_min hcond.1 hcond.2 with ⟨j0, hj0_lt, hj0_end, hj0_loc⟩
      -- Show only j = j0 contributes 1 to finSum (r + 1), all other j contribute 0!
      have huniq_j : ∀ j, j < r →
          ((endPos (w.drop (2 * (r - j))) = 0 ∧ locTime (w.drop (2 * (r - j))) 0 = ell + 1) ∧
           (endPos (w.take (2 * (r - j))) = 0 ∧ locTime (w.take (2 * (r - j))) 0 = 2)) → j = j0 := by
        intro j hj hjp
        rw [hsplit_char j hj] at hjp
        by_cases hjeq : j = j0
        · exact hjeq
        · exfalso
          by_cases hlt : j < j0
          · -- 2*(r - j0) < 2*(r - j), so w.take (2*(r-j0)) is a strict prefix of w.take (2*(r-j))!
            have hlen1 : 2 * (r - j0) < 2 * (r - j) := by omega
            let u := w.take (2 * (r - j0))
            let v := (w.take (2 * (r - j))).drop (2 * (r - j0))
            have huv : u ++ v = w.take (2 * (r - j)) := by
              have : (w.take (2 * (r - j))).take (2 * (r - j0)) = u := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [← this]; exact List.take_append_drop _ _
            have hu_ne : u ≠ [] := by
              intro h; have hl : u.length = 2 * (r - j0) := List.length_take_of_le (by omega)
              rw [h] at hl; simp at hl; omega
            have hv_ne : v ≠ [] := by
              intro h
              have hl : v.length = 2 * (r - j) - 2 * (r - j0) := by
                simp only [v, List.length_drop, List.length_take_of_le (show 2 * (r - j) ≤ w.length by omega)]
              rw [h] at hl; simp at hl; omega
            have hv_end : endPos v = 0 := by
              have h1 := hjp.2.2.1
              rw [← huv, endPos_append, hj0_end] at h1; omega
            have h3 := hstrict u v hu_ne hv_ne hj0_end hv_end
            rw [huv] at h3
            omega
          · -- 2*(r - j) < 2*(r - j0), symmetric!
            have hlen1 : 2 * (r - j) < 2 * (r - j0) := by omega
            let u := w.take (2 * (r - j))
            let v := (w.take (2 * (r - j0))).drop (2 * (r - j))
            have huv : u ++ v = w.take (2 * (r - j0)) := by
              have : (w.take (2 * (r - j0))).take (2 * (r - j)) = u := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [← this]; exact List.take_append_drop _ _
            have hu_ne : u ≠ [] := by
              intro h; have hl : u.length = 2 * (r - j) := List.length_take_of_le (by omega)
              rw [h] at hl; simp at hl; omega
            have hv_ne : v ≠ [] := by
              intro h
              have hl : v.length = 2 * (r - j0) - 2 * (r - j) := by
                simp only [v, List.length_drop, List.length_take_of_le (show 2 * (r - j0) ≤ w.length by omega)]
              rw [h] at hl; simp at hl; omega
            have hv_end : endPos v = 0 := by
              have h1 := hj0_end
              rw [← huv, endPos_append, hjp.2.2.1] at h1; omega
            have h3 := hstrict u v hu_ne hv_ne hjp.2.2.1 hv_end
            rw [huv] at h3
            omega
      -- Evaluate finSum (r + 1) = 1 (single term j = j0)
      have hpick : ∀ n (g : Nat → Rat) (k : Nat), k < n → (∀ j, j < n → j ≠ k → g j = 0) →
          finSum n g = g k := by
        intro n g k hk hzero
        induction n with
        | zero => omega
        | succ n ihn =>
          rw [finSum_succ]
          by_cases hkn : k = n
          · subst hkn
            rw [finSum_eq_zero (fun j hj => hzero j (by omega) (by omega))]; grind
          · rw [ihn (by omega) (fun j hj hne => hzero j (by omega) hne), hzero n (by omega) (by omega)]; grind
      rw [hpick (r + 1) _ j0 (by omega)]
      · simp only [hj0_lt, ite_true]
        have hok := (hsplit_char j0 hj0_lt).mpr ⟨hcond.1, hcond.2, hj0_end, hj0_loc⟩
        simp [hok]
      · intro j hj hne
        by_cases hjr : j < r
        · simp only [hjr, ite_true]
          have hnot : ¬((endPos (w.drop (2 * (r - j))) = 0 ∧ locTime (w.drop (2 * (r - j))) 0 = ell + 1) ∧
                        (endPos (w.take (2 * (r - j))) = 0 ∧ locTime (w.take (2 * (r - j))) 0 = 2)) :=
            fun h => hne (huniq_j j hjr h)
          simp [hnot]
        · simp [hjr]
    · simp only [hcond, ite_false]
      symm
      apply finSum_eq_zero; intro j _
      by_cases hjr : j < r
      · simp only [hjr, ite_true]
        have hnot : ¬((endPos (w.drop (2 * (r - j))) = 0 ∧ locTime (w.drop (2 * (r - j))) 0 = ell + 1) ∧
                      (endPos (w.take (2 * (r - j))) = 0 ∧ locTime (w.take (2 * (r - j))) 0 = 2)) := by
          intro h; rw [hsplit_char j hjr] at h; exact hcond ⟨h.1, h.2.1⟩
        simp [hnot]
      · simp [hjr]
  -- Now sum huniq over all w ∈ allPaths (2 * r) and swap with finSum (r + 1)!
  simp only [bridgeCount, fpsMul]
  have h1 : listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ locTime w 0 = ell + 1 + 1 then (1 : Rat) else 0)) =
            listSum ((allPaths (2 * r)).map (fun w => finSum (r + 1) (fun j =>
              if j < r then
                let w2 := w.take (2 * (r - j))
                let w1 := w.drop (2 * (r - j))
                if (endPos w1 = 0 ∧ locTime w1 0 = ell + 1) ∧ (endPos w2 = 0 ∧ locTime w2 0 = 2)
                then (1 : Rat) else 0
              else 0))) := by
    apply listSum_congr; intro w hw
    exact huniq w (allPaths_length (2 * r) w hw)
  rw [h1, listSum_finSum_swap, ← finSum_mul_left]
  apply finSum_congr; intro j hj
  by_cases hjr : j < r
  · have hsplit_len : 2 * r = 2 * (r - j) + 2 * j := by omega
    have hsum_j :
        listSum ((allPaths (2 * r)).map (fun w =>
          if j < r then
            let w2 := w.take (2 * (r - j))
            let w1 := w.drop (2 * (r - j))
            if (endPos w1 = 0 ∧ locTime w1 0 = ell + 1) ∧ (endPos w2 = 0 ∧ locTime w2 0 = 2)
            then (1 : Rat) else 0
          else 0)) =
        listSum ((allPaths (2 * (r - j))).map (fun w2 => if endPos w2 = 0 ∧ locTime w2 0 = 2 then (1 : Rat) else 0)) *
        listSum ((allPaths (2 * j)).map (fun w1 => if endPos w1 = 0 ∧ locTime w1 0 = ell + 1 then (1 : Rat) else 0)) := by
      rw [hsplit_len, allPaths_add (2 * (r - j)) (2 * j)]
      have hc : listSum ((allPaths (2 * (r - j))).map (fun w2 =>
          listSum ((allPaths (2 * j)).map (fun w1 =>
            if j < r then
              let w2' := (w2 ++ w1).take (2 * (r - j))
              let w1' := (w2 ++ w1).drop (2 * (r - j))
              if (endPos w1' = 0 ∧ locTime w1' 0 = ell + 1) ∧ (endPos w2' = 0 ∧ locTime w2' 0 = 2)
              then (1 : Rat) else 0
            else 0)))) =
          listSum ((allPaths (2 * (r - j))).map (fun w2 =>
            (if endPos w2 = 0 ∧ locTime w2 0 = 2 then (1 : Rat) else 0) *
            listSum ((allPaths (2 * j)).map (fun w1 => if endPos w1 = 0 ∧ locTime w1 0 = ell + 1 then (1 : Rat) else 0)))) := by
        apply listSum_congr; intro w2 hw2
        have hlen2 : w2.length = 2 * (r - j) := allPaths_length _ w2 hw2
        have ht : ∀ w1, (w2 ++ w1).take (2 * (r - j)) = w2 := fun w1 => by rw [← hlen2]; exact List.take_left
        have hd : ∀ w1, (w2 ++ w1).drop (2 * (r - j)) = w1 := fun w1 => by rw [← hlen2]; exact List.drop_left
        have hinner : listSum ((allPaths (2 * j)).map (fun w1 =>
            if j < r then
              let w2' := (w2 ++ w1).take (2 * (r - j))
              let w1' := (w2 ++ w1).drop (2 * (r - j))
              if (endPos w1' = 0 ∧ locTime w1' 0 = ell + 1) ∧ (endPos w2' = 0 ∧ locTime w2' 0 = 2)
              then (1 : Rat) else 0
            else 0)) =
            listSum ((allPaths (2 * j)).map (fun w1 =>
              (if endPos w2 = 0 ∧ locTime w2 0 = 2 then (1 : Rat) else 0) *
              (if endPos w1 = 0 ∧ locTime w1 0 = ell + 1 then (1 : Rat) else 0))) := by
          apply listSum_congr; intro w1 _
          simp only [hjr, ite_true, ht w1, hd w1]
          by_cases h2 : endPos w2 = 0 ∧ locTime w2 0 = 2 <;>
          by_cases h1' : endPos w1 = 0 ∧ locTime w1 0 = ell + 1 <;>
          simp [h2, h1']
        rw [hinner]
        have hm := listSum_mul_left (if endPos w2 = 0 ∧ locTime w2 0 = 2 then (1 : Rat) else 0)
          ((allPaths (2 * j)).map (fun w1 => if endPos w1 = 0 ∧ locTime w1 0 = ell + 1 then (1 : Rat) else 0))
        rw [List.map_map] at hm
        exact hm
      rw [hc]
      -- Pull constant right factor out of outer listSum
      have hmul_r : ∀ (l : List (List Bool)) (g : List Bool → Rat) (c : Rat),
          listSum (l.map (fun x => g x * c)) = listSum (l.map g) * c := by
        intro l g c
        induction l with
        | nil => simp [listSum]
        | cons x xs ih => simp only [List.map, listSum, ih]; grind
      exact hmul_r _ _ _
    rw [hsum_j]
    simp only [firstRet, bridgeCount]
    have hne : r - j ≠ 0 := by omega
    simp only [hne, ite_false]
    have hpow : rpow 2 (2 * r) = rpow 2 (2 * (r - j)) * rpow 2 (2 * j) := by
      rw [hsplit_len]
      have hp : ∀ a b, rpow (2 : Rat) (a + b) = rpow 2 a * rpow 2 b := by
        intro a b
        induction b with
        | zero => simp [rpow]
        | succ b ihb =>
          have : a + (b + 1) = (a + b) + 1 := by omega
          rw [this]; simp only [rpow]; grind
      exact hp (2 * (r - j)) (2 * j)
    have hp1 : rpow 2 (2 * (r - j)) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) (2 * (r - j)); grind
    have hp2 : rpow 2 (2 * j) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) (2 * j); grind
    rw [hpow]; grind
  · have hjeq : j = r := by omega
    subst hjeq
    simp only [Nat.lt_irrefl, ite_false, firstRet, Nat.sub_self, ite_true]
    have hz : listSum ((allPaths (2 * j)).map (fun _ => (0 : Rat))) = 0 := by
      induction (allPaths (2 * j)) with
      | nil => rfl
      | cons _ xs ih => simp only [List.map, listSum, ih]; grind
    rw [hz]; grind

/-- Base case ell = 0: bridgeCount r 0 = fpsOne r. -/
theorem bridgeCount_zero (r : Nat) : bridgeCount r 0 = fpsOne r := by
  simp only [bridgeCount, fpsOne]
  cases r with
  | zero =>
    simp only [Nat.mul_zero, rpow, allPaths, List.map, listSum, endPos, locTime, visitPos, List.filter, List.length]
    grind
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false]
    have hz : listSum ((allPaths (2 * (r + 1))).map (fun w => if endPos w = 0 ∧ locTime w 0 = 0 + 1 then (1 : Rat) else 0)) = 0 := by
      have hc : listSum ((allPaths (2 * (r + 1))).map (fun w => if endPos w = 0 ∧ locTime w 0 = 0 + 1 then (1 : Rat) else 0)) =
                listSum ((allPaths (2 * (r + 1))).map (fun _ => (0 : Rat))) := by
        apply listSum_congr; intro w hw
        have hlen := allPaths_length (2 * (r + 1)) w hw
        have hne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hnot : ¬(endPos w = 0 ∧ locTime w 0 = 0 + 1) := by
          rintro ⟨he, hl⟩
          cases w with
          | nil => exact absurd rfl hne
          | cons b w' =>
            simp only [locTime, visitPos, he, decide_true, List.filter, List.length] at hl
            have hmem := zero_mem_visitPos w'
            have hpos : 1 ≤ ((visitPos w').filter (fun y => decide (y = 0))).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, by decide⟩)
            omega
        simp [hnot]
      rw [hc]
      induction (allPaths (2 * (r + 1))) with
      | nil => rfl
      | cons _ xs ih => simp only [List.map, listSum, ih]; grind
    rw [hz]; grind

/-- Induction on ell: bridgeCount r ell = fpsPow firstRet ell r. -/
theorem bridgeCount_eq_fpsPow_firstRet : ∀ (ell r : Nat), bridgeCount r ell = fpsPow firstRet ell r
  | 0, r => bridgeCount_zero r
  | ell + 1, r => by
    rw [bridgeCount_succ_ell]
    have ih : (fun j => bridgeCount j ell) = fpsPow firstRet ell := by
      funext j; exact bridgeCount_eq_fpsPow_firstRet ell j
    rw [ih]; rfl

/-- Exact equality of first-return probabilities and Catalan FPS: firstRet = F_cat. -/
theorem firstRet_eq_F_cat (n : Nat) : firstRet n = F_cat n := by
  -- Step 1: sum_{ell=0}^r bridgeCount r ell = u_ssrw r
  have hsum_u : ∀ r, finSum (r + 1) (fun ell => bridgeCount r ell) = u_ssrw r := by
    intro r
    rw [← P_ssrw_even_zero, P_ssrw_eq_path_sum]
    simp only [bridgeCount]
    rw [finSum_mul_left, ← listSum_finSum_swap]
    congr 1
    apply listSum_congr; intro w hw
    have hlen := allPaths_length (2 * r) w hw
    -- For any w with endPos w = 0, locTime w 0 ∈ [1, r + 1] (since 0 can only be visited at even steps!)
    by_cases he : endPos w = 0
    · simp only [he, ite_true]
      -- Show 1 ≤ locTime w 0 ≤ r + 1!
      have hge1 : 1 ≤ locTime w 0 := by
        have hmem := zero_mem_visitPos w
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, by decide⟩)
      have hle_r1 : locTime w 0 ≤ r + 1 := by
        -- Count of zeros in visitPos w is ≤ w.length / 2 + 1 (since adjacent visits differ by ±1, never both 0!)
        have hno_adj : ∀ x : List Bool, 2 * locTime x 0 ≤ x.length + 2 := by
          intro x
          -- Stronger: 2 * locTime x 0 ≤ x.length + (if endPos x = 0 then 2 else 1)
          suffices ∀ y : List Bool, 2 * locTime y 0 ≤ y.length + (if endPos y = 0 then 2 else 1) by
            have h := this x; split at h <;> omega
          intro y
          induction y with
          | nil => simp [locTime, visitPos, endPos]
          | cons b y' ihy =>
            simp only [locTime, visitPos, List.filter, List.length] at ihy ⊢
            by_cases hy0 : endPos y' = 0
            · have hne : endPos (b :: y') ≠ 0 := by
                cases b <;> simp only [endPos, stepDelta] <;> omega
              simp only [hy0, ite_true] at ihy
              simp only [hne, decide_false, ite_false]
              omega
            · simp only [hy0, ite_false] at ihy
              by_cases hby0 : endPos (b :: y') = 0
              · simp only [hby0, decide_true, ite_true, List.length]
                omega
              · simp only [hby0, decide_false, ite_false]
                omega
        have h := hno_adj w
        omega
      -- Single term ell = locTime w 0 - 1 contributes 1!
      have hpick : ∀ m (g : Nat → Rat) (k : Nat), k < m → (∀ j, j < m → j ≠ k → g j = 0) →
          finSum m g = g k := by
        intro m g k hk hzero
        induction m with
        | zero => omega
        | succ m ihm =>
          rw [finSum_succ]
          by_cases hkm : k = m
          · subst hkm; rw [finSum_eq_zero (fun j hj => hzero j (by omega) (by omega))]; grind
          · rw [ihm (by omega) (fun j hj hne => hzero j (by omega) hne), hzero m (by omega) (by omega)]; grind
      rw [hpick (r + 1) _ (locTime w 0 - 1) (by omega)]
      · simp only [true_and]
        split
        · rfl
        · omega
      · intro j hj hne
        have hlt_ne : locTime w 0 ≠ j + 1 := by omega
        simp only [true_and]
        exact ite_eq_right (fun h => absurd h hlt_ne)
    · simp only [he, ite_false]
      apply finSum_eq_zero; intro j _
      simp
  -- Step 2: u_ssrw * (1 - firstRet) = fpsOne (since for r ≥ 1, sum_{ell=1}^r bridgeCount r ell = (u * firstRet) r!)
  have hu_inv : ∀ r, fpsMul u_ssrw (fun k => fpsOne k - firstRet k) r = fpsOne r := by
    intro r
    cases r with
    | zero => simp only [fpsMul, finSum, u_ssrw_zero, fpsOne, firstRet]; grind
    | succ r =>
      -- u_ssrw (r+1) = sum_{ell=0}^{r+1} bridgeCount (r+1) ell = sum_{ell=0}^r bridgeCount (r+1) (ell+1)
      --              = sum_{ell=0}^r fpsMul (fun j => bridgeCount j ell) firstRet (r+1)
      --              = fpsMul u_ssrw firstRet (r+1)!!
      have h1 : u_ssrw (r + 1) = fpsMul u_ssrw firstRet (r + 1) := by
        rw [← hsum_u (r + 1), finSum_succ_shift (r + 1), bridgeCount_zero (r + 1)]
        simp only [fpsOne, Nat.succ_ne_zero, ite_false]
        have hstep : finSum (r + 1) (fun ell => bridgeCount (r + 1) (ell + 1)) =
                     finSum (r + 1) (fun ell => fpsMul (fun j => bridgeCount j ell) firstRet (r + 1)) := by
          apply finSum_congr; intro ell _; exact bridgeCount_succ_ell (r + 1) ell
        rw [hstep]
        simp only [fpsMul]
        rw [finSum_swap]
        have hpad : finSum (r + 2) (fun j => finSum (r + 1) (fun ell => bridgeCount j ell * firstRet (r + 1 - j))) =
                    finSum (r + 2) (fun j => u_ssrw j * firstRet (r + 1 - j)) := by
          apply finSum_congr; intro j hj
          rw [finSum_mul_right]
          by_cases hjr : j = r + 1
          · rw [hjr, Nat.sub_self]; simp only [firstRet, ite_true]; grind
          · -- j ≤ r, and bridgeCount j ell = 0 for ell > j, so finSum (r + 1) = finSum (j + 1) = u_ssrw j!
            have hbc_zero : ∀ ell, j < ell → bridgeCount j ell = 0 := by
              intro ell hell
              rw [bridgeCount_eq_fpsPow_firstRet]
              have hfp : ∀ e k, k < e → fpsPow firstRet e k = 0 := by
                intro e
                induction e with
                | zero => intro k hk; omega
                | succ e ihe =>
                  intro k hk
                  simp only [fpsPow, fpsMul]
                  apply finSum_eq_zero; intro t ht
                  by_cases htk : t = k
                  · rw [htk, Nat.sub_self]; simp only [firstRet, ite_true]; grind
                  · rw [ihe t (by omega)]; grind
              exact hfp ell j hell
            have hpad_j : finSum (r + 1) (fun ell => bridgeCount j ell) =
                          finSum (j + 1) (fun ell => bridgeCount j ell) := by
              have hp : ∀ t, j ≤ t → finSum (t + 1) (fun ell => bridgeCount j ell) =
                        finSum (j + 1) (fun ell => bridgeCount j ell) := by
                intro t ht
                induction t with
                | zero =>
                  have hj0 : j = 0 := by omega
                  rw [hj0]
                | succ t iht =>
                  by_cases hle : j ≤ t
                  · rw [finSum_succ (t + 1), iht hle, hbc_zero (t + 1) (by omega)]; grind
                  · have hjeq : j = t + 1 := by omega
                    rw [hjeq]
              exact hp r (by omega)
            rw [hpad_j, hsum_u j]
        rw [hpad]; grind
      -- Now fpsMul u_ssrw (fpsOne - firstRet) (r+1) = u_ssrw (r+1) - fpsMul u_ssrw firstRet (r+1) = 0!
      have hsub : fpsMul u_ssrw (fun k => fpsOne k - firstRet k) (r + 1) +
                  fpsMul u_ssrw firstRet (r + 1) =
                  fpsMul u_ssrw fpsOne (r + 1) := by
        simp only [fpsMul]
        rw [← finSum_add]
        apply finSum_congr; intro k _; grind
      rw [fpsMul_one_right] at hsub
      have hfps0 : fpsOne (r + 1) = 0 := rfl
      rw [hfps0]; grind
  -- Step 3: u_ssrw * oneMinusF = fpsOne (since S_phi_u^2 * oneMinusF = 1 and S_phi_u = b_ref and b_ref^2 = u_ssrw!)
  have hu_oneMinusF : ∀ r, fpsMul u_ssrw oneMinusF r = fpsOne r := by
    intro r
    have hS : S_phi_u = b_ref := by funext k; exact sum_phi_u_eq_b k
    have h1 := S_phi_u_sq_mul_oneMinusF r
    rw [hS] at h1
    have hbb : fpsMul b_ref b_ref = u_ssrw := by funext k; exact b_conv_sq k
    rw [hbb] at h1
    exact h1
  -- Step 4: Uniqueness of inverse of u_ssrw (u_ssrw 0 = 1 ≠ 0) gives oneMinusF = fpsOne - firstRet!
  have heq_omf : ∀ k, fpsOne k - firstRet k = oneMinusF k := by
    intro k
    suffices ∀ m, m ≤ k → fpsOne m - firstRet m = oneMinusF m from this k (Nat.le_refl k)
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      rw [hm0]; simp only [fpsOne, firstRet, oneMinusF, rpow, gchoose]; grind
    | succ k ih =>
      intro m hm
      by_cases hle : m ≤ k
      · exact ih m hle
      · have hmeq : m = k + 1 := by omega
        rw [hmeq]
        have h1 := hu_inv (k + 1)
        have h2 := hu_oneMinusF (k + 1)
        simp only [fpsMul] at h1 h2
        rw [finSum_succ_shift (k + 1)] at h1 h2
        have htail : finSum (k + 1) (fun i => u_ssrw (i + 1) * (fpsOne (k + 1 - (i + 1)) - firstRet (k + 1 - (i + 1)))) =
                     finSum (k + 1) (fun i => u_ssrw (i + 1) * oneMinusF (k + 1 - (i + 1))) := by
          apply finSum_congr; intro i hi
          rw [ih (k + 1 - (i + 1)) (by omega)]
        rw [htail, Nat.sub_zero, u_ssrw_zero] at h1
        rw [Nat.sub_zero, u_ssrw_zero] at h2
        grind
  have h := heq_omf n
  rw [oneMinusF_eq] at h
  grind

/-- Exact local-time at 0 distribution of 1D SSRW bridge:
    bridgeCount r ell = phi_fps ell r for ALL r, ell : Nat! -/
theorem bridgeCount_eq_phi_fps (r ell : Nat) : bridgeCount r ell = phi_fps ell r := by
  rw [bridgeCount_eq_fpsPow_firstRet]
  have hf : firstRet = F_cat := by funext k; exact firstRet_eq_F_cat k
  rw [hf]; rfl

/-! ## Section 4D: Reusable Asymptotic Window Lemmas (Geometric-u Window, Ballot Ratio, Quadratic Tail) -/

/-- Exact sum of even-indexed terms of a sequence f via sum and alternating sum:
    2 * sum_{m=0}^N f(2m) = sum_{h=0}^{2N+1} f(h) + sum_{h=0}^{2N+1} (-1)^h f(h). -/
theorem two_mul_even_sum (f : Nat → Rat) :
    ∀ N : Nat,
      2 * finSum (N + 1) (fun m => f (2 * m)) =
      finSum (2 * N + 2) f + finSum (2 * N + 2) (fun h => rpow (-1) h * f h)
  | 0 => by
    simp only [finSum, rpow]; grind
  | N + 1 => by
    have h1 : 2 * (N + 1) + 2 = (2 * N + 2) + 2 := by omega
    rw [h1]
    have hL : finSum (N + 1 + 1) (fun m => f (2 * m)) = finSum (N + 1) (fun m => f (2 * m)) + f (2 * (N + 1)) :=
      finSum_succ _ _
    have hR1 : finSum (2 * N + 2 + 2) f = finSum (2 * N + 2 + 1) f + f (2 * N + 2 + 1) := finSum_succ _ _
    have hR2 : finSum (2 * N + 2 + 1) f = finSum (2 * N + 2) f + f (2 * N + 2) := finSum_succ _ _
    have hA1 : finSum (2 * N + 2 + 2) (fun h => rpow (-1) h * f h) =
               finSum (2 * N + 2 + 1) (fun h => rpow (-1) h * f h) + rpow (-1) (2 * N + 2 + 1) * f (2 * N + 2 + 1) :=
      finSum_succ _ _
    have hA2 : finSum (2 * N + 2 + 1) (fun h => rpow (-1) h * f h) =
               finSum (2 * N + 2) (fun h => rpow (-1) h * f h) + rpow (-1) (2 * N + 2) * f (2 * N + 2) :=
      finSum_succ _ _
    rw [hL, hR1, hR2, hA1, hA2]
    have ih := two_mul_even_sum f N
    have hpow_even : ∀ k, rpow (-1 : Rat) (2 * k) = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this]; simp only [rpow, ihk]; grind
    have hpe := hpow_even (N + 1)
    have h2n2 : 2 * N + 2 = 2 * (N + 1) := by omega
    have hpo : rpow (-1 : Rat) (2 * N + 2 + 1) = -1 := by
      rw [h2n2]; simp only [rpow, hpe]; grind
    rw [hpo, h2n2, hpe]; grind

/-- Chebyshev bound on finSum: for any non-negative distribution P with
    sum_{h < M} (h - mu)^2 * P(h) ≤ V, and any Δ > 0,
    sum_{h < M, |h - mu| ≥ Δ} P(h) ≤ V / Δ^2. -/
theorem chebyshev_finSum (P : Nat → Rat) (hP : ∀ h, 0 ≤ P h) (mu V delta : Rat)
    (hdelta : 0 < delta) (M : Nat)
    (hvar : finSum M (fun h => ((h : Rat) - mu) * ((h : Rat) - mu) * P h) ≤ V) :
    finSum M (fun h => if ((h : Rat) - mu ≤ -delta ∨ delta ≤ (h : Rat) - mu) then P h else 0) ≤
    V / (delta * delta) := by
  have hd2_pos : 0 < delta * delta := rat_mul_pos hdelta hdelta
  rw [rat_le_div_iff hd2_pos]
  rw [← finSum_mul_right]
  have hle : finSum M (fun h => (if ((h : Rat) - mu ≤ -delta ∨ delta ≤ (h : Rat) - mu) then P h else 0) * (delta * delta)) ≤
             finSum M (fun h => ((h : Rat) - mu) * ((h : Rat) - mu) * P h) := by
    apply finSum_le; intro h _
    by_cases hcond : (h : Rat) - mu ≤ -delta ∨ delta ≤ (h : Rat) - mu
    · simp only [hcond, ite_true]
      have hsq : delta * delta ≤ ((h : Rat) - mu) * ((h : Rat) - mu) := by
        rcases hcond with hlo | hhi
        · have h1 : delta ≤ -((h : Rat) - mu) := by grind
          have h2 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ delta) h1
          have h3 := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ -((h : Rat) - mu)) h1
          have h4 := Rat.le_trans h2 h3
          grind
        · have h2 := rat_mul_le_mul_of_nonneg_left (by grind : 0 ≤ delta) hhi
          have h3 := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ (h : Rat) - mu) hhi
          exact Rat.le_trans h2 h3
      have hmul := rat_mul_le_mul_of_nonneg_right (hP h) hsq
      grind
    · simp only [hcond, ite_false]
      have hsq_nn : 0 ≤ ((h : Rat) - mu) * ((h : Rat) - mu) := by
        by_cases hs : 0 ≤ (h : Rat) - mu
        · exact rat_mul_nonneg hs hs
        · have hn : 0 ≤ -((h : Rat) - mu) := by grind
          have := rat_mul_nonneg hn hn; grind
      have := rat_mul_nonneg hsq_nn (hP h)
      grind
  exact Rat.le_trans hle hvar

theorem finSum_even_le (K : Nat) (g : Nat → Rat) (hg : ∀ h, 0 ≤ g h) :
    finSum (K + 1) (fun m => g (2 * m)) ≤ finSum (2 * K + 2) g := by
  induction K with
  | zero => simp only [finSum]; have := hg 1; grind
  | succ K ihK =>
    have h2 : 2 * (K + 1) + 2 = (2 * K + 2) + 2 := by omega
    rw [h2]
    have hR1 : finSum (2 * K + 2 + 2) g = finSum (2 * K + 2 + 1) g + g (2 * K + 2 + 1) := finSum_succ _ _
    have hR2 : finSum (2 * K + 2 + 1) g = finSum (2 * K + 2) g + g (2 * K + 2) := finSum_succ _ _
    have hL : finSum (K + 1 + 1) (fun m => g (2 * m)) = finSum (K + 1) (fun m => g (2 * m)) + g (2 * (K + 1)) :=
      finSum_succ _ _
    rw [hL, hR1, hR2]
    have h2k : 2 * (K + 1) = 2 * K + 2 := by omega
    rw [h2k]
    have := hg (2 * K + 2 + 1)
    grind

/-- Upper and lower window bounds for E_even_u(ps, N) = sum_{m=0}^N geomSumProb ps (2m) * u_ssrw m:
    for ANY ps with 0 < p ≤ 1/2, any 1 ≤ M_lo ≤ M_hi ≤ N, and any Δ > 0 such that
    2 * M_lo ≤ geomMean ps - Δ and geomMean ps + Δ ≤ 2 * M_hi:
    (1) Upper: E_even_u ≤ u(M_lo) * (1 + R + tail) / 2 + V / Δ^2
    (2) Lower: E_even_u ≥ u(M_hi) * ((1 - R - 2 * tail) / 2 - V / Δ^2). -/
theorem geom_even_u_upper (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2)
    (M_lo N : Nat) (hMN : M_lo ≤ N) (delta : Rat) (hdelta : 0 < delta)
    (hlo : ((2 * M_lo : Nat) : Rat) ≤ geomMean ps - delta) :
    finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) ≤
    u_ssrw M_lo * ((1 + geomParityProd ps + geomTail ps (2 * N + 2)) / 2) +
    geomVar ps / (delta * delta) := by
  -- Split sum into m < M_lo (where u(m) ≤ 1 and 2m ≤ geomMean ps - delta) and m ≥ M_lo (where u(m) ≤ u(M_lo))
  have hsplit : finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) ≤
      finSum (N + 1) (fun m => if m < M_lo then geomSumProb ps (2 * m) else 0) +
      u_ssrw M_lo * finSum (N + 1) (fun m => geomSumProb ps (2 * m)) := by
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_le; intro m _
    have hp := geomSumProb_nonneg ps hps (2 * m)
    by_cases hlt : m < M_lo
    · simp only [hlt, ite_true]
      have hu1 := u_ssrw_le_one m
      have h1 := rat_mul_le_mul_of_nonneg_left hp hu1
      have h2 : 0 ≤ u_ssrw M_lo * geomSumProb ps (2 * m) :=
        rat_mul_nonneg (by have := u_ssrw_pos M_lo; grind) hp
      grind
    · simp only [hlt, ite_false]
      have hu := u_ssrw_antitone (show M_lo ≤ m by omega)
      have h1 := rat_mul_le_mul_of_nonneg_left hp hu
      grind
  -- Bound first term by Chebyshev: sum_{m < N+1, m < M_lo} P(2m) ≤ sum_{h < 2N+2, |h - mu| ≥ delta} P(h) ≤ V / delta^2
  have hcheb : finSum (N + 1) (fun m => if m < M_lo then geomSumProb ps (2 * m) else 0) ≤
               geomVar ps / (delta * delta) := by
    have h1 : finSum (N + 1) (fun m => if m < M_lo then geomSumProb ps (2 * m) else 0) ≤
              finSum (2 * N + 2) (fun h => if ((h : Rat) - geomMean ps ≤ -delta ∨ delta ≤ (h : Rat) - geomMean ps)
                                           then geomSumProb ps h else 0) := by
      have hstep1 : finSum (N + 1) (fun m => if m < M_lo then geomSumProb ps (2 * m) else 0) ≤
                    finSum (N + 1) (fun m => if (((2 * m : Nat) : Rat) - geomMean ps ≤ -delta ∨
                                                 delta ≤ ((2 * m : Nat) : Rat) - geomMean ps)
                                             then geomSumProb ps (2 * m) else 0) := by
        apply finSum_le; intro m _
        have hp := geomSumProb_nonneg ps hps (2 * m)
        by_cases hlt : m < M_lo
        · simp only [hlt, ite_true]
          have hcond : ((2 * m : Nat) : Rat) - geomMean ps ≤ -delta := by
            have hle := natCast_le (show 2 * m ≤ 2 * M_lo by omega)
            grind
          have hor : ((2 * m : Nat) : Rat) - geomMean ps ≤ -delta ∨ delta ≤ ((2 * m : Nat) : Rat) - geomMean ps := Or.inl hcond
          simp only [hor, ite_true]; exact Rat.le_refl
        · simp only [hlt, ite_false]
          split
          · exact hp
          · exact Rat.le_refl
      exact Rat.le_trans hstep1 (finSum_even_le N _ (fun h => by
        split
        · exact geomSumProb_nonneg ps hps h
        · exact Rat.le_refl))
    have h2 := chebyshev_finSum (geomSumProb ps) (geomSumProb_nonneg ps hps) (geomMean ps) (geomVar ps) delta hdelta (2 * N + 2)
      (geomSumProb_second_central_le ps hps (2 * N + 2))
    exact Rat.le_trans h1 h2
  -- Bound second term: finSum (N+1) (fun m => P(2m)) ≤ (1 + R + tail) / 2
  have heven : finSum (N + 1) (fun m => geomSumProb ps (2 * m)) ≤
               (1 + geomParityProd ps + geomTail ps (2 * N + 2)) / 2 := by
    have h2 := two_mul_even_sum (geomSumProb ps) N
    have hsum_le1 : finSum (2 * N + 2) (geomSumProb ps) ≤ 1 := by
      have := geomTail_nonneg ps hps (2 * N + 2); simp only [geomTail] at this; grind
    have halt := (geomAltSum_bound ps hps (2 * N + 2)).2
    simp only [geomAltSum] at halt
    grind
  have hu_nn : 0 ≤ u_ssrw M_lo := by have := u_ssrw_pos M_lo; grind
  have h2mul := rat_mul_le_mul_of_nonneg_left hu_nn heven
  grind

theorem geom_even_u_lower (ps : List Rat) (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2)
    (M_hi N : Nat) (hMN : M_hi ≤ N) (delta : Rat) (hdelta : 0 < delta)
    (hhi : geomMean ps + delta ≤ ((2 * M_hi : Nat) : Rat)) :
    u_ssrw M_hi * ((1 - geomParityProd ps - 2 * geomTail ps (2 * N + 2)) / 2 - geomVar ps / (delta * delta)) ≤
    finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) := by
  have hu_nn : 0 ≤ u_ssrw M_hi := by have := u_ssrw_pos M_hi; grind
  -- Drop m > M_hi (non-negative) and bound u(m) ≥ u(M_hi) for m ≤ M_hi:
  have hdrop : u_ssrw M_hi * finSum (N + 1) (fun m => if m ≤ M_hi then geomSumProb ps (2 * m) else 0) ≤
               finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) := by
    rw [← finSum_mul_left]
    apply finSum_le; intro m _
    have hp := geomSumProb_nonneg ps hps (2 * m)
    by_cases hle : m ≤ M_hi
    · simp only [hle, ite_true]
      have hu := u_ssrw_antitone hle
      have := rat_mul_le_mul_of_nonneg_left hp hu
      grind
    · simp only [hle, ite_false]
      have hu_m : 0 ≤ u_ssrw m := by have := u_ssrw_pos m; grind
      have := rat_mul_nonneg hp hu_m
      grind
  -- finSum (N+1) (if m ≤ M_hi then P(2m) else 0) = finSum (N+1) P(2m) - finSum (N+1) (if M_hi < m then P(2m) else 0)
  have hsplit : finSum (N + 1) (fun m => if m ≤ M_hi then geomSumProb ps (2 * m) else 0) =
                finSum (N + 1) (fun m => geomSumProb ps (2 * m)) -
                finSum (N + 1) (fun m => if M_hi < m then geomSumProb ps (2 * m) else 0) := by
    have hadd : finSum (N + 1) (fun m => if m ≤ M_hi then geomSumProb ps (2 * m) else 0) +
                finSum (N + 1) (fun m => if M_hi < m then geomSumProb ps (2 * m) else 0) =
                finSum (N + 1) (fun m => geomSumProb ps (2 * m)) := by
      rw [← finSum_add]
      apply finSum_congr; intro m _
      by_cases hle : m ≤ M_hi
      · have hnot : ¬(M_hi < m) := by omega
        simp only [hle, hnot, ite_true, ite_false]; grind
      · have hgt : M_hi < m := by omega
        simp only [hle, hgt, ite_true, ite_false]; grind
    grind
  -- Lower bound finSum (N+1) P(2m) ≥ (1 - R - 2 * tail) / 2
  have heven_lo : (1 - geomParityProd ps - 2 * geomTail ps (2 * N + 2)) / 2 ≤
                  finSum (N + 1) (fun m => geomSumProb ps (2 * m)) := by
    have h2 := two_mul_even_sum (geomSumProb ps) N
    have htail_def : finSum (2 * N + 2) (geomSumProb ps) = 1 - geomTail ps (2 * N + 2) := by
      simp only [geomTail]; grind
    have halt := (geomAltSum_bound ps hps (2 * N + 2)).1
    have hR0 := (geomParityProd_bounds ps hps).1
    simp only [geomAltSum] at halt
    grind
  -- Upper bound finSum (N+1) (if M_hi < m then P(2m) else 0) ≤ V / delta^2
  have hcheb : finSum (N + 1) (fun m => if M_hi < m then geomSumProb ps (2 * m) else 0) ≤
               geomVar ps / (delta * delta) := by
    let g : Nat → Rat := fun h =>
      if ((h : Rat) - geomMean ps ≤ -delta ∨ delta ≤ (h : Rat) - geomMean ps) then geomSumProb ps h else 0
    have hg_nn : ∀ h, 0 ≤ g h := fun h => by
      simp only [g]
      split
      · exact geomSumProb_nonneg ps hps h
      · exact Rat.le_refl
    have hstep1 : finSum (N + 1) (fun m => if M_hi < m then geomSumProb ps (2 * m) else 0) ≤
                  finSum (N + 1) (fun m => g (2 * m)) := by
      apply finSum_le; intro m _
      have hp := geomSumProb_nonneg ps hps (2 * m)
      simp only [g]
      by_cases hgt : M_hi < m
      · simp only [hgt, ite_true]
        have hcond : delta ≤ ((2 * m : Nat) : Rat) - geomMean ps := by
          have hle := natCast_le (show 2 * M_hi ≤ 2 * m by omega)
          grind
        have hor : ((2 * m : Nat) : Rat) - geomMean ps ≤ -delta ∨ delta ≤ ((2 * m : Nat) : Rat) - geomMean ps := Or.inr hcond
        simp only [hor, ite_true]; exact Rat.le_refl
      · simp only [hgt, ite_false]
        split
        · exact hp
        · exact Rat.le_refl
    have h1 := Rat.le_trans hstep1 (finSum_even_le N g hg_nn)
    have h2 : finSum (2 * N + 2) g ≤ geomVar ps / (delta * delta) :=
      chebyshev_finSum (geomSumProb ps) (geomSumProb_nonneg ps hps) (geomMean ps) (geomVar ps) delta hdelta (2 * N + 2)
        (geomSumProb_second_central_le ps hps (2 * N + 2))
    exact Rat.le_trans h1 h2
  have hcomb : (1 - geomParityProd ps - 2 * geomTail ps (2 * N + 2)) / 2 - geomVar ps / (delta * delta) ≤
               finSum (N + 1) (fun m => if m ≤ M_hi then geomSumProb ps (2 * m) else 0) := by
    rw [hsplit]; grind
  exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hu_nn hcomb) hdrop

/-- Quadratic polynomial decay on binomTail(ell, N):
    for 4 * k ≤ ell ≤ N and N ≥ 1,
    binomTail ell N * (1 + k^2 / (2 * N))^2 ≤ u_ssrw N. -/
theorem binomTail_poly_decay_sq (ell N k : Nat) (h4k : 4 * k ≤ ell) (hle : ell ≤ N) (hN : 1 ≤ N) :
    binomTail ell N * rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) 2 ≤ u_ssrw N := by
  -- From 2k to 4k, each of the 2k steps multiplies by ≤ 1 - k / (2N),
  -- so binomTail ell N ≤ binomTail (4k) N ≤ binomTail (2k) N * (1 - k/(2N))^(2k) ≤ u(N) * ((1 - k/(2N))^k)^2!
  have hstep_k : ∀ j, k ≤ j → j < N →
      binomTail (j + 1) N ≤ binomTail j N * (1 - (k : Rat) / ((2 * N : Nat) : Rat)) := by
    intro j hkj hjN
    rw [binomTail_step j N hjN]
    apply rat_mul_le_mul_of_nonneg_left (binomTail_nonneg j N)
    have h2Nj : 0 < 2 * N - j := by omega
    have h2N : 0 < 2 * N := by omega
    have h1 : ((2 * (N - j) : Nat) : Rat) / ((2 * N - j : Nat) : Rat) =
              1 - (j : Rat) / ((2 * N - j : Nat) : Rat) := by
      have hnat : 2 * (N - j) + j = 2 * N - j := by omega
      have hR := congrArg (fun m : Nat => (m : Rat)) hnat
      have hne : ((2 * N - j : Nat) : Rat) ≠ 0 := natCast_ne_zero h2Nj
      grind
    rw [h1]
    have h2 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ (j : Rat) / ((2 * N - j : Nat) : Rat) := by
      rw [rat_div_le_iff (natCast_pos h2N)]
      have hmul : (j : Rat) / ((2 * N - j : Nat) : Rat) * ((2 * N : Nat) : Rat) =
                  ((j : Rat) * ((2 * N : Nat) : Rat)) / ((2 * N - j : Nat) : Rat) := by grind
      rw [hmul, rat_le_div_iff (natCast_pos h2Nj)]
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right (by grind) (natCast_le hkj))
        (rat_mul_le_mul_of_nonneg_left (by grind) (natCast_le (show 2 * N - j ≤ 2 * N by omega)))
    grind
  have h1x : 0 ≤ 1 - (k : Rat) / ((2 * N : Nat) : Rat) := by
    have hle1 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ 1 := by
      rw [rat_div_le_iff (natCast_pos (by omega))]
      have := natCast_le (show k ≤ 2 * N by omega); grind
    grind
  have hpow_le : ∀ t, t ≤ 2 * k →
      binomTail (k + t) N ≤ binomTail k N * rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) t := by
    intro t ht
    induction t with
    | zero => simp only [Nat.add_zero, rpow]; grind
    | succ t iht =>
      have h1 := hstep_k (k + t) (by omega) (by omega)
      have h2 := iht (by omega)
      have h3 := rat_mul_le_mul_of_nonneg_right h1x h2
      have hadd : k + (t + 1) = (k + t) + 1 := by omega
      rw [hadd]; simp only [rpow]
      have h4 := Rat.le_trans h1 h3; grind
  have hmono : ∀ a b, a ≤ b → b ≤ N → binomTail b N ≤ binomTail a N := by
    intro a b hab hbN
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact Rat.le_refl
    | succ b ihb =>
      by_cases hle' : a ≤ b
      · exact Rat.le_trans (binomTail_antitone_step b N (by omega)) (ihb hle' (by omega))
      · have heq : a = b + 1 := by omega
        rw [heq]; exact Rat.le_refl
  have hA := hmono (3 * k) ell (by omega) hle
  have hB := hpow_le (2 * k) (Nat.le_refl _)
  have h3k : k + 2 * k = 3 * k := by omega
  rw [h3k] at hB
  have hC := binomTail_le_u k N (by omega)
  have hpow2k : rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (2 * k) =
                rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
                rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k := by
    have hp : ∀ a b, rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (a + b) =
                     rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) a *
                     rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) b := by
      intro a b
      induction b with
      | zero => simp [rpow]
      | succ b ihb =>
        have : a + (b + 1) = (a + b) + 1 := by omega
        rw [this]; simp only [rpow]; grind
    have hkk : k + k = 2 * k := by omega
    rw [← hkk]; exact hp k k
  have hD := Rat.le_trans (Rat.le_trans hA hB)
    (rat_mul_le_mul_of_nonneg_right (rpow_nonneg h1x (2 * k)) hC)
  rw [hpow2k] at hD
  have hx0 : 0 ≤ (k : Rat) / ((2 * N : Nat) : Rat) := by
    have := rat_div_le_div_of_nonneg (natCast_pos (by omega : 0 < 2 * N)) (natCast_le (Nat.zero_le k)); grind
  have hx1 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ 1 := by
    rw [rat_div_le_iff (natCast_pos (by omega))]; have := natCast_le (show k ≤ 2 * N by omega); grind
  have hbern := rat_bernoulli_inv hx0 hx1 k
  have hcast_kk : ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) =
                  (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)) := by
    have hmul_k : ((k * k : Nat) : Rat) = (k : Rat) * (k : Rat) := Rat.natCast_mul k k
    have hne2N : ((2 * N : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
    rw [hmul_k]; grind
  have hfac_nn : 0 ≤ 1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)) := by
    have := rat_mul_nonneg (natCast_le (Nat.zero_le k)) hx0; grind
  have hbern_sq : (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
                   (1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)))) *
                  (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
                   (1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)))) ≤ 1 := by
    have hnn := rat_mul_nonneg (rpow_nonneg h1x k) hfac_nn
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hnn hbern) (by grind)
  simp only [rpow]
  rw [hcast_kk]
  have hfac2_nn : 0 ≤ 1 * (1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat))) *
                      (1 + (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat))) :=
    rat_mul_nonneg (rat_mul_nonneg (by grind) hfac_nn) hfac_nn
  have hmul := rat_mul_le_mul_of_nonneg_right hfac2_nn hD
  have hu_nn : 0 ≤ u_ssrw N := by have := u_ssrw_pos N; grind
  have hfin := rat_mul_le_mul_of_nonneg_left hu_nn hbern_sq
  grind

/-! ## Section 5A: Ballot Ratio Window and Small/Large Local-Time Tail Bounds -/

/-- One-step lower and upper bounds on phi_fps(ell, N - 1) / phi_fps(ell, N):
    for 1 ≤ ell and ell + 4 ≤ N:
    (1 - (ell^2 + 6*N) / N^2) * phi_fps ell N ≤ phi_fps ell (N - 1)
    ≤ (1 + (ell^2 + 6*N) / N^2) * phi_fps ell N.
    More simply: if ell * ell ≤ N * N / 4 and 8 ≤ N, then
    (1 - (ell^2 + 6*N) / (N^2)) * phi ell N ≤ phi ell (N - 1) ≤ (1 + 6 / N) * phi ell N. -/
theorem phi_fps_step_N_bounds (ell N : Nat) (hell : 1 ≤ ell) (hle : ell + 4 ≤ N) :
    (1 - ((ell * ell : Nat) : Rat) / ((N * N : Nat) : Rat)) * phi_fps ell N ≤ phi_fps ell (N - 1) ∧
    phi_fps ell (N - 1) ≤ (1 + (6 : Rat) / (N : Rat)) * phi_fps ell N := by
  have hstep := phi_fps_step_N ell N hell (by omega)
  have hphi_nn : 0 ≤ phi_fps ell N := phi_fps_nonneg ell N
  have hden_pos : (0 : Rat) < ((2 * N - ell - 1 : Nat) : Rat) * ((2 * N - ell - 2 : Nat) : Rat) :=
    rat_mul_pos (natCast_pos (by omega)) (natCast_pos (by omega))
  have hden_ne : ((2 * N - ell - 1 : Nat) : Rat) * ((2 * N - ell - 2 : Nat) : Rat) ≠ 0 := by grind
  have hphi_eq : phi_fps ell (N - 1) =
      (4 * (N : Rat) * ((N - ell : Nat) : Rat)) /
      (((2 * N - ell - 1 : Nat) : Rat) * ((2 * N - ell - 2 : Nat) : Rat)) * phi_fps ell N := by
    grind
  rw [hphi_eq]
  have hcast_Ne : ((N - ell : Nat) : Rat) = (N : Rat) - (ell : Rat) := by
    have : (N - ell) + ell = N := by omega
    have := congrArg (fun k : Nat => (k : Rat)) this; grind
  have hcast_m1 : ((2 * N - ell - 1 : Nat) : Rat) = 2 * (N : Rat) - (ell : Rat) - 1 := by
    have : (2 * N - ell - 1) + ell + 1 = 2 * N := by omega
    have := congrArg (fun k : Nat => (k : Rat)) this; grind
  have hcast_m2 : ((2 * N - ell - 2 : Nat) : Rat) = 2 * (N : Rat) - (ell : Rat) - 2 := by
    have : (2 * N - ell - 2) + ell + 2 = 2 * N := by omega
    have := congrArg (fun k : Nat => (k : Rat)) this; grind
  constructor
  · -- Lower bound: (1 - ell^2 / N^2) ≤ 4N(N - ell) / ((2N - ell - 1)(2N - ell - 2))
    apply rat_mul_le_mul_of_nonneg_right hphi_nn
    rw [rat_le_div_iff hden_pos]
    -- Since (2N - ell - 1)(2N - ell - 2) ≤ (2N - ell)^2, it suffices to show
    -- (1 - ell^2 / N^2) * (2N - ell)^2 ≤ 4N(N - ell) = (2N - ell)^2 - ell^2,
    -- which is equivalent to (2N - ell)^2 / N^2 ≥ 1 (true since 2N - ell ≥ N!)
    have hden_le : ((2 * N - ell - 1 : Nat) : Rat) * ((2 * N - ell - 2 : Nat) : Rat) ≤
                   (2 * (N : Rat) - (ell : Rat)) * (2 * (N : Rat) - (ell : Rat)) := by
      rw [hcast_m1, hcast_m2]
      have h1 : 0 ≤ 2 * (N : Rat) - (ell : Rat) - 2 := by
        rw [← hcast_m2]; exact natCast_le (Nat.zero_le _)
      have h2 : 0 ≤ 2 * (N : Rat) - (ell : Rat) := by grind
      have ha := rat_mul_le_mul_of_nonneg_right h1 (show 2 * (N : Rat) - (ell : Rat) - 1 ≤ 2 * (N : Rat) - (ell : Rat) by grind)
      have hb := rat_mul_le_mul_of_nonneg_left h2 (show 2 * (N : Rat) - (ell : Rat) - 2 ≤ 2 * (N : Rat) - (ell : Rat) by grind)
      exact Rat.le_trans ha hb
    have h1m_nn : 0 ≤ 1 - ((ell * ell : Nat) : Rat) / ((N * N : Nat) : Rat) := by
      have hle1 : ((ell * ell : Nat) : Rat) / ((N * N : Nat) : Rat) ≤ 1 := by
        rw [rat_div_le_iff (natCast_pos (Nat.mul_pos (by omega) (by omega)))]
        have : ell * ell ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
        have := natCast_le this; grind
      grind
    have hstep1 := rat_mul_le_mul_of_nonneg_left h1m_nn hden_le
    have hstep2 : (1 - ((ell * ell : Nat) : Rat) / ((N * N : Nat) : Rat)) *
                  ((2 * (N : Rat) - (ell : Rat)) * (2 * (N : Rat) - (ell : Rat))) ≤
                  4 * (N : Rat) * ((N - ell : Nat) : Rat) := by
      rw [hcast_Ne]
      have hN2_pos : (0 : Rat) < ((N * N : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
      have hN2_ne : ((N * N : Nat) : Rat) ≠ 0 := by grind
      have hcast_N2 : ((N * N : Nat) : Rat) = (N : Rat) * (N : Rat) := Rat.natCast_mul N N
      have hcast_e2 : ((ell * ell : Nat) : Rat) = (ell : Rat) * (ell : Rat) := Rat.natCast_mul ell ell
      -- Multiply by N^2 > 0:
      -- RHS * N^2 - LHS * N^2 = ell^2 * ((2N - ell)^2 - N^2) = ell^2 * (N - ell) * (3N - ell) ≥ 0!
      have hdiff_nn : 0 ≤ (ell : Rat) * (ell : Rat) * (((N : Rat) - (ell : Rat)) * (3 * (N : Rat) - (ell : Rat))) := by
        have he2 : 0 ≤ (ell : Rat) * (ell : Rat) := rat_mul_nonneg (natCast_le (Nat.zero_le _)) (natCast_le (Nat.zero_le _))
        have hne : 0 ≤ (N : Rat) - (ell : Rat) := by rw [← hcast_Ne]; exact natCast_le (Nat.zero_le _)
        have h3n : 0 ≤ 3 * (N : Rat) - (ell : Rat) := by grind
        exact rat_mul_nonneg he2 (rat_mul_nonneg hne h3n)
      have hdiv := rat_div_le_div_of_nonneg hN2_pos hdiff_nn
      rw [hcast_N2] at hdiv
      rw [hcast_N2, hcast_e2]
      have hN_ne : (N : Rat) ≠ 0 := natCast_ne_zero (by omega)
      have hN2_ne' : (N : Rat) * (N : Rat) ≠ 0 := by grind
      have hz : (0 : Rat) / ((N : Rat) * (N : Rat)) = 0 := by grind
      rw [hz] at hdiv
      have hident : 4 * (N : Rat) * ((N : Rat) - (ell : Rat)) -
                    (1 - (ell : Rat) * (ell : Rat) / ((N : Rat) * (N : Rat))) *
                    ((2 * (N : Rat) - (ell : Rat)) * (2 * (N : Rat) - (ell : Rat))) =
                    (ell : Rat) * (ell : Rat) * (((N : Rat) - (ell : Rat)) * (3 * (N : Rat) - (ell : Rat))) /
                    ((N : Rat) * (N : Rat)) := by grind
      grind
    exact Rat.le_trans hstep1 hstep2
  · -- Upper bound: 4N(N - ell) / ((2N - ell - 1)(2N - ell - 2)) ≤ 1 + 6 / N
    apply rat_mul_le_mul_of_nonneg_right hphi_nn
    rw [rat_div_le_iff hden_pos]
    rw [hcast_Ne, hcast_m1, hcast_m2]
    have hN_pos : (0 : Rat) < (N : Rat) := natCast_pos (by omega)
    have hN_ne : (N : Rat) ≠ 0 := by grind
    -- Multiply by N > 0:
    -- (N + 6) * (2N - ell - 1)(2N - ell - 2) - 4 * N^2 * (N - ell)
    -- = N * (ell^2 - 6N + 3ell + 2) + 6 * (2N - ell - 1)(2N - ell - 2)
    -- ≥ -6 N^2 + 6 * N^2 = 0 (since 2N - ell - 2 ≥ N - 2 and wait: check ell = N - 4!)
    -- Wait: at ell = N - 4, 2N - ell - 2 = N + 2 ≥ N, so (2N - ell - 1)(2N - ell - 2) ≥ N^2!!
    have hm1_ge : (N : Rat) ≤ 2 * (N : Rat) - (ell : Rat) - 1 := by
      have := natCast_le (show N ≤ 2 * N - ell - 1 by omega)
      rw [← hcast_m1]; exact this
    have hm2_ge : (N : Rat) ≤ 2 * (N : Rat) - (ell : Rat) - 2 := by
      have := natCast_le (show N ≤ 2 * N - ell - 2 by omega)
      rw [← hcast_m2]; exact this
    have hprod_ge : (N : Rat) * (N : Rat) ≤ (2 * (N : Rat) - (ell : Rat) - 1) * (2 * (N : Rat) - (ell : Rat) - 2) :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left (by grind) hm2_ge)
        (rat_mul_le_mul_of_nonneg_right (by grind) hm1_ge)
    have h6_ge : 6 * (N : Rat) ≤ (6 / (N : Rat)) * ((2 * (N : Rat) - (ell : Rat) - 1) * (2 * (N : Rat) - (ell : Rat) - 2)) := by
      have h6N_nn : 0 ≤ (6 : Rat) / (N : Rat) := by have := rat_div_pos (by grind : (0 : Rat) < 6) hN_pos; grind
      have h := rat_mul_le_mul_of_nonneg_left h6N_nn hprod_ge
      have hsimp : (6 / (N : Rat)) * ((N : Rat) * (N : Rat)) = 6 * (N : Rat) := by grind
      rw [hsimp] at h; exact h
    have he2_nn : 0 ≤ (ell : Rat) * (ell : Rat) := rat_mul_nonneg (natCast_le (Nat.zero_le _)) (natCast_le (Nat.zero_le _))
    grind

/-- Iterated m-step ratio bounds on phi_fps(ell, N - m) vs phi_fps(ell, N):
    for 1 ≤ ell, 2 * m + ell + 4 ≤ N, and m * 12 ≤ N:
    (1 - m * ell^2 / ((N - m)^2)) * phi_fps ell N ≤ phi_fps ell (N - m)
    ≤ (1 + 24 * m / N) * phi_fps ell N. -/
theorem phi_fps_multi_step_N (ell N m : Nat) (hell : 1 ≤ ell) (hNm : 2 * m + ell + 4 ≤ N) (h12 : 24 * m ≤ N) :
    (1 - (m : Rat) * ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat)) * phi_fps ell N ≤
      phi_fps ell (N - m) ∧
    phi_fps ell (N - m) ≤ (1 + (24 * (m : Rat)) / (N : Rat)) * phi_fps ell N := by
  -- Prove by induction on m:
  -- Lower: rpow (1 - ell^2 / (N - m)^2) m * phi ell N ≤ phi ell (N - m), and (1 - x)^m ≥ 1 - m*x
  -- Upper: phi ell (N - m) ≤ rpow (1 + 12 / N) m * phi ell N, and (1 + 12/N)^m ≤ 1 + 24*m/N for 24*m ≤ N!
  have hbernoulli_lo : ∀ (x : Rat) (k : Nat), 0 ≤ x → x ≤ 1 → 1 - (k : Rat) * x ≤ rpow (1 - x) k := by
    intro x k hx0 hx1
    induction k with
    | zero => simp only [rpow]; grind
    | succ k ihk =>
      simp only [rpow]
      have h1x : 0 ≤ 1 - x := by grind
      have hstep := rat_mul_le_mul_of_nonneg_right h1x ihk
      have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      have hkx2 : 0 ≤ (k : Rat) * (x * x) := rat_mul_nonneg (natCast_le (Nat.zero_le k)) (rat_mul_nonneg hx0 hx0)
      rw [hk1]; grind
  have hbernoulli_hi : ∀ (x : Rat) (k : Nat), 0 ≤ x → (k : Rat) * x ≤ (1 : Rat) / 2 →
      rpow (1 + x) k ≤ 1 + 2 * (k : Rat) * x := by
    intro x k hx0 hkx
    induction k with
    | zero => simp only [rpow]; grind
    | succ k ihk =>
      simp only [rpow]
      have hk1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      have hkx' : (k : Rat) * x ≤ (1 : Rat) / 2 := by rw [hk1] at hkx; grind
      have ih := ihk hkx'
      have h1x : 0 ≤ 1 + x := by grind
      have hstep := rat_mul_le_mul_of_nonneg_right h1x ih
      have h2kx : 2 * (k : Rat) * x * x ≤ x := by
        have h := rat_mul_le_mul_of_nonneg_right hx0 (show 2 * (k : Rat) * x ≤ 1 by grind)
        grind
      rw [hk1]; grind
  -- Induct on k ≤ m to get power bounds at N - k:
  have hiter : ∀ k, k ≤ m →
      rpow (1 - ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat)) k * phi_fps ell N ≤
        phi_fps ell (N - k) ∧
      phi_fps ell (N - k) ≤ rpow (1 + (12 : Rat) / (N : Rat)) k * phi_fps ell N := by
    intro k hk
    induction k with
    | zero => simp only [Nat.sub_zero, rpow]; grind
    | succ k ihk =>
      have ⟨hlo, hhi⟩ := ihk (by omega)
      have hst := phi_fps_step_N_bounds ell (N - k) hell (by omega)
      have hsub : N - k - 1 = N - (k + 1) := by omega
      rw [hsub] at hst
      -- Compare 1 - ell^2 / (N - m)^2 ≤ 1 - ell^2 / (N - k)^2 and 1 + 6/(N - k) ≤ 1 + 12/N!
      have h1_le : 1 - ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) ≤
                   1 - ((ell * ell : Nat) : Rat) / (((N - k) * (N - k) : Nat) : Rat) := by
        have hd1 : (0 : Rat) < (((N - m) * (N - m) : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
        have hd2 : (0 : Rat) < (((N - k) * (N - k) : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
        have hle_d : (((N - m) * (N - m) : Nat) : Rat) ≤ (((N - k) * (N - k) : Nat) : Rat) :=
          natCast_le (Nat.mul_le_mul (by omega) (by omega))
        have hfrac : ((ell * ell : Nat) : Rat) / (((N - k) * (N - k) : Nat) : Rat) ≤
                     ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) := by
          rw [rat_div_le_iff hd2]
          have hmul : ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) * (((N - k) * (N - k) : Nat) : Rat) =
                      (((ell * ell : Nat) : Rat) * (((N - k) * (N - k) : Nat) : Rat)) / (((N - m) * (N - m) : Nat) : Rat) := by grind
          rw [hmul, rat_le_div_iff hd1]
          exact rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le _)) hle_d
        grind
      have h2_le : 1 + (6 : Rat) / ((N - k : Nat) : Rat) ≤ 1 + (12 : Rat) / (N : Rat) := by
        have hN_pos : (0 : Rat) < (N : Rat) := natCast_pos (by omega)
        have hNk_pos : (0 : Rat) < ((N - k : Nat) : Rat) := natCast_pos (by omega)
        have hfrac : (6 : Rat) / ((N - k : Nat) : Rat) ≤ (12 : Rat) / (N : Rat) := by
          rw [rat_div_le_iff hNk_pos]
          have hmul : (12 : Rat) / (N : Rat) * ((N - k : Nat) : Rat) = (12 * ((N - k : Nat) : Rat)) / (N : Rat) := by grind
          rw [hmul, rat_le_div_iff hN_pos]
          have : N ≤ 2 * (N - k) := by omega
          have := natCast_le this; grind
        grind
      have hx_nn : 0 ≤ 1 - ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) := by
        have hle1 : ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) ≤ 1 := by
          rw [rat_div_le_iff (natCast_pos (Nat.mul_pos (by omega) (by omega)))]
          have := natCast_le (Nat.mul_le_mul (show ell ≤ N - m by omega) (show ell ≤ N - m by omega)); grind
        grind
      have hy_nn : 0 ≤ 1 + (12 : Rat) / (N : Rat) := by
        have := rat_div_pos (by grind : (0 : Rat) < 12) (natCast_pos (by omega : 0 < N)); grind
      constructor
      · simp only [rpow]
        have ha := rat_mul_le_mul_of_nonneg_left hx_nn hlo
        have hb := rat_mul_le_mul_of_nonneg_right (phi_fps_nonneg ell (N - k)) h1_le
        have hc := Rat.le_trans (Rat.le_trans ha hb) hst.1
        grind
      · simp only [rpow]
        have ha := rat_mul_le_mul_of_nonneg_right (phi_fps_nonneg ell (N - k)) h2_le
        have hb := rat_mul_le_mul_of_nonneg_left hy_nn hhi
        have hc := Rat.le_trans (Rat.le_trans hst.2 ha) hb
        grind
  have ⟨hlo, hhi⟩ := hiter m (Nat.le_refl m)
  have hphi_nn := phi_fps_nonneg ell N
  have hNm_pos : 0 < (N - m) * (N - m) := Nat.mul_pos (by omega) (by omega)
  have hx0 : 0 ≤ ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) := by
    have := rat_div_le_div_of_nonneg (natCast_pos hNm_pos) (natCast_le (Nat.zero_le (ell * ell))); grind
  have hx1 : ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) ≤ 1 := by
    rw [rat_div_le_iff (natCast_pos hNm_pos)]
    have := natCast_le (Nat.mul_le_mul (show ell ≤ N - m by omega) (show ell ≤ N - m by omega)); grind
  have hy0 : 0 ≤ (12 : Rat) / (N : Rat) := by
    have := rat_div_pos (by grind : (0 : Rat) < 12) (natCast_pos (by omega : 0 < N)); grind
  have hmy : (m : Rat) * ((12 : Rat) / (N : Rat)) ≤ (1 : Rat) / 2 := by
    have hN_pos : (0 : Rat) < (N : Rat) := natCast_pos (by omega)
    have hmul : (m : Rat) * ((12 : Rat) / (N : Rat)) = (12 * (m : Rat)) / (N : Rat) := by grind
    rw [hmul, rat_div_le_iff hN_pos]
    have := natCast_le h12; grind
  have hb1 := hbernoulli_lo _ m hx0 hx1
  have hb2 := hbernoulli_hi _ m hy0 hmy
  constructor
  · have hb1' : 1 - (m : Rat) * ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) ≤
                rpow (1 - ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat)) m := by
      have hre : (m : Rat) * (((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat)) =
                 (m : Rat) * ((ell * ell : Nat) : Rat) / (((N - m) * (N - m) : Nat) : Rat) := by grind
      rw [← hre]; exact hb1
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hphi_nn hb1') hlo
  · have h2 : 1 + 2 * (m : Rat) * ((12 : Rat) / (N : Rat)) = 1 + 24 * (m : Rat) / (N : Rat) := by
      have hN_ne : (N : Rat) ≠ 0 := natCast_ne_zero (by omega); grind
    rw [h2] at hb2
    exact Rat.le_trans hhi (rat_mul_le_mul_of_nonneg_right hphi_nn hb2)

/-- Small-ell tail of S_phi_u(N):
    (sum_{ell=1}^{L_lo} phi_fps(ell, N) * u_ssrw(ell))^2 ≤ L_lo^3 / (2 * N^3). -/
theorem S_phi_u_small_tail (N L_lo : Nat) (hN : 1 ≤ N) (hL : L_lo ≤ N) :
    let T := finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0)
    T * T ≤ ((L_lo * L_lo * L_lo : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat) := by
  intro T
  -- Each term (1 ≤ ell ≤ L_lo) satisfies phi(ell, N) * u(ell) ≤ (ell / N) * u(N) * u(ell)
  -- and (ell * u(ell))^2 ≤ ell / 2 ≤ L_lo / 2, while (L_lo * u(N) / N)^2 ≤ L_lo^2 / (2 N^3)!
  -- Even cleaner: for 1 ≤ ell ≤ L_lo, (phi(ell, N) * u(ell))^2 ≤ (L_lo / (2 * N^2)) * u(N)^2 ≤ L_lo / (4 * N^3)!
  -- Wait: sum of L_lo terms each ≤ C has square ≤ L_lo^2 * C^2 = L_lo^3 / (4 * N^3) ≤ L_lo^3 / (2 * N^3)!!
  have hterm_sq : ∀ ell, 1 ≤ ell → ell ≤ L_lo →
      (phi_fps ell N * u_ssrw ell) * (phi_fps ell N * u_ssrw ell) ≤
      (L_lo : Rat) / ((2 * N * N * N : Nat) : Rat) := by
    intro ell hell hle
    have hphi := phi_fps_le_ell_div_N_mul_u ell N hell (by omega)
    have hphi_nn := phi_fps_nonneg ell N
    have hu_nn : 0 ≤ u_ssrw ell := by have := u_ssrw_pos ell; grind
    have hprod_le : phi_fps ell N * u_ssrw ell ≤ ((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell :=
      rat_mul_le_mul_of_nonneg_right hu_nn hphi
    have hprod_nn : 0 ≤ phi_fps ell N * u_ssrw ell := rat_mul_nonneg hphi_nn hu_nn
    have hsq1 : (phi_fps ell N * u_ssrw ell) * (phi_fps ell N * u_ssrw ell) ≤
                (((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell) * (((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell) :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left hprod_nn hprod_le)
        (rat_mul_le_mul_of_nonneg_right (Rat.le_trans hprod_nn hprod_le) hprod_le)
    -- Bound RHS: (ell^2 * u(ell)^2) * (u(N)^2 / N^2) ≤ (L_lo / 2) * (1 / (2N)) / N^2 = L_lo / (4 N^3) ≤ L_lo / (2 N^3)!
    have hu_ell := u_wallis_upper ell
    have hu_N := u_wallis_upper N
    have hu_ell2 : ((2 * ell : Nat) : Rat) * (u_ssrw ell * u_ssrw ell) ≤ 1 := by
      have h1 : 0 ≤ u_ssrw ell * u_ssrw ell := rat_mul_nonneg hu_nn hu_nn
      grind
    have hu_N2 : ((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N) ≤ 1 := by
      have huN_nn : 0 ≤ u_ssrw N := by have := u_ssrw_pos N; grind
      have h1 : 0 ≤ u_ssrw N * u_ssrw N := rat_mul_nonneg huN_nn huN_nn
      grind
    -- Multiply (ell * (2*ell*u(ell)^2) * (2*N*u(N)^2)) ≤ L_lo * 1 * 1:
    have h2e_nn : 0 ≤ ((2 * ell : Nat) : Rat) * (u_ssrw ell * u_ssrw ell) :=
      rat_mul_nonneg (natCast_le (Nat.zero_le _)) (rat_mul_nonneg hu_nn hu_nn)
    have hprod2 : (((2 * ell : Nat) : Rat) * (u_ssrw ell * u_ssrw ell)) *
                  (((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N)) ≤ 1 :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left h2e_nn hu_N2) (by grind)
    have hmul_ell : (ell : Rat) * ((((2 * ell : Nat) : Rat) * (u_ssrw ell * u_ssrw ell)) *
                    (((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N))) ≤ (L_lo : Rat) :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le ell)) hprod2)
        (by have := natCast_le hle; grind)
    have hden_pos : (0 : Rat) < ((2 * N * N * N : Nat) : Rat) :=
      natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    have hN_ne : (N : Rat) ≠ 0 := natCast_ne_zero (by omega)
    have hcast_den : ((2 * N * N * N : Nat) : Rat) = 2 * (N : Rat) * (N : Rat) * (N : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]; grind
    have hstep2 : (((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell) * (((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell) ≤
                  (L_lo : Rat) / ((2 * N * N * N : Nat) : Rat) := by
      rw [rat_le_div_iff hden_pos, hcast_den]
      have hre : (((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell) *
                 (((ell : Rat) / (N : Rat)) * u_ssrw N * u_ssrw ell) *
                 (2 * (N : Rat) * (N : Rat) * (N : Rat)) =
                 (1 : Rat) / 2 * ((ell : Rat) * ((((2 * ell : Nat) : Rat) * (u_ssrw ell * u_ssrw ell)) *
                 (((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N)))) := by grind
      rw [hre]
      have hL_nn : (0 : Rat) ≤ (L_lo : Rat) := natCast_le (Nat.zero_le L_lo)
      grind
    exact Rat.le_trans hsq1 hstep2
  -- Cauchy-Schwarz / simple square bound: if each of L_lo terms has a_i^2 ≤ B, then (sum a_i)^2 ≤ L_lo^2 * B!
  have hcs : ∀ (k : Nat) (a : Nat → Rat) (B : Rat), 0 ≤ B →
      (∀ i, i < k → 0 ≤ a i ∧ a i * a i ≤ B) →
      finSum k a * finSum k a ≤ ((k * k : Nat) : Rat) * B := by
    intro k a B hB ha
    -- By induction on k: (S + a)^2 = S^2 + 2 S a + a^2, and 2 S a ≤ S^2 / k + k a^2 (AM-GM!)
    induction k with
    | zero => simp only [finSum]; grind
    | succ k ihk =>
      rw [finSum_succ]
      have ih := ihk (fun i hi => ha i (by omega))
      have ⟨hak_nn, hak_sq⟩ := ha k (by omega)
      cases k with
      | zero => simp only [finSum]; grind
      | succ k' =>
        let m : Nat := k' + 1
        have hm_pos : (0 : Rat) < (m : Rat) := natCast_pos (by omega)
        -- AM-GM: 2 * S * a ≤ S^2 / m + m * a^2  (since (S - m*a)^2 ≥ 0!)
        have hamgm : 2 * finSum m a * a m ≤ finSum m a * finSum m a / (m : Rat) + (m : Rat) * (a m * a m) := by
          have hsq_nn : 0 ≤ (finSum m a - (m : Rat) * a m) * (finSum m a - (m : Rat) * a m) := by
            by_cases hs : 0 ≤ finSum m a - (m : Rat) * a m
            · exact rat_mul_nonneg hs hs
            · have hn : 0 ≤ -(finSum m a - (m : Rat) * a m) := by grind
              have := rat_mul_nonneg hn hn; grind
          have hdiv := rat_div_le_div_of_nonneg hm_pos hsq_nn
          have hm_ne : (m : Rat) ≠ 0 := by grind
          have hexp : (finSum m a - (m : Rat) * a m) * (finSum m a - (m : Rat) * a m) / (m : Rat) =
                      finSum m a * finSum m a / (m : Rat) - 2 * finSum m a * a m + (m : Rat) * (a m * a m) := by grind
          have hz : (0 : Rat) / (m : Rat) = 0 := by grind
          rw [hz, hexp] at hdiv
          grind
        have hcast_m2 : ((m * m : Nat) : Rat) = (m : Rat) * (m : Rat) := Rat.natCast_mul m m
        have hcast_m1 : (((m + 1) * (m + 1) : Nat) : Rat) = ((m : Rat) + 1) * ((m : Rat) + 1) := by
          rw [Rat.natCast_mul]; grind
        have hS2_le : finSum m a * finSum m a ≤ (m : Rat) * (m : Rat) * B := by
          rw [← hcast_m2]; exact ih
        have hS2_div : finSum m a * finSum m a / (m : Rat) ≤ (m : Rat) * B := by
          rw [rat_div_le_iff hm_pos]; grind
        have hma2 : (m : Rat) * (a m * a m) ≤ (m : Rat) * B :=
          rat_mul_le_mul_of_nonneg_left (by grind) hak_sq
        have h_goal : (finSum m a + a m) * (finSum m a + a m) ≤ (((m + 1) * (m + 1) : Nat) : Rat) * B := by
          rw [hcast_m1]
          have h1 : (finSum m a + a m) * (finSum m a + a m) =
                    finSum m a * finSum m a + 2 * finSum m a * a m + a m * a m := by grind
          rw [h1]
          have h2 : finSum m a * finSum m a + 2 * finSum m a * a m + a m * a m ≤
                    (m : Rat) * (m : Rat) * B + ((m : Rat) * B + (m : Rat) * B) + B := by
            grind
          have h3 : (m : Rat) * (m : Rat) * B + ((m : Rat) * B + (m : Rat) * B) + B =
                    ((m : Rat) + 1) * ((m : Rat) + 1) * B := by grind
          rw [h3] at h2; exact h2
        exact h_goal
  have hT_eq : T = finSum L_lo (fun i => phi_fps (i + 1) N * u_ssrw (i + 1)) := by
    simp only [T]
    rw [finSum_succ_shift L_lo]
    simp only [show ¬(1 ≤ 0) by omega, ite_false]
    have hc : finSum L_lo (fun i => if 1 ≤ i + 1 then phi_fps (i + 1) N * u_ssrw (i + 1) else 0) =
              finSum L_lo (fun i => phi_fps (i + 1) N * u_ssrw (i + 1)) := by
      apply finSum_congr; intro i _; simp
    rw [hc]; grind
  rw [hT_eq]
  have h2N3_pos : 0 < 2 * N * N * N :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2) (by omega : 0 < N)) (by omega : 0 < N)) (by omega : 0 < N)
  have hB_nn : 0 ≤ (L_lo : Rat) / ((2 * N * N * N : Nat) : Rat) := by
    have := rat_div_le_div_of_nonneg (natCast_pos h2N3_pos) (natCast_le (Nat.zero_le L_lo))
    grind
  have hres := hcs L_lo (fun i => phi_fps (i + 1) N * u_ssrw (i + 1))
    ((L_lo : Rat) / ((2 * N * N * N : Nat) : Rat)) hB_nn
    (fun i hi => ⟨rat_mul_nonneg (phi_fps_nonneg _ _) (by have := u_ssrw_pos (i + 1); grind),
                  hterm_sq (i + 1) (by omega) (by omega)⟩)
  have hcast3 : ((L_lo * L_lo * L_lo : Nat) : Rat) = ((L_lo * L_lo : Nat) : Rat) * (L_lo : Rat) :=
    Rat.natCast_mul (L_lo * L_lo) L_lo
  have hden_ne : ((2 * N * N * N : Nat) : Rat) ≠ 0 := natCast_ne_zero h2N3_pos
  rw [hcast3]; grind

/-- Large-ell tail of S_phi_u(N):
    for 8 ≤ L_hi ≤ N,
    sum_{ell = L_hi + 1}^N phi_fps(ell, N) * u_ssrw(ell) ≤ 16384 * N * u_ssrw(N) * u_ssrw(L_hi) / (L_hi^2). -/
theorem S_phi_u_large_tail (N L_hi : Nat) (hL : 8 ≤ L_hi) (hLN : L_hi ≤ N) :
    finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) ≤
    (16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi * L_hi : Nat) : Rat) := by
  -- For each ell > L_hi (so ell ≥ 9): let k = ell / 4 ≥ 2, then 4k ≤ ell ≤ 8k (actually ell ≤ 4k + 3 ≤ 8k).
  -- By binomTail_poly_decay_sq: binomTail ell N * (k^2 / (2N))^2 ≤ u_ssrw N,
  -- so binomTail ell N ≤ 4 * N^2 * u(N) / k^4 ≤ 16384 * N^2 * u(N) / ell^4,
  -- hence phi_fps ell N ≤ (ell / N) * binomTail ell N ≤ 16384 * N * u(N) / ell^3
  -- ≤ (16384 * N * u(N) / L_hi) * (1 / (ell - 1) - 1 / ell)!
  -- Summing telescoping 1/(ell - 1) - 1/ell over ell = L_hi + 1 .. N gives ≤ 1 / L_hi!
  have hterm : ∀ ell, L_hi < ell → ell ≤ N →
      phi_fps ell N * u_ssrw ell ≤
      ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / (L_hi : Rat)) *
      (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) := by
    intro ell hgt hle
    have hphi_eq : phi_fps ell N = ((ell : Rat) / ((2 * N - ell : Nat) : Rat)) * binomTail ell N := by
      rw [phi_fps_eq_ballot]
      simp only [ballot_phi, binomTail]
      have hne : ell ≠ 0 := by omega
      have hnot : ¬(N < ell) := by omega
      simp only [hne, hnot, ite_false]; grind
    have hphi_le : phi_fps ell N ≤ ((ell : Rat) / (N : Rat)) * binomTail ell N := by
      rw [hphi_eq]
      apply rat_mul_le_mul_of_nonneg_right (binomTail_nonneg ell N)
      rw [rat_div_le_iff (natCast_pos (by omega))]
      have hmul : (ell : Rat) / (N : Rat) * ((2 * N - ell : Nat) : Rat) =
                  ((ell : Rat) * ((2 * N - ell : Nat) : Rat)) / (N : Rat) := by grind
      rw [hmul, rat_le_div_iff (natCast_pos (by omega))]
      exact rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le ell)) (natCast_le (show N ≤ 2 * N - ell by omega))
    let k : Nat := ell / 4
    have hk_pos : 1 ≤ k := by omega
    have h4k : 4 * k ≤ ell := by omega
    have h8k : ell ≤ 8 * k := by omega
    have hdec := binomTail_poly_decay_sq ell N k h4k hle (by omega)
    -- (k^2 / (2N))^2 ≤ (1 + k^2 / (2N))^2, so binomTail ell N * (k^4 / (4 N^2)) ≤ u_ssrw N
    have hk2N_nn : 0 ≤ ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) := by
      have := rat_div_le_div_of_nonneg (natCast_pos (by omega : 0 < 2 * N)) (natCast_le (Nat.zero_le (k * k))); grind
    have hsq_le : rpow (((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) 2 ≤
                  rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) 2 := by
      simp only [rpow]
      have ha := rat_mul_le_mul_of_nonneg_left hk2N_nn (show ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) ≤ 1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) by grind)
      have hb := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ 1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) (show ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) ≤ 1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) by grind)
      grind
    have hbt1 : binomTail ell N * rpow (((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) 2 ≤ u_ssrw N :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left (binomTail_nonneg ell N) hsq_le) hdec
    -- Since ell ≤ 8k, ell^4 ≤ 4096 * k^4, so (ell^4 / (16384 * N^2)) ≤ k^4 / (4 N^2) = rpow (k^2/(2N)) 2!
    have hk4_ge : (ell : Rat) * (ell : Rat) * (ell : Rat) * (ell : Rat) ≤
                  4096 * ((k : Rat) * (k : Rat) * (k : Rat) * (k : Rat)) := by
      have h1 : (ell : Rat) ≤ 8 * (k : Rat) := by
        have := natCast_le h8k; rw [Rat.natCast_mul] at this; grind
      have he_nn : (0 : Rat) ≤ (ell : Rat) := natCast_le (Nat.zero_le ell)
      have hk_nn : (0 : Rat) ≤ (k : Rat) := natCast_le (Nat.zero_le k)
      have h2 : (ell : Rat) * (ell : Rat) ≤ (8 * (k : Rat)) * (8 * (k : Rat)) :=
        Rat.le_trans (rat_mul_le_mul_of_nonneg_left he_nn h1) (rat_mul_le_mul_of_nonneg_right (by grind) h1)
      have h4 : ((ell : Rat) * (ell : Rat)) * ((ell : Rat) * (ell : Rat)) ≤
                ((8 * (k : Rat)) * (8 * (k : Rat))) * ((8 * (k : Rat)) * (8 * (k : Rat))) :=
        Rat.le_trans (rat_mul_le_mul_of_nonneg_left (rat_mul_nonneg he_nn he_nn) h2)
          (rat_mul_le_mul_of_nonneg_right (rat_mul_nonneg (by grind) (by grind)) h2)
      grind
    have h4N2_pos : (0 : Rat) < 4 * (N : Rat) * (N : Rat) :=
      rat_mul_pos (rat_mul_pos (by grind) (natCast_pos (by omega))) (natCast_pos (by omega))
    have hfrac_le : ((ell : Rat) * (ell : Rat) * (ell : Rat) * (ell : Rat)) / (16384 * (N : Rat) * (N : Rat)) ≤
                    rpow (((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) 2 := by
      simp only [rpow]
      have hcast_k2 : ((k * k : Nat) : Rat) = (k : Rat) * (k : Rat) := Rat.natCast_mul k k
      have hcast_2N : ((2 * N : Nat) : Rat) = 2 * (N : Rat) := by rw [Rat.natCast_mul]; grind
      rw [hcast_k2, hcast_2N]
      have hN_ne : (N : Rat) ≠ 0 := natCast_ne_zero (by omega)
      have hdiv := rat_div_le_div_of_nonneg (rat_mul_pos (by grind : (0 : Rat) < 4096) h4N2_pos) hk4_ge
      grind
    have hbt2 : binomTail ell N * (((ell : Rat) * (ell : Rat) * (ell : Rat) * (ell : Rat)) / (16384 * (N : Rat) * (N : Rat))) ≤
                u_ssrw N :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left (binomTail_nonneg ell N) hfrac_le) hbt1
    -- Now multiply by (16384 * N) / (ell^3) > 0:
    -- phi_fps ell N ≤ (ell / N) * binomTail ell N ≤ 16384 * N * u(N) / ell^3
    -- ≤ (16384 * N * u(N) / L_hi) * (1 / (ell - 1) - 1 / ell) since 1/(ell-1) - 1/ell = 1/(ell*(ell-1)) ≥ 1/ell^2!
    have he_pos : (0 : Rat) < (ell : Rat) := natCast_pos (by omega)
    have he1_pos : (0 : Rat) < ((ell - 1 : Nat) : Rat) := natCast_pos (by omega)
    have hL_pos : (0 : Rat) < (L_hi : Rat) := natCast_pos (by omega)
    have hN_pos : (0 : Rat) < (N : Rat) := natCast_pos (by omega)
    have hbt_bound : ((ell : Rat) / (N : Rat)) * binomTail ell N ≤
                     (16384 : Rat) * (N : Rat) * u_ssrw N / ((ell : Rat) * (ell : Rat) * (ell : Rat)) := by
      have he3_pos : (0 : Rat) < (ell : Rat) * (ell : Rat) * (ell : Rat) :=
        rat_mul_pos (rat_mul_pos he_pos he_pos) he_pos
      rw [rat_le_div_iff he3_pos]
      have h16N : (0 : Rat) ≤ 16384 * (N : Rat) := by grind
      have hmul := rat_mul_le_mul_of_nonneg_left h16N hbt2
      have hN_ne : (N : Rat) ≠ 0 := by grind
      grind
    have hphi_bound := Rat.le_trans hphi_le hbt_bound
    -- Replace 1 / ell^3 ≤ (1 / L_hi) * (1 / (ell - 1) - 1 / ell)
    have hinv_le : 1 / ((ell : Rat) * (ell : Rat) * (ell : Rat)) ≤
                   (1 / (L_hi : Rat)) * (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) := by
      have hcast_e1 : ((ell - 1 : Nat) : Rat) = (ell : Rat) - 1 := by
        have : ell = (ell - 1) + 1 := by omega
        have := congrArg (fun m : Nat => (m : Rat)) this; grind
      have hdiff : (1 / (L_hi : Rat)) * (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) =
                   1 / ((L_hi : Rat) * ((ell - 1 : Nat) : Rat) * (ell : Rat)) := by
        have he_ne : (ell : Rat) ≠ 0 := by grind
        have he1_ne : ((ell - 1 : Nat) : Rat) ≠ 0 := by grind
        have hL_ne : (L_hi : Rat) ≠ 0 := by grind
        rw [hcast_e1] at he1_ne ⊢; grind
      rw [hdiff]
      have hd1 : (0 : Rat) < (ell : Rat) * (ell : Rat) * (ell : Rat) := rat_mul_pos (rat_mul_pos he_pos he_pos) he_pos
      have hd2 : (0 : Rat) < (L_hi : Rat) * ((ell - 1 : Nat) : Rat) * (ell : Rat) :=
        rat_mul_pos (rat_mul_pos hL_pos he1_pos) he_pos
      rw [rat_div_le_iff hd1]
      have hmul : 1 / ((L_hi : Rat) * ((ell - 1 : Nat) : Rat) * (ell : Rat)) * ((ell : Rat) * (ell : Rat) * (ell : Rat)) =
                  ((ell : Rat) * (ell : Rat) * (ell : Rat)) / ((L_hi : Rat) * ((ell - 1 : Nat) : Rat) * (ell : Rat)) := by grind
      rw [hmul, rat_le_div_iff hd2]
      have h1 : (L_hi : Rat) * ((ell - 1 : Nat) : Rat) ≤ (ell : Rat) * (ell : Rat) :=
        Rat.le_trans (rat_mul_le_mul_of_nonneg_left (by grind) (natCast_le (show ell - 1 ≤ ell by omega)))
          (rat_mul_le_mul_of_nonneg_right (by grind) (natCast_le (show L_hi ≤ ell by omega)))
      have h2 := rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ (ell : Rat)) h1
      grind
    have hu_le : u_ssrw ell ≤ u_ssrw L_hi := u_ssrw_antitone (by omega)
    have hcoeff_nn : 0 ≤ (16384 : Rat) * (N : Rat) * u_ssrw N :=
      rat_mul_nonneg (by grind) (by have := u_ssrw_pos N; grind)
    have hstep1 := rat_mul_le_mul_of_nonneg_left hcoeff_nn hinv_le
    have hphi_bound2 : phi_fps ell N ≤ ((16384 : Rat) * (N : Rat) * u_ssrw N / (L_hi : Rat)) *
                       (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) := by
      have hre : (16384 : Rat) * (N : Rat) * u_ssrw N * (1 / ((ell : Rat) * (ell : Rat) * (ell : Rat))) =
                 (16384 : Rat) * (N : Rat) * u_ssrw N / ((ell : Rat) * (ell : Rat) * (ell : Rat)) := by grind
      have hre2 : (16384 : Rat) * (N : Rat) * u_ssrw N * ((1 / (L_hi : Rat)) * (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat))) =
                  ((16384 : Rat) * (N : Rat) * u_ssrw N / (L_hi : Rat)) * (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) := by grind
      rw [hre, hre2] at hstep1
      exact Rat.le_trans hphi_bound hstep1
    have huL_nn : 0 ≤ u_ssrw L_hi := by have := u_ssrw_pos L_hi; grind
    have hmul_u := Rat.le_trans (rat_mul_le_mul_of_nonneg_left (phi_fps_nonneg ell N) hu_le)
      (rat_mul_le_mul_of_nonneg_right huL_nn hphi_bound2)
    grind
  -- Sum hterm over ell = 0..N; telescoping sum of (1/(ell-1) - 1/ell) for L_hi < ell ≤ N is ≤ 1 / L_hi!
  have htel : ∀ M, L_hi ≤ M →
      finSum (M + 1) (fun ell => if L_hi < ell then (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) else 0) =
      1 / (L_hi : Rat) - 1 / (M : Rat) := by
    intro M hLM
    induction M with
    | zero => omega
    | succ M ihM =>
      by_cases hle : L_hi ≤ M
      · rw [finSum_succ (M + 1), ihM hle]
        have hgt : L_hi < M + 1 := by omega
        have hsub : M + 1 - 1 = M := by omega
        simp only [hgt, ite_true, hsub]; grind
      · have heq : L_hi = M + 1 := by omega
        rw [heq]
        have hz : finSum (M + 1 + 1) (fun ell => if M + 1 < ell then (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) else 0) = 0 :=
          finSum_eq_zero (fun ell hell => by
            have hnot : ¬(M + 1 < ell) := by omega
            simp [hnot])
        rw [hz]; grind
  have hsum_le : finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) ≤
      ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / (L_hi : Rat)) *
      finSum (N + 1) (fun ell => if L_hi < ell then (1 / ((ell - 1 : Nat) : Rat) - 1 / (ell : Rat)) else 0) := by
    rw [← finSum_mul_left]
    apply finSum_le; intro ell hell
    by_cases hgt : L_hi < ell
    · simp only [hgt, ite_true]
      exact hterm ell hgt (by omega)
    · simp only [hgt, ite_false]; grind
  rw [htel N hLN] at hsum_le
  have h1N_nn : 0 ≤ 1 / (N : Rat) := by have := rat_div_pos (by grind : (0 : Rat) < 1) (natCast_pos (by omega : 0 < N)); grind
  have hC_nn : 0 ≤ (16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / (L_hi : Rat) := by
    have h1 : (0 : Rat) ≤ (16384 : Rat) * (N : Rat) := rat_mul_nonneg (by grind) (natCast_le (Nat.zero_le N))
    have h2 : (0 : Rat) ≤ u_ssrw N := by have := u_ssrw_pos N; grind
    have h3 : (0 : Rat) ≤ u_ssrw L_hi := by have := u_ssrw_pos L_hi; grind
    have hnum := rat_mul_nonneg (rat_mul_nonneg h1 h2) h3
    have hdiv := rat_div_le_div_of_nonneg (natCast_pos (by omega : 0 < L_hi)) hnum
    have hz : (0 : Rat) / (L_hi : Rat) = 0 := by have := natCast_ne_zero (by omega : 0 < L_hi); grind
    rw [hz] at hdiv; exact hdiv
  have hdrop := rat_mul_le_mul_of_nonneg_left hC_nn (show 1 / (L_hi : Rat) - 1 / (N : Rat) ≤ 1 / (L_hi : Rat) by grind)
  have hcast_L2 : ((L_hi * L_hi : Nat) : Rat) = (L_hi : Rat) * (L_hi : Rat) := Rat.natCast_mul L_hi L_hi
  have hL_ne : (L_hi : Rat) ≠ 0 := natCast_ne_zero (by omega)
  rw [hcast_L2]
  have hfin := Rat.le_trans hsum_le hdrop
  grind

/-! ## Section 5B: Second Moment Bound for Local-Time Differences of 1D SSRW Bridge -/

theorem P_ssrw_nonneg : ∀ (n : Nat) (x : Int), 0 ≤ P_ssrw n x
  | 0, x => by simp only [P_ssrw]; by_cases hx : x = 0 <;> simp only [hx, ite_true, ite_false] <;> grind
  | n + 1, x => by
    simp only [P_ssrw]
    have h1 := P_ssrw_nonneg n (x - 1)
    have h2 := P_ssrw_nonneg n (x + 1)
    grind

theorem P_ssrw_symm : ∀ (n : Nat) (x : Int), P_ssrw n (-x) = P_ssrw n x
  | 0, x => by
    simp only [P_ssrw]
    by_cases hx : x = 0
    · subst hx; simp
    · have hne : -x ≠ 0 := by omega
      simp [hx, hne]
  | n + 1, x => by
    simp only [P_ssrw]
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    rw [h1, h2, P_ssrw_symm n (x + 1), P_ssrw_symm n (x - 1)]; grind

theorem P_ssrw_parity : ∀ (n : Nat) (x : Int), (x + (n : Int)) % 2 ≠ 0 → P_ssrw n x = 0
  | 0, x, hp => by
    simp only [P_ssrw]
    have hne : x ≠ 0 := by omega
    simp [hne]
  | n + 1, x, hp => by
    simp only [P_ssrw, P_ssrw_parity n (x - 1) (by omega), P_ssrw_parity n (x + 1) (by omega)]
    grind

/-- Monotonicity of P_ssrw(2m, 2k) in k ≥ 0: P_ssrw (2m) (2(k+1)) ≤ P_ssrw (2m) (2k). -/
theorem P_ssrw_even_antitone (m k : Nat) :
    P_ssrw (2 * m) ((2 * (k + 1) : Nat) : Int) ≤ P_ssrw (2 * m) ((2 * k : Nat) : Int) := by
  by_cases hle : m < k + 1
  · -- P_ssrw (2m) (2(k+1)) = 0 since 2(k+1) > 2m!
    have hz : ∀ (n : Nat) (x : Int), (n : Int) < x → P_ssrw n x = 0 := by
      intro n
      induction n with
      | zero =>
        intro x hx
        simp only [P_ssrw]
        have hne : x ≠ 0 := by omega
        simp only [hne, ite_false]
      | succ n ihn =>
        intro x hx; simp only [P_ssrw, ihn (x - 1) (by omega), ihn (x + 1) (by omega)]; grind
    rw [hz (2 * m) _ (by omega)]
    exact P_ssrw_nonneg _ _
  · -- k + 1 ≤ m: use P_ssrw_eq_choose!
    have h1 := P_ssrw_eq_choose (2 * m) (m + k + 1)
    have h2 := P_ssrw_eq_choose (2 * m) (m + k)
    have hx1 : (2 * ((m + k + 1 : Nat) : Int) - ((2 * m : Nat) : Int)) = ((2 * (k + 1) : Nat) : Int) := by omega
    have hx2 : (2 * ((m + k : Nat) : Int) - ((2 * m : Nat) : Int)) = ((2 * k : Nat) : Int) := by omega
    rw [hx1] at h1; rw [hx2] at h2
    rw [h1, h2]
    apply rat_div_le_div_of_nonneg (rpow_pos (by grind : (0 : Rat) < 2) (2 * m))
    -- Show choose (2m) (m + k + 1) ≤ choose (2m) (m + k) via absorption!
    have habs : (m + k + 1) * choose (2 * m) (m + k + 1) = (m - k) * choose (2 * m) (m + k) := by
      -- (m + k + 1) * C(2m, m + k + 1) = 2m * C(2m - 1, m + k)
      -- (m - k) * C(2m, m + k) = 2m * C(2m - 1, m + k) (by symmetry!)
      have hm1 : 2 * m = (2 * m - 1) + 1 := by omega
      have ha1 := choose_absorption (2 * m - 1) (m + k)
      rw [← hm1] at ha1
      have hsym1 := choose_symm (2 * m) (m - k) (by omega)
      have hsym2 := choose_symm (2 * m - 1) (m - k - 1) (by omega)
      have hs1 : 2 * m - (m - k) = m + k := by omega
      have hs2 : 2 * m - 1 - (m - k - 1) = m + k := by omega
      rw [hs1] at hsym1; rw [hs2] at hsym2
      have ha2 := choose_absorption (2 * m - 1) (m - k - 1)
      have hmk : m - k = (m - k - 1) + 1 := by omega
      rw [← hm1, ← hmk, ← hsym1, ← hsym2] at ha2
      omega
    have hle_c : choose (2 * m) (m + k + 1) ≤ choose (2 * m) (m + k) := by
      -- Since m - k ≤ m + k + 1 and (m + k + 1) * A = (m - k) * B ≤ (m + k + 1) * B, A ≤ B!
      have hmul : (m + k + 1) * choose (2 * m) (m + k + 1) ≤ (m + k + 1) * choose (2 * m) (m + k) := by
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact natCast_le hle_c

theorem P_ssrw_even_le_u (m k : Nat) : P_ssrw (2 * m) ((2 * k : Nat) : Int) ≤ u_ssrw m := by
  induction k with
  | zero => rw [show ((2 * 0 : Nat) : Int) = 0 by omega, P_ssrw_even_zero]; exact Rat.le_refl
  | succ k ih => exact Rat.le_trans (P_ssrw_even_antitone m k) ih

/-- Telescoping potential kernel bound for 1D SSRW:
    sum_{m=0}^r (u_ssrw m - P_ssrw (2m) (2d)) ≤ 2 * d. -/
theorem P_ssrw_even_diff_sum (d r : Nat) :
    finSum (r + 1) (fun m => u_ssrw m - P_ssrw (2 * m) ((2 * d : Nat) : Int)) ≤ ((2 * d : Nat) : Rat) := by
  let delta (m k : Nat) : Rat :=
    P_ssrw (2 * m) ((2 * k : Nat) : Int) - P_ssrw (2 * m) ((2 * (k + 1) : Nat) : Int)
  -- Step 1: 2-step recurrence for P_ssrw (2*(m+1)) (2*k)
  have h2step : ∀ m x, P_ssrw (2 * (m + 1)) x =
      (1 : Rat) / 4 * P_ssrw (2 * m) (x - 2) + (1 : Rat) / 2 * P_ssrw (2 * m) x +
      (1 : Rat) / 4 * P_ssrw (2 * m) (x + 2) := by
    intro m x
    have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h]; simp only [P_ssrw]
    have h1 : x - 1 - 1 = x - 2 := by omega
    have h2 : x - 1 + 1 = x := by omega
    have h3 : x + 1 - 1 = x := by omega
    have h4 : x + 1 + 1 = x + 2 := by omega
    rw [h1, h2, h3, h4]; grind
  -- Step 2: finSum (r + 1) (fun m => delta m 0) ≤ 2
  have hbase : finSum (r + 1) (fun m => delta m 0) ≤ 2 := by
    have hstep0 : ∀ m, delta m 0 = 2 * (P_ssrw (2 * m) 0 - P_ssrw (2 * (m + 1)) 0) := by
      intro m
      simp only [delta]
      have h := h2step m 0
      have hs := P_ssrw_symm (2 * m) 2
      have h0 : ((2 * 0 : Nat) : Int) = 0 := by omega
      have h2' : ((2 * (0 + 1) : Nat) : Int) = 2 := by omega
      have hm2 : (0 : Int) - 2 = -2 := by omega
      have hp2 : (0 : Int) + 2 = 2 := by omega
      rw [hm2, hp2, hs] at h
      rw [h0, h2']; grind
    have htel : finSum (r + 1) (fun m => delta m 0) = 2 * (1 - P_ssrw (2 * (r + 1)) 0) := by
      have hc : finSum (r + 1) (fun m => delta m 0) =
                2 * finSum (r + 1) (fun m => P_ssrw (2 * m) 0 - P_ssrw (2 * (m + 1)) 0) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro m _; exact hstep0 m
      rw [hc]
      have ht : ∀ M, finSum M (fun m => P_ssrw (2 * m) 0 - P_ssrw (2 * (m + 1)) 0) = 1 - P_ssrw (2 * M) 0 := by
        intro M
        induction M with
        | zero => simp only [finSum, Nat.mul_zero, P_ssrw, ite_true]; grind
        | succ M ihM => rw [finSum_succ, ihM]; grind
      rw [ht (r + 1)]
    rw [htel]
    have hnn := P_ssrw_nonneg (2 * (r + 1)) 0
    grind
  -- Step 3: finSum (r + 1) (fun m => delta m (k + 1)) ≤ finSum (r + 1) (fun m => delta m k)
  have hstep_k : ∀ k, finSum (r + 1) (fun m => delta m (k + 1)) ≤ finSum (r + 1) (fun m => delta m k) := by
    intro k
    have hrec : ∀ m, delta m (k + 1) - delta m k =
        4 * (P_ssrw (2 * m) ((2 * (k + 1) : Nat) : Int) - P_ssrw (2 * (m + 1)) ((2 * (k + 1) : Nat) : Int)) := by
      intro m
      simp only [delta]
      have h := h2step m ((2 * (k + 1) : Nat) : Int)
      have hm2 : ((2 * (k + 1) : Nat) : Int) - 2 = ((2 * k : Nat) : Int) := by omega
      have hp2 : ((2 * (k + 1) : Nat) : Int) + 2 = ((2 * (k + 1 + 1) : Nat) : Int) := by omega
      rw [hm2, hp2] at h; grind
    have htel : finSum (r + 1) (fun m => delta m (k + 1)) - finSum (r + 1) (fun m => delta m k) =
                -4 * P_ssrw (2 * (r + 1)) ((2 * (k + 1) : Nat) : Int) := by
      have h1 : finSum (r + 1) (fun m => delta m (k + 1)) =
                finSum (r + 1) (fun m => delta m k) +
                4 * finSum (r + 1) (fun m => P_ssrw (2 * m) ((2 * (k + 1) : Nat) : Int) - P_ssrw (2 * (m + 1)) ((2 * (k + 1) : Nat) : Int)) := by
        rw [← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro m _
        have := hrec m; grind
      have ht : ∀ M, finSum M (fun m => P_ssrw (2 * m) ((2 * (k + 1) : Nat) : Int) - P_ssrw (2 * (m + 1)) ((2 * (k + 1) : Nat) : Int)) =
                     -P_ssrw (2 * M) ((2 * (k + 1) : Nat) : Int) := by
        intro M
        induction M with
        | zero =>
          simp only [finSum, Nat.mul_zero, P_ssrw]
          have hne : ((2 * (k + 1) : Nat) : Int) ≠ 0 := by omega
          simp only [hne, ite_false]; grind
        | succ M ihM => rw [finSum_succ, ihM]; grind
      rw [h1, ht (r + 1)]; grind
    have hnn := P_ssrw_nonneg (2 * (r + 1)) ((2 * (k + 1) : Nat) : Int)
    grind
  -- Step 4: By induction on k, finSum (r + 1) (fun m => delta m k) ≤ 2
  have hall_k : ∀ k, finSum (r + 1) (fun m => delta m k) ≤ 2 := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ihk => exact Rat.le_trans (hstep_k k) ihk
  -- Step 5: Sum delta m k over k = 0 .. d - 1 to telescope u_ssrw m - P_ssrw (2m) (2d)!
  induction d with
  | zero =>
    have hz : finSum (r + 1) (fun m => u_ssrw m - P_ssrw (2 * m) ((2 * 0 : Nat) : Int)) = 0 :=
      finSum_eq_zero (fun m _ => by
        have h0 : ((2 * 0 : Nat) : Int) = 0 := by omega
        rw [h0, P_ssrw_even_zero]; grind)
    rw [hz]; simp only [Nat.mul_zero]; grind
  | succ d ihd =>
    have hsplit : finSum (r + 1) (fun m => u_ssrw m - P_ssrw (2 * m) ((2 * (d + 1) : Nat) : Int)) =
                  finSum (r + 1) (fun m => u_ssrw m - P_ssrw (2 * m) ((2 * d : Nat) : Int)) +
                  finSum (r + 1) (fun m => delta m d) := by
      rw [← finSum_add]
      apply finSum_congr; intro m _
      simp only [delta]; grind
    rw [hsplit]
    have h1 := hall_k d
    have hcast : ((2 * (d + 1) : Nat) : Rat) = ((2 * d : Nat) : Rat) + 2 := by
      have : 2 * (d + 1) = 2 * d + 2 := by omega
      have := congrArg (fun k : Nat => (k : Rat)) this; grind
    rw [hcast]; grind

/-- Exact 2-point Markov probability on allPaths (2 * r):
    for 0 ≤ a ≤ b ≤ n,
    (1 / 2^n) * #{w ∈ allPaths n | endPos w = 0 ∧ endPos (w.drop (n - a)) = x ∧ endPos (w.drop (n - b)) = y}
    = P_ssrw a x * P_ssrw (b - a) (y - x) * P_ssrw (n - b) (-y). -/
theorem allPaths_two_point (n a b : Nat) (hab : a ≤ b) (hbn : b ≤ n) (x y : Int) :
    (1 / rpow 2 n) * listSum ((allPaths n).map (fun w =>
      if endPos w = 0 ∧ endPos (w.drop (n - a)) = x ∧ endPos (w.drop (n - b)) = y then (1 : Rat) else 0)) =
    P_ssrw a x * P_ssrw (b - a) (y - x) * P_ssrw (n - b) (-y) := by
  have hlen_split : n = (n - b) + ((b - a) + a) := by omega
  have hpow : ∀ u v, rpow (2 : Rat) (u + v) = rpow 2 u * rpow 2 v := by
    intro u v
    induction v with
    | zero => simp [rpow]
    | succ v ihv =>
      have : u + (v + 1) = (u + v) + 1 := by omega
      rw [this]; simp only [rpow]; grind
  rw [P_ssrw_eq_path_sum a x, P_ssrw_eq_path_sum (b - a) (y - x), P_ssrw_eq_path_sum (n - b) (-y)]
  -- Split allPaths n via allPaths_add twice: w = w3 ++ (w2 ++ w1) with |w3| = n-b, |w2| = b-a, |w1| = a!
  have hsplit_sum : listSum ((allPaths n).map (fun w =>
      if endPos w = 0 ∧ endPos (w.drop (n - a)) = x ∧ endPos (w.drop (n - b)) = y then (1 : Rat) else 0)) =
      listSum ((allPaths (n - b)).map (fun w3 => if endPos w3 = -y then (1 : Rat) else 0)) *
      (listSum ((allPaths (b - a)).map (fun w2 => if endPos w2 = y - x then (1 : Rat) else 0)) *
       listSum ((allPaths a).map (fun w1 => if endPos w1 = x then (1 : Rat) else 0))) := by
    have hA := allPaths_add (n - b) ((b - a) + a) (fun w =>
      if endPos w = 0 ∧ endPos (w.drop (n - a)) = x ∧ endPos (w.drop (n - b)) = y then (1 : Rat) else 0)
    rw [← hlen_split] at hA
    rw [hA]
    have hmul_r : ∀ (l : List (List Bool)) (g : List Bool → Rat) (c : Rat),
        listSum (l.map (fun z => g z * c)) = listSum (l.map g) * c := by
      intro l g c
      induction l with
      | nil => simp [listSum]
      | cons z zs ih => simp only [List.map, listSum, ih]; grind
    have hmul_l : ∀ (l : List (List Bool)) (c : Rat) (g : List Bool → Rat),
        listSum (l.map (fun z => c * g z)) = c * listSum (l.map g) := by
      intro l c g
      induction l with
      | nil => simp [listSum]
      | cons z zs ih => simp only [List.map, listSum, ih]; grind
    have houter : listSum ((allPaths (n - b)).map (fun w3 =>
        listSum ((allPaths ((b - a) + a)).map (fun w21 =>
          if endPos (w3 ++ w21) = 0 ∧ endPos ((w3 ++ w21).drop (n - a)) = x ∧ endPos ((w3 ++ w21).drop (n - b)) = y
          then (1 : Rat) else 0)))) =
        listSum ((allPaths (n - b)).map (fun w3 =>
          (if endPos w3 = -y then (1 : Rat) else 0) *
          (listSum ((allPaths (b - a)).map (fun w2 => if endPos w2 = y - x then (1 : Rat) else 0)) *
           listSum ((allPaths a).map (fun w1 => if endPos w1 = x then (1 : Rat) else 0))))) := by
      apply listSum_congr; intro w3 hw3
      have hlen3 : w3.length = n - b := allPaths_length _ w3 hw3
      rw [allPaths_add (b - a) a]
      have hmid : listSum ((allPaths (b - a)).map (fun w2 =>
          listSum ((allPaths a).map (fun w1 =>
            if endPos (w3 ++ (w2 ++ w1)) = 0 ∧
               endPos ((w3 ++ (w2 ++ w1)).drop (n - a)) = x ∧
               endPos ((w3 ++ (w2 ++ w1)).drop (n - b)) = y
            then (1 : Rat) else 0)))) =
          listSum ((allPaths (b - a)).map (fun w2 =>
            (if endPos w3 = -y then (1 : Rat) else 0) *
            ((if endPos w2 = y - x then (1 : Rat) else 0) *
             listSum ((allPaths a).map (fun w1 => if endPos w1 = x then (1 : Rat) else 0))))) := by
        apply listSum_congr; intro w2 hw2
        have hlen2 : w2.length = b - a := allPaths_length _ w2 hw2
        have hdrop_b : ∀ w1, (w3 ++ (w2 ++ w1)).drop (n - b) = w2 ++ w1 := fun w1 => by
          rw [← hlen3]; exact List.drop_left
        have hdrop_a : ∀ w1, (w3 ++ (w2 ++ w1)).drop (n - a) = w1 := fun w1 => by
          have hna : n - a = (w3 ++ w2).length := by rw [List.length_append, hlen3, hlen2]; omega
          have hassoc : w3 ++ (w2 ++ w1) = (w3 ++ w2) ++ w1 := (List.append_assoc w3 w2 w1).symm
          rw [hassoc, hna]; exact List.drop_left
        have hinner : listSum ((allPaths a).map (fun w1 =>
            if endPos (w3 ++ (w2 ++ w1)) = 0 ∧
               endPos ((w3 ++ (w2 ++ w1)).drop (n - a)) = x ∧
               endPos ((w3 ++ (w2 ++ w1)).drop (n - b)) = y
            then (1 : Rat) else 0)) =
            listSum ((allPaths a).map (fun w1 =>
              ((if endPos w3 = -y then (1 : Rat) else 0) * (if endPos w2 = y - x then (1 : Rat) else 0)) *
              (if endPos w1 = x then (1 : Rat) else 0))) := by
          apply listSum_congr; intro w1 _
          rw [hdrop_a w1, hdrop_b w1, endPos_append, endPos_append]
          by_cases h3 : endPos w3 = -y <;>
          by_cases h2' : endPos w2 = y - x <;>
          by_cases h1' : endPos w1 = x
          · have ha : endPos w3 + (endPos w2 + endPos w1) = 0 := by omega
            have hb : endPos w2 + endPos w1 = y := by omega
            simp only [h3, h2', h1', ha, hb, and_self, ite_true]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h1', ite_false]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h2', ite_false]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h1', ite_false]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h3, ite_false]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h3, ite_false]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h3, ite_false]; grind
          · have hnot : ¬(endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y) := by omega
            have hlhs : (if endPos w3 + (endPos w2 + endPos w1) = 0 ∧ endPos w1 = x ∧ endPos w2 + endPos w1 = y then (1 : Rat) else 0) = 0 :=
              ite_eq_right (fun h => absurd h hnot)
            rw [hlhs]; simp only [h3, ite_false]; grind
        rw [hinner, hmul_l]; grind
      rw [hmid, hmul_l, hmul_r]
    rw [houter, hmul_r]
  rw [hsplit_sum]
  have hpow_n : rpow 2 n = rpow 2 (n - b) * (rpow 2 (b - a) * rpow 2 a) := by
    conv => lhs; rw [hlen_split]
    rw [hpow (n - b) ((b - a) + a), hpow (b - a) a]
  have hp1 : rpow 2 (n - b) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) (n - b); grind
  have hp2 : rpow 2 (b - a) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) (b - a); grind
  have hp3 : rpow 2 a ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind) a; grind
  rw [hpow_n]; grind

/-- Local time as a finSum of step indicators along w ∈ allPaths n. -/
theorem locTime_eq_finSum (w : List Bool) (j : Int) :
    (locTime w j : Rat) = finSum (w.length + 1) (fun k => if endPos (w.drop (w.length - k)) = j then (1 : Rat) else 0) := by
  induction w with
  | nil =>
    simp only [locTime, visitPos, List.filter, List.length, finSum, Nat.sub_zero, List.drop, endPos]
    by_cases hj : (0 : Int) = j
    · subst hj; simp; grind
    · simp [hj]; grind
  | cons b w ih =>
    simp only [locTime, visitPos, List.filter, List.length]
    rw [finSum_succ (w.length + 1)]
    have hdrop0 : (b :: w).drop (w.length + 1 - (w.length + 1)) = b :: w := by
      rw [Nat.sub_self]; rfl
    simp only [hdrop0]
    have hrest : finSum (w.length + 1) (fun k => if endPos ((b :: w).drop (w.length + 1 - k)) = j then (1 : Rat) else 0) =
                 finSum (w.length + 1) (fun k => if endPos (w.drop (w.length - k)) = j then (1 : Rat) else 0) := by
      apply finSum_congr; intro k hk
      have hsub : w.length + 1 - k = (w.length - k) + 1 := by omega
      rw [hsub]; rfl
    rw [hrest, ← ih]
    simp only [locTime]
    by_cases h : endPos (b :: w) = j
    · simp only [h, decide_true, List.length, ite_true]; grind
    · simp only [h, decide_false, ite_false]; grind

private theorem finSum_u_conv3 (M : Nat) (d : Nat → Rat) :
    finSum (M + 1) (fun a => finSum (M + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0)) =
    finSum (M + 1) d := by
  have hgroup : finSum (M + 1) (fun a => finSum (M + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0)) =
                finSum (M + 1) (fun s => d s * finSum (M - s + 1) (fun a => u_ssrw a * u_ssrw (M - s - a))) := by
    have hA : finSum (M + 1) (fun a => finSum (M + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0)) =
              finSum (M + 1) (fun a => finSum (M + 1) (fun s => if a + s ≤ M then d s * (u_ssrw a * u_ssrw (M - s - a)) else 0)) := by
      apply finSum_congr; intro a ha
      have hL : finSum (M - a + 1) (fun s => d s * (u_ssrw a * u_ssrw (M - s - a))) =
                finSum (M + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0) := by
        have hp : ∀ t, a ≤ t →
            finSum (t - a + 1) (fun s => d s * (u_ssrw a * u_ssrw (M - s - a))) =
            finSum (t + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0) := by
          intro t ht
          induction t with
          | zero =>
            have ha0 : a = 0 := by omega
            rw [ha0]; simp only [Nat.sub_zero, finSum]; grind
          | succ t iht =>
            by_cases hle : a ≤ t
            · have hs : t + 1 - a + 1 = (t - a + 1) + 1 := by omega
              rw [hs, finSum_succ, iht hle]
              have hr : finSum (t + 1 + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0) =
                        finSum (t + 1) (fun b => if a ≤ b then u_ssrw a * d (b - a) * u_ssrw (M - b) else 0) +
                        (if a ≤ t + 1 then u_ssrw a * d (t + 1 - a) * u_ssrw (M - (t + 1)) else 0) := finSum_succ _ _
              rw [hr]
              have hge : a ≤ t + 1 := by omega
              have hsub1 : t + 1 - a = t - a + 1 := by omega
              have hsub2 : M - (t - a + 1) - a = M - (t + 1) := by omega
              simp only [hge, ite_true, hsub1, hsub2]; grind
            · have haeq : a = t + 1 := by omega
              rw [haeq, Nat.sub_self, finSum_succ, finSum_zero, finSum_succ]
              have hz : finSum (t + 1) (fun b => if t + 1 ≤ b then u_ssrw (t + 1) * d (b - (t + 1)) * u_ssrw (M - b) else 0) = 0 :=
                finSum_eq_zero (fun b hb => by
                  have hgt : ¬(t + 1 ≤ b) := by omega
                  simp only [hgt, ite_false])
              rw [hz]; simp only [Nat.le_refl, ite_true, Nat.sub_self, Nat.sub_zero]; grind
        exact hp M (by omega)
      have hR : finSum (M - a + 1) (fun s => d s * (u_ssrw a * u_ssrw (M - s - a))) =
                finSum (M + 1) (fun s => if a + s ≤ M then d s * (u_ssrw a * u_ssrw (M - s - a)) else 0) := by
        have hp : ∀ t, M - a ≤ t →
            finSum (M - a + 1) (fun s => d s * (u_ssrw a * u_ssrw (M - s - a))) =
            finSum (t + 1) (fun s => if a + s ≤ M then d s * (u_ssrw a * u_ssrw (M - s - a)) else 0) := by
          intro t ht
          induction t with
          | zero =>
            have h0 : M - a = 0 := by omega
            rw [h0]; simp only [finSum]
            have hle0 : a + 0 ≤ M := by omega
            simp only [hle0, ite_true]
          | succ t iht =>
            by_cases hle : M - a ≤ t
            · rw [finSum_succ (t + 1), ← iht hle]
              have hgt : ¬(a + (t + 1) ≤ M) := by omega
              simp only [hgt, ite_false]; grind
            · have heq : M - a = t + 1 := by omega
              rw [heq]
              apply finSum_congr; intro s hs
              have : a + s ≤ M := by omega
              simp [this]
        exact hp M (by omega)
      rw [← hL, hR]
    rw [hA, finSum_swap]
    apply finSum_congr; intro s hs
    rw [← finSum_mul_left]
    have hp : ∀ t, M - s ≤ t →
        finSum (t + 1) (fun a => if a + s ≤ M then d s * (u_ssrw a * u_ssrw (M - s - a)) else 0) =
        finSum (M - s + 1) (fun a => d s * (u_ssrw a * u_ssrw (M - s - a))) := by
      intro t ht
      induction t with
      | zero =>
        have h0 : M - s = 0 := by omega
        rw [h0]; simp only [finSum]
        have hle0 : 0 + s ≤ M := by omega
        simp only [hle0, ite_true]
      | succ t iht =>
        by_cases hle : M - s ≤ t
        · rw [finSum_succ (t + 1), iht hle]
          have hgt : ¬((t + 1) + s ≤ M) := by omega
          simp only [hgt, ite_false]; grind
        · have heq : M - s = t + 1 := by omega
          rw [heq]
          apply finSum_congr; intro a ha
          have : a + s ≤ M := by omega
          simp [this]
    exact hp M (by omega)
  rw [hgroup]
  apply finSum_congr; intro s _
  have hu := u_conv_sq (M - s)
  simp only [fpsMul] at hu
  rw [hu]; grind

private theorem finSum_u_conv3_left (M : Nat) (d : Nat → Rat) :
    finSum (M + 1) (fun a => finSum (M + 1) (fun b => if a ≤ b then d a * u_ssrw (b - a) * u_ssrw (M - b) else 0)) =
    finSum (M + 1) d := by
  apply finSum_congr; intro a ha
  have hinner : finSum (M + 1) (fun b => if a ≤ b then d a * u_ssrw (b - a) * u_ssrw (M - b) else 0) =
                d a * finSum (M - a + 1) (fun s => u_ssrw s * u_ssrw (M - a - s)) := by
    rw [← finSum_mul_left]
    have hp : ∀ t, a ≤ t →
        finSum (t + 1) (fun b => if a ≤ b then d a * u_ssrw (b - a) * u_ssrw (M - b) else 0) =
        finSum (t - a + 1) (fun s => d a * (u_ssrw s * u_ssrw (M - a - s))) := by
      intro t ht
      induction t with
      | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]; simp only [Nat.sub_zero, finSum]; grind
      | succ t iht =>
        by_cases hle : a ≤ t
        · have hs : t + 1 - a + 1 = (t - a + 1) + 1 := by omega
          rw [finSum_succ (t + 1), iht hle, hs]
          have hr : finSum ((t - a + 1) + 1) (fun s => d a * (u_ssrw s * u_ssrw (M - a - s))) =
                    finSum (t - a + 1) (fun s => d a * (u_ssrw s * u_ssrw (M - a - s))) +
                    d a * (u_ssrw (t - a + 1) * u_ssrw (M - a - (t - a + 1))) := finSum_succ _ _
          rw [hr]
          have hge : a ≤ t + 1 := by omega
          have hsub1 : t + 1 - a = t - a + 1 := by omega
          have hsub2 : M - a - (t - a + 1) = M - (t + 1) := by omega
          simp only [hge, ite_true, hsub1, hsub2]; grind only
        · have haeq : a = t + 1 := by omega
          rw [haeq, Nat.sub_self, finSum_succ (t + 1)]
          have hr : finSum (0 + 1) (fun s => d (t + 1) * (u_ssrw s * u_ssrw (M - (t + 1) - s))) =
                    finSum 0 (fun s => d (t + 1) * (u_ssrw s * u_ssrw (M - (t + 1) - s))) +
                    d (t + 1) * (u_ssrw 0 * u_ssrw (M - (t + 1) - 0)) := finSum_succ _ _
          rw [hr, finSum_zero]
          have hz : finSum (t + 1) (fun b => if t + 1 ≤ b then d (t + 1) * u_ssrw (b - (t + 1)) * u_ssrw (M - b) else 0) = 0 :=
            finSum_eq_zero (fun b hb => by
              have hgt : ¬(t + 1 ≤ b) := by omega
              simp only [hgt, ite_false])
          rw [hz]; simp only [Nat.le_refl, ite_true, Nat.sub_self, Nat.sub_zero]; grind only
    exact hp M (by omega)
  rw [hinner]
  have hu := u_conv_sq (M - a)
  simp only [fpsMul] at hu
  rw [hu]; grind

private theorem finSum_u_conv3_right (M : Nat) (d : Nat → Rat) :
    finSum (M + 1) (fun a => finSum (M + 1) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * d (M - b) else 0)) =
    finSum (M + 1) d := by
  rw [finSum_swap]
  have h1 : finSum (M + 1) (fun b => finSum (M + 1) (fun a => if a ≤ b then u_ssrw a * u_ssrw (b - a) * d (M - b) else 0)) =
            finSum (M + 1) (fun b => d (M - b)) := by
    apply finSum_congr; intro b hb
    have hpad : finSum (M + 1) (fun a => if a ≤ b then u_ssrw a * u_ssrw (b - a) * d (M - b) else 0) =
                finSum (b + 1) (fun a => u_ssrw a * u_ssrw (b - a)) * d (M - b) := by
      rw [← finSum_mul_right]
      have hp : ∀ t, b ≤ t →
          finSum (t + 1) (fun a => if a ≤ b then u_ssrw a * u_ssrw (b - a) * d (M - b) else 0) =
          finSum (b + 1) (fun a => u_ssrw a * u_ssrw (b - a) * d (M - b)) := by
        intro t ht
        induction t with
        | zero =>
          have hb0 : b = 0 := by omega
          rw [hb0]; simp [finSum]
        | succ t iht =>
          by_cases hle : b ≤ t
          · rw [finSum_succ (t + 1), iht hle]
            have hgt : ¬(t + 1 ≤ b) := by omega
            simp only [hgt, ite_false]; grind
          · have hbeq : b = t + 1 := by omega
            rw [hbeq]
            apply finSum_congr; intro a ha
            have : a ≤ t + 1 := by omega
            simp [this]
      exact hp M (by omega)
    rw [hpad]
    have hu := u_conv_sq b
    simp only [fpsMul] at hu
    rw [hu]; grind
  rw [h1]
  have hrev : ∀ k (g : Nat → Rat), finSum (k + 1) (fun b => g (k - b)) = finSum (k + 1) g := by
    intro k
    induction k with
    | zero => intro g; simp [finSum]
    | succ k ihk =>
      intro g
      rw [finSum_succ_shift (k + 1), finSum_succ (k + 1)]
      have h0 : k + 1 - 0 = k + 1 := by omega
      rw [h0]
      have hc : finSum (k + 1) (fun i => g (k + 1 - (i + 1))) = finSum (k + 1) (fun i => g (k - i)) := by
        apply finSum_congr; intro i _
        have hsub : k + 1 - (i + 1) = k - i := by omega
        rw [hsub]
      rw [hc, ihk g]; grind
  exact hrev M d

private theorem finSum_split_eo (M : Nat) (g : Nat → Rat) :
    finSum (2 * M + 1) g = finSum (M + 1) (fun a => g (2 * a)) + finSum M (fun a => g (2 * a + 1)) := by
  induction M with
  | zero => simp only [Nat.mul_zero, finSum]; grind
  | succ M ihM =>
    have h1 : 2 * (M + 1) + 1 = (2 * M + 1) + 2 := by omega
    rw [h1, finSum_succ, finSum_succ, ihM]
    have h2 : finSum (M + 1 + 1) (fun a => g (2 * a)) = finSum (M + 1) (fun a => g (2 * a)) + g (2 * (M + 1)) :=
      finSum_succ _ _
    have h3 : finSum (M + 1) (fun a => g (2 * a + 1)) = finSum M (fun a => g (2 * a + 1)) + g (2 * M + 1) :=
      finSum_succ _ _
    rw [h2, h3]
    have h4 : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [h4]; grind

private theorem finSum_odd_split (M : Nat) (g : Nat → Rat) (hodd : ∀ m, m < M → g (2 * m + 1) = 0) :
    finSum (2 * M + 1) g = finSum (M + 1) (fun m => g (2 * m)) := by
  rw [finSum_split_eo, finSum_eq_zero hodd]; grind

private theorem finSum_sub (M : Nat) (f g : Nat → Rat) :
    finSum M f - finSum M g = finSum M (fun i => f i - g i) := by
  induction M with
  | zero => simp only [finSum]; grind only
  | succ M ihM => rw [finSum_succ, finSum_succ, finSum_succ, ← ihM]; grind only

private def K2_term (j : Int) (r a b : Nat) : Rat :=
  P_ssrw a j * P_ssrw (b - a) 0 * P_ssrw (2 * r - b) j -
  P_ssrw a j * P_ssrw (b - a) j * P_ssrw (2 * r - b) 0 -
  P_ssrw a 0 * P_ssrw (b - a) j * P_ssrw (2 * r - b) j +
  P_ssrw a 0 * P_ssrw (b - a) 0 * P_ssrw (2 * r - b) 0

private theorem P_ssrw_natAbs (j : Int) (n : Nat) : P_ssrw n j = P_ssrw n (j.natAbs : Int) := by
  cases h : j with
  | ofNat m => rfl
  | negSucc m =>
    have hneg : (Int.negSucc m) = -((Int.negSucc m).natAbs : Int) := by omega
    conv => lhs; rw [hneg]
    exact P_ssrw_symm n _

private theorem locTime_diff_sq_le_double_sum (j : Int) (r : Nat) :
    (1 / rpow 2 (2 * r)) *
    listSum ((allPaths (2 * r)).map (fun w =>
      if endPos w = 0 then ((locTime w j : Rat) - (locTime w 0 : Rat)) * ((locTime w j : Rat) - (locTime w 0 : Rat))
      else 0)) ≤
    2 * finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if k ≤ t then K2_term j r k t else 0)) := by
  have hexp :
      (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w =>
        if endPos w = 0 then ((locTime w j : Rat) - (locTime w 0 : Rat)) * ((locTime w j : Rat) - (locTime w 0 : Rat))
        else 0)) =
      finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if k ≤ t then K2_term j r k t else K2_term j r t k)) := by
    have hpt : ∀ w ∈ allPaths (2 * r),
        (if endPos w = 0 then ((locTime w j : Rat) - (locTime w 0 : Rat)) * ((locTime w j : Rat) - (locTime w 0 : Rat)) else 0) =
        finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t =>
          (if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = j ∧ endPos (w.drop (2 * r - t)) = j then (1 : Rat) else 0) -
          (if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = j ∧ endPos (w.drop (2 * r - t)) = 0 then (1 : Rat) else 0) -
          (if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = 0 ∧ endPos (w.drop (2 * r - t)) = j then (1 : Rat) else 0) +
          (if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = 0 ∧ endPos (w.drop (2 * r - t)) = 0 then (1 : Rat) else 0))) := by
      intro w hw
      have hlen := allPaths_length (2 * r) w hw
      rw [locTime_eq_finSum w j, locTime_eq_finSum w 0, hlen, finSum_sub]
      by_cases he : endPos w = 0
      · simp only [he, ite_true, true_and]
        rw [← finSum_mul_right]
        apply finSum_congr; intro k _
        rw [← finSum_mul_left]
        apply finSum_congr; intro t _
        have himul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
            (if P then (1 : Rat) else 0) * (if Q then (1 : Rat) else 0) = if P ∧ Q then 1 else 0 := by
          intro P Q _ _
          by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, and_self, and_false, false_and, ite_true, ite_false] <;> grind only
        have hdist : ∀ (a b c d : Rat), (a - b) * (c - d) = a * c - a * d - b * c + b * d := fun _ _ _ _ => by grind only
        rw [hdist, himul, himul, himul, himul]
      · simp only [he, ite_false, false_and]
        symm
        apply finSum_eq_zero; intro k _
        apply finSum_eq_zero; intro t _
        grind only
    rw [listSum_congr _ _ _ hpt, listSum_finSum_swap, ← finSum_mul_left]
    apply finSum_congr; intro k hk
    rw [listSum_finSum_swap, ← finSum_mul_left]
    apply finSum_congr; intro t ht
    have h4 : ∀ (x y : Int),
        (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w =>
          if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = x ∧ endPos (w.drop (2 * r - t)) = y then (1 : Rat) else 0)) =
        if k ≤ t then P_ssrw k x * P_ssrw (t - k) (y - x) * P_ssrw (2 * r - t) (-y)
        else P_ssrw t y * P_ssrw (k - t) (x - y) * P_ssrw (2 * r - k) (-x) := by
      intro x y
      by_cases hkt : k ≤ t
      · simp only [hkt, ite_true]
        exact allPaths_two_point (2 * r) k t hkt (by omega) x y
      · simp only [hkt, ite_false]
        have htk : t ≤ k := by omega
        have hc : listSum ((allPaths (2 * r)).map (fun w =>
            if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = x ∧ endPos (w.drop (2 * r - t)) = y then (1 : Rat) else 0)) =
            listSum ((allPaths (2 * r)).map (fun w =>
            if endPos w = 0 ∧ endPos (w.drop (2 * r - t)) = y ∧ endPos (w.drop (2 * r - k)) = x then (1 : Rat) else 0)) := by
          apply listSum_congr; intro w _
          by_cases h1 : endPos w = 0 <;> by_cases h2 : endPos (w.drop (2 * r - k)) = x <;>
          by_cases h3 : endPos (w.drop (2 * r - t)) = y <;> simp [h1, h2, h3]
        rw [hc]
        exact allPaths_two_point (2 * r) t k htk (by omega) y x
    have hlin : ∀ (f1 f2 f3 f4 : List Bool → Rat),
        listSum ((allPaths (2 * r)).map (fun w => f1 w - f2 w - f3 w + f4 w)) =
        listSum ((allPaths (2 * r)).map f1) - listSum ((allPaths (2 * r)).map f2) -
        listSum ((allPaths (2 * r)).map f3) + listSum ((allPaths (2 * r)).map f4) := by
      intro f1 f2 f3 f4
      have hsubL : ∀ (a b : List Bool → Rat),
          listSum ((allPaths (2 * r)).map (fun w => a w - b w)) =
          listSum ((allPaths (2 * r)).map a) - listSum ((allPaths (2 * r)).map b) := by
        intro a b
        have h := listSum_add (allPaths (2 * r)) (fun w => a w - b w) b
        have hc : listSum ((allPaths (2 * r)).map (fun w => a w - b w + b w)) =
                  listSum ((allPaths (2 * r)).map a) := listSum_congr _ _ _ (fun w _ => by grind only)
        grind only
      rw [listSum_add, hsubL, hsubL]
    rw [hlin]
    have hmul_dist : (1 / rpow 2 (2 * r)) *
        (listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = j ∧ endPos (w.drop (2 * r - t)) = j then (1 : Rat) else 0)) -
         listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = j ∧ endPos (w.drop (2 * r - t)) = 0 then (1 : Rat) else 0)) -
         listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = 0 ∧ endPos (w.drop (2 * r - t)) = j then (1 : Rat) else 0)) +
         listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = 0 ∧ endPos (w.drop (2 * r - t)) = 0 then (1 : Rat) else 0))) =
        (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = j ∧ endPos (w.drop (2 * r - t)) = j then (1 : Rat) else 0)) -
        (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = j ∧ endPos (w.drop (2 * r - t)) = 0 then (1 : Rat) else 0)) -
        (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = 0 ∧ endPos (w.drop (2 * r - t)) = j then (1 : Rat) else 0)) +
        (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ endPos (w.drop (2 * r - k)) = 0 ∧ endPos (w.drop (2 * r - t)) = 0 then (1 : Rat) else 0)) := by
      grind only
    rw [hmul_dist, h4 j j, h4 j 0, h4 0 j, h4 0 0]
    by_cases hkt : k ≤ t
    · simp only [hkt, ite_true, K2_term]
      have hjj : j - j = 0 := by omega
      have h0j : (0 : Int) - j = -j := by omega
      have hj0 : j - 0 = j := by omega
      have h00 : (0 : Int) - 0 = 0 := by omega
      have hn0 : -(0 : Int) = 0 := by omega
      rw [hjj, h0j, hj0, h00, hn0, P_ssrw_symm _ j, P_ssrw_symm _ j]
    · simp only [hkt, ite_false, K2_term]
      have hjj : j - j = 0 := by omega
      have h0j : (0 : Int) - j = -j := by omega
      have hj0 : j - 0 = j := by omega
      have h00 : (0 : Int) - 0 = 0 := by omega
      have hn0 : -(0 : Int) = 0 := by omega
      rw [hjj, h0j, hj0, h00, hn0, P_ssrw_symm _ j, P_ssrw_symm _ j]
      grind only
  rw [hexp]
  have hdiag_nn : ∀ k, k ≤ 2 * r → 0 ≤ K2_term j r k k := by
    intro k _
    simp only [K2_term, Nat.sub_self, P_ssrw, ite_true]
    have hnn1 := P_ssrw_nonneg k j
    have hnn2 := P_ssrw_nonneg (2 * r - k) j
    have hnn3 := P_ssrw_nonneg k 0
    have hnn4 := P_ssrw_nonneg (2 * r - k) 0
    by_cases hj0 : j = 0
    · subst hj0; simp only [ite_true]; grind only
    · simp only [hj0, ite_false]
      have ha := rat_mul_nonneg hnn1 hnn2
      have hb := rat_mul_nonneg hnn3 hnn4
      grind only
  have hsplit : finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if k ≤ t then K2_term j r k t else K2_term j r t k)) =
                finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if k ≤ t then K2_term j r k t else 0)) +
                finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if t < k then K2_term j r t k else 0)) := by
    rw [← finSum_add]
    apply finSum_congr; intro k _
    rw [← finSum_add]
    apply finSum_congr; intro t _
    by_cases hkt : k ≤ t
    · have hnot : ¬(t < k) := by omega
      simp only [hkt, hnot, ite_true, ite_false]; grind only
    · have hlt : t < k := by omega
      simp only [hkt, hlt, ite_true, ite_false]; grind only
  rw [hsplit, finSum_swap (2 * r + 1) (2 * r + 1) (fun k t => if t < k then K2_term j r t k else 0)]
  have hle : finSum (2 * r + 1) (fun t => finSum (2 * r + 1) (fun k => if t < k then K2_term j r t k else 0)) ≤
             finSum (2 * r + 1) (fun t => finSum (2 * r + 1) (fun k => if t ≤ k then K2_term j r t k else 0)) := by
    apply finSum_le; intro t ht
    apply finSum_le; intro k hk
    by_cases hlt : t < k
    · have hle' : t ≤ k := by omega
      simp only [hlt, hle', ite_true]; exact Rat.le_refl
    · by_cases heq : t = k
      · subst heq
        simp only [Nat.lt_irrefl, Nat.le_refl, ite_false, ite_true]
        exact hdiag_nn t (by omega)
      · have hnot : ¬(t ≤ k) := by omega
        simp only [hlt, hnot, ite_false]; exact Rat.le_refl
  grind only

private theorem locTime_diff_even_bound (j : Int) (r d : Nat) (hjd : j.natAbs = 2 * d) :
    finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if k ≤ t then K2_term j r k t else 0)) ≤
    6 * ((j.natAbs : Rat) + 1) := by
  have hK2_odd : ∀ k t, t ≤ 2 * r → (k % 2 = 1 ∨ t % 2 = 1) → K2_term j r k t = 0 := by
    intro k t htr hkt
    simp only [K2_term]
    rw [P_ssrw_natAbs j k, P_ssrw_natAbs j (t - k), P_ssrw_natAbs j (2 * r - t), hjd]
    rcases hkt with hk | ht
    · rw [P_ssrw_parity k ((2 * d : Nat) : Int) (by omega), P_ssrw_parity k 0 (by omega)]; grind only
    · rw [P_ssrw_parity (2 * r - t) ((2 * d : Nat) : Int) (by omega), P_ssrw_parity (2 * r - t) 0 (by omega)]; grind only
  rw [finSum_odd_split r _ (fun m _ => finSum_eq_zero (fun t ht => by
    split
    · exact hK2_odd (2 * m + 1) t (by omega) (Or.inl (by omega))
    · rfl))]
  have hinner_even : finSum (r + 1) (fun a => finSum (2 * r + 1) (fun t => if 2 * a ≤ t then K2_term j r (2 * a) t else 0)) =
                     finSum (r + 1) (fun a => finSum (r + 1) (fun b => if a ≤ b then K2_term j r (2 * a) (2 * b) else 0)) := by
    apply finSum_congr; intro a _
    rw [finSum_odd_split r _ (fun m hm => by
      split
      · exact hK2_odd (2 * a) (2 * m + 1) (by omega) (Or.inr (by omega))
      · rfl)]
    apply finSum_congr; intro b _
    by_cases hab : a ≤ b
    · have h2 : 2 * a ≤ 2 * b := by omega
      simp [hab, h2]
    · have h2 : ¬(2 * a ≤ 2 * b) := by omega
      simp [hab, h2]
  rw [hinner_even]
  let dd (m : Nat) : Rat := u_ssrw m - P_ssrw (2 * m) ((2 * d : Nat) : Int)
  have hdd_nn : ∀ m, 0 ≤ dd m := fun m => by
    simp only [dd]; have := P_ssrw_even_le_u m d; grind only
  have hdd_le_u : ∀ m, dd m ≤ u_ssrw m := fun m => by
    simp only [dd]; have := P_ssrw_nonneg (2 * m) ((2 * d : Nat) : Int); grind only
  have hterm_le : ∀ a b, a ≤ b → b ≤ r →
      K2_term j r (2 * a) (2 * b) ≤ 2 * (u_ssrw a * dd (b - a) * u_ssrw (r - b)) + dd a * u_ssrw (b - a) * u_ssrw (r - b) := by
    intro a b hab hbr
    simp only [K2_term]
    have h1 : 2 * b - 2 * a = 2 * (b - a) := by omega
    have h2 : 2 * r - 2 * b = 2 * (r - b) := by omega
    rw [h1, h2, P_ssrw_natAbs j (2 * a), P_ssrw_natAbs j (2 * (b - a)), P_ssrw_natAbs j (2 * (r - b)), hjd,
        P_ssrw_even_zero, P_ssrw_even_zero, P_ssrw_even_zero]
    have hr_a : P_ssrw (2 * a) ((2 * d : Nat) : Int) = u_ssrw a - dd a := by simp only [dd]; grind only
    have hr_ba : P_ssrw (2 * (b - a)) ((2 * d : Nat) : Int) = u_ssrw (b - a) - dd (b - a) := by simp only [dd]; grind only
    have hr_rb : P_ssrw (2 * (r - b)) ((2 * d : Nat) : Int) = u_ssrw (r - b) - dd (r - b) := by simp only [dd]; grind only
    rw [hr_a, hr_ba, hr_rb]
    have ht1 : 0 ≤ u_ssrw a * dd (b - a) * dd (r - b) :=
      rat_mul_nonneg (rat_mul_nonneg (by have := u_ssrw_pos a; grind only) (hdd_nn _)) (hdd_nn _)
    have ht2 : 0 ≤ dd a * dd (b - a) * u_ssrw (r - b) :=
      rat_mul_nonneg (rat_mul_nonneg (hdd_nn _) (hdd_nn _)) (by have := u_ssrw_pos (r - b); grind only)
    have ht3 : dd a * u_ssrw (b - a) * dd (r - b) ≤ dd a * u_ssrw (b - a) * u_ssrw (r - b) :=
      rat_mul_le_mul_of_nonneg_left (rat_mul_nonneg (hdd_nn _) (by have := u_ssrw_pos (b - a); grind only)) (hdd_le_u _)
    grind only
  have hsum_bound :
      finSum (r + 1) (fun a => finSum (r + 1) (fun b => if a ≤ b then K2_term j r (2 * a) (2 * b) else 0)) ≤
      2 * finSum (r + 1) (fun a => finSum (r + 1) (fun b => if a ≤ b then u_ssrw a * dd (b - a) * u_ssrw (r - b) else 0)) +
      finSum (r + 1) (fun a => finSum (r + 1) (fun b => if a ≤ b then dd a * u_ssrw (b - a) * u_ssrw (r - b) else 0)) := by
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_le; intro a ha
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_le; intro b hb
    by_cases hab : a ≤ b
    · simp only [hab, ite_true]
      exact hterm_le a b hab (by omega)
    · simp only [hab, ite_false]; grind only
  rw [finSum_u_conv3 r dd, finSum_u_conv3_left r dd] at hsum_bound
  have hdd_sum := P_ssrw_even_diff_sum d r
  have hcast_j : ((2 * d : Nat) : Rat) = (j.natAbs : Rat) := by rw [← hjd]
  rw [hcast_j] at hdd_sum
  have hj_nn : (0 : Rat) ≤ (j.natAbs : Rat) := natCast_le (Nat.zero_le _)
  grind only

private def r_odd_fn (d m : Nat) : Rat := P_ssrw (2 * m + 1) ((2 * d + 1 : Nat) : Int)
private def dd_odd_fn (d m : Nat) : Rat := u_ssrw m - r_odd_fn d m

private theorem r_odd_eq (d m : Nat) :
    r_odd_fn d m = (1 : Rat) / 2 * P_ssrw (2 * m) ((2 * d : Nat) : Int) +
                   (1 : Rat) / 2 * P_ssrw (2 * m) ((2 * (d + 1) : Nat) : Int) := by
  simp only [r_odd_fn, P_ssrw]
  have h1 : ((2 * d + 1 : Nat) : Int) - 1 = ((2 * d : Nat) : Int) := by omega
  have h2 : ((2 * d + 1 : Nat) : Int) + 1 = ((2 * (d + 1) : Nat) : Int) := by omega
  rw [h1, h2]

private theorem dd_odd_nonneg (d m : Nat) : 0 ≤ dd_odd_fn d m := by
  simp only [dd_odd_fn, r_odd_eq]
  have h1 := P_ssrw_even_le_u m d
  have h2 := P_ssrw_even_le_u m (d + 1)
  grind only

private theorem dd_odd_sum_le (d M : Nat) :
    finSum (M + 1) (dd_odd_fn d) ≤ ((2 * d + 1 : Nat) : Rat) := by
  have hsplit : finSum (M + 1) (dd_odd_fn d) =
      (1 : Rat) / 2 * finSum (M + 1) (fun m => u_ssrw m - P_ssrw (2 * m) ((2 * d : Nat) : Int)) +
      (1 : Rat) / 2 * finSum (M + 1) (fun m => u_ssrw m - P_ssrw (2 * m) ((2 * (d + 1) : Nat) : Int)) := by
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro m _
    simp only [dd_odd_fn, r_odd_eq]; grind only
  rw [hsplit]
  have h1 := P_ssrw_even_diff_sum d M
  have h2 := P_ssrw_even_diff_sum (d + 1) M
  have hcast : ((2 * (d + 1) : Nat) : Rat) = ((2 * d : Nat) : Rat) + 2 := by
    have : 2 * (d + 1) = 2 * d + 2 := by omega
    have := congrArg (fun k : Nat => (k : Rat)) this; grind
  have hcast2 : ((2 * d + 1 : Nat) : Rat) = ((2 * d : Nat) : Rat) + 1 := by grind
  rw [hcast] at h2; rw [hcast2]; grind only

private theorem locTime_diff_odd_QA (j : Int) (r d : Nat) (hjd : j.natAbs = 2 * d + 1) :
    finSum (r + 1) (fun a => finSum (2 * r + 1) (fun t => if 2 * a ≤ t then K2_term j r (2 * a) t else 0)) ≤
    2 * ((2 * d + 1 : Nat) : Rat) + 1 := by
  have h1 : finSum (r + 1) (fun a => finSum (2 * r + 1) (fun t => if 2 * a ≤ t then K2_term j r (2 * a) t else 0)) =
            finSum (r + 1) (fun a => finSum (r + 1) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * u_ssrw (r - b) else 0)) -
            finSum (r + 1) (fun a => finSum r (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)) := by
    rw [finSum_sub]
    apply finSum_congr; intro a ha
    rw [finSum_split_eo r]
    have hE : finSum (r + 1) (fun b => if 2 * a ≤ 2 * b then K2_term j r (2 * a) (2 * b) else 0) =
              finSum (r + 1) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * u_ssrw (r - b) else 0) := by
      apply finSum_congr; intro b hb
      by_cases hab : a ≤ b
      · have h2 : 2 * a ≤ 2 * b := by omega
        simp only [hab, h2, ite_true, K2_term]
        have hs1 : 2 * b - 2 * a = 2 * (b - a) := by omega
        have hs2 : 2 * r - 2 * b = 2 * (r - b) := by omega
        rw [hs1, hs2, P_ssrw_natAbs j (2 * a), P_ssrw_natAbs j (2 * (b - a)), P_ssrw_natAbs j (2 * (r - b)), hjd,
            P_ssrw_parity (2 * a) ((2 * d + 1 : Nat) : Int) (by omega),
            P_ssrw_parity (2 * (b - a)) ((2 * d + 1 : Nat) : Int) (by omega),
            P_ssrw_parity (2 * (r - b)) ((2 * d + 1 : Nat) : Int) (by omega),
            P_ssrw_even_zero, P_ssrw_even_zero, P_ssrw_even_zero]; grind only
      · have h2 : ¬(2 * a ≤ 2 * b) := by omega
        simp [hab, h2]
    have hO : finSum r (fun b => if 2 * a ≤ 2 * b + 1 then K2_term j r (2 * a) (2 * b + 1) else 0) =
              -(finSum r (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)) := by
      have hneg : -(finSum r (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)) =
                  finSum r (fun b => -(if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)) := by
        have := finSum_mul_left r (-1) (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)
        have hc : finSum r (fun b => (-1) * (if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)) =
                  finSum r (fun b => -(if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r - 1 - b) else 0)) :=
          finSum_congr (fun b _ => by grind only)
        grind only
      rw [hneg]
      apply finSum_congr; intro b hb
      by_cases hab : a ≤ b
      · have h2 : 2 * a ≤ 2 * b + 1 := by omega
        simp only [hab, h2, ite_true, K2_term]
        have hs1 : 2 * b + 1 - 2 * a = 2 * (b - a) + 1 := by omega
        have hs2 : 2 * r - (2 * b + 1) = 2 * (r - 1 - b) + 1 := by omega
        rw [hs1, hs2, P_ssrw_natAbs j (2 * a), P_ssrw_natAbs j (2 * (b - a) + 1), P_ssrw_natAbs j (2 * (r - 1 - b) + 1), hjd,
            P_ssrw_parity (2 * a) ((2 * d + 1 : Nat) : Int) (by omega),
            P_ssrw_parity (2 * (b - a) + 1) 0 (by omega),
            P_ssrw_parity (2 * (r - 1 - b) + 1) 0 (by omega),
            P_ssrw_even_zero]
        simp only [r_odd_fn]; grind only
      · have h2 : ¬(2 * a ≤ 2 * b + 1) := by omega
        simp only [hab, h2, ite_false]; grind only
    rw [hE, hO]; grind only
  rw [h1]
  cases r with
  | zero =>
    simp only [finSum, Nat.sub_self, Nat.le_refl, ite_true, u_ssrw_zero]
    have hd_nn : (0 : Rat) ≤ ((2 * d + 1 : Nat) : Rat) := natCast_le (Nat.zero_le _)
    grind only
  | succ r' =>
    have hsplit_b :
        finSum (r' + 2) (fun a => finSum (r' + 2) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * u_ssrw (r' + 1 - b) else 0)) -
        finSum (r' + 2) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r' - b) else 0)) =
        1 + finSum (r' + 1) (fun a => finSum (r' + 1) (fun b =>
          if a ≤ b then u_ssrw a * (u_ssrw (b - a) * u_ssrw (r' + 1 - b) - r_odd_fn d (b - a) * r_odd_fn d (r' - b)) else 0)) := by
      have htop : finSum (r' + 2) (fun a => u_ssrw a * u_ssrw (r' + 1 - a) * u_ssrw 0) = 1 := by
        have hu := u_conv_sq (r' + 1); simp only [fpsMul] at hu
        have hc : finSum (r' + 2) (fun a => u_ssrw a * u_ssrw (r' + 1 - a) * u_ssrw 0) =
                  finSum (r' + 2) (fun a => u_ssrw a * u_ssrw (r' + 1 - a)) :=
          finSum_congr (fun a _ => by rw [u_ssrw_zero]; grind only)
        rw [hc, hu]
      have hlast_zero : finSum (r' + 1) (fun b => if r' + 1 ≤ b then u_ssrw (r' + 1) * r_odd_fn d (b - (r' + 1)) * r_odd_fn d (r' - b) else 0) = 0 :=
        finSum_eq_zero (fun b hb => by
          have hgt : ¬(r' + 1 ≤ b) := by omega
          simp only [hgt, ite_false])
      have hlast_zero2 : finSum (r' + 1) (fun b => if r' + 1 ≤ b then u_ssrw (r' + 1) * u_ssrw (b - (r' + 1)) * u_ssrw (r' + 1 - b) else 0) = 0 :=
        finSum_eq_zero (fun b hb => by
          have hgt : ¬(r' + 1 ≤ b) := by omega
          simp only [hgt, ite_false])
      have hA1 : finSum (r' + 2) (fun a => finSum (r' + 2) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * u_ssrw (r' + 1 - b) else 0)) =
                 finSum (r' + 2) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * u_ssrw (r' + 1 - b) else 0)) + 1 := by
        rw [← htop, ← finSum_add]
        apply finSum_congr; intro a ha
        rw [finSum_succ (r' + 1)]
        have hle : a ≤ r' + 1 := by omega
        simp only [hle, ite_true, Nat.sub_self]
      rw [hA1, finSum_succ (r' + 1), hlast_zero2]
      rw [finSum_succ (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r' - b) else 0)), hlast_zero]
      have hc : finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * u_ssrw (r' + 1 - b) else 0)) -
                finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * r_odd_fn d (b - a) * r_odd_fn d (r' - b) else 0)) =
                finSum (r' + 1) (fun a => finSum (r' + 1) (fun b =>
                  if a ≤ b then u_ssrw a * (u_ssrw (b - a) * u_ssrw (r' + 1 - b) - r_odd_fn d (b - a) * r_odd_fn d (r' - b)) else 0)) := by
        rw [finSum_sub]
        apply finSum_congr; intro a _
        rw [finSum_sub]
        apply finSum_congr; intro b _
        by_cases hab : a ≤ b <;> simp only [hab, ite_true, ite_false] <;> grind only
      grind only
    simp only [Nat.add_sub_cancel]
    rw [hsplit_b]
    have hle_sum :
        finSum (r' + 1) (fun a => finSum (r' + 1) (fun b =>
          if a ≤ b then u_ssrw a * (u_ssrw (b - a) * u_ssrw (r' + 1 - b) - r_odd_fn d (b - a) * r_odd_fn d (r' - b)) else 0)) ≤
        finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * dd_odd_fn d (b - a) * u_ssrw (r' - b) else 0)) +
        finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * u_ssrw (b - a) * dd_odd_fn d (r' - b) else 0)) := by
      rw [← finSum_add]
      apply finSum_le; intro a ha
      rw [← finSum_add]
      apply finSum_le; intro b hb
      by_cases hab : a ≤ b
      · simp only [hab, ite_true]
        have hu_ba_nn : 0 ≤ u_ssrw (b - a) := by have := u_ssrw_pos (b - a); grind only
        have hu_a_nn : 0 ≤ u_ssrw a := by have := u_ssrw_pos a; grind only
        have hu_step : u_ssrw (r' + 1 - b) ≤ u_ssrw (r' - b) := u_ssrw_antitone (by omega)
        have h1 := rat_mul_le_mul_of_nonneg_left hu_ba_nn hu_step
        have hr_le : r_odd_fn d (b - a) ≤ u_ssrw (b - a) := by have := dd_odd_nonneg d (b - a); simp only [dd_odd_fn] at this; grind only
        have h2 := rat_mul_le_mul_of_nonneg_right (dd_odd_nonneg d (r' - b)) hr_le
        have hdiff : u_ssrw (b - a) * u_ssrw (r' - b) - r_odd_fn d (b - a) * r_odd_fn d (r' - b) =
                     dd_odd_fn d (b - a) * u_ssrw (r' - b) + r_odd_fn d (b - a) * dd_odd_fn d (r' - b) := by
          simp only [dd_odd_fn]; grind only
        have h3 : u_ssrw (b - a) * u_ssrw (r' + 1 - b) - r_odd_fn d (b - a) * r_odd_fn d (r' - b) ≤
                  dd_odd_fn d (b - a) * u_ssrw (r' - b) + u_ssrw (b - a) * dd_odd_fn d (r' - b) := by grind only
        have h4 := rat_mul_le_mul_of_nonneg_left hu_a_nn h3
        grind only
      · simp only [hab, ite_false]; grind only
    rw [finSum_u_conv3 r' (dd_odd_fn d), finSum_u_conv3_right r' (dd_odd_fn d)] at hle_sum
    have hd_le := dd_odd_sum_le d r'
    grind only

private theorem locTime_diff_odd_QB (j : Int) (r d : Nat) (hjd : j.natAbs = 2 * d + 1) :
    finSum r (fun a => finSum (2 * r + 1) (fun t => if 2 * a + 1 ≤ t then K2_term j r (2 * a + 1) t else 0)) ≤
    ((2 * d + 1 : Nat) : Rat) + 2 := by
  cases r with
  | zero =>
    simp only [finSum]
    have hd_nn : (0 : Rat) ≤ ((2 * d + 1 : Nat) : Rat) := natCast_le (Nat.zero_le _)
    grind only
  | succ r' =>
    have h1 : finSum (r' + 1) (fun a => finSum (2 * (r' + 1) + 1) (fun t => if 2 * a + 1 ≤ t then K2_term j (r' + 1) (2 * a + 1) t else 0)) =
              finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * u_ssrw (b - a) * r_odd_fn d (r' - b) else 0)) -
              finSum (r' + 1) (fun a => finSum (r' + 2) (fun b => if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) := by
      rw [finSum_sub]
      apply finSum_congr; intro a ha
      rw [finSum_split_eo (r' + 1)]
      have hO : finSum (r' + 1) (fun b => if 2 * a + 1 ≤ 2 * b + 1 then K2_term j (r' + 1) (2 * a + 1) (2 * b + 1) else 0) =
                finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * u_ssrw (b - a) * r_odd_fn d (r' - b) else 0) := by
        apply finSum_congr; intro b hb
        by_cases hab : a ≤ b
        · have h2 : 2 * a + 1 ≤ 2 * b + 1 := by omega
          simp only [hab, h2, ite_true, K2_term]
          have hs1 : 2 * b + 1 - (2 * a + 1) = 2 * (b - a) := by omega
          have hs2 : 2 * (r' + 1) - (2 * b + 1) = 2 * (r' - b) + 1 := by omega
          rw [hs1, hs2, P_ssrw_natAbs j (2 * a + 1), P_ssrw_natAbs j (2 * (b - a)), P_ssrw_natAbs j (2 * (r' - b) + 1), hjd,
              P_ssrw_parity (2 * a + 1) 0 (by omega),
              P_ssrw_parity (2 * (b - a)) ((2 * d + 1 : Nat) : Int) (by omega),
              P_ssrw_parity (2 * (r' - b) + 1) 0 (by omega),
              P_ssrw_even_zero]
          simp only [r_odd_fn]; grind only
        · have h2 : ¬(2 * a + 1 ≤ 2 * b + 1) := by omega
          simp [hab, h2]
      have hE : finSum (r' + 2) (fun b => if 2 * a + 1 ≤ 2 * b then K2_term j (r' + 1) (2 * a + 1) (2 * b) else 0) =
                -(finSum (r' + 2) (fun b => if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) := by
        have hneg : -(finSum (r' + 2) (fun b => if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) =
                    finSum (r' + 2) (fun b => -(if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) := by
          have := finSum_mul_left (r' + 2) (-1) (fun b => if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)
          have hc : finSum (r' + 2) (fun b => (-1) * (if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) =
                    finSum (r' + 2) (fun b => -(if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) :=
            finSum_congr (fun b _ => by grind only)
          grind only
        rw [hneg]
        apply finSum_congr; intro b hb
        by_cases hab : a < b
        · have h2 : 2 * a + 1 ≤ 2 * b := by omega
          simp only [hab, h2, ite_true, K2_term]
          have hs1 : 2 * b - (2 * a + 1) = 2 * (b - 1 - a) + 1 := by omega
          have hs2 : 2 * (r' + 1) - 2 * b = 2 * (r' + 1 - b) := by omega
          rw [hs1, hs2, P_ssrw_natAbs j (2 * a + 1), P_ssrw_natAbs j (2 * (b - 1 - a) + 1), P_ssrw_natAbs j (2 * (r' + 1 - b)), hjd,
              P_ssrw_parity (2 * a + 1) 0 (by omega),
              P_ssrw_parity (2 * (b - 1 - a) + 1) 0 (by omega),
              P_ssrw_parity (2 * (r' + 1 - b)) ((2 * d + 1 : Nat) : Int) (by omega),
              P_ssrw_even_zero]
          simp only [r_odd_fn]; grind only
        · have h2 : ¬(2 * a + 1 ≤ 2 * b) := by omega
          simp only [hab, h2, ite_false]; grind only
      rw [hO, hE]; grind only
    rw [h1]
    have hshift_b : ∀ a,
        finSum (r' + 2) (fun b => if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0) =
        finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * r_odd_fn d (b - a) * u_ssrw (r' - b) else 0) := by
      intro a
      rw [finSum_succ_shift (r' + 1)]
      simp only [show ¬(a < 0) by omega, ite_false]
      have hc : finSum (r' + 1) (fun b => if a < b + 1 then r_odd_fn d a * r_odd_fn d (b + 1 - 1 - a) * u_ssrw (r' + 1 - (b + 1)) else 0) =
                finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * r_odd_fn d (b - a) * u_ssrw (r' - b) else 0) := by
        apply finSum_congr; intro b _
        have h1 : b + 1 - 1 - a = b - a := by omega
        have h2 : r' + 1 - (b + 1) = r' - b := by omega
        rw [h1, h2]
        by_cases hab : a ≤ b
        · have hlt : a < b + 1 := by omega
          simp [hab, hlt]
        · have hlt : ¬(a < b + 1) := by omega
          simp [hab, hlt]
      rw [hc]; grind only
    have h2 : finSum (r' + 1) (fun a => finSum (r' + 2) (fun b => if a < b then r_odd_fn d a * r_odd_fn d (b - 1 - a) * u_ssrw (r' + 1 - b) else 0)) =
              finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * r_odd_fn d (b - a) * u_ssrw (r' - b) else 0)) :=
      finSum_congr (fun a _ => hshift_b a)
    rw [h2, finSum_sub]
    have hle_sum :
        finSum (r' + 1) (fun a =>
          finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * u_ssrw (b - a) * r_odd_fn d (r' - b) else 0) -
          finSum (r' + 1) (fun b => if a ≤ b then r_odd_fn d a * r_odd_fn d (b - a) * u_ssrw (r' - b) else 0)) ≤
        finSum (r' + 1) (fun a => finSum (r' + 1) (fun b => if a ≤ b then u_ssrw a * dd_odd_fn d (b - a) * u_ssrw (r' - b) else 0)) := by
      apply finSum_le; intro a ha
      rw [finSum_sub]
      apply finSum_le; intro b hb
      by_cases hab : a ≤ b
      · simp only [hab, ite_true]
        have hra_nn : 0 ≤ r_odd_fn d a := P_ssrw_nonneg _ _
        have hra_le : r_odd_fn d a ≤ u_ssrw a := by have := dd_odd_nonneg d a; simp only [dd_odd_fn] at this; grind only
        have hrb_le : r_odd_fn d (r' - b) ≤ u_ssrw (r' - b) := by have := dd_odd_nonneg d (r' - b); simp only [dd_odd_fn] at this; grind only
        have hu_ba_nn : 0 ≤ u_ssrw (b - a) := by have := u_ssrw_pos (b - a); grind only
        have hu_rb_nn : 0 ≤ u_ssrw (r' - b) := by have := u_ssrw_pos (r' - b); grind only
        have h1 := rat_mul_le_mul_of_nonneg_left (rat_mul_nonneg hra_nn hu_ba_nn) hrb_le
        have hdiff : r_odd_fn d a * u_ssrw (b - a) * u_ssrw (r' - b) - r_odd_fn d a * r_odd_fn d (b - a) * u_ssrw (r' - b) =
                     r_odd_fn d a * (dd_odd_fn d (b - a) * u_ssrw (r' - b)) := by
          simp only [dd_odd_fn]; grind only
        have h2 := rat_mul_le_mul_of_nonneg_right (rat_mul_nonneg (dd_odd_nonneg d (b - a)) hu_rb_nn) hra_le
        grind only
      · simp only [hab, ite_false]; grind only
    rw [finSum_u_conv3 r' (dd_odd_fn d)] at hle_sum
    have hd_le := dd_odd_sum_le d r'
    grind only

/-- Exact second moment bound for local-time differences of 1D SSRW bridge:
    for ALL j : Int and ALL r : Nat,
    (1 / 2^(2r)) * sum_{w ∈ allPaths (2r), endPos w = 0} (L(w, j) - L(w, 0))^2 ≤ 12 * (|j| + 1). -/
theorem locTime_diff_second_moment (j : Int) (r : Nat) :
    (1 / rpow 2 (2 * r)) *
    listSum ((allPaths (2 * r)).map (fun w =>
      if endPos w = 0 then ((locTime w j : Rat) - (locTime w 0 : Rat)) * ((locTime w j : Rat) - (locTime w 0 : Rat))
      else 0)) ≤
    12 * ((j.natAbs : Rat) + 1) := by
  have hle := locTime_diff_sq_le_double_sum j r
  have hhalf : finSum (2 * r + 1) (fun k => finSum (2 * r + 1) (fun t => if k ≤ t then K2_term j r k t else 0)) ≤
               6 * ((j.natAbs : Rat) + 1) := by
    by_cases hpar : j.natAbs % 2 = 0
    · exact locTime_diff_even_bound j r (j.natAbs / 2) (by omega)
    · have hjd : j.natAbs = 2 * (j.natAbs / 2) + 1 := by omega
      rw [finSum_split_eo r]
      have hQA := locTime_diff_odd_QA j r (j.natAbs / 2) hjd
      have hQB := locTime_diff_odd_QB j r (j.natAbs / 2) hjd
      have hcast_j : ((2 * (j.natAbs / 2) + 1 : Nat) : Rat) = (j.natAbs : Rat) := by rw [← hjd]
      rw [hcast_j] at hQA hQB
      have hj_nn : (0 : Rat) ≤ (j.natAbs : Rat) := natCast_le (Nat.zero_le _)
      grind only
  have h2 := rat_mul_le_mul_of_nonneg_left (by grind only : (0 : Rat) ≤ 2) hhalf
  have h12 : 2 * (6 * ((j.natAbs : Rat) + 1)) = 12 * ((j.natAbs : Rat) + 1) := by grind only
  rw [h12] at h2
  exact Rat.le_trans hle h2

/-! ## Section 5C: General-Power Binomial Tail & Exterior-Excursion Skeleton Decomposition -/

/-- General p-th power polynomial decay on binomTail(ell, N):
    for (p + 1) * k ≤ ell ≤ N and N ≥ 1,
    binomTail ell N * rpow (1 + k^2 / (2 * N)) p ≤ u_ssrw N. -/
theorem binomTail_poly_decay_pow (p ell N k : Nat) (hpk : (p + 1) * k ≤ ell) (hle : ell ≤ N) (hN : 1 ≤ N) :
    binomTail ell N * rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) p ≤ u_ssrw N := by
  have hstep_k : ∀ j, k ≤ j → j < N →
      binomTail (j + 1) N ≤ binomTail j N * (1 - (k : Rat) / ((2 * N : Nat) : Rat)) := by
    intro j hkj hjN
    rw [binomTail_step j N hjN]
    apply rat_mul_le_mul_of_nonneg_left (binomTail_nonneg j N)
    have h2Nj : 0 < 2 * N - j := by omega
    have h2N : 0 < 2 * N := by omega
    have h1 : ((2 * (N - j) : Nat) : Rat) / ((2 * N - j : Nat) : Rat) =
              1 - (j : Rat) / ((2 * N - j : Nat) : Rat) := by
      have hnat : 2 * (N - j) + j = 2 * N - j := by omega
      have hR := congrArg (fun m : Nat => (m : Rat)) hnat
      have hne : ((2 * N - j : Nat) : Rat) ≠ 0 := natCast_ne_zero h2Nj
      grind only
    rw [h1]
    have h2 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ (j : Rat) / ((2 * N - j : Nat) : Rat) := by
      rw [rat_div_le_iff (natCast_pos h2N)]
      have hmul : (j : Rat) / ((2 * N - j : Nat) : Rat) * ((2 * N : Nat) : Rat) =
                  ((j : Rat) * ((2 * N : Nat) : Rat)) / ((2 * N - j : Nat) : Rat) := by grind only
      rw [hmul, rat_le_div_iff (natCast_pos h2Nj)]
      have hk_nn : (0 : Rat) ≤ (k : Rat) := natCast_le (Nat.zero_le _)
      have hj_nn : (0 : Rat) ≤ (j : Rat) := natCast_le (Nat.zero_le _)
      have h2Nj_nn : (0 : Rat) ≤ ((2 * N - j : Nat) : Rat) := natCast_le (Nat.zero_le _)
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right h2Nj_nn (natCast_le hkj))
        (rat_mul_le_mul_of_nonneg_left hj_nn (natCast_le (show 2 * N - j ≤ 2 * N by omega)))
    grind only
  have h1x : 0 ≤ 1 - (k : Rat) / ((2 * N : Nat) : Rat) := by
    have hle1 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ 1 := by
      rw [rat_div_le_iff (natCast_pos (by omega))]
      have hkn : k ≤ 2 * N := by
        have h1 : 1 * k ≤ (p + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      have := natCast_le hkn; grind only
    grind only
  have hpow_le : ∀ t, t ≤ p * k →
      binomTail (k + t) N ≤ binomTail k N * rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) t := by
    intro t ht
    induction t with
    | zero => simp only [Nat.add_zero, rpow]; grind only
    | succ t iht =>
      have hlt : k + t < N := by
        have h1 : k + t + 1 ≤ (p + 1) * k := by
          have : (p + 1) * k = p * k + k := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        omega
      have h1 := hstep_k (k + t) (by omega) hlt
      have h2 := rat_mul_le_mul_of_nonneg_right h1x (iht (by omega))
      have h3 := Rat.le_trans h1 h2
      have hadd : k + (t + 1) = (k + t) + 1 := by omega
      rw [hadd]; simp only [rpow]; grind only
  have hpk_eq : k + p * k = (p + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hanti : binomTail ell N ≤ binomTail ((p + 1) * k) N := by
    have hstep : ∀ d, (p + 1) * k + d ≤ N → binomTail ((p + 1) * k + d) N ≤ binomTail ((p + 1) * k) N := by
      intro d hd
      induction d with
      | zero => exact Rat.le_refl
      | succ d ihd =>
        have h1 := binomTail_antitone_step ((p + 1) * k + d) N (by omega)
        exact Rat.le_trans h1 (ihd (by omega))
    have heq : ell = (p + 1) * k + (ell - (p + 1) * k) := by omega
    rw [heq]; exact hstep (ell - (p + 1) * k) (by omega)
  have h4 := hpow_le (p * k) (Nat.le_refl _)
  rw [hpk_eq] at h4
  have hbk_le : binomTail k N ≤ u_ssrw N := binomTail_le_u k N (by
    have : 1 * k ≤ (p + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega)
  have hpow_nn : 0 ≤ rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (p * k) := rpow_nonneg h1x _
  have h5 := Rat.le_trans hanti (Rat.le_trans h4 (rat_mul_le_mul_of_nonneg_right hpow_nn hbk_le))
  -- Now rpow (1 - k/(2N)) (p*k) * rpow (1 + k^2/(2N)) p ≤ 1 since (1 - k/(2N))^k * (1 + k^2/(2N)) ≤ 1!
  have h2N_pos : (0 : Rat) < ((2 * N : Nat) : Rat) := natCast_pos (by omega)
  have hdiv_nn : ∀ (a : Rat), 0 ≤ a → 0 ≤ a / ((2 * N : Nat) : Rat) := by
    intro a ha
    have hi : (0 : Rat) < (((2 * N : Nat) : Rat))⁻¹ := rat_inv_pos h2N_pos
    have hi_nn : (0 : Rat) ≤ (((2 * N : Nat) : Rat))⁻¹ := by grind only
    have hmul := rat_mul_nonneg ha hi_nn
    have hdiv : a / ((2 * N : Nat) : Rat) = a * (((2 * N : Nat) : Rat))⁻¹ := by grind only
    rw [hdiv]; exact hmul
  have hx0 : (0 : Rat) ≤ (k : Rat) / ((2 * N : Nat) : Rat) := hdiv_nn _ (natCast_le (Nat.zero_le _))
  have hx1 : (k : Rat) / ((2 * N : Nat) : Rat) ≤ 1 := by
    rw [rat_div_le_iff h2N_pos]
    have hkn : k ≤ 2 * N := by
      have : 1 * k ≤ (p + 1) * k := Nat.mul_le_mul_right k (by omega)
      omega
    have := natCast_le hkn; grind only
  have hkk_nn : (0 : Rat) ≤ ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) := hdiv_nn _ (natCast_le (Nat.zero_le _))
  have h1kk_nn : (0 : Rat) ≤ 1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) := by grind only
  have hbern := rat_bernoulli_inv hx0 hx1 k
  have hkk : (k : Rat) * ((k : Rat) / ((2 * N : Nat) : Rat)) = ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) := by
    have hmul : ((k * k : Nat) : Rat) = (k : Rat) * (k : Rat) := by grind only
    rw [hmul]; grind only
  rw [hkk] at hbern
  have hpow_mul : ∀ m, rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (m * k) *
      rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) m ≤ 1 := by
    intro m
    induction m with
    | zero => simp only [Nat.zero_mul, rpow]; grind only
    | succ m ihm =>
      have hm1 : (m + 1) * k = m * k + k := by rw [Nat.add_mul, Nat.one_mul]
      have hadd : ∀ (x : Rat) (a b : Nat), rpow x (a + b) = rpow x a * rpow x b := by
        intro x a b
        induction b with
        | zero => simp [rpow]
        | succ b ihb =>
          have h1 : a + (b + 1) = (a + b) + 1 := by omega
          rw [h1]; simp only [rpow, ihb]; grind only
      rw [hm1, hadd]; simp only [rpow]
      have hnn1 : 0 ≤ rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (m * k) *
                      rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) m :=
        rat_mul_nonneg (rpow_nonneg h1x _) (rpow_nonneg h1kk_nn _)
      have hprod1 := rat_mul_le_mul_of_nonneg_left hnn1 hbern
      have hprod : (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (m * k) *
           rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) m) *
          (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
           (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat))) ≤ 1 := by grind only
      have hrearr :
          rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (m * k) * rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
          (rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) m *
           (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat))) =
          (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (m * k) *
           rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) m) *
          (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) k *
           (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat))) := by grind only
      rw [hrearr]; exact hprod
  have hfac_nn : 0 ≤ rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) p :=
    rpow_nonneg h1kk_nn _
  have h6 := rat_mul_le_mul_of_nonneg_right hfac_nn h5
  have hu_nn : 0 ≤ u_ssrw N := by have := u_ssrw_pos N; grind only
  have h7 := rat_mul_le_mul_of_nonneg_left hu_nn (hpow_mul p)
  have hrearr2 : u_ssrw N * rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (p * k) *
      rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) p =
      u_ssrw N * (rpow (1 - (k : Rat) / ((2 * N : Nat) : Rat)) (p * k) *
      rpow (1 + ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) p) := by grind only
  rw [hrearr2] at h6
  exact Rat.le_trans h6 (by grind only)

/-- Bounding interval [bMin K, bMax K] containing K.B ∪ {0}. -/
def listMinInt : List Int → Int
  | [] => 0
  | x :: xs => min x (listMinInt xs)

def listMaxInt : List Int → Int
  | [] => 0
  | x :: xs => max x (listMaxInt xs)

theorem listMinInt_le_zero : ∀ l : List Int, listMinInt l ≤ 0
  | [] => by simp [listMinInt]
  | x :: xs => by
    simp only [listMinInt]
    have ih := listMinInt_le_zero xs
    omega

theorem listMinInt_le_mem : ∀ (l : List Int) (x : Int), x ∈ l → listMinInt l ≤ x
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listMinInt]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ih := listMinInt_le_mem ys x hmem; omega

theorem zero_le_listMaxInt : ∀ l : List Int, 0 ≤ listMaxInt l
  | [] => by simp [listMaxInt]
  | x :: xs => by
    simp only [listMaxInt]
    have ih := zero_le_listMaxInt xs
    omega

theorem mem_le_listMaxInt : ∀ (l : List Int) (x : Int), x ∈ l → x ≤ listMaxInt l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [listMaxInt]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ih := mem_le_listMaxInt ys x hmem; omega

def bMin (K : KComb) : Int := listMinInt K.B
def bMax (K : KComb) : Int := listMaxInt K.B

theorem bMin_le_zero (K : KComb) : bMin K ≤ 0 := listMinInt_le_zero K.B
theorem zero_le_bMax (K : KComb) : 0 ≤ bMax K := zero_le_listMaxInt K.B

theorem KComb_p_outside (K : KComb) (y : Int) (hy : y < bMin K ∨ bMax K < y) : K.p y = 1 / 2 := by
  apply K.hp_out
  intro hmem
  have h1 := listMinInt_le_mem K.B y hmem
  have h2 := mem_le_listMaxInt K.B y hmem
  simp only [bMin, bMax] at hy
  omega

private theorem listSum_eq_zero {α : Type} (l : List α) (f : α → Rat) (hf : ∀ x ∈ l, f x = 0) :
    listSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, listSum, hf x (List.mem_cons_self ..), ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    grind only

/-- Non-negative Dyck predicate: all visited positions of w are ≥ 0. -/
def isDyck (w : List Bool) : Bool :=
  (visitPos w).all (fun x => decide (0 ≤ x))

/-- Negating all steps of a path negates its endpoint and all visited positions. -/
def flipPath (w : List Bool) : List Bool := w.map (!·)

theorem endPos_flipPath (w : List Bool) : endPos (flipPath w) = -endPos w := by
  induction w with
  | nil => simp [flipPath, endPos]
  | cons b w ih =>
    have h1 : flipPath (b :: w) = (!b) :: flipPath w := rfl
    rw [h1]
    cases b with
    | true =>
      simp only [Bool.not_true]
      have hL : endPos (false :: flipPath w) = endPos (flipPath w) + (-1) := rfl
      have hR : endPos (true :: w) = endPos w + 1 := rfl
      rw [hL, hR, ih]; omega
    | false =>
      simp only [Bool.not_false]
      have hL : endPos (true :: flipPath w) = endPos (flipPath w) + 1 := rfl
      have hR : endPos (false :: w) = endPos w + (-1) := rfl
      rw [hL, hR, ih]; omega

theorem visitPos_flipPath (w : List Bool) : visitPos (flipPath w) = (visitPos w).map (fun x => -x) := by
  induction w with
  | nil => simp [flipPath, visitPos]
  | cons b w ih =>
    have h1 : flipPath (b :: w) = (!b) :: flipPath w := rfl
    rw [h1]
    change endPos ((!b) :: flipPath w) :: visitPos (flipPath w) = (-endPos (b :: w)) :: (visitPos w).map (fun x => -x)
    rw [← h1, endPos_flipPath (b :: w), ih]

theorem locTime_flipPath_zero (w : List Bool) : locTime (flipPath w) 0 = locTime w 0 := by
  simp only [locTime, visitPos_flipPath]
  induction (visitPos w) with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.filter]
    by_cases hx : x = 0
    · subst hx; simp [ih]
    · have hnx : -x ≠ 0 := by omega
      simp [hx, hnx, ih]

theorem flipPath_involutive (w : List Bool) : flipPath (flipPath w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h1 : flipPath (flipPath (b :: w)) = (!(!b)) :: flipPath (flipPath w) := rfl
    rw [h1, ih]; cases b <;> rfl

theorem allPaths_flipPath_sum (n : Nat) (f : List Bool → Rat) :
    listSum ((allPaths n).map (fun w => f (flipPath w))) = listSum ((allPaths n).map f) := by
  induction n generalizing f with
  | zero => simp [allPaths, listSum, flipPath]
  | succ n ih =>
    simp only [allPaths, List.map_append, listSum_append, List.map_map]
    have h1 : listSum ((allPaths n).map (fun w => f (flipPath (true :: w)))) =
              listSum ((allPaths n).map (fun w => f (false :: w))) := by
      have hc := ih (fun w => f (false :: w))
      exact hc
    have h2 : listSum ((allPaths n).map (fun w => f (flipPath (false :: w)))) =
              listSum ((allPaths n).map (fun w => f (true :: w))) := by
      have hc := ih (fun w => f (true :: w))
      exact hc
    change listSum ((allPaths n).map (fun w => f (flipPath (true :: w)))) +
           listSum ((allPaths n).map (fun w => f (flipPath (false :: w)))) =
           listSum ((allPaths n).map (fun w => f (true :: w))) +
           listSum ((allPaths n).map (fun w => f (false :: w)))
    rw [h1, h2]; grind only

/-- A path of length ≥ 1 with endPos = 0 and locTime 0 = 2 never changes sign:
    either all visited positions are ≥ 0 (first step true, last step false) or all are ≤ 0. -/
private theorem visitPos_step_adj : ∀ (w : List Bool) (x : Int),
    x ∈ visitPos w → (∀ y ∈ visitPos w, y ≠ 0 → (0 < y ↔ 0 < x)) ∨ (∃ u v, u ∈ visitPos w ∧ v ∈ visitPos w ∧ u = 0 ∧ v = 0) := by
  intro w _ _; exact Or.inr ⟨0, 0, zero_mem_visitPos w, zero_mem_visitPos w, rfl, rfl⟩

/-- Any path w with endPos w = 0 and locTime w 0 = 2 has all intermediate positions strictly positive
    or strictly negative, determined by whether its last step is false (coming down from +1) or true (coming up from -1). -/
private theorem firstRet_tail_sign (w : List Bool) (h0 : endPos w = 0) (hloc : locTime w 0 = 2) :
    match w with
    | [] => False
    | false :: rest => (∀ x ∈ visitPos rest, x ≠ 0 → 0 < x) ∧ (∃ u, rest = u ++ [true] ∧ endPos u = 0 ∧ isDyck u = true)
    | true :: rest => (∀ x ∈ visitPos rest, x ≠ 0 → x < 0) := by
  -- Helper: adjacent elements of visitPos differ by ±1, so if a path never visits 0 except at start (0)
  -- and has final position ≥ 1, then all positions except the initial 0 are > 0!
  have hstay_pos : ∀ (v : List Bool), locTime v 0 = 1 → 0 < endPos v →
      (∀ x ∈ visitPos v, x ≠ 0 → 0 < x) ∧ (∃ u, v = u ++ [true] ∧ endPos u = endPos v - 1 ∧
        (∀ x ∈ visitPos u, 0 ≤ x)) := by
    intro v
    induction v with
    | nil => intro _ hpos; simp [endPos] at hpos
    | cons b v ihv =>
      intro hlocv hposv
      have hne0 : endPos (b :: v) ≠ 0 := by omega
      have hloc_sub : locTime v 0 = 1 := by
        simp only [locTime, visitPos, List.filter] at hlocv ⊢
        simp only [hne0, decide_false] at hlocv
        exact hlocv
      cases v with
      | nil =>
        cases b with
        | true =>
          refine ⟨fun x hx hx0 => ?_, [], rfl, by decide, fun x hx => by simp [visitPos] at hx; omega⟩
          have hvp : visitPos [true] = [1, 0] := rfl
          rw [hvp] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        | false => simp [endPos, stepDelta] at hposv
      | cons b2 v2 =>
        have hv_ne0 : endPos (b2 :: v2) ≠ 0 := by
          intro he0
          have h2 : 2 ≤ locTime (b2 :: v2) 0 := by
            simp only [locTime, visitPos, List.filter, he0, decide_true, List.length]
            have h0m := zero_mem_visitPos v2
            have hge1 : 1 ≤ ((visitPos v2).filter (fun x => decide (x = 0))).length := by
              have hmem : (0 : Int) ∈ (visitPos v2).filter (fun x => decide (x = 0)) :=
                List.mem_filter.mpr ⟨h0m, by simp⟩
              exact length_pos_of_ne_nil (fun h => by rw [h] at hmem; cases hmem)
            omega
          omega
        have hv_pos : 0 < endPos (b2 :: v2) := by
          have : endPos (b :: b2 :: v2) = endPos (b2 :: v2) + (if b then 1 else -1) := by cases b <;> rfl
          omega
        obtain ⟨hpos_rest, u, hu_eq, hu_end, hu_nn⟩ := ihv hloc_sub hv_pos
        refine ⟨fun x hx hx0 => ?_, b :: u, by rw [hu_eq]; rfl, ?_, ?_⟩
        · have hx_cases : x = endPos (b :: b2 :: v2) ∨ x ∈ visitPos (b2 :: v2) := List.mem_cons.mp hx
          rcases hx_cases with rfl | hx'
          · exact hposv
          · exact hpos_rest x hx' hx0
        · have : endPos (b :: u) = endPos u + (if b then 1 else -1) := by cases b <;> rfl
          have : endPos (b :: b2 :: v2) = endPos (b2 :: v2) + (if b then 1 else -1) := by cases b <;> rfl
          omega
        · intro x hx
          simp only [visitPos, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · have : endPos (b :: u) = endPos u + (if b then 1 else -1) := by cases b <;> rfl
            have : endPos (b :: b2 :: v2) = endPos (b2 :: v2) + (if b then 1 else -1) := by cases b <;> rfl
            omega
          · exact hu_nn x hx'
  cases w with
  | nil => simp [locTime, visitPos] at hloc
  | cons b rest =>
    have hloc_rest : locTime rest 0 = 1 := by
      simp only [locTime, visitPos, List.filter, h0, decide_true, List.length] at hloc
      exact Nat.succ.inj hloc
    cases b with
    | false =>
      have hrest_pos : endPos rest = 1 := by
        change endPos rest + (-1) = 0 at h0; omega
      obtain ⟨h1, u, hu_eq, hu_end, hu_nn⟩ := hstay_pos rest hloc_rest (by omega)
      refine ⟨h1, u, hu_eq, by omega, ?_⟩
      simp only [isDyck, List.all_eq_true]
      intro x hx; simp only [decide_eq_true_eq]; exact hu_nn x hx
    | true =>
      have hrest_neg : endPos rest = -1 := by
        change endPos rest + 1 = 0 at h0; omega
      have hflip_loc : locTime (flipPath rest) 0 = 1 := by rw [locTime_flipPath_zero]; exact hloc_rest
      have hflip_pos : 0 < endPos (flipPath rest) := by rw [endPos_flipPath]; omega
      obtain ⟨h1, _⟩ := hstay_pos (flipPath rest) hflip_loc hflip_pos
      intro x hx hx0
      have hmem : -x ∈ visitPos (flipPath rest) := by
        rw [visitPos_flipPath]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      have hpos := h1 (-x) hmem (by omega)
      omega

/-- Exact Dyck-bridge count: (1 / 2^(2j - 1)) * #{w ∈ allPaths (2j - 2) | endPos w = 0 ∧ isDyck w} = F_cat j. -/
theorem dyckCount_eq_F_cat (j : Nat) (hj : 1 ≤ j) :
    (1 / rpow 2 (2 * j - 1)) *
    listSum ((allPaths (2 * j - 2)).map (fun w => if endPos w = 0 ∧ isDyck w = true then (1 : Rat) else 0)) =
    F_cat j := by
  have hjne : j ≠ 0 := by omega
  have hF := firstRet_eq_F_cat j
  simp only [firstRet, hjne, ite_false, bridgeCount] at hF
  rw [← hF]
  -- Split allPaths (2*j) into (true :: rest) and (false :: rest), which have equal sums by flipPath!
  have h2j : 2 * j = (2 * j - 1) + 1 := by omega
  have hsplit : listSum ((allPaths (2 * j)).map (fun w => if endPos w = 0 ∧ locTime w 0 = 2 then (1 : Rat) else 0)) =
      2 * listSum ((allPaths (2 * j - 1)).map (fun rest =>
        if endPos (false :: rest) = 0 ∧ locTime (false :: rest) 0 = 2 then (1 : Rat) else 0)) := by
    have hA : listSum ((allPaths (2 * j)).map (fun w => if endPos w = 0 ∧ locTime w 0 = 2 then (1 : Rat) else 0)) =
              listSum ((allPaths (2 * j - 1)).map (fun rest => if endPos (true :: rest) = 0 ∧ locTime (true :: rest) 0 = 2 then (1 : Rat) else 0)) +
              listSum ((allPaths (2 * j - 1)).map (fun rest => if endPos (false :: rest) = 0 ∧ locTime (false :: rest) 0 = 2 then (1 : Rat) else 0)) := by
      conv => lhs; rw [h2j]
      simp only [allPaths, List.map_append, listSum_append, List.map_map]; rfl
    rw [hA]
    have hflip : listSum ((allPaths (2 * j - 1)).map (fun rest => if endPos (true :: rest) = 0 ∧ locTime (true :: rest) 0 = 2 then (1 : Rat) else 0)) =
                 listSum ((allPaths (2 * j - 1)).map (fun rest => if endPos (false :: rest) = 0 ∧ locTime (false :: rest) 0 = 2 then (1 : Rat) else 0)) := by
      rw [← allPaths_flipPath_sum (2 * j - 1) (fun rest => if endPos (false :: rest) = 0 ∧ locTime (false :: rest) 0 = 2 then (1 : Rat) else 0)]
      apply listSum_congr; intro rest _
      have he : endPos (false :: flipPath rest) = -endPos (true :: rest) := endPos_flipPath (true :: rest)
      have hl : locTime (false :: flipPath rest) 0 = locTime (true :: rest) 0 := locTime_flipPath_zero (true :: rest)
      rw [he, hl]
      by_cases h1 : endPos (true :: rest) = 0
      · have h2 : -endPos (true :: rest) = 0 := by omega
        simp [h1, h2]
      · have h2 : -endPos (true :: rest) ≠ 0 := by omega
        simp [h1, h2]
    rw [hflip]; grind only
  -- Now split allPaths (2*j - 1) = allPaths ((2*j - 2) + 1) into (u ++ [true]) and (u ++ [false])!
  have h2j1 : 2 * j - 1 = (2 * j - 2) + 1 := by omega
  have hbij : listSum ((allPaths (2 * j - 1)).map (fun rest =>
      if endPos (false :: rest) = 0 ∧ locTime (false :: rest) 0 = 2 then (1 : Rat) else 0)) =
      listSum ((allPaths (2 * j - 2)).map (fun u => if endPos u = 0 ∧ isDyck u = true then (1 : Rat) else 0)) := by
    have hA := allPaths_add (2 * j - 2) 1 (fun rest =>
      if endPos (false :: rest) = 0 ∧ locTime (false :: rest) 0 = 2 then (1 : Rat) else 0)
    rw [← h2j1] at hA; rw [hA]
    apply listSum_congr; intro u _
    -- allPaths 1 = [[true], [false]]
    have ha1 : allPaths 1 = [[true], [false]] := rfl
    rw [ha1]; simp only [List.map, listSum]
    -- u ++ [false] cannot satisfy endPos (false :: (u ++ [false])) = 0 ∧ locTime = 2 (its first step is -1, last step is -1!)
    have hfalse_zero : (if endPos (false :: (u ++ [false])) = 0 ∧ locTime (false :: (u ++ [false])) 0 = 2 then (1 : Rat) else 0) = 0 := by
      apply ite_eq_right; intro ⟨h0, hloc⟩
      obtain ⟨_, u', hu', _, _⟩ := firstRet_tail_sign (false :: (u ++ [false])) h0 hloc
      have hlast := congrArg List.getLast? hu'
      simp [List.getLast?_append] at hlast
    rw [hfalse_zero]
    -- u ++ [true] satisfies the condition iff endPos u = 0 ∧ isDyck u = true!
    have hiff : (endPos (false :: (u ++ [true])) = 0 ∧ locTime (false :: (u ++ [true])) 0 = 2) ↔
                (endPos u = 0 ∧ isDyck u = true) := by
      constructor
      · intro ⟨h0, hloc⟩
        obtain ⟨_, u', hu', hu0, hud⟩ := firstRet_tail_sign (false :: (u ++ [true])) h0 hloc
        have heq : u = u' := (List.append_inj_left' hu' rfl)
        rw [heq]; exact ⟨hu0, hud⟩
      · intro ⟨hu0, hud⟩
        have he : endPos (false :: (u ++ [true])) = 0 := by
          change endPos (u ++ [true]) + (-1) = 0
          rw [endPos_append]; simp [endPos, stepDelta, hu0]
        refine ⟨he, ?_⟩
        -- Show locTime (false :: (u ++ [true])) 0 = 2:
        have hvp : ∀ v, (∀ x ∈ visitPos v, 0 ≤ x) → locTime (v ++ [true]) 0 = 1 := by
          intro v hv
          induction v with
          | nil => simp [locTime, visitPos, endPos, stepDelta]
          | cons b v ihv =>
            have hne : endPos (b :: (v ++ [true])) ≠ 0 := by
              have h1 : endPos (b :: v) ∈ visitPos (b :: v) := by simp [visitPos]
              have hge := hv _ h1
              have hc : b :: (v ++ [true]) = (b :: v) ++ [true] := rfl
              have ht : endPos [true] = 1 := rfl
              rw [hc, endPos_append, ht]; omega
            have hv' : ∀ x ∈ visitPos v, 0 ≤ x := fun x hx => hv x (by simp [visitPos, hx])
            simp only [List.cons_append, locTime, visitPos, List.filter, hne, decide_false]
            exact ihv hv'
        have hnn : ∀ x ∈ visitPos u, 0 ≤ x := by
          simp only [isDyck, List.all_eq_true, decide_eq_true_eq] at hud
          exact hud
        simp only [locTime, visitPos, List.filter, he, decide_true, List.length]
        have h1 := hvp u hnn
        simp only [locTime] at h1
        omega
    by_cases hc : endPos u = 0 ∧ isDyck u = true
    · have hc' : endPos (false :: (u ++ [true])) = 0 ∧ locTime (false :: (u ++ [true])) 0 = 2 := hiff.mpr hc
      simp only [hc, hc', ite_true]; grind only
    · have hc' : ¬(endPos (false :: (u ++ [true])) = 0 ∧ locTime (false :: (u ++ [true])) 0 = 2) := fun h => hc (hiff.mp h)
      simp only [hc, hc', ite_false]; grind only
  rw [hsplit, hbij]
  have hpow : rpow 2 (2 * j) = rpow 2 (2 * j - 1) * 2 := by
    conv => lhs; rw [h2j]
    rfl
  have hpne : rpow 2 (2 * j - 1) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * j - 1); grind only
  rw [hpow]; grind only

/-- Last-exit exterior excursion identity ABOVE b (when 0 ≤ b and p y = 1/2 for all y > b):
    P_vert p r (b + 1) h = sum_{1 ≤ j, 2j - 1 ≤ r} F_cat j * P_vert p (r - (2j - 1)) b h. -/
theorem P_vert_above_boundary (p : Int → Rat) (b : Int) (hb : 0 ≤ b)
    (hp_out : ∀ y, b < y → p y = 1 / 2) (r h : Nat) :
    P_vert p r (b + 1) h =
    finSum ((r + 1) / 2 + 1) (fun j =>
      if 1 ≤ j ∧ 2 * j - 1 ≤ r then F_cat j * P_vert p (r - (2 * j - 1)) b h else 0) := by
  -- Use P_vert_eq_path_sum on both sides!
  rw [P_vert_eq_path_sum p r (b + 1) h]
  have hpow : ∀ u v, rpow (2 : Rat) (u + v) = rpow 2 u * rpow 2 v := by
    intro u v
    induction v with
    | zero => simp [rpow]
    | succ v ihv =>
      have : u + (v + 1) = (u + v) + 1 := by omega
      rw [this]; simp only [rpow, ihv]; grind only
  -- Every w ∈ allPaths r with endPos w = b + 1 has a UNIQUE decomposition
  -- w = w_dyck ++ (true :: w_pref) where |w_dyck| = 2*(j-1), endPos w_dyck = 0, isDyck w_dyck = true,
  -- and endPos w_pref = b!
  have hterm : ∀ j, 1 ≤ j → 2 * j - 1 ≤ r →
      F_cat j * P_vert p (r - (2 * j - 1)) b h =
      (1 / rpow 2 r) * listSum ((allPaths (2 * j - 2)).map (fun wd =>
        listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
          if endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b then
            geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h
          else 0)))) := by
    intro j hj h2jr
    rw [← dyckCount_eq_F_cat j hj, P_vert_eq_path_sum p (r - (2 * j - 1)) b h]
    -- Show geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h = geomSumProb ((visitPos wp).map p) h
    -- whenever endPos wd = 0, isDyck wd = true, endPos wp = b!
    have hgeom_eq : ∀ wd wp, endPos wd = 0 → isDyck wd = true → endPos wp = b →
        geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h = geomSumProb ((visitPos wp).map p) h := by
      intro wd wp hwd0 hwdd hwpb
      -- Every element of visitPos (wd ++ (true :: wp)) before visitPos wp is > b, hence p = 1/2!
      have hvp_shift : ∀ v : List Bool, (∀ x ∈ visitPos v, 0 ≤ x) →
          ((visitPos (v ++ (true :: wp))).map p).filter (fun q => decide (q ≠ 1 / 2)) =
          ((visitPos wp).map p).filter (fun q => decide (q ≠ 1 / 2)) := by
        intro v hv
        induction v with
        | nil =>
          simp only [List.nil_append, visitPos, List.map, List.filter]
          have hgt : b < endPos (true :: wp) := by change b < endPos wp + 1; omega
          rw [hp_out _ hgt]; simp
        | cons step v ihv =>
          simp only [List.cons_append, visitPos, List.map, List.filter]
          have hpos_v : 0 ≤ endPos (step :: v) := hv _ (by simp [visitPos])
          have hgt : b < endPos (step :: (v ++ (true :: wp))) := by
            have : step :: (v ++ (true :: wp)) = (step :: v) ++ (true :: wp) := rfl
            rw [this, endPos_append]
            change b < endPos (step :: v) + (endPos wp + 1); omega
          rw [hp_out _ hgt]; simp only [ne_eq, not_true_eq_false, decide_false]
          exact ihv (fun x hx => hv x (by simp [visitPos, hx]))
      have hnn : ∀ x ∈ visitPos wd, 0 ≤ x := by
        simp only [isDyck, List.all_eq_true, decide_eq_true_eq] at hwdd; exact hwdd
      rw [geomSumProb_filter_ne_half, hvp_shift wd hnn, ← geomSumProb_filter_ne_half]
    have hmul_l : ∀ (l : List (List Bool)) (c : Rat) (g : List Bool → Rat),
        listSum (l.map (fun z => c * g z)) = c * listSum (l.map g) := by
      intro l c g; induction l with | nil => simp [listSum] | cons z zs ih => simp only [List.map, listSum, ih]; grind only
    have hmul_r : ∀ (l : List (List Bool)) (g : List Bool → Rat) (c : Rat),
        listSum (l.map (fun z => g z * c)) = listSum (l.map g) * c := by
      intro l g c; induction l with | nil => simp [listSum] | cons z zs ih => simp only [List.map, listSum, ih]; grind only
    have hsum_eq : listSum ((allPaths (2 * j - 2)).map (fun wd =>
        listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
          if endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b then
            geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h
          else 0)))) =
        listSum ((allPaths (2 * j - 2)).map (fun wd => if endPos wd = 0 ∧ isDyck wd = true then (1 : Rat) else 0)) *
        listSum ((allPaths (r - (2 * j - 1))).map (fun wp => if endPos wp = b then geomSumProb ((visitPos wp).map p) h else 0)) := by
      have h1 : listSum ((allPaths (2 * j - 2)).map (fun wd =>
          listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
            if endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b then
              geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h
            else 0)))) =
          listSum ((allPaths (2 * j - 2)).map (fun wd =>
            (if endPos wd = 0 ∧ isDyck wd = true then (1 : Rat) else 0) *
            listSum ((allPaths (r - (2 * j - 1))).map (fun wp => if endPos wp = b then geomSumProb ((visitPos wp).map p) h else 0)))) := by
        apply listSum_congr; intro wd _
        by_cases hwd : endPos wd = 0 ∧ isDyck wd = true
        · simp only [hwd, true_and, ite_true, Rat.one_mul]
          apply listSum_congr; intro wp _
          by_cases hwp : endPos wp = b
          · simp only [hwp, ite_true]
            exact hgeom_eq wd wp hwd.1 hwd.2 hwp
          · simp only [hwp, ite_false]
        · simp only [hwd, ite_false, Rat.zero_mul]
          apply listSum_eq_zero; intro wp _
          have hnot : ¬(endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b) := fun ⟨h1, h2, _⟩ => hwd ⟨h1, h2⟩
          simp only [hnot, ite_false]
      rw [h1, hmul_r]
    rw [hsum_eq]
    have hlen : r = (2 * j - 1) + (r - (2 * j - 1)) := by omega
    have hrpow : rpow 2 r = rpow 2 (2 * j - 1) * rpow 2 (r - (2 * j - 1)) := by
      conv => lhs; rw [hlen]
      exact hpow (2 * j - 1) (r - (2 * j - 1))
    have hp1 : rpow 2 (2 * j - 1) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * j - 1); grind only
    have hp2 : rpow 2 (r - (2 * j - 1)) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind only) (r - (2 * j - 1)); grind only
    rw [hrpow]; grind only
  -- Now prove the exact path partition on allPaths r:
  -- For every w ∈ allPaths r with endPos w = b + 1, there is a UNIQUE j ≥ 1 with 2j - 1 ≤ r
  -- such that w = wd ++ (true :: wp) with |wd| = 2j - 2, endPos wd = 0, isDyck wd = true, endPos wp = b!
  have hpart_j : ∀ j, 1 ≤ j → 2 * j - 1 ≤ r →
      listSum ((allPaths (2 * j - 2)).map (fun wd =>
        listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
          if endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b then
            geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h
          else 0)))) =
      listSum ((allPaths r).map (fun w =>
        if endPos w = b + 1 ∧ endPos (w.drop (2 * j - 1)) = b ∧ isDyck (w.take (2 * j - 2)) = true ∧
           (w.drop (2 * j - 2)).head? = some true
        then geomSumProb ((visitPos w).map p) h else 0)) := by
    intro j hj h2jr
    have hsplit_len : r = (2 * j - 2) + (1 + (r - (2 * j - 1))) := by omega
    have hA := allPaths_add (2 * j - 2) (1 + (r - (2 * j - 1))) (fun w =>
      if endPos w = b + 1 ∧ endPos (w.drop (2 * j - 1)) = b ∧ isDyck (w.take (2 * j - 2)) = true ∧
         (w.drop (2 * j - 2)).head? = some true
      then geomSumProb ((visitPos w).map p) h else 0)
    rw [← hsplit_len] at hA; rw [hA]
    apply listSum_congr; intro wd hwd
    have hlen_wd : wd.length = 2 * j - 2 := allPaths_length _ wd hwd
    have h1r : 1 + (r - (2 * j - 1)) = (r - (2 * j - 1)) + 1 := by omega
    rw [h1r]
    simp only [allPaths, List.map_append, listSum_append, List.map_map]
    -- The `false :: wp` branch is 0 because head? (drop (2j-2) (wd ++ false :: wp)) = some false ≠ some true!
    have hf0 : listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
        if endPos (wd ++ (false :: wp)) = b + 1 ∧ endPos ((wd ++ (false :: wp)).drop (2 * j - 1)) = b ∧
           isDyck ((wd ++ (false :: wp)).take (2 * j - 2)) = true ∧
           ((wd ++ (false :: wp)).drop (2 * j - 2)).head? = some true
        then geomSumProb ((visitPos (wd ++ (false :: wp))).map p) h else 0)) = 0 := by
      apply listSum_eq_zero; intro wp _
      have hd : (wd ++ (false :: wp)).drop (2 * j - 2) = false :: wp := by rw [← hlen_wd]; exact List.drop_left
      simp only [hd, List.head?, Option.some.injEq, Bool.false_eq_true, and_false, ite_false]
    change listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
        if endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b then
          geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h else 0)) =
      listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
        if endPos (wd ++ (true :: wp)) = b + 1 ∧ endPos ((wd ++ (true :: wp)).drop (2 * j - 1)) = b ∧
           isDyck ((wd ++ (true :: wp)).take (2 * j - 2)) = true ∧
           ((wd ++ (true :: wp)).drop (2 * j - 2)).head? = some true
        then geomSumProb ((visitPos (wd ++ (true :: wp))).map p) h else 0)) +
      listSum ((allPaths (r - (2 * j - 1))).map (fun wp =>
        if endPos (wd ++ (false :: wp)) = b + 1 ∧ endPos ((wd ++ (false :: wp)).drop (2 * j - 1)) = b ∧
           isDyck ((wd ++ (false :: wp)).take (2 * j - 2)) = true ∧
           ((wd ++ (false :: wp)).drop (2 * j - 2)).head? = some true
        then geomSumProb ((visitPos (wd ++ (false :: wp))).map p) h else 0))
    rw [hf0, Rat.add_zero]
    apply listSum_congr; intro wp _
    have hd1 : (wd ++ (true :: wp)).drop (2 * j - 2) = true :: wp := by rw [← hlen_wd]; exact List.drop_left
    have hd2 : (wd ++ (true :: wp)).drop (2 * j - 1) = wp := by
      have : 2 * j - 1 = (wd ++ [true]).length := by rw [List.length_append, hlen_wd]; simp; omega
      have ha : wd ++ (true :: wp) = (wd ++ [true]) ++ wp := by simp
      rw [ha, this]; exact List.drop_left
    have ht1 : (wd ++ (true :: wp)).take (2 * j - 2) = wd := by rw [← hlen_wd]; exact List.take_left
    rw [hd1, hd2, ht1]
    simp only [List.head?, and_true, endPos_append]
    have hiff : (endPos wd = 0 ∧ isDyck wd = true ∧ endPos wp = b) ↔
                (endPos wd + endPos (true :: wp) = b + 1 ∧ endPos wp = b ∧ isDyck wd = true) := by
      have htw : endPos (true :: wp) = endPos wp + 1 := rfl
      constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by assumption⟩
    split <;> split
    · rfl
    · exfalso; rename_i h1 h2; exact h2 (hiff.mp h1)
    · exfalso; rename_i h1 h2; exact h1 (hiff.mpr h2)
    · rfl
  -- Rewrite RHS using hterm and hpart_j, then swap finSum and listSum!
  have hrhs : finSum ((r + 1) / 2 + 1) (fun j =>
      if 1 ≤ j ∧ 2 * j - 1 ≤ r then F_cat j * P_vert p (r - (2 * j - 1)) b h else 0) =
      (1 / rpow 2 r) * listSum ((allPaths r).map (fun w =>
        finSum ((r + 1) / 2 + 1) (fun j =>
          if 1 ≤ j ∧ 2 * j - 1 ≤ r ∧ endPos w = b + 1 ∧ endPos (w.drop (2 * j - 1)) = b ∧
             isDyck (w.take (2 * j - 2)) = true ∧ (w.drop (2 * j - 2)).head? = some true
          then geomSumProb ((visitPos w).map p) h else 0))) := by
    rw [listSum_finSum_swap, ← finSum_mul_left]
    apply finSum_congr; intro j _
    by_cases hj : 1 ≤ j ∧ 2 * j - 1 ≤ r
    · simp only [hj, true_and, ite_true]
      rw [hterm j hj.1 hj.2, hpart_j j hj.1 hj.2]
    · simp only [hj, ite_false]
      have hz : listSum ((allPaths r).map (fun w =>
          if 1 ≤ j ∧ 2 * j - 1 ≤ r ∧ endPos w = b + 1 ∧ endPos (w.drop (2 * j - 1)) = b ∧
             isDyck (w.take (2 * j - 2)) = true ∧ (w.drop (2 * j - 2)).head? = some true
          then geomSumProb ((visitPos w).map p) h else 0)) = 0 := by
        apply listSum_eq_zero; intro w _
        have hnot : ¬(1 ≤ j ∧ 2 * j - 1 ≤ r ∧ endPos w = b + 1 ∧ endPos (w.drop (2 * j - 1)) = b ∧
                      isDyck (w.take (2 * j - 2)) = true ∧ (w.drop (2 * j - 2)).head? = some true) :=
          fun ⟨h1, h2, _⟩ => hj ⟨h1, h2⟩
        simp only [hnot, ite_false]
      rw [hz]; grind only
  rw [hrhs]
  congr 1
  apply listSum_congr; intro w hw
  have hlen_w : w.length = r := allPaths_length r w hw
  by_cases he : endPos w = b + 1
  · simp only [he, true_and, ite_true]
    -- Every path w of length r with endPos w = b + 1 (and 0 ≤ b) has a UNIQUE j with 1 ≤ j ∧ 2j - 1 ≤ r
    -- satisfying the last-exit condition!
    have hex_uniq : ∃ j0, j0 < (r + 1) / 2 + 1 ∧ 1 ≤ j0 ∧ 2 * j0 - 1 ≤ r ∧
        endPos (w.drop (2 * j0 - 1)) = b ∧ isDyck (w.take (2 * j0 - 2)) = true ∧
        (w.drop (2 * j0 - 2)).head? = some true ∧
        ∀ j, 1 ≤ j → 2 * j - 1 ≤ r → endPos (w.drop (2 * j - 1)) = b →
          isDyck (w.take (2 * j - 2)) = true → (w.drop (2 * j - 2)).head? = some true → j = j0 := by
      have hex_k_gen : ∀ (v : List Bool), b + 1 ≤ endPos v →
          ∃ k, 1 ≤ k ∧ k ≤ v.length ∧ endPos (v.drop k) = b ∧
               (∀ i, i < k → b + 1 ≤ endPos (v.drop i)) := by
        intro v
        induction v with
        | nil => intro h; simp [endPos] at h; omega
        | cons step v ihv =>
          intro hge
          by_cases hvb : endPos v = b
          · refine ⟨1, Nat.le_refl 1, by simp, by simp [hvb], fun i hi => ?_⟩
            have hi0 : i = 0 := by omega
            subst hi0; simp [hge]
          · have hv_ge : b + 1 ≤ endPos v := by
              have : endPos (step :: v) = endPos v + (if step then 1 else -1) := by cases step <;> rfl
              omega
            obtain ⟨k, hk1, hkl, hkb, hkgt⟩ := ihv hv_ge
            refine ⟨k + 1, by omega, by simp; omega, by simp [hkb], fun i hi => ?_⟩
            cases i with
            | zero => simp [hge]
            | succ i' => simp; exact hkgt i' (by omega)
      obtain ⟨k, hk1, hkl, hkb, hkgt⟩ := hex_k_gen w (by omega)
      -- k must be odd (since endPos w = b + 1 and endPos (w.drop k) = b, so endPos (w.take k) = 1, parity ⇒ k odd!)
      have htake_end : endPos (w.take k) = 1 := by
        have hcat := List.take_append_drop k w
        have he1 := congrArg endPos hcat
        rw [endPos_append, hkb, he] at he1; omega
      have hparity : ∀ (u : List Bool), (endPos u).natAbs % 2 = u.length % 2 := by
        intro u
        induction u with
        | nil => simp [endPos]
        | cons step u ihu =>
          simp only [List.length]
          have : endPos (step :: u) = endPos u + (if step then 1 else -1) := by cases step <;> rfl
          omega
      have hk_odd : k % 2 = 1 := by
        have hp := hparity (w.take k)
        rw [htake_end, List.length_take] at hp
        have : min k w.length = k := Nat.min_eq_left hkl
        rw [this] at hp; omega
      let j0 : Nat := (k + 1) / 2
      have hk_eq : k = 2 * j0 - 1 := by omega
      -- Step k-1 must be `true` since endPos (w.drop (k-1)) ≥ b + 1 and endPos (w.drop k) = b!
      have hhead_true : (w.drop (k - 1)).head? = some true := by
        have hne : w.drop (k - 1) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp at this; omega
        cases hd : w.drop (k - 1) with
        | nil => exact absurd hd hne
        | cons s rest =>
          have hdropk : w.drop k = rest := by
            have : k = (k - 1) + 1 := by omega
            rw [this, ← List.drop_drop, hd]; rfl
          have hge1 := hkgt (k - 1) (by omega)
          rw [hd] at hge1
          rw [hdropk] at hkb
          cases s with
          | true => rfl
          | false =>
            have : endPos (false :: rest) = endPos rest + (-1) := rfl
            omega
      -- And w.take (k - 1) is Dyck!
      have hdyck : isDyck (w.take (k - 1)) = true := by
        simp only [isDyck, List.all_eq_true, decide_eq_true_eq]
        -- Every element of visitPos u is endPos (u.drop i) for some i ≤ u.length!
        have hvp_drop : ∀ (u : List Bool) (x : Int), x ∈ visitPos u → ∃ i, i ≤ u.length ∧ x = endPos (u.drop i) := by
          intro u
          induction u with
          | nil => intro x hx; simp [visitPos] at hx; exact ⟨0, Nat.le_refl 0, by simp [endPos, hx]⟩
          | cons s u ihu =>
            intro x hx
            simp only [visitPos, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact ⟨0, Nat.zero_le _, rfl⟩
            · obtain ⟨i, hil, hix⟩ := ihu x hx'
              exact ⟨i + 1, by simp; omega, by simp [hix]⟩
        intro x hx
        obtain ⟨i, hil, hix⟩ := hvp_drop (w.take (k - 1)) x hx
        have hlen_t : (w.take (k - 1)).length = k - 1 := by rw [List.length_take]; omega
        have h1 : (w.take (k - 1)).drop i ++ w.drop (k - 1) = w.drop i := by
          have := congrArg (List.drop i) (List.take_append_drop (k - 1) w)
          rw [List.drop_append] at this
          have hsub : i - (w.take (k - 1)).length = 0 := by omega
          rw [hsub, List.drop_zero] at this
          exact this
        have he1 := congrArg endPos h1
        rw [endPos_append] at he1
        have hge_i := hkgt i (by omega)
        have hge_km1 : endPos (w.drop (k - 1)) = b + 1 := by
          cases hd : w.drop (k - 1) with
          | nil => rw [hd] at hhead_true; cases hhead_true
          | cons s rest =>
            rw [hd] at hhead_true; injection hhead_true with hs; subst hs
            have hdropk : w.drop k = rest := by
              have : k = (k - 1) + 1 := by omega
              rw [this, ← List.drop_drop, hd]; rfl
            rw [hdropk] at hkb
            change endPos rest + 1 = b + 1; omega
        omega
      refine ⟨j0, by omega, by omega, by omega, by rw [← hk_eq]; exact hkb,
              by rw [show 2 * j0 - 2 = k - 1 by omega]; exact hdyck,
              by rw [show 2 * j0 - 2 = k - 1 by omega]; exact hhead_true, ?_⟩
      -- Uniqueness: any j satisfying the conditions must have 2j - 1 = k!
      intro j hj1 hjr hjb hjdyck hjhead
      -- 1) 2j - 1 ≥ k because endPos (w.drop (2j - 1)) = b whereas ∀ i < k, endPos (w.drop i) ≥ b + 1!
      have hge_k : k ≤ 2 * j - 1 := by
        apply Classical.byContradiction; intro hlt
        have := hkgt (2 * j - 1) (by omega); omega
      -- 2) 2j - 1 ≤ k because if k < 2j - 1, then k ≤ 2j - 2, so endPos ((w.take (2j-2)).drop k) < 0, contradicting isDyck!
      have hle_k : 2 * j - 1 ≤ k := by
        apply Classical.byContradiction; intro hgt
        have hk_le : k ≤ 2 * j - 2 := by omega
        -- endPos (w.drop (2j-2)) = b + 1 (since head is true and drop (2j-1) has endPos b)
        have hpos_2j2 : endPos (w.drop (2 * j - 2)) = b + 1 := by
          cases hd : w.drop (2 * j - 2) with
          | nil => rw [hd] at hjhead; cases hjhead
          | cons s rest =>
            rw [hd] at hjhead; injection hjhead with hs; subst hs
            have hdrop : w.drop (2 * j - 1) = rest := by
              have : 2 * j - 1 = (2 * j - 2) + 1 := by omega
              rw [this, ← List.drop_drop, hd]; rfl
            rw [hdrop] at hjb
            change endPos rest + 1 = b + 1; omega
        -- endPos ((w.take (2j-2)).drop k) + endPos (w.drop (2j-2)) = endPos (w.drop k) = b!
        have h1 : (w.take (2 * j - 2)).drop k ++ w.drop (2 * j - 2) = w.drop k := by
          have hlen_t : (w.take (2 * j - 2)).length = 2 * j - 2 := by rw [List.length_take]; omega
          have := congrArg (List.drop k) (List.take_append_drop (2 * j - 2) w)
          rw [List.drop_append] at this
          have hsub : k - (w.take (2 * j - 2)).length = 0 := by omega
          rw [hsub, List.drop_zero] at this
          exact this
        have he1 := congrArg endPos h1
        rw [endPos_append, hpos_2j2, hkb] at he1
        -- So endPos ((w.take (2j-2)).drop k) = -1, which is in visitPos (w.take (2j-2))!
        have hdrop_mem : ∀ (u : List Bool) (i : Nat), i ≤ u.length → endPos (u.drop i) ∈ visitPos u := by
          intro u
          induction u with
          | nil =>
            intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simp [visitPos, endPos]
          | cons s u ihu =>
            intro i hi
            cases i with
            | zero => simp [visitPos]
            | succ i' => simp [visitPos]; exact Or.inr (ihu i' (by simp at hi; omega))
        have hmem := hdrop_mem (w.take (2 * j - 2)) k (by rw [List.length_take]; omega)
        simp only [isDyck, List.all_eq_true, decide_eq_true_eq] at hjdyck
        have hnn := hjdyck _ hmem
        omega
      omega
    obtain ⟨j0, hj0_lt, hj0_1, hj0_le, hj0_b, hj0_d, hj0_h, hj0_uniq⟩ := hex_uniq
    -- Evaluate finSum with single nonzero term at j0!
    have hsingle : ∀ (M : Nat) (f : Nat → Rat) (idx : Nat), idx < M → (∀ i, i < M → i ≠ idx → f i = 0) →
        finSum M f = f idx := by
      intro M f idx hlt hzero
      induction M with
      | zero => omega
      | succ M ihM =>
        rw [finSum_succ]
        by_cases heq : idx = M
        · subst heq
          rw [finSum_eq_zero (fun i hi => hzero i (by omega) (by omega))]; grind only
        · rw [ihM (by omega) (fun i hi hne => hzero i (by omega) hne), hzero M (by omega) (by omega)]; grind only
    symm
    rw [hsingle ((r + 1) / 2 + 1) _ j0 hj0_lt (fun j _ hne => by
      apply ite_eq_right; intro ⟨h1, h2, h3, h4, h5⟩
      exact absurd (hj0_uniq j h1 h2 h3 h4 h5) hne)]
    simp only [hj0_1, hj0_le, hj0_b, hj0_d, hj0_h, and_self, ite_true]
  · simp only [he, false_and, ite_false]
    symm
    apply finSum_eq_zero; intro j _
    simp only [and_false, ite_false]

/-- Symmetric exterior excursion identity BELOW a (when a ≤ 0 and p y = 1/2 for all y < a):
    P_vert p r (a - 1) h = sum_{1 ≤ j, 2j - 1 ≤ r} F_cat j * P_vert p (r - (2j - 1)) a h. -/
theorem P_vert_below_boundary (p : Int → Rat) (a : Int) (ha : a ≤ 0)
    (hp_out : ∀ y, y < a → p y = 1 / 2) (r h : Nat) :
    P_vert p r (a - 1) h =
    finSum ((r + 1) / 2 + 1) (fun j =>
      if 1 ≤ j ∧ 2 * j - 1 ≤ r then F_cat j * P_vert p (r - (2 * j - 1)) a h else 0) := by
  -- Apply P_vert_above_boundary to the reflected walk p'(y) = p(-y) and b = -a ≥ 0!
  let p' : Int → Rat := fun y => p (-y)
  have hrefl : ∀ (n : Nat) (y : Int) (m : Nat), P_vert p n y m = P_vert p' n (-y) m := by
    intro n y m
    rw [P_vert_eq_path_sum p n y m, P_vert_eq_path_sum p' n (-y) m]
    congr 1
    rw [← allPaths_flipPath_sum n (fun w => if endPos w = -y then geomSumProb ((visitPos w).map p') m else 0)]
    apply listSum_congr; intro w _
    rw [endPos_flipPath, visitPos_flipPath, List.map_map]
    have hmap : (p' ∘ fun x => -x) = p := by funext x; simp [p']
    rw [hmap]
    by_cases h1 : endPos w = y
    · have h2 : -endPos w = -y := by omega
      simp [h1, h2]
    · have h2 : -endPos w ≠ -y := by omega
      simp [h1, h2]
  rw [hrefl r (a - 1) h]
  have hneg : -(a - 1) = (-a) + 1 := by omega
  rw [hneg]
  rw [P_vert_above_boundary p' (-a) (by omega) (fun y hy => hp_out (-y) (by omega)) r h]
  apply finSum_congr; intro j _
  by_cases hj : 1 ≤ j ∧ 2 * j - 1 ≤ r
  · simp only [hj, ite_true]
    rw [← hrefl (r - (2 * j - 1)) a h]
  · simp only [hj, ite_false]

/-- Interior-skeleton weight Q_skel p a b tot s_in y h:
    sum over all skeletons with `s_in` interior steps in [a, b] and `E = tot - s_in` exterior excursions,
    ending at `y ∈ [a, b]`, with total horizontal wait `h`.
    Structurally recursive on `tot = s_in + E`! -/
def Q_skel (p : Int → Rat) (a b : Int) : Nat → Nat → Int → Nat → Rat
  | 0, s, y, h =>
    if s = 0 ∧ y = 0 then (2 * p 0) * rpow (1 - 2 * p 0) h else 0
  | tot + 1, s, y, h =>
    if a ≤ y ∧ y ≤ b then
      finSum (h + 1) (fun g =>
        ((2 * p y) * rpow (1 - 2 * p y) g) * (
          (if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b tot (s - 1) (y - 1) (h - g) else 0) +
          (if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b tot (s - 1) (y + 1) (h - g) else 0) +
          (if s ≤ tot ∧ y = a then (1 / 2) * Q_skel p a b tot s a (h - g) else 0) +
          (if s ≤ tot ∧ y = b then (1 / 2) * Q_skel p a b tot s b (h - g) else 0)))
    else 0

theorem Q_skel_nonneg (p : Int → Rat) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1 / 2) (a b : Int) :
    ∀ (tot s : Nat) (y : Int) (h : Nat), 0 ≤ Q_skel p a b tot s y h
  | 0, s, y, h => by
    simp only [Q_skel]
    split
    · have ⟨h0, h1⟩ := hp 0
      exact rat_mul_nonneg (by grind only) (rpow_nonneg (by grind only) h)
    · exact Rat.le_refl
  | tot + 1, s, y, h => by
    simp only [Q_skel]
    split
    · apply finSum_nonneg; intro g _
      have ⟨h0, h1⟩ := hp y
      apply rat_mul_nonneg (rat_mul_nonneg (by grind only) (rpow_nonneg (by grind only) g))
      have ha : 0 ≤ (if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b tot (s - 1) (y - 1) (h - g) else 0) := by
        split
        · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg p hp a b tot (s - 1) (y - 1) (h - g))
        · exact Rat.le_refl
      have hb : 0 ≤ (if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b tot (s - 1) (y + 1) (h - g) else 0) := by
        split
        · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg p hp a b tot (s - 1) (y + 1) (h - g))
        · exact Rat.le_refl
      have hc : 0 ≤ (if s ≤ tot ∧ y = a then (1 / 2) * Q_skel p a b tot s a (h - g) else 0) := by
        split
        · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg p hp a b tot s a (h - g))
        · exact Rat.le_refl
      have hd : 0 ≤ (if s ≤ tot ∧ y = b then (1 / 2) * Q_skel p a b tot s b (h - g) else 0) := by
        split
        · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg p hp a b tot s b (h - g))
        · exact Rat.le_refl
      grind only
    · exact Rat.le_refl

theorem Q_skel_eq_zero_of_lt (p : Int → Rat) (a b : Int) :
    ∀ (tot s : Nat) (y : Int) (h : Nat), tot < s → Q_skel p a b tot s y h = 0
  | 0, s, y, h, hlt => by
    simp only [Q_skel]
    have hne : ¬(s = 0 ∧ y = 0) := by omega
    simp only [hne, ite_false]
  | tot + 1, s, y, h, hlt => by
    simp only [Q_skel]
    split
    · apply finSum_eq_zero; intro g _
      have h1 : Q_skel p a b tot (s - 1) (y - 1) (h - g) = 0 := Q_skel_eq_zero_of_lt p a b tot (s - 1) (y - 1) (h - g) (by omega)
      have h2 : Q_skel p a b tot (s - 1) (y + 1) (h - g) = 0 := Q_skel_eq_zero_of_lt p a b tot (s - 1) (y + 1) (h - g) (by omega)
      have h3 : ¬(s ≤ tot ∧ y = a) := by omega
      have h4 : ¬(s ≤ tot ∧ y = b) := by omega
      rw [h1, h2]
      simp only [h3, h4, ite_false]
      split <;> split <;> grind only
    · rfl

/-- Exact exterior-excursion decomposition of P_vert for ANY interval [a, b] containing all modified lines:
    for all r, y ∈ [a, b], h:
    P_vert p r y h = sum_{s ≤ r, (r - s) even} sum_{E ≤ (r - s)/2} Q_skel p a b (s + E) s y h * phi_fps E ((r - s)/2). -/
theorem P_vert_eq_Q_skel (p : Int → Rat) (a b : Int) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hp_out : ∀ y, y < a ∨ b < y → p y = 1 / 2) :
    ∀ (r : Nat) (y : Int) (h : Nat), a ≤ y → y ≤ b →
      P_vert p r y h =
      finSum (r + 1) (fun s =>
        if (r - s) % 2 = 0 then
          finSum ((r - s) / 2 + 1) (fun E =>
            Q_skel p a b (s + E) s y h * phi_fps E ((r - s) / 2))
        else 0) := by
  intro r
  -- Strong induction on r!
  have hstrong : ∀ (n : Nat) (r : Nat), r ≤ n → ∀ (y : Int) (h : Nat), a ≤ y → y ≤ b →
      P_vert p r y h =
      finSum (r + 1) (fun s =>
        if (r - s) % 2 = 0 then
          finSum ((r - s) / 2 + 1) (fun E =>
            Q_skel p a b (s + E) s y h * phi_fps E ((r - s) / 2))
        else 0) := by
    intro n
    induction n with
    | zero =>
      intro r hr y h hay hyb
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [P_vert, finSum, Nat.sub_self, Nat.zero_mod, ite_true, Nat.zero_div, Q_skel, phi_fps, fpsPow, fpsOne]
      by_cases hy0 : y = 0
      · subst hy0; simp only [ite_true, and_self]; grind only
      · simp only [hy0, and_false, ite_false]; grind only
    | succ n ihn =>
      intro r hr y h hay hyb
      cases r with
      | zero => exact ihn 0 (Nat.zero_le n) y h hay hyb
      | succ r' =>
        -- Unfold P_vert p (r' + 1) y h = finSum (h+1) (geomProb (p y) g * ((1/2)*P_vert r' (y-1) + (1/2)*P_vert r' (y+1)))
        simp only [P_vert]
        -- Helper for interior contribution (from y' ∈ [a, b] at time r'):
        have hint : ∀ (y' : Int) (h' : Nat), a ≤ y' → y' ≤ b →
            P_vert p r' y' h' =
            finSum (r' + 2) (fun s =>
              if (r' + 1 - s) % 2 = 0 then
                finSum ((r' + 1 - s) / 2 + 1) (fun E =>
                  (if 1 ≤ s then Q_skel p a b (s - 1 + E) (s - 1) y' h' else 0) * phi_fps E ((r' + 1 - s) / 2))
              else 0) := by
          intro y' h' hay' hyb'
          rw [ihn r' (by omega) y' h' hay' hyb', finSum_succ_shift (r' + 1)]
          have hz0 : (if (r' + 1 - 0) % 2 = 0 then
              finSum ((r' + 1 - 0) / 2 + 1) (fun E =>
                (if 1 ≤ 0 then Q_skel p a b (0 - 1 + E) (0 - 1) y' h' else 0) * phi_fps E ((r' + 1 - 0) / 2))
              else 0) = 0 := by
            split
            · apply finSum_eq_zero; intro E _; simp
            · rfl
          rw [hz0, Rat.zero_add]
          apply finSum_congr; intro s _
          have hsub : r' + 1 - (s + 1) = r' - s := by omega
          rw [hsub]
          by_cases hpar : (r' - s) % 2 = 0
          · simp only [hpar, ite_true]
            apply finSum_congr; intro E _
            have h1 : 1 ≤ s + 1 := by omega
            have h2 : s + 1 - 1 = s := by omega
            simp only [h1, ite_true, h2]
          · simp only [hpar, ite_false]
        -- Helper for exterior contribution (from b + 1 or a - 1 at time r'):
        have hext : ∀ (y_bdry : Int) (h' : Nat), a ≤ y_bdry → y_bdry ≤ b →
            finSum ((r' + 1) / 2 + 1) (fun j =>
              if 1 ≤ j ∧ 2 * j - 1 ≤ r' then F_cat j * P_vert p (r' - (2 * j - 1)) y_bdry h' else 0) =
            finSum (r' + 2) (fun s =>
              if (r' + 1 - s) % 2 = 0 then
                finSum ((r' + 1 - s) / 2 + 1) (fun E =>
                  (if 1 ≤ E then Q_skel p a b (s + (E - 1)) s y_bdry h' else 0) * phi_fps E ((r' + 1 - s) / 2))
              else 0) := by
          intro y_bdry h' hab1 hab2
          have hstep1 : finSum ((r' + 1) / 2 + 1) (fun j =>
              if 1 ≤ j ∧ 2 * j - 1 ≤ r' then F_cat j * P_vert p (r' - (2 * j - 1)) y_bdry h' else 0) =
              finSum ((r' + 1) / 2 + 1) (fun j =>
                finSum (r' + 2) (fun s =>
                  if 1 ≤ j ∧ 2 * j - 1 ≤ r' ∧ s ≤ r' - (2 * j - 1) ∧ (r' + 1 - s) % 2 = 0 then
                    F_cat j * finSum ((r' + 1 - s) / 2 - j + 1) (fun E' =>
                      Q_skel p a b (s + E') s y_bdry h' * phi_fps E' ((r' + 1 - s) / 2 - j))
                  else 0)) := by
            apply finSum_congr; intro j _
            by_cases hj : 1 ≤ j ∧ 2 * j - 1 ≤ r'
            · simp only [hj, true_and, ite_true]
              rw [ihn (r' - (2 * j - 1)) (by omega) y_bdry h' hab1 hab2, ← finSum_mul_left]
              have hpad : ∀ M, r' - (2 * j - 1) + 1 ≤ M →
                  finSum (r' - (2 * j - 1) + 1) (fun s => F_cat j *
                    if (r' - (2 * j - 1) - s) % 2 = 0 then
                      finSum ((r' - (2 * j - 1) - s) / 2 + 1) (fun E' =>
                        Q_skel p a b (s + E') s y_bdry h' * phi_fps E' ((r' - (2 * j - 1) - s) / 2))
                    else 0) =
                  finSum M (fun s =>
                    if s ≤ r' - (2 * j - 1) ∧ (r' + 1 - s) % 2 = 0 then
                      F_cat j * finSum ((r' + 1 - s) / 2 - j + 1) (fun E' =>
                        Q_skel p a b (s + E') s y_bdry h' * phi_fps E' ((r' + 1 - s) / 2 - j))
                    else 0) := by
                intro M hM
                induction M with
                | zero => omega
                | succ M ihM =>
                  by_cases hle : r' - (2 * j - 1) + 1 ≤ M
                  · rw [finSum_succ M, ← ihM hle]
                    have hnot : ¬(M ≤ r' - (2 * j - 1) ∧ (r' + 1 - M) % 2 = 0) := by omega
                    simp only [hnot, ite_false]; grind only
                  · have heq : M + 1 = r' - (2 * j - 1) + 1 := by omega
                    rw [heq]
                    apply finSum_congr; intro s hs
                    have hsle : s ≤ r' - (2 * j - 1) := by omega
                    have hpar_iff : (r' - (2 * j - 1) - s) % 2 = 0 ↔ (r' + 1 - s) % 2 = 0 := by omega
                    have hdiv : (r' - (2 * j - 1) - s) / 2 = (r' + 1 - s) / 2 - j := by omega
                    by_cases hpar : (r' + 1 - s) % 2 = 0
                    · have hpar' := hpar_iff.mpr hpar
                      simp only [hsle, hpar, hpar', hdiv, and_self, ite_true]
                    · have hpar' : ¬((r' - (2 * j - 1) - s) % 2 = 0) := fun h => hpar (hpar_iff.mp h)
                      simp only [hsle, hpar, hpar', and_false, ite_false]; grind only
              exact hpad (r' + 2) (by omega)
            · simp only [hj, ite_false]
              symm; apply finSum_eq_zero; intro s _
              have hnot : ¬(1 ≤ j ∧ 2 * j - 1 ≤ r' ∧ s ≤ r' - (2 * j - 1) ∧ (r' + 1 - s) % 2 = 0) :=
                fun ⟨h1, h2, _⟩ => hj ⟨h1, h2⟩
              simp only [hnot, ite_false]
          rw [hstep1, finSum_swap]
          apply finSum_congr; intro s hs
          by_cases hpar : (r' + 1 - s) % 2 = 0
          · simp only [hpar, and_true, ite_true]
            let K : Nat := (r' + 1 - s) / 2
            have hK_le : K ≤ (r' + 1) / 2 := by omega
            -- Rewrite LHS inner sum over E' padded to K, then swap j and E'!
            have hlhs_pad : finSum ((r' + 1) / 2 + 1) (fun j =>
                if 1 ≤ j ∧ 2 * j - 1 ≤ r' ∧ s ≤ r' - (2 * j - 1) then
                  F_cat j * finSum (K - j + 1) (fun E' =>
                    Q_skel p a b (s + E') s y_bdry h' * phi_fps E' (K - j))
                else 0) =
                finSum ((r' + 1) / 2 + 1) (fun j =>
                  finSum K (fun E' =>
                    if 1 ≤ j ∧ j ≤ K then
                      Q_skel p a b (s + E') s y_bdry h' * (F_cat j * phi_fps E' (K - j))
                    else 0)) := by
              apply finSum_congr; intro j _
              have hj_iff : (1 ≤ j ∧ 2 * j - 1 ≤ r' ∧ s ≤ r' - (2 * j - 1)) ↔ (1 ≤ j ∧ j ≤ K) := by
                simp only [K]; omega
              by_cases hj : 1 ≤ j ∧ j ≤ K
              · have hj' := hj_iff.mpr hj
                simp only [hj, hj', ite_true]
                rw [← finSum_mul_left]
                -- Pad finSum (K - j + 1) up to K (note K - j + 1 ≤ K since 1 ≤ j, and for E' > K - j, phi_fps E' (K - j) = 0!)
                have hpadE : ∀ M, K - j + 1 ≤ M →
                    finSum (K - j + 1) (fun E' => F_cat j * (Q_skel p a b (s + E') s y_bdry h' * phi_fps E' (K - j))) =
                    finSum M (fun E' => Q_skel p a b (s + E') s y_bdry h' * (F_cat j * phi_fps E' (K - j))) := by
                  intro M hM
                  induction M with
                  | zero => omega
                  | succ M ihM =>
                    by_cases hle : K - j + 1 ≤ M
                    · rw [finSum_succ M, ← ihM hle]
                      have hphi0 : phi_fps M (K - j) = 0 := fpsPow_F_eq_zero_of_lt M (K - j) (by omega)
                      rw [hphi0]; grind only
                    · have heq : M + 1 = K - j + 1 := by omega
                      rw [heq]
                      apply finSum_congr; intro E' _; grind only
                exact hpadE K (by omega)
              · have hj' : ¬(1 ≤ j ∧ 2 * j - 1 ≤ r' ∧ s ≤ r' - (2 * j - 1)) := fun h => hj (hj_iff.mp h)
                simp only [hj, hj', ite_false]
                symm; exact finSum_eq_zero (fun _ _ => rfl)
            rw [hlhs_pad, finSum_swap]
            -- Now RHS: shift E = E' + 1!
            rw [finSum_succ_shift K]
            simp only [show ¬(1 ≤ 0) by omega, ite_false, Rat.zero_mul, Rat.zero_add]
            apply finSum_congr; intro E' _
            simp only [show 1 ≤ E' + 1 by omega, ite_true, Nat.add_sub_cancel]
            -- Factor Q_skel out of finSum ((r' + 1) / 2 + 1) on LHS:
            have hfac : finSum ((r' + 1) / 2 + 1) (fun j =>
                if 1 ≤ j ∧ j ≤ K then
                  Q_skel p a b (s + E') s y_bdry h' * (F_cat j * phi_fps E' (K - j))
                else 0) =
                Q_skel p a b (s + E') s y_bdry h' *
                finSum ((r' + 1) / 2 + 1) (fun j => if 1 ≤ j ∧ j ≤ K then F_cat j * phi_fps E' (K - j) else 0) := by
              rw [← finSum_mul_left]
              apply finSum_congr; intro j _
              by_cases hj : 1 ≤ j ∧ j ≤ K <;> simp only [hj, ite_true, ite_false] <;> grind only
            rw [hfac]
            congr 1
            -- Show finSum ((r'+1)/2 + 1) (fun j => if 1 ≤ j ∧ j ≤ K then F_cat j * phi_fps E' (K - j) else 0) = phi_fps (E' + 1) K!
            have hphi_succ : phi_fps (E' + 1) ((r' + 1 - s) / 2) =
                finSum (K + 1) (fun j => F_cat j * phi_fps E' (K - j)) := by
              change fpsMul (phi_fps E') F_cat K = finSum (K + 1) (fun j => F_cat j * phi_fps E' (K - j))
              rw [fpsMul_comm]; rfl
            rw [hphi_succ]
            have hpadK : ∀ M, K + 1 ≤ M →
                finSum M (fun j => if 1 ≤ j ∧ j ≤ K then F_cat j * phi_fps E' (K - j) else 0) =
                finSum (K + 1) (fun j => F_cat j * phi_fps E' (K - j)) := by
              intro M hM
              induction M with
              | zero => omega
              | succ M ihM =>
                by_cases hle : K + 1 ≤ M
                · rw [finSum_succ M, ihM hle]
                  have hnot : ¬(1 ≤ M ∧ M ≤ K) := by omega
                  simp only [hnot, ite_false]; grind only
                · have heq : M + 1 = K + 1 := by omega
                  rw [heq]
                  apply finSum_congr; intro j hj
                  by_cases hj0 : j = 0
                  · subst hj0
                    have hF0 : F_cat 0 = 0 := rfl
                    simp only [show ¬(1 ≤ 0 ∧ 0 ≤ K) by omega, ite_false, hF0]; grind only
                  · have hj1 : 1 ≤ j ∧ j ≤ K := by omega
                    simp only [hj1, and_self, ite_true]
            exact hpadK ((r' + 1) / 2 + 1) (by omega)
          · simp only [hpar, and_false, ite_false]
            exact finSum_eq_zero (fun _ _ => rfl)
        -- Combine left (y - 1) and right (y + 1) terms inside P_vert p (r' + 1) y h!
        have hstep_inner : ∀ h',
            (1 / 2 : Rat) * P_vert p r' (y - 1) h' + (1 / 2 : Rat) * P_vert p r' (y + 1) h' =
            finSum (r' + 2) (fun s =>
              if (r' + 1 - s) % 2 = 0 then
                finSum ((r' + 1 - s) / 2 + 1) (fun E =>
                  ((if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y - 1) h' else 0) +
                   (if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y + 1) h' else 0) +
                   (if 1 ≤ E ∧ y = a then (1 / 2) * Q_skel p a b (s + (E - 1)) s a h' else 0) +
                   (if 1 ≤ E ∧ y = b then (1 / 2) * Q_skel p a b (s + (E - 1)) s b h' else 0)) *
                  phi_fps E ((r' + 1 - s) / 2))
              else 0) := by
          intro h'
          have hL : (1 / 2 : Rat) * P_vert p r' (y - 1) h' =
              finSum (r' + 2) (fun s =>
                if (r' + 1 - s) % 2 = 0 then
                  finSum ((r' + 1 - s) / 2 + 1) (fun E =>
                    ((if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y - 1) h' else 0) +
                     (if 1 ≤ E ∧ y = a then (1 / 2) * Q_skel p a b (s + (E - 1)) s a h' else 0)) *
                    phi_fps E ((r' + 1 - s) / 2))
                else 0) := by
            by_cases hya : y = a
            · rw [hya, P_vert_below_boundary p a ha (fun z hz => hp_out z (Or.inl hz)) r' h', hext a h' (Int.le_refl a) (by omega)]
              rw [← finSum_mul_left]
              apply finSum_congr; intro s _
              by_cases hpar : (r' + 1 - s) % 2 = 0
              · simp only [hpar, ite_true, ← finSum_mul_left]
                apply finSum_congr; intro E _
                have hnot : ¬(1 ≤ s ∧ a ≤ a - 1) := by omega
                simp only [hnot, ite_false, Rat.zero_add, and_true]
                by_cases hE : 1 ≤ E <;> simp only [hE, ite_true, ite_false] <;> grind only
              · simp only [hpar, ite_false]; grind only
            · have hay1 : a ≤ y - 1 := by omega
              rw [hint (y - 1) h' hay1 (by omega), ← finSum_mul_left]
              apply finSum_congr; intro s _
              by_cases hpar : (r' + 1 - s) % 2 = 0
              · simp only [hpar, ite_true, ← finSum_mul_left]
                apply finSum_congr; intro E _
                simp only [hay1, hya, and_true, and_false, ite_false, Rat.add_zero]
                by_cases hs1 : 1 ≤ s <;> simp only [hs1, ite_true, ite_false] <;> grind only
              · simp only [hpar, ite_false]; grind only
          have hR : (1 / 2 : Rat) * P_vert p r' (y + 1) h' =
              finSum (r' + 2) (fun s =>
                if (r' + 1 - s) % 2 = 0 then
                  finSum ((r' + 1 - s) / 2 + 1) (fun E =>
                    ((if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y + 1) h' else 0) +
                     (if 1 ≤ E ∧ y = b then (1 / 2) * Q_skel p a b (s + (E - 1)) s b h' else 0)) *
                    phi_fps E ((r' + 1 - s) / 2))
                else 0) := by
            by_cases hyb' : y = b
            · rw [hyb', P_vert_above_boundary p b hb (fun z hz => hp_out z (Or.inr hz)) r' h', hext b h' (by omega) (Int.le_refl b)]
              rw [← finSum_mul_left]
              apply finSum_congr; intro s _
              by_cases hpar : (r' + 1 - s) % 2 = 0
              · simp only [hpar, ite_true, ← finSum_mul_left]
                apply finSum_congr; intro E _
                have hnot : ¬(1 ≤ s ∧ b + 1 ≤ b) := by omega
                simp only [hnot, ite_false, Rat.zero_add, and_true]
                by_cases hE : 1 ≤ E <;> simp only [hE, ite_true, ite_false] <;> grind only
              · simp only [hpar, ite_false]; grind only
            · have hyb1 : y + 1 ≤ b := by omega
              rw [hint (y + 1) h' (by omega) hyb1, ← finSum_mul_left]
              apply finSum_congr; intro s _
              by_cases hpar : (r' + 1 - s) % 2 = 0
              · simp only [hpar, ite_true, ← finSum_mul_left]
                apply finSum_congr; intro E _
                simp only [hyb1, hyb', and_true, and_false, ite_false, Rat.add_zero]
                by_cases hs1 : 1 ≤ s <;> simp only [hs1, ite_true, ite_false] <;> grind only
              · simp only [hpar, ite_false]; grind only
          rw [hL, hR, ← finSum_add]
          apply finSum_congr; intro s _
          by_cases hpar : (r' + 1 - s) % 2 = 0
          · simp only [hpar, ite_true, ← finSum_add]
            apply finSum_congr; intro E _; grind only
          · simp only [hpar, ite_false]; grind only
        -- Now swap finSum (h + 1) inside finSum (r' + 2) and finSum ((r'+1-s)/2 + 1)!
        have hswap1 : finSum (h + 1) (fun g =>
            ((2 * p y) * rpow (1 - 2 * p y) g) *
            ((1 / 2) * P_vert p r' (y - 1) (h - g) + (1 / 2) * P_vert p r' (y + 1) (h - g))) =
            finSum (h + 1) (fun g => finSum (r' + 2) (fun s =>
              if (r' + 1 - s) % 2 = 0 then
                finSum ((r' + 1 - s) / 2 + 1) (fun E =>
                  (((2 * p y) * rpow (1 - 2 * p y) g) *
                   ((if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y - 1) (h - g) else 0) +
                    (if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y + 1) (h - g) else 0) +
                    (if 1 ≤ E ∧ y = a then (1 / 2) * Q_skel p a b (s + (E - 1)) s a (h - g) else 0) +
                    (if 1 ≤ E ∧ y = b then (1 / 2) * Q_skel p a b (s + (E - 1)) s b (h - g) else 0))) *
                  phi_fps E ((r' + 1 - s) / 2))
              else 0)) := by
          apply finSum_congr; intro g _
          rw [hstep_inner (h - g), ← finSum_mul_left]
          apply finSum_congr; intro s _
          by_cases hpar : (r' + 1 - s) % 2 = 0
          · simp only [hpar, ite_true, ← finSum_mul_left]
            apply finSum_congr; intro E _; grind only
          · simp only [hpar, ite_false]; grind only
        rw [hswap1, finSum_swap]
        apply finSum_congr; intro s hs
        by_cases hpar : (r' + 1 - s) % 2 = 0
        · simp only [hpar, ite_true]
          rw [finSum_swap]
          apply finSum_congr; intro E hE
          rw [finSum_mul_right]
          by_cases htot0 : s + E = 0
          · -- Both sides are 0 because s = 0, E = 0 ⇒ (r' + 1) / 2 ≥ 1 ⇒ phi_fps 0 ((r'+1)/2) = 0!
            have hs0 : s = 0 := by omega
            have hE0 : E = 0 := by omega
            have hpos : (r' + 1 - s) / 2 ≠ 0 := by omega
            have hphi0 : phi_fps 0 ((r' + 1 - s) / 2) = 0 := by
              simp only [phi_fps, fpsPow, fpsOne, hpos, ite_false]
            rw [hE0, hphi0]; grind only
          · -- s + E = (s + E - 1) + 1: match Q_skel p a b (s + E) s y h!
            congr 1
            have htot_succ : s + E = (s + E - 1) + 1 := by omega
            conv => rhs; rw [htot_succ]
            simp only [Q_skel, hay, hyb, and_self, ite_true]
            apply finSum_congr; intro g _
            congr 1
            have h1 : (if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y - 1) (h - g) else 0) =
                      (if 1 ≤ s ∧ a ≤ y - 1 then (1 / 2) * Q_skel p a b (s + E - 1) (s - 1) (y - 1) (h - g) else 0) := by
              by_cases hc : 1 ≤ s ∧ a ≤ y - 1
              · simp only [hc, ite_true, show s - 1 + E = s + E - 1 by omega]
              · simp only [hc, ite_false]
            have h2 : (if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b (s - 1 + E) (s - 1) (y + 1) (h - g) else 0) =
                      (if 1 ≤ s ∧ y + 1 ≤ b then (1 / 2) * Q_skel p a b (s + E - 1) (s - 1) (y + 1) (h - g) else 0) := by
              by_cases hc : 1 ≤ s ∧ y + 1 ≤ b
              · simp only [hc, ite_true, show s - 1 + E = s + E - 1 by omega]
              · simp only [hc, ite_false]
            have h3 : (if 1 ≤ E ∧ y = a then (1 / 2) * Q_skel p a b (s + (E - 1)) s a (h - g) else 0) =
                      (if s ≤ s + E - 1 ∧ y = a then (1 / 2) * Q_skel p a b (s + E - 1) s a (h - g) else 0) := by
              by_cases hc : 1 ≤ E ∧ y = a
              · have hc' : s ≤ s + E - 1 ∧ y = a := by omega
                simp only [hc, hc', ite_true, show s + (E - 1) = s + E - 1 by omega]
              · have hc' : ¬(s ≤ s + E - 1 ∧ y = a) := by omega
                simp only [hc, hc', ite_false]
            have h4 : (if 1 ≤ E ∧ y = b then (1 / 2) * Q_skel p a b (s + (E - 1)) s b (h - g) else 0) =
                      (if s ≤ s + E - 1 ∧ y = b then (1 / 2) * Q_skel p a b (s + E - 1) s b (h - g) else 0) := by
              by_cases hc : 1 ≤ E ∧ y = b
              · have hc' : s ≤ s + E - 1 ∧ y = b := by omega
                simp only [hc, hc', ite_true, show s + (E - 1) = s + E - 1 by omega]
              · have hc' : ¬(s ≤ s + E - 1 ∧ y = b) := by omega
                simp only [hc, hc', ite_false]
            rw [h1, h2, h3, h4]
        · simp only [hpar, ite_false]
          exact finSum_eq_zero (fun _ _ => rfl)
  exact hstrong r r (Nat.le_refl r)

/-! ## Section 6A: Exact Tail Bounds on `phi_fps`, `Q_skel`, and Path Local Times -/

/-- Exact telescoping identity: for 1 ≤ ell ≤ N, phi_fps ell N = binomTail ell N - binomTail (ell + 1) N,
    Wait: check ell = N: binomTail N N = 1/2^N, binomTail (N+1) N = C(N-1, N)/2^(N-1) = 0, phi_fps N N = 1/2^N!
    Therefore for ALL 1 ≤ L ≤ N: sum_{ell = L}^N phi_fps ell N = binomTail L N! -/
theorem phi_fps_eq_binomTail_diff (ell N : Nat) (hell : 1 ≤ ell) (hle : ell ≤ N) :
    phi_fps ell N = binomTail ell N - (if ell < N then binomTail (ell + 1) N else 0) := by
  by_cases hlt : ell < N
  · simp only [hlt, ite_true]
    rw [binomTail_step ell N hlt, phi_fps_eq_ballot ell N]
    simp only [ballot_phi, show ¬(N = 0) by omega, show ¬(ell = 0) by omega, hle, ite_true, ite_false, binomTail]
    have hnat : 2 * (N - ell) + ell = 2 * N - ell := by omega
    have hR : ((2 * (N - ell) : Nat) : Rat) + (ell : Rat) = ((2 * N - ell : Nat) : Rat) := by
      have := congrArg (fun m : Nat => (m : Rat)) hnat; grind
    have h2N_ne : ((2 * N - ell : Nat) : Rat) ≠ 0 := natCast_ne_zero (by omega)
    have hp_ne : rpow 2 (2 * N - ell) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * N - ell); grind only
    grind only
  · have heq : ell = N := by omega
    subst heq
    simp only [Nat.lt_irrefl, ite_false]
    rw [phi_fps_eq_ballot ell ell]
    simp only [ballot_phi, show ¬(ell = 0) by omega, ite_false, binomTail]
    have h2e : 2 * ell - ell = ell := by omega
    have hne : (ell : Rat) ≠ 0 := natCast_ne_zero (by omega)
    have hp_ne : rpow 2 ell ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind only) ell; grind only
    rw [h2e]; grind only

theorem sum_phi_fps_ge_eq_binomTail (L N : Nat) (hL : 1 ≤ L) (hle : L ≤ N) :
    finSum (N + 1) (fun ell => if L ≤ ell then phi_fps ell N else 0) = binomTail L N := by
  -- Induction on d = N - L, or prove for all M with L ≤ M ≤ N:
  -- finSum (M + 1) (fun ell => if L ≤ ell then phi_fps ell N else 0) = binomTail L N - (if M < N then binomTail (M + 1) N else 0)
  have htel : ∀ M, L ≤ M → M ≤ N →
      finSum (M + 1) (fun ell => if L ≤ ell then phi_fps ell N else 0) =
      binomTail L N - (if M < N then binomTail (M + 1) N else 0) := by
    intro M hLM hMN
    induction M with
    | zero => omega
    | succ M ihM =>
      rw [finSum_succ (M + 1)]
      by_cases hleM : L ≤ M
      · rw [ihM hleM (by omega)]
        have hL_succ : L ≤ M + 1 := by omega
        have hM_lt : M < N := by omega
        simp only [hL_succ, hM_lt, ite_true]
        rw [phi_fps_eq_binomTail_diff (M + 1) N (by omega) hMN]
        grind only
      · have heq : L = M + 1 := by omega
        have hz : finSum (M + 1) (fun ell => if L ≤ ell then phi_fps ell N else 0) = 0 :=
          finSum_eq_zero (fun ell hell => by
            have hnot : ¬(L ≤ ell) := by omega
            simp only [hnot, ite_false])
        rw [hz, Rat.zero_add, ← heq]
        simp only [Nat.le_refl, ite_true]
        exact phi_fps_eq_binomTail_diff L N hL hle
  rw [htel N hle (Nat.le_refl N)]
  simp only [Nat.lt_irrefl, ite_false]; grind only

/-- For any p with 0 < p y ≤ 1/2, the geometric weights sum to ≤ 1, so Q_skel p ≤ Q_skel (fun _ => 1/2) ... 0! -/
theorem geomProb_finSum_le_one (q : Rat) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    ∀ M : Nat, finSum M (fun g => (2 * q) * rpow (1 - 2 * q) g) ≤ 1 := by
  intro M
  have h1 : finSum M (fun g => (2 * q) * rpow (1 - 2 * q) g) = 1 - rpow (1 - 2 * q) M := by
    induction M with
    | zero => simp only [finSum, rpow]; grind only
    | succ M ihM => rw [finSum_succ, ihM]; simp only [rpow]; grind only
  rw [h1]
  have hnn : 0 ≤ rpow (1 - 2 * q) M := rpow_nonneg (by grind only) M
  grind only

theorem Q_skel_le_half (p : Int → Rat) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1 / 2) (a b : Int) :
    ∀ (tot s : Nat) (y : Int) (h : Nat),
      Q_skel p a b tot s y h ≤ Q_skel (fun _ => 1 / 2) a b tot s y 0
  | 0, s, y, h => by
    simp only [Q_skel]
    split
    · have ⟨h0, h1⟩ := hp 0
      have hpow : rpow (1 - 2 * p 0) h ≤ 1 := by
        induction h with
        | zero => simp only [rpow]; exact Rat.le_refl
        | succ h ih =>
          simp only [rpow]
          have hnn := rpow_nonneg (show 0 ≤ 1 - 2 * p 0 by grind only) h
          have hmul := rat_mul_le_mul_of_nonneg_left hnn (show 1 - 2 * p 0 ≤ 1 by grind only)
          grind only
      have h2p : 0 ≤ 2 * p 0 := by grind only
      have hmul := rat_mul_le_mul_of_nonneg_left h2p hpow
      have hhalf : (2 : Rat) * (1 / 2) * rpow (1 - 2 * (1 / 2)) 0 = 1 := by simp only [rpow]; grind only
      rw [hhalf]; grind only
    · exact Rat.le_refl
  | tot + 1, s, y, h => by
    simp only [Q_skel]
    split
    · have ⟨h0, h1⟩ := hp y
      -- On RHS, finSum 1 at g = 0 has (2 * (1/2)) * rpow 0 0 = 1!
      have hrhs_eq : finSum 1 (fun g =>
          (2 * ((1 : Rat) / 2)) * rpow (1 - 2 * ((1 : Rat) / 2)) g *
            ((if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) (0 - g) else 0) +
             (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) (0 - g) else 0) +
             (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a (0 - g) else 0) +
             (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b (0 - g) else 0))) =
          (if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) 0 else 0) +
          (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) 0 else 0) +
          (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a 0 else 0) +
          (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b 0 else 0) := by
        simp only [finSum, Nat.sub_zero, rpow]; grind only
      rw [hrhs_eq]
      let B : Rat :=
        (if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) 0 else 0) +
        (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) 0 else 0) +
        (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a 0 else 0) +
        (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b 0 else 0)
      have hB_nn : 0 ≤ B := by
        have hph : ∀ _ : Int, (0 : Rat) ≤ (1 / 2 : Rat) ∧ (1 / 2 : Rat) ≤ 1 / 2 := fun _ => by grind only
        have ha : 0 ≤ (if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) 0 else 0) := by
          split
          · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg _ hph a b tot (s - 1) (y - 1) 0)
          · exact Rat.le_refl
        have hb : 0 ≤ (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) 0 else 0) := by
          split
          · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg _ hph a b tot (s - 1) (y + 1) 0)
          · exact Rat.le_refl
        have hc : 0 ≤ (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a 0 else 0) := by
          split
          · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg _ hph a b tot s a 0)
          · exact Rat.le_refl
        have hd : 0 ≤ (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b 0 else 0) := by
          split
          · exact rat_mul_nonneg (by grind only) (Q_skel_nonneg _ hph a b tot s b 0)
          · exact Rat.le_refl
        grind only
      have hle_sum : finSum (h + 1) (fun g =>
          (2 * p y) * rpow (1 - 2 * p y) g *
            ((if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel p a b tot (s - 1) (y - 1) (h - g) else 0) +
             (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel p a b tot (s - 1) (y + 1) (h - g) else 0) +
             (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel p a b tot s a (h - g) else 0) +
             (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel p a b tot s b (h - g) else 0))) ≤
          finSum (h + 1) (fun g => (2 * p y) * rpow (1 - 2 * p y) g * B) := by
        apply finSum_le; intro g _
        have hgp_nn : 0 ≤ (2 * p y) * rpow (1 - 2 * p y) g :=
          rat_mul_nonneg (by grind only) (rpow_nonneg (by grind only) g)
        apply rat_mul_le_mul_of_nonneg_left hgp_nn
        have h1' : (if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel p a b tot (s - 1) (y - 1) (h - g) else 0) ≤
                   (if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) 0 else 0) := by
          split
          · exact rat_mul_le_mul_of_nonneg_left (by grind only) (Q_skel_le_half p hp a b tot (s - 1) (y - 1) (h - g))
          · exact Rat.le_refl
        have h2' : (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel p a b tot (s - 1) (y + 1) (h - g) else 0) ≤
                   (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) 0 else 0) := by
          split
          · exact rat_mul_le_mul_of_nonneg_left (by grind only) (Q_skel_le_half p hp a b tot (s - 1) (y + 1) (h - g))
          · exact Rat.le_refl
        have h3' : (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel p a b tot s a (h - g) else 0) ≤
                   (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a 0 else 0) := by
          split
          · exact rat_mul_le_mul_of_nonneg_left (by grind only) (Q_skel_le_half p hp a b tot s a (h - g))
          · exact Rat.le_refl
        have h4' : (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel p a b tot s b (h - g) else 0) ≤
                   (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b 0 else 0) := by
          split
          · exact rat_mul_le_mul_of_nonneg_left (by grind only) (Q_skel_le_half p hp a b tot s b (h - g))
          · exact Rat.le_refl
        grind only
      have hfac := finSum_mul_right (h + 1) B (fun g => (2 * p y) * rpow (1 - 2 * p y) g)
      rw [hfac] at hle_sum
      have hsum1 := geomProb_finSum_le_one (p y) h0 h1 (h + 1)
      have hmul := rat_mul_le_mul_of_nonneg_right hB_nn hsum1
      grind only
    · exact Rat.le_refl

/-- For p_flag(y) = if a ≤ y ∧ y ≤ b then 1/4 else 1/2, Q_skel factors cleanly as
    Q_skel p_flag a b tot s y h = Q_skel (fun _ => 1/2) a b tot s y 0 * geomSumProb (replicate (tot + 1) (1/4)) h! -/
def pFlag (a b : Int) (y : Int) : Rat :=
  if a ≤ y ∧ y ≤ b then 1 / 4 else 1 / 2

theorem Q_skel_pFlag_eq (a b : Int) (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∀ (tot s : Nat) (y : Int) (h : Nat),
      Q_skel (pFlag a b) a b tot s y h =
      Q_skel (fun _ => 1 / 2) a b tot s y 0 * geomSumProb (List.replicate (tot + 1) (1 / 4)) h
  | 0, s, y, h => by
    simp only [Q_skel, List.replicate, geomSumProb, pFlag, ha, hb, and_self, ite_true]
    -- geomSumProb [1/4] h = finSum (h+1) (fun g => (1/2)*(1/2)^g * (if h - g = 0 then 1 else 0)) = (1/2)*(1/2)^h
    have hg1 : finSum (h + 1) (fun g => (2 * ((1 : Rat) / 4)) * rpow (1 - 2 * ((1 : Rat) / 4)) g * (if h - g = 0 then (1 : Rat) else 0)) =
               (2 * ((1 : Rat) / 4)) * rpow (1 - 2 * ((1 : Rat) / 4)) h := by
      rw [finSum_succ]
      have hz : finSum h (fun g => (2 * ((1 : Rat) / 4)) * rpow (1 - 2 * ((1 : Rat) / 4)) g * (if h - g = 0 then (1 : Rat) else 0)) = 0 :=
        finSum_eq_zero (fun g hg => by
          have hne : h - g ≠ 0 := by omega
          simp only [hne, ite_false]; grind only)
      rw [hz, Nat.sub_self]; simp only [ite_true]; grind only
    rw [hg1]
    by_cases hc : s = 0 ∧ y = 0
    · simp only [hc, ite_true, rpow]; grind only
    · simp only [hc, ite_false]; grind only
  | tot + 1, s, y, h => by
    simp only [Q_skel]
    by_cases hy : a ≤ y ∧ y ≤ b
    · simp only [hy, ite_true, pFlag]
      have hrhs_q : finSum 1 (fun g =>
          (2 * ((1 : Rat) / 2)) * rpow (1 - 2 * ((1 : Rat) / 2)) g *
            ((if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) (0 - g) else 0) +
             (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) (0 - g) else 0) +
             (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a (0 - g) else 0) +
             (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b (0 - g) else 0))) =
          (if 1 ≤ s ∧ a ≤ y - 1 then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y - 1) 0 else 0) +
          (if 1 ≤ s ∧ y + 1 ≤ b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot (s - 1) (y + 1) 0 else 0) +
          (if s ≤ tot ∧ y = a then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s a 0 else 0) +
          (if s ≤ tot ∧ y = b then 1 / 2 * Q_skel (fun _ => 1 / 2) a b tot s b 0 else 0) := by
        simp only [finSum, Nat.sub_zero, rpow]; grind only
      rw [hrhs_q]
      have hrep : List.replicate (tot + 1 + 1) ((1 : Rat) / 4) = ((1 : Rat) / 4) :: List.replicate (tot + 1) (1 / 4) := rfl
      rw [hrep]; simp only [geomSumProb, ← finSum_mul_left]
      apply finSum_congr; intro g _
      rw [Q_skel_pFlag_eq a b ha hb tot (s - 1) (y - 1) (h - g),
          Q_skel_pFlag_eq a b ha hb tot (s - 1) (y + 1) (h - g),
          Q_skel_pFlag_eq a b ha hb tot s a (h - g),
          Q_skel_pFlag_eq a b ha hb tot s b (h - g)]
      split <;> split <;> split <;> split <;> grind only
    · simp only [hy, ite_false]; grind only

/-- Number of visits of path w to the interval [a, b]. -/
def intVisits (a b : Int) (w : List Bool) : Nat :=
  ((visitPos w).filter (fun x => decide (a ≤ x ∧ x ≤ b))).length

/-- Exact path-space representation of intVisits:
    intVisits a b w = sum_{k=0}^{(b - a).toNat} locTime w (a + k). -/
theorem intVisits_eq_finSum (a b : Int) (hab : a ≤ b) (w : List Bool) :
    (intVisits a b w : Rat) = finSum ((b - a).toNat + 1) (fun k => (locTime w (a + (k : Int)) : Rat)) := by
  simp only [intVisits, locTime]
  induction (visitPos w) with
  | nil =>
    simp only [List.filter, List.length]
    symm; exact finSum_eq_zero (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.filter]
    by_cases hx : a ≤ x ∧ x ≤ b
    · simp only [hx, and_self, decide_true, List.length]
      have hidx : ∃ k0, k0 < (b - a).toNat + 1 ∧ a + (k0 : Int) = x := ⟨(x - a).toNat, by omega, by omega⟩
      obtain ⟨k0, hk0_lt, hk0_eq⟩ := hidx
      have hsplit : finSum ((b - a).toNat + 1) (fun k => (((if x = a + (k : Int) then x :: xs.filter (fun y => decide (y = a + (k : Int)))
          else xs.filter (fun y => decide (y = a + (k : Int)))).length : Nat) : Rat)) =
          finSum ((b - a).toNat + 1) (fun k => if k = k0 then (1 : Rat) else 0) +
          finSum ((b - a).toNat + 1) (fun k => ((xs.filter (fun y => decide (y = a + (k : Int)))).length : Rat)) := by
        rw [← finSum_add]
        apply finSum_congr; intro k _
        by_cases hkk : k = k0
        · subst hkk
          have heq : x = a + (k : Int) := hk0_eq.symm
          simp only [heq, ite_true, List.length]; grind only
        · have hne : x ≠ a + (k : Int) := by omega
          simp only [hkk, hne, ite_false]; grind only
      have hone : finSum ((b - a).toNat + 1) (fun k => if k = k0 then (1 : Rat) else 0) = 1 := by
        have hs : ∀ M, k0 < M → finSum M (fun k => if k = k0 then (1 : Rat) else 0) = 1 := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ihM =>
            rw [finSum_succ]
            by_cases heq : M = k0
            · subst heq
              rw [finSum_eq_zero (fun k hk => by simp [show k ≠ M by omega])]; simp; grind only
            · rw [ihM (by omega)]; simp [heq]; grind only
        exact hs _ hk0_lt
      have hcast : (((xs.filter (fun x => decide (a ≤ x ∧ x ≤ b))).length + 1 : Nat) : Rat) =
                   ((xs.filter (fun x => decide (a ≤ x ∧ x ≤ b))).length : Rat) + 1 := by grind only
      rw [hcast, ih, Rat.add_comm]
      symm
      rw [← hone, ← hsplit]
      apply finSum_congr; intro k _
      by_cases h : x = a + (k : Int) <;> simp [h]
    · simp only [hx, decide_false]
      rw [ih]
      apply finSum_congr; intro k hk
      have hne : x ≠ a + (k : Int) := by omega
      simp [hne]

/-- For pFlag a b, filtering (visitPos w).map (pFlag a b) for ≠ 1/2 yields exactly
    List.replicate (intVisits a b w) (1 / 4)! -/
theorem filter_pFlag_eq_replicate (a b : Int) (w : List Bool) :
    ((visitPos w).map (pFlag a b)).filter (fun q => decide (q ≠ 1 / 2)) =
    List.replicate (intVisits a b w) (1 / 4) := by
  simp only [intVisits]
  induction (visitPos w) with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, List.filter, pFlag]
    by_cases hx : a ≤ x ∧ x ≤ b
    · have hne : ((1 : Rat) / 4) ≠ (1 : Rat) / 2 := by grind only
      simp only [hx, and_self, ite_true, decide_true, hne, ne_eq, not_false_eq_true, List.length, List.replicate]
      rw [ih]
    · simp only [hx, ite_false, decide_false, ne_eq, not_true_eq_false]
      exact ih

/-- For any tot ≥ 31 and any M_cap ≥ 4 * (tot + 1) + 64,
    sum_{h = (tot+1)/2}^{M_cap - 1} geomSumProb (replicate (tot+1) (1/4)) h ≥ 1/2!
    (More simply: for any T0 ≥ 32, tot ≥ T0, M_cap ≥ 4 * (tot + 1) + 64:
     finSum M_cap (fun h => if T0 / 2 ≤ h then geomSumProb (replicate (tot+1) (1/4)) h else 0) ≥ 1/2!) -/
theorem geomSumProb_quarter_mid_ge_half (tot T0 M_cap : Nat)
    (hT0 : 32 ≤ T0) (htot : T0 ≤ tot) (hM : 4 * (tot + 1) + 64 ≤ M_cap) :
    (1 / 2 : Rat) ≤
    finSum M_cap (fun h => if T0 / 2 ≤ h then geomSumProb (List.replicate (tot + 1) (1 / 4)) h else 0) := by
  let ps := List.replicate (tot + 1) ((1 : Rat) / 4)
  have hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2 := by
    intro p hp; rw [List.mem_replicate] at hp; rw [hp.2]; grind only
  have hmean : geomMean ps = ((tot + 1 : Nat) : Rat) := by
    have hm : ∀ n : Nat, geomMean (List.replicate n ((1 : Rat) / 4)) = (n : Rat) := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn =>
        have h1 : geomMean (List.replicate (n + 1) ((1 : Rat) / 4)) =
                  (1 - 2 * ((1 : Rat) / 4)) / (2 * ((1 : Rat) / 4)) + geomMean (List.replicate n ((1 : Rat) / 4)) := rfl
        rw [h1, ihn]; grind only
    exact hm (tot + 1)
  have hvar : geomVar ps = 2 * ((tot + 1 : Nat) : Rat) := by
    have hv : ∀ n : Nat, geomVar (List.replicate n ((1 : Rat) / 4)) = 2 * (n : Rat) := by
      intro n; induction n with
      | zero => simp [List.replicate, geomVar, listSum]
      | succ n ihn =>
        have h1 : geomVar (List.replicate (n + 1) ((1 : Rat) / 4)) =
                  (1 - 2 * ((1 : Rat) / 4)) / (4 * ((1 : Rat) / 4) * ((1 : Rat) / 4)) + geomVar (List.replicate n ((1 : Rat) / 4)) := rfl
        rw [h1, ihn]; grind only
    exact hv (tot + 1)
  -- 1) Total mass up to M_cap is 1 - geomTail ps M_cap ≥ 3/4 (by Markov: M_cap * geomTail ≤ geomMean = tot + 1):
  have htail_le : geomTail ps M_cap ≤ 1 / 4 := by
    -- Actually use geomTail_le_of_first: for any K, finSum K (geomSumProb ps) - finSum M_cap (geomSumProb ps) ≤ geomMean / M_cap!
    -- Or even simpler: use geomSumProb_first_le! For every h ≥ M_cap, M_cap * g(h) ≤ h * g(h).
    -- Wait: geomTail ps M_cap = 1 - finSum M_cap (geomSumProb ps)!
    -- Let's use geomTail_exp_bound with t = 5/4 (check: (5/4)*(1 - 1/2) = 5/8 ≤ 3/4 = 1 - 1/4)!
    -- No, even simpler: by Chebyshev on finSum M_cap (geomSumProb ps) = 1 - geomTail ps M_cap,
    -- Wait: geomTail ps M_cap = 1 - finSum M_cap (geomSumProb ps) by definition!
    -- Wait: let's prove 1 - finSum M_cap (geomSumProb ps) ≤ 1/4 via geomTail_exp_bound with t = 3/2?
    -- Check t = 3/2: (3/2) * (1 - 2*(1/4)) = 3/4 ≤ 3/4 = 1 - 1/4! YES!! t = 3/2 WORKS!
    -- And (3/2)^4 = 81/16 > 5 > 2, so 2^(tot+1) / (3/2)^(4*(tot+1) + 64) ≤ (2/5)^(tot+1) * (2/3)^64 ≤ 1/4!!
    have ht : (1 : Rat) < 3 / 2 := by grind only
    have hps_t : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2 ∧ (3 / 2 : Rat) * (1 - 2 * p) ≤ 1 - p := by
      intro p hp; rw [List.mem_replicate] at hp; rw [hp.2]; grind only
    have hexp := geomTail_exp_bound ps (3 / 2) ht hps_t M_cap
    have hlen : ps.length = tot + 1 := List.length_replicate ..
    rw [hlen] at hexp
    -- Show rpow 2 (tot + 1) / rpow (3 / 2) M_cap ≤ 1 / 4, i.e., 4 * rpow 2 (tot + 1) ≤ rpow (3 / 2) M_cap!
    have hpow_mono : ∀ (x : Rat) (a b : Nat), 1 ≤ x → a ≤ b → rpow x a ≤ rpow x b := by
      intro x a b hx hab
      have hstep : ∀ d, rpow x a ≤ rpow x (a + d) := by
        intro d; induction d with
        | zero => simp only [Nat.add_zero]; exact Rat.le_refl
        | succ d ihd =>
          have h1 : a + (d + 1) = (a + d) + 1 := by omega
          rw [h1]; simp only [rpow]
          have hnn := rpow_nonneg (by grind only : (0 : Rat) ≤ x) (a + d)
          have hmul := rat_mul_le_mul_of_nonneg_left hnn hx
          grind only
      have heq : b = a + (b - a) := by omega
      rw [heq]; exact hstep (b - a)
    have hpow_add : ∀ (x : Rat) (a b : Nat), rpow x (a + b) = rpow x a * rpow x b := by
      intro x a b; induction b with
      | zero => simp [rpow]
      | succ b ihb => rw [show a + (b + 1) = (a + b) + 1 by omega]; simp only [rpow, ihb]; grind only
    have h34_eq : rpow ((3 : Rat) / 2) 4 = 81 / 16 := by simp only [rpow]; grind only
    have h4pow : ∀ n, rpow 2 n ≤ rpow (3 / 2) (4 * n) := by
      intro n; induction n with
      | zero => simp [rpow]
      | succ n ihn =>
        have h4s : 4 * (n + 1) = 4 * n + 4 := by omega
        rw [h4s, hpow_add]; simp only [rpow]
        have h34 : (2 : Rat) ≤ rpow (3 / 2) 4 := by rw [h34_eq]; grind only
        have h34_nn : (0 : Rat) ≤ rpow (3 / 2) 4 := by rw [h34_eq]; grind only
        have hnn := rpow_nonneg (show (0 : Rat) ≤ 2 by grind only) n
        have h1 := rat_mul_le_mul_of_nonneg_right h34_nn ihn
        have h2 := rat_mul_le_mul_of_nonneg_left hnn h34
        grind only
    have h64 : (4 : Rat) ≤ rpow (3 / 2) 64 := by
      have h4 : (4 : Rat) ≤ rpow (3 / 2) 4 := by rw [h34_eq]; grind only
      exact Rat.le_trans h4 (hpow_mono (3 / 2) 4 64 (by grind only) (by omega))
    have hge1 := hpow_mono (3 / 2) (4 * (tot + 1) + 64) M_cap (by grind only) hM
    rw [hpow_add] at hge1
    have hge2 : 4 * rpow 2 (tot + 1) ≤ rpow (3 / 2) M_cap := by
      have hnn := rpow_nonneg (show (0 : Rat) ≤ 2 by grind only) (tot + 1)
      have h1 := rat_mul_le_mul_of_nonneg_right (show (0 : Rat) ≤ 4 by grind only) (h4pow (tot + 1))
      have h2 := rat_mul_le_mul_of_nonneg_left (rpow_nonneg (show (0 : Rat) ≤ 3 / 2 by grind only) (4 * (tot + 1))) h64
      grind only
    have hpos := rpow_pos (show (0 : Rat) < 3 / 2 by grind only) M_cap
    have hdiv : rpow 2 (tot + 1) / rpow (3 / 2) M_cap ≤ 1 / 4 := by
      rw [rat_div_le_iff hpos]; grind only
    exact Rat.le_trans hexp hdiv
  -- 2) Lower tail finSum (T0 / 2) (geomSumProb ps) ≤ 1/4 by Chebyshev (geomSumProb_second_central_le)!
  have hlow_le : finSum (T0 / 2) (geomSumProb ps) ≤ 1 / 4 := by
    have hcheb := geomSumProb_second_central_le ps hps (T0 / 2)
    rw [hmean, hvar] at hcheb
    -- For every h < T0 / 2: (tot + 1) - h ≥ (tot + 1) / 2, so ((h - (tot+1)))^2 ≥ ((tot + 1) / 2)^2!
    have hsq_ge : ∀ h, h < T0 / 2 →
        (((tot + 1 : Nat) : Rat) / 2) * (((tot + 1 : Nat) : Rat) / 2) * geomSumProb ps h ≤
        ((h : Rat) - ((tot + 1 : Nat) : Rat)) * ((h : Rat) - ((tot + 1 : Nat) : Rat)) * geomSumProb ps h := by
      intro h hh
      apply rat_mul_le_mul_of_nonneg_right (geomSumProb_nonneg ps hps h)
      have hdiff : ((tot + 1 : Nat) : Rat) / 2 ≤ ((tot + 1 : Nat) : Rat) - (h : Rat) := by
        have hnat : 2 * h ≤ tot + 1 := by omega
        have hR := natCast_le hnat
        have h2h : ((2 * h : Nat) : Rat) = 2 * (h : Rat) := by grind only
        rw [h2h] at hR; grind only
      have hnn : (0 : Rat) ≤ ((tot + 1 : Nat) : Rat) / 2 := by
        have := natCast_le (Nat.zero_le (tot + 1)); grind only
      have h1 := rat_mul_le_mul_of_nonneg_left hnn hdiff
      have h2 := rat_mul_le_mul_of_nonneg_right (by grind only : (0 : Rat) ≤ ((tot + 1 : Nat) : Rat) - (h : Rat)) hdiff
      grind only
    have hsum_le : (((tot + 1 : Nat) : Rat) / 2) * (((tot + 1 : Nat) : Rat) / 2) * finSum (T0 / 2) (geomSumProb ps) ≤
                   2 * ((tot + 1 : Nat) : Rat) := by
      rw [← finSum_mul_left]
      exact Rat.le_trans (finSum_le hsq_ge) hcheb
    have ht_pos : (0 : Rat) < ((tot + 1 : Nat) : Rat) := natCast_pos (by omega)
    have h32 : (32 : Rat) ≤ ((tot + 1 : Nat) : Rat) := natCast_le (show 32 ≤ tot + 1 by omega)
    have hS_nn : 0 ≤ finSum (T0 / 2) (geomSumProb ps) := finSum_nonneg (fun h _ => geomSumProb_nonneg ps hps h)
    have h8 : ((tot + 1 : Nat) : Rat) * finSum (T0 / 2) (geomSumProb ps) ≤ 8 := by
      have hmul : ((tot + 1 : Nat) : Rat) * (((tot + 1 : Nat) : Rat) * finSum (T0 / 2) (geomSumProb ps)) ≤
                  ((tot + 1 : Nat) : Rat) * 8 := by grind only
      have hi := rat_inv_pos ht_pos
      have hi_nn : (0 : Rat) ≤ (((tot + 1 : Nat) : Rat))⁻¹ := by grind only
      have hcancel := rat_mul_le_mul_of_nonneg_left hi_nn hmul
      have hne : ((tot + 1 : Nat) : Rat) ≠ 0 := by grind only
      grind only
    have h32S := rat_mul_le_mul_of_nonneg_right hS_nn h32
    grind only
  -- 3) Combine: finSum M_cap (if T0/2 ≤ h then g h else 0) = finSum M_cap g - finSum (T0/2) g
  --    = (1 - geomTail ps M_cap) - finSum (T0/2) g ≥ 3/4 - 1/4 = 1/2!
  have hsplit : finSum M_cap (fun h => if T0 / 2 ≤ h then geomSumProb ps h else 0) =
                finSum M_cap (geomSumProb ps) - finSum (T0 / 2) (geomSumProb ps) := by
    have hadd : finSum M_cap (fun h => if T0 / 2 ≤ h then geomSumProb ps h else 0) +
                finSum (T0 / 2) (geomSumProb ps) = finSum M_cap (geomSumProb ps) := by
      have hpad : finSum (T0 / 2) (geomSumProb ps) =
                  finSum M_cap (fun h => if h < T0 / 2 then geomSumProb ps h else 0) := by
        have hp : ∀ M, T0 / 2 ≤ M →
            finSum (T0 / 2) (geomSumProb ps) = finSum M (fun h => if h < T0 / 2 then geomSumProb ps h else 0) := by
          intro M hM'; induction M with
          | zero =>
            have h0 : T0 / 2 = 0 := by omega
            rw [h0]; rfl
          | succ M ihM =>
            by_cases hle : T0 / 2 ≤ M
            · rw [finSum_succ M, ← ihM hle]; simp [show ¬(M < T0 / 2) by omega]; grind only
            · have heq : M + 1 = T0 / 2 := by omega
              rw [heq]; apply finSum_congr; intro h hh; simp [hh]
        exact hp M_cap (by omega)
      rw [hpad, ← finSum_add]
      apply finSum_congr; intro h _
      by_cases hc : T0 / 2 ≤ h
      · have hnot : ¬(h < T0 / 2) := by omega
        simp only [hc, hnot, ite_true, ite_false]; grind only
      · have hlt : h < T0 / 2 := by omega
        simp only [hc, hlt, ite_true, ite_false]; grind only
    grind only
  rw [hsplit]
  have hgt_def : geomTail ps M_cap = 1 - finSum M_cap (geomSumProb ps) := rfl
  grind only

/-- Key Q_skel large-(s + E) tail bound:
    for ANY p with 0 ≤ p y ≤ 1/2, a ≤ 0 ≤ b, r : Nat, h : Nat, and T0 ≥ 32:
    sum_{s ≤ 2r, s even} sum_{E ≤ r - s/2, T0 ≤ s + E} Q_skel p a b (s + E) s 0 h * phi_fps E (r - s/2)
    ≤ 2 * (1 / 2^(2r)) * sum_{w ∈ allPaths (2r), endPos w = 0} geomTail (replicate (intVisits a b w) (1/4)) (T0 / 2)! -/
theorem Q_skel_large_tot_tail (p : Int → Rat) (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1 / 2)
    (a b : Int) (ha : a ≤ 0) (hb : 0 ≤ b) (r h T0 : Nat) (hT0 : 32 ≤ T0) :
    finSum (2 * r + 1) (fun s =>
      if (2 * r - s) % 2 = 0 then
        finSum ((2 * r - s) / 2 + 1) (fun E =>
          if T0 ≤ s + E then Q_skel p a b (s + E) s 0 h * phi_fps E ((2 * r - s) / 2) else 0)
      else 0) ≤
    2 * ((1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w =>
      if endPos w = 0 then geomTail (List.replicate (intVisits a b w) (1 / 4)) (T0 / 2) else 0))) := by
  let M_cap : Nat := 4 * (2 * r + 1) + 64
  -- Step 1: Bound Q_skel p ... h by Q_skel half ... 0, then by 2 * finSum M_cap (if T0/2 ≤ h' then Q_skel pFlag ... h' else 0)!
  have h1 : finSum (2 * r + 1) (fun s =>
      if (2 * r - s) % 2 = 0 then
        finSum ((2 * r - s) / 2 + 1) (fun E =>
          if T0 ≤ s + E then Q_skel p a b (s + E) s 0 h * phi_fps E ((2 * r - s) / 2) else 0)
      else 0) ≤
      2 * finSum M_cap (fun h' =>
        if T0 / 2 ≤ h' then P_vert (pFlag a b) (2 * r) 0 h' else 0) := by
    have hpf_out : ∀ y, y < a ∨ b < y → pFlag a b y = 1 / 2 := by
      intro y hy
      simp only [pFlag]
      have hnot : ¬(a ≤ y ∧ y ≤ b) := by omega
      simp only [hnot, ite_false]
    have hpf_in : ∀ y, 0 ≤ pFlag a b y ∧ pFlag a b y ≤ 1 / 2 := by
      intro y; simp only [pFlag]; split <;> grind only
    have hhalf_in : ∀ _ : Int, (0 : Rat) ≤ 1 / 2 ∧ (1 / 2 : Rat) ≤ 1 / 2 := fun _ => by grind only
    -- Rewrite RHS using P_vert_eq_Q_skel and swap finSum M_cap inside!
    have hrhs_swap : finSum M_cap (fun h' => if T0 / 2 ≤ h' then P_vert (pFlag a b) (2 * r) 0 h' else 0) =
        finSum (2 * r + 1) (fun s =>
          if (2 * r - s) % 2 = 0 then
            finSum ((2 * r - s) / 2 + 1) (fun E =>
              (Q_skel (fun _ => 1 / 2) a b (s + E) s 0 0 *
               finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb (List.replicate (s + E + 1) (1 / 4)) h' else 0)) *
              phi_fps E ((2 * r - s) / 2))
          else 0) := by
      have hc : finSum M_cap (fun h' => if T0 / 2 ≤ h' then P_vert (pFlag a b) (2 * r) 0 h' else 0) =
                finSum M_cap (fun h' => finSum (2 * r + 1) (fun s =>
                  if (2 * r - s) % 2 = 0 then
                    finSum ((2 * r - s) / 2 + 1) (fun E =>
                      (if T0 / 2 ≤ h' then Q_skel (pFlag a b) a b (s + E) s 0 h' else 0) * phi_fps E ((2 * r - s) / 2))
                  else 0)) := by
        apply finSum_congr; intro h' _
        by_cases hh : T0 / 2 ≤ h'
        · simp only [hh, ite_true]
          exact P_vert_eq_Q_skel (pFlag a b) a b ha hb hpf_out (2 * r) 0 h' ha hb
        · simp only [hh, ite_false]
          symm; apply finSum_eq_zero; intro s _
          split
          · exact finSum_eq_zero (fun _ _ => by grind only)
          · rfl
      rw [hc, finSum_swap]
      apply finSum_congr; intro s _
      by_cases hpar : (2 * r - s) % 2 = 0
      · simp only [hpar, ite_true]
        rw [finSum_swap]
        apply finSum_congr; intro E _
        rw [finSum_mul_right]
        congr 1
        rw [← finSum_mul_left]
        apply finSum_congr; intro h' _
        by_cases hh : T0 / 2 ≤ h'
        · simp only [hh, ite_true, Q_skel_pFlag_eq a b ha hb]
        · simp only [hh, ite_false]; grind only
      · simp only [hpar, ite_false]
        exact finSum_eq_zero (fun _ _ => rfl)
    rw [hrhs_swap, ← finSum_mul_left]
    apply finSum_le; intro s hs
    by_cases hpar : (2 * r - s) % 2 = 0
    · simp only [hpar, ite_true, ← finSum_mul_left]
      apply finSum_le; intro E hE
      have hphi_nn := phi_fps_nonneg E ((2 * r - s) / 2)
      have hQ_nn := Q_skel_nonneg (fun _ => 1 / 2) hhalf_in a b (s + E) s 0 0
      rw [finSum_mul_left]
      by_cases htot : T0 ≤ s + E
      · simp only [htot, ite_true]
        have hmid := geomSumProb_quarter_mid_ge_half (s + E) T0 M_cap hT0 htot (by simp only [M_cap]; omega)
        have hqle := Q_skel_le_half p hp a b (s + E) s 0 h
        have h2mid : 1 ≤ 2 * finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb (List.replicate (s + E + 1) (1 / 4)) h' else 0) := by grind only
        have hm1 := rat_mul_le_mul_of_nonneg_left hQ_nn h2mid
        have hm2 := Rat.le_trans hqle (by grind only : Q_skel (fun _ => 1 / 2) a b (s + E) s 0 0 ≤
            2 * (Q_skel (fun _ => 1 / 2) a b (s + E) s 0 0 *
                 finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb (List.replicate (s + E + 1) (1 / 4)) h' else 0)))
        have hm3 := rat_mul_le_mul_of_nonneg_right hphi_nn hm2
        grind only
      · simp only [htot, ite_false]
        have hsum_nn : 0 ≤ finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb (List.replicate (s + E + 1) (1 / 4)) h' else 0) :=
          finSum_nonneg (fun h' _ => by
            split
            · exact geomSumProb_nonneg _ (fun q hq => by rw [List.mem_replicate] at hq; rw [hq.2]; grind only) h'
            · exact Rat.le_refl)
        have h2_nn : (0 : Rat) ≤ 2 := by grind only
        exact rat_mul_nonneg h2_nn (rat_mul_nonneg (rat_mul_nonneg hQ_nn hsum_nn) hphi_nn)
    · simp only [hpar, ite_false]; grind only
  -- Step 2: Bound finSum M_cap (if T0/2 ≤ h' then P_vert (pFlag a b) (2r) 0 h' else 0) via P_vert_eq_path_sum!
  have h2 : finSum M_cap (fun h' => if T0 / 2 ≤ h' then P_vert (pFlag a b) (2 * r) 0 h' else 0) ≤
            (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w =>
              if endPos w = 0 then geomTail (List.replicate (intVisits a b w) (1 / 4)) (T0 / 2) else 0)) := by
    have hps_eq : finSum M_cap (fun h' => if T0 / 2 ≤ h' then P_vert (pFlag a b) (2 * r) 0 h' else 0) =
        (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w =>
          if endPos w = 0 then
            finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb (List.replicate (intVisits a b w) (1 / 4)) h' else 0)
          else 0)) := by
      have hc : finSum M_cap (fun h' => if T0 / 2 ≤ h' then P_vert (pFlag a b) (2 * r) 0 h' else 0) =
                finSum M_cap (fun h' => (1 / rpow 2 (2 * r)) * listSum ((allPaths (2 * r)).map (fun w =>
                  if endPos w = 0 then
                    (if T0 / 2 ≤ h' then geomSumProb (List.replicate (intVisits a b w) (1 / 4)) h' else 0)
                  else 0))) := by
        apply finSum_congr; intro h' _
        by_cases hh : T0 / 2 ≤ h'
        · simp only [hh, ite_true, P_vert_eq_path_sum]
          congr 1; apply listSum_congr; intro w _
          by_cases he : endPos w = 0
          · simp only [he, ite_true]
            rw [geomSumProb_filter_ne_half, filter_pFlag_eq_replicate]
          · simp only [he, ite_false]
        · simp only [hh, ite_false]
          have hz : listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then (0 : Rat) else 0)) = 0 :=
            listSum_eq_zero _ _ (fun w _ => by split <;> rfl)
          rw [hz]; grind only
      rw [hc, finSum_mul_left, ← listSum_finSum_swap]
      congr 1; apply listSum_congr; intro w _
      by_cases he : endPos w = 0
      · simp only [he, ite_true]
      · simp only [he, ite_false]; exact finSum_eq_zero (fun _ _ => rfl)
    rw [hps_eq]
    have hpow_nn : (0 : Rat) ≤ 1 / rpow 2 (2 * r) := by
      have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
      have hi := rat_inv_pos this
      grind only
    apply rat_mul_le_mul_of_nonneg_left hpow_nn
    apply listSum_le; intro w _
    by_cases he : endPos w = 0
    · simp only [he, ite_true]
      let ps := List.replicate (intVisits a b w) ((1 : Rat) / 4)
      have hps : ∀ p ∈ ps, 0 < p ∧ p ≤ (1 : Rat) / 2 := by
        intro q hq; rw [List.mem_replicate] at hq; rw [hq.2]; grind only
      -- finSum M_cap (if T0/2 ≤ h' then g h' else 0) = finSum M_cap g - finSum (T0/2) g ≤ 1 - finSum (T0/2) g = geomTail ps (T0/2)!
      have hsub : finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb ps h' else 0) ≤
                  1 - finSum (T0 / 2) (geomSumProb ps) := by
        by_cases hTM : T0 / 2 ≤ M_cap
        · have hpad : finSum (T0 / 2) (geomSumProb ps) =
                      finSum M_cap (fun h' => if h' < T0 / 2 then geomSumProb ps h' else 0) := by
            have hp : ∀ M, T0 / 2 ≤ M →
                finSum (T0 / 2) (geomSumProb ps) = finSum M (fun h' => if h' < T0 / 2 then geomSumProb ps h' else 0) := by
              intro M hM'; induction M with
              | zero =>
                have h0 : T0 / 2 = 0 := by omega
                rw [h0]; rfl
              | succ M ihM =>
                by_cases hle : T0 / 2 ≤ M
                · rw [finSum_succ M, ← ihM hle]; simp [show ¬(M < T0 / 2) by omega]; grind only
                · have heq : M + 1 = T0 / 2 := by omega
                  rw [heq]; apply finSum_congr; intro h' hh'; simp [hh']
            exact hp M_cap hTM
          have hsum_eq : finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb ps h' else 0) +
                         finSum (T0 / 2) (geomSumProb ps) = finSum M_cap (geomSumProb ps) := by
            rw [hpad, ← finSum_add]
            apply finSum_congr; intro h' _
            by_cases hc : T0 / 2 ≤ h'
            · simp only [hc, show ¬(h' < T0 / 2) by omega, ite_true, ite_false]; grind only
            · simp only [hc, show h' < T0 / 2 by omega, ite_true, ite_false]; grind only
          have hle1 : finSum M_cap (geomSumProb ps) ≤ 1 := by
            have := geomTail_nonneg ps hps M_cap
            have hdef : geomTail ps M_cap = 1 - finSum M_cap (geomSumProb ps) := rfl
            grind only
          grind only
        · have hz : finSum M_cap (fun h' => if T0 / 2 ≤ h' then geomSumProb ps h' else 0) = 0 :=
            finSum_eq_zero (fun h' hh' => by simp [show ¬(T0 / 2 ≤ h') by omega])
          rw [hz]
          exact geomTail_nonneg ps hps (T0 / 2)
      exact hsub
    · simp only [he, ite_false]; exact Rat.le_refl
  exact Rat.le_trans h1 (rat_mul_le_mul_of_nonneg_left (by grind only) h2)

/-! ## Section 6B: K-Comb Parameters, Path Tail Bounds, and Freezing r = N - m ↦ N -/

/-- Minimum vertical step probability on K.B (bounded in (0, 1/2)). -/
def listMinRat (f : Int → Rat) : List Int → Rat
  | [] => 1 / 2
  | [x] => f x
  | x :: y :: rest =>
    let m := listMinRat f (y :: rest)
    if f x ≤ m then f x else m

def KComb_pMin (K : KComb) : Rat := listMinRat K.p K.B

theorem KComb_pMin_bounds (K : KComb) :
    0 < KComb_pMin K ∧ KComb_pMin K < 1 / 2 ∧ ∀ y : Int, KComb_pMin K ≤ K.p y ∧ K.p y ≤ 1 / 2 := by
  have haux : ∀ (l : List Int), l ≠ [] → (∀ j ∈ l, 0 < K.p j ∧ K.p j < 1 / 2) →
      0 < listMinRat K.p l ∧ listMinRat K.p l < 1 / 2 ∧ ∀ j ∈ l, listMinRat K.p l ≤ K.p j := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _ hin
      cases xs with
      | nil =>
        have hx := hin x (List.mem_cons_self ..)
        refine ⟨hx.1, hx.2, fun j hj => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        subst hj; exact Rat.le_refl
      | cons y rest =>
        have hx := hin x (List.mem_cons_self ..)
        have hrest := ih (List.cons_ne_nil y rest) (fun j hj => hin j (List.mem_cons_of_mem x hj))
        simp only [listMinRat]
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · by_cases hle : K.p x ≤ listMinRat K.p (y :: rest)
          · simp only [hle, ite_true]; exact hx.1
          · simp only [hle, ite_false]; exact hrest.1
        · by_cases hle : K.p x ≤ listMinRat K.p (y :: rest)
          · simp only [hle, ite_true]; exact hx.2
          · simp only [hle, ite_false]; exact hrest.2.1
        · rcases List.mem_cons.mp hj with rfl | hj'
          · by_cases hle : K.p j ≤ listMinRat K.p (y :: rest)
            · simp only [hle, ite_true]; exact Rat.le_refl
            · simp only [hle, ite_false]; grind only
          · have h2 := hrest.2.2 j hj'
            by_cases hle : K.p x ≤ listMinRat K.p (y :: rest)
            · simp only [hle, ite_true]; exact Rat.le_trans hle h2
            · simp only [hle, ite_false]; exact h2
  obtain ⟨hpos, hlt, hle⟩ := haux K.B K.hB_nonempty K.hp_in
  refine ⟨hpos, hlt, fun y => ?_⟩
  by_cases hy : y ∈ K.B
  · exact ⟨hle y hy, by have := (K.hp_in y hy).2; grind only⟩
  · rw [K.hp_out y hy]; simp only [KComb_pMin]; grind only

theorem A_K_pos (K : KComb) : 0 < A_K K := by
  have haux : ∀ (l : List Int), l ≠ [] → (∀ j ∈ l, 0 < K.p j ∧ K.p j < 1 / 2) →
      0 < listSum (l.map (fun j => 1 / (2 * K.p j) - 1)) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _ hin
      have hx := hin x (List.mem_cons_self ..)
      have hx_pos : (0 : Rat) < 1 / (2 * K.p x) - 1 := by
        have h2p : (0 : Rat) < 2 * K.p x := by grind only
        have hi := rat_inv_pos h2p
        have h1m : (0 : Rat) < 1 - 2 * K.p x := by grind only
        have hmul := rat_mul_pos h1m hi
        have hne : 2 * K.p x ≠ 0 := by grind only
        grind only
      cases xs with
      | nil => simp only [List.map, listSum]; grind only
      | cons y rest =>
        have hrest := ih (List.cons_ne_nil y rest) (fun j hj => hin j (List.mem_cons_of_mem x hj))
        have hcons : listSum ((x :: y :: rest).map (fun j => 1 / (2 * K.p j) - 1)) =
                     (1 / (2 * K.p x) - 1) + listSum ((y :: rest).map (fun j => 1 / (2 * K.p j) - 1)) := rfl
        rw [hcons]; grind only
  exact haux K.B K.hB_nonempty K.hp_in

theorem KComb_p_pos (K : KComb) (y : Int) : 0 < K.p y := by
  have ⟨hmin, _, hall⟩ := KComb_pMin_bounds K
  have := (hall y).1; grind only

theorem KComb_p_le_half (K : KComb) (y : Int) : K.p y ≤ 1 / 2 :=
  (KComb_pMin_bounds K).2.2 y |>.2

/-- 4-line proof that (finSum (M + 1) u_ssrw)^2 ≤ 4 * M + 1 (for all M : Nat)! -/
theorem u_ssrw_sum_sq_le (M : Nat) :
    finSum (M + 1) u_ssrw * finSum (M + 1) u_ssrw ≤ ((4 * M + 1 : Nat) : Rat) := by
  -- u_ssrw M * finSum (M + 1) u_ssrw ≤ sum_{m=0}^M u_ssrw m * u_ssrw (M - m) = u_conv_sq M = 1!
  have h1 : u_ssrw M * finSum (M + 1) u_ssrw ≤ 1 := by
    rw [← finSum_mul_left]
    have hconv := u_conv_sq M
    simp only [fpsMul] at hconv
    rw [← hconv]
    apply finSum_le; intro m hm
    have hle : u_ssrw M ≤ u_ssrw (M - m) := u_ssrw_antitone (by omega)
    have hnn : 0 ≤ u_ssrw m := by have := u_ssrw_pos m; grind only
    have hmul := rat_mul_le_mul_of_nonneg_left hnn hle
    grind only
  cases M with
  | zero => simp only [finSum, u_ssrw_zero]; grind only
  | succ M' =>
    have hu_nn : 0 ≤ u_ssrw (M' + 1) := by have := u_ssrw_pos (M' + 1); grind only
    have hS_nn : 0 ≤ finSum (M' + 2) u_ssrw := finSum_nonneg (fun m _ => by have := u_ssrw_pos m; grind only)
    have hsq1 : (u_ssrw (M' + 1) * finSum (M' + 2) u_ssrw) * (u_ssrw (M' + 1) * finSum (M' + 2) u_ssrw) ≤ 1 := by
      have hnn := rat_mul_nonneg hu_nn hS_nn
      have ha := rat_mul_le_mul_of_nonneg_left hnn h1
      grind only
    have hwl := u_wallis_lower (M' + 1) (by omega)
    -- (1/2) ≤ 2*(M'+1) * u^2 ⇒ 1 ≤ 4*(M'+1) * u^2 ⇒ S^2 ≤ 4*(M'+1) * (u*S)^2 ≤ 4*(M'+1) ≤ 4*(M'+1) + 1!
    have h1le : (1 : Rat) ≤ ((4 * (M' + 1) + 1 : Nat) : Rat) * (u_ssrw (M' + 1) * u_ssrw (M' + 1)) := by
      have hcast : ((4 * (M' + 1) + 1 : Nat) : Rat) = 2 * ((2 * (M' + 1) : Nat) : Rat) + 1 := by
        have hnat : 4 * (M' + 1) + 1 = 2 * (2 * (M' + 1)) + 1 := by omega
        have := congrArg (fun k : Nat => (k : Rat)) hnat; grind
      have hu2_nn : 0 ≤ u_ssrw (M' + 1) * u_ssrw (M' + 1) := rat_mul_nonneg hu_nn hu_nn
      rw [hcast]; grind only
    have hS2_nn : 0 ≤ finSum (M' + 2) u_ssrw * finSum (M' + 2) u_ssrw := rat_mul_nonneg hS_nn hS_nn
    have hm1 := rat_mul_le_mul_of_nonneg_left hS2_nn h1le
    have hm2 := rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le (4 * (M' + 1) + 1))) hsq1
    grind only

/-- Path-space tail bound for locTime w 0 ≥ L + 1:
    (1 / 2^(2r)) * #{w ∈ allPaths (2r) | endPos w = 0 ∧ L + 1 ≤ locTime w 0} = if L ≤ r then binomTail L r else 0. -/
theorem path_locTime_zero_tail (r L : Nat) (hL : 1 ≤ L) :
    (1 / rpow 2 (2 * r)) *
    listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0)) =
    if L ≤ r then binomTail L r else 0 := by
  -- Every w ∈ allPaths (2r) with endPos w = 0 has 1 ≤ locTime w 0 ≤ r + 1!
  have hloc_bounds : ∀ w ∈ allPaths (2 * r), endPos w = 0 → 1 ≤ locTime w 0 ∧ locTime w 0 ≤ r + 1 := by
    intro w hw he
    have hlen := allPaths_length (2 * r) w hw
    have hge1 : 1 ≤ locTime w 0 := by
      simp only [locTime]
      have h0m : (0 : Int) ∈ (visitPos w).filter (fun x => decide (x = 0)) :=
        List.mem_filter.mpr ⟨zero_mem_visitPos w, by simp⟩
      exact length_pos_of_ne_nil (fun h => by rw [h] at h0m; cases h0m)
    -- Every return to 0 takes at least 2 steps (odd steps have odd endPos ≠ 0)!
    -- Actually, prove by induction on w using parity: at step k, if k is odd then endPos ≠ 0!
    -- Even simpler: use locTime_eq_finSum! For odd k, endPos (w.drop (2r - k)) ≠ 0, so at most r + 1 indices k ∈ [0, 2r] are even!
    have hle_r1 : locTime w 0 ≤ r + 1 := by
      have hcast := locTime_eq_finSum w 0
      rw [hlen] at hcast
      have hodd0 : ∀ m, m < r → (if endPos (w.drop (2 * r - (2 * m + 1))) = 0 then (1 : Rat) else 0) = 0 := by
        intro m hm
        have hpar : ∀ (u : List Bool), (endPos u).natAbs % 2 = u.length % 2 := by
          intro u; induction u with
          | nil => simp [endPos]
          | cons s u ihu =>
            simp only [List.length]
            have : endPos (s :: u) = endPos u + (if s then 1 else -1) := by cases s <;> rfl
            omega
        have hlen_d : (w.drop (2 * r - (2 * m + 1))).length = 2 * m + 1 := by
          rw [List.length_drop, hlen]; omega
        have hp := hpar (w.drop (2 * r - (2 * m + 1)))
        rw [hlen_d] at hp
        have hne : endPos (w.drop (2 * r - (2 * m + 1))) ≠ 0 := by omega
        simp only [hne, ite_false]
      rw [finSum_odd_split r _ hodd0] at hcast
      have hle1 : finSum (r + 1) (fun m => if endPos (w.drop (2 * r - 2 * m)) = 0 then (1 : Rat) else 0) ≤
                  finSum (r + 1) (fun _ => (1 : Rat)) := by
        apply finSum_le; intro m _; split <;> grind only
      have hones : ∀ M, finSum M (fun _ => (1 : Rat)) = (M : Rat) := by
        intro M; induction M with
        | zero => rfl
        | succ M ihM => rw [finSum_succ, ihM]; grind only
      rw [hones (r + 1), ← hcast] at hle1
      -- (locTime w 0 : Rat) ≤ (r + 1 : Rat) ⇒ locTime w 0 ≤ r + 1!
      apply Classical.byContradiction; intro hgt
      have hlt : r + 1 + 1 ≤ locTime w 0 := by omega
      have hR := natCast_le hlt
      grind only
    exact ⟨hge1, hle_r1⟩
  -- Partition by ell = locTime w 0 - 1 ∈ {0, ..., r}!
  have hpart : (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0)) =
      finSum (r + 1) (fun ell => if L ≤ ell then bridgeCount r ell else 0) := by
    have hpt : ∀ w ∈ allPaths (2 * r),
        (if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0) =
        finSum (r + 1) (fun ell => if L ≤ ell ∧ endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0) := by
      intro w hw
      by_cases hc : endPos w = 0 ∧ L + 1 ≤ locTime w 0
      · simp only [hc, and_self, ite_true]
        have ⟨hge1, hle1⟩ := hloc_bounds w hw hc.1
        let e0 : Nat := locTime w 0 - 1
        have he0_lt : e0 < r + 1 := by omega
        have he0_eq : locTime w 0 = e0 + 1 := by omega
        have he0_ge : L ≤ e0 := by omega
        have hsingle : ∀ (M : Nat) (f : Nat → Rat) (idx : Nat), idx < M → (∀ i, i < M → i ≠ idx → f i = 0) →
            finSum M f = f idx := by
          intro M f idx hlt hzero
          induction M with
          | zero => omega
          | succ M ihM =>
            rw [finSum_succ]
            by_cases heq : idx = M
            · subst heq; rw [finSum_eq_zero (fun i hi => hzero i (by omega) (by omega))]; grind only
            · rw [ihM (by omega) (fun i hi hne => hzero i (by omega) hne), hzero M (by omega) (by omega)]; grind only
        symm
        rw [hsingle (r + 1) _ e0 he0_lt (fun ell _ hne => by
          have hnot : ¬(L ≤ ell ∧ True ∧ locTime w 0 = ell + 1) := by omega
          simp only [hnot, ite_false])]
        split
        · rfl
        · exfalso; rename_i hnot; exact hnot ⟨he0_ge, trivial, he0_eq⟩
      · simp only [hc, ite_false]
        symm; apply finSum_eq_zero; intro ell _
        have hnot : ¬(L ≤ ell ∧ endPos w = 0 ∧ locTime w 0 = ell + 1) := by
          intro ⟨h1, h2, h3⟩; exact hc ⟨h2, by omega⟩
        simp only [hnot, ite_false]
    rw [listSum_congr _ _ _ hpt, listSum_finSum_swap, ← finSum_mul_left]
    apply finSum_congr; intro ell _
    by_cases hle : L ≤ ell
    · simp only [hle, true_and, ite_true, bridgeCount]
    · simp only [hle, false_and, ite_false]
      rw [listSum_eq_zero _ _ (fun _ _ => rfl)]; grind only
  rw [hpart]
  have hcongr : finSum (r + 1) (fun ell => if L ≤ ell then bridgeCount r ell else 0) =
                finSum (r + 1) (fun ell => if L ≤ ell then phi_fps ell r else 0) := by
    apply finSum_congr; intro ell _
    by_cases hle : L ≤ ell
    · simp only [hle, ite_true, bridgeCount_eq_phi_fps]
    · simp only [hle, ite_false]
  rw [hcongr]
  by_cases hLr : L ≤ r
  · simp only [hLr, ite_true]
    exact sum_phi_fps_ge_eq_binomTail L r hL hLr
  · simp only [hLr, ite_false]
    apply finSum_eq_zero; intro ell hell
    have hnot : ¬(L ≤ ell) := by omega
    simp only [hnot, ite_false]

/-- Markov tail bound from locTime_diff_second_moment:
    for ANY j : Int, r : Nat, and Delta ≥ 1:
    (1 / 2^(2r)) * #{w ∈ allPaths (2r) | endPos w = 0 ∧ Delta < |locTime w j - locTime w 0|}
    ≤ 12 * (|j| + 1) / Delta^2. -/
theorem path_locTime_diff_tail (j : Int) (r Delta : Nat) (hD : 1 ≤ Delta) :
    (1 / rpow 2 (2 * r)) *
    listSum ((allPaths (2 * r)).map (fun w =>
      if endPos w = 0 ∧ (Delta : Rat) < ((locTime w j : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0)) ≤
    12 * ((j.natAbs : Rat) + 1) / ((Delta * Delta : Nat) : Rat) := by
  have hD2_pos : (0 : Rat) < ((Delta * Delta : Nat) : Rat) := natCast_pos (Nat.mul_pos hD hD)
  rw [rat_le_div_iff hD2_pos]
  have h2m := locTime_diff_second_moment j r
  -- Multiply LHS by Delta^2 and bound termwise by (L(w, j) - L(w, 0))^2!
  have hpow_nn : (0 : Rat) ≤ 1 / rpow 2 (2 * r) := by
    have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
    have hi := rat_inv_pos this; grind only
  have hmul_l : ∀ (l : List (List Bool)) (c : Rat) (g : List Bool → Rat),
      listSum (l.map (fun z => c * g z)) = c * listSum (l.map g) := by
    intro l c g; induction l with | nil => simp [listSum] | cons z zs ih => simp only [List.map, listSum, ih]; grind only
  have hrearr :
      (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w =>
        if endPos w = 0 ∧ (Delta : Rat) < ((locTime w j : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0)) *
      ((Delta * Delta : Nat) : Rat) =
      (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w =>
        ((Delta * Delta : Nat) : Rat) *
        (if endPos w = 0 ∧ (Delta : Rat) < ((locTime w j : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0))) := by
    rw [hmul_l]; grind only
  rw [hrearr]
  apply Rat.le_trans _ h2m
  apply rat_mul_le_mul_of_nonneg_left hpow_nn
  apply listSum_le; intro w _
  by_cases he : endPos w = 0
  · simp only [he, true_and, ite_true]
    by_cases hgt : (Delta : Rat) < ((locTime w j : Rat) - (locTime w 0 : Rat)).abs
    · simp only [hgt, ite_true, Rat.mul_one]
      let x : Rat := (locTime w j : Rat) - (locTime w 0 : Rat)
      have hD_nn : (0 : Rat) ≤ (Delta : Rat) := natCast_le (Nat.zero_le _)
      have habs_nn : (0 : Rat) ≤ x.abs := by simp only [Rat.abs]; split <;> grind only
      have h1 := rat_mul_le_mul_of_nonneg_left hD_nn (show (Delta : Rat) ≤ x.abs by grind only)
      have h2 := rat_mul_le_mul_of_nonneg_right habs_nn (show (Delta : Rat) ≤ x.abs by grind only)
      have hsq_eq : x.abs * x.abs = x * x := by simp only [Rat.abs]; split <;> grind only
      have hcast : ((Delta * Delta : Nat) : Rat) = (Delta : Rat) * (Delta : Rat) := by grind only
      rw [hcast, ← hsq_eq]; grind only
    · simp only [hgt, ite_false, Rat.mul_zero]
      let x : Rat := (locTime w j : Rat) - (locTime w 0 : Rat)
      by_cases hx : 0 ≤ x
      · exact rat_mul_nonneg hx hx
      · have hnx : 0 ≤ -x := by grind only
        have hmul := rat_mul_nonneg hnx hnx
        grind only
  · simp only [he, false_and, ite_false]; grind only

/-- Existence of L_hi ≈ N^{7/11}: for all N ≥ 1, ∃ L : Nat, L^11 ≤ N^7 < (L + 1)^11. -/
theorem exists_L_hi_7_11 (N : Nat) (hN : 1 ≤ N) :
    ∃ L : Nat, Nat.pow L 11 ≤ Nat.pow N 7 ∧ Nat.pow N 7 < Nat.pow (L + 1) 11 := by
  -- Induction on upper bound B = N: prove ∀ B, N^7 < (B + 1)^11 → ∃ L ≤ B, L^11 ≤ N^7 < (L + 1)^11!
  have haux : ∀ B : Nat, Nat.pow N 7 < Nat.pow (B + 1) 11 →
      ∃ L : Nat, Nat.pow L 11 ≤ Nat.pow N 7 ∧ Nat.pow N 7 < Nat.pow (L + 1) 11 := by
    intro B
    induction B with
    | zero => intro hlt; exact ⟨0, Nat.zero_le _, hlt⟩
    | succ B ihB =>
      intro hlt
      by_cases hle : Nat.pow (B + 1) 11 ≤ Nat.pow N 7
      · exact ⟨B + 1, hle, hlt⟩
      · exact ihB (by omega)
  apply haux N
  -- Show N^7 < (N + 1)^11: since N^7 ≤ N^11 < (N + 1)^11!
  have h7_11 : Nat.pow N 7 ≤ Nat.pow N 11 := Nat.pow_le_pow_right hN (by omega)
  have hstrict : Nat.pow N 11 < Nat.pow (N + 1) 11 := by
    have hmul_lt : ∀ k : Nat, 1 ≤ k → Nat.pow N k < Nat.pow (N + 1) k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ihk =>
        cases k with
        | zero => simp [Nat.pow_succ]
        | succ k' =>
          have ih := ihk (by omega)
          have hp1 : Nat.pow N (k' + 1 + 1) = Nat.pow N (k' + 1) * N := Nat.pow_succ ..
          have hp2 : Nat.pow (N + 1) (k' + 1 + 1) = Nat.pow (N + 1) (k' + 1) * (N + 1) := Nat.pow_succ ..
          rw [hp1, hp2]
          exact Nat.mul_lt_mul_of_lt_of_le ih (by omega) (by omega)
    exact hmul_lt 11 (by omega)
  omega

/-- Combined interval-visits tail bound: for a ≤ 0 ≤ b, W = (b - a).toNat + 1, D = (|a| + |b| + 1) * W,
    and ANY r : Nat, L ≥ 1:
    (1 / 2^(2r)) * #{w ∈ allPaths (2r) | endPos w = 0 ∧ 2 * W * (L + 1) < intVisits a b w}
    ≤ (if L ≤ r then binomTail L r else 0) + 12 * (D : Rat) / (L * L : Nat). -/
theorem path_intVisits_tail (a b : Int) (ha : a ≤ 0) (hb : 0 ≤ b) (r L : Nat) (hL : 1 ≤ L) :
    let W := (b - a).toNat + 1
    let D := (a.natAbs + b.natAbs + 1) * W
    (1 / rpow 2 (2 * r)) *
    listSum ((allPaths (2 * r)).map (fun w =>
      if endPos w = 0 ∧ 2 * W * (L + 1) < intVisits a b w then (1 : Rat) else 0)) ≤
    (if L ≤ r then binomTail L r else 0) + 12 * (D : Rat) / ((L * L : Nat) : Rat) := by
  intro W D
  -- For any w: if 2 * W * (L + 1) < intVisits a b w = sum_{k=0}^{W-1} locTime w (a + k),
  -- then either L + 1 ≤ locTime w 0 OR ∃ k < W, L < |locTime w (a + k) - locTime w 0|!
  have hpointwise : ∀ w : List Bool,
      (if endPos w = 0 ∧ 2 * W * (L + 1) < intVisits a b w then (1 : Rat) else 0) ≤
      (if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0) +
      finSum W (fun k =>
        if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs
        then (1 : Rat) else 0) := by
    intro w
    by_cases hcond : endPos w = 0 ∧ 2 * W * (L + 1) < intVisits a b w
    · simp only [hcond, ite_true]
      by_cases h0 : L + 1 ≤ locTime w 0
      · simp only [hcond.1, h0, and_self, ite_true]
        have hnn : 0 ≤ finSum W (fun k =>
            if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0) :=
          finSum_nonneg (fun _ _ => by split <;> grind only)
        grind only
      · -- locTime w 0 ≤ L, yet intVisits a b w > 2 * W * (L + 1): some k < W must have locTime w (a + k) > 2 * (L + 1)!
        have hex : ∃ k, k < W ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs := by
          apply Classical.byContradiction; intro hnone
          have hall : ∀ k, k < W → (locTime w (a + (k : Int)) : Rat) ≤ ((2 * (L + 1) : Nat) : Rat) := by
            intro k hk
            have hle : ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs ≤ (L : Rat) := by
              apply Classical.byContradiction; intro hgt
              exact hnone ⟨k, hk, by grind only⟩
            have hloc0 : (locTime w 0 : Rat) ≤ (L : Rat) := natCast_le (by omega)
            have hdiff : (locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat) ≤ (L : Rat) := by
              simp only [Rat.abs] at hle; split at hle <;> grind only
            have hcast : ((2 * (L + 1) : Nat) : Rat) = 2 * (L : Rat) + 2 := by
              have hnat : 2 * (L + 1) = 2 * L + 2 := by omega
              have := congrArg (fun m : Nat => (m : Rat)) hnat; grind
            rw [hcast]; grind only
          have hsum := intVisits_eq_finSum a b (by omega) w
          have hle_sum : (intVisits a b w : Rat) ≤ finSum W (fun _ => ((2 * (L + 1) : Nat) : Rat)) := by
            rw [hsum]; exact finSum_le hall
          have hconst : ∀ M (c : Rat), finSum M (fun _ => c) = (M : Rat) * c := by
            intro M c; induction M with | zero => simp [finSum] | succ M ihM => rw [finSum_succ, ihM]; grind only
          rw [hconst] at hle_sum
          have hgt_R : (W : Rat) * ((2 * (L + 1) : Nat) : Rat) < (intVisits a b w : Rat) := by
            have hnat : 2 * W * (L + 1) + 1 ≤ intVisits a b w := by omega
            have hR := natCast_le hnat
            have hprod : ((2 * W * (L + 1) : Nat) : Rat) = (W : Rat) * ((2 * (L + 1) : Nat) : Rat) := by
              have h1 : 2 * W * (L + 1) = W * (2 * (L + 1)) := by
                rw [Nat.mul_comm 2 W, Nat.mul_assoc]
              rw [h1]; grind only
            have hadd1 : ((2 * W * (L + 1) + 1 : Nat) : Rat) = ((2 * W * (L + 1) : Nat) : Rat) + 1 := by grind only
            rw [hadd1, hprod] at hR; grind only
          grind only
        obtain ⟨k0, hk0_lt, hk0_gt⟩ := hex
        -- finSum W ≥ term at k0 = 1!
        have hge1 : (1 : Rat) ≤ finSum W (fun k =>
            if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0) := by
          have hterm_ge : ∀ M (f : Nat → Rat) (idx : Nat), idx < M → (∀ i, i < M → 0 ≤ f i) → f idx ≤ finSum M f := by
            intro M f idx hlt hnn
            induction M with
            | zero => omega
            | succ M ihM =>
              rw [finSum_succ]
              by_cases heq : idx = M
              · subst heq
                have hsum_nn : 0 ≤ finSum idx f := finSum_nonneg (fun i hi => hnn i (by omega))
                grind only
              · have h1 := ihM (by omega) (fun i hi => hnn i (by omega))
                have h2 := hnn M (by omega); grind only
          have h1 := hterm_ge W (fun k =>
            if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0)
            k0 hk0_lt (fun _ _ => by split <;> grind only)
          have hval : (if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k0 : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0) = 1 := by
            have hc0 : endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k0 : Int)) : Rat) - (locTime w 0 : Rat)).abs := ⟨hcond.1, hk0_gt⟩
            simp only [hc0, and_self, ite_true]
          rw [hval] at h1
          exact h1
        have h0_nn : (0 : Rat) ≤ (if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0) := by split <;> grind only
        grind only
    · simp only [hcond, ite_false]
      have h0_nn : (0 : Rat) ≤ (if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0) := by split <;> grind only
      have h1_nn : 0 ≤ finSum W (fun k =>
          if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0) :=
        finSum_nonneg (fun _ _ => by split <;> grind only)
      grind only
  -- Sum hpointwise over allPaths (2 * r), multiply by 1 / 2^(2r), and apply path_locTime_zero_tail + path_locTime_diff_tail!
  have hpow_nn : (0 : Rat) ≤ 1 / rpow 2 (2 * r) := by
    have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
    have hi := rat_inv_pos this; grind only
  have hsum_le : (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ 2 * W * (L + 1) < intVisits a b w then (1 : Rat) else 0)) ≤
      (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ L + 1 ≤ locTime w 0 then (1 : Rat) else 0)) +
      finSum W (fun k => (1 / rpow 2 (2 * r)) *
        listSum ((allPaths (2 * r)).map (fun w =>
          if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0))) := by
    have h1 := rat_mul_le_mul_of_nonneg_left hpow_nn (listSum_le (allPaths (2 * r)) _ _ (fun w _ => hpointwise w))
    rw [listSum_add, listSum_finSum_swap, Rat.mul_add, ← finSum_mul_left] at h1
    exact h1
  rw [path_locTime_zero_tail r L hL] at hsum_le
  have hdiff_sum : finSum W (fun k => (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w =>
        if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0))) ≤
      12 * (D : Rat) / ((L * L : Nat) : Rat) := by
    have hle1 : finSum W (fun k => (1 / rpow 2 (2 * r)) *
        listSum ((allPaths (2 * r)).map (fun w =>
          if endPos w = 0 ∧ (L : Rat) < ((locTime w (a + (k : Int)) : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0))) ≤
        finSum W (fun k => 12 * (((a + (k : Int)).natAbs : Rat) + 1) / ((L * L : Nat) : Rat)) :=
      finSum_le (fun k _ => path_locTime_diff_tail (a + (k : Int)) r L hL)
    have hle2 : finSum W (fun k => 12 * (((a + (k : Int)).natAbs : Rat) + 1) / ((L * L : Nat) : Rat)) ≤
        finSum W (fun _ => 12 * ((a.natAbs + b.natAbs + 1 : Nat) : Rat) / ((L * L : Nat) : Rat)) := by
      apply finSum_le; intro k hk
      have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos (Nat.mul_pos hL hL)
      have hab_le : (a + (k : Int)).natAbs + 1 ≤ a.natAbs + b.natAbs + 1 := by omega
      have hR := natCast_le hab_le
      have hcast1 : (((a + (k : Int)).natAbs + 1 : Nat) : Rat) = ((a + (k : Int)).natAbs : Rat) + 1 := by grind only
      rw [hcast1] at hR
      apply rat_div_le_div_of_nonneg hL2_pos
      grind only
    have hconst : ∀ M (c : Rat), finSum M (fun _ => c) = (M : Rat) * c := by
      intro M c; induction M with | zero => simp [finSum] | succ M ihM => rw [finSum_succ, ihM]; grind only
    rw [hconst] at hle2
    have hD_eq : (W : Rat) * (12 * ((a.natAbs + b.natAbs + 1 : Nat) : Rat) / ((L * L : Nat) : Rat)) =
                 12 * (D : Rat) / ((L * L : Nat) : Rat) := by
      have hDcast : (D : Rat) = ((a.natAbs + b.natAbs + 1 : Nat) : Rat) * (W : Rat) := by
        simp only [D]; grind only
      rw [hDcast]; grind only
    rw [hD_eq] at hle2
    exact Rat.le_trans hle1 hle2
  grind only

/-! ## Section 6C: Tail Decay Helpers and Freezing `r = N - m ↦ N` -/

/-- For any rational t > 1, there exists C : Nat (≥ 1) such that rpow t C ≥ 4. -/
theorem exists_rpow_ge_four (t : Rat) (ht : 1 < t) : ∃ C : Nat, 1 ≤ C ∧ (4 : Rat) ≤ rpow t C := by
  have hbern : ∀ n : Nat, 1 + (n : Rat) * (t - 1) ≤ rpow t n := by
    intro n; induction n with
    | zero => simp only [rpow]; grind only
    | succ n ihn =>
      simp only [rpow]
      have ht_nn : (0 : Rat) ≤ t := by grind only
      have h1 := rat_mul_le_mul_of_nonneg_right ht_nn ihn
      have hn_nn : (0 : Rat) ≤ (n : Rat) := natCast_le (Nat.zero_le _)
      have hsq : 0 ≤ (n : Rat) * (t - 1) * (t - 1) := rat_mul_nonneg (rat_mul_nonneg hn_nn (by grind only)) (by grind only)
      grind only
  have hpos : (0 : Rat) < t - 1 := by grind only
  obtain ⟨M, hM⟩ := rat_exists_nat_ge (3 / (t - 1))
  refine ⟨M + 1, by omega, ?_⟩
  have h1 := hbern (M + 1)
  have hge : 3 ≤ ((M + 1 : Nat) : Rat) * (t - 1) := by
    have hM' : 3 / (t - 1) ≤ ((M + 1 : Nat) : Rat) := by grind only
    rw [rat_div_le_iff hpos] at hM'
    grind only
  grind only

/-- For any r ≤ N, L ≥ 1, C_M ≥ 1 with rpow (1 + pMin) C_M ≥ 4, and m ≥ C_M * W * (L + 1):
    P_vert K.p (2 * r) 0 (2 * m) ≤ (if L ≤ r then binomTail L r else 0) + 12 * D / L^2 + rpow (1/2) (2 * W * (L + 1)). -/
theorem P_vert_large_m_bound (K : KComb) (r m L C_M : Nat) (hL : 1 ≤ L) (hCM : 1 ≤ C_M)
    (hpow4 : (4 : Rat) ≤ rpow (1 + KComb_pMin K) C_M)
    (hm : C_M * ((bMax K - bMin K).toNat + 1) * (L + 1) ≤ m) :
    let W := (bMax K - bMin K).toNat + 1
    let D := ((bMin K).natAbs + (bMax K).natAbs + 1) * W
    P_vert K.p (2 * r) 0 (2 * m) ≤
    (if L ≤ r then binomTail L r else 0) + 12 * (D : Rat) / ((L * L : Nat) : Rat) +
    rpow (1 / 2) (2 * W * (L + 1)) := by
  intro W D
  rw [P_vert_eq_path_sum]
  have ⟨hpmin_pos, hpmin_lt, hp_all⟩ := KComb_pMin_bounds K
  -- Split paths into intVisits > 2*W*(L+1) (bounded by 1) and intVisits ≤ 2*W*(L+1) (bounded by geomTail_exp_bound)!
  have hpt : ∀ w : List Bool,
      (if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) else 0) ≤
      (if endPos w = 0 ∧ 2 * W * (L + 1) < intVisits (bMin K) (bMax K) w then (1 : Rat) else 0) +
      (if endPos w = 0 then rpow (1 / 2) (2 * W * (L + 1)) else 0) := by
    intro w
    by_cases he : endPos w = 0
    · simp only [he, true_and, ite_true]
      let ps := ((visitPos w).map K.p).filter (fun q => decide (q ≠ 1 / 2))
      have hps_b : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := by
        intro q hq
        have hmem := (List.mem_filter.mp hq).1
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hmem
        exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩
      rw [geomSumProb_filter_ne_half]
      by_cases hbig : 2 * W * (L + 1) < intVisits (bMin K) (bMax K) w
      · simp only [hbig, ite_true]
        have hle1 : geomSumProb ps (2 * m) ≤ 1 := by
          have hgt := geomTail_nonneg ps hps_b (2 * m + 1)
          have hdef : geomTail ps (2 * m + 1) = 1 - finSum (2 * m + 1) (geomSumProb ps) := rfl
          rw [finSum_succ] at hdef
          have hnn : 0 ≤ finSum (2 * m) (geomSumProb ps) := finSum_nonneg (fun i _ => geomSumProb_nonneg ps hps_b i)
          grind only
        have hpow_nn : (0 : Rat) ≤ rpow (1 / 2) (2 * W * (L + 1)) := rpow_nonneg (by grind only) _
        grind only
      · simp only [hbig, ite_false, Rat.zero_add]
        -- ps.length ≤ intVisits (bMin K) (bMax K) w ≤ 2 * W * (L + 1)!
        have hlen_le : ps.length ≤ intVisits (bMin K) (bMax K) w := by
          simp only [ps, intVisits]
          induction (visitPos w) with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map, List.filter]
            by_cases hx : bMin K ≤ x ∧ x ≤ bMax K
            · simp only [hx, and_self, decide_true, List.length]
              cases decide (K.p x ≠ 1 / 2) <;> simp only [List.length] <;> omega
            · have hout : K.p x = 1 / 2 := KComb_p_outside K x (by omega)
              simp only [hx, decide_false, hout, ne_eq, not_true_eq_false]
              exact ih
        have hps_len : ps.length ≤ 2 * W * (L + 1) := by omega
        -- geomSumProb ps (2*m) ≤ geomTail ps (2*m) ≤ rpow 2 ps.length / rpow (1 + pMin) (2*m) ≤ rpow (1/2) (2*W*(L+1))!
        have hle_tail : geomSumProb ps (2 * m) ≤ geomTail ps (2 * m) := by
          have hgt := geomTail_nonneg ps hps_b (2 * m + 1)
          have hdef1 : geomTail ps (2 * m + 1) = 1 - finSum (2 * m + 1) (geomSumProb ps) := rfl
          have hdef2 : geomTail ps (2 * m) = 1 - finSum (2 * m) (geomSumProb ps) := rfl
          rw [finSum_succ] at hdef1
          grind only
        have hps_t : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 ∧ (1 + KComb_pMin K) * (1 - 2 * q) ≤ 1 - q := by
          intro q hq
          have hmem := (List.mem_filter.mp hq).1
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hmem
          have ⟨hlo, hhi⟩ := hp_all y
          have hmul_nn : 0 ≤ KComb_pMin K * (2 * K.p y) := rat_mul_nonneg (by grind only) (by grind only)
          exact ⟨KComb_p_pos K y, hhi, by grind only⟩
        have hexp := geomTail_exp_bound ps (1 + KComb_pMin K) (by grind only) hps_t (2 * m)
        -- rpow 2 ps.length ≤ rpow 2 (2*W*(L+1)) and rpow (1 + pMin) (2*m) ≥ rpow (1 + pMin) (C_M * (2*W*(L+1))) ≥ rpow 4 (2*W*(L+1))!
        have hpow_mono : ∀ (x : Rat) (u v : Nat), 1 ≤ x → u ≤ v → rpow x u ≤ rpow x v := by
          intro x u v hx huv
          have hs : ∀ d, rpow x u ≤ rpow x (u + d) := by
            intro d; induction d with
            | zero => simp only [Nat.add_zero]; exact Rat.le_refl
            | succ d ihd =>
              rw [show u + (d + 1) = (u + d) + 1 by omega]; simp only [rpow]
              have hnn := rpow_nonneg (by grind only : (0 : Rat) ≤ x) (u + d)
              have := rat_mul_le_mul_of_nonneg_left hnn hx; grind only
          rw [show v = u + (v - u) by omega]; exact hs (v - u)
        have hpow_mul : ∀ (x : Rat) (a b : Nat), rpow (rpow x a) b = rpow x (a * b) := by
          intro x a b; induction b with
          | zero => simp [rpow]
          | succ b ihb =>
            have hadd : ∀ (u v : Nat), rpow x (u + v) = rpow x u * rpow x v := by
              intro u v; induction v with
              | zero => simp [rpow]
              | succ v ihv => rw [show u + (v + 1) = (u + v) + 1 by omega]; simp only [rpow, ihv]; grind only
            rw [Nat.mul_succ, hadd]; simp only [rpow, ihb]
        have hpow_le_base : ∀ (x y : Rat) (n : Nat), 0 ≤ x → x ≤ y → rpow x n ≤ rpow y n := by
          intro x y n hx hxy; induction n with
          | zero => simp [rpow]
          | succ n ihn =>
            simp only [rpow]
            have h1 := rat_mul_le_mul_of_nonneg_right (by grind only : 0 ≤ y) ihn
            have h2 := rat_mul_le_mul_of_nonneg_left (rpow_nonneg hx n) hxy
            grind only
        have h2m_ge : C_M * (2 * W * (L + 1)) ≤ 2 * m := by
          have hm' : C_M * W * (L + 1) ≤ m := hm
          have heq : C_M * (2 * W * (L + 1)) = 2 * (C_M * W * (L + 1)) := by grind only
          omega
        have hnum_le : rpow 2 ps.length ≤ rpow 2 (2 * W * (L + 1)) := hpow_mono 2 _ _ (by grind only) hps_len
        have hden_ge : rpow 4 (2 * W * (L + 1)) ≤ rpow (1 + KComb_pMin K) (2 * m) := by
          have h1 := hpow_le_base 4 (rpow (1 + KComb_pMin K) C_M) (2 * W * (L + 1)) (by grind only) hpow4
          rw [hpow_mul] at h1
          exact Rat.le_trans h1 (hpow_mono (1 + KComb_pMin K) _ _ (by grind only) h2m_ge)
        have hdiv_eq : rpow (2 : Rat) (2 * W * (L + 1)) / rpow 4 (2 * W * (L + 1)) = rpow (1 / 2) (2 * W * (L + 1)) := by
          have hr : ∀ n : Nat, rpow (2 : Rat) n = rpow (1 / 2) n * rpow 4 n := by
            intro n; induction n with
            | zero => simp [rpow]
            | succ n ihn => simp only [rpow, ihn]; grind only
          have h4ne : rpow (4 : Rat) (2 * W * (L + 1)) ≠ 0 := by have := rpow_pos (show (0 : Rat) < 4 by grind only) (2 * W * (L + 1)); grind only
          rw [hr]; grind only
        have hden_pos : 0 < rpow (1 + KComb_pMin K) (2 * m) := rpow_pos (by grind only) _
        have h4_pos : 0 < rpow (4 : Rat) (2 * W * (L + 1)) := rpow_pos (by grind only) _
        have hfrac : rpow 2 ps.length / rpow (1 + KComb_pMin K) (2 * m) ≤ rpow (1 / 2) (2 * W * (L + 1)) := by
          rw [rat_div_le_iff hden_pos]
          have h1 := rat_mul_le_mul_of_nonneg_left (rpow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind only) (2 * W * (L + 1))) hden_ge
          have hr2 : rpow (1 / 2 : Rat) (2 * W * (L + 1)) * rpow 4 (2 * W * (L + 1)) = rpow 2 (2 * W * (L + 1)) := by
            have h4ne : rpow (4 : Rat) (2 * W * (L + 1)) ≠ 0 := by grind only
            rw [← hdiv_eq]; grind only
          rw [hr2] at h1
          exact Rat.le_trans hnum_le h1
        exact Rat.le_trans hle_tail (Rat.le_trans hexp hfrac)
    · simp only [he, false_and, ite_false]; grind only
  have hpow_nn : (0 : Rat) ≤ 1 / rpow 2 (2 * r) := by
    have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
    have hi := rat_inv_pos this; grind only
  have h1 := rat_mul_le_mul_of_nonneg_left hpow_nn (listSum_le (allPaths (2 * r)) _ _ (fun w _ => hpt w))
  rw [listSum_add, Rat.mul_add] at h1
  have htail1 := path_intVisits_tail (bMin K) (bMax K) (bMin_le_zero K) (zero_le_bMax K) r L hL
  -- Second term ≤ u_ssrw r * rpow (1/2) (2*W*(L+1)) ≤ rpow (1/2) (2*W*(L+1))!
  have hterm2 : (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then rpow (1 / 2) (2 * W * (L + 1)) else 0)) ≤
      rpow (1 / 2) (2 * W * (L + 1)) := by
    have hmul_r : ∀ (l : List (List Bool)) (g : List Bool → Rat) (c : Rat),
        listSum (l.map (fun z => g z * c)) = listSum (l.map g) * c := by
      intro l g c; induction l with | nil => simp [listSum] | cons z zs ih => simp only [List.map, listSum, ih]; grind only
    have hc : listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then rpow (1 / 2) (2 * W * (L + 1)) else 0)) =
              listSum ((allPaths (2 * r)).map (fun w => (if endPos w = 0 then (1 : Rat) else 0) * rpow (1 / 2) (2 * W * (L + 1)))) :=
      listSum_congr _ _ _ (fun w _ => by split <;> grind only)
    rw [hc, hmul_r]
    have hp := P_ssrw_eq_path_sum (2 * r) 0
    rw [P_ssrw_even_zero] at hp
    have hu_le1 : u_ssrw r ≤ 1 := by
      have := u_ssrw_antitone (Nat.zero_le r); rw [u_ssrw_zero] at this; exact this
    have hrearr : (1 / rpow 2 (2 * r)) *
        (listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then (1 : Rat) else 0)) * rpow (1 / 2) (2 * W * (L + 1))) =
        u_ssrw r * rpow (1 / 2) (2 * W * (L + 1)) := by rw [hp]; grind only
    rw [hrearr]
    have hmul := rat_mul_le_mul_of_nonneg_right (rpow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind only) (2 * W * (L + 1))) hu_le1
    grind only
  grind only

/-- Concrete bound on the large-(s + E) tail of Q_skel * phi_fps for T0 = 16 * W * (L + 1) + 32! -/
theorem Q_skel_tail_via_path (K : KComb) (r h L : Nat) (hL : 1 ≤ L) :
    let W := (bMax K - bMin K).toNat + 1
    let D := ((bMin K).natAbs + (bMax K).natAbs + 1) * W
    let T0 := 16 * W * (L + 1) + 32
    finSum (2 * r + 1) (fun s =>
      if (2 * r - s) % 2 = 0 then
        finSum ((2 * r - s) / 2 + 1) (fun E =>
          if T0 ≤ s + E then Q_skel K.p (bMin K) (bMax K) (s + E) s 0 h * phi_fps E ((2 * r - s) / 2) else 0)
      else 0) ≤
    2 * ((if L ≤ r then binomTail L r else 0) + 12 * (D : Rat) / ((L * L : Nat) : Rat) +
         rpow (1 / 2) (2 * W * (L + 1))) := by
  intro W D T0
  have hp_in : ∀ y, 0 ≤ K.p y ∧ K.p y ≤ 1 / 2 := fun y => ⟨by have := KComb_p_pos K y; grind only, KComb_p_le_half K y⟩
  have h1 := Q_skel_large_tot_tail K.p hp_in (bMin K) (bMax K) (bMin_le_zero K) (zero_le_bMax K) r h T0 (by simp only [T0]; omega)
  apply Rat.le_trans h1
  apply rat_mul_le_mul_of_nonneg_left (by grind only)
  -- Bound each path's geomTail (replicate (intVisits w) (1/4)) (T0 / 2):
  -- if intVisits w > 2*W*(L+1), bound by 1; else intVisits w ≤ 2*W*(L+1) and T0 / 2 ≥ 8*W*(L+1),
  -- so geomTail_exp_bound with t = 3/2 gives 2^(2W(L+1)) / (3/2)^(8W(L+1)) = (2 / (81/16))^(2W(L+1)) ≤ (1/2)^(2W(L+1))!
  have hpt : ∀ w : List Bool,
      (if endPos w = 0 then geomTail (List.replicate (intVisits (bMin K) (bMax K) w) (1 / 4)) (T0 / 2) else 0) ≤
      (if endPos w = 0 ∧ 2 * W * (L + 1) < intVisits (bMin K) (bMax K) w then (1 : Rat) else 0) +
      (if endPos w = 0 then rpow (1 / 2) (2 * W * (L + 1)) else 0) := by
    intro w
    by_cases he : endPos w = 0
    · simp only [he, true_and, ite_true]
      let ps := List.replicate (intVisits (bMin K) (bMax K) w) ((1 : Rat) / 4)
      have hps : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := by
        intro q hq; rw [List.mem_replicate] at hq; rw [hq.2]; grind only
      by_cases hbig : 2 * W * (L + 1) < intVisits (bMin K) (bMax K) w
      · simp only [hbig, ite_true]
        have hle1 : geomTail ps (T0 / 2) ≤ 1 := by
          have hdef : geomTail ps (T0 / 2) = 1 - finSum (T0 / 2) (geomSumProb ps) := rfl
          have hnn : 0 ≤ finSum (T0 / 2) (geomSumProb ps) := finSum_nonneg (fun i _ => geomSumProb_nonneg ps hps i)
          grind only
        have hpow_nn : (0 : Rat) ≤ rpow (1 / 2) (2 * W * (L + 1)) := rpow_nonneg (by grind only) _
        grind only
      · simp only [hbig, ite_false, Rat.zero_add]
        have hps_t : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 ∧ (3 / 2 : Rat) * (1 - 2 * q) ≤ 1 - q := by
          intro q hq; rw [List.mem_replicate] at hq; rw [hq.2]; grind only
        have hexp := geomTail_exp_bound ps (3 / 2) (by grind only) hps_t (T0 / 2)
        have hlen : ps.length = intVisits (bMin K) (bMax K) w := List.length_replicate ..
        rw [hlen] at hexp
        have hpow_mono : ∀ (x : Rat) (u v : Nat), 1 ≤ x → u ≤ v → rpow x u ≤ rpow x v := by
          intro x u v hx huv
          have hs : ∀ d, rpow x u ≤ rpow x (u + d) := by
            intro d; induction d with
            | zero => simp only [Nat.add_zero]; exact Rat.le_refl
            | succ d ihd =>
              rw [show u + (d + 1) = (u + d) + 1 by omega]; simp only [rpow]
              have hnn := rpow_nonneg (by grind only : (0 : Rat) ≤ x) (u + d)
              have := rat_mul_le_mul_of_nonneg_left hnn hx; grind only
          rw [show v = u + (v - u) by omega]; exact hs (v - u)
        have hpow_mul : ∀ (x : Rat) (a b : Nat), rpow (rpow x a) b = rpow x (a * b) := by
          intro x a b; induction b with
          | zero => simp [rpow]
          | succ b ihb =>
            have hadd : ∀ (u v : Nat), rpow x (u + v) = rpow x u * rpow x v := by
              intro u v; induction v with
              | zero => simp [rpow]
              | succ v ihv => rw [show u + (v + 1) = (u + v) + 1 by omega]; simp only [rpow, ihv]; grind only
            rw [Nat.mul_succ, hadd]; simp only [rpow, ihb]
        have hpow_le_base : ∀ (x y : Rat) (n : Nat), 0 ≤ x → x ≤ y → rpow x n ≤ rpow y n := by
          intro x y n hx hxy; induction n with
          | zero => simp [rpow]
          | succ n ihn =>
            simp only [rpow]
            have h1 := rat_mul_le_mul_of_nonneg_right (by grind only : 0 ≤ y) ihn
            have h2 := rat_mul_le_mul_of_nonneg_left (rpow_nonneg hx n) hxy
            grind only
        have h34_ge : (4 : Rat) ≤ rpow (3 / 2) 4 := by
          have h34_eq : rpow ((3 : Rat) / 2) 4 = 81 / 16 := by simp only [rpow]; grind only
          rw [h34_eq]; grind only
        have hT0_ge : 4 * (2 * W * (L + 1)) ≤ T0 / 2 := by
          have h16 : 16 * W * (L + 1) = 8 * (2 * W * (L + 1)) := by grind only
          simp only [T0, h16]; omega
        have hnum_le : rpow 2 (intVisits (bMin K) (bMax K) w) ≤ rpow 2 (2 * W * (L + 1)) :=
          hpow_mono 2 _ _ (by grind only) (by omega)
        have hden_ge : rpow 4 (2 * W * (L + 1)) ≤ rpow (3 / 2) (T0 / 2) := by
          have h1 := hpow_le_base 4 (rpow (3 / 2) 4) (2 * W * (L + 1)) (by grind only) h34_ge
          rw [hpow_mul] at h1
          exact Rat.le_trans h1 (hpow_mono (3 / 2) _ _ (by grind only) hT0_ge)
        have hden_pos : 0 < rpow (3 / 2 : Rat) (T0 / 2) := rpow_pos (by grind only) _
        have hfrac : rpow 2 (intVisits (bMin K) (bMax K) w) / rpow (3 / 2) (T0 / 2) ≤ rpow (1 / 2) (2 * W * (L + 1)) := by
          rw [rat_div_le_iff hden_pos]
          have h1 := rat_mul_le_mul_of_nonneg_left (rpow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind only) (2 * W * (L + 1))) hden_ge
          have hr2 : rpow (1 / 2 : Rat) (2 * W * (L + 1)) * rpow 4 (2 * W * (L + 1)) = rpow 2 (2 * W * (L + 1)) := by
            have hr : ∀ n : Nat, rpow (1 / 2 : Rat) n * rpow 4 n = rpow 2 n := by
              intro n; induction n with | zero => simp [rpow] | succ n ihn => simp only [rpow, ← ihn]; grind only
            exact hr (2 * W * (L + 1))
          rw [hr2] at h1
          exact Rat.le_trans hnum_le h1
        exact Rat.le_trans hexp hfrac
    · simp only [he, false_and, ite_false]; grind only
  have hpow_nn : (0 : Rat) ≤ 1 / rpow 2 (2 * r) := by
    have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
    have hi := rat_inv_pos this; grind only
  have h2 := rat_mul_le_mul_of_nonneg_left hpow_nn (listSum_le (allPaths (2 * r)) _ _ (fun w _ => hpt w))
  rw [listSum_add, Rat.mul_add] at h2
  have htail1 := path_intVisits_tail (bMin K) (bMax K) (bMin_le_zero K) (zero_le_bMax K) r L hL
  have hterm2 : (1 / rpow 2 (2 * r)) *
      listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then rpow (1 / 2) (2 * W * (L + 1)) else 0)) ≤
      rpow (1 / 2) (2 * W * (L + 1)) := by
    have hmul_r : ∀ (l : List (List Bool)) (g : List Bool → Rat) (c : Rat),
        listSum (l.map (fun z => g z * c)) = listSum (l.map g) * c := by
      intro l g c; induction l with | nil => simp [listSum] | cons z zs ih => simp only [List.map, listSum, ih]; grind only
    have hc : listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then rpow (1 / 2) (2 * W * (L + 1)) else 0)) =
              listSum ((allPaths (2 * r)).map (fun w => (if endPos w = 0 then (1 : Rat) else 0) * rpow (1 / 2) (2 * W * (L + 1)))) :=
      listSum_congr _ _ _ (fun w _ => by split <;> grind only)
    rw [hc, hmul_r]
    have hp := P_ssrw_eq_path_sum (2 * r) 0
    rw [P_ssrw_even_zero] at hp
    have hu_le1 : u_ssrw r ≤ 1 := by
      have := u_ssrw_antitone (Nat.zero_le r); rw [u_ssrw_zero] at this; exact this
    have hrearr : (1 / rpow 2 (2 * r)) *
        (listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 then (1 : Rat) else 0)) * rpow (1 / 2) (2 * W * (L + 1))) =
        u_ssrw r * rpow (1 / 2) (2 * W * (L + 1)) := by rw [hp]; grind only
    rw [hrearr]
    have hmul := rat_mul_le_mul_of_nonneg_right (rpow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind only) (2 * W * (L + 1))) hu_le1
    grind only
  grind only

/-- Elementary inequality: for n ≥ 4, (n * n : Rat) ≤ rpow 2 n (hence rpow (1/2) n ≤ 1 / n^2). -/
private theorem nat_sq_le_rpow_two : ∀ n : Nat, 4 ≤ n → ((n * n : Nat) : Rat) ≤ rpow 2 n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by simp only [rpow]; grind only
  | n + 5, _ => by
    have ih := nat_sq_le_rpow_two (n + 4) (by omega)
    have hpow : rpow (2 : Rat) (n + 5) = rpow 2 (n + 4) * 2 := rfl
    rw [hpow]
    have hnat : (n + 5) * (n + 5) ≤ 2 * ((n + 4) * (n + 4)) := by
      have h1 : (n + 5) * (n + 5) = n * n + 10 * n + 25 := by grind only
      have h2 : 2 * ((n + 4) * (n + 4)) = 2 * (n * n) + 16 * n + 32 := by grind only
      omega
    have hR := natCast_le hnat
    have hcast : ((2 * ((n + 4) * (n + 4)) : Nat) : Rat) = (((n + 4) * (n + 4) : Nat) : Rat) * 2 := by grind only
    rw [hcast] at hR
    grind only

/-- Uniform tail bound for binomTail L r when L^11 ≥ N^7 / 2^11 and r ≤ N (large N):
    if L ≥ 18 and 2^11 * N^8 ≤ (L / 9)^16 * ... specifically, using p = 8 in binomTail_poly_decay_pow:
    if L ≥ 18 and ((2 * N)^8 * L^2 : Nat) ≤ ((L / 9)^16 : Nat), then ∀ r ≤ N, L ≤ r → binomTail L r ≤ 1 / L^2. -/
private theorem binomTail_le_inv_sq_of_pow (N r L : Nat) (hrN : r ≤ N) (hLr : L ≤ r) (hL18 : 18 ≤ L)
    (hpow : Nat.pow (2 * N) 8 * (L * L) ≤ Nat.pow (L / 9) 16) :
    binomTail L r ≤ 1 / ((L * L : Nat) : Rat) := by
  let k : Nat := L / 9
  have hk1 : 1 ≤ k := by simp only [k]; omega
  have h9k : 9 * k ≤ L := by simp only [k]; omega
  have hdec := binomTail_poly_decay_pow 8 L r k h9k hLr (by omega)
  have hu1 : u_ssrw r ≤ 1 := by
    have := u_ssrw_antitone (Nat.zero_le r); rw [u_ssrw_zero] at this; exact this
  have hdec1 : binomTail L r * rpow (1 + ((k * k : Nat) : Rat) / ((2 * r : Nat) : Rat)) 8 ≤ 1 :=
    Rat.le_trans hdec hu1
  -- Show (L * L : Rat) ≤ rpow (1 + k^2 / (2 * r)) 8:
  have h2r_pos : (0 : Rat) < ((2 * r : Nat) : Rat) := natCast_pos (by omega)
  have h2N_pos : (0 : Rat) < ((2 * N : Nat) : Rat) := natCast_pos (by omega)
  have hbase_le : ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) ≤ 1 + ((k * k : Nat) : Rat) / ((2 * r : Nat) : Rat) := by
    have hle_div : ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) ≤ ((k * k : Nat) : Rat) / ((2 * r : Nat) : Rat) := by
      rw [rat_div_le_iff h2N_pos]
      have hrearr : ((k * k : Nat) : Rat) / ((2 * r : Nat) : Rat) * ((2 * N : Nat) : Rat) =
                    (((k * k : Nat) : Rat) * ((2 * N : Nat) : Rat)) / ((2 * r : Nat) : Rat) := by grind only
      rw [hrearr, rat_le_div_iff h2r_pos]
      exact rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le _)) (natCast_le (show 2 * r ≤ 2 * N by omega))
    grind only
  have hdiv_nn : (0 : Rat) ≤ ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) := by
    have hi := rat_inv_pos h2N_pos
    have hmul := rat_mul_nonneg (natCast_le (Nat.zero_le (k * k))) (show (0 : Rat) ≤ (((2 * N : Nat) : Rat))⁻¹ by grind only)
    have hdiv : ((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat) = ((k * k : Nat) : Rat) * (((2 * N : Nat) : Rat))⁻¹ := by grind only
    rw [hdiv]; exact hmul
  have hpow_le_base : ∀ (x y : Rat) (n : Nat), 0 ≤ x → x ≤ y → rpow x n ≤ rpow y n := by
    intro x y n hx hxy; induction n with
    | zero => simp [rpow]
    | succ n ihn =>
      simp only [rpow]
      have h1 := rat_mul_le_mul_of_nonneg_right (by grind only : 0 ≤ y) ihn
      have h2 := rat_mul_le_mul_of_nonneg_left (rpow_nonneg hx n) hxy
      grind only
  have hpow_div : ∀ (a b : Rat) (n : Nat), b ≠ 0 → rpow (a / b) n = rpow a n / rpow b n := by
    intro a b n hb; induction n with
    | zero => simp only [rpow]; grind only
    | succ n ihn =>
      simp only [rpow, ihn]
      have hne : rpow b n ≠ 0 := by
        clear ihn; induction n with
        | zero => simp [rpow]
        | succ m ihm => simp only [rpow]; grind only
      grind only
  have hpow_nat : ∀ (m n : Nat), rpow (m : Rat) n = ((m ^ n : Nat) : Rat) := by
    intro m n; induction n with
    | zero => rfl
    | succ n ihn =>
      have hp : m ^ (n + 1) = m ^ n * m := Nat.pow_succ ..
      simp only [rpow, ihn, hp]; grind only
  have hkk_pow : (k * k) ^ 8 = k ^ 16 := by
    rw [Nat.mul_pow, ← Nat.pow_add]
  have hL2_le_pow : ((L * L : Nat) : Rat) ≤ rpow (((k * k : Nat) : Rat) / ((2 * N : Nat) : Rat)) 8 := by
    rw [hpow_div _ _ 8 (by grind only), hpow_nat, hpow_nat, hkk_pow]
    rw [rat_le_div_iff (natCast_pos (Nat.pow_pos (show 0 < 2 * N by omega)))]
    have hpow' : (L * L) * (2 * N) ^ 8 ≤ k ^ 16 := by rw [Nat.mul_comm]; exact hpow
    have hR := natCast_le hpow'
    have hcast : (((L * L) * (2 * N) ^ 8 : Nat) : Rat) =
                 ((L * L : Nat) : Rat) * (((2 * N) ^ 8 : Nat) : Rat) := by grind only
    rw [← hcast]; exact hR
  have hL2_le : ((L * L : Nat) : Rat) ≤ rpow (1 + ((k * k : Nat) : Rat) / ((2 * r : Nat) : Rat)) 8 :=
    Rat.le_trans hL2_le_pow (hpow_le_base _ _ 8 hdiv_nn hbase_le)
  have hbt_nn := binomTail_nonneg L r
  have hmul := rat_mul_le_mul_of_nonneg_left hbt_nn hL2_le
  have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
  rw [rat_le_div_iff hL2_pos]
  exact Rat.le_trans hmul hdec1

/-- Pure arithmetic parameter lemma for freezing r = N - m ↦ N:
    given W, D, C_M, Ke ≥ 1, for all sufficiently large N there exists L ≥ 18
    satisfying all 5 quantitative bounds needed for freeze_r_bound_rel. -/
private theorem freeze_params_exist (W D C_M Ke : Nat) (hW : 1 ≤ W) (hCM : 1 ≤ C_M) (hKe : 1 ≤ Ke) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ∃ L : Nat, 18 ≤ L ∧
        48 * (C_M * W * (L + 1)) * Ke ≤ N ∧
        48 * (C_M * W * (L + 1)) + 4 * (16 * W * (L + 1) + 32) + 64 ≤ N ∧
        16 * (C_M * W * (L + 1)) * (16 * W * (L + 1) + 32) * (16 * W * (L + 1) + 32) * Ke ≤ N * N ∧
        (2 * N) ^ 8 * (L * L) ≤ (L / 9) ^ 16 ∧
        6400 * ((6 * (12 * D + 2)) * Ke) ^ 4 * N ^ 5 ≤ L ^ 8 := by
  have hpow_strict : ∀ k : Nat, 1 ≤ k → ∀ x y : Nat, x < y → x ^ k < y ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ihk =>
      intro x y hxy
      cases k with
      | zero => simp [Nat.pow_succ]; exact hxy
      | succ k' =>
        have ih := ihk (by omega) x y hxy
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le ih (by omega) (by omega)
  have hpow_le_cancel : ∀ x y : Nat, x ^ 11 ≤ y ^ 11 → x ≤ y := by
    intro x y hxy
    apply Classical.byContradiction; intro hgt
    have := hpow_strict 11 (by omega) y x (Nat.lt_of_not_ge hgt)
    exact Nat.not_le_of_gt this hxy
  refine ⟨1000 + (1000 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke + 1000) ^ 11 +
          (1000 * (6 * (12 * D + 2)) * Ke + 1000) ^ 44, fun N hN => ?_⟩
  have hN_ge_1000 : 1000 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hN
  have hN1 : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 1000) hN_ge_1000
  have hN_ge_p1 : (1000 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke + 1000) ^ 11 ≤ N :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hN
  have hN_ge_p2 : (1000 * (6 * (12 * D + 2)) * Ke + 1000) ^ 44 ≤ N :=
    Nat.le_trans (Nat.le_add_left _ _) hN
  have hN_ge_1000_11 : 1000 ^ 11 ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) 11) hN_ge_p1
  obtain ⟨L, hL_lo, hL_hi⟩ := exists_L_hi_7_11 N hN1
  have hL_ge_18 : 18 ≤ L := by
    apply Classical.byContradiction; intro hlt
    have h1 : (L + 1) ^ 11 ≤ 18 ^ 11 := Nat.pow_le_pow_left (Nat.lt_of_not_ge hlt) 11
    have h18_7 : 18 ^ 11 ≤ 1000 ^ 7 := by decide
    have h1000_N : 1000 ^ 7 ≤ N ^ 7 := Nat.pow_le_pow_left hN_ge_1000 7
    exact Nat.not_le_of_gt hL_hi (Nat.le_trans h1 (Nat.le_trans h18_7 h1000_N))
  have hL1_le : L + 1 ≤ 2 * L := by omega
  have hL1_bound : ∀ A : Nat, (2 * A) ^ 11 ≤ N → A * (L + 1) ≤ N := by
    intro A hA; apply hpow_le_cancel
    have h1 : A * (L + 1) ≤ (2 * A) * L := by
      have : (2 * A) * L = A * (2 * L) := by rw [Nat.mul_comm 2 A, Nat.mul_assoc]
      rw [this]; exact Nat.mul_le_mul_left A hL1_le
    have h2 : (A * (L + 1)) ^ 11 ≤ (2 * A) ^ 11 * L ^ 11 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 11
    have h3 : (2 * A) ^ 11 * L ^ 11 ≤ N * N ^ 7 := Nat.mul_le_mul hA hL_lo
    have h4 : N * N ^ 7 = N ^ 8 := by rw [← Nat.pow_succ']
    have h5 : N ^ 8 ≤ N ^ 11 := Nat.pow_le_pow_right hN1 (by decide)
    exact Nat.le_trans h2 (Nat.le_trans h3 (by rw [h4]; exact h5))
  have hL3_bound : ∀ A : Nat, (8 * A) ^ 11 ≤ N → A * (L + 1) ^ 3 ≤ N * N := by
    intro A hA; apply hpow_le_cancel
    have h1 : A * (L + 1) ^ 3 ≤ A * (2 * L) ^ 3 :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left hL1_le 3)
    have h2 : (A * (L + 1) ^ 3) ^ 11 ≤ (A * (2 * L) ^ 3) ^ 11 := Nat.pow_le_pow_left h1 11
    have h3 : (A * (2 * L) ^ 3) ^ 11 = (8 * A) ^ 11 * (L ^ 11) ^ 3 := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
      have h23 : (2 ^ 3) ^ 11 = 8 ^ 11 := by decide
      have hL33 : (L ^ 3) ^ 11 = (L ^ 11) ^ 3 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      rw [h23, hL33, Nat.mul_left_comm (A ^ 11) (8 ^ 11), ← Nat.mul_assoc]
    have h4 : (8 * A) ^ 11 * (L ^ 11) ^ 3 ≤ N * (N ^ 7) ^ 3 :=
      Nat.mul_le_mul hA (Nat.pow_le_pow_left hL_lo 3)
    have h5 : N * (N ^ 7) ^ 3 = (N * N) ^ 11 := by
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_add, ← Nat.pow_succ']
    exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5]; exact Nat.le_refl _))
  have hT0_le : 16 * W * (L + 1) + 32 ≤ (16 * W + 32) * (L + 1) := by
    rw [Nat.add_mul]; have : 32 ≤ 32 * (L + 1) := Nat.le_mul_of_pos_right 32 (Nat.succ_pos L); omega
  have hCT1 : 1 ≤ 16 * W + 32 := by omega
  have hlin_bound : (48 * C_M * W * Ke + 8 * (16 * W + 32)) * (L + 1) ≤ N := by
    apply hL1_bound
    have hle : 2 * (48 * C_M * W * Ke + 8 * (16 * W + 32)) ≤
               1000 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke + 1000 := by
      have h1 : C_M * W * Ke ≤ C_M * W * (16 * W + 32) * (16 * W + 32) * Ke := by
        have ha : C_M * W ≤ C_M * W * (16 * W + 32) := Nat.le_mul_of_pos_right _ hCT1
        have hb : C_M * W * (16 * W + 32) ≤ C_M * W * (16 * W + 32) * (16 * W + 32) := Nat.le_mul_of_pos_right _ hCT1
        exact Nat.mul_le_mul_right Ke (Nat.le_trans ha hb)
      have h2 : (16 * W + 32) ≤ C_M * W * (16 * W + 32) * (16 * W + 32) * Ke := by
        have ha : 16 * W + 32 ≤ (C_M * W) * (16 * W + 32) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hCM hW)
        have hb : C_M * W * (16 * W + 32) ≤ C_M * W * (16 * W + 32) * (16 * W + 32) := Nat.le_mul_of_pos_right _ hCT1
        have hc : C_M * W * (16 * W + 32) * (16 * W + 32) ≤ C_M * W * (16 * W + 32) * (16 * W + 32) * Ke := Nat.le_mul_of_pos_right _ hKe
        exact Nat.le_trans ha (Nat.le_trans hb hc)
      have h3 : 2 * (48 * C_M * W * Ke + 8 * (16 * W + 32)) =
                96 * (C_M * W * Ke) + 16 * (16 * W + 32) := by
        have ha : 48 * C_M * W * Ke = 48 * (C_M * W * Ke) := by rw [Nat.mul_assoc 48, Nat.mul_assoc 48]
        rw [ha, Nat.mul_add, ← Nat.mul_assoc 2 48, ← Nat.mul_assoc 2 8]
      have h4 : 1000 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke =
                1000 * (C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) := by
        rw [Nat.mul_assoc 1000, Nat.mul_assoc 1000, Nat.mul_assoc 1000, Nat.mul_assoc 1000]
      rw [h3, h4]
      have h96 := Nat.mul_le_mul_left 96 h1
      have h16 := Nat.mul_le_mul_left 16 h2
      have hsum := Nat.add_le_add h96 h16
      have h112 : 96 * (C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) +
                  16 * (C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) ≤
                  1000 * (C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      exact Nat.le_trans hsum (Nat.le_trans h112 (Nat.le_add_right _ _))
    exact Nat.le_trans (Nat.pow_le_pow_left hle 11) hN_ge_p1
  have h48MN_Ke : 48 * (C_M * W * (L + 1)) * Ke ≤ N := by
    have h1 : 48 * (C_M * W * (L + 1)) * Ke = 48 * C_M * W * Ke * (L + 1) := by
      rw [← Nat.mul_assoc 48, ← Nat.mul_assoc 48, Nat.mul_right_comm (48 * C_M * W) (L + 1) Ke]
    rw [h1]
    exact Nat.le_trans (Nat.mul_le_mul_right (L + 1) (Nat.le_add_right _ _)) hlin_bound
  have hMN_T0_le : 48 * (C_M * W * (L + 1)) + 4 * (16 * W * (L + 1) + 32) + 64 ≤ N := by
    have h1 : 48 * (C_M * W * (L + 1)) ≤ 48 * (C_M * W * (L + 1)) * Ke := Nat.le_mul_of_pos_right _ hKe
    have h1' : 48 * (C_M * W * (L + 1)) * Ke = 48 * C_M * W * Ke * (L + 1) := by
      rw [← Nat.mul_assoc 48, ← Nat.mul_assoc 48, Nat.mul_right_comm (48 * C_M * W) (L + 1) Ke]
    have h2 : 4 * (16 * W * (L + 1) + 32) + 64 ≤ 8 * (16 * W + 32) * (L + 1) := by
      have ha : 4 * (16 * W * (L + 1) + 32) ≤ 4 * ((16 * W + 32) * (L + 1)) := Nat.mul_le_mul_left 4 hT0_le
      have hb : 64 ≤ 4 * ((16 * W + 32) * (L + 1)) := by
        have : 32 ≤ 16 * W + 32 := by omega
        have : 64 ≤ (16 * W + 32) * (L + 1) := Nat.le_trans (by decide : 64 ≤ 32 * 2) (Nat.mul_le_mul this (by omega))
        exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by decide))
      have hc : 4 * ((16 * W + 32) * (L + 1)) + 4 * ((16 * W + 32) * (L + 1)) = 8 * (16 * W + 32) * (L + 1) := by
        rw [← Nat.add_mul, Nat.mul_assoc]
      exact Nat.le_trans (Nat.add_le_add ha hb) (by rw [hc]; exact Nat.le_refl _)
    have h1_rw : 48 * (C_M * W * (L + 1)) ≤ 48 * C_M * W * Ke * (L + 1) := by rw [← h1']; exact h1
    have hsum := Nat.add_le_add h1_rw h2
    rw [← Nat.add_mul, ← Nat.add_assoc] at hsum
    exact Nat.le_trans hsum hlin_bound
  have h16_L3 : 16 * (C_M * W * (L + 1)) * (16 * W * (L + 1) + 32) * (16 * W * (L + 1) + 32) * Ke ≤ N * N := by
    have hA : (8 * (16 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke)) ^ 11 ≤ N := by
      have hle : 8 * (16 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) ≤
                 1000 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke + 1000 := by
        have h1 : 8 * (16 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) =
                  128 * (C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) := by
          rw [Nat.mul_assoc 16, Nat.mul_assoc 16, Nat.mul_assoc 16, Nat.mul_assoc 16, ← Nat.mul_assoc 8 16]
        have h2 : 1000 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke =
                  1000 * (C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) := by
          rw [Nat.mul_assoc 1000, Nat.mul_assoc 1000, Nat.mul_assoc 1000, Nat.mul_assoc 1000]
        rw [h1, h2]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (Nat.le_add_right _ _)
      exact Nat.le_trans (Nat.pow_le_pow_left hle 11) hN_ge_p1
    have h3 := hL3_bound (16 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) hA
    have hle_lhs : 16 * (C_M * W * (L + 1)) * (16 * W * (L + 1) + 32) * (16 * W * (L + 1) + 32) * Ke ≤
                   (16 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) * (L + 1) ^ 3 := by
      have h1 : (16 * W * (L + 1) + 32) * (16 * W * (L + 1) + 32) ≤
                ((16 * W + 32) * (L + 1)) * ((16 * W + 32) * (L + 1)) := Nat.mul_le_mul hT0_le hT0_le
      have h2 := Nat.mul_le_mul_right Ke (Nat.mul_le_mul_left (16 * (C_M * W * (L + 1))) h1)
      have hL3 : (L + 1) ^ 3 = (L + 1) * ((L + 1) * (L + 1)) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      have hrearr1 : 16 * (C_M * W * (L + 1)) * ((16 * W * (L + 1) + 32) * (16 * W * (L + 1) + 32)) * Ke =
                     16 * (C_M * W * (L + 1)) * (16 * W * (L + 1) + 32) * (16 * W * (L + 1) + 32) * Ke := by
        rw [← Nat.mul_assoc (16 * (C_M * W * (L + 1))) (16 * W * (L + 1) + 32) (16 * W * (L + 1) + 32)]
      have hrearr2 : 16 * (C_M * W * (L + 1)) * (((16 * W + 32) * (L + 1)) * ((16 * W + 32) * (L + 1))) * Ke =
                     (16 * C_M * W * (16 * W + 32) * (16 * W + 32) * Ke) * (L + 1) ^ 3 := by
        rw [hL3]
        have ha : ((16 * W + 32) * (L + 1)) * ((16 * W + 32) * (L + 1)) =
                  ((16 * W + 32) * (16 * W + 32)) * ((L + 1) * (L + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (L + 1) (16 * W + 32), ← Nat.mul_assoc]
        rw [ha, ← Nat.mul_assoc 16, ← Nat.mul_assoc 16]
        rw [Nat.mul_assoc (16 * C_M * W) (L + 1), Nat.mul_left_comm (L + 1) ((16 * W + 32) * (16 * W + 32))]
        rw [← Nat.mul_assoc (16 * C_M * W), Nat.mul_right_comm _ ((L + 1) * ((L + 1) * (L + 1))) Ke]
        rw [Nat.mul_assoc (16 * C_M * W) (16 * W + 32) (16 * W + 32)]
      rw [hrearr1, hrearr2] at h2; exact h2
    exact Nat.le_trans hle_lhs h3
  have hbt_pow : (2 * N) ^ 8 * (L * L) ≤ (L / 9) ^ 16 := by
    apply hpow_le_cancel
    have h20 : L + 1 ≤ 20 * (L / 9) := by omega
    have hN7_lt : N ^ 7 ≤ 20 ^ 11 * (L / 9) ^ 11 :=
      Nat.le_trans (Nat.le_of_lt hL_hi) (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h20 11)
    have hLHS : ((2 * N) ^ 8 * (L * L)) ^ 11 ≤ 2 ^ 88 * N ^ 102 := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
      have h1 : (2 ^ 8) ^ 11 = 2 ^ 88 := by rw [← Nat.pow_mul]
      have h2 : (N ^ 8) ^ 11 = N ^ 88 := by rw [← Nat.pow_mul]
      have h3 : L ^ 11 * L ^ 11 ≤ N ^ 7 * N ^ 7 := Nat.mul_le_mul hL_lo hL_lo
      have h4 : N ^ 88 * (N ^ 7 * N ^ 7) = N ^ 102 := by rw [← Nat.pow_add, ← Nat.pow_add]
      rw [h1, h2, Nat.mul_assoc (2 ^ 88)]
      exact Nat.mul_le_mul_left (2 ^ 88) (Nat.le_trans (Nat.mul_le_mul_left (N ^ 88) h3) (by rw [h4]; exact Nat.le_refl _))
    have hRHS : N ^ 112 ≤ 20 ^ 176 * ((L / 9) ^ 16) ^ 11 := by
      have h1 := Nat.pow_le_pow_left hN7_lt 16
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have h2 : ((L / 9) ^ 16) ^ 11 = (L / 9) ^ (11 * 16) := by rw [← Nat.pow_mul]
      rw [h2]; exact h1
    have hconst : 2 ^ 88 * 20 ^ 176 ≤ N ^ 10 := by
      have hN_big : 2 ^ 9 * 20 ^ 18 ≤ N := by
        have h2 : 2 ^ 9 * 20 ^ 18 ≤ 20 ^ 3 * 20 ^ 18 := Nat.mul_le_mul_right _ (by decide)
        have h3 : 20 ^ 3 * 20 ^ 18 = 20 ^ 21 := by rw [← Nat.pow_add]
        have h4 : 20 ^ 21 ≤ (20 ^ 2) ^ 11 := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
        have h5 : (20 ^ 2) ^ 11 ≤ 1000 ^ 11 := Nat.pow_le_pow_left (by decide) 11
        exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (Nat.le_trans h5 hN_ge_1000_11))
      have h10 := Nat.pow_le_pow_left hN_big 10
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h10
      have h2a : 2 ^ 88 ≤ 2 ^ (9 * 10) := Nat.pow_le_pow_right (by decide) (by decide)
      have h2b : 20 ^ 176 ≤ 20 ^ (18 * 10) := Nat.pow_le_pow_right (by decide) (by decide)
      exact Nat.le_trans (Nat.mul_le_mul h2a h2b) h10
    have hmul : 2 ^ 88 * 20 ^ 176 * N ^ 102 ≤ N ^ 112 := by
      have h1 := Nat.mul_le_mul_right (N ^ 102) hconst
      have hN112 : N ^ 10 * N ^ 102 = N ^ 112 := by rw [← Nat.pow_add]
      rw [hN112] at h1; exact h1
    have hcomb : 20 ^ 176 * ((2 * N) ^ 8 * (L * L)) ^ 11 ≤ 20 ^ 176 * ((L / 9) ^ 16) ^ 11 := by
      have h1 := Nat.mul_le_mul_left (20 ^ 176) hLHS
      have h2 : 20 ^ 176 * (2 ^ 88 * N ^ 102) = 2 ^ 88 * 20 ^ 176 * N ^ 102 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (20 ^ 176) (2 ^ 88)]
      rw [h2] at h1
      exact Nat.le_trans h1 (Nat.le_trans hmul hRHS)
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
  have hpow8 : 6400 * ((6 * (12 * D + 2)) * Ke) ^ 4 * N ^ 5 ≤ L ^ 8 := by
    apply hpow_le_cancel
    have h2L : N ^ 7 ≤ 2 ^ 11 * L ^ 11 :=
      Nat.le_trans (Nat.le_of_lt hL_hi) (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL1_le 11)
    have h88 : N ^ 56 ≤ 2 ^ 88 * (L ^ 8) ^ 11 := by
      have h1 := Nat.pow_le_pow_left h2L 8
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      have h2 : (L ^ 8) ^ 11 = L ^ (11 * 8) := by rw [← Nat.pow_mul]
      rw [h2]; exact h1
    have hN_ge : 2 ^ 88 * (6400 * ((6 * (12 * D + 2)) * Ke) ^ 4) ^ 11 ≤ N := by
      have hbase : 2 ^ 8 * 6400 * ((6 * (12 * D + 2)) * Ke) ^ 4 ≤ (1000 * (6 * (12 * D + 2)) * Ke + 1000) ^ 4 := by
        have h1 : 256 * 6400 ≤ 1000 ^ 4 := by decide
        have h2 : (1000 * ((6 * (12 * D + 2)) * Ke)) ^ 4 ≤ (1000 * (6 * (12 * D + 2)) * Ke + 1000) ^ 4 := by
          apply Nat.pow_le_pow_left
          rw [← Nat.mul_assoc 1000]; exact Nat.le_add_right _ _
        rw [Nat.mul_pow] at h2
        have h3 : 2 ^ 8 * 6400 = 256 * 6400 := by decide
        rw [h3]
        exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h2
      have h11 := Nat.pow_le_pow_left hbase 11
      rw [Nat.mul_pow (2 ^ 8 * 6400), ← Nat.pow_mul _ 4 11, ← Nat.pow_mul _ 4 11] at h11
      have hrearr : 2 ^ 88 * (6400 * ((6 * (12 * D + 2)) * Ke) ^ 4) ^ 11 =
                    (2 ^ 8 * 6400) ^ 11 * ((6 * (12 * D + 2)) * Ke) ^ (4 * 11) := by
        rw [Nat.mul_pow 6400, Nat.mul_pow (2 ^ 8) 6400, ← Nat.pow_mul 2 8 11, ← Nat.pow_mul _ 4 11, ← Nat.mul_assoc]
      rw [hrearr]
      have h44 : (1000 * (6 * (12 * D + 2)) * Ke + 1000) ^ (4 * 11) =
                 (1000 * (6 * (12 * D + 2)) * Ke + 1000) ^ 44 := by rw [show 4 * 11 = 44 from rfl]
      rw [h44] at h11
      exact Nat.le_trans h11 hN_ge_p2
    have h1 : 2 ^ 88 * (6400 * ((6 * (12 * D + 2)) * Ke) ^ 4 * N ^ 5) ^ 11 ≤ 2 ^ 88 * (L ^ 8) ^ 11 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc (2 ^ 88)]
      have h3 := Nat.mul_le_mul_right (N ^ 55) hN_ge
      have h56 : N * N ^ 55 = N ^ 56 := by rw [← Nat.pow_succ']
      rw [h56] at h3
      exact Nat.le_trans h3 h88
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  exact ⟨L, hL_ge_18, h48MN_Ke, hMN_T0_le, h16_L3, hbt_pow, hpow8⟩

/-- Pure rational comparison: if 6400 * (C_B * Ke)^4 * N^5 ≤ L^8 and 1/eps ≤ Ke,
    then (C_B / L^2) * finSum (N + 1) u_ssrw ≤ eps * b_ref N. -/
private theorem freeze_tail_le_eps_b (C_B Ke L N : Nat) (eps : Rat)
    (heps : 0 < eps) (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hKe_ge : 1 / eps ≤ (Ke : Rat))
    (hpow8 : 6400 * (C_B * Ke) ^ 4 * N ^ 5 ≤ L ^ 8) :
    (C_B : Rat) / ((L * L : Nat) : Rat) * finSum (N + 1) u_ssrw ≤ eps * b_ref N := by
  let X : Rat := (C_B : Rat) / ((L * L : Nat) : Rat) * finSum (N + 1) u_ssrw
  let Y : Rat := eps * b_ref N
  have hL2_pos_nat : 0 < L * L := Nat.mul_pos hL1 hL1
  have hX_nn : 0 ≤ X := by
    have hS_nn : 0 ≤ finSum (N + 1) u_ssrw := finSum_nonneg (fun m _ => by have := u_ssrw_pos m; grind only)
    have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos hL2_pos_nat
    have hi := rat_inv_pos hL2_pos
    have hCB_nn : (0 : Rat) ≤ (C_B : Rat) := natCast_le (Nat.zero_le _)
    have hdiv_nn : (0 : Rat) ≤ (C_B : Rat) / ((L * L : Nat) : Rat) := by
      have h1 := rat_mul_nonneg hCB_nn (show (0 : Rat) ≤ (((L * L : Nat) : Rat))⁻¹ by grind only)
      have h2 : (C_B : Rat) / ((L * L : Nat) : Rat) = (C_B : Rat) * (((L * L : Nat) : Rat))⁻¹ := by grind only
      rw [h2]; exact h1
    exact rat_mul_nonneg hdiv_nn hS_nn
  have hY_nn : 0 ≤ Y := rat_mul_nonneg (by grind only) (by have := b_ref_pos N; grind only)
  have hX4_le_Y4 : rpow X 4 ≤ rpow Y 4 := by
    have hS2 := u_ssrw_sum_sq_le N
    have h4N1 : ((4 * N + 1 : Nat) : Rat) ≤ 5 * (N : Rat) := by
      have h1 : 4 * N + 1 ≤ 5 * N := by omega
      have hR := natCast_le h1; grind only
    have hS2_le : finSum (N + 1) u_ssrw * finSum (N + 1) u_ssrw ≤ 5 * (N : Rat) := Rat.le_trans hS2 h4N1
    have hS_nn : 0 ≤ finSum (N + 1) u_ssrw := finSum_nonneg (fun m _ => by have := u_ssrw_pos m; grind only)
    have hS4_le : rpow (finSum (N + 1) u_ssrw) 4 ≤ 25 * (N : Rat) * (N : Rat) := by
      have hS2_nn : 0 ≤ finSum (N + 1) u_ssrw * finSum (N + 1) u_ssrw := rat_mul_nonneg hS_nn hS_nn
      have h1 := rat_mul_le_mul_of_nonneg_left hS2_nn hS2_le
      have h2 := rat_mul_le_mul_of_nonneg_right (show (0 : Rat) ≤ 5 * (N : Rat) by have := natCast_le (Nat.zero_le N); grind only) hS2_le
      simp only [rpow]; grind only
    have hb4 := b_ref_lower N hN1
    have hb4_eq : 1 ≤ 256 * rpow (N : Rat) 3 * rpow (b_ref N) 4 := by
      have hcast : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by grind only
      have h4N : rpow ((4 * N : Nat) : Rat) 3 = 64 * rpow (N : Rat) 3 := by rw [hcast]; simp only [rpow]; grind only
      rw [h4N] at hb4; grind only
    have heps4 : 1 ≤ rpow (Ke : Rat) 4 * rpow eps 4 := by
      have h1 : 1 ≤ (Ke : Rat) * eps := by rw [rat_div_le_iff heps] at hKe_ge; grind only
      have hKe_nn : (0 : Rat) ≤ (Ke : Rat) * eps := by grind only
      have h2 := rat_mul_le_mul_of_nonneg_left hKe_nn h1
      have h2' : 1 ≤ ((Ke : Rat) * eps) * ((Ke : Rat) * eps) := Rat.le_trans h1 (by grind only)
      have h3 := rat_mul_le_mul_of_nonneg_left (rat_mul_nonneg hKe_nn hKe_nn) h2'
      have h4 : 1 ≤ ((Ke : Rat) * eps) * ((Ke : Rat) * eps) * (((Ke : Rat) * eps) * ((Ke : Rat) * eps)) := by grind only
      simp only [rpow] at *; grind only
    have hpow_nat : ∀ (m n : Nat), rpow (m : Rat) n = ((m ^ n : Nat) : Rat) := by
      intro m n; induction n with
      | zero => rfl
      | succ n ihn =>
        have hp : m ^ (n + 1) = m ^ n * m := Nat.pow_succ ..
        simp only [rpow, ihn, hp]; grind only
    have hL8_pos : (0 : Rat) < rpow ((L * L : Nat) : Rat) 4 := rpow_pos (natCast_pos hL2_pos_nat) 4
    have hX4_eq : rpow X 4 = rpow (C_B : Rat) 4 * rpow (finSum (N + 1) u_ssrw) 4 / rpow ((L * L : Nat) : Rat) 4 := by
      have hL2_ne : ((L * L : Nat) : Rat) ≠ 0 := natCast_ne_zero hL2_pos_nat
      simp only [X, rpow]; grind only
    have hY4_eq : rpow Y 4 = rpow eps 4 * rpow (b_ref N) 4 := by simp only [Y, rpow]; grind only
    rw [hX4_eq, hY4_eq, rat_div_le_iff hL8_pos]
    have hCB4_nn : 0 ≤ rpow (C_B : Rat) 4 := rpow_nonneg (natCast_le (Nat.zero_le _)) 4
    have hstep1 := rat_mul_le_mul_of_nonneg_left hCB4_nn hS4_le
    have hprod1 : 1 ≤ (256 * rpow (N : Rat) 3 * rpow (Ke : Rat) 4) * (rpow eps 4 * rpow (b_ref N) 4) := by
      have hnn1 : 0 ≤ 256 * rpow (N : Rat) 3 * rpow (b_ref N) 4 := by grind only
      have hm := rat_mul_le_mul_of_nonneg_left hnn1 heps4
      grind only
    have hR8 := natCast_le hpow8
    have hL8_eq : ((L ^ 8 : Nat) : Rat) = rpow ((L * L : Nat) : Rat) 4 := by
      rw [← hpow_nat L 8]; simp only [rpow]; grind only
    have hLHS8_eq : ((6400 * (C_B * Ke) ^ 4 * N ^ 5 : Nat) : Rat) =
                    rpow (C_B : Rat) 4 * (25 * (N : Rat) * (N : Rat)) * (256 * rpow (N : Rat) 3 * rpow (Ke : Rat) 4) := by
      have h1 := hpow_nat (C_B * Ke) 4
      have h2 := hpow_nat N 5
      have hc1 : ((6400 * (C_B * Ke) ^ 4 * N ^ 5 : Nat) : Rat) =
                 6400 * (((C_B * Ke) ^ 4 : Nat) : Rat) * ((N ^ 5 : Nat) : Rat) := by grind only
      rw [hc1, ← h1, ← h2]
      simp only [rpow]; grind only
    rw [hL8_eq, hLHS8_eq] at hR8
    have hnn_eb : 0 ≤ rpow eps 4 * rpow (b_ref N) 4 :=
      rat_mul_nonneg (rpow_nonneg (by grind only) 4) (rpow_nonneg (by have := b_ref_pos N; grind only) 4)
    have hstep2 := rat_mul_le_mul_of_nonneg_left
      (rat_mul_nonneg hCB4_nn (show 0 ≤ 25 * (N : Rat) * (N : Rat) by
        have := natCast_le (Nat.zero_le N); exact rat_mul_nonneg (by grind only) this))
      hprod1
    have hstep3 := rat_mul_le_mul_of_nonneg_right hnn_eb hR8
    grind only
  apply Classical.byContradiction; intro hgt
  have hlt : Y < X := by grind only
  have h2 : Y * Y < X * X := by
    have h1 := rat_mul_le_mul_of_nonneg_left hY_nn (show Y ≤ X by grind only)
    have hX_pos : 0 < X := by grind only
    have h2' := rat_mul_pos hX_pos (show 0 < X - Y by grind only)
    grind only
  have hY2_nn : 0 ≤ Y * Y := rat_mul_nonneg hY_nn hY_nn
  have hX2_pos : 0 < X * X := by
    have hX_pos : 0 < X := by grind only
    exact rat_mul_pos hX_pos hX_pos
  have h4 : (Y * Y) * (Y * Y) < (X * X) * (X * X) := by
    have h1 := rat_mul_le_mul_of_nonneg_left hY2_nn (show Y * Y ≤ X * X by grind only)
    have h2' := rat_mul_pos hX2_pos (show 0 < X * X - Y * Y by grind only)
    grind only
  simp only [rpow] at hX4_le_Y4; grind only

/-- Relative freezing bound: for every K : KComb and every ε > 0, for sufficiently large N,
    |S_N - T_N| ≤ ε * T_N + ε * b_ref N,
    where S_N = sum_{m=0}^N P_vert K.p (2*(N-m)) 0 (2*m) * u_ssrw m
    and   T_N = sum_{m=0}^N P_vert K.p (2*N) 0 (2*m) * u_ssrw m. -/
theorem freeze_r_bound_rel (K : KComb) (eps : Rat) (heps : 0 < eps) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      (finSum (N + 1) (fun m => P_vert K.p (2 * (N - m)) 0 (2 * m) * u_ssrw m) -
       finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m)).abs ≤
      eps * finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m) + eps * b_ref N := by
  let a := bMin K
  let b := bMax K
  let W := (b - a).toNat + 1
  let D := (a.natAbs + b.natAbs + 1) * W
  have ha : a ≤ 0 := bMin_le_zero K
  have hb : 0 ≤ b := zero_le_bMax K
  have hW_pos : 1 ≤ W := by simp only [W]; omega
  have hp_in : ∀ y, 0 ≤ K.p y ∧ K.p y ≤ 1 / 2 := fun y => ⟨by have := KComb_p_pos K y; grind only, KComb_p_le_half K y⟩
  have hp_out : ∀ y, y < a ∨ b < y → K.p y = 1 / 2 := KComb_p_outside K
  have hpmin_pos : 0 < KComb_pMin K := (KComb_pMin_bounds K).1
  obtain ⟨C_M, hCM1, hpow4⟩ := exists_rpow_ge_four (1 + KComb_pMin K) (by grind only)
  obtain ⟨K_eps, hK_eps⟩ := rat_exists_nat_ge (1 / eps)
  let Ke : Nat := K_eps + 1
  have hKe_pos : 1 ≤ Ke := by omega
  have hKe_ge : 1 / eps ≤ (Ke : Rat) := by grind only
  let C_B : Nat := 6 * (12 * D + 2)
  obtain ⟨N0, hN0⟩ := freeze_params_exist W D C_M Ke hW_pos hCM1 hKe_pos
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L, hL_ge_18, h48MN_Ke, hMN_T0_le, h16_L3, hbt_pow, hpow8⟩ := hN0 N (by omega)
  let M_N : Nat := C_M * W * (L + 1)
  let T0 : Nat := 16 * W * (L + 1) + 32
  change 48 * M_N * Ke ≤ N at h48MN_Ke
  change 48 * M_N + 4 * T0 + 64 ≤ N at hMN_T0_le
  change 16 * M_N * T0 * T0 * Ke ≤ N * N at h16_L3
  -- 4) Final tail-to-b_ref comparison: C_B / L^2 * finSum (N + 1) u_ssrw ≤ eps * b_ref N!
  have htail_le_eps_b : (C_B : Rat) / ((L * L : Nat) : Rat) * finSum (N + 1) u_ssrw ≤ eps * b_ref N :=
    freeze_tail_le_eps_b C_B Ke L N eps heps hN1 (by omega) hKe_ge hpow8
  clear hN0 hpow8
  have hL2_pos_nat : 0 < L * L := Nat.mul_pos (by omega) (by omega)
  have h2WL_ge4 : 4 ≤ 2 * W * (L + 1) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hW_pos) (show 2 ≤ L + 1 by omega); omega
  have hL_le_2WL : L ≤ 2 * W * (L + 1) := by
    have := Nat.mul_le_mul (show 1 ≤ 2 * W by omega) (show L ≤ L + 1 by omega); omega
  -- Now combine EVERYTHING! For each m ≤ N, bound |P_vert (2*(N-m)) 0 (2m) - P_vert (2N) 0 (2m)|!
  have hB_unif : ∀ r, r ≤ N →
      (if L ≤ r then binomTail L r else 0) + 12 * (D : Rat) / ((L * L : Nat) : Rat) +
      rpow (1 / 2) (2 * W * (L + 1)) ≤ ((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat) := by
    intro r hrN
    have hbt : (if L ≤ r then binomTail L r else 0) ≤ 1 / ((L * L : Nat) : Rat) := by
      by_cases hLr : L ≤ r
      · simp only [hLr, ite_true]
        exact binomTail_le_inv_sq_of_pow N r L hrN hLr hL_ge_18 hbt_pow
      · simp only [hLr, ite_false]
        clear hbt_pow
        have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos hL2_pos_nat
        have := rat_inv_pos hL2_pos; grind only
    clear hbt_pow
    have hexp_le : rpow (1 / 2 : Rat) (2 * W * (L + 1)) ≤ 1 / ((L * L : Nat) : Rat) := by
      have hsq := nat_sq_le_rpow_two (2 * W * (L + 1)) h2WL_ge4
      have hL2_le : ((L * L : Nat) : Rat) ≤ (((2 * W * (L + 1)) * (2 * W * (L + 1)) : Nat) : Rat) :=
        natCast_le (Nat.mul_le_mul hL_le_2WL hL_le_2WL)
      have hge := Rat.le_trans hL2_le hsq
      have h2_inv : ∀ n : Nat, rpow (1 / 2 : Rat) n * rpow 2 n = 1 := by
        intro n; induction n with | zero => simp [rpow] | succ n ihn => simp only [rpow]; grind only
      have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos hL2_pos_nat
      rw [rat_le_div_iff hL2_pos]
      have hnn := rpow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind only) (2 * W * (L + 1))
      have hmul := rat_mul_le_mul_of_nonneg_left hnn hge
      rw [h2_inv] at hmul; exact hmul
    have hL2_ne : ((L * L : Nat) : Rat) ≠ 0 := natCast_ne_zero hL2_pos_nat
    have hcast : ((12 * D + 2 : Nat) : Rat) = 12 * (D : Rat) + 2 := by grind only
    rw [hcast]; grind only
  clear hbt_pow
  -- Termwise bound for EVERY m ≤ N:
  have hterm_diff : ∀ m, m < N + 1 →
      (P_vert K.p (2 * (N - m)) 0 (2 * m) - P_vert K.p (2 * N) 0 (2 * m)).abs ≤
      eps * P_vert K.p (2 * N) 0 (2 * m) + (C_B : Rat) / ((L * L : Nat) : Rat) := by
    intro m hm
    have hPV_nn : ∀ r, 0 ≤ P_vert K.p (2 * r) 0 (2 * m) := by
      intro r; rw [P_vert_eq_path_sum]
      have hpow_nn : (0 : Rat) ≤ 1 / rpow 2 (2 * r) := by
        have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
        have hi := rat_inv_pos this; grind only
      apply rat_mul_nonneg hpow_nn
      have h0 : listSum ((allPaths (2 * r)).map (fun _ => (0 : Rat))) = 0 :=
        listSum_eq_zero _ _ (fun _ _ => rfl)
      have hle := listSum_le (allPaths (2 * r)) (fun _ => (0 : Rat))
        (fun w => if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) else 0) (fun w _ => by
          split
          · exact geomSumProb_nonneg _ (fun q hq => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq; exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩) _
          · exact Rat.le_refl)
      rw [h0] at hle; exact hle
    by_cases hbig : M_N ≤ m
    · -- LARGE m ≥ M_N: both P_vert(2(N-m)) and P_vert(2N) are bounded by P_vert_large_m_bound!
      have h1 := Rat.le_trans (P_vert_large_m_bound K (N - m) m L C_M (by omega) hCM1 hpow4 hbig) (hB_unif (N - m) (by omega))
      have h2 := Rat.le_trans (P_vert_large_m_bound K N m L C_M (by omega) hCM1 hpow4 hbig) (hB_unif N (Nat.le_refl N))
      have hnn1 := hPV_nn (N - m)
      have hnn2 := hPV_nn N
      have hCB_ge : 2 * (((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat)) ≤ (C_B : Rat) / ((L * L : Nat) : Rat) := by
        have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos hL2_pos_nat
        have hcast : (C_B : Rat) = 6 * ((12 * D + 2 : Nat) : Rat) := by simp only [C_B]; grind only
        have hD_nn : (0 : Rat) ≤ ((12 * D + 2 : Nat) : Rat) := natCast_le (Nat.zero_le _)
        have h1 : 2 * (((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat)) =
                  (2 * ((12 * D + 2 : Nat) : Rat)) / ((L * L : Nat) : Rat) := by grind only
        rw [h1, hcast]
        apply rat_div_le_div_of_nonneg hL2_pos; grind only
      have heps_nn : 0 ≤ eps * P_vert K.p (2 * N) 0 (2 * m) := rat_mul_nonneg (by grind only) hnn2
      simp only [Rat.abs]; split <;> grind only
    · -- SMALL m < M_N: use P_vert_eq_Q_skel and split into s + E < T0 and s + E ≥ T0!
      have hmlt : m < M_N := by omega
      rw [P_vert_eq_Q_skel K.p a b ha hb hp_out (2 * (N - m)) 0 (2 * m) ha hb,
          P_vert_eq_Q_skel K.p a b ha hb hp_out (2 * N) 0 (2 * m) ha hb]
      -- Pad the (2*(N-m) + 1) sum to (2*N + 1) and split into s + E < T0 vs s + E ≥ T0!
      let mainA : Rat := finSum (2 * N + 1) (fun s =>
        if (2 * N - s) % 2 = 0 ∧ s ≤ 2 * (N - m) then
          finSum ((2 * N - s) / 2 + 1) (fun E =>
            if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0)
        else 0)
      let mainB : Rat := finSum (2 * N + 1) (fun s =>
        if (2 * N - s) % 2 = 0 then
          finSum ((2 * N - s) / 2 + 1) (fun E =>
            if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * N - s) / 2) else 0)
        else 0)
      let tailA : Rat := finSum (2 * (N - m) + 1) (fun s =>
        if (2 * (N - m) - s) % 2 = 0 then
          finSum ((2 * (N - m) - s) / 2 + 1) (fun E =>
            if T0 ≤ s + E then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0)
        else 0)
      let tailB : Rat := finSum (2 * N + 1) (fun s =>
        if (2 * N - s) % 2 = 0 then
          finSum ((2 * N - s) / 2 + 1) (fun E =>
            if T0 ≤ s + E then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * N - s) / 2) else 0)
        else 0)
      -- 1) Exact splits: A = mainA + tailA and B = mainB + tailB!
      have hsplitB : finSum (2 * N + 1) (fun s =>
          if (2 * N - s) % 2 = 0 then
            finSum ((2 * N - s) / 2 + 1) (fun E => Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * N - s) / 2))
          else 0) = mainB + tailB := by
        simp only [mainB, tailB, ← finSum_add]
        apply finSum_congr; intro s _
        by_cases hpar : (2 * N - s) % 2 = 0
        · simp only [hpar, ite_true, ← finSum_add]
          apply finSum_congr; intro E _
          by_cases hlt : s + E < T0
          · simp only [hlt, show ¬(T0 ≤ s + E) by omega, ite_true, ite_false]; grind only
          · simp only [hlt, show T0 ≤ s + E by omega, ite_true, ite_false]; grind only
        · simp only [hpar, ite_false]; grind only
      have hsplitA : finSum (2 * (N - m) + 1) (fun s =>
          if (2 * (N - m) - s) % 2 = 0 then
            finSum ((2 * (N - m) - s) / 2 + 1) (fun E => Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2))
          else 0) = mainA + tailA := by
        -- First show mainA equals the unpadded (2*(N-m) + 1) sum!
        have hmainA_eq : mainA = finSum (2 * (N - m) + 1) (fun s =>
            if (2 * (N - m) - s) % 2 = 0 then
              finSum ((2 * (N - m) - s) / 2 + 1) (fun E =>
                if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0)
            else 0) := by
          have hpad_s : ∀ M, 2 * (N - m) + 1 ≤ M →
              finSum M (fun s =>
                if (2 * N - s) % 2 = 0 ∧ s ≤ 2 * (N - m) then
                  finSum ((2 * N - s) / 2 + 1) (fun E =>
                    if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0)
                else 0) =
              finSum (2 * (N - m) + 1) (fun s =>
                if (2 * (N - m) - s) % 2 = 0 then
                  finSum ((2 * (N - m) - s) / 2 + 1) (fun E =>
                    if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0)
                else 0) := by
            intro M hM; induction M with
            | zero => omega
            | succ M ihM =>
              by_cases hle : 2 * (N - m) + 1 ≤ M
              · rw [finSum_succ M, ihM hle]
                have hnot : ¬((2 * N - M) % 2 = 0 ∧ M ≤ 2 * (N - m)) := by omega
                simp only [hnot, ite_false]; grind only
              · have heq : M + 1 = 2 * (N - m) + 1 := by omega
                rw [heq]; apply finSum_congr; intro s hs
                have hsle : s ≤ 2 * (N - m) := by omega
                have hpar_iff : (2 * N - s) % 2 = 0 ↔ (2 * (N - m) - s) % 2 = 0 := by omega
                by_cases hpar : (2 * (N - m) - s) % 2 = 0
                · have hpar' := hpar_iff.mpr hpar
                  simp only [hsle, hpar, hpar', and_self, ite_true]
                  -- Pad E from (2*(N-m)-s)/2 + 1 to (2*N-s)/2 + 1 (note for E > (2*(N-m)-s)/2, phi_fps E ((2*(N-m)-s)/2) = 0!)
                  have hpadE : ∀ K', (2 * (N - m) - s) / 2 + 1 ≤ K' →
                      finSum K' (fun E => if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0) =
                      finSum ((2 * (N - m) - s) / 2 + 1) (fun E => if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0) := by
                    intro K' hK'; induction K' with
                    | zero => omega
                    | succ K' ihK' =>
                      by_cases hleK : (2 * (N - m) - s) / 2 + 1 ≤ K'
                      · rw [finSum_succ K', ihK' hleK]
                        have hphi0 : phi_fps K' ((2 * (N - m) - s) / 2) = 0 := fpsPow_F_eq_zero_of_lt K' _ (by omega)
                        rw [hphi0]; split <;> grind only
                      · have heqK : K' + 1 = (2 * (N - m) - s) / 2 + 1 := by omega
                        rw [heqK]
                  exact hpadE ((2 * N - s) / 2 + 1) (by omega)
                · have hnot : ¬((2 * N - s) % 2 = 0 ∧ s ≤ 2 * (N - m)) := fun ⟨h1, _⟩ => hpar (hpar_iff.mp h1)
                  simp only [hpar, hnot, ite_false]
          exact hpad_s (2 * N + 1) (by omega)
        rw [hmainA_eq]; simp only [tailA, ← finSum_add]
        apply finSum_congr; intro s _
        by_cases hpar : (2 * (N - m) - s) % 2 = 0
        · simp only [hpar, ite_true, ← finSum_add]
          apply finSum_congr; intro E _
          by_cases hlt : s + E < T0
          · simp only [hlt, show ¬(T0 ≤ s + E) by omega, ite_true, ite_false]; grind only
          · simp only [hlt, show T0 ≤ s + E by omega, ite_true, ite_false]; grind only
        · simp only [hpar, ite_false]; grind only
      -- 2) Bound |mainA - mainB| ≤ eps * mainB ≤ eps * B using phi_fps_multi_step_N!
      have hmain_diff : (mainA - mainB).abs ≤ eps * mainB := by
        -- Notice s + E < T0 ⇒ s < T0 ≤ 2*(N-m), so the `s ≤ 2*(N-m)` condition in mainA is automatic!
        have hmainA_clean : mainA = finSum (2 * N + 1) (fun s =>
            if (2 * N - s) % 2 = 0 then
              finSum ((2 * N - s) / 2 + 1) (fun E =>
                if s + E < T0 then Q_skel K.p a b (s + E) s 0 (2 * m) * phi_fps E ((2 * (N - m) - s) / 2) else 0)
            else 0) := by
          apply finSum_congr; intro s _
          by_cases hpar : (2 * N - s) % 2 = 0
          · by_cases hsle : s ≤ 2 * (N - m)
            · simp only [hpar, hsle, and_self, ite_true]
            · simp only [hpar, hsle, and_false, ite_true, ite_false]
              symm; apply finSum_eq_zero; intro E _
              have hnot : ¬(s + E < T0) := by omega
              simp only [hnot, ite_false]
          · simp only [hpar, false_and, ite_false]
        -- Show: (1 - eps) * mainB ≤ mainA ∧ mainA ≤ (1 + eps) * mainB!
        have hlo_hi : (1 - eps) * mainB ≤ mainA ∧ mainA ≤ (1 + eps) * mainB := by
          rw [hmainA_clean]
          have hterm_lh : ∀ s, s < 2 * N + 1 → (2 * N - s) % 2 = 0 → ∀ E, E < (2 * N - s) / 2 + 1 → s + E < T0 →
              (1 - eps) * phi_fps E ((2 * N - s) / 2) ≤ phi_fps E ((2 * (N - m) - s) / 2) ∧
              phi_fps E ((2 * (N - m) - s) / 2) ≤ (1 + eps) * phi_fps E ((2 * N - s) / 2) := by
            intro s hs hpar E hE hsE
            let N' : Nat := (2 * N - s) / 2
            have hsub : (2 * (N - m) - s) / 2 = N' - m := by simp only [N']; omega
            rw [hsub]
            by_cases hE0 : E = 0
            · subst hE0
              have hN'1 : N' ≠ 0 := by simp only [N']; omega
              have hN'm1 : N' - m ≠ 0 := by simp only [N']; omega
              have h1 : phi_fps 0 N' = 0 := by simp only [phi_fps, fpsPow, fpsOne, hN'1, ite_false]
              have h2 : phi_fps 0 (N' - m) = 0 := by simp only [phi_fps, fpsPow, fpsOne, hN'm1, ite_false]
              rw [h1, h2]; grind only
            · have hE1 : 1 ≤ E := by omega
              have hN'ge : N / 2 ≤ N' := by simp only [N']; omega
              have hNm_ge : N / 4 ≤ N' - m := by simp only [N']; omega
              have hmulti := phi_fps_multi_step_N E N' m hE1 (by simp only [N']; omega) (by simp only [N']; omega)
              have hphi_nn := phi_fps_nonneg E N'
              -- Upper: 24 * m / N' ≤ 48 * M_N / N ≤ 1 / Ke ≤ eps!
              have hup_eta : 24 * (m : Rat) / (N' : Rat) ≤ eps := by
                have hN'_pos : (0 : Rat) < (N' : Rat) := natCast_pos (by omega)
                rw [rat_div_le_iff hN'_pos]
                have h1 : 24 * m * Ke ≤ N' := by
                  have hle1 : 24 * m * Ke ≤ 24 * M_N * Ke := Nat.mul_le_mul_right Ke (Nat.mul_le_mul_left 24 (by omega))
                  have hle2 : 2 * (24 * M_N * Ke) = 48 * M_N * Ke := by grind only
                  omega
                have hR := natCast_le h1
                have hcast : ((24 * m * Ke : Nat) : Rat) = 24 * (m : Rat) * (Ke : Rat) := by grind only
                rw [hcast] at hR
                have h1e : 1 ≤ (Ke : Rat) * eps := by rw [rat_div_le_iff heps] at hKe_ge; grind only
                have hmul := rat_mul_le_mul_of_nonneg_left (show (0 : Rat) ≤ 24 * (m : Rat) by have := natCast_le (Nat.zero_le m); grind only) h1e
                have hmul2 := rat_mul_le_mul_of_nonneg_right (show (0 : Rat) ≤ eps by grind only) hR
                have hassoc : 24 * (m : Rat) * ((Ke : Rat) * eps) = 24 * (m : Rat) * (Ke : Rat) * eps := by grind only
                rw [hassoc] at hmul
                have hKe_pos_R : (0 : Rat) < (Ke : Rat) := natCast_pos hKe_pos
                have hi := rat_inv_pos hKe_pos_R
                have hne : (Ke : Rat) ≠ 0 := by grind only
                have hcancel := rat_mul_le_mul_of_nonneg_left (show (0 : Rat) ≤ ((Ke : Rat))⁻¹ by grind only) (Rat.le_trans hmul hmul2)
                grind only
              -- Lower: m * E^2 / (N' - m)^2 ≤ 16 * M_N * T0^2 / N^2 ≤ 1 / Ke ≤ eps!
              have hlo_eta : (m : Rat) * ((E * E : Nat) : Rat) / (((N' - m) * (N' - m) : Nat) : Rat) ≤ eps := by
                have hden_pos : (0 : Rat) < (((N' - m) * (N' - m) : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
                rw [rat_div_le_iff hden_pos]
                have h1 : m * (E * E) * Ke ≤ (N' - m) * (N' - m) := by
                  have hE2 : E * E ≤ T0 * T0 := Nat.mul_le_mul (by omega) (by omega)
                  have hmE2 : m * (E * E) * Ke ≤ M_N * (T0 * T0) * Ke :=
                    Nat.mul_le_mul_right Ke (Nat.mul_le_mul (by omega) hE2)
                  have h16_den : N * N ≤ 16 * ((N' - m) * (N' - m)) := by
                    have h4 : N ≤ 4 * (N' - m) + 3 := by omega
                    have hN'm_big : N ≤ 4 * (N' - m) := by simp only [N']; omega
                    have hsq := Nat.mul_le_mul hN'm_big hN'm_big
                    have : (4 * (N' - m)) * (4 * (N' - m)) = 16 * ((N' - m) * (N' - m)) := by grind only
                    omega
                  have h16m : 16 * (m * (E * E) * Ke) ≤ 16 * ((N' - m) * (N' - m)) := by
                    have hrearr : 16 * (M_N * (T0 * T0) * Ke) = 16 * M_N * T0 * T0 * Ke := by grind only
                    have := Nat.mul_le_mul_left 16 hmE2
                    omega
                  omega
                have hR := natCast_le h1
                have hcast : ((m * (E * E) * Ke : Nat) : Rat) = (m : Rat) * ((E * E : Nat) : Rat) * (Ke : Rat) := by grind only
                rw [hcast] at hR
                have h1e : 1 ≤ (Ke : Rat) * eps := by rw [rat_div_le_iff heps] at hKe_ge; grind only
                have hnum_nn : 0 ≤ (m : Rat) * ((E * E : Nat) : Rat) :=
                  rat_mul_nonneg (natCast_le (Nat.zero_le _)) (natCast_le (Nat.zero_le _))
                have hmul := rat_mul_le_mul_of_nonneg_left hnum_nn h1e
                have hmul2 := rat_mul_le_mul_of_nonneg_right (show (0 : Rat) ≤ eps by grind only) hR
                have hassoc : (m : Rat) * ((E * E : Nat) : Rat) * ((Ke : Rat) * eps) =
                              (m : Rat) * ((E * E : Nat) : Rat) * (Ke : Rat) * eps := by grind only
                rw [hassoc] at hmul
                have hKe_pos_R : (0 : Rat) < (Ke : Rat) := natCast_pos hKe_pos
                have hi := rat_inv_pos hKe_pos_R
                have hne : (Ke : Rat) ≠ 0 := by grind only
                have hcancel := rat_mul_le_mul_of_nonneg_left (show (0 : Rat) ≤ ((Ke : Rat))⁻¹ by grind only) (Rat.le_trans hmul hmul2)
                grind only
              have hlo' := rat_mul_le_mul_of_nonneg_right hphi_nn (show 1 - eps ≤ 1 - (m : Rat) * ((E * E : Nat) : Rat) / (((N' - m) * (N' - m) : Nat) : Rat) by grind only)
              have hup' := rat_mul_le_mul_of_nonneg_right hphi_nn (show 1 + 24 * (m : Rat) / (N' : Rat) ≤ 1 + eps by grind only)
              exact ⟨Rat.le_trans hlo' hmulti.1, Rat.le_trans hmulti.2 hup'⟩
          constructor
          · simp only [mainB, ← finSum_mul_left]
            apply finSum_le; intro s hs
            by_cases hpar : (2 * N - s) % 2 = 0
            · simp only [hpar, ite_true, ← finSum_mul_left]
              apply finSum_le; intro E hE
              by_cases hsE : s + E < T0
              · simp only [hsE, ite_true]
                have hq_nn := Q_skel_nonneg K.p hp_in a b (s + E) s 0 (2 * m)
                have hmul := rat_mul_le_mul_of_nonneg_left hq_nn (hterm_lh s hs hpar E hE hsE).1
                grind only
              · simp only [hsE, ite_false]; grind only
            · simp only [hpar, ite_false]; grind only
          · simp only [mainB, ← finSum_mul_left]
            apply finSum_le; intro s hs
            by_cases hpar : (2 * N - s) % 2 = 0
            · simp only [hpar, ite_true, ← finSum_mul_left]
              apply finSum_le; intro E hE
              by_cases hsE : s + E < T0
              · simp only [hsE, ite_true]
                have hq_nn := Q_skel_nonneg K.p hp_in a b (s + E) s 0 (2 * m)
                have hmul := rat_mul_le_mul_of_nonneg_left hq_nn (hterm_lh s hs hpar E hE hsE).2
                grind only
              · simp only [hsE, ite_false]; grind only
            · simp only [hpar, ite_false]; grind only
        simp only [Rat.abs]; split <;> grind only
      -- 3) Bound tailA and tailB using Q_skel_tail_via_path + hB_unif!
      have htailA_le : tailA ≤ 2 * (((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat)) :=
        Rat.le_trans (Q_skel_tail_via_path K (N - m) (2 * m) L (by omega))
          (rat_mul_le_mul_of_nonneg_left (by grind only) (hB_unif (N - m) (by omega)))
      have htailB_le : tailB ≤ 2 * (((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat)) :=
        Rat.le_trans (Q_skel_tail_via_path K N (2 * m) L (by omega))
          (rat_mul_le_mul_of_nonneg_left (by grind only) (hB_unif N (Nat.le_refl N)))
      have htailA_nn : 0 ≤ tailA := finSum_nonneg (fun s _ => by
        split
        · exact finSum_nonneg (fun E _ => by
            split
            · exact rat_mul_nonneg (Q_skel_nonneg K.p hp_in a b (s + E) s 0 (2 * m)) (phi_fps_nonneg E _)
            · exact Rat.le_refl)
        · exact Rat.le_refl)
      have htailB_nn : 0 ≤ tailB := finSum_nonneg (fun s _ => by
        split
        · exact finSum_nonneg (fun E _ => by
            split
            · exact rat_mul_nonneg (Q_skel_nonneg K.p hp_in a b (s + E) s 0 (2 * m)) (phi_fps_nonneg E _)
            · exact Rat.le_refl)
        · exact Rat.le_refl)
      have hCB_ge4 : 4 * (((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat)) ≤ (C_B : Rat) / ((L * L : Nat) : Rat) := by
        have hL2_pos : (0 : Rat) < ((L * L : Nat) : Rat) := natCast_pos hL2_pos_nat
        have hcast : (C_B : Rat) = 6 * ((12 * D + 2 : Nat) : Rat) := by simp only [C_B]; grind only
        have hD_nn : (0 : Rat) ≤ ((12 * D + 2 : Nat) : Rat) := natCast_le (Nat.zero_le _)
        have h1 : 4 * (((12 * D + 2 : Nat) : Rat) / ((L * L : Nat) : Rat)) =
                  (4 * ((12 * D + 2 : Nat) : Rat)) / ((L * L : Nat) : Rat) := by grind only
        rw [h1, hcast]
        apply rat_div_le_div_of_nonneg hL2_pos; grind only
      have hmainB_le : mainB ≤ mainB + tailB := by grind only
      have heps_le : eps * mainB ≤ eps * (mainB + tailB) := rat_mul_le_mul_of_nonneg_left (by grind only) hmainB_le
      rw [hsplitA, hsplitB]
      simp only [Rat.abs] at hmain_diff ⊢
      split at hmain_diff <;> split <;> grind only
  -- Sum hterm_diff * u_ssrw m over m = 0 .. N!
  have habs_sum :
      (finSum (N + 1) (fun m => P_vert K.p (2 * (N - m)) 0 (2 * m) * u_ssrw m) -
       finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m)).abs ≤
      finSum (N + 1) (fun m => (P_vert K.p (2 * (N - m)) 0 (2 * m) - P_vert K.p (2 * N) 0 (2 * m)).abs * u_ssrw m) := by
    rw [finSum_sub]
    have htri : ∀ M (f : Nat → Rat), (finSum M f).abs ≤ finSum M (fun m => (f m).abs) := by
      intro M f; induction M with
      | zero => simp [finSum, Rat.abs]
      | succ M ihM =>
        rw [finSum_succ, finSum_succ]
        simp only [Rat.abs] at ihM ⊢
        split at ihM <;> split <;> split <;> grind only
    have h1 := htri (N + 1) (fun m => P_vert K.p (2 * (N - m)) 0 (2 * m) * u_ssrw m - P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m)
    clear htri hB_unif hterm_diff
    have habs_mul : ∀ (x y : Rat), 0 < y → (x * y).abs = x.abs * y := by
      intro x y hy
      simp only [Rat.abs]
      split <;> split
      · rfl
      · rename_i h1' h2'
        have := rat_mul_pos (show 0 < -x by grind only) hy
        grind only
      · rename_i h1' h2'
        have := rat_mul_nonneg (show 0 ≤ x by grind only) (show 0 ≤ y by grind only)
        grind only
      · grind only
    have h2 : finSum (N + 1) (fun m => (P_vert K.p (2 * (N - m)) 0 (2 * m) * u_ssrw m - P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m).abs) =
              finSum (N + 1) (fun m => (P_vert K.p (2 * (N - m)) 0 (2 * m) - P_vert K.p (2 * N) 0 (2 * m)).abs * u_ssrw m) := by
      apply finSum_congr; intro m _
      have hfac : P_vert K.p (2 * (N - m)) 0 (2 * m) * u_ssrw m - P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m =
                  (P_vert K.p (2 * (N - m)) 0 (2 * m) - P_vert K.p (2 * N) 0 (2 * m)) * u_ssrw m := by grind only
      rw [hfac, habs_mul _ _ (u_ssrw_pos m)]
    rw [← h2]; exact h1
  have hsum_le : finSum (N + 1) (fun m => (P_vert K.p (2 * (N - m)) 0 (2 * m) - P_vert K.p (2 * N) 0 (2 * m)).abs * u_ssrw m) ≤
      eps * finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m) +
      (C_B : Rat) / ((L * L : Nat) : Rat) * finSum (N + 1) u_ssrw := by
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_le; intro m hm
    have hu_nn : 0 ≤ u_ssrw m := by have := u_ssrw_pos m; grind only
    have h1 := rat_mul_le_mul_of_nonneg_right hu_nn (hterm_diff m hm)
    grind only
  exact Rat.le_trans habs_sum (Rat.le_trans hsum_le (by grind only))

/-! ## Section 6D: Frozen-Sum Asymptotic (`T_N / b_ref N → 1 / √(2 A_K)`) -/

/-- Exact path probability P(S_n = y ∧ L(S, j0) = k) for 1D SSRW of length n. -/
private def walkCount (n : Nat) (y j0 : Int) (k : Nat) : Rat :=
  (1 / rpow 2 n) *
    listSum ((allPaths n).map (fun w => if endPos w = y ∧ locTime w j0 = k then 1 else 0))

/-- One-step recurrence for walkCount. -/
private theorem walkCount_succ (n : Nat) (y j0 : Int) (k : Nat) :
    walkCount (n + 1) y j0 k =
    if y = j0 then
      if k = 0 then 0
      else ((1 : Rat) / 2) * walkCount n (y - 1) j0 (k - 1) +
           ((1 : Rat) / 2) * walkCount n (y + 1) j0 (k - 1)
    else
      ((1 : Rat) / 2) * walkCount n (y - 1) j0 k +
      ((1 : Rat) / 2) * walkCount n (y + 1) j0 k := by
  simp only [walkCount, allPaths, List.map_append, listSum_append, List.map_map]
  have hlt : ∀ (b : Bool) (w : List Bool),
      locTime (b :: w) j0 = (if endPos w + stepDelta b = j0 then 1 else 0) + locTime w j0 := by
    intro b w
    simp only [locTime, visitPos, endPos, List.filter]
    by_cases h : endPos w + stepDelta b = j0
    · simp only [h, decide_true, ite_true, List.length_cons]; omega
    · simp only [h, decide_false, ite_false]; omega
  have hpow : (1 : Rat) / rpow 2 (n + 1) = ((1 : Rat) / 2) * (1 / rpow 2 n) := by
    have hne : rpow (2 : Rat) n ≠ 0 := by have := rpow_pos (show (0 : Rat) < 2 by grind only) n; grind only
    simp only [rpow]; grind only
  rw [hpow]
  have hT : listSum ((allPaths n).map ((fun w => if endPos w = y ∧ locTime w j0 = k then (1 : Rat) else 0) ∘ (true :: ·))) =
      if y = j0 then
        if k = 0 then 0
        else listSum ((allPaths n).map (fun w => if endPos w = y - 1 ∧ locTime w j0 = k - 1 then 1 else 0))
      else listSum ((allPaths n).map (fun w => if endPos w = y - 1 ∧ locTime w j0 = k then 1 else 0)) := by
    by_cases hy : y = j0
    · subst hy; simp only [ite_true]
      by_cases hk : k = 0
      · subst hk; simp only [ite_true]
        apply listSum_eq_zero; intro w _
        dsimp only [Function.comp_apply]
        simp only [hlt, endPos, stepDelta, ite_true]
        by_cases h1 : endPos w + 1 = y
        · simp only [h1, ite_true, true_and, show ¬(1 + locTime w y = 0) by omega, ite_false]
        · simp only [h1, false_and, ite_false]
      · simp only [hk, ite_false]
        apply listSum_congr; intro w _
        dsimp only [Function.comp_apply]
        simp only [hlt, endPos, stepDelta, ite_true]
        by_cases h1 : endPos w + 1 = y
        · have h1' : endPos w = y - 1 := by omega
          by_cases h2 : locTime w y = k - 1
          · have h2' : 1 + locTime w y = k := by omega
            simp only [h1, ite_true, h2', and_self]; simp only [h1', h2, and_self, ite_true]
          · have h2' : ¬(1 + locTime w y = k) := by omega
            simp only [h1, ite_true, h2', and_false, ite_false]; simp only [h2, and_false, ite_false]
        · have h1' : ¬(endPos w = y - 1) := by omega
          simp only [h1, false_and, ite_false]; simp only [h1', false_and, ite_false]
    · simp only [hy, ite_false]
      apply listSum_congr; intro w _
      dsimp only [Function.comp_apply]
      simp only [hlt, endPos, stepDelta, ite_true]
      by_cases h1 : endPos w + 1 = y
      · have h1' : endPos w = y - 1 := by omega
        by_cases hk' : locTime w j0 = k <;> simp [h1, h1', hy, hk']
      · have h1' : ¬(endPos w = y - 1) := by omega
        simp only [h1, false_and, ite_false]; simp only [h1', false_and, ite_false]
  have hF : listSum ((allPaths n).map ((fun w => if endPos w = y ∧ locTime w j0 = k then (1 : Rat) else 0) ∘ (false :: ·))) =
      if y = j0 then
        if k = 0 then 0
        else listSum ((allPaths n).map (fun w => if endPos w = y + 1 ∧ locTime w j0 = k - 1 then 1 else 0))
      else listSum ((allPaths n).map (fun w => if endPos w = y + 1 ∧ locTime w j0 = k then 1 else 0)) := by
    by_cases hy : y = j0
    · subst hy; simp only [ite_true]
      by_cases hk : k = 0
      · subst hk; simp only [ite_true]
        apply listSum_eq_zero; intro w _
        dsimp only [Function.comp_apply]
        simp only [hlt, endPos, stepDelta, Bool.false_eq_true, ite_false]
        by_cases h1 : endPos w + -1 = y
        · simp only [h1, ite_true, true_and, show ¬(1 + locTime w y = 0) by omega, ite_false]
        · simp only [h1, false_and, ite_false]
      · simp only [hk, ite_false]
        apply listSum_congr; intro w _
        dsimp only [Function.comp_apply]
        simp only [hlt, endPos, stepDelta, Bool.false_eq_true, ite_false]
        by_cases h1 : endPos w + -1 = y
        · have h1' : endPos w = y + 1 := by omega
          by_cases h2 : locTime w y = k - 1
          · have h2' : 1 + locTime w y = k := by omega
            simp only [h1, ite_true, h2', and_self]; simp only [h1', h2, and_self, ite_true]
          · have h2' : ¬(1 + locTime w y = k) := by omega
            simp only [h1, ite_true, h2', and_false, ite_false]; simp only [h2, and_false, ite_false]
        · have h1' : ¬(endPos w = y + 1) := by omega
          simp only [h1, false_and, ite_false]; simp only [h1', false_and, ite_false]
    · simp only [hy, ite_false]
      apply listSum_congr; intro w _
      dsimp only [Function.comp_apply]
      simp only [hlt, endPos, stepDelta, Bool.false_eq_true, ite_false]
      by_cases h1 : endPos w + -1 = y
      · have h1' : endPos w = y + 1 := by omega
        by_cases hk' : locTime w j0 = k <;> (rw [h1]; simp [h1', hy, hk'])
      · have h1' : ¬(endPos w = y + 1) := by omega
        simp only [h1, false_and, ite_false]; simp only [h1', false_and, ite_false]
  rw [hT, hF]
  by_cases hy : y = j0
  · simp only [hy, ite_true]
    by_cases hk : k = 0
    · simp only [hk, ite_true]; grind only
    · simp only [hk, ite_false]; grind only
  · simp only [hy, ite_false]; grind only

/-- Exact closed form for walkCount(n, y, d, k) for all d ≥ 1, n, y, k:
    - k = 0, y < d: P_ssrw n y - P_ssrw n (2 * d - y)
    - k = 0, y ≥ d: 0
    - k ≥ 1: (if k ≤ n + 1 then P_ssrw (n + 1 - k) D else 0) - (if k ≤ n then P_ssrw (n - k) (D + 1) else 0)
      where D = |(y - d)| + d + k - 1. -/
private theorem walkCount_closed_form (d : Nat) (hd : 1 ≤ d) :
    ∀ (n : Nat) (y : Int) (k : Nat),
      walkCount n y (d : Int) k =
      if k = 0 then
        if y < (d : Int) then P_ssrw n y - P_ssrw n (2 * (d : Int) - y) else 0
      else
        let D : Int := (((y - (d : Int)).natAbs + d + k - 1 : Nat) : Int)
        (if k ≤ n + 1 then P_ssrw (n + 1 - k) D else 0) -
        (if k ≤ n then P_ssrw (n - k) (D + 1) else 0) := by
  intro n; induction n with
  | zero =>
    intro y k
    simp only [walkCount, rpow, allPaths, List.map, listSum, endPos, locTime, visitPos, List.filter, List.length]
    have h0d : ¬((0 : Int) = (d : Int)) := by omega
    simp only [h0d, decide_false, List.length]
    by_cases hk0 : k = 0
    · subst hk0; simp only [ite_true, and_true]
      by_cases hy : y < (d : Int)
      · simp only [hy, ite_true, P_ssrw]
        have h2d : ¬(2 * (d : Int) - y = 0) := by omega
        simp only [h2d, ite_false]
        by_cases hy0 : y = 0
        · simp only [hy0, ite_true]; grind only
        · have hy0' : ¬((0 : Int) = y) := by omega
          simp only [hy0, hy0', ite_false]; grind only
      · simp only [hy, ite_false]
        have hy0' : ¬((0 : Int) = y) := by omega
        simp only [hy0', ite_false]; grind only
    · simp only [hk0, ite_false]
      have h0k : ¬((0 : Nat) = k) := by omega
      simp only [h0k, and_false, ite_false]
      have hkn : ¬(k ≤ 0) := by omega
      simp only [hkn, ite_false]
      by_cases hk1 : k ≤ 1
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [Nat.le_refl, ite_true, Nat.sub_self, P_ssrw]
        have hD : ¬(((((y - (d : Int)).natAbs + d + 1 - 1 : Nat) : Int)) = 0) := by omega
        simp only [hD, ite_false]; grind only
      · simp only [hk1, ite_false]; grind only
  | succ n ihn =>
    intro y k
    rw [walkCount_succ]
    by_cases hy : y = (d : Int)
    · subst hy; simp only [ite_true]
      by_cases hk0 : k = 0
      · subst hk0; simp only [ite_true, show ¬((d : Int) < (d : Int)) by omega, ite_false]
      · simp only [hk0, ite_false]
        rw [ihn ((d : Int) - 1) (k - 1), ihn ((d : Int) + 1) (k - 1)]
        by_cases hk1 : k = 1
        · subst hk1
          simp only [Nat.sub_self, ite_true, show (d : Int) - 1 < (d : Int) by omega,
            show ¬((d : Int) + 1 < (d : Int)) by omega, ite_false]
          have h1 : 2 * (d : Int) - ((d : Int) - 1) = (d : Int) + 1 := by omega
          have h2 : (((((d : Int) - (d : Int)).natAbs + d + 1 - 1 : Nat) : Int)) = (d : Int) := by omega
          have hle1 : 1 ≤ n + 1 + 1 := by omega
          have hle2 : 1 ≤ n + 1 := by omega
          simp only [h1, h2, hle1, hle2, ite_true, Nat.add_sub_cancel, P_ssrw]
          grind only
        · have hk2 : 2 ≤ k := by omega
          have hk1_ne : ¬(k - 1 = 0) := by omega
          simp only [hk1_ne, ite_false]
          have hD1 : (((((d : Int) - 1 - (d : Int)).natAbs + d + (k - 1) - 1 : Nat) : Int)) =
                     (((((d : Int) - (d : Int)).natAbs + d + k - 1 : Nat) : Int)) := by omega
          have hD2 : (((((d : Int) + 1 - (d : Int)).natAbs + d + (k - 1) - 1 : Nat) : Int)) =
                     (((((d : Int) - (d : Int)).natAbs + d + k - 1 : Nat) : Int)) := by omega
          have heq1 : (k - 1 ≤ n + 1) ↔ (k ≤ n + 1 + 1) := by omega
          have heq2 : (k - 1 ≤ n) ↔ (k ≤ n + 1) := by omega
          have hsub1 : n + 1 - (k - 1) = n + 1 + 1 - k := by omega
          have hsub2 : n - (k - 1) = n + 1 - k := by omega
          simp only [hD1, hD2, heq1, heq2, hsub1, hsub2]; grind only
    · simp only [hy, ite_false]
      rw [ihn (y - 1) k, ihn (y + 1) k]
      by_cases hk0 : k = 0
      · subst hk0; simp only [ite_true]
        by_cases hlt : y < (d : Int)
        · have hlt1 : y - 1 < (d : Int) := by omega
          simp only [hlt, hlt1, ite_true]
          by_cases hlt2 : y + 1 < (d : Int)
          · simp only [hlt2, ite_true, P_ssrw]
            have ha : 2 * (d : Int) - (y - 1) = (2 * (d : Int) - y) + 1 := by omega
            have hb : 2 * (d : Int) - (y + 1) = (2 * (d : Int) - y) - 1 := by omega
            rw [ha, hb]; grind only
          · have hy_eq : y = (d : Int) - 1 := by omega
            subst hy_eq
            simp only [hlt2, ite_false, P_ssrw]
            have ha : 2 * (d : Int) - ((d : Int) - 1 - 1) = (d : Int) + 2 := by omega
            have hb : 2 * (d : Int) - ((d : Int) - 1) = (d : Int) + 1 := by omega
            have hc : (d : Int) - 1 + 1 = (d : Int) := by omega
            have hd' : (d : Int) + 1 - 1 = (d : Int) := by omega
            have he' : (d : Int) + 1 + 1 = (d : Int) + 2 := by omega
            rw [ha, hb, hc, hd', he']; grind only
        · have hnot1 : ¬(y - 1 < (d : Int)) := by omega
          have hnot2 : ¬(y + 1 < (d : Int)) := by omega
          simp only [hlt, hnot1, hnot2, ite_false]; grind only
      · simp only [hk0, ite_false]
        let D : Int := (((y - (d : Int)).natAbs + d + k - 1 : Nat) : Int)
        have hD_pos : 1 ≤ D := by simp only [D]; omega
        have hpair : ∀ (m : Nat) (x : Int), 1 ≤ x →
            ((1 : Rat) / 2) * (if k ≤ m then P_ssrw (m - k) (x - 1) else 0) +
            ((1 : Rat) / 2) * (if k ≤ m then P_ssrw (m - k) (x + 1) else 0) =
            if k ≤ m + 1 then P_ssrw (m + 1 - k) x else 0 := by
          intro m x hx
          by_cases hkm : k ≤ m
          · have hkm1 : k ≤ m + 1 := by omega
            have hsub : m + 1 - k = (m - k) + 1 := by omega
            simp only [hkm, hkm1, ite_true, hsub, P_ssrw]
          · simp only [hkm, ite_false]
            by_cases hkm1 : k ≤ m + 1
            · have heq : m + 1 - k = 0 := by omega
              simp only [hkm1, ite_true, heq, P_ssrw]
              have hne : ¬(x = 0) := by omega
              simp only [hne, ite_false]; grind only
            · simp only [hkm1, ite_false]; grind only
        by_cases hlt : y < (d : Int)
        · have hD1 : (((y - 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) = D + 1 := by simp only [D]; omega
          have hD2 : (((y + 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) = D - 1 := by simp only [D]; omega
          change ((1 : Rat) / 2) *
              ((if k ≤ n + 1 then P_ssrw (n + 1 - k) (((y - 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) else 0) -
               (if k ≤ n then P_ssrw (n - k) ((((y - 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) + 1) else 0)) +
            ((1 : Rat) / 2) *
              ((if k ≤ n + 1 then P_ssrw (n + 1 - k) (((y + 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) else 0) -
               (if k ≤ n then P_ssrw (n - k) ((((y + 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) + 1) else 0)) =
            (if k ≤ n + 1 + 1 then P_ssrw (n + 1 + 1 - k) D else 0) -
            (if k ≤ n + 1 then P_ssrw (n + 1 - k) (D + 1) else 0)
          rw [hD1, hD2]
          have h1 := hpair (n + 1) D hD_pos
          have h2 := hpair n (D + 1) (by omega)
          have h3 : D - 1 + 1 = D := by omega
          rw [h3]
          grind only
        · have hD1 : (((y - 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) = D - 1 := by simp only [D]; omega
          have hD2 : (((y + 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) = D + 1 := by simp only [D]; omega
          change ((1 : Rat) / 2) *
              ((if k ≤ n + 1 then P_ssrw (n + 1 - k) (((y - 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) else 0) -
               (if k ≤ n then P_ssrw (n - k) ((((y - 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) + 1) else 0)) +
            ((1 : Rat) / 2) *
              ((if k ≤ n + 1 then P_ssrw (n + 1 - k) (((y + 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) else 0) -
               (if k ≤ n then P_ssrw (n - k) ((((y + 1 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) + 1) else 0)) =
            (if k ≤ n + 1 + 1 then P_ssrw (n + 1 + 1 - k) D else 0) -
            (if k ≤ n + 1 then P_ssrw (n + 1 - k) (D + 1) else 0)
          rw [hD1, hD2]
          have h1 := hpair (n + 1) D hD_pos
          have h2 := hpair n (D + 1) (by omega)
          have h3 : D - 1 + 1 = D := by omega
          rw [h3]
          grind only

/-- Reflection symmetry of walkCount: walkCount n (-y) (-j0) k = walkCount n y j0 k. -/
private theorem walkCount_neg_symm (j0 : Int) :
    ∀ (n : Nat) (y : Int) (k : Nat), walkCount n (-y) (-j0) k = walkCount n y j0 k := by
  intro n; induction n with
  | zero =>
    intro y k
    simp only [walkCount, rpow, allPaths, List.map, listSum, endPos, locTime, visitPos, List.filter, List.length]
    have h1 : ((0 : Int) = -j0) ↔ ((0 : Int) = j0) := by omega
    have h2 : ((0 : Int) = -y) ↔ ((0 : Int) = y) := by omega
    simp only [h1, h2]
  | succ n ihn =>
    intro y k
    rw [walkCount_succ, walkCount_succ]
    have hy : (-y = -j0) ↔ (y = j0) := by omega
    have h1 : -y - 1 = -(y + 1) := by omega
    have h2 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, ihn (y + 1), ihn (y - 1), ihn (y + 1), ihn (y - 1)]
    simp only [hy]
    split
    · split
      · rfl
      · grind only
    · grind only

/-- Exact shifted local-time bridge identity:
    for EVERY r : Nat, j0 : Int, k ≥ 1,
    walkCount (2 * r) 0 j0 k = phi_fps (2 * j0.natAbs + k - 1) (r + j0.natAbs). -/
private theorem walkCount_bridge_eq_phi_fps (r : Nat) (j0 : Int) (k : Nat) (hk : 1 ≤ k) :
    walkCount (2 * r) 0 j0 k = phi_fps (2 * j0.natAbs + k - 1) (r + j0.natAbs) := by
  by_cases hj0 : j0 = 0
  · subst hj0
    simp only [Int.natAbs_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    have hbc : walkCount (2 * r) 0 0 k = bridgeCount r (k - 1) := by
      simp only [walkCount, bridgeCount]
      congr 1; apply listSum_congr; intro w _
      have heq : (locTime w 0 = k) ↔ (locTime w 0 = (k - 1) + 1) := by omega
      simp only [heq]
    rw [hbc, bridgeCount_eq_phi_fps]
  · have hd : 1 ≤ j0.natAbs := by omega
    have hsymm : walkCount (2 * r) 0 j0 k = walkCount (2 * r) 0 (j0.natAbs : Int) k := by
      by_cases hpos : 0 ≤ j0
      · have : (j0.natAbs : Int) = j0 := by omega
        rw [this]
      · have hneg : -(j0.natAbs : Int) = j0 := by omega
        have h := walkCount_neg_symm (j0.natAbs : Int) (2 * r) 0 k
        simp only [Int.neg_zero] at h
        rw [hneg] at h; exact h
    rw [hsymm, walkCount_closed_form j0.natAbs hd (2 * r) 0 k]
    have hk0 : ¬(k = 0) := by omega
    simp only [hk0, ite_false]
    let d := j0.natAbs
    let ell := 2 * d + k - 1
    let M := r + d
    have hD : (((0 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) = (ell : Int) := by
      simp only [ell, d]; omega
    change (if k ≤ 2 * r + 1 then P_ssrw (2 * r + 1 - k) (((0 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) else 0) -
           (if k ≤ 2 * r then P_ssrw (2 * r - k) ((((0 - (d : Int)).natAbs + d + k - 1 : Nat) : Int) + 1) else 0) =
           phi_fps ell M
    rw [hD]
    have hp0 : ∀ (n : Nat) (x : Int), (n : Int) < x → P_ssrw n x = 0 := by
      intro n; induction n with
      | zero => intro x hx; simp only [P_ssrw, show ¬(x = 0) by omega, ite_false]
      | succ n ihn =>
        intro x hx; simp only [P_ssrw]
        rw [ihn (x - 1) (by omega), ihn (x + 1) (by omega)]; grind only
    have hP_bt : ∀ (m : Nat) (a : Nat), 1 ≤ a →
        (if a ≤ m then P_ssrw (2 * m - a) (a : Int) else 0) = if a ≤ m then binomTail a m else 0 := by
      intro m a _
      by_cases ham : a ≤ m
      · simp only [ham, ite_true, binomTail]
        have heq : (a : Int) = 2 * (m : Int) - ((2 * m - a : Nat) : Int) := by omega
        rw [heq, P_ssrw_eq_choose]
      · simp only [ham, ite_false]
    by_cases hle : ell ≤ M
    · have hk1 : k ≤ 2 * r + 1 := by simp only [ell, M] at hle; omega
      have hsub1 : 2 * r + 1 - k = 2 * M - ell := by simp only [M, ell]; omega
      simp only [hk1, ite_true, hsub1]
      have hp1 : P_ssrw (2 * M - ell) (ell : Int) = binomTail ell M := by
        have h := hP_bt M ell (by simp only [ell]; omega)
        simp only [hle, ite_true] at h; exact h
      rw [hp1]
      by_cases hlt : ell < M
      · have hk2 : k ≤ 2 * r := by simp only [ell, M] at hlt; omega
        have hsub2 : 2 * r - k = 2 * M - (ell + 1) := by simp only [M, ell]; omega
        have hp2 : P_ssrw (2 * M - (ell + 1)) ((ell : Int) + 1) = binomTail (ell + 1) M := by
          have h := hP_bt M (ell + 1) (by omega)
          have hle2 : ell + 1 ≤ M := by omega
          simp only [hle2, ite_true] at h
          have hc : ((ell + 1 : Nat) : Int) = (ell : Int) + 1 := by omega
          rw [← hc]; exact h
        simp only [hk2, ite_true, hsub2, hp2]
        rw [phi_fps_eq_binomTail_diff ell M (by simp only [ell]; omega) hle]
        simp only [hlt, ite_true]
      · have heq : ell = M := by omega
        have h2zero : (if k ≤ 2 * r then P_ssrw (2 * r - k) ((ell : Int) + 1) else 0) = 0 := by
          split
          · exact hp0 _ _ (by simp only [ell, M] at heq ⊢; omega)
          · rfl
        rw [h2zero, phi_fps_eq_binomTail_diff ell M (by simp only [ell]; omega) hle]
        simp only [hlt, ite_false]
    · have hphi0 : phi_fps ell M = 0 := by
        rw [phi_fps_eq_ballot]; simp only [ballot_phi]
        have h1 : ¬(ell = 0) := by simp only [ell]; omega
        have h2 : M < ell := by omega
        simp only [h1, h2, ite_false, ite_true]
      rw [hphi0]
      have h1 : (if k ≤ 2 * r + 1 then P_ssrw (2 * r + 1 - k) (ell : Int) else 0) = 0 := by
        split
        · exact hp0 _ _ (by simp only [ell, M] at hle ⊢; omega)
        · rfl
      have h2 : (if k ≤ 2 * r then P_ssrw (2 * r - k) ((ell : Int) + 1) else 0) = 0 := by
        split
        · exact hp0 _ _ (by simp only [ell, M] at hle ⊢; omega)
        · rfl
      rw [h1, h2]; grind only

/-- Bound on P(S_{2r} = 0 ∧ L(S, j0) = 0) = u(r) - P_ssrw(2r, 2d) ≤ (2 * d^2) / r. -/
private theorem walkCount_bridge_zero_le (r : Nat) (hr : 1 ≤ r) (j0 : Int) :
    walkCount (2 * r) 0 j0 0 ≤ ((2 * j0.natAbs * j0.natAbs : Nat) : Rat) / (r : Rat) := by
  by_cases hj0 : j0 = 0
  · subst hj0
    have h0 : walkCount (2 * r) 0 0 0 = 0 := by
      simp only [walkCount]
      have hz : listSum ((allPaths (2 * r)).map (fun w => if endPos w = 0 ∧ locTime w 0 = 0 then (1 : Rat) else 0)) = 0 := by
        apply listSum_eq_zero; intro w _
        have hge : 1 ≤ locTime w 0 := by
          have : ∀ v : List Bool, 0 ∈ visitPos v := by
            intro v; induction v with
            | nil => simp [visitPos]
            | cons b v ih => simp [visitPos, ih]
          have hmem : 0 ∈ (visitPos w).filter (fun y => decide (y = 0)) := List.mem_filter.mpr ⟨this w, by simp⟩
          have hne : (visitPos w).filter (fun y => decide (y = 0)) ≠ [] := by intro h; rw [h] at hmem; cases hmem
          simp only [locTime]; cases hf : (visitPos w).filter (fun y => decide (y = 0)) with
          | nil => exact absurd hf hne
          | cons _ _ => simp
        have hne : ¬(locTime w 0 = 0) := by omega
        simp only [hne, and_false, ite_false]
      rw [hz]; grind only
    rw [h0]; simp only [Int.natAbs_zero, Nat.mul_zero]; grind only
  · have hd : 1 ≤ j0.natAbs := by omega
    have hsymm : walkCount (2 * r) 0 j0 0 = walkCount (2 * r) 0 (j0.natAbs : Int) 0 := by
      by_cases hpos : 0 ≤ j0
      · have : (j0.natAbs : Int) = j0 := by omega
        rw [this]
      · have hneg : -(j0.natAbs : Int) = j0 := by omega
        have h := walkCount_neg_symm (j0.natAbs : Int) (2 * r) 0 0
        simp only [Int.neg_zero] at h
        rw [hneg] at h; exact h
    rw [hsymm, walkCount_closed_form j0.natAbs hd (2 * r) 0 0]
    simp only [ite_true, show (0 : Int) < (j0.natAbs : Int) by omega, Int.sub_zero]
    let d := j0.natAbs
    have hstep : ∀ k : Nat, P_ssrw (2 * r) (2 * (k : Int)) - P_ssrw (2 * r) (2 * ((k + 1 : Nat) : Int)) ≤
        ((2 * k + 1 : Nat) : Rat) / (r : Rat) := by
      intro k
      by_cases hkr : k < r
      · have he1 : 2 * (k : Int) = 2 * ((r + k : Nat) : Int) - ((2 * r : Nat) : Int) := by omega
        have he2 : 2 * ((k + 1 : Nat) : Int) = 2 * ((r + k + 1 : Nat) : Int) - ((2 * r : Nat) : Int) := by omega
        rw [he1, he2, P_ssrw_eq_choose, P_ssrw_eq_choose]
        have hcho : (r + k + 1) * choose (2 * r) (r + k + 1) = (r - k) * choose (2 * r) (r + k) := by
          have ha := choose_absorption (2 * r - 1) (r + k)
          have hb := choose_absorption (2 * r - 1) (r - k - 1)
          have h2r : (2 * r - 1) + 1 = 2 * r := by omega
          have hrk : (r - k - 1) + 1 = r - k := by omega
          rw [h2r] at ha hb; rw [hrk] at hb
          have hsym1 : choose (2 * r) (r - k) = choose (2 * r) (r + k) := by
            have := choose_symm (2 * r) (r + k) (by omega)
            have hsub : 2 * r - (r + k) = r - k := by omega
            rw [hsub] at this; exact this
          have hsym2 : choose (2 * r - 1) (r - k - 1) = choose (2 * r - 1) (r + k) := by
            have := choose_symm (2 * r - 1) (r + k) (by omega)
            have hsub : 2 * r - 1 - (r + k) = r - k - 1 := by omega
            rw [hsub] at this; exact this
          rw [hsym1, hsym2] at hb; omega
        have hchoR : ((r + k + 1 : Nat) : Rat) * (choose (2 * r) (r + k + 1) : Rat) =
                     ((r - k : Nat) : Rat) * (choose (2 * r) (r + k) : Rat) := by
          have hR := congrArg (fun n : Nat => (n : Rat)) hcho
          simp only [Rat.natCast_mul] at hR; exact hR
        have hrk_pos : (0 : Rat) < ((r + k + 1 : Nat) : Rat) := natCast_pos (by omega)
        have hrk_ne : ((r + k + 1 : Nat) : Rat) ≠ 0 := by grind only
        have hpow_pos : (0 : Rat) < rpow 2 (2 * r) := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * r)
        have hdiff : (choose (2 * r) (r + k) : Rat) / rpow 2 (2 * r) -
                     (choose (2 * r) (r + k + 1) : Rat) / rpow 2 (2 * r) =
                     (((2 * k + 1 : Nat) : Rat) / ((r + k + 1 : Nat) : Rat)) *
                     ((choose (2 * r) (r + k) : Rat) / rpow 2 (2 * r)) := by
          have hsubR : ((r + k + 1 : Nat) : Rat) - ((r - k : Nat) : Rat) = ((2 * k + 1 : Nat) : Rat) := by
            have : (r + k + 1) = (r - k) + (2 * k + 1) := by omega
            have hR := congrArg (fun n : Nat => (n : Rat)) this
            simp only [Rat.natCast_add] at hR; grind only
          have hpow_ne : rpow (2 : Rat) (2 * r) ≠ 0 := by grind only
          grind only
        rw [hdiff]
        have hle1 : (choose (2 * r) (r + k) : Rat) / rpow 2 (2 * r) ≤ 1 := by
          rw [← P_ssrw_eq_choose (2 * r) (r + k)]
          have : 2 * ((r + k : Nat) : Int) - ((2 * r : Nat) : Int) = 2 * (k : Int) := by omega
          rw [this]
          exact Rat.le_trans (P_ssrw_even_le_u r k) (u_ssrw_le_one r)
        have hfrac_le : ((2 * k + 1 : Nat) : Rat) / ((r + k + 1 : Nat) : Rat) ≤ ((2 * k + 1 : Nat) : Rat) / (r : Rat) := by
          rw [rat_div_le_iff hrk_pos]
          have hr_pos : (0 : Rat) < (r : Rat) := natCast_pos hr
          have hre : ((2 * k + 1 : Nat) : Rat) / (r : Rat) * ((r + k + 1 : Nat) : Rat) =
                     (((2 * k + 1 : Nat) : Rat) * ((r + k + 1 : Nat) : Rat)) / (r : Rat) := by grind only
          rw [hre, rat_le_div_iff hr_pos]
          exact rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le _)) (natCast_le (by omega))
        have hfrac_nn : 0 ≤ ((2 * k + 1 : Nat) : Rat) / ((r + k + 1 : Nat) : Rat) := by
          have := rat_inv_pos hrk_pos
          have hmul := rat_mul_nonneg (natCast_le (Nat.zero_le (2 * k + 1))) (show 0 ≤ (((r + k + 1 : Nat) : Rat))⁻¹ by grind only)
          have hdiv : ((2 * k + 1 : Nat) : Rat) / ((r + k + 1 : Nat) : Rat) = ((2 * k + 1 : Nat) : Rat) * (((r + k + 1 : Nat) : Rat))⁻¹ := by grind only
          rw [hdiv]; exact hmul
        exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hfrac_nn hle1) (by grind only)
      · have hle1 : P_ssrw (2 * r) (2 * (k : Int)) ≤ 1 := Rat.le_trans (P_ssrw_even_le_u r k) (u_ssrw_le_one r)
        have hnn2 : 0 ≤ P_ssrw (2 * r) (2 * ((k + 1 : Nat) : Int)) := P_ssrw_nonneg _ _
        have hge1 : 1 ≤ ((2 * k + 1 : Nat) : Rat) / (r : Rat) := by
          rw [rat_le_div_iff (natCast_pos hr)]
          have hR := natCast_le (show r ≤ 2 * k + 1 by omega); grind only
        grind only
    have hteles : ∀ m : Nat, P_ssrw (2 * r) 0 - P_ssrw (2 * r) (2 * (m : Int)) ≤
        ((m * m : Nat) : Rat) / (r : Rat) := by
      intro m; induction m with
      | zero =>
        have h0i : (2 * ((0 : Nat) : Int)) = 0 := by omega
        rw [h0i]; simp only [Nat.mul_zero]; grind only
      | succ m ihm =>
        have hst := hstep m
        have hsq : (((m + 1) * (m + 1) : Nat) : Rat) = ((m * m : Nat) : Rat) + ((2 * m + 1 : Nat) : Rat) := by
          have : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by grind only
          rw [this, Rat.natCast_add]
        have hr_ne : (r : Rat) ≠ 0 := natCast_ne_zero hr
        rw [hsq]; grind only
    have h1 := hteles d
    have h2 : ((d * d : Nat) : Rat) / (r : Rat) ≤ ((2 * d * d : Nat) : Rat) / (r : Rat) := by
      apply rat_div_le_div_of_nonneg (natCast_pos hr)
      apply natCast_le
      have : 2 * d * d = 2 * (d * d) := by grind only
      omega
    exact Rat.le_trans h1 h2

/-- geomMean of a K-comb path equals sum_{j ∈ K.B} locTime w j * (1 / (2 * K.p j) - 1). -/
private theorem geomMean_KComb_path (K : KComb) (w : List Bool) :
    geomMean ((visitPos w).map K.p) =
    listSum (K.B.map (fun j => (locTime w j : Rat) * (1 / (2 * K.p j) - 1))) := by
  have hgen : ∀ (xs : List Int),
      geomMean (xs.map K.p) =
      listSum (K.B.map (fun j => (((xs.filter (fun y => decide (y = j))).length : Nat) : Rat) * (1 / (2 * K.p j) - 1))) := by
    intro xs; induction xs with
    | nil =>
      simp only [List.map, geomMean, listSum, List.filter, List.length]
      symm; apply listSum_eq_zero; intro j _; grind only
    | cons x xs ih =>
      simp only [List.map, geomMean, listSum] at ih ⊢
      rw [ih]
      have hdiff :
          listSum (K.B.map (fun j => ((((x :: xs).filter (fun y => decide (y = j))).length : Nat) : Rat) * (1 / (2 * K.p j) - 1))) =
          listSum (K.B.map (fun j => (if x = j then (1 : Rat) * (1 / (2 * K.p j) - 1) else 0) +
                                     (((xs.filter (fun y => decide (y = j))).length : Nat) : Rat) * (1 / (2 * K.p j) - 1))) := by
        apply listSum_congr; intro j _
        simp only [List.filter]
        by_cases hxj : x = j
        · simp only [hxj, decide_true, List.length_cons, ite_true]
          have hc : ((((xs.filter (fun y => decide (y = j))).length + 1 : Nat) : Rat)) =
                    (((xs.filter (fun y => decide (y = j))).length : Nat) : Rat) + 1 := by grind only
          rw [hc]; grind only
        · simp only [hxj, decide_false, ite_false]; grind only
      rw [hdiff, listSum_add]
      have hterm : (1 - 2 * K.p x) / (2 * K.p x) =
                   listSum (K.B.map (fun j => if x = j then (1 : Rat) * (1 / (2 * K.p j) - 1) else 0)) := by
        have hnodup_sum : ∀ (bs : List Int), bs.Nodup →
            listSum (bs.map (fun j => if x = j then (1 : Rat) * (1 / (2 * K.p j) - 1) else 0)) =
            if x ∈ bs then (1 : Rat) * (1 / (2 * K.p x) - 1) else 0 := by
          intro bs hnd; induction bs with
          | nil => simp [listSum]
          | cons b bs ihb =>
            have ⟨hb_not, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.map, listSum, ihb hnd', List.mem_cons]
            by_cases hxb : x = b
            · subst hxb
              simp only [ite_true, hb_not, ite_false]; grind only
            · simp only [hxb, false_or, ite_false]; grind only
        rw [hnodup_sum K.B K.hB_nodup]
        by_cases hxB : x ∈ K.B
        · simp only [hxB, ite_true]
          have hp_pos := KComb_p_pos K x
          grind only
        · simp only [hxB, ite_false, K.hp_out x hxB]; grind only
      rw [hterm]
  exact hgen (visitPos w)

/-- Variance bound: geomVar ((visitPos w).map K.p) ≤ (1 / (2 * KComb_pMin K)) * geomMean ((visitPos w).map K.p). -/
private theorem geomVar_KComb_le (K : KComb) (w : List Bool) :
    geomVar ((visitPos w).map K.p) ≤ (1 / (2 * KComb_pMin K)) * geomMean ((visitPos w).map K.p) := by
  have hpmin_pos : 0 < KComb_pMin K := (KComb_pMin_bounds K).1
  have hgen : ∀ (xs : List Int),
      geomVar (xs.map K.p) ≤ (1 / (2 * KComb_pMin K)) * geomMean (xs.map K.p) := by
    intro xs; induction xs with
    | nil => simp only [List.map, geomVar, geomMean, listSum]; grind only
    | cons x xs ih =>
      simp only [List.map, geomVar, geomMean, listSum] at ih ⊢
      have hp_pos : 0 < K.p x := KComb_p_pos K x
      have hp_le : K.p x ≤ 1 / 2 := KComb_p_le_half K x
      have hp_ge : KComb_pMin K ≤ K.p x := ((KComb_pMin_bounds K).2.2 x).1
      have h1 : (1 - 2 * K.p x) / (4 * K.p x * K.p x) ≤
                (1 / (2 * KComb_pMin K)) * ((1 - 2 * K.p x) / (2 * K.p x)) := by
        have hden1 : 0 < 4 * K.p x * K.p x := by have := rat_mul_pos hp_pos hp_pos; grind only
        have hden2 : 0 < 2 * KComb_pMin K := by grind only
        have hden3 : 0 < 2 * K.p x := by grind only
        have hden23 : 0 < (2 * KComb_pMin K) * (2 * K.p x) := rat_mul_pos hden2 hden3
        have hrhs : (1 / (2 * KComb_pMin K)) * ((1 - 2 * K.p x) / (2 * K.p x)) =
                    (1 - 2 * K.p x) / ((2 * KComb_pMin K) * (2 * K.p x)) := by grind only
        rw [hrhs, rat_div_le_iff hden1]
        have hre : (1 - 2 * K.p x) / ((2 * KComb_pMin K) * (2 * K.p x)) * (4 * K.p x * K.p x) =
                   ((1 - 2 * K.p x) * (4 * K.p x * K.p x)) / ((2 * KComb_pMin K) * (2 * K.p x)) := by grind only
        rw [hre, rat_le_div_iff hden23]
        have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 1 - 2 * K.p x by grind only)
          (rat_mul_le_mul_of_nonneg_right (show 0 ≤ 2 * K.p x by grind only) (show 2 * KComb_pMin K ≤ 2 * K.p x by grind only))
        grind only
      grind only
  exact hgen (visitPos w)

/-- Parity product bound: for any j0 ∈ K.B,
    geomParityProd ((visitPos w).map K.p) ≤ rpow (K.p j0 / (1 - K.p j0)) (locTime w j0). -/
private theorem geomParityProd_KComb_le (K : KComb) (j0 : Int) (w : List Bool) :
    geomParityProd ((visitPos w).map K.p) ≤ rpow (K.p j0 / (1 - K.p j0)) (locTime w j0) := by
  have hgen : ∀ (xs : List Int),
      geomParityProd (xs.map K.p) ≤
      rpow (K.p j0 / (1 - K.p j0)) ((xs.filter (fun y => decide (y = j0))).length) := by
    intro xs; induction xs with
    | nil => simp only [List.map, geomParityProd, listProd, List.filter, List.length, rpow]; exact Rat.le_refl
    | cons x xs ih =>
      simp only [List.map, geomParityProd, listProd, List.filter] at ih ⊢
      have hp_pos : 0 < K.p x := KComb_p_pos K x
      have hp_le : K.p x ≤ 1 / 2 := KComb_p_le_half K x
      have hr_nn : 0 ≤ K.p x / (1 - K.p x) := by have := rat_div_pos hp_pos (by grind only : 0 < 1 - K.p x); grind only
      have hr_le1 : K.p x / (1 - K.p x) ≤ 1 := by rw [rat_div_le_iff (by grind only : 0 < 1 - K.p x)]; grind only
      have hprod_nn : 0 ≤ listProd ((xs.map K.p).map (fun p => p / (1 - p))) :=
        (geomParityProd_bounds (xs.map K.p) (fun q hq => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq; exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩)).1
      by_cases hxj : x = j0
      · subst hxj
        simp only [decide_true, List.length_cons, rpow]
        have h1 := rat_mul_le_mul_of_nonneg_left hr_nn ih
        grind only
      · simp only [hxj, decide_false]
        have h1 := rat_mul_le_mul_of_nonneg_right hprod_nn hr_le1
        exact Rat.le_trans h1 (by grind only)
  exact hgen (visitPos w)

/-- Length of allPaths elements equals n, so locTime w j ≤ n + 1. -/
private theorem locTime_le_of_mem_allPaths : ∀ (n : Nat) (w : List Bool), w ∈ allPaths n →
    ∀ j : Int, locTime w j ≤ n + 1 := by
  have hlen : ∀ (n : Nat) (w : List Bool), w ∈ allPaths n → w.length = n := by
    intro n; induction n with
    | zero => intro w hw; simp only [allPaths, List.mem_singleton] at hw; subst hw; rfl
    | succ n ihn =>
      intro w hw; simp only [allPaths, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ <;> simp [ihn w' hw']
  have hvis : ∀ w : List Bool, (visitPos w).length = w.length + 1 := by
    intro w; induction w with
    | nil => rfl
    | cons b w ih => simp [visitPos, ih]
  have hfil : ∀ (l : List Int) (p : Int → Bool), (l.filter p).length ≤ l.length := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.filter]; cases p x <;> simp <;> omega
  intro n w hw j
  simp only [locTime]
  have h1 := hfil (visitPos w) (fun y => decide (y = j))
  rw [hvis w, hlen n w hw] at h1; exact h1

/-- Single-site lower bound on geomMean: for any j0 ∈ K.B,
    locTime w j0 * (1 / (2 * K.p j0) - 1) ≤ geomMean ((visitPos w).map K.p). -/
private theorem geomMean_ge_site (K : KComb) (j0 : Int) (hj0 : j0 ∈ K.B) (w : List Bool) :
    (locTime w j0 : Rat) * (1 / (2 * K.p j0) - 1) ≤ geomMean ((visitPos w).map K.p) := by
  rw [geomMean_KComb_path]
  have hgen : ∀ (l : List Int), (∀ j ∈ l, 0 < K.p j ∧ K.p j < 1 / 2) → j0 ∈ l →
      (locTime w j0 : Rat) * (1 / (2 * K.p j0) - 1) ≤
      listSum (l.map (fun j => (locTime w j : Rat) * (1 / (2 * K.p j) - 1))) := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro hpin hmem
      simp only [List.map, listSum]
      have hterm_nn : ∀ j ∈ x :: xs, 0 ≤ (locTime w j : Rat) * (1 / (2 * K.p j) - 1) := by
        intro j hj
        have ⟨hp1, hp2⟩ := hpin j hj
        have h1 : 1 ≤ 1 / (2 * K.p j) := by rw [rat_le_div_iff (by grind only : 0 < 2 * K.p j)]; grind only
        exact rat_mul_nonneg (natCast_le (Nat.zero_le _)) (by grind only)
      have hxs_nn : 0 ≤ listSum (xs.map (fun j => (locTime w j : Rat) * (1 / (2 * K.p j) - 1))) := by
        have h0 : listSum (xs.map (fun _ => (0 : Rat))) = 0 := listSum_eq_zero _ _ (fun _ _ => rfl)
        have hle := listSum_le xs (fun _ => (0 : Rat)) (fun j => (locTime w j : Rat) * (1 / (2 * K.p j) - 1))
          (fun j hj => hterm_nn j (List.mem_cons_of_mem x hj))
        rw [h0] at hle; exact hle
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · grind only
      · have ih' := ih (fun j hj => hpin j (List.mem_cons_of_mem x hj)) hmem'
        have hx_nn := hterm_nn x (List.mem_cons_self ..)
        grind only
  exact hgen K.B K.hp_in hj0

/-- Ratio bound for u_ssrw: if 1 ≤ m, 1 ≤ k, 1 ≤ c, and k ≤ c * m, then u_ssrw m ≤ (2 * c) * u_ssrw k. -/
private theorem u_ssrw_ratio_of_le (m k c : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) (hc : 1 ≤ c) (hle : k ≤ c * m) :
    u_ssrw m ≤ ((2 * c : Nat) : Rat) * u_ssrw k := by
  have hr := u_wallis_ratio_upper hm hk
  have h2k1 : 2 * k + 1 ≤ 4 * c * c * (2 * m) := by
    have h1 : 2 * k + 1 ≤ 2 * (c * m) + m := by omega
    have h2 : 2 * (c * m) + m ≤ 4 * c * m := by
      have : m ≤ 2 * (c * m) := Nat.le_trans (Nat.le_mul_of_pos_left m hc) (by omega)
      have : 4 * c * m = 4 * (c * m) := by rw [Nat.mul_assoc]
      omega
    have h3 : 4 * c * m ≤ 4 * c * c * (2 * m) := by
      have ha : c ≤ c * c := Nat.le_mul_of_pos_right c hc
      have hb : 4 * c ≤ 4 * c * c := by
        have := Nat.mul_le_mul_left 4 ha; rw [← Nat.mul_assoc] at this; exact this
      exact Nat.mul_le_mul hb (by omega)
    omega
  have h2k1R : ((2 * k + 1 : Nat) : Rat) ≤ ((2 * c : Nat) : Rat) * ((2 * c : Nat) : Rat) * ((2 * m : Nat) : Rat) := by
    have hR := natCast_le h2k1
    have hcast : ((4 * c * c * (2 * m) : Nat) : Rat) = ((2 * c : Nat) : Rat) * ((2 * c : Nat) : Rat) * ((2 * m : Nat) : Rat) := by grind only
    rw [← hcast]; exact hR
  have huk_pos := u_ssrw_pos k
  have hum_pos := u_ssrw_pos m
  have huk2_nn : 0 ≤ u_ssrw k * u_ssrw k := rat_mul_nonneg (by grind only) (by grind only)
  have hstep : ((2 * m : Nat) : Rat) * (u_ssrw m * u_ssrw m) ≤
               ((2 * m : Nat) : Rat) * ((((2 * c : Nat) : Rat) * u_ssrw k) * (((2 * c : Nat) : Rat) * u_ssrw k)) := by
    have h1 := rat_mul_le_mul_of_nonneg_right huk2_nn h2k1R
    grind only
  have h2m_pos : (0 : Rat) < ((2 * m : Nat) : Rat) := natCast_pos (by omega)
  have hsq : u_ssrw m * u_ssrw m ≤ (((2 * c : Nat) : Rat) * u_ssrw k) * (((2 * c : Nat) : Rat) * u_ssrw k) := by
    have hi := rat_inv_pos h2m_pos
    have hne : ((2 * m : Nat) : Rat) ≠ 0 := by grind only
    have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ (((2 * m : Nat) : Rat))⁻¹ by grind only) hstep
    grind only
  apply Classical.byContradiction; intro hgt
  have hlt : ((2 * c : Nat) : Rat) * u_ssrw k < u_ssrw m := by grind only
  have hY_nn : 0 ≤ ((2 * c : Nat) : Rat) * u_ssrw k := rat_mul_nonneg (natCast_le (Nat.zero_le _)) (by grind only)
  have h1 := rat_mul_le_mul_of_nonneg_left hY_nn (show ((2 * c : Nat) : Rat) * u_ssrw k ≤ u_ssrw m by grind only)
  have h2 := rat_mul_pos hum_pos (show 0 < u_ssrw m - ((2 * c : Nat) : Rat) * u_ssrw k by grind only)
  grind only

/-- Uniform upper bound on the inner frozen sum in terms of u_ssrw (locTime w j0):
    for every K : KComb and j0 ∈ K.B, there exists C_j0 > 0 such that for all N ≥ 1
    and all w ∈ allPaths (2 * N) with locTime w j0 ≥ 1,
    sum_{m=0}^N geomSumProb((visitPos w).map K.p, 2m) * u_ssrw m ≤ C_j0 * u_ssrw (locTime w j0). -/
private theorem frozen_inner_upper_at_j0 (K : KComb) (j0 : Int) (hj0 : j0 ∈ K.B) :
    ∃ C_j0 : Rat, 0 < C_j0 ∧ ∀ (N : Nat), 1 ≤ N → ∀ w ∈ allPaths (2 * N), 1 ≤ locTime w j0 →
      finSum (N + 1) (fun m => geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m) ≤
      C_j0 * u_ssrw (locTime w j0) := by
  have ⟨hp0_pos, hp0_lt⟩ := K.hp_in j0 hj0
  have hpmin_pos : 0 < KComb_pMin K := (KComb_pMin_bounds K).1
  let c0 : Rat := 1 / (2 * K.p j0) - 1
  have hc0_pos : 0 < c0 := by
    simp only [c0]
    have h1 : 1 < 1 / (2 * K.p j0) := by
      have := rat_div_pos (show (0 : Rat) < 1 - 2 * K.p j0 by grind only) (show (0 : Rat) < 2 * K.p j0 by grind only)
      grind only
    grind only
  obtain ⟨Kc_raw, hKc_raw⟩ := rat_exists_nat_ge (4 / c0)
  let Kc : Nat := Kc_raw + 1
  have hKc1 : 1 ≤ Kc := by omega
  have hKc_ge : 4 ≤ c0 * (Kc : Rat) := by
    have h1 : 4 / c0 ≤ (Kc : Rat) := by grind only
    rw [rat_div_le_iff hc0_pos] at h1; grind only
  let C_j0 : Rat := ((16 * Kc : Nat) : Rat) + 8 / (KComb_pMin K * c0) + 1 / u_ssrw (2 * Kc)
  have hCj0_pos : 0 < C_j0 := by
    have h1 : (0 : Rat) < ((16 * Kc : Nat) : Rat) := natCast_pos (by omega)
    have h2 : (0 : Rat) < 8 / (KComb_pMin K * c0) := rat_div_pos (by grind only) (rat_mul_pos hpmin_pos hc0_pos)
    have h3 : (0 : Rat) < 1 / u_ssrw (2 * Kc) := rat_div_pos (by grind only) (u_ssrw_pos _)
    simp only [C_j0]; grind only
  refine ⟨C_j0, hCj0_pos, fun N hN w hw hk1 => ?_⟩
  let ps := (visitPos w).map K.p
  have hps : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq; exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩
  have hsum_le1 : finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) ≤ 1 := by
    have h1 : finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) ≤
              finSum (N + 1) (fun m => geomSumProb ps (2 * m)) := by
      apply finSum_le; intro m _
      have := rat_mul_le_mul_of_nonneg_left (geomSumProb_nonneg ps hps (2 * m)) (u_ssrw_le_one m)
      grind only
    have h2 : finSum (N + 1) (fun m => geomSumProb ps (2 * m)) ≤ finSum (2 * N + 2) (geomSumProb ps) :=
      finSum_even_le N (geomSumProb ps) (geomSumProb_nonneg ps hps)
    have h3 : finSum (2 * N + 2) (geomSumProb ps) ≤ 1 := by
      have := geomTail_nonneg ps hps (2 * N + 2); simp only [geomTail] at this; grind only
    exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  let k := locTime w j0
  by_cases hsmall : k ≤ 2 * Kc
  · have hu_ge : u_ssrw (2 * Kc) ≤ u_ssrw k := u_ssrw_antitone hsmall
    have hu_pos := u_ssrw_pos (2 * Kc)
    have h1 : 1 ≤ (1 / u_ssrw (2 * Kc)) * u_ssrw k := by
      have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 1 / u_ssrw (2 * Kc) by have := rat_div_pos (by grind only : (0 : Rat) < 1) hu_pos; grind only) hu_ge
      grind only
    have h2 : (1 / u_ssrw (2 * Kc)) * u_ssrw k ≤ C_j0 * u_ssrw k := by
      apply rat_mul_le_mul_of_nonneg_right (by have := u_ssrw_pos k; grind only)
      have h1' : (0 : Rat) ≤ ((16 * Kc : Nat) : Rat) := natCast_le (Nat.zero_le _)
      have h2' : (0 : Rat) ≤ 8 / (KComb_pMin K * c0) := by have := rat_div_pos (by grind only : (0 : Rat) < 8) (rat_mul_pos hpmin_pos hc0_pos); grind only
      simp only [C_j0]; grind only
    exact Rat.le_trans hsum_le1 (Rat.le_trans h1 h2)
  · have hmu_ge : (k : Rat) * c0 ≤ geomMean ps := geomMean_ge_site K j0 hj0 w
    have hmu_pos : 0 < geomMean ps := by
      have := rat_mul_pos (natCast_pos hk1) hc0_pos; grind only
    let M_lo : Nat := if N ≤ k / (2 * Kc) then N else k / (2 * Kc)
    have hM_ge1 : 1 ≤ M_lo := by
      have hdiv1 : 1 ≤ k / (2 * Kc) := by
        have : 2 * Kc ≤ k := by omega
        exact Nat.div_pos this (by omega)
      simp only [M_lo]; split <;> omega
    have hM_leN : M_lo ≤ N := by simp only [M_lo]; split <;> omega
    have h2M_le_half : ((2 * M_lo : Nat) : Rat) ≤ geomMean ps - geomMean ps / 2 := by
      have h2M_le_k : 2 * M_lo * Kc ≤ k := by
        have hM_le_div : M_lo ≤ k / (2 * Kc) := by simp only [M_lo]; split <;> omega
        have h1 : 2 * M_lo * Kc = M_lo * (2 * Kc) := by grind only
        rw [h1]
        exact Nat.le_trans (Nat.mul_le_mul_right (2 * Kc) hM_le_div) (Nat.div_mul_le_self k (2 * Kc))
      have hR := natCast_le h2M_le_k
      have hcast : ((2 * M_lo * Kc : Nat) : Rat) = ((2 * M_lo : Nat) : Rat) * (Kc : Rat) := by grind only
      rw [hcast] at hR
      have h4M : 4 * ((2 * M_lo : Nat) : Rat) ≤ c0 * ((2 * M_lo : Nat) : Rat) * (Kc : Rat) := by
        have := rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le (2 * M_lo))) hKc_ge
        grind only
      have h5 : c0 * ((2 * M_lo : Nat) : Rat) * (Kc : Rat) ≤ c0 * (k : Rat) := by
        have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ c0 by grind only) hR
        grind only
      grind only
    have hup := geom_even_u_upper ps hps M_lo N hM_leN (geomMean ps / 2) (by grind only) h2M_le_half
    have hpar_le1 : geomParityProd ps ≤ 1 := (geomParityProd_bounds ps hps).2
    have htail_le1 : geomTail ps (2 * N + 2) ≤ 1 := by
      simp only [geomTail]
      have hnn : 0 ≤ finSum (2 * N + 2) (geomSumProb ps) := finSum_nonneg (fun i _ => geomSumProb_nonneg ps hps i)
      grind only
    have hterm1 : u_ssrw M_lo * ((1 + geomParityProd ps + geomTail ps (2 * N + 2)) / 2) ≤ 2 * u_ssrw M_lo := by
      have hu_nn : 0 ≤ u_ssrw M_lo := by have := u_ssrw_pos M_lo; grind only
      have hle2 : (1 + geomParityProd ps + geomTail ps (2 * N + 2)) / 2 ≤ 2 := by grind only
      have := rat_mul_le_mul_of_nonneg_left hu_nn hle2
      grind only
    have hterm2 : geomVar ps / ((geomMean ps / 2) * (geomMean ps / 2)) ≤ (8 / (KComb_pMin K * c0)) * u_ssrw k := by
      have hvar := geomVar_KComb_le K w
      have hden_pos : 0 < (geomMean ps / 2) * (geomMean ps / 2) := rat_mul_pos (by grind only) (by grind only)
      have h1 : geomVar ps / ((geomMean ps / 2) * (geomMean ps / 2)) ≤ 2 / (KComb_pMin K * geomMean ps) := by
        rw [rat_div_le_iff hden_pos]
        have hpm_mu_pos : 0 < KComb_pMin K * geomMean ps := rat_mul_pos hpmin_pos hmu_pos
        have hre : 2 / (KComb_pMin K * geomMean ps) * ((geomMean ps / 2) * (geomMean ps / 2)) =
                   (1 / (2 * KComb_pMin K)) * geomMean ps := by
          have hne1 : KComb_pMin K ≠ 0 := by grind only
          have hne2 : geomMean ps ≠ 0 := by grind only
          grind only
        rw [hre]; exact hvar
      have h2 : 2 / (KComb_pMin K * geomMean ps) ≤ 2 / (KComb_pMin K * ((k : Rat) * c0)) := by
        have hden1 : 0 < KComb_pMin K * geomMean ps := rat_mul_pos hpmin_pos hmu_pos
        have hden2 : 0 < KComb_pMin K * ((k : Rat) * c0) := rat_mul_pos hpmin_pos (rat_mul_pos (natCast_pos hk1) hc0_pos)
        rw [rat_div_le_iff hden1]
        have hre : 2 / (KComb_pMin K * ((k : Rat) * c0)) * (KComb_pMin K * geomMean ps) =
                   (2 * (KComb_pMin K * geomMean ps)) / (KComb_pMin K * ((k : Rat) * c0)) := by grind only
        rw [hre, rat_le_div_iff hden2]
        have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ KComb_pMin K by grind only) hmu_ge
        grind only
      have hinv_k : 1 / (k : Rat) ≤ 4 * u_ssrw k := by
        have hwl := u_wallis_lower k hk1
        have huk_nn : 0 ≤ u_ssrw k := by have := u_ssrw_pos k; grind only
        have hle1 : u_ssrw k * u_ssrw k ≤ u_ssrw k := by
          have := rat_mul_le_mul_of_nonneg_left huk_nn (u_ssrw_le_one k); grind only
        have h2k : (1 : Rat) / 2 ≤ ((2 * k : Nat) : Rat) * u_ssrw k := by
          have := rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le (2 * k))) hle1
          grind only
        rw [rat_div_le_iff (natCast_pos hk1)]
        have hcast : ((2 * k : Nat) : Rat) = 2 * (k : Rat) := by grind only
        rw [hcast] at h2k; grind only
      have h3 : 2 / (KComb_pMin K * ((k : Rat) * c0)) ≤ (8 / (KComb_pMin K * c0)) * u_ssrw k := by
        have hpm_c0 : 0 < KComb_pMin K * c0 := rat_mul_pos hpmin_pos hc0_pos
        have hfact : 2 / (KComb_pMin K * ((k : Rat) * c0)) = (2 / (KComb_pMin K * c0)) * (1 / (k : Rat)) := by
          have hne1 : KComb_pMin K ≠ 0 := by grind only
          have hne2 : c0 ≠ 0 := by grind only
          have hne3 : (k : Rat) ≠ 0 := natCast_ne_zero hk1
          grind only
        rw [hfact]
        have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 2 / (KComb_pMin K * c0) by have := rat_div_pos (by grind only : (0 : Rat) < 2) hpm_c0; grind only) hinv_k
        grind only
      exact Rat.le_trans h1 (Rat.le_trans h2 h3)
    have huM_le : 2 * u_ssrw M_lo ≤ ((16 * Kc : Nat) : Rat) * u_ssrw k := by
      have hk_le_4KcM : k ≤ (4 * Kc) * M_lo := by
        have hk_le_2N1 : k ≤ 2 * N + 1 := locTime_le_of_mem_allPaths (2 * N) w hw j0
        simp only [M_lo]
        split
        · have : 3 * N ≤ 4 * Kc * N := Nat.mul_le_mul_right N (by omega)
          omega
        · have hdiv_pos : 1 ≤ k / (2 * Kc) := Nat.div_pos (by omega) (by omega)
          have hmod := Nat.div_add_mod k (2 * Kc)
          have hrem : k % (2 * Kc) < 2 * Kc := Nat.mod_lt k (by omega)
          have h1 : 2 * Kc * (k / (2 * Kc)) + 2 * Kc ≤ 4 * Kc * (k / (2 * Kc)) := by
            have : 2 * Kc ≤ 2 * Kc * (k / (2 * Kc)) := Nat.le_mul_of_pos_right (2 * Kc) hdiv_pos
            have : 4 * Kc * (k / (2 * Kc)) = 2 * Kc * (k / (2 * Kc)) + 2 * Kc * (k / (2 * Kc)) := by grind only
            omega
          omega
      have hrat := u_ssrw_ratio_of_le M_lo k (4 * Kc) hM_ge1 hk1 (by omega) hk_le_4KcM
      have hcast : ((16 * Kc : Nat) : Rat) = 2 * ((2 * (4 * Kc) : Nat) : Rat) := by grind only
      rw [hcast]; grind only
    have hC_ge : ((16 * Kc : Nat) : Rat) * u_ssrw k + (8 / (KComb_pMin K * c0)) * u_ssrw k ≤ C_j0 * u_ssrw k := by
      have h3 : 0 ≤ (1 / u_ssrw (2 * Kc)) * u_ssrw k :=
        rat_mul_nonneg (by have := rat_div_pos (by grind only : (0 : Rat) < 1) (u_ssrw_pos (2 * Kc)); grind only)
          (by have := u_ssrw_pos k; grind only)
      simp only [C_j0]; grind only
    exact Rat.le_trans hup (Rat.le_trans (by grind only) hC_ge)

/-- Rational square-root sandwich: for any c > 0 and eps > 0, there exist rationals
    0 < r_lo < r_hi with r_lo^2 < c < r_hi^2 and r_hi^2 - r_lo^2 < eps. -/
private theorem exists_rat_sq_sandwich (c eps : Rat) (hc : 0 < c) (heps : 0 < eps) :
    ∃ r_lo r_hi : Rat, 0 < r_lo ∧ r_lo < r_hi ∧
      r_lo * r_lo < c ∧ c < r_hi * r_hi ∧ r_hi * r_hi - r_lo * r_lo < eps := by
  obtain ⟨M_raw, hM_raw⟩ := rat_exists_nat_ge (c + 1)
  let M : Nat := M_raw + 1
  have hM_pos : 1 ≤ M := by omega
  have hM_ge : c + 1 ≤ (M : Rat) := by simp only [M]; grind only
  obtain ⟨Q1, hQ1⟩ := rat_exists_nat_ge (8 * (M : Rat) / eps)
  obtain ⟨Q2, hQ2⟩ := rat_exists_nat_ge (4 / c)
  let Q : Nat := Q1 + Q2 + 2
  have hQ_pos : 2 ≤ Q := by omega
  have hQ_posR : (0 : Rat) < (Q : Rat) := natCast_pos (by omega)
  have hQ_ge1 : 8 * (M : Rat) / eps ≤ (Q : Rat) := by simp only [Q]; grind only
  have hQ_ge2 : 4 / c ≤ (Q : Rat) := by simp only [Q]; grind only
  -- Find the largest q ≤ M * Q with (q / Q)^2 ≤ c:
  have hex : ∀ k : Nat, ((k : Rat) / (Q : Rat)) * ((k : Rat) / (Q : Rat)) > c →
      ∃ q : Nat, q < k ∧
        ((q : Rat) / (Q : Rat)) * ((q : Rat) / (Q : Rat)) ≤ c ∧
        c < (((q + 1 : Nat) : Rat) / (Q : Rat)) * (((q + 1 : Nat) : Rat) / (Q : Rat)) := by
    intro k; induction k with
    | zero => intro h; grind only
    | succ k ihk =>
      intro hgt
      by_cases hle : ((k : Rat) / (Q : Rat)) * ((k : Rat) / (Q : Rat)) ≤ c
      · exact ⟨k, Nat.lt_succ_self k, hle, hgt⟩
      · obtain ⟨q, hqk, h1, h2⟩ := ihk (by grind only)
        exact ⟨q, by omega, h1, h2⟩
  have hMQ_gt : (((M * Q : Nat) : Rat) / (Q : Rat)) * (((M * Q : Nat) : Rat) / (Q : Rat)) > c := by
    have hMQ_eq : ((M * Q : Nat) : Rat) / (Q : Rat) = (M : Rat) := by
      have hQne : (Q : Rat) ≠ 0 := by grind only
      rw [Rat.natCast_mul]; grind only
    rw [hMQ_eq]
    have hM1 : (1 : Rat) ≤ (M : Rat) := natCast_le hM_pos
    have hM2 : (M : Rat) ≤ (M : Rat) * (M : Rat) := by
      have := rat_mul_le_mul_of_nonneg_left (show (0 : Rat) ≤ (M : Rat) by grind only) hM1; grind only
    grind only
  obtain ⟨q, hq_lt, hq_le, hq1_gt⟩ := hex (M * Q) hMQ_gt
  have hq_ge2 : 2 ≤ q := by
    apply Classical.byContradiction; intro hlt
    have hq1_le2 : q + 1 ≤ 2 := by omega
    have h4_le_Q2 : 4 / c < ((Q * Q : Nat) : Rat) := by
      have hQ1 : (2 : Rat) ≤ (Q : Rat) := natCast_le hQ_pos
      have hQ_lt : (Q : Rat) < (Q : Rat) * (Q : Rat) := by
        have := rat_mul_pos hQ_posR (show (0 : Rat) < (Q : Rat) - 1 by grind only); grind only
      rw [Rat.natCast_mul]; grind only
    have h2Q_lt : (((q + 1 : Nat) : Rat) / (Q : Rat)) * (((q + 1 : Nat) : Rat) / (Q : Rat)) ≤ 4 / ((Q * Q : Nat) : Rat) := by
      have hqR : ((q + 1 : Nat) : Rat) ≤ 2 := natCast_le hq1_le2
      have hq2 : ((q + 1 : Nat) : Rat) * ((q + 1 : Nat) : Rat) ≤ 4 := by
        have h1 := rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le (q + 1))) hqR
        have h2 := rat_mul_le_mul_of_nonneg_right (show (0 : Rat) ≤ 2 by grind only) hqR
        grind only
      have hQ2_pos : (0 : Rat) < ((Q * Q : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
      have hQne : (Q : Rat) ≠ 0 := by grind only
      have hcast : ((Q * Q : Nat) : Rat) = (Q : Rat) * (Q : Rat) := Rat.natCast_mul Q Q
      have hrew : (((q + 1 : Nat) : Rat) / (Q : Rat)) * (((q + 1 : Nat) : Rat) / (Q : Rat)) =
                  (((q + 1 : Nat) : Rat) * ((q + 1 : Nat) : Rat)) / ((Q * Q : Nat) : Rat) := by rw [hcast]; grind only
      rw [hrew]
      exact rat_div_le_div_of_nonneg hQ2_pos hq2
    have h4Q2_lt_c : 4 / ((Q * Q : Nat) : Rat) < c := by
      have hQ2_pos : (0 : Rat) < ((Q * Q : Nat) : Rat) := natCast_pos (Nat.mul_pos (by omega) (by omega))
      have h1 : 4 < c * ((Q * Q : Nat) : Rat) := by
        have h := rat_mul_pos hc (show 0 < ((Q * Q : Nat) : Rat) - 4 / c by grind only)
        have hcne : c ≠ 0 := by grind only
        grind only
      apply Classical.byContradiction; intro hge
      have hle : c ≤ 4 / ((Q * Q : Nat) : Rat) := by grind only
      rw [rat_le_div_iff hQ2_pos] at hle; grind only
    grind only
  let r_lo : Rat := ((q - 1 : Nat) : Rat) / (Q : Rat)
  let r_hi : Rat := ((q + 1 : Nat) : Rat) / (Q : Rat)
  have hrlo_pos : 0 < r_lo := rat_div_pos (natCast_pos (by omega)) hQ_posR
  have hr_lt : r_lo < r_hi := by
    have := rat_mul_pos (rat_inv_pos hQ_posR) (show (0 : Rat) < ((q + 1 : Nat) : Rat) - ((q - 1 : Nat) : Rat) by
      have h1 : (q + 1) = (q - 1) + 2 := by omega
      have hR := congrArg (fun n : Nat => (n : Rat)) h1
      simp only [Rat.natCast_add] at hR; grind only)
    simp only [r_lo, r_hi]; grind only
  have hrlo_sq : r_lo * r_lo < c := by
    have hlt_q : r_lo < (q : Rat) / (Q : Rat) := by
      have h1 : q = (q - 1) + 1 := by omega
      have hR := congrArg (fun n : Nat => (n : Rat)) h1
      simp only [Rat.natCast_add] at hR
      have := rat_mul_pos (rat_inv_pos hQ_posR) (show (0 : Rat) < (q : Rat) - ((q - 1 : Nat) : Rat) by grind only)
      simp only [r_lo]; grind only
    have hsq_lt : r_lo * r_lo < ((q : Rat) / (Q : Rat)) * ((q : Rat) / (Q : Rat)) := by
      have h1 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ r_lo by grind only) (show r_lo ≤ (q : Rat) / (Q : Rat) by grind only)
      have h2 := rat_mul_pos (show 0 < (q : Rat) / (Q : Rat) by grind only) (show 0 < (q : Rat) / (Q : Rat) - r_lo by grind only)
      grind only
    grind only
  have hdiff_lt : r_hi * r_hi - r_lo * r_lo < eps := by
    have hnum : ((q + 1 : Nat) : Rat) * ((q + 1 : Nat) : Rat) - ((q - 1 : Nat) : Rat) * ((q - 1 : Nat) : Rat) = 4 * (q : Rat) := by
      have h1 : (q + 1 : Nat) = (q - 1) + 2 := by omega
      have h2 : q = (q - 1) + 1 := by omega
      have hR1 := congrArg (fun n : Nat => (n : Rat)) h1
      have hR2 := congrArg (fun n : Nat => (n : Rat)) h2
      simp only [Rat.natCast_add] at hR1 hR2; grind only
    have hQne : (Q : Rat) ≠ 0 := by grind only
    have hdiff_eq : r_hi * r_hi - r_lo * r_lo = (4 * (q : Rat)) / ((Q : Rat) * (Q : Rat)) := by
      simp only [r_hi, r_lo]; grind only
    rw [hdiff_eq]
    have hq_le_MQ : (q : Rat) ≤ (M : Rat) * (Q : Rat) := by
      have hR := natCast_le (show q ≤ M * Q by omega)
      rw [Rat.natCast_mul] at hR; exact hR
    have hstep1 : (4 * (q : Rat)) / ((Q : Rat) * (Q : Rat)) ≤ 4 * (M : Rat) / (Q : Rat) := by
      have hQ2_pos : 0 < (Q : Rat) * (Q : Rat) := rat_mul_pos hQ_posR hQ_posR
      rw [rat_div_le_iff hQ2_pos]
      have hre : 4 * (M : Rat) / (Q : Rat) * ((Q : Rat) * (Q : Rat)) = 4 * ((M : Rat) * (Q : Rat)) := by grind only
      rw [hre]; grind only
    have hstep2 : 4 * (M : Rat) / (Q : Rat) < eps := by
      rw [rat_div_le_iff heps] at hQ_ge1
      have hM_posR : (0 : Rat) < (M : Rat) := natCast_pos hM_pos
      have hlt' : 4 * (M : Rat) < (Q : Rat) * eps := by grind only
      apply Classical.byContradiction; intro hge
      have hle : eps ≤ 4 * (M : Rat) / (Q : Rat) := by grind only
      rw [rat_le_div_iff hQ_posR] at hle; grind only
    grind only
  exact ⟨r_lo, r_hi, hrlo_pos, hr_lt, hrlo_sq, hq1_gt, hdiff_lt⟩

/-- Helper: for any 0 ≤ q < 1 and any eps > 0, there exists m ≥ 1 with rpow q m ≤ eps. -/
private theorem exists_rpow_lt_of_lt_one (q eps : Rat) (hq0 : 0 ≤ q) (hq1 : q < 1) (heps : 0 < eps) :
    ∃ m : Nat, 1 ≤ m ∧ rpow q m ≤ eps := by
  by_cases hqz : q = 0
  · subst hqz; exact ⟨1, by omega, by simp only [rpow]; grind only⟩
  · have hq_pos : 0 < q := by grind only
    have hinv_gt : 1 < 1 / q := by
      apply Classical.byContradiction; intro hle
      have h1 : 1 / q ≤ 1 := by grind only
      rw [rat_div_le_iff hq_pos] at h1; grind only
    have hgap : 0 < 1 / q - 1 := by grind only
    obtain ⟨m_raw, hm_raw⟩ := rat_exists_nat_ge ((1 / eps) / (1 / q - 1))
    let m : Nat := m_raw + 1
    have hbern : ∀ k : Nat, 1 + (k : Rat) * (1 / q - 1) ≤ rpow (1 / q) k := by
      intro k; induction k with
      | zero => simp only [rpow]; grind only
      | succ k ihk =>
        simp only [rpow]
        have h1 := rat_mul_le_mul_of_nonneg_right (show 0 ≤ 1 / q by grind only) ihk
        have hnn : 0 ≤ (k : Rat) * (1 / q - 1) * (1 / q - 1) :=
          rat_mul_nonneg (rat_mul_nonneg (natCast_le (Nat.zero_le k)) (by grind only)) (by grind only)
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind only
        rw [hcast]; grind only
    have hinv_ge : 1 / eps ≤ rpow (1 / q) m := by
      have h1 : (1 / eps) / (1 / q - 1) ≤ (m : Rat) := by simp only [m]; grind only
      rw [rat_div_le_iff hgap] at h1
      have h2 := hbern m
      grind only
    have hprod1 : ∀ k : Nat, rpow q k * rpow (1 / q) k = 1 := by
      intro k; induction k with
      | zero => simp [rpow]
      | succ k ihk => simp only [rpow]; grind only
    have hq_pow_nn : 0 ≤ rpow q m := rpow_nonneg hq0 m
    have hmul := rat_mul_le_mul_of_nonneg_left hq_pow_nn hinv_ge
    rw [hprod1 m] at hmul
    have hres := rat_mul_le_mul_of_nonneg_right (show 0 ≤ eps by grind only) hmul
    have hene : eps ≠ 0 := by grind only
    exact ⟨m, by omega, by grind only⟩

/-- Helper: for any x ≥ 0, there exists M : Nat with 2*M ≤ x < 2*M + 2. -/
private theorem exists_even_floor (x : Rat) (hx : 0 ≤ x) :
    ∃ M : Nat, ((2 * M : Nat) : Rat) ≤ x ∧ x < ((2 * M + 2 : Nat) : Rat) := by
  obtain ⟨K, hK⟩ := rat_exists_nat_ge x
  have hex : ∀ k : Nat, x < ((2 * k : Nat) : Rat) →
      ∃ M : Nat, ((2 * M : Nat) : Rat) ≤ x ∧ x < ((2 * M + 2 : Nat) : Rat) := by
    intro k; induction k with
    | zero => intro h; grind only
    | succ k ihk =>
      intro hlt
      by_cases hle : ((2 * k : Nat) : Rat) ≤ x
      · exact ⟨k, hle, hlt⟩
      · exact ihk (by grind only)
  exact hex (K + 1) (by
    have hcast : ((2 * (K + 1) : Nat) : Rat) = 2 * (K : Rat) + 2 := by grind only
    have hK_nn : (0 : Rat) ≤ (K : Rat) := natCast_le (Nat.zero_le K)
    rw [hcast]; grind only)

/-- Helper: number of non-(1/2) entries in (visitPos w).map K.p equals sum_{j ∈ K.B} locTime w j. -/
private theorem filter_ne_half_length_KComb (K : KComb) (w : List Bool) :
    (((visitPos w).map K.p).filter (fun q => decide (q ≠ (1 : Rat) / 2))).length =
    K.B.foldr (fun j acc => locTime w j + acc) 0 := by
  have hgen : ∀ (xs : List Int),
      ((xs.map K.p).filter (fun q => decide (q ≠ (1 : Rat) / 2))).length =
      K.B.foldr (fun j acc => (xs.filter (fun y => decide (y = j))).length + acc) 0 := by
    intro xs; induction xs with
    | nil =>
      simp only [List.map, List.filter, List.length]
      have hz : ∀ (bs : List Int), bs.foldr (fun _ acc => 0 + acc) 0 = 0 := by
        intro bs; induction bs with | nil => rfl | cons _ _ ih => simp only [List.foldr, ih]
      exact (hz K.B).symm
    | cons x xs ih =>
      have hstep : ∀ (bs : List Int), bs.Nodup →
          bs.foldr (fun j acc => (((x :: xs).filter (fun y => decide (y = j))).length) + acc) 0 =
          (if x ∈ bs then 1 else 0) +
          bs.foldr (fun j acc => (xs.filter (fun y => decide (y = j))).length + acc) 0 := by
        intro bs hnd; induction bs with
        | nil => simp [List.foldr]
        | cons b bs ihb =>
          have ⟨hb_not, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr, ihb hnd', List.mem_cons]
          have hfil : ((x :: xs).filter (fun y => decide (y = b))).length =
                      (if x = b then 1 else 0) + (xs.filter (fun y => decide (y = b))).length := by
            simp only [List.filter]
            by_cases hxb : x = b
            · simp only [hxb, decide_true, ite_true, List.length_cons]; omega
            · simp only [hxb, decide_false, ite_false]; omega
          rw [hfil]
          by_cases hxb : x = b
          · subst hxb; simp only [true_or, ite_true, hb_not, ite_false]; omega
          · simp only [hxb, ite_false, false_or]; omega
      rw [hstep K.B K.hB_nodup, ← ih]
      simp only [List.map, List.filter]
      by_cases hxB : x ∈ K.B
      · have hne : decide (K.p x ≠ (1 : Rat) / 2) = true := by
          have h : K.p x ≠ (1 : Rat) / 2 := by have := (K.hp_in x hxB).2; grind only
          simp [h]
        simp only [hxB, ite_true, hne, List.length_cons]; omega
      · have heq : decide (K.p x ≠ (1 : Rat) / 2) = false := by
          have h : K.p x = (1 : Rat) / 2 := K.hp_out x hxB
          simp [h]
        simp only [hxB, ite_false, heq]; omega
  exact hgen (visitPos w)

/-- Standalone Wallis ratio helper for the upper bound in frozen_window_good_bounds. -/
private theorem window_ratio_upper (A r_hi alpha : Rat) (M_lo ell : Nat)
    (hA : 0 < A) (hrhi : 0 < r_hi) (ha0 : 0 < alpha) (ha16 : alpha ≤ 1 / 16)
    (halpha_hi : 32 * alpha * (1 + 2 * A * (r_hi * r_hi)) ≤ 2 * A * (r_hi * r_hi) - 1)
    (hMlo : 1 ≤ M_lo) (hell : 1 ≤ ell) (h1_small : 1 ≤ alpha * (ell : Rat))
    (h2Mlo_ge : (1 - alpha) * A * (ell : Rat) ≤ ((2 * M_lo : Nat) : Rat)) :
    ((1 + alpha / 2) / 2) * u_ssrw M_lo ≤ (1 - alpha / 4) * r_hi * u_ssrw ell := by
  have hell_posR : (0 : Rat) < (ell : Rat) := natCast_pos hell
  have hrat := u_wallis_ratio_upper hMlo hell
  have hsq : (((1 + alpha / 2) / 2) * u_ssrw M_lo) * (((1 + alpha / 2) / 2) * u_ssrw M_lo) ≤
             ((1 - alpha / 4) * r_hi * u_ssrw ell) * ((1 - alpha / 4) * r_hi * u_ssrw ell) := by
    have hpoly : (1 + alpha / 2) * (1 + alpha / 2) * (1 + alpha / 2) ≤
                 (1 - alpha) * (1 - alpha / 4) * (1 - alpha / 4) * (2 * A * (r_hi * r_hi)) := by
      have ha_nn : 0 ≤ alpha := by grind only
      have ha_le1 : alpha ≤ 1 := by grind only
      have ha2 : alpha * alpha ≤ alpha := by
        have := rat_mul_le_mul_of_nonneg_left ha_nn ha_le1; grind only
      have ha3 : alpha * alpha * alpha ≤ alpha := by
        have := rat_mul_le_mul_of_nonneg_right ha_nn ha2; grind only
      have hlhs : (1 + alpha / 2) * (1 + alpha / 2) * (1 + alpha / 2) ≤ 1 + 4 * alpha := by grind only
      have hrhs1 : 1 - 2 * alpha ≤ (1 - alpha) * (1 - alpha / 4) * (1 - alpha / 4) := by
        have ha2_nn : 0 ≤ alpha * alpha := rat_mul_nonneg ha_nn ha_nn
        grind only
      have hX_nn : 0 ≤ 2 * A * (r_hi * r_hi) :=
        rat_mul_nonneg (show 0 ≤ 2 * A by grind only) (rat_mul_nonneg (show 0 ≤ r_hi by grind only) (show 0 ≤ r_hi by grind only))
      have hrhs2 := rat_mul_le_mul_of_nonneg_right hX_nn hrhs1
      have h2_le_4 : 2 * alpha * (2 * A * (r_hi * r_hi)) ≤ 4 * alpha * (2 * A * (r_hi * r_hi)) :=
        rat_mul_le_mul_of_nonneg_right hX_nn (show 2 * alpha ≤ 4 * alpha by grind only)
      have h4_le_32 : 4 * alpha * (1 + 2 * A * (r_hi * r_hi)) ≤ 32 * alpha * (1 + 2 * A * (r_hi * r_hi)) :=
        rat_mul_le_mul_of_nonneg_right (show 0 ≤ 1 + 2 * A * (r_hi * r_hi) by grind only) (show 4 * alpha ≤ 32 * alpha by grind only)
      grind only
    have h2e1 : ((2 * ell + 1 : Nat) : Rat) ≤ (2 + alpha) * (ell : Rat) := by
      have hcast : ((2 * ell + 1 : Nat) : Rat) = 2 * (ell : Rat) + 1 := by grind only
      rw [hcast]; grind only
    have hstep1 : ((1 - alpha) * A * (ell : Rat)) * (u_ssrw M_lo * u_ssrw M_lo) ≤
                  ((2 + alpha) * (ell : Rat)) * (u_ssrw ell * u_ssrw ell) := by
      have huM_nn : 0 ≤ u_ssrw M_lo := by have := u_ssrw_pos M_lo; grind only
      have hue_nn : 0 ≤ u_ssrw ell := by have := u_ssrw_pos ell; grind only
      have huM2 : 0 ≤ u_ssrw M_lo * u_ssrw M_lo := rat_mul_nonneg huM_nn huM_nn
      have hue2 : 0 ≤ u_ssrw ell * u_ssrw ell := rat_mul_nonneg hue_nn hue_nn
      have hm1 := rat_mul_le_mul_of_nonneg_right huM2 h2Mlo_ge
      have hm2 := rat_mul_le_mul_of_nonneg_right hue2 h2e1
      grind only
    have hfac_pos : 0 < (1 - alpha) * A * (ell : Rat) := rat_mul_pos (rat_mul_pos (by grind only) hA) hell_posR
    have hcoef_nn : 0 ≤ ((1 + alpha / 2) / 2) * ((1 + alpha / 2) / 2) :=
      rat_mul_nonneg (show 0 ≤ (1 + alpha / 2) / 2 by grind only) (show 0 ≤ (1 + alpha / 2) / 2 by grind only)
    have hstep2 := rat_mul_le_mul_of_nonneg_left hcoef_nn hstep1
    have hue_nn : 0 ≤ u_ssrw ell := by have := u_ssrw_pos ell; grind only
    have hstep3 := rat_mul_le_mul_of_nonneg_right (rat_mul_nonneg (show 0 ≤ (ell : Rat) by grind only) (rat_mul_nonneg hue_nn hue_nn)) hpoly
    have hcomb : ((1 - alpha) * A * (ell : Rat)) * ((((1 + alpha / 2) / 2) * u_ssrw M_lo) * (((1 + alpha / 2) / 2) * u_ssrw M_lo)) ≤
                 ((1 - alpha) * A * (ell : Rat)) * (((1 - alpha / 4) * r_hi * u_ssrw ell) * ((1 - alpha / 4) * r_hi * u_ssrw ell)) := by
      grind only
    have hi := rat_inv_pos hfac_pos
    have hne : (1 - alpha) * A * (ell : Rat) ≠ 0 := by grind only
    have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ ((1 - alpha) * A * (ell : Rat))⁻¹ by grind only) hcomb
    grind only
  apply Classical.byContradiction; intro hgt
  have hX_pos : 0 < ((1 + alpha / 2) / 2) * u_ssrw M_lo := rat_mul_pos (by grind only) (u_ssrw_pos M_lo)
  have hY_nn : 0 ≤ (1 - alpha / 4) * r_hi * u_ssrw ell :=
    rat_mul_nonneg (rat_mul_nonneg (by grind only) (by grind only)) (by have := u_ssrw_pos ell; grind only)
  have ha := rat_mul_le_mul_of_nonneg_left hY_nn (show (1 - alpha / 4) * r_hi * u_ssrw ell ≤ ((1 + alpha / 2) / 2) * u_ssrw M_lo by grind only)
  have hb := rat_mul_pos hX_pos (show 0 < ((1 + alpha / 2) / 2) * u_ssrw M_lo - (1 - alpha / 4) * r_hi * u_ssrw ell by grind only)
  grind only

/-- Standalone Wallis ratio helper for the lower bound in frozen_window_good_bounds. -/
private theorem window_ratio_lower (A r_lo alpha : Rat) (M_hi ell : Nat)
    (hA : 0 < A) (hrlo : 0 < r_lo) (ha0 : 0 < alpha) (ha16 : alpha ≤ 1 / 16)
    (halpha_lo : 32 * alpha ≤ 1 - 2 * A * (r_lo * r_lo))
    (hMhi : 1 ≤ M_hi) (hell : 1 ≤ ell)
    (h2Mhi1_le : ((2 * M_hi + 1 : Nat) : Rat) ≤ (1 + alpha) * A * (ell : Rat)) :
    r_lo * u_ssrw ell ≤ ((1 - 2 * alpha) / 2) * u_ssrw M_hi := by
  have hell_posR : (0 : Rat) < (ell : Rat) := natCast_pos hell
  have hrat := u_wallis_ratio_upper hell hMhi
  have hsq : (r_lo * u_ssrw ell) * (r_lo * u_ssrw ell) ≤
             (((1 - 2 * alpha) / 2) * u_ssrw M_hi) * (((1 - 2 * alpha) / 2) * u_ssrw M_hi) := by
    have hpoly : (1 + alpha) * (2 * A * (r_lo * r_lo)) ≤ (1 - 2 * alpha) * (1 - 2 * alpha) := by
      have ha2_nn : 0 ≤ alpha * alpha := rat_mul_nonneg (by grind only) (by grind only)
      have h1 : 1 - 4 * alpha ≤ (1 - 2 * alpha) * (1 - 2 * alpha) := by grind only
      have h2 : (1 + alpha) * (2 * A * (r_lo * r_lo)) ≤ 2 * A * (r_lo * r_lo) + alpha := by
        have hlt1 : 2 * A * (r_lo * r_lo) ≤ 1 := by grind only
        have hm := rat_mul_le_mul_of_nonneg_left (show 0 ≤ alpha by grind only) hlt1
        grind only
      grind only
    have hstep1 : (2 * (ell : Rat)) * (u_ssrw ell * u_ssrw ell) ≤
                  ((1 + alpha) * A * (ell : Rat)) * (u_ssrw M_hi * u_ssrw M_hi) := by
      have huM2 : 0 ≤ u_ssrw M_hi * u_ssrw M_hi := rat_mul_nonneg (by have := u_ssrw_pos M_hi; grind only) (by have := u_ssrw_pos M_hi; grind only)
      have hm := rat_mul_le_mul_of_nonneg_right huM2 h2Mhi1_le
      have h2e : ((2 * ell : Nat) : Rat) = 2 * (ell : Rat) := by grind only
      rw [h2e] at hrat; grind only
    have hfac_pos : 0 < (1 + alpha) * A * (ell : Rat) := rat_mul_pos (rat_mul_pos (by grind only) hA) hell_posR
    have hcoef_nn : 0 ≤ ((1 - 2 * alpha) / 2) * ((1 - 2 * alpha) / 2) :=
      rat_mul_nonneg (show 0 ≤ (1 - 2 * alpha) / 2 by grind only) (show 0 ≤ (1 - 2 * alpha) / 2 by grind only)
    have hstep2 := rat_mul_le_mul_of_nonneg_left hcoef_nn hstep1
    have hue_nn : 0 ≤ u_ssrw ell := by have := u_ssrw_pos ell; grind only
    have hstep3 := rat_mul_le_mul_of_nonneg_right (rat_mul_nonneg (show 0 ≤ (ell : Rat) by grind only) (rat_mul_nonneg hue_nn hue_nn)) hpoly
    have hcomb : ((1 + alpha) * A * (ell : Rat)) * ((r_lo * u_ssrw ell) * (r_lo * u_ssrw ell)) ≤
                 ((1 + alpha) * A * (ell : Rat)) * ((((1 - 2 * alpha) / 2) * u_ssrw M_hi) * (((1 - 2 * alpha) / 2) * u_ssrw M_hi)) := by
      grind only
    have hi := rat_inv_pos hfac_pos
    have hne : (1 + alpha) * A * (ell : Rat) ≠ 0 := by grind only
    have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ ((1 + alpha) * A * (ell : Rat))⁻¹ by grind only) hcomb
    grind only
  apply Classical.byContradiction; intro hgt
  have hX_pos : 0 < r_lo * u_ssrw ell := rat_mul_pos hrlo (u_ssrw_pos ell)
  have hY_nn : 0 ≤ ((1 - 2 * alpha) / 2) * u_ssrw M_hi := rat_mul_nonneg (by grind only) (by have := u_ssrw_pos M_hi; grind only)
  have ha := rat_mul_le_mul_of_nonneg_left hY_nn (show ((1 - 2 * alpha) / 2) * u_ssrw M_hi ≤ r_lo * u_ssrw ell by grind only)
  have hb := rat_mul_pos hX_pos (show 0 < r_lo * u_ssrw ell - ((1 - 2 * alpha) / 2) * u_ssrw M_hi by grind only)
  grind only

/-- Standalone exponential-tail helper for frozen_window_good_bounds. -/
private theorem frozen_window_tail_le (K : KComb) (j0 : Int) (hj0 : j0 ∈ K.B)
    (C_M C_tail N ell : Nat) (alpha : Rat)
    (hpow4 : 4 ≤ rpow (1 + KComb_pMin K) C_M)
    (hCtail : rpow (1 / 2 : Rat) C_tail ≤ alpha / 4)
    (w : List Bool) (hloc_j0 : C_tail ≤ locTime w j0)
    (h2ell : ∀ j ∈ K.B, locTime w j ≤ 2 * (ell + 1))
    (hCMN : (2 * C_M * K.B.length) * (ell + 1) ≤ N) :
    geomTail ((visitPos w).map K.p) (2 * N + 2) ≤ alpha / 4 := by
  have hpmin_pos : 0 < KComb_pMin K := (KComb_pMin_bounds K).1
  let ps := (visitPos w).map K.p
  let psB := ps.filter (fun q => decide (q ≠ (1 : Rat) / 2))
  have htail_eq : geomTail ps (2 * N + 2) = geomTail psB (2 * N + 2) := by
    simp only [geomTail]; congr 1
    apply finSum_congr; intro m _
    exact geomSumProb_filter_ne_half ps m
  rw [htail_eq]
  have hpsB_len_le : psB.length ≤ 2 * K.B.length * (ell + 1) := by
    have hlen := filter_ne_half_length_KComb K w
    have hfold : ∀ (bs : List Int), (∀ j ∈ bs, locTime w j ≤ 2 * (ell + 1)) →
        bs.foldr (fun j acc => locTime w j + acc) 0 ≤ 2 * bs.length * (ell + 1) := by
      intro bs; induction bs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hle
        simp only [List.foldr, List.length_cons]
        have h1 := hle x (List.mem_cons_self ..)
        have h2 := ih (fun j hj => hle j (List.mem_cons_of_mem x hj))
        have h3 : 2 * (xs.length + 1) * (ell + 1) = 2 * (ell + 1) + 2 * xs.length * (ell + 1) := by grind only
        omega
    change psB.length ≤ _
    rw [show psB.length = K.B.foldr (fun j acc => locTime w j + acc) 0 from hlen]
    exact hfold K.B h2ell
  have hpsB_len_ge : C_tail ≤ psB.length := by
    have hlen := filter_ne_half_length_KComb K w
    have hfold_ge : ∀ (bs : List Int), j0 ∈ bs → locTime w j0 ≤ bs.foldr (fun j acc => locTime w j + acc) 0 := by
      intro bs; induction bs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro hmem; simp only [List.foldr]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · omega
        · have := ih hmem'; omega
    have h1 := hfold_ge K.B hj0
    change C_tail ≤ psB.length
    rw [show psB.length = K.B.foldr (fun j acc => locTime w j + acc) 0 from hlen]
    omega
  have hCM_len : C_M * psB.length ≤ 2 * N + 2 := by
    have h1 : C_M * psB.length ≤ C_M * (2 * K.B.length * (ell + 1)) := Nat.mul_le_mul_left C_M hpsB_len_le
    have h2 : C_M * (2 * K.B.length * (ell + 1)) = (2 * C_M * K.B.length) * (ell + 1) := by grind only
    omega
  have hpsB_cond : ∀ q ∈ psB, 0 < q ∧ q ≤ (1 : Rat) / 2 ∧ (1 + KComb_pMin K) * (1 - 2 * q) ≤ 1 - q := by
    intro q hq
    have ⟨hq_in, _⟩ := List.mem_filter.mp hq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq_in
    have hp1 := KComb_p_pos K y
    have hp2 := KComb_p_le_half K y
    have hge := ((KComb_pMin_bounds K).2.2 y).1
    refine ⟨hp1, hp2, ?_⟩
    have hmul := rat_mul_le_mul_of_nonneg_right (show 0 ≤ 1 - 2 * K.p y by grind only) hge
    have hmul2 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ K.p y by grind only) (show 1 - 2 * K.p y ≤ 1 by grind only)
    grind only
  have hexp := geomTail_exp_bound psB (1 + KComb_pMin K) (by grind only) hpsB_cond (2 * N + 2)
  have hrpow_add : ∀ (x : Rat) (a b : Nat), rpow x (a + b) = rpow x a * rpow x b := by
    intro x a b; induction b with
    | zero => simp [rpow]
    | succ b ihb => rw [← Nat.add_assoc]; simp only [rpow, ihb]; grind only
  have hpow_ge : rpow 4 psB.length ≤ rpow (1 + KComb_pMin K) (2 * N + 2) := by
    have h1 : ∀ k : Nat, rpow 4 k ≤ rpow (1 + KComb_pMin K) (C_M * k) := by
      intro k; induction k with
      | zero => simp [rpow]
      | succ k ihk =>
        have hm : C_M * (k + 1) = C_M * k + C_M := by grind only
        rw [hm, hrpow_add]
        simp only [rpow]
        have h1' := rat_mul_le_mul_of_nonneg_right (show (0 : Rat) ≤ 4 by grind only) ihk
        have h2' := rat_mul_le_mul_of_nonneg_left (rpow_nonneg (show 0 ≤ 1 + KComb_pMin K by grind only) (C_M * k)) hpow4
        grind only
    have h2 : ∀ a b : Nat, a ≤ b → rpow (1 + KComb_pMin K) a ≤ rpow (1 + KComb_pMin K) b := by
      intro a b hab; induction hab with
      | refl => exact Rat.le_refl
      | @step m _ ih =>
        simp only [rpow]
        have hnn := rpow_nonneg (show 0 ≤ 1 + KComb_pMin K by grind only) m
        have hge1 : 1 ≤ 1 + KComb_pMin K := by grind only
        have := rat_mul_le_mul_of_nonneg_left hnn hge1
        grind only
    exact Rat.le_trans (h1 psB.length) (h2 _ _ hCM_len)
  have hdiv_le : rpow (2 : Rat) psB.length / rpow (1 + KComb_pMin K) (2 * N + 2) ≤ rpow (1 / 2 : Rat) psB.length := by
    have hden_pos := rpow_pos (show (0 : Rat) < 1 + KComb_pMin K by grind only) (2 * N + 2)
    rw [rat_div_le_iff hden_pos]
    have h24 : ∀ k : Nat, rpow (2 : Rat) k = rpow (1 / 2 : Rat) k * rpow 4 k := by
      intro k; induction k with | zero => simp [rpow] | succ k ihk => simp only [rpow]; grind only
    rw [h24 psB.length]
    exact rat_mul_le_mul_of_nonneg_left (rpow_nonneg (by grind only) _) hpow_ge
  have hhalf_anti : ∀ a b : Nat, a ≤ b → rpow (1 / 2 : Rat) b ≤ rpow (1 / 2 : Rat) a := by
    intro a b hab; induction hab with
    | refl => exact Rat.le_refl
    | @step m _ ih =>
      simp only [rpow]
      have hnn := rpow_nonneg (show (0 : Rat) ≤ 1 / 2 by grind only) m
      have hle1 : (1 : Rat) / 2 ≤ 1 := by grind only
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hnn hle1) (by grind only)
  exact Rat.le_trans hexp (Rat.le_trans hdiv_le (Rat.le_trans (hhalf_anti C_tail psB.length hpsB_len_ge) hCtail))

/-- Good-window pointwise sandwich for the inner frozen sum:
    given r_lo, r_hi > 0 with r_lo^2 < 1 / (2 * A_K K) < r_hi^2,
    there exist K_del ≥ 4, C_N ≥ 1, L_min ≥ 4 such that for every N ≥ 1 and every path
    w ∈ allPaths (2 * N) with ell = locTime w 0 - 1 ≥ L_min, C_N * (ell + 1) ≤ N,
    and |locTime w j - (ell + 1)| ≤ (ell + 1) / K_del for all j ∈ K.B,
    the inner frozen sum lies in [r_lo * u_ssrw ell, r_hi * u_ssrw ell]. -/
private theorem frozen_window_good_bounds (K : KComb) (r_lo r_hi : Rat)
    (hrlo : 0 < r_lo) (hrhi : 0 < r_hi)
    (hlo_sq : r_lo * r_lo < 1 / (2 * A_K K)) (hhi_sq : 1 / (2 * A_K K) < r_hi * r_hi) :
    ∃ (K_del C_N L_min : Nat), 4 ≤ K_del ∧ 1 ≤ C_N ∧ 4 ≤ L_min ∧
      ∀ (N : Nat), 1 ≤ N → ∀ w ∈ allPaths (2 * N),
        let ell := locTime w 0 - 1
        L_min ≤ ell → C_N * (ell + 1) ≤ N →
        (∀ j ∈ K.B,
          (locTime w j : Int) - ((ell + 1 : Nat) : Int) ≤ (((ell + 1) / K_del : Nat) : Int) ∧
          ((ell + 1 : Nat) : Int) - (locTime w j : Int) ≤ (((ell + 1) / K_del : Nat) : Int)) →
        r_lo * u_ssrw ell ≤ finSum (N + 1) (fun m => geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m) ∧
        finSum (N + 1) (fun m => geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m) ≤ r_hi * u_ssrw ell := by
  have hAK_pos : 0 < A_K K := A_K_pos K
  have hpmin_pos : 0 < KComb_pMin K := (KComb_pMin_bounds K).1
  have hgap_lo : 0 < 1 - 2 * A_K K * (r_lo * r_lo) := by
    have h1 := rat_mul_pos (show 0 < 2 * A_K K by grind only) (show 0 < 1 / (2 * A_K K) - r_lo * r_lo by grind only)
    have hne : 2 * A_K K ≠ 0 := by grind only
    grind only
  have hgap_hi : 0 < 2 * A_K K * (r_hi * r_hi) - 1 := by
    have h1 := rat_mul_pos (show 0 < 2 * A_K K by grind only) (show 0 < r_hi * r_hi - 1 / (2 * A_K K) by grind only)
    have hne : 2 * A_K K ≠ 0 := by grind only
    grind only
  -- Choose K_a ≥ 16 so alpha = 1 / K_a is small enough for both ratios:
  obtain ⟨Ka1, hKa1⟩ := rat_exists_nat_ge (32 * (1 + 2 * A_K K * (r_hi * r_hi)) / (2 * A_K K * (r_hi * r_hi) - 1))
  obtain ⟨Ka2, hKa2⟩ := rat_exists_nat_ge (32 / (1 - 2 * A_K K * (r_lo * r_lo)))
  let Ka : Nat := Ka1 + Ka2 + 16
  let alpha : Rat := 1 / (Ka : Rat)
  have hKa_pos : 16 ≤ Ka := by omega
  have hKa_posR : (0 : Rat) < (Ka : Rat) := natCast_pos (by omega)
  have halpha_pos : 0 < alpha := rat_div_pos (by grind only) hKa_posR
  have halpha_le16 : alpha ≤ 1 / 16 := by
    simp only [alpha]; rw [rat_div_le_iff hKa_posR]
    have hR := natCast_le hKa_pos; grind only
  have halpha_hi : 32 * alpha * (1 + 2 * A_K K * (r_hi * r_hi)) ≤ 2 * A_K K * (r_hi * r_hi) - 1 := by
    have h1 : 32 * (1 + 2 * A_K K * (r_hi * r_hi)) / (2 * A_K K * (r_hi * r_hi) - 1) ≤ (Ka : Rat) := by
      simp only [Ka]; grind only
    rw [rat_div_le_iff hgap_hi] at h1
    have h2 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ alpha by grind only) h1
    have hne : (Ka : Rat) ≠ 0 := by grind only
    simp only [alpha] at h2 ⊢; grind only
  have halpha_lo : 32 * alpha ≤ 1 - 2 * A_K K * (r_lo * r_lo) := by
    have h1 : 32 / (1 - 2 * A_K K * (r_lo * r_lo)) ≤ (Ka : Rat) := by simp only [Ka]; grind only
    rw [rat_div_le_iff hgap_lo] at h1
    have h2 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ alpha by grind only) h1
    have hne : (Ka : Rat) ≠ 0 := by grind only
    simp only [alpha] at h2 ⊢; grind only
  -- Pick a comb site j0 ∈ K.B for the parity-product bound:
  have hj0_ex : ∃ j0 : Int, j0 ∈ K.B := by
    cases hB : K.B with
    | nil => exact absurd hB K.hB_nonempty
    | cons j0 _ => exact ⟨j0, List.mem_cons_self ..⟩
  obtain ⟨j0, hj0⟩ := hj0_ex
  have ⟨hp0_pos, hp0_lt⟩ := K.hp_in j0 hj0
  have hq0_nn : 0 ≤ K.p j0 / (1 - K.p j0) := by
    have := rat_div_pos hp0_pos (show 0 < 1 - K.p j0 by grind only); grind only
  have hq0_lt1 : K.p j0 / (1 - K.p j0) < 1 := by
    have h1 := rat_mul_pos (rat_inv_pos (show 0 < 1 - K.p j0 by grind only)) (show 0 < (1 - K.p j0) - K.p j0 by grind only)
    have hne : 1 - K.p j0 ≠ 0 := by grind only
    grind only
  obtain ⟨C_par, hCpar1, hCpar⟩ := exists_rpow_lt_of_lt_one (K.p j0 / (1 - K.p j0)) (alpha / 4) hq0_nn hq0_lt1 (by grind only)
  obtain ⟨C_tail, hCtail1, hCtail⟩ := exists_rpow_lt_of_lt_one (1 / 2) (alpha / 4) (by grind only) (by grind only) (by grind only)
  obtain ⟨C_M, hCM1, hpow4⟩ := exists_rpow_ge_four (1 + KComb_pMin K) (by grind only)
  obtain ⟨K_A_raw, hKA_raw⟩ := rat_exists_nat_ge (A_K K + 1)
  let K_A : Nat := K_A_raw + 1
  -- Variance constant C_V such that V / delta^2 ≤ C_V / ell:
  let C_V : Rat := (512 * ((Ka * Ka : Nat) : Rat)) / (KComb_pMin K * A_K K)
  have hCV_pos : 0 < C_V := rat_div_pos (by have := natCast_pos (Nat.mul_pos (by omega : 0 < Ka) (by omega : 0 < Ka)); grind only)
    (rat_mul_pos hpmin_pos hAK_pos)
  obtain ⟨L1, hL1⟩ := rat_exists_nat_ge (64 / (alpha * A_K K))
  obtain ⟨L2, hL2⟩ := rat_exists_nat_ge (64 * (C_V * C_V) / ((alpha * alpha) * (r_hi * r_hi)))
  obtain ⟨L3, hL3⟩ := rat_exists_nat_ge (8 * C_V / alpha)
  let K_del : Nat := 16 * Ka
  let C_N : Nat := 2 * C_M * K.B.length + 4 * K_A + 4
  let L_min : Nat := 2 * C_par + 2 * C_tail + L1 + L2 + L3 + 16 * Ka + 16
  refine ⟨K_del, C_N, L_min, by omega, by omega, by omega, fun N hN w hw => ?_⟩
  intro ell hLmin hCN hdiff
  let ps := (visitPos w).map K.p
  have hps : ∀ q ∈ ps, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq; exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩
  have hell_pos : 1 ≤ ell := by omega
  have hell_posR : (0 : Rat) < (ell : Rat) := natCast_pos hell_pos
  -- 1) Bounds on geomMean ps: (1 - alpha/16) * A_K * (ell + 1) ≤ geomMean ps ≤ (1 + alpha/16) * A_K * (ell + 1)
  have hloc_bounds : ∀ j ∈ K.B,
      (1 - alpha / 16) * ((ell + 1 : Nat) : Rat) ≤ (locTime w j : Rat) ∧
      (locTime w j : Rat) ≤ (1 + alpha / 16) * ((ell + 1 : Nat) : Rat) := by
    intro j hj
    have ⟨hd1, hd2⟩ := hdiff j hj
    have hdiv_le : (((ell + 1) / K_del : Nat) : Rat) ≤ (alpha / 16) * ((ell + 1 : Nat) : Rat) := by
      have hnat : ((ell + 1) / K_del) * K_del ≤ ell + 1 := Nat.div_mul_le_self (ell + 1) K_del
      have hR := natCast_le hnat
      rw [Rat.natCast_mul] at hR
      have hKd_eq : (K_del : Rat) = 16 * (Ka : Rat) := by simp only [K_del]; grind only
      rw [hKd_eq] at hR
      have h16Ka_pos : (0 : Rat) < 16 * (Ka : Rat) := by grind only
      have hi := rat_inv_pos h16Ka_pos
      have hmul := rat_mul_le_mul_of_nonneg_right (show 0 ≤ (16 * (Ka : Rat))⁻¹ by grind only) hR
      have hne : (Ka : Rat) ≠ 0 := by grind only
      simp only [alpha]; grind only
    have hd1R : (locTime w j : Rat) - ((ell + 1 : Nat) : Rat) ≤ (((ell + 1) / K_del : Nat) : Rat) := by
      have h1 : locTime w j ≤ (ell + 1) + (ell + 1) / K_del := by omega
      have hR := natCast_le h1; rw [Rat.natCast_add] at hR; grind only
    have hd2R : ((ell + 1 : Nat) : Rat) - (locTime w j : Rat) ≤ (((ell + 1) / K_del : Nat) : Rat) := by
      have h1 : ell + 1 ≤ locTime w j + (ell + 1) / K_del := by omega
      have hR := natCast_le h1; rw [Rat.natCast_add] at hR; grind only
    exact ⟨by grind only, by grind only⟩
  have hmu_bounds :
      (1 - alpha / 16) * A_K K * ((ell + 1 : Nat) : Rat) ≤ geomMean ps ∧
      geomMean ps ≤ (1 + alpha / 16) * A_K K * ((ell + 1 : Nat) : Rat) := by
    rw [geomMean_KComb_path]
    have hAK_def : A_K K = listSum (K.B.map (fun j => 1 / (2 * K.p j) - 1)) := rfl
    have hsum_lo : listSum (K.B.map (fun j => ((1 - alpha / 16) * ((ell + 1 : Nat) : Rat)) * (1 / (2 * K.p j) - 1))) ≤
                   listSum (K.B.map (fun j => (locTime w j : Rat) * (1 / (2 * K.p j) - 1))) := by
      apply listSum_le; intro j hj
      have ⟨hp1, hp2⟩ := K.hp_in j hj
      have hc_nn : 0 ≤ 1 / (2 * K.p j) - 1 := by
        have := rat_div_pos (show 0 < 1 - 2 * K.p j by grind only) (show 0 < 2 * K.p j by grind only); grind only
      exact rat_mul_le_mul_of_nonneg_right hc_nn (hloc_bounds j hj).1
    have hsum_hi : listSum (K.B.map (fun j => (locTime w j : Rat) * (1 / (2 * K.p j) - 1))) ≤
                   listSum (K.B.map (fun j => ((1 + alpha / 16) * ((ell + 1 : Nat) : Rat)) * (1 / (2 * K.p j) - 1))) := by
      apply listSum_le; intro j hj
      have ⟨hp1, hp2⟩ := K.hp_in j hj
      have hc_nn : 0 ≤ 1 / (2 * K.p j) - 1 := by
        have := rat_div_pos (show 0 < 1 - 2 * K.p j by grind only) (show 0 < 2 * K.p j by grind only); grind only
      exact rat_mul_le_mul_of_nonneg_right hc_nn (hloc_bounds j hj).2
    have hfac_lo : listSum (K.B.map (fun j => ((1 - alpha / 16) * ((ell + 1 : Nat) : Rat)) * (1 / (2 * K.p j) - 1))) =
                   (1 - alpha / 16) * A_K K * ((ell + 1 : Nat) : Rat) := by
      have hmap : K.B.map (fun j => ((1 - alpha / 16) * ((ell + 1 : Nat) : Rat)) * (1 / (2 * K.p j) - 1)) =
                  (K.B.map (fun j => 1 / (2 * K.p j) - 1)).map (fun x => ((1 - alpha / 16) * ((ell + 1 : Nat) : Rat)) * x) := by
        rw [List.map_map]; rfl
      rw [hmap, listSum_mul_left, ← hAK_def]; grind only
    have hfac_hi : listSum (K.B.map (fun j => ((1 + alpha / 16) * ((ell + 1 : Nat) : Rat)) * (1 / (2 * K.p j) - 1))) =
                   (1 + alpha / 16) * A_K K * ((ell + 1 : Nat) : Rat) := by
      have hmap : K.B.map (fun j => ((1 + alpha / 16) * ((ell + 1 : Nat) : Rat)) * (1 / (2 * K.p j) - 1)) =
                  (K.B.map (fun j => 1 / (2 * K.p j) - 1)).map (fun x => ((1 + alpha / 16) * ((ell + 1 : Nat) : Rat)) * x) := by
        rw [List.map_map]; rfl
      rw [hmap, listSum_mul_left, ← hAK_def]; grind only
    rw [hfac_lo] at hsum_lo; rw [hfac_hi] at hsum_hi
    exact ⟨hsum_lo, hsum_hi⟩
  have hmu_pos : 0 < geomMean ps := by
    have h1 := rat_mul_pos (rat_mul_pos (show 0 < 1 - alpha / 16 by grind only) hAK_pos) (natCast_pos (show 0 < ell + 1 by omega))
    grind only
  have hmu_ge_half : (1 / 2) * A_K K * (ell : Rat) ≤ geomMean ps := by
    have h1 : (1 / 2) * A_K K * (ell : Rat) ≤ (1 - alpha / 16) * A_K K * ((ell + 1 : Nat) : Rat) := by
      have hA_nn : 0 ≤ A_K K := by grind only
      have ha : (1 / 2) * A_K K ≤ (1 - alpha / 16) * A_K K := rat_mul_le_mul_of_nonneg_right hA_nn (by grind only)
      have hb : (ell : Rat) ≤ ((ell + 1 : Nat) : Rat) := natCast_le (by omega)
      have hc := rat_mul_le_mul_of_nonneg_left (show 0 ≤ (1 / 2) * A_K K by grind only) hb
      have hd := rat_mul_le_mul_of_nonneg_right (natCast_le (Nat.zero_le (ell + 1))) ha
      grind only
    exact Rat.le_trans h1 hmu_bounds.1
  -- 2) Parity product ≤ alpha / 4:
  have hloc_j0_ge : ell / 2 ≤ locTime w j0 := by
    have ⟨_, hd2⟩ := hdiff j0 hj0
    have hdiv : (ell + 1) / K_del ≤ ell / 2 := by
      have h1 : 2 * ((ell + 1) / K_del) ≤ (ell + 1) / 2 := by
        have h4 : 4 ≤ K_del := by omega
        have hmul : 4 * ((ell + 1) / K_del) ≤ ell + 1 :=
          Nat.le_trans (Nat.mul_le_mul_right _ h4) (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (ell + 1) K_del)
        omega
      omega
    omega
  have hpar_le : geomParityProd ps ≤ alpha / 4 := by
    have h1 := geomParityProd_KComb_le K j0 w
    have hpow_anti : ∀ a b : Nat, a ≤ b → rpow (K.p j0 / (1 - K.p j0)) b ≤ rpow (K.p j0 / (1 - K.p j0)) a := by
      intro a b hab; induction hab with
      | refl => exact Rat.le_refl
      | @step m _ ih =>
        simp only [rpow]
        have hnn := rpow_nonneg hq0_nn m
        have hle1 : K.p j0 / (1 - K.p j0) ≤ 1 := by grind only
        exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hnn hle1) (by grind only)
    exact Rat.le_trans h1 (Rat.le_trans (hpow_anti C_par (locTime w j0) (by omega)) hCpar)
  -- 3) Tail geomTail ps (2*N + 2) ≤ alpha / 4 via frozen_window_tail_le:
  have htail_le : geomTail ps (2 * N + 2) ≤ alpha / 4 :=
    frozen_window_tail_le K j0 hj0 C_M C_tail N ell alpha hpow4 hCtail w (by omega)
      (fun j hj => by
        have ⟨hd1, _⟩ := hdiff j hj
        have hdiv : (ell + 1) / K_del ≤ ell + 1 := Nat.div_le_self _ _
        omega)
      (Nat.le_trans (Nat.mul_le_mul_right (ell + 1) (by simp only [C_N]; omega)) hCN)
  -- 4) Choose delta = (alpha / 16) * geomMean ps and M_lo, M_hi:
  let delta : Rat := (alpha / 16) * geomMean ps
  have hdelta_pos : 0 < delta := rat_mul_pos (by grind only) hmu_pos
  have hV_le : geomVar ps / (delta * delta) ≤ C_V / (ell : Rat) := by
    have hvar := geomVar_KComb_le K w
    have hden_pos : 0 < delta * delta := rat_mul_pos hdelta_pos hdelta_pos
    have h1 : geomVar ps / (delta * delta) ≤ (1 / (2 * KComb_pMin K)) / ((alpha / 16) * (alpha / 16) * geomMean ps) := by
      rw [rat_div_le_iff hden_pos]
      have hne1 : alpha ≠ 0 := by grind only
      have hne2 : geomMean ps ≠ 0 := by grind only
      have hne3 : KComb_pMin K ≠ 0 := by grind only
      have hre : (1 / (2 * KComb_pMin K)) / ((alpha / 16) * (alpha / 16) * geomMean ps) * (delta * delta) =
                 (1 / (2 * KComb_pMin K)) * geomMean ps := by simp only [delta]; grind only
      rw [hre]; exact hvar
    have h2 : (1 / (2 * KComb_pMin K)) / ((alpha / 16) * (alpha / 16) * geomMean ps) ≤ C_V / (ell : Rat) := by
      have hd1 : 0 < (alpha / 16) * (alpha / 16) * geomMean ps := rat_mul_pos (rat_mul_pos (by grind only) (by grind only)) hmu_pos
      have hd2 : 0 < KComb_pMin K * A_K K * (ell : Rat) := rat_mul_pos (rat_mul_pos hpmin_pos hAK_pos) hell_posR
      have hKa_ne : (Ka : Rat) ≠ 0 := by grind only
      have hKa2 : ((Ka * Ka : Nat) : Rat) = (Ka : Rat) * (Ka : Rat) := Rat.natCast_mul Ka Ka
      have hCV_eq : C_V / (ell : Rat) = 512 * ((Ka : Rat) * (Ka : Rat)) / (KComb_pMin K * A_K K * (ell : Rat)) := by
        simp only [C_V, hKa2]; grind only
      rw [hCV_eq, rat_div_le_iff hd1]
      have hre : 512 * ((Ka : Rat) * (Ka : Rat)) / (KComb_pMin K * A_K K * (ell : Rat)) * ((alpha / 16) * (alpha / 16) * geomMean ps) =
                 (2 * geomMean ps) / (KComb_pMin K * A_K K * (ell : Rat)) := by
        simp only [alpha]; grind only
      rw [hre, rat_le_div_iff hd2]
      have hne : KComb_pMin K ≠ 0 := by grind only
      have hsimp : (1 / (2 * KComb_pMin K)) * (KComb_pMin K * A_K K * (ell : Rat)) =
                   (1 / 2) * A_K K * (ell : Rat) := by grind only
      rw [hsimp]; grind only
    exact Rat.le_trans h1 h2
  have hV_le_alpha : geomVar ps / (delta * delta) ≤ alpha / 4 := by
    have h1 : 8 * C_V / alpha ≤ (ell : Rat) := by
      have hR := natCast_le (show L3 ≤ ell by omega); grind only
    rw [rat_div_le_iff halpha_pos] at h1
    have h2 : C_V / (ell : Rat) ≤ alpha / 4 := by
      rw [rat_div_le_iff hell_posR]; grind only
    exact Rat.le_trans hV_le h2
  have hV_le_rhi : geomVar ps / (delta * delta) ≤ (alpha / 4) * r_hi * u_ssrw ell := by
    have h1 : 64 * (C_V * C_V) / ((alpha * alpha) * (r_hi * r_hi)) ≤ (ell : Rat) := by
      have hR := natCast_le (show L2 ≤ ell by omega); grind only
    have hden_pos : 0 < (alpha * alpha) * (r_hi * r_hi) := rat_mul_pos (rat_mul_pos halpha_pos halpha_pos) (rat_mul_pos hrhi hrhi)
    rw [rat_div_le_iff hden_pos] at h1
    have hwl := u_wallis_lower ell hell_pos
    have h2e : ((2 * ell : Nat) : Rat) = 2 * (ell : Rat) := by grind only
    rw [h2e] at hwl
    -- (C_V / ell)^2 ≤ ((alpha / 4) * r_hi * u_ssrw ell)^2:
    have hsq : (C_V / (ell : Rat)) * (C_V / (ell : Rat)) ≤ ((alpha / 4) * r_hi * u_ssrw ell) * ((alpha / 4) * r_hi * u_ssrw ell) := by
      have hne : (ell : Rat) ≠ 0 := by grind only
      have hlhs : (C_V / (ell : Rat)) * (C_V / (ell : Rat)) = (C_V * C_V) / ((ell : Rat) * (ell : Rat)) := by grind only
      rw [hlhs, rat_div_le_iff (rat_mul_pos hell_posR hell_posR)]
      have hm1 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ (alpha * alpha) * (r_hi * r_hi) by grind only)
        (rat_mul_le_mul_of_nonneg_left (show 0 ≤ (ell : Rat) by grind only) hwl)
      grind only
    have hle_CV : C_V / (ell : Rat) ≤ (alpha / 4) * r_hi * u_ssrw ell := by
      apply Classical.byContradiction; intro hgt
      have hX_pos : 0 < C_V / (ell : Rat) := rat_div_pos hCV_pos hell_posR
      have hY_nn : 0 ≤ (alpha / 4) * r_hi * u_ssrw ell :=
        rat_mul_nonneg (rat_mul_nonneg (by grind only) (by grind only)) (by have := u_ssrw_pos ell; grind only)
      have ha := rat_mul_le_mul_of_nonneg_left hY_nn (show (alpha / 4) * r_hi * u_ssrw ell ≤ C_V / (ell : Rat) by grind only)
      have hb := rat_mul_pos hX_pos (show 0 < C_V / (ell : Rat) - (alpha / 4) * r_hi * u_ssrw ell by grind only)
      grind only
    exact Rat.le_trans hV_le hle_CV
  -- 5) Construct M_lo and M_hi and verify their bounds:
  have h2_small : 4 ≤ (alpha / 4) * A_K K * (ell : Rat) := by
    have h1 : 64 / (alpha * A_K K) ≤ (ell : Rat) := by
      have hR := natCast_le (show L1 ≤ ell by omega); grind only
    rw [rat_div_le_iff (rat_mul_pos halpha_pos hAK_pos)] at h1
    grind only
  have hKa_le_ell : 4 * Ka ≤ ell := by omega
  clear hKa1 hKa2 hL1 hL2 hL3 hCpar hCtail hpow4 hdiff hloc_bounds hV_le hCV_pos hloc_j0_ge hq0_nn hq0_lt1
  have h1_small : 1 ≤ alpha * (ell : Rat) := by
    have hR := natCast_le (show Ka ≤ ell by omega)
    have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ alpha by grind only) hR
    have hne : (Ka : Rat) ≠ 0 := by grind only
    simp only [alpha] at hmul ⊢; grind only
  have hlo_nn : 0 ≤ geomMean ps - delta := by
    have : delta ≤ geomMean ps / 16 := by
      have := rat_mul_le_mul_of_nonneg_right (show 0 ≤ geomMean ps by grind only) (show alpha / 16 ≤ 1 / 16 by grind only)
      simp only [delta]; grind only
    grind only
  obtain ⟨M_lo, hMlo_le, hMlo_gt⟩ := exists_even_floor (geomMean ps - delta) hlo_nn
  obtain ⟨M_hi_raw, hMhi_le, hMhi_gt⟩ := exists_even_floor (geomMean ps + delta) (by grind only)
  let M_hi : Nat := M_hi_raw + 1
  have h2Mlo_ge : (1 - alpha) * A_K K * (ell : Rat) ≤ ((2 * M_lo : Nat) : Rat) := by
    have h1 : (1 - alpha / 4) * A_K K * (ell : Rat) ≤ geomMean ps - delta := by
      have hda : geomMean ps - delta = (1 - alpha / 16) * geomMean ps := by simp only [delta]; grind only
      rw [hda]
      have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 1 - alpha / 16 by grind only) hmu_bounds.1
      have hge1 : (ell : Rat) ≤ ((ell + 1 : Nat) : Rat) := natCast_le (by omega)
      have hmul2 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ (1 - alpha / 16) * (1 - alpha / 16) * A_K K by
        exact rat_mul_nonneg (rat_mul_nonneg (by grind only) (by grind only)) (by grind only)) hge1
      have hcoef : 1 - alpha / 4 ≤ (1 - alpha / 16) * (1 - alpha / 16) := by
        have hsq_nn : 0 ≤ (alpha / 16) * (alpha / 16) := rat_mul_nonneg (by grind only) (by grind only)
        grind only
      have hmul3 := rat_mul_le_mul_of_nonneg_right (rat_mul_nonneg (show 0 ≤ A_K K by grind only) (show 0 ≤ (ell : Rat) by grind only)) hcoef
      grind only
    have hcast : ((2 * M_lo + 2 : Nat) : Rat) = ((2 * M_lo : Nat) : Rat) + 2 := by grind only
    rw [hcast] at hMlo_gt; grind only
  have h2Mhi1_le : ((2 * M_hi + 1 : Nat) : Rat) ≤ (1 + alpha) * A_K K * (ell : Rat) := by
    have h1 : geomMean ps + delta ≤ (1 + alpha / 4) * A_K K * ((ell + 1 : Nat) : Rat) := by
      have hda : geomMean ps + delta = (1 + alpha / 16) * geomMean ps := by simp only [delta]; grind only
      rw [hda]
      have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 1 + alpha / 16 by grind only) hmu_bounds.2
      have hcoef : (1 + alpha / 16) * (1 + alpha / 16) ≤ 1 + alpha / 4 := by
        have ha16_nn : 0 ≤ alpha / 16 := by grind only
        have hsq : (alpha / 16) * (alpha / 16) ≤ alpha / 16 := by
          have := rat_mul_le_mul_of_nonneg_left ha16_nn (show alpha / 16 ≤ 1 by grind only); grind only
        grind only
      have hmul2 := rat_mul_le_mul_of_nonneg_right
        (rat_mul_nonneg (show 0 ≤ A_K K by grind only) (natCast_le (Nat.zero_le (ell + 1)))) hcoef
      grind only
    have hcast1 : ((ell + 1 : Nat) : Rat) = (ell : Rat) + 1 := by grind only
    have hA_le_ell : A_K K ≤ (alpha / 4) * A_K K * (ell : Rat) := by
      have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ A_K K by grind only)
        (show 1 ≤ (alpha / 4) * (ell : Rat) by
          have hR := natCast_le (show 4 * Ka ≤ ell by omega)
          have hm := rat_mul_le_mul_of_nonneg_left (show 0 ≤ alpha / 4 by grind only) hR
          have hne : (Ka : Rat) ≠ 0 := by grind only
          simp only [alpha] at hm ⊢; grind only)
      grind only
    have hcast2 : ((2 * M_hi + 1 : Nat) : Rat) = ((2 * M_hi_raw : Nat) : Rat) + 3 := by simp only [M_hi]; grind only
    rw [hcast2]; rw [hcast1] at h1
    have hAK_nn : 0 ≤ A_K K := by grind only
    have hcoef2 : (1 + alpha / 4) * A_K K ≤ 2 * A_K K := rat_mul_le_mul_of_nonneg_right hAK_nn (show 1 + alpha / 4 ≤ 2 by grind only)
    grind only
  have hMlo_ge1 : 1 ≤ M_lo := by
    apply Classical.byContradiction; intro h0
    have hM0 : M_lo = 0 := by omega
    subst hM0; simp only [Nat.mul_zero] at h2Mlo_ge
    have hpos := rat_mul_pos (rat_mul_pos (show 0 < 1 - alpha by grind only) hAK_pos) hell_posR
    grind only
  have hMhi_ge1 : 1 ≤ M_hi := by simp only [M_hi]; omega
  have hMhi_leN : M_hi ≤ N := by
    have h2M_lt : ((2 * M_hi + 1 : Nat) : Rat) ≤ ((2 * N : Nat) : Rat) := by
      have h1 : (1 + alpha) * A_K K * (ell : Rat) ≤ 2 * (K_A : Rat) * ((ell + 1 : Nat) : Rat) := by
        have hKA_ge : A_K K ≤ (K_A : Rat) := by simp only [K_A]; grind only
        have ha : (1 + alpha) * A_K K ≤ 2 * (K_A : Rat) := by
          have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 1 + alpha by grind only) hKA_ge
          have := rat_mul_le_mul_of_nonneg_right (natCast_le (Nat.zero_le K_A)) (show 1 + alpha ≤ 2 by grind only)
          grind only
        have hb : (ell : Rat) ≤ ((ell + 1 : Nat) : Rat) := natCast_le (by omega)
        have hc := rat_mul_le_mul_of_nonneg_left (rat_mul_nonneg (show 0 ≤ 1 + alpha by grind only) (show 0 ≤ A_K K by grind only)) hb
        have hd := rat_mul_le_mul_of_nonneg_right (natCast_le (Nat.zero_le (ell + 1))) ha
        grind only
      have h2 : 2 * K_A * (ell + 1) ≤ 2 * N := by
        have : 2 * K_A ≤ C_N := by simp only [C_N]; omega
        have := Nat.mul_le_mul_right (ell + 1) this
        omega
      have hR := natCast_le h2
      have hcast : ((2 * K_A * (ell + 1) : Nat) : Rat) = 2 * (K_A : Rat) * ((ell + 1 : Nat) : Rat) := by grind only
      rw [hcast] at hR
      exact Rat.le_trans h2Mhi1_le (Rat.le_trans h1 hR)
    have hnat : 2 * M_hi + 1 ≤ 2 * N := by
      apply Classical.byContradiction; intro hgt
      have hR := natCast_le (show 2 * N + 1 ≤ 2 * M_hi + 1 by omega)
      have hcast : ((2 * N + 1 : Nat) : Rat) = ((2 * N : Nat) : Rat) + 1 := by grind only
      rw [hcast] at hR; grind only
    omega
  have hMlo_leN : M_lo ≤ N := by
    have hle : ((2 * M_lo : Nat) : Rat) ≤ ((2 * M_hi : Nat) : Rat) := by
      have hcast : ((2 * M_hi : Nat) : Rat) = ((2 * M_hi_raw + 2 : Nat) : Rat) := by simp only [M_hi]; grind only
      rw [hcast]; grind only
    have hnat : 2 * M_lo ≤ 2 * M_hi := by
      apply Classical.byContradiction; intro hgt
      have hR := natCast_le (show 2 * M_hi + 1 ≤ 2 * M_lo by omega)
      have hcast : ((2 * M_hi + 1 : Nat) : Rat) = ((2 * M_hi : Nat) : Rat) + 1 := by grind only
      rw [hcast] at hR; grind only
    omega
  -- 6) Upper bound: E_w ≤ r_hi * u_ssrw ell
  have hupper : finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) ≤ r_hi * u_ssrw ell := by
    have hup := geom_even_u_upper ps hps M_lo N hMlo_leN delta hdelta_pos hMlo_le
    have hcoef_le : (1 + geomParityProd ps + geomTail ps (2 * N + 2)) / 2 ≤ (1 + alpha / 2) / 2 := by grind only
    have hterm1 : u_ssrw M_lo * ((1 + geomParityProd ps + geomTail ps (2 * N + 2)) / 2) ≤
                  ((1 + alpha / 2) / 2) * u_ssrw M_lo := by
      have hu_nn : 0 ≤ u_ssrw M_lo := by have := u_ssrw_pos M_lo; grind only
      have := rat_mul_le_mul_of_nonneg_left hu_nn hcoef_le; grind only
    -- Show ((1 + alpha/2) / 2) * u_ssrw M_lo ≤ (1 - alpha/4) * r_hi * u_ssrw ell:
    have hmain_le : ((1 + alpha / 2) / 2) * u_ssrw M_lo ≤ (1 - alpha / 4) * r_hi * u_ssrw ell :=
      window_ratio_upper (A_K K) r_hi alpha M_lo ell hAK_pos hrhi halpha_pos halpha_le16 halpha_hi hMlo_ge1 hell_pos h1_small h2Mlo_ge
    exact Rat.le_trans hup (by grind only)
  -- 7) Lower bound: r_lo * u_ssrw ell ≤ E_w
  have hlower : r_lo * u_ssrw ell ≤ finSum (N + 1) (fun m => geomSumProb ps (2 * m) * u_ssrw m) := by
    have hMhi_ge_mu : geomMean ps + delta ≤ ((2 * M_hi : Nat) : Rat) := by
      have hcast : ((2 * M_hi : Nat) : Rat) = ((2 * M_hi_raw + 2 : Nat) : Rat) := by simp only [M_hi]; grind only
      rw [hcast]; grind only
    have hlo := geom_even_u_lower ps hps M_hi N hMhi_leN delta hdelta_pos hMhi_ge_mu
    have hcoef_ge : (1 - 2 * alpha) / 2 ≤ (1 - geomParityProd ps - 2 * geomTail ps (2 * N + 2)) / 2 - geomVar ps / (delta * delta) := by
      grind only
    have hterm1 : ((1 - 2 * alpha) / 2) * u_ssrw M_hi ≤
                  u_ssrw M_hi * ((1 - geomParityProd ps - 2 * geomTail ps (2 * N + 2)) / 2 - geomVar ps / (delta * delta)) := by
      have hu_nn : 0 ≤ u_ssrw M_hi := by have := u_ssrw_pos M_hi; grind only
      have := rat_mul_le_mul_of_nonneg_left hu_nn hcoef_ge; grind only
    have hmain_ge : r_lo * u_ssrw ell ≤ ((1 - 2 * alpha) / 2) * u_ssrw M_hi :=
      window_ratio_lower (A_K K) r_lo alpha M_hi ell hAK_pos hrlo halpha_pos halpha_le16 halpha_lo hMhi_ge1 hell_pos h2Mhi1_le
    exact Rat.le_trans hmain_ge (Rat.le_trans hterm1 hlo)
  exact ⟨hlower, hupper⟩

/-- Integer square root existence: for every N ≥ 1, ∃ s ≥ 1, s * s ≤ N ∧ N < (s + 1) * (s + 1). -/
private theorem exists_isqrt (N : Nat) (hN : 1 ≤ N) :
    ∃ s : Nat, 1 ≤ s ∧ s * s ≤ N ∧ N < (s + 1) * (s + 1) := by
  have hex : ∀ k : Nat, N < (k + 1) * (k + 1) → ∃ s : Nat, s * s ≤ N ∧ N < (s + 1) * (s + 1) := by
    intro k; induction k with
    | zero => intro h; exact ⟨0, Nat.zero_le N, h⟩
    | succ k ihk =>
      intro hlt
      by_cases hle : (k + 1) * (k + 1) ≤ N
      · exact ⟨k + 1, hle, hlt⟩
      · exact ihk (by omega)
  have hN_lt : N < (N + 1) * (N + 1) := by
    have : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by grind only
    omega
  obtain ⟨s, hs1, hs2⟩ := hex N hN_lt
  have hs_pos : 1 ≤ s := by
    apply Classical.byContradiction; intro h0
    have : s = 0 := by omega
    subst this; simp at hs2; omega
  exact ⟨s, hs_pos, hs1, hs2⟩

/-- Helper: if 0 ≤ X, 0 ≤ Y, and rpow X 4 ≤ rpow Y 4, then X ≤ Y. -/
private theorem rat_le_of_rpow4_le (X Y : Rat) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h4 : rpow X 4 ≤ rpow Y 4) : X ≤ Y := by
  apply Classical.byContradiction; intro hgt
  have hX_pos : 0 < X := by grind only
  have h2 : Y * Y < X * X := by
    have ha := rat_mul_le_mul_of_nonneg_left hY (show Y ≤ X by grind only)
    have hb := rat_mul_pos hX_pos (show 0 < X - Y by grind only)
    grind only
  have hY2_nn : 0 ≤ Y * Y := rat_mul_nonneg hY hY
  have hX2_pos : 0 < X * X := rat_mul_pos hX_pos hX_pos
  have h4' : (Y * Y) * (Y * Y) < (X * X) * (X * X) := by
    have ha := rat_mul_le_mul_of_nonneg_left hY2_nn (show Y * Y ≤ X * X by grind only)
    have hb := rat_mul_pos hX2_pos (show 0 < X * X - Y * Y by grind only)
    grind only
  simp only [rpow] at h4; grind only

/-- Helper: C_err / N ≤ eta * b_ref N for all sufficiently large N. -/
private theorem frozen_inv_N_b_bound (C_err eta : Rat) (hC : 0 ≤ C_err) (heta : 0 < eta) :
    ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → C_err / (N : Rat) ≤ eta * b_ref N := by
  obtain ⟨K, hK⟩ := rat_exists_nat_ge (256 * rpow C_err 4 / rpow eta 4)
  refine ⟨K + 1, by omega, fun N hN => ?_⟩
  have hN_pos : (0 : Rat) < (N : Rat) := natCast_pos (by omega)
  have hX_nn : 0 ≤ C_err / (N : Rat) := by
    have := rat_inv_pos hN_pos
    have hmul := rat_mul_nonneg hC (show 0 ≤ (N : Rat)⁻¹ by grind only)
    have hdiv : C_err / (N : Rat) = C_err * (N : Rat)⁻¹ := by grind only
    rw [hdiv]; exact hmul
  have hY_nn : 0 ≤ eta * b_ref N := rat_mul_nonneg (by grind only) (by have := b_ref_pos N; grind only)
  apply rat_le_of_rpow4_le _ _ hX_nn hY_nn
  have hb4 := b_ref_lower N (by omega)
  have hb4_eq : 1 ≤ 256 * rpow (N : Rat) 3 * rpow (b_ref N) 4 := by
    have hc : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by grind only
    have h4N : rpow ((4 * N : Nat) : Rat) 3 = 64 * rpow (N : Rat) 3 := by rw [hc]; simp only [rpow]; grind only
    rw [h4N] at hb4; grind only
  have hN4_pos : 0 < rpow (N : Rat) 4 := rpow_pos hN_pos 4
  have hX4 : rpow (C_err / (N : Rat)) 4 = rpow C_err 4 / rpow (N : Rat) 4 := by
    have hne : (N : Rat) ≠ 0 := by grind only
    simp only [rpow]; grind only
  have hY4 : rpow (eta * b_ref N) 4 = rpow eta 4 * rpow (b_ref N) 4 := by simp only [rpow]; grind only
  rw [hX4, hY4, rat_div_le_iff hN4_pos]
  have he4_pos : 0 < rpow eta 4 := rpow_pos heta 4
  have hK_le : 256 * rpow C_err 4 / rpow eta 4 ≤ (N : Rat) := by
    have hR := natCast_le (show K ≤ N by omega); grind only
  rw [rat_div_le_iff he4_pos] at hK_le
  have hmul1 := rat_mul_le_mul_of_nonneg_left (show 0 ≤ rpow C_err 4 by exact rpow_nonneg hC 4) hb4_eq
  have hb_nn : 0 ≤ b_ref N := by have := b_ref_pos N; grind only
  have hmul2 := rat_mul_le_mul_of_nonneg_right
    (rat_mul_nonneg (rpow_nonneg (show 0 ≤ (N : Rat) by grind only) 3)
      (rpow_nonneg hb_nn 4)) hK_le
  have hN4_eq : rpow (N : Rat) 4 = (N : Rat) * rpow (N : Rat) 3 := by simp only [rpow]; grind only
  rw [hN4_eq]; grind only

/-- Helper: small-ell tail (both unshifted at 0 and shifted at j0) bounded by eta * b_ref N. -/
private theorem frozen_small_tail_b_bound (C_fac eta : Rat) (d : Nat) (hC : 0 < C_fac) (heta : 0 < eta) :
    ∃ (K_lo N0 : Nat), 2 ≤ K_lo ∧ 1 ≤ N0 ∧ ∀ (N s : Nat), N0 ≤ N → s * s ≤ N → N < (s + 1) * (s + 1) →
      let L_lo := s / K_lo
      L_lo ≤ N ∧ 2 * L_lo + 2 * d ≤ N + d ∧
      C_fac * finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0) ≤ eta * b_ref N ∧
      C_fac * finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw k else 0) ≤ eta * b_ref N := by
  let C_eff : Rat := C_fac * ((4 * d + 2 : Nat) : Rat)
  have hCeff_pos : 0 < C_eff := rat_mul_pos hC (natCast_pos (by omega))
  obtain ⟨K_raw, hK_raw⟩ := rat_exists_nat_ge (262144 * rpow C_eff 4 / rpow eta 4)
  let K_lo : Nat := K_raw + 4
  let N0 : Nat := (4 * d + 4) * (4 * d + 4) * K_lo * K_lo + 16
  refine ⟨K_lo, N0, by omega, by omega, fun N s hN hs2 hs2_hi => ?_⟩
  intro L_lo
  have hs_le_N : s ≤ N := by
    have : s ≤ s * s := by cases s with | zero => simp | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hL_le_s : L_lo ≤ s := Nat.div_le_self s K_lo
  have hL_le_N : L_lo ≤ N := Nat.le_trans hL_le_s hs_le_N
  have h2L_le : 2 * L_lo + 2 * d ≤ N + d := by
    have h1 : 2 * L_lo ≤ s := by
      have ha : 2 * L_lo ≤ K_lo * L_lo := Nat.mul_le_mul_right L_lo (by simp only [K_lo]; omega)
      have hb : K_lo * L_lo ≤ s := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self s K_lo
      omega
    have h2 : d ≤ N - s := by
      have h4d : 4 * d ≤ N := by
        have hK1 : 1 ≤ (4 * d + 4) * K_lo * K_lo := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have ha := Nat.le_mul_of_pos_right (4 * d + 4) hK1
        have hre : (4 * d + 4) * ((4 * d + 4) * K_lo * K_lo) = (4 * d + 4) * (4 * d + 4) * K_lo * K_lo := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      have hs_half : 2 * s ≤ N := by
        apply Classical.byContradiction; intro hgt
        have hs4 : 4 ≤ s := by
          apply Classical.byContradiction; intro hlt
          have : s * s ≤ 9 := Nat.mul_le_mul (show s ≤ 3 by omega) (show s ≤ 3 by omega)
          have : (s + 1) * (s + 1) ≤ 16 := Nat.mul_le_mul (show s + 1 ≤ 4 by omega) (show s + 1 ≤ 4 by omega)
          omega
        have : 2 * s < s * s := by
          have := Nat.mul_le_mul_right s hs4; omega
        omega
      omega
    omega
  -- Common 4th-power bound: if T ≥ 0 and T^2 ≤ L'^3 / (2 * N^3) and L' ≤ 4 * s / K_lo, then C_eff * T ≤ eta * b_ref N:
  have hcore : ∀ (T : Rat) (L' : Nat), 0 ≤ T →
      T * T ≤ ((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat) →
      L' * K_lo ≤ 4 * s →
      C_eff * T ≤ eta * b_ref N := by
    intro T L' hT_nn hT2 hLK
    have hX_nn : 0 ≤ C_eff * T := rat_mul_nonneg (by grind only) hT_nn
    have hY_nn : 0 ≤ eta * b_ref N := rat_mul_nonneg (by grind only) (by have := b_ref_pos N; grind only)
    apply rat_le_of_rpow4_le _ _ hX_nn hY_nn
    have hN3_pos : (0 : Rat) < ((2 * N * N * N : Nat) : Rat) :=
      natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    have hL6_nat : (L' * L' * L') * (L' * L' * L') * K_lo ^ 6 ≤ 4096 * (N * N * N) := by
      have h1 : (L' * K_lo) ^ 6 ≤ (4 * s) ^ 6 := Nat.pow_le_pow_left hLK 6
      have h2 : (L' * K_lo) ^ 6 = (L' * L' * L') * (L' * L' * L') * K_lo ^ 6 := by
        rw [Nat.mul_pow]
        have : L' ^ 6 = (L' * L' * L') * (L' * L' * L') := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind only
        rw [this]
      have h3 : (4 * s) ^ 6 = 4096 * (s * s) * (s * s) * (s * s) := by
        rw [Nat.mul_pow]
        have h46 : 4 ^ 6 = 4096 := by decide
        have hs6 : s ^ 6 = (s * s) * (s * s) * (s * s) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind only
        rw [h46, hs6]; grind only
      have h4 : (s * s) * (s * s) * (s * s) ≤ N * N * N :=
        Nat.mul_le_mul (Nat.mul_le_mul hs2 hs2) hs2
      have h5 := Nat.mul_le_mul_left 4096 h4
      rw [h2, h3] at h1
      have h6 : 4096 * (s * s) * (s * s) * (s * s) = 4096 * ((s * s) * (s * s) * (s * s)) := by
        rw [Nat.mul_assoc 4096, Nat.mul_assoc 4096]
      rw [h6] at h1
      exact Nat.le_trans h1 h5
    have hT4 : rpow T 4 ≤ 1024 / (((K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat))) := by
      have hT2_nn : 0 ≤ T * T := rat_mul_nonneg hT_nn hT_nn
      have hsq : (T * T) * (T * T) ≤
                 (((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat)) *
                 (((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat)) :=
        Rat.le_trans (rat_mul_le_mul_of_nonneg_left hT2_nn hT2)
          (rat_mul_le_mul_of_nonneg_right (Rat.le_trans hT2_nn hT2) hT2)
      have hK_le_K6 : K_lo ≤ K_lo ^ 6 := by
        have h1 : 1 ≤ K_lo ^ 5 := Nat.pow_pos (by omega)
        have h2 := Nat.le_mul_of_pos_right K_lo h1
        have h3 : K_lo * K_lo ^ 5 = K_lo ^ 6 := by rw [← Nat.pow_succ']
        rw [h3] at h2; exact h2
      have hL6_K1 : (L' * L' * L') * (L' * L' * L') * K_lo ≤ 4096 * (N * N * N) :=
        Nat.le_trans (Nat.mul_le_mul_left _ hK_le_K6) hL6_nat
      have hR := natCast_le hL6_K1
      have hcast1 : (((L' * L' * L') * (L' * L' * L') * K_lo : Nat) : Rat) =
                    ((L' * L' * L' : Nat) : Rat) * ((L' * L' * L' : Nat) : Rat) * (K_lo : Rat) := by grind only
      have hcast2 : ((4096 * (N * N * N) : Nat) : Rat) = 4096 * ((N : Rat) * (N : Rat) * (N : Rat)) := by grind only
      rw [hcast1, hcast2] at hR
      have hden_pos : 0 < (K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat) :=
        rat_mul_pos (rat_mul_pos (rat_mul_pos (natCast_pos (by omega)) (natCast_pos (by omega))) (natCast_pos (by omega))) (natCast_pos (by omega))
      have hstep : (((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat)) *
                   (((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat)) ≤
                   1024 / ((K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat)) := by
        have h2N3_cast : ((2 * N * N * N : Nat) : Rat) = 2 * (N : Rat) * (N : Rat) * (N : Rat) := by grind only
        have hNne : (N : Rat) ≠ 0 := natCast_ne_zero (by omega)
        have h2N3_ne : ((2 * N * N * N : Nat) : Rat) ≠ 0 := by grind only
        have hrew : (((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat)) *
                    (((L' * L' * L' : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat)) =
                    (((L' * L' * L' : Nat) : Rat) * ((L' * L' * L' : Nat) : Rat)) /
                    (((2 * N * N * N : Nat) : Rat) * ((2 * N * N * N : Nat) : Rat)) := by grind only
        rw [hrew, rat_div_le_iff (rat_mul_pos hN3_pos hN3_pos)]
        have hre2 : 1024 / ((K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat)) *
                    (((2 * N * N * N : Nat) : Rat) * ((2 * N * N * N : Nat) : Rat)) =
                    (4096 * ((N : Rat) * (N : Rat) * (N : Rat))) / (K_lo : Rat) := by
          have hKne : (K_lo : Rat) ≠ 0 := natCast_ne_zero (by omega)
          rw [h2N3_cast]; grind only
        rw [hre2, rat_le_div_iff (natCast_pos (by omega : 0 < K_lo))]; exact hR
      simp only [rpow]; grind only
    have hb4 := b_ref_lower N (by omega)
    have hb4_eq : 1 ≤ 256 * rpow (N : Rat) 3 * rpow (b_ref N) 4 := by
      have hc : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by grind only
      have h4N : rpow ((4 * N : Nat) : Rat) 3 = 64 * rpow (N : Rat) 3 := by rw [hc]; simp only [rpow]; grind only
      rw [h4N] at hb4; grind only
    have he4_pos : 0 < rpow eta 4 := rpow_pos heta 4
    have hK_le : 262144 * rpow C_eff 4 / rpow eta 4 ≤ (K_lo : Rat) := by simp only [K_lo]; grind only
    rw [rat_div_le_iff he4_pos] at hK_le
    have hC4_nn : 0 ≤ rpow C_eff 4 := rpow_nonneg (by grind only) 4
    have hm1 := rat_mul_le_mul_of_nonneg_left hC4_nn hT4
    have hLHS : rpow (C_eff * T) 4 = rpow C_eff 4 * rpow T 4 := by simp only [rpow]; grind only
    have hRHS : rpow (eta * b_ref N) 4 = rpow eta 4 * rpow (b_ref N) 4 := by simp only [rpow]; grind only
    rw [hLHS, hRHS]
    have hden_pos : 0 < (K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat) :=
      rat_mul_pos (rat_mul_pos (rat_mul_pos (natCast_pos (by omega)) (natCast_pos (by omega))) (natCast_pos (by omega))) (natCast_pos (by omega))
    have hstep2 : rpow C_eff 4 * (1024 / ((K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat))) ≤
                  rpow eta 4 * rpow (b_ref N) 4 := by
      have hrew : rpow C_eff 4 * (1024 / ((K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat))) =
                  (1024 * rpow C_eff 4) / ((K_lo : Rat) * (N : Rat) * (N : Rat) * (N : Rat)) := by grind only
      rw [hrew, rat_div_le_iff hden_pos]
      have hN3_eq : rpow (N : Rat) 3 = (N : Rat) * (N : Rat) * (N : Rat) := by simp only [rpow]; grind only
      rw [hN3_eq] at hb4_eq
      have hmul_a := rat_mul_le_mul_of_nonneg_left (show 0 ≤ 1024 * rpow C_eff 4 by grind only) hb4_eq
      have hb_nn : 0 ≤ b_ref N := by have := b_ref_pos N; grind only
      have hmul_b := rat_mul_le_mul_of_nonneg_right
        (rat_mul_nonneg (rat_mul_nonneg (natCast_le (Nat.zero_le N)) (natCast_le (Nat.zero_le N)))
          (rat_mul_nonneg (natCast_le (Nat.zero_le N)) (rpow_nonneg hb_nn 4))) hK_le
      grind only
    exact Rat.le_trans hm1 hstep2
  -- 1) Unshifted small tail:
  have h1 : C_fac * finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0) ≤ eta * b_ref N := by
    let T1 := finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0)
    have hT1_nn : 0 ≤ T1 := finSum_nonneg (fun ell _ => by
      split
      · exact rat_mul_nonneg (phi_fps_nonneg ell N) (by have := u_ssrw_pos ell; grind only)
      · exact Rat.le_refl)
    have hT1_sq := S_phi_u_small_tail N L_lo (by omega) hL_le_N
    have hLK : L_lo * K_lo ≤ 4 * s := Nat.le_trans (Nat.div_mul_le_self s K_lo) (by omega)
    have hle1 : C_fac * T1 ≤ C_eff * T1 := by
      apply rat_mul_le_mul_of_nonneg_right hT1_nn
      have hge1 : (1 : Rat) ≤ ((4 * d + 2 : Nat) : Rat) := natCast_le (show 1 ≤ 4 * d + 2 by omega)
      have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ C_fac by grind only) hge1
      simp only [C_eff]; grind only
    exact Rat.le_trans hle1 (hcore T1 L_lo hT1_nn hT1_sq hLK)
  -- 2) Shifted small tail:
  have h2 : C_fac * finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw k else 0) ≤ eta * b_ref N := by
    let T2 := finSum (2 * L_lo + 2 * d + 1) (fun ell => if 1 ≤ ell then phi_fps ell (N + d) * u_ssrw ell else 0)
    have hT2_nn : 0 ≤ T2 := finSum_nonneg (fun ell _ => by
      split
      · exact rat_mul_nonneg (phi_fps_nonneg ell (N + d)) (by have := u_ssrw_pos ell; grind only)
      · exact Rat.le_refl)
    have hshift_le : finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw k else 0) ≤
                     ((4 * d + 2 : Nat) : Rat) * T2 := by
      have hterm : ∀ k, k < 2 * L_lo + 1 →
          (if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw k else 0) ≤
          ((4 * d + 2 : Nat) : Rat) * (if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw (2 * d + k - 1) else 0) := by
        intro k _
        by_cases hk1 : 1 ≤ k
        · simp only [hk1, ite_true]
          have hrat : u_ssrw k ≤ ((4 * d + 2 : Nat) : Rat) * u_ssrw (2 * d + k - 1) := by
            by_cases hd0 : d = 0
            · subst hd0
              have hsub : 2 * 0 + k - 1 = k - 1 := by omega
              rw [hsub]
              have hanti := u_ssrw_antitone (show k - 1 ≤ k by omega)
              have hu_nn : 0 ≤ u_ssrw (k - 1) := Rat.le_of_lt (u_ssrw_pos _)
              have hcast2 : ((4 * 0 + 2 : Nat) : Rat) = 2 := by grind only
              rw [hcast2]; grind only
            · have hrat0 := u_ssrw_ratio_of_le k (2 * d + k - 1) (2 * d + 1) hk1 (by omega) (show 1 ≤ 2 * d + 1 by omega) (by
                have : (2 * d + 1) * k = 2 * d * k + k := by rw [Nat.add_mul, Nat.one_mul]
                have : 2 * d ≤ 2 * d * k := Nat.le_mul_of_pos_right (2 * d) hk1
                omega)
              have hcast : ((4 * d + 2 : Nat) : Rat) = ((2 * (2 * d + 1) : Nat) : Rat) := by
                have : 4 * d + 2 = 2 * (2 * d + 1) := by omega
                rw [this]
              rw [hcast]; exact hrat0
          have hmul := rat_mul_le_mul_of_nonneg_left (phi_fps_nonneg (2 * d + k - 1) (N + d)) hrat
          grind only
        · simp only [hk1, ite_false]; grind only
      have hsum1 : finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw k else 0) ≤
                   ((4 * d + 2 : Nat) : Rat) * finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw (2 * d + k - 1) else 0) := by
        rw [← finSum_mul_left]; apply finSum_le; exact hterm
      have hsum2 : finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw (2 * d + k - 1) else 0) ≤ T2 := by
        have hstep : ∀ M : Nat, finSum (M + 1) (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw (2 * d + k - 1) else 0) ≤
            finSum (M + 2 * d) (fun ell => if 1 ≤ ell then phi_fps ell (N + d) * u_ssrw ell else 0) := by
          intro M; induction M with
          | zero =>
            have h0 : finSum 1 (fun k => if 1 ≤ k then phi_fps (2 * d + k - 1) (N + d) * u_ssrw (2 * d + k - 1) else 0) = 0 := by
              simp only [finSum, show ¬(1 ≤ 0) by omega, ite_false]; grind only
            rw [h0]
            exact finSum_nonneg (fun ell _ => by
              split
              · exact rat_mul_nonneg (phi_fps_nonneg ell (N + d)) (by have := u_ssrw_pos ell; grind only)
              · exact Rat.le_refl)
          | succ M ihM =>
            have h1 : M + 1 + 2 * d = (M + 2 * d) + 1 := by omega
            rw [finSum_succ (M + 1), h1, finSum_succ (M + 2 * d)]
            have hsub : 2 * d + (M + 1) - 1 = M + 2 * d := by omega
            have hm1 : 1 ≤ M + 1 := by omega
            simp only [hm1, ite_true, hsub]
            by_cases hd0 : 1 ≤ M + 2 * d
            · simp only [hd0, ite_true]; grind only
            · have hz : M + 2 * d = 0 := by omega
              simp only [hd0, ite_false, hz]
              have hphi0 : phi_fps 0 (N + d) = 0 := by
                simp only [phi_fps, fpsPow, fpsOne, show N + d ≠ 0 by omega, ite_false]
              rw [hphi0]; grind only
        have htail_nn : 0 ≤ (if 1 ≤ 2 * L_lo + 2 * d then phi_fps (2 * L_lo + 2 * d) (N + d) * u_ssrw (2 * L_lo + 2 * d) else 0) := by
          split
          · exact rat_mul_nonneg (phi_fps_nonneg _ _) (Rat.le_of_lt (u_ssrw_pos _))
          · exact Rat.le_refl
        have h1 := hstep (2 * L_lo)
        simp only [T2]; rw [finSum_succ (2 * L_lo + 2 * d)]; grind only
      exact Rat.le_trans hsum1 (rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le _)) hsum2)
    -- Bound T2^2 ≤ (2*L_lo + 2*d)^3 / (2 * N^3) since (N + d)^3 ≥ N^3:
    have hT2_sq_raw := S_phi_u_small_tail (N + d) (2 * L_lo + 2 * d) (by omega) h2L_le
    have hT2_sq : T2 * T2 ≤ (((2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat) := by
      have hden_le : 2 * N * N * N ≤ 2 * (N + d) * (N + d) * (N + d) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)) (by omega)
      have hpos1 : (0 : Rat) < ((2 * N * N * N : Nat) : Rat) :=
        natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
      have hpos2 : (0 : Rat) < ((2 * (N + d) * (N + d) * (N + d) : Nat) : Rat) :=
        natCast_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
      have hdiv_le : (((2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) : Nat) : Rat) /
                     ((2 * (N + d) * (N + d) * (N + d) : Nat) : Rat) ≤
                     (((2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) : Nat) : Rat) /
                     ((2 * N * N * N : Nat) : Rat) := by
        rw [rat_div_le_iff hpos2]
        have hre : (((2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) : Nat) : Rat) / ((2 * N * N * N : Nat) : Rat) *
                   ((2 * (N + d) * (N + d) * (N + d) : Nat) : Rat) =
                   ((((2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) * (2 * L_lo + 2 * d) : Nat) : Rat) *
                    ((2 * (N + d) * (N + d) * (N + d) : Nat) : Rat)) / ((2 * N * N * N : Nat) : Rat) := by grind only
        rw [hre, rat_le_div_iff hpos1]
        exact rat_mul_le_mul_of_nonneg_left (natCast_le (Nat.zero_le _)) (natCast_le hden_le)
      exact Rat.le_trans hT2_sq_raw hdiv_le
    have hLK2 : (2 * L_lo + 2 * d) * K_lo ≤ 4 * s := by
      have h1 : 2 * L_lo * K_lo ≤ 2 * s := by
        have ha : L_lo * K_lo ≤ s := Nat.div_mul_le_self s K_lo
        have hb : 2 * L_lo * K_lo = 2 * (L_lo * K_lo) := Nat.mul_assoc 2 L_lo K_lo
        omega
      have h2 : 2 * d * K_lo ≤ 2 * s := by
        have hdk : d * K_lo ≤ s := by
          apply Classical.byContradiction; intro hgt
          have hlt2 : s + 1 ≤ (4 * d + 4) * K_lo := by
            have : (4 * d + 4) * K_lo = 4 * (d * K_lo) + 4 * K_lo := by rw [Nat.add_mul, Nat.mul_assoc]
            omega
          have hsq := Nat.mul_le_mul hlt2 hlt2
          have hre : ((4 * d + 4) * K_lo) * ((4 * d + 4) * K_lo) = (4 * d + 4) * (4 * d + 4) * K_lo * K_lo := by
            rw [Nat.mul_assoc, Nat.mul_left_comm K_lo (4 * d + 4), ← Nat.mul_assoc, ← Nat.mul_assoc]
          omega
        have hb : 2 * d * K_lo = 2 * (d * K_lo) := Nat.mul_assoc 2 d K_lo
        omega
      have h3 : (2 * L_lo + 2 * d) * K_lo = 2 * L_lo * K_lo + 2 * d * K_lo := Nat.add_mul ..
      omega
    have hfac := rat_mul_le_mul_of_nonneg_left (show 0 ≤ C_fac by grind only) hshift_le
    have hassoc : C_fac * (((4 * d + 2 : Nat) : Rat) * T2) = C_eff * T2 := by simp only [C_eff]; grind only
    rw [hassoc] at hfac
    exact Rat.le_trans hfac (hcore T2 (2 * L_lo + 2 * d) hT2_nn hT2_sq hLK2)
  exact ⟨hL_le_N, h2L_le, h1, h2⟩

/-- Helper: large-ell tail bounded by eta * b_ref N using S_phi_u_large_tail. -/
private theorem frozen_large_tail_b_bound (C_fac eta : Rat) (hC : 0 < C_fac) (heta : 0 < eta) :
    ∃ (K_hi N0 : Nat), 2 ≤ K_hi ∧ 1 ≤ N0 ∧ ∀ (N s : Nat), N0 ≤ N → s * s ≤ N → N < (s + 1) * (s + 1) →
      let L_hi := K_hi * s
      8 ≤ L_hi ∧ L_hi ≤ N ∧
      C_fac * finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) ≤ eta * b_ref N := by
  obtain ⟨K_raw, hK_raw⟩ := rat_exists_nat_ge (64 * rpow (16384 * 4 * C_fac) 4 / rpow eta 4)
  let K_hi : Nat := K_raw + 8
  let N0 : Nat := 4 * K_hi * K_hi + 64
  refine ⟨K_hi, N0, by omega, by omega, fun N s hN hs2 hs2_hi => ?_⟩
  intro L_hi
  have hs_ge : 2 * K_hi ≤ s := by
    apply Classical.byContradiction; intro hlt
    have h1 : s + 1 ≤ 2 * K_hi := by omega
    have hsq := Nat.mul_le_mul h1 h1
    have hre : (2 * K_hi) * (2 * K_hi) = 4 * K_hi * K_hi := by
      rw [Nat.mul_assoc, Nat.mul_left_comm K_hi 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have hL_ge8 : 8 ≤ L_hi := by
    have : 8 ≤ K_hi * 1 := by simp only [K_hi]; omega
    exact Nat.le_trans this (Nat.mul_le_mul_left K_hi (by omega))
  have hL_le_N : L_hi ≤ N := by
    have h1 : K_hi * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega
  refine ⟨hL_ge8, hL_le_N, ?_⟩
  let T := finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0)
  have hT_nn : 0 ≤ T := finSum_nonneg (fun ell _ => by
    split
    · exact rat_mul_nonneg (phi_fps_nonneg ell N) (by have := u_ssrw_pos ell; grind only)
    · exact Rat.le_refl)
  have hX_nn : 0 ≤ C_fac * T := rat_mul_nonneg (by grind only) hT_nn
  have hY_nn : 0 ≤ eta * b_ref N := rat_mul_nonneg (by grind only) (by have := b_ref_pos N; grind only)
  apply rat_le_of_rpow4_le _ _ hX_nn hY_nn
  have hlt := S_phi_u_large_tail N L_hi hL_ge8 hL_le_N
  -- Square hlt: T^2 ≤ 16384^2 * N^2 * u(N)^2 * u(L_hi)^2 / L_hi^4 ≤ 16384^2 * N / (4 * L_hi^5)
  have huN2 : ((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N) ≤ 1 := by
    have h1 := u_wallis_upper N
    have hu_nn : 0 ≤ u_ssrw N := by have := u_ssrw_pos N; grind only
    have h2 : 0 ≤ u_ssrw N * u_ssrw N := rat_mul_nonneg hu_nn hu_nn
    grind only
  have huL2 : ((2 * L_hi : Nat) : Rat) * (u_ssrw L_hi * u_ssrw L_hi) ≤ 1 := by
    have h1 := u_wallis_upper L_hi
    have hu_nn : 0 ≤ u_ssrw L_hi := by have := u_ssrw_pos L_hi; grind only
    have h2 : 0 ≤ u_ssrw L_hi * u_ssrw L_hi := rat_mul_nonneg hu_nn hu_nn
    grind only
  have hL_pos : (0 : Rat) < (L_hi : Rat) := natCast_pos (by omega)
  have hN_pos : (0 : Rat) < (N : Rat) := natCast_pos (by omega)
  have hT2 : T * T ≤ (16384 * 16384 : Rat) * (N : Rat) / (4 * rpow (L_hi : Rat) 5) := by
    have hsq : T * T ≤ ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi * L_hi : Nat) : Rat)) *
                       ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi * L_hi : Nat) : Rat)) :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left hT_nn hlt)
        (rat_mul_le_mul_of_nonneg_right (Rat.le_trans hT_nn hlt) hlt)
    have hprod_le : (((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N)) *
                    (((2 * L_hi : Nat) : Rat) * (u_ssrw L_hi * u_ssrw L_hi)) ≤ 1 := by
      have hnn : 0 ≤ ((2 * N : Nat) : Rat) * (u_ssrw N * u_ssrw N) :=
        rat_mul_nonneg (natCast_le (Nat.zero_le _)) (rat_mul_nonneg (by have := u_ssrw_pos N; grind only) (by have := u_ssrw_pos N; grind only))
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hnn huL2) (by grind only)
    have hden_pos : 0 < 4 * rpow (L_hi : Rat) 5 := rat_mul_pos (by grind only) (rpow_pos hL_pos 5)
    have hL2_cast : ((L_hi * L_hi : Nat) : Rat) = (L_hi : Rat) * (L_hi : Rat) := Rat.natCast_mul L_hi L_hi
    have h2N_cast : ((2 * N : Nat) : Rat) = 2 * (N : Rat) := by grind only
    have h2L_cast : ((2 * L_hi : Nat) : Rat) = 2 * (L_hi : Rat) := by grind only
    rw [h2N_cast] at hprod_le; rw [h2L_cast] at hprod_le
    have hstep : ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi * L_hi : Nat) : Rat)) *
                 ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi * L_hi : Nat) : Rat)) ≤
                 (16384 * 16384 : Rat) * (N : Rat) / (4 * rpow (L_hi : Rat) 5) := by
      rw [rat_le_div_iff hden_pos, hL2_cast]
      have hLne : (L_hi : Rat) ≠ 0 := by grind only
      have hre : ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi : Rat) * (L_hi : Rat))) *
                 ((16384 : Rat) * (N : Rat) * u_ssrw N * u_ssrw L_hi / ((L_hi : Rat) * (L_hi : Rat))) *
                 (4 * rpow (L_hi : Rat) 5) =
                 ((16384 * 16384 : Rat) * (N : Rat)) *
                 (((2 * (N : Rat)) * (u_ssrw N * u_ssrw N)) * ((2 * (L_hi : Rat)) * (u_ssrw L_hi * u_ssrw L_hi))) := by
        simp only [rpow]; grind only
      rw [hre]
      have hnn := rat_mul_nonneg (show (0 : Rat) ≤ 16384 * 16384 by grind only) (show 0 ≤ (N : Rat) by grind only)
      exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hnn hprod_le) (by grind only)
    exact Rat.le_trans hsq hstep
  -- Square hT2 and use N ≤ 4 * s^2 (so N^5 ≤ 1024 * s^10, hence L_hi^10 ≥ K_hi^10 * N^5 / 1024):
  have hN_le_4s2 : N ≤ 4 * (s * s) := by
    have : (s + 1) * (s + 1) ≤ 4 * (s * s) := by
      have h1 : s + 1 ≤ 2 * s := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : (2 * s) * (2 * s) = 4 * (s * s) := by grind only
      omega
    omega
  have hL10_ge : (K_hi : Rat) * rpow (N : Rat) 5 ≤ 1024 * rpow (L_hi : Rat) 10 := by
    have hnat : K_hi * N ^ 5 ≤ 1024 * L_hi ^ 10 := by
      have h1 : N ^ 5 ≤ (4 * (s * s)) ^ 5 := Nat.pow_le_pow_left hN_le_4s2 5
      have h2 : (4 * (s * s)) ^ 5 = 1024 * s ^ 10 := by
        rw [Nat.mul_pow]
        have h45 : 4 ^ 5 = 1024 := by decide
        have hs10 : (s * s) ^ 5 = s ^ 10 := by rw [Nat.mul_pow, ← Nat.pow_add]
        rw [h45, hs10]
      have h3 : K_hi ≤ K_hi ^ 10 := by
        have : 1 ≤ K_hi ^ 9 := Nat.pow_pos (by omega)
        have h := Nat.le_mul_of_pos_right K_hi this
        have h' : K_hi * K_hi ^ 9 = K_hi ^ 10 := by rw [← Nat.pow_succ']
        rw [h'] at h; exact h
      have h4 : K_hi * (1024 * s ^ 10) ≤ 1024 * (K_hi ^ 10 * s ^ 10) := by
        rw [Nat.mul_left_comm K_hi 1024]
        exact Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_right (s ^ 10) h3)
      have h5 : K_hi ^ 10 * s ^ 10 = L_hi ^ 10 := by simp only [L_hi, Nat.mul_pow]
      rw [h2] at h1; rw [h5] at h4
      exact Nat.le_trans (Nat.mul_le_mul_left K_hi h1) h4
    have hpow_nat : ∀ (m n : Nat), rpow (m : Rat) n = ((m ^ n : Nat) : Rat) := by
      intro m n; induction n with
      | zero => rfl
      | succ n ihn => have hp : m ^ (n + 1) = m ^ n * m := Nat.pow_succ ..; simp only [rpow, ihn, hp]; grind only
    have hR := natCast_le hnat
    have hc1 : ((K_hi * N ^ 5 : Nat) : Rat) = (K_hi : Rat) * rpow (N : Rat) 5 := by rw [Rat.natCast_mul, hpow_nat]
    have hc2 : ((1024 * L_hi ^ 10 : Nat) : Rat) = 1024 * rpow (L_hi : Rat) 10 := by
      rw [Rat.natCast_mul, hpow_nat]; grind only
    rw [hc1, hc2] at hR; exact hR
  have hb4 := b_ref_lower N (by omega)
  have hb4_eq : 1 ≤ 256 * rpow (N : Rat) 3 * rpow (b_ref N) 4 := by
    have hc : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by grind only
    have h4N : rpow ((4 * N : Nat) : Rat) 3 = 64 * rpow (N : Rat) 3 := by rw [hc]; simp only [rpow]; grind only
    rw [h4N] at hb4; grind only
  have hT4 : rpow T 4 ≤ rpow (16384 * 4 : Rat) 4 / (4 * (K_hi : Rat) * rpow (N : Rat) 3) := by
    have hT2_nn : 0 ≤ T * T := rat_mul_nonneg hT_nn hT_nn
    have hsq := Rat.le_trans (rat_mul_le_mul_of_nonneg_left hT2_nn hT2)
      (rat_mul_le_mul_of_nonneg_right (Rat.le_trans hT2_nn hT2) hT2)
    have hden1 : 0 < 16 * rpow (L_hi : Rat) 10 := rat_mul_pos (by grind only) (rpow_pos hL_pos 10)
    have hden2 : 0 < 4 * (K_hi : Rat) * rpow (N : Rat) 3 :=
      rat_mul_pos (rat_mul_pos (by grind only) (natCast_pos (by omega))) (rpow_pos hN_pos 3)
    have hstep : ((16384 * 16384 : Rat) * (N : Rat) / (4 * rpow (L_hi : Rat) 5)) *
                 ((16384 * 16384 : Rat) * (N : Rat) / (4 * rpow (L_hi : Rat) 5)) ≤
                 rpow (16384 * 4 : Rat) 4 / (4 * (K_hi : Rat) * rpow (N : Rat) 3) := by
      have hL5ne : rpow (L_hi : Rat) 5 ≠ 0 := by have := rpow_pos hL_pos 5; grind only
      have hL10_eq : rpow (L_hi : Rat) 5 * rpow (L_hi : Rat) 5 = rpow (L_hi : Rat) 10 := by simp only [rpow]; grind only
      have hrew : ((16384 * 16384 : Rat) * (N : Rat) / (4 * rpow (L_hi : Rat) 5)) *
                  ((16384 * 16384 : Rat) * (N : Rat) / (4 * rpow (L_hi : Rat) 5)) =
                  (rpow 16384 4 * ((N : Rat) * (N : Rat))) / (16 * rpow (L_hi : Rat) 10) := by
        rw [← hL10_eq]; simp only [rpow]; grind only
      rw [hrew, rat_div_le_iff hden1]
      have hre2 : rpow (16384 * 4 : Rat) 4 / (4 * (K_hi : Rat) * rpow (N : Rat) 3) * (16 * rpow (L_hi : Rat) 10) =
                  (1024 * rpow 16384 4 * rpow (L_hi : Rat) 10) / ((K_hi : Rat) * rpow (N : Rat) 3) := by
        have hKne : (K_hi : Rat) ≠ 0 := natCast_ne_zero (by omega)
        have hN3ne : rpow (N : Rat) 3 ≠ 0 := by have := rpow_pos hN_pos 3; grind only
        simp only [rpow]; grind only
      rw [hre2, rat_le_div_iff (rat_mul_pos (natCast_pos (by omega)) (rpow_pos hN_pos 3))]
      have hN5_eq : ((N : Rat) * (N : Rat)) * ((K_hi : Rat) * rpow (N : Rat) 3) = (K_hi : Rat) * rpow (N : Rat) 5 := by
        simp only [rpow]; grind only
      have hmul := rat_mul_le_mul_of_nonneg_left (show (0 : Rat) ≤ rpow 16384 4 by exact rpow_nonneg (by grind only) 4) hL10_ge
      have hassoc1 : rpow (16384 : Rat) 4 * ((N : Rat) * (N : Rat)) * ((K_hi : Rat) * rpow (N : Rat) 3) =
                     rpow (16384 : Rat) 4 * ((K_hi : Rat) * rpow (N : Rat) 5) := by rw [← hN5_eq]; grind only
      rw [hassoc1]; grind only
    have hT4_eq : rpow T 4 = (T * T) * (T * T) := by simp only [rpow]; grind only
    rw [hT4_eq]; exact Rat.le_trans hsq hstep
  have he4_pos : 0 < rpow eta 4 := rpow_pos heta 4
  have hK_le : 64 * rpow (16384 * 4 * C_fac) 4 / rpow eta 4 ≤ (K_hi : Rat) := by simp only [K_hi]; grind only
  rw [rat_div_le_iff he4_pos] at hK_le
  have hC4_nn : 0 ≤ rpow C_fac 4 := rpow_nonneg (by grind only) 4
  have hm1 := rat_mul_le_mul_of_nonneg_left hC4_nn hT4
  have hLHS : rpow (C_fac * T) 4 = rpow C_fac 4 * rpow T 4 := by simp only [rpow]; grind only
  have hRHS : rpow (eta * b_ref N) 4 = rpow eta 4 * rpow (b_ref N) 4 := by simp only [rpow]; grind only
  rw [hLHS, hRHS]
  have hden_pos : 0 < 4 * (K_hi : Rat) * rpow (N : Rat) 3 :=
    rat_mul_pos (rat_mul_pos (by grind only) (natCast_pos (by omega))) (rpow_pos hN_pos 3)
  have hstep2 : rpow C_fac 4 * (rpow (16384 * 4 : Rat) 4 / (4 * (K_hi : Rat) * rpow (N : Rat) 3)) ≤
                rpow eta 4 * rpow (b_ref N) 4 := by
    have hrew : rpow C_fac 4 * (rpow (16384 * 4 : Rat) 4 / (4 * (K_hi : Rat) * rpow (N : Rat) 3)) =
                rpow (16384 * 4 * C_fac) 4 / (4 * (K_hi : Rat) * rpow (N : Rat) 3) := by simp only [rpow]; grind only
    rw [hrew, rat_div_le_iff hden_pos]
    have hmul_a := rat_mul_le_mul_of_nonneg_left (rpow_nonneg (show 0 ≤ 16384 * 4 * C_fac by grind only) 4) hb4_eq
    have hb_nn : 0 ≤ b_ref N := by have := b_ref_pos N; grind only
    have hmul_b := rat_mul_le_mul_of_nonneg_right
      (rat_mul_nonneg (rpow_nonneg (show 0 ≤ (N : Rat) by grind only) 3)
        (rpow_nonneg hb_nn 4)) hK_le
    grind only
  exact Rat.le_trans hm1 hstep2

/-- Helper: swap finSum and listSum. -/
private theorem finSum_listSum_swap (l : List (List Bool)) (f : Nat → List Bool → Rat) :
    ∀ M : Nat, finSum M (fun m => listSum (l.map (f m))) =
               listSum (l.map (fun w => finSum M (fun m => f m w)))
  | 0 => by
    simp only [finSum]
    symm; exact listSum_eq_zero _ _ (fun _ _ => rfl)
  | M + 1 => by
    rw [finSum_succ, finSum_listSum_swap l f M]
    have hadd : listSum (l.map (fun w => finSum M (fun m => f m w))) + listSum (l.map (f M)) =
                listSum (l.map (fun w => finSum M (fun m => f m w) + f M w)) := (listSum_add l _ _).symm
    rw [hadd]
    apply listSum_congr; intro w _; rw [finSum_succ]

/-- Helper: union bound over K.B for |locTime w j - locTime w 0| > Delta. -/
private theorem path_bad_diff_KComb (K : KComb) (N Delta : Nat) (hD : 1 ≤ Delta) :
    (1 / rpow 2 (2 * N)) *
    listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                      (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
      then (1 : Rat) else 0)) ≤
    12 * ((K.B.foldr (fun j acc => (j.natAbs + 1) + acc) 0 : Nat) : Rat) / ((Delta * Delta : Nat) : Rat) := by
  have hgen : ∀ (bs : List Int),
      (1 / rpow 2 (2 * N)) *
      listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ bs, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                       (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) ≤
      12 * ((bs.foldr (fun j acc => (j.natAbs + 1) + acc) 0 : Nat) : Rat) / ((Delta * Delta : Nat) : Rat) := by
    intro bs; induction bs with
    | nil =>
      have hz : listSum ((allPaths (2 * N)).map (fun w =>
          if endPos w = 0 ∧ ¬(∀ j ∈ ([] : List Int), (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                      (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
          then (1 : Rat) else 0)) = 0 := by
        apply listSum_eq_zero; intro w _
        have htriv : ¬(endPos w = 0 ∧ ¬(∀ j ∈ ([] : List Int), (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                                (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))) := by
          intro h; apply h.2; intro j hj; cases hj
        simp [htriv]
      rw [hz]; simp only [List.foldr]; grind only
    | cons b bs ih =>
      have hsub : listSum ((allPaths (2 * N)).map (fun w =>
          if endPos w = 0 ∧ ¬(∀ j ∈ (b :: bs), (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
          then (1 : Rat) else 0)) ≤
          listSum ((allPaths (2 * N)).map (fun w =>
            if endPos w = 0 ∧ (Delta : Rat) < ((locTime w b : Rat) - (locTime w 0 : Rat)).abs then (1 : Rat) else 0)) +
          listSum ((allPaths (2 * N)).map (fun w =>
            if endPos w = 0 ∧ ¬(∀ j ∈ bs, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                           (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
            then (1 : Rat) else 0)) := by
        rw [← listSum_add]
        apply listSum_le; intro w _
        by_cases hcond : endPos w = 0 ∧ ¬(∀ j ∈ (b :: bs), (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                            (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        · simp only [hcond, ite_true]
          by_cases hb : (locTime w b : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                        (locTime w 0 : Int) - (locTime w b : Int) ≤ (Delta : Int)
          · have hbs : ¬(∀ j ∈ bs, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                    (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)) := by
              intro hall; apply hcond.2; intro j hj
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hb
              · exact hall j hj'
            simp only [hcond.1, hbs, and_self, ite_true]
            split <;> grind only
          · have hgt : (Delta : Rat) < ((locTime w b : Rat) - (locTime w 0 : Rat)).abs := by
              have hor : (Delta : Int) < (locTime w b : Int) - (locTime w 0 : Int) ∨
                         (Delta : Int) < (locTime w 0 : Int) - (locTime w b : Int) := by omega
              rcases hor with h1 | h2
              · have h1n : Delta + locTime w 0 + 1 ≤ locTime w b := by omega
                have hR := natCast_le h1n
                have hc : ((Delta + locTime w 0 + 1 : Nat) : Rat) = (Delta : Rat) + (locTime w 0 : Rat) + 1 := by grind only
                rw [hc] at hR; simp only [Rat.abs]; split <;> grind only
              · have h2n : Delta + locTime w b + 1 ≤ locTime w 0 := by omega
                have hR := natCast_le h2n
                have hc : ((Delta + locTime w b + 1 : Nat) : Rat) = (Delta : Rat) + (locTime w b : Rat) + 1 := by grind only
                rw [hc] at hR; simp only [Rat.abs]; split <;> grind only
            simp [hgt]; split <;> grind only
        · simp only [hcond, ite_false]
          split <;> split <;> grind only
      have hpow_nn : 0 ≤ 1 / rpow (2 : Rat) (2 * N) := by
        have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * N)
        have := rat_inv_pos this; grind only
      have hmul := rat_mul_le_mul_of_nonneg_left hpow_nn hsub
      have h1 := path_locTime_diff_tail b N Delta hD
      simp only [List.foldr]
      have hcast : (((b.natAbs + 1) + bs.foldr (fun j acc => (j.natAbs + 1) + acc) 0 : Nat) : Rat) =
                   ((b.natAbs : Rat) + 1) + ((bs.foldr (fun j acc => (j.natAbs + 1) + acc) 0 : Nat) : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_add]; rfl
      have hD2_ne : ((Delta * Delta : Nat) : Rat) ≠ 0 := natCast_ne_zero (Nat.mul_pos hD hD)
      rw [hcast]; grind only
  exact hgen K.B

/-- Helper: partition of bridges by locTime w 0 - 1 = ell equals finSum of phi_fps ell N * g ell. -/
private theorem path_sum_by_locTime0 (N : Nat) (g : Nat → Rat) :
    (1 / rpow 2 (2 * N)) *
    listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 then g (locTime w 0 - 1) else 0)) =
    finSum (N + 1) (fun ell => phi_fps ell N * g ell) := by
  have hge1 : ∀ w : List Bool, 1 ≤ locTime w 0 := by
    intro w
    have : ∀ v : List Bool, 0 ∈ visitPos v := by
      intro v; induction v with | nil => simp [visitPos] | cons _ v ih => simp [visitPos, ih]
    have hmem : 0 ∈ (visitPos w).filter (fun y => decide (y = 0)) := List.mem_filter.mpr ⟨this w, by simp⟩
    have hne : (visitPos w).filter (fun y => decide (y = 0)) ≠ [] := by intro h; rw [h] at hmem; cases hmem
    simp only [locTime]; cases hf : (visitPos w).filter (fun y => decide (y = 0)) with
    | nil => exact absurd hf hne | cons _ _ => simp
  have hpart : ∀ (M : Nat) (w : List Bool), locTime w 0 - 1 < M →
      (if endPos w = 0 then g (locTime w 0 - 1) else 0) =
      finSum M (fun ell => (if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0) * g ell) := by
    intro M w hlt
    have h1 := hge1 w
    have hgen : ∀ k : Nat,
        finSum k (fun ell => (if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0) * g ell) =
        if locTime w 0 - 1 < k then (if endPos w = 0 then g (locTime w 0 - 1) else 0) else 0 := by
      intro k; induction k with
      | zero => simp [finSum]
      | succ k ihk =>
        rw [finSum_succ, ihk]
        by_cases hlt' : locTime w 0 - 1 < k
        · have hlt1 : locTime w 0 - 1 < k + 1 := by omega
          have hne : ¬(locTime w 0 = k + 1) := by omega
          simp only [hlt', hlt1, hne, and_false, ite_true, ite_false]; grind only
        · simp only [hlt', ite_false]
          by_cases heq : locTime w 0 - 1 = k
          · have hlt1 : locTime w 0 - 1 < k + 1 := by omega
            have heq1 : locTime w 0 = k + 1 := by omega
            simp only [hlt1, heq1, heq, and_true, ite_true]
            split <;> grind only
          · have hlt1 : ¬(locTime w 0 - 1 < k + 1) := by omega
            have hne : ¬(locTime w 0 = k + 1) := by omega
            simp only [hlt1, hne, and_false, ite_false]; grind only
    rw [hgen M]; simp only [hlt, ite_true]
  have hswap : (1 / rpow 2 (2 * N)) *
      listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 then g (locTime w 0 - 1) else 0)) =
      finSum (2 * N + 2) (fun ell => phi_fps ell N * g ell) := by
    have hcongr : listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 then g (locTime w 0 - 1) else 0)) =
                  listSum ((allPaths (2 * N)).map (fun w => finSum (2 * N + 2) (fun ell =>
                    (if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0) * g ell))) := by
      apply listSum_congr; intro w hw
      have hle := locTime_le_of_mem_allPaths (2 * N) w hw 0
      exact hpart (2 * N + 2) w (by omega)
    rw [hcongr, ← finSum_listSum_swap, ← finSum_mul_left]
    apply finSum_congr; intro ell _
    have hfac : listSum ((allPaths (2 * N)).map (fun w => (if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0) * g ell)) =
                g ell * listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0)) := by
      have h1 : (allPaths (2 * N)).map (fun w => (if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0) * g ell) =
                ((allPaths (2 * N)).map (fun w => if endPos w = 0 ∧ locTime w 0 = ell + 1 then (1 : Rat) else 0)).map (fun x => g ell * x) := by
        rw [List.map_map]; apply List.map_congr_left; intro w _; simp only [Function.comp_apply]; grind only
      rw [h1, listSum_mul_left]
    rw [hfac, ← bridgeCount_eq_phi_fps N ell]
    simp only [bridgeCount]; grind only
  rw [hswap]
  have htrim : ∀ M : Nat, N + 1 ≤ M →
      finSum M (fun ell => phi_fps ell N * g ell) = finSum (N + 1) (fun ell => phi_fps ell N * g ell) := by
    intro M hM; induction hM with
    | refl => rfl
    | @step m hm ih =>
      have hm' : N + 1 ≤ m := hm
      rw [finSum_succ, ih]
      have hphi0 : phi_fps m N = 0 := by
        rw [phi_fps_eq_ballot]; simp only [ballot_phi]
        have h1 : ¬(m = 0) := by omega
        have h2 : N < m := by omega
        simp only [h1, h2, ite_false, ite_true]
      rw [hphi0]; grind only
  exact htrim (2 * N + 2) (by omega)

/-- Helper: partition of bridges with 1 ≤ locTime w j0 ≤ L by k = locTime w j0. -/
private theorem path_sum_by_locTime_j0 (N L : Nat) (j0 : Int) (g : Nat → Rat) :
    (1 / rpow 2 (2 * N)) *
    listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ L then g (locTime w j0) else 0)) =
    finSum (L + 1) (fun k => if 1 ≤ k then phi_fps (2 * j0.natAbs + k - 1) (N + j0.natAbs) * g k else 0) := by
  have hpart : ∀ (w : List Bool),
      (if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ L then g (locTime w j0) else 0) =
      finSum (L + 1) (fun k => if 1 ≤ k then (if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0) * g k else 0) := by
    intro w
    have hgen : ∀ M : Nat,
        finSum M (fun k => if 1 ≤ k then (if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0) * g k else 0) =
        if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 < M then g (locTime w j0) else 0 := by
      intro M; induction M with
      | zero => simp [finSum]
      | succ M ihM =>
        rw [finSum_succ, ihM]
        by_cases h1 : endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 < M
        · have h2 : endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 < M + 1 := ⟨h1.1, h1.2.1, by omega⟩
          have hne : ¬(locTime w j0 = M) := by omega
          simp only [h1, h2, ite_true, hne, and_false, ite_false]
          split <;> grind only
        · simp only [h1, ite_false]
          by_cases h2 : endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 = M
          · have h3 : endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 < M + 1 := ⟨h2.1, h2.2.1, by omega⟩
            have hM1 : 1 ≤ M := by omega
            simp only [h3, hM1, h2.1, h2.2.2, and_self, ite_true]; grind only
          · have h3 : ¬(endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 < M + 1) := by
              intro hc; apply h2; refine ⟨hc.1, hc.2.1, ?_⟩
              by_cases hlt : locTime w j0 < M
              · exact absurd ⟨hc.1, hc.2.1, hlt⟩ h1
              · omega
            simp only [h3, ite_false]
            by_cases hM1 : 1 ≤ M
            · have hne : ¬(endPos w = 0 ∧ locTime w j0 = M) := by
                intro hc; apply h2; exact ⟨hc.1, by omega, hc.2⟩
              simp only [hM1, hne, ite_true, ite_false]; grind only
            · simp only [hM1, ite_false]; grind only
    rw [hgen (L + 1)]
    have hiff : (locTime w j0 ≤ L) ↔ (locTime w j0 < L + 1) := by omega
    simp only [hiff]
  have hcongr : listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ L then g (locTime w j0) else 0)) =
      listSum ((allPaths (2 * N)).map (fun w =>
        finSum (L + 1) (fun k => if 1 ≤ k then (if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0) * g k else 0))) := by
    apply listSum_congr; intro w _; exact hpart w
  rw [hcongr, ← finSum_listSum_swap, ← finSum_mul_left]
  apply finSum_congr; intro k _
  by_cases hk1 : 1 ≤ k
  · simp only [hk1, ite_true]
    have hfac : listSum ((allPaths (2 * N)).map (fun w => (if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0) * g k)) =
                g k * listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0)) := by
      have h1 : (allPaths (2 * N)).map (fun w => (if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0) * g k) =
                ((allPaths (2 * N)).map (fun w => if endPos w = 0 ∧ locTime w j0 = k then (1 : Rat) else 0)).map (fun x => g k * x) := by
        rw [List.map_map]; apply List.map_congr_left; intro w _; simp only [Function.comp_apply]; grind only
      rw [h1, listSum_mul_left]
    rw [hfac, ← walkCount_bridge_eq_phi_fps N j0 k hk1]
    simp only [walkCount]; grind only
  · simp only [hk1, ite_false]
    have hz := listSum_eq_zero (allPaths (2 * N)) (fun _ => (0 : Rat)) (fun _ _ => rfl)
    rw [hz]; grind only

private def frozenInnerE (K : KComb) (N : Nat) (w : List Bool) : Rat :=
  finSum (N + 1) (fun m => geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m)

private theorem frozen_TN_lower_bound (K : KComb) (N L_lo L_hi Delta : Nat) (j0 : Int)
    (r_lo eta C_fac : Rat)
    (hN_pos : 1 ≤ N) (hLlo_leN : L_lo ≤ N)
    (hrlo_pos : 0 < r_lo) (heta_pos : 0 < eta) (hrlo_le_Cfac : r_lo ≤ C_fac)
    (hinner_bounds : ∀ w : List Bool, 0 ≤ frozenInnerE K N w ∧ frozenInnerE K N w ≤ 1)
    (hgood_lo : ∀ w ∈ allPaths (2 * N),
      L_lo ≤ locTime w 0 - 1 → locTime w 0 - 1 ≤ L_hi →
      (∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                  (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)) →
      r_lo * u_ssrw (locTime w 0 - 1) ≤ frozenInnerE K N w)
    (hsmall0 : C_fac * finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0) ≤ (eta / 8) * b_ref N)
    (hlarge0 : C_fac * finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) ≤ (eta / 8) * b_ref N)
    (hbad_plus_zero : (r_lo + 1) * (walkCount (2 * N) 0 j0 0 +
      (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0))) ≤ (eta / 8) * b_ref N) :
    (r_lo - eta) * b_ref N ≤
      (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 then frozenInnerE K N w else 0)) := by
  have hpow_nn : 0 ≤ 1 / rpow (2 : Rat) (2 * N) := by
    have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * N)
    have := rat_inv_pos this; grind only
  have hpt : ∀ w ∈ allPaths (2 * N),
      (if endPos w = 0 then r_lo * u_ssrw (locTime w 0 - 1) else 0) ≤
      (if endPos w = 0 then frozenInnerE K N w else 0) +
      (if endPos w = 0 then (if locTime w 0 - 1 ≤ L_lo then r_lo * u_ssrw (locTime w 0 - 1) else 0) else 0) +
      (if endPos w = 0 then (if L_hi < locTime w 0 - 1 then r_lo * u_ssrw (locTime w 0 - 1) else 0) else 0) +
      r_lo * (if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                             (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
              then (1 : Rat) else 0) := by
    intro w hw
    by_cases h0 : endPos w = 0
    · simp only [h0, ite_true, true_and]
      have ⟨hE_nn, _⟩ := hinner_bounds w
      have hu_nn : 0 ≤ u_ssrw (locTime w 0 - 1) := by have := u_ssrw_pos (locTime w 0 - 1); grind only
      have hru_nn : 0 ≤ r_lo * u_ssrw (locTime w 0 - 1) := rat_mul_nonneg (show 0 ≤ r_lo by grind only) hu_nn
      have hru_le : r_lo * u_ssrw (locTime w 0 - 1) ≤ r_lo := by
        have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ r_lo by grind only) (u_ssrw_le_one (locTime w 0 - 1)); grind only
      have hnn_hi : 0 ≤ (if L_hi < locTime w 0 - 1 then r_lo * u_ssrw (locTime w 0 - 1) else 0) := by
        split; exact hru_nn; exact Rat.le_refl
      have hnn_bd : 0 ≤ r_lo * (if ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                                then (1 : Rat) else 0) := by
        split; grind only; grind only
      by_cases h1 : locTime w 0 - 1 ≤ L_lo
      · simp only [h1, ite_true]; grind only
      · simp only [h1, ite_false]
        by_cases h2 : L_hi < locTime w 0 - 1
        · simp only [h2, ite_true]; grind only
        · simp only [h2, ite_false]
          by_cases h3 : ∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                   (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)
          · have := hgood_lo w hw (by omega) (by omega) h3; grind only
          · have hbd1 : (if ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                         (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                         then (1 : Rat) else 0) = 1 := by simp [h3]
            rw [hbd1]; grind only
    · simp only [h0, ite_false, false_and]; grind only
  have hsum := listSum_le (allPaths (2 * N)) _ _ hpt
  rw [listSum_add, listSum_add, listSum_add] at hsum
  have hmul := rat_mul_le_mul_of_nonneg_left hpow_nn hsum
  have hLHS : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 then r_lo * u_ssrw (locTime w 0 - 1) else 0)) =
              r_lo * b_ref N := by
    rw [path_sum_by_locTime0 N (fun ell => r_lo * u_ssrw ell), ← sum_phi_u_eq_b N]
    simp only [S_phi_u]; rw [← finSum_mul_left]
    apply finSum_congr; intro ell _; grind only
  have hS0 : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 then (if locTime w 0 - 1 ≤ L_lo then r_lo * u_ssrw (locTime w 0 - 1) else 0) else 0)) ≤
      (eta / 8) * b_ref N := by
    rw [path_sum_by_locTime0 N (fun ell => if ell ≤ L_lo then r_lo * u_ssrw ell else 0)]
    have heq : finSum (N + 1) (fun ell => phi_fps ell N * (if ell ≤ L_lo then r_lo * u_ssrw ell else 0)) =
               r_lo * finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0) := by
      have htrim : ∀ M : Nat, L_lo + 1 ≤ M →
          finSum M (fun ell => phi_fps ell N * (if ell ≤ L_lo then r_lo * u_ssrw ell else 0)) =
          finSum (L_lo + 1) (fun ell => phi_fps ell N * (if ell ≤ L_lo then r_lo * u_ssrw ell else 0)) := by
        intro M hM; induction hM with
        | refl => rfl
        | @step m hm ih =>
          have hnot : ¬(m ≤ L_lo) := Nat.not_le_of_gt hm
          rw [finSum_succ, ih]; simp only [hnot, ite_false]; grind only
      rw [htrim (N + 1) (by omega), ← finSum_mul_left]
      apply finSum_congr; intro ell hell
      have hle : ell ≤ L_lo := by omega
      by_cases he1 : 1 ≤ ell
      · simp only [hle, he1, ite_true]; grind only
      · have he0 : ell = 0 := by omega
        subst he0
        have hphi0 : phi_fps 0 N = 0 := by simp only [phi_fps, fpsPow, fpsOne, show N ≠ 0 by omega, ite_false]
        simp only [hle, he1, hphi0, ite_true, ite_false]; grind only
    rw [heq]
    have hnn : 0 ≤ finSum (L_lo + 1) (fun ell => if 1 ≤ ell then phi_fps ell N * u_ssrw ell else 0) :=
      finSum_nonneg (fun ell _ => by split; exact rat_mul_nonneg (phi_fps_nonneg _ _) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl)
    have hle_fac := rat_mul_le_mul_of_nonneg_right hnn hrlo_le_Cfac
    exact Rat.le_trans hle_fac hsmall0
  have hL0 : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 then (if L_hi < locTime w 0 - 1 then r_lo * u_ssrw (locTime w 0 - 1) else 0) else 0)) ≤
      (eta / 8) * b_ref N := by
    rw [path_sum_by_locTime0 N (fun ell => if L_hi < ell then r_lo * u_ssrw ell else 0)]
    have heq : finSum (N + 1) (fun ell => phi_fps ell N * (if L_hi < ell then r_lo * u_ssrw ell else 0)) =
               r_lo * finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro ell _; split <;> grind only
    rw [heq]
    have hnn : 0 ≤ finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) :=
      finSum_nonneg (fun ell _ => by split; exact rat_mul_nonneg (phi_fps_nonneg _ _) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl)
    have hle_fac := rat_mul_le_mul_of_nonneg_right hnn hrlo_le_Cfac
    exact Rat.le_trans hle_fac hlarge0
  have hBD : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
      r_lo * (if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                             (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
              then (1 : Rat) else 0))) ≤ (eta / 8) * b_ref N := by
    have h1 : (allPaths (2 * N)).map (fun w => r_lo * (if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)) then (1 : Rat) else 0)) =
              ((allPaths (2 * N)).map (fun w => if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)) then (1 : Rat) else 0)).map (fun x => r_lo * x) := by
      rw [List.map_map]; rfl
    rw [h1, listSum_mul_left]
    have h0_nn : 0 ≤ walkCount (2 * N) 0 j0 0 := by
      simp only [walkCount]
      have h0' : listSum ((allPaths (2 * N)).map (fun _ => (0 : Rat))) = 0 := listSum_eq_zero _ _ (fun _ _ => rfl)
      have hle' := listSum_le (allPaths (2 * N)) (fun _ => (0 : Rat))
        (fun w => if endPos w = 0 ∧ locTime w j0 = 0 then (1 : Rat) else 0) (fun w _ => by split <;> grind only)
      rw [h0'] at hle'; exact rat_mul_nonneg hpow_nn hle'
    have hbd_nn : 0 ≤ (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) := by
      have h0' : listSum ((allPaths (2 * N)).map (fun _ => (0 : Rat))) = 0 := listSum_eq_zero _ _ (fun _ _ => rfl)
      have hle' := listSum_le (allPaths (2 * N)) (fun _ => (0 : Rat))
        (fun w => if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                 (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                  then (1 : Rat) else 0) (fun w _ => by split <;> grind only)
      rw [h0'] at hle'; exact rat_mul_nonneg hpow_nn hle'
    have hle_sum := rat_mul_le_mul_of_nonneg_left (show 0 ≤ r_lo by grind only) (show (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) ≤ walkCount (2 * N) 0 j0 0 + (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) by grind only)
    have hle_r1 := rat_mul_le_mul_of_nonneg_right (show 0 ≤ walkCount (2 * N) 0 j0 0 + (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) by grind only) (show r_lo ≤ r_lo + 1 by grind only)
    grind only
  have hb_nn : 0 ≤ b_ref N := Rat.le_of_lt (b_ref_pos N)
  have h38 : 3 * ((eta / 8) * b_ref N) ≤ eta * b_ref N := by
    have := rat_mul_le_mul_of_nonneg_right hb_nn (show 3 * (eta / 8) ≤ eta by grind only); grind only
  have hdist : ∀ a b1 b2 b3 b4 : Rat, a * (b1 + b2 + b3 + b4) = a * b1 + a * b2 + a * b3 + a * b4 := by
    intro a b1 b2 b3 b4; grind only
  rw [hLHS, hdist] at hmul
  have hcomb : ∀ x y1 y2 y3 y4 r e : Rat, r ≤ x + y1 + y2 + y3 → y1 ≤ e → y2 ≤ e → y3 ≤ e → 3 * e ≤ y4 → r - y4 ≤ x := by
    intro x y1 y2 y3 y4 r e h1 h2 h3 h4 h5; grind only
  have hgoal := hcomb _ _ _ _ (eta * b_ref N) (r_lo * b_ref N) ((eta / 8) * b_ref N) hmul hS0 hL0 hBD h38
  have hlhs : r_lo * b_ref N - eta * b_ref N = (r_lo - eta) * b_ref N := by grind only
  rw [hlhs] at hgoal; exact hgoal

private theorem frozen_TN_upper_bound (K : KComb) (N L_lo L_hi Delta : Nat) (j0 : Int)
    (r_lo r_hi eta C_j0 C_fac : Rat)
    (hj0 : j0 ∈ K.B) (hDelta_le_half_Llo : 2 * Delta ≤ L_lo)
    (hrlo_pos : 0 < r_lo) (hrhi_pos : 0 < r_hi) (heta_pos : 0 < eta) (hCj0_pos : 0 < C_j0)
    (hCj0_le_Cfac : C_j0 ≤ C_fac) (h4Cj0_le_Cfac : 4 * C_j0 ≤ C_fac)
    (hinner_bounds : ∀ w : List Bool, 0 ≤ frozenInnerE K N w ∧ frozenInnerE K N w ≤ 1)
    (hge1_loc0 : ∀ w : List Bool, 1 ≤ locTime w 0)
    (hinner_j0 : ∀ w ∈ allPaths (2 * N), 1 ≤ locTime w j0 → frozenInnerE K N w ≤ C_j0 * u_ssrw (locTime w j0))
    (hgood_hi : ∀ w ∈ allPaths (2 * N),
      L_lo ≤ locTime w 0 - 1 → locTime w 0 - 1 ≤ L_hi →
      (∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                  (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)) →
      frozenInnerE K N w ≤ r_hi * u_ssrw (locTime w 0 - 1))
    (hsmall_j0 : C_fac * finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * j0.natAbs + k - 1) (N + j0.natAbs) * u_ssrw k else 0) ≤ (eta / 8) * b_ref N)
    (hlarge0 : C_fac * finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) ≤ (eta / 8) * b_ref N)
    (hbad_plus_zero : (r_lo + 1) * (walkCount (2 * N) 0 j0 0 +
      (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0))) ≤ (eta / 8) * b_ref N) :
    (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 then frozenInnerE K N w else 0)) ≤ (r_hi + eta) * b_ref N := by
  have hpow_nn : 0 ≤ 1 / rpow (2 : Rat) (2 * N) := by
    have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * N)
    have := rat_inv_pos this; grind only
  have hpt : ∀ w ∈ allPaths (2 * N),
      (if endPos w = 0 then frozenInnerE K N w else 0) ≤
      (if endPos w = 0 then r_hi * u_ssrw (locTime w 0 - 1) else 0) +
      (if endPos w = 0 ∧ locTime w j0 = 0 then (1 : Rat) else 0) +
      (if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ 2 * L_lo then C_j0 * u_ssrw (locTime w j0) else 0) +
      (if endPos w = 0 then (if L_hi < locTime w 0 - 1 then (4 * C_j0) * u_ssrw (locTime w 0 - 1) else 0) else 0) +
      (if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                      (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
       then (1 : Rat) else 0) := by
    intro w hw
    have hnn1 : 0 ≤ (if endPos w = 0 then r_hi * u_ssrw (locTime w 0 - 1) else 0) := by
      split; exact rat_mul_nonneg (Rat.le_of_lt hrhi_pos) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl
    have hnn2 : 0 ≤ (if endPos w = 0 ∧ locTime w j0 = 0 then (1 : Rat) else 0) := by split <;> grind only
    have hnn3 : 0 ≤ (if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ 2 * L_lo then C_j0 * u_ssrw (locTime w j0) else 0) := by
      split; exact rat_mul_nonneg (Rat.le_of_lt hCj0_pos) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl
    have hnn4 : 0 ≤ (if endPos w = 0 then (if L_hi < locTime w 0 - 1 then (4 * C_j0) * u_ssrw (locTime w 0 - 1) else 0) else 0) := by
      split; split; exact rat_mul_nonneg (by grind only) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl; exact Rat.le_refl
    have hnn5 : 0 ≤ (if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                    (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                     then (1 : Rat) else 0) := by split <;> grind only
    by_cases h0 : endPos w = 0
    · have ⟨_, hE_le1⟩ := hinner_bounds w
      by_cases hdiff_ok : ∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                     (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)
      · by_cases hlo : locTime w 0 - 1 < L_lo
        · have h1 := hge1_loc0 w
          have ⟨hd1, _⟩ := hdiff_ok j0 hj0
          have hj0_le : locTime w j0 ≤ 2 * L_lo := by omega
          by_cases hj0z : locTime w j0 = 0
          · have h2 : (if endPos w = 0 ∧ locTime w j0 = 0 then (1 : Rat) else 0) = 1 := by simp [h0, hj0z]
            simp only [h0, ite_true]; grind only
          · have hj0_ge1 : 1 ≤ locTime w j0 := by omega
            have h3 : (if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ 2 * L_lo then C_j0 * u_ssrw (locTime w j0) else 0) =
                      C_j0 * u_ssrw (locTime w j0) := by simp [h0, hj0_ge1, hj0_le]
            have hle := hinner_j0 w hw hj0_ge1
            simp only [h0, ite_true]; grind only
        · by_cases hhi : L_hi < locTime w 0 - 1
          · have h1 := hge1_loc0 w
            have ⟨_, hd2⟩ := hdiff_ok j0 hj0
            have hj0_ge_half : locTime w 0 - 1 ≤ 2 * locTime w j0 := by omega
            have hj0_ge1 : 1 ≤ locTime w j0 := by omega
            have hle1 := hinner_j0 w hw hj0_ge1
            have hrat := u_ssrw_ratio_of_le (locTime w j0) (locTime w 0 - 1) 2 hj0_ge1 (by omega) (by omega) (by omega)
            have hle2 : C_j0 * u_ssrw (locTime w j0) ≤ (4 * C_j0) * u_ssrw (locTime w 0 - 1) := by
              have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ C_j0 by grind only) hrat
              have hc : ((2 * 2 : Nat) : Rat) = 4 := by grind only
              rw [hc] at this; grind only
            have h4 : (if endPos w = 0 then (if L_hi < locTime w 0 - 1 then (4 * C_j0) * u_ssrw (locTime w 0 - 1) else 0) else 0) =
                      (4 * C_j0) * u_ssrw (locTime w 0 - 1) := by simp [h0, hhi]
            simp only [h0, ite_true]; grind only
          · have hle := hgood_hi w hw (by omega) (by omega) hdiff_ok
            have h1 : (if endPos w = 0 then r_hi * u_ssrw (locTime w 0 - 1) else 0) = r_hi * u_ssrw (locTime w 0 - 1) := by simp [h0]
            simp only [h0, ite_true]; grind only
      · have h5 : (if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                   (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                   then (1 : Rat) else 0) = 1 := by simp [h0, hdiff_ok]
        simp only [h0, ite_true]; grind only
    · simp only [h0, ite_false]; grind only
  have hsum := listSum_le (allPaths (2 * N)) _ _ hpt
  rw [listSum_add, listSum_add, listSum_add, listSum_add] at hsum
  have hmul := rat_mul_le_mul_of_nonneg_left hpow_nn hsum
  have hT1 : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 then r_hi * u_ssrw (locTime w 0 - 1) else 0)) =
             r_hi * b_ref N := by
    rw [path_sum_by_locTime0 N (fun ell => r_hi * u_ssrw ell), ← sum_phi_u_eq_b N]
    simp only [S_phi_u]; rw [← finSum_mul_left]; apply finSum_congr; intro ell _; grind only
  have hT25 : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 ∧ locTime w j0 = 0 then (1 : Rat) else 0)) +
              (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
                if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                then (1 : Rat) else 0)) ≤ (eta / 8) * b_ref N := by
    have h0_nn : 0 ≤ walkCount (2 * N) 0 j0 0 := by
      simp only [walkCount]
      have h0' : listSum ((allPaths (2 * N)).map (fun _ => (0 : Rat))) = 0 := listSum_eq_zero _ _ (fun _ _ => rfl)
      have hle' := listSum_le (allPaths (2 * N)) (fun _ => (0 : Rat))
        (fun w => if endPos w = 0 ∧ locTime w j0 = 0 then (1 : Rat) else 0) (fun w _ => by split <;> grind only)
      rw [h0'] at hle'; exact rat_mul_nonneg hpow_nn hle'
    have hbd_nn : 0 ≤ (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) := by
      have h0' : listSum ((allPaths (2 * N)).map (fun _ => (0 : Rat))) = 0 := listSum_eq_zero _ _ (fun _ _ => rfl)
      have hle' := listSum_le (allPaths (2 * N)) (fun _ => (0 : Rat))
        (fun w => if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                                 (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
                  then (1 : Rat) else 0) (fun w _ => by split <;> grind only)
      rw [h0'] at hle'; exact rat_mul_nonneg hpow_nn hle'
    have h1_le := rat_mul_le_mul_of_nonneg_right (show 0 ≤ walkCount (2 * N) 0 j0 0 + (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) by grind only) (show 1 ≤ r_lo + 1 by grind only)
    change walkCount (2 * N) 0 j0 0 + _ ≤ _
    grind only
  have hT3 : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 ∧ 1 ≤ locTime w j0 ∧ locTime w j0 ≤ 2 * L_lo then C_j0 * u_ssrw (locTime w j0) else 0)) ≤
      (eta / 8) * b_ref N := by
    rw [path_sum_by_locTime_j0 N (2 * L_lo) j0 (fun k => C_j0 * u_ssrw k)]
    have heq : finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * j0.natAbs + k - 1) (N + j0.natAbs) * (C_j0 * u_ssrw k) else 0) =
               C_j0 * finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * j0.natAbs + k - 1) (N + j0.natAbs) * u_ssrw k else 0) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro k _; split <;> grind only
    rw [heq]
    have hnn : 0 ≤ finSum (2 * L_lo + 1) (fun k => if 1 ≤ k then phi_fps (2 * j0.natAbs + k - 1) (N + j0.natAbs) * u_ssrw k else 0) :=
      finSum_nonneg (fun k _ => by split; exact rat_mul_nonneg (phi_fps_nonneg _ _) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl)
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hnn hCj0_le_Cfac) hsmall_j0
  have hT4 : (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
      if endPos w = 0 then (if L_hi < locTime w 0 - 1 then (4 * C_j0) * u_ssrw (locTime w 0 - 1) else 0) else 0)) ≤
      (eta / 8) * b_ref N := by
    rw [path_sum_by_locTime0 N (fun ell => if L_hi < ell then (4 * C_j0) * u_ssrw ell else 0)]
    have heq : finSum (N + 1) (fun ell => phi_fps ell N * (if L_hi < ell then (4 * C_j0) * u_ssrw ell else 0)) =
               (4 * C_j0) * finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) := by
      rw [← finSum_mul_left]; apply finSum_congr; intro ell _; split <;> grind only
    rw [heq]
    have hnn : 0 ≤ finSum (N + 1) (fun ell => if L_hi < ell then phi_fps ell N * u_ssrw ell else 0) :=
      finSum_nonneg (fun ell _ => by split; exact rat_mul_nonneg (phi_fps_nonneg _ _) (Rat.le_of_lt (u_ssrw_pos _)); exact Rat.le_refl)
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hnn h4Cj0_le_Cfac) hlarge0
  have hb_nn : 0 ≤ b_ref N := Rat.le_of_lt (b_ref_pos N)
  have h38 : 3 * ((eta / 8) * b_ref N) ≤ eta * b_ref N := by
    have := rat_mul_le_mul_of_nonneg_right hb_nn (show 3 * (eta / 8) ≤ eta by grind only); grind only
  have hdist : ∀ a b1 b2 b3 b4 b5 : Rat, a * (b1 + b2 + b3 + b4 + b5) = a * b1 + (a * b2 + a * b5) + a * b3 + a * b4 := by
    intro a b1 b2 b3 b4 b5; grind only
  rw [hdist, hT1] at hmul
  have hcomb : ∀ x y1 y2 y3 y4 r e : Rat, x ≤ r + y1 + y2 + y3 → y1 ≤ e → y2 ≤ e → y3 ≤ e → 3 * e ≤ y4 → x ≤ r + y4 := by
    intro x y1 y2 y3 y4 r e h1 h2 h3 h4 h5; grind only
  have hgoal := hcomb _ _ _ _ (eta * b_ref N) (r_hi * b_ref N) ((eta / 8) * b_ref N) hmul hT25 hT3 hT4 h38
  have hrhs : r_hi * b_ref N + eta * b_ref N = (r_hi + eta) * b_ref N := by grind only
  rw [hrhs] at hgoal; exact hgoal

private theorem sq_sandwich_eps (q r_lo r_hi eta c eps : Rat)
    (hrlo_pos : 0 < r_lo) (hrhi_pos : 0 < r_hi) (hr_lt : r_lo < r_hi)
    (hlo_sq : r_lo * r_lo < c) (hhi_sq : c < r_hi * r_hi) (hdiff_sq : r_hi * r_hi - r_lo * r_lo < eps / 4)
    (heta_pos : 0 < eta) (heta_le8 : eta ≤ 1 / 8) (heta_le_rlo : eta ≤ r_lo / 2)
    (heta_le_raw : eta ≤ eps / (8 * (2 * r_hi + 2))) (heps : 0 < eps)
    (hQ_lo : r_lo - eta ≤ q) (hQ_hi : q ≤ r_hi + eta) :
    (q * q - c).abs < eps := by
  have hQ_lo_nn : 0 ≤ r_lo - eta := by grind only
  have hQ_sq_lo : (r_lo - eta) * (r_lo - eta) ≤ q * q :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_left hQ_lo_nn hQ_lo)
      (rat_mul_le_mul_of_nonneg_right (Rat.le_trans hQ_lo_nn hQ_lo) hQ_lo)
  have hQ_sq_hi : q * q ≤ (r_hi + eta) * (r_hi + eta) :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_left (Rat.le_trans hQ_lo_nn hQ_lo) hQ_hi)
      (rat_mul_le_mul_of_nonneg_right (show 0 ≤ r_hi + eta by grind only) hQ_hi)
  have heta_mul : eta * (2 * r_hi + 2) < eps / 4 := by
    have h1 := rat_mul_le_mul_of_nonneg_right (show 0 ≤ 2 * r_hi + 2 by grind only) heta_le_raw
    have hne : 2 * r_hi + 2 ≠ 0 := by grind only
    have h2 : eps / (8 * (2 * r_hi + 2)) * (2 * r_hi + 2) = eps / 8 := by grind only
    rw [h2] at h1; grind only
  have heta2_le : eta * eta ≤ eta := by
    have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ eta by grind only) (show eta ≤ 1 by grind only)
    grind only
  have hhi_gap : (r_hi + eta) * (r_hi + eta) < c + eps := by
    have h1 : (r_hi + eta) * (r_hi + eta) ≤ r_hi * r_hi + eta * (2 * r_hi + 1) := by grind only
    grind only
  have hlo_gap : c - eps < (r_lo - eta) * (r_lo - eta) := by
    have heta2_nn : 0 ≤ eta * eta := rat_mul_nonneg (show 0 ≤ eta by grind only) (show 0 ≤ eta by grind only)
    have h1 : r_lo * r_lo - 2 * eta * r_lo ≤ (r_lo - eta) * (r_lo - eta) := by grind only
    have h2 : 2 * eta * r_lo ≤ eta * (2 * r_hi + 2) := by
      have := rat_mul_le_mul_of_nonneg_left (show 0 ≤ eta by grind only) (show 2 * r_lo ≤ 2 * r_hi + 2 by grind only)
      grind only
    grind only
  simp only [Rat.abs]; split <;> grind only

/-- Frozen-sum asymptotic theorem: for every K : KComb and every eps > 0,
    for all sufficiently large N,
    |(T_N / b_ref N)^2 - 1 / (2 * A_K K)| < eps,
    where T_N = sum_{m=0}^N P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m. -/
theorem frozen_sum_asymptotic (K : KComb) (eps : Rat) (heps : 0 < eps) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      let T_N := finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m)
      ((T_N / b_ref N) * (T_N / b_ref N) - 1 / (2 * A_K K)).abs < eps := by
  have hAK_pos : 0 < A_K K := A_K_pos K
  have hc_pos : 0 < 1 / (2 * A_K K) := rat_div_pos (by grind only) (by grind only)
  obtain ⟨r_lo, r_hi, hrlo_pos, hr_lt, hlo_sq, hhi_sq, hdiff_sq⟩ :=
    exists_rat_sq_sandwich (1 / (2 * A_K K)) (eps / 4) hc_pos (by grind only)
  have hrhi_pos : 0 < r_hi := by grind only
  let eta_raw : Rat := eps / (8 * (2 * r_hi + 2))
  let eta_cap : Rat := if r_lo / 2 ≤ 1 / 8 then r_lo / 2 else 1 / 8
  let eta : Rat := if eta_raw ≤ eta_cap then eta_raw else eta_cap
  have heta_pos : 0 < eta := by
    have hraw_pos : 0 < eta_raw := rat_div_pos heps (by grind only)
    have hcap_pos : 0 < eta_cap := by simp only [eta_cap]; split <;> grind only
    simp only [eta]; split <;> grind only
  have heta_le8 : eta ≤ 1 / 8 := by
    have hcap_le8 : eta_cap ≤ 1 / 8 := by simp only [eta_cap]; split <;> grind only
    simp only [eta]; split <;> grind only
  have heta_le_rlo : eta ≤ r_lo / 2 := by
    have hcap_le : eta_cap ≤ r_lo / 2 := by simp only [eta_cap]; split <;> grind only
    simp only [eta]; split <;> grind only
  have heta_le_raw : eta ≤ eta_raw := by simp only [eta]; split <;> grind only
  -- Pick a comb site j0 ∈ K.B:
  have hj0_ex : ∃ j0 : Int, j0 ∈ K.B := by
    cases hB : K.B with
    | nil => exact absurd hB K.hB_nonempty
    | cons j0 _ => exact ⟨j0, List.mem_cons_self ..⟩
  obtain ⟨j0, hj0⟩ := hj0_ex
  let d : Nat := j0.natAbs
  obtain ⟨K_del, C_N, L_min, hKdel4, hCN1, hLmin4, hgood_win⟩ :=
    frozen_window_good_bounds K r_lo r_hi hrlo_pos hrhi_pos hlo_sq hhi_sq
  obtain ⟨C_j0, hCj0_pos, hinner_j0⟩ := frozen_inner_upper_at_j0 K j0 hj0
  let C_fac : Rat := 5 * C_j0 + r_lo + r_hi + 1
  have hCfac_pos : 0 < C_fac := by simp only [C_fac]; grind only
  obtain ⟨K_lo, N1, hKlo2, hN1_pos, hsmall_b⟩ := frozen_small_tail_b_bound C_fac (eta / 8) d hCfac_pos (by grind only)
  obtain ⟨K_hi, N2, hKhi2, hN2_pos, hlarge_b⟩ := frozen_large_tail_b_bound C_fac (eta / 8) hCfac_pos (by grind only)
  let sum_abs_B : Nat := K.B.foldr (fun j acc => (j.natAbs + 1) + acc) 0
  let C_err : Rat := (r_lo + 1) * (((2 * d * d : Nat) : Rat) +
                     12 * (sum_abs_B : Rat) * ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat))
  have hCerr_nn : 0 ≤ C_err := by
    have h1 : (0 : Rat) ≤ ((2 * d * d : Nat) : Rat) := natCast_le (Nat.zero_le _)
    have h2 : (0 : Rat) ≤ 12 * (sum_abs_B : Rat) * ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) :=
      rat_mul_nonneg (rat_mul_nonneg (by grind only) (natCast_le (Nat.zero_le _))) (natCast_le (Nat.zero_le _))
    exact rat_mul_nonneg (by grind only) (by grind only)
  obtain ⟨N3, hN3_pos, hinvN_b⟩ := frozen_inv_N_b_bound C_err (eta / 8) hCerr_nn (by grind only)
  -- Choose N0 large enough for all scale inequalities:
  let S_min : Nat := 4 * K_lo * K_del * (L_min + 4) + 4 * C_N * K_hi + 16
  let N0 : Nat := N1 + N2 + N3 + S_min * S_min + 16
  refine ⟨N0, fun N hN => ?_⟩
  intro T_N
  have hN1_le : N1 ≤ N := by simp only [N0] at hN; omega
  have hN2_le : N2 ≤ N := by simp only [N0] at hN; omega
  have hN3_le : N3 ≤ N := by simp only [N0] at hN; omega
  have hN_pos : 1 ≤ N := by simp only [N0] at hN; omega
  obtain ⟨s, hs_pos, hs2_le, hs2_hi⟩ := exists_isqrt N hN_pos
  have hs_ge_Smin : S_min ≤ s := by
    apply Classical.byContradiction; intro hlt
    have h1 : s + 1 ≤ S_min := by omega
    have h2 := Nat.mul_le_mul h1 h1
    simp only [N0] at hN; omega
  let L_lo : Nat := s / K_lo
  let L_hi : Nat := K_hi * s
  let Delta : Nat := L_lo / (2 * K_del)
  have hLlo_ge : L_min ≤ L_lo := by
    have h1 : (L_min + 4) * K_lo ≤ s := by
      have ha : 1 ≤ 4 * K_del := by omega
      have hb : (L_min + 4) * K_lo ≤ (4 * K_del) * ((L_min + 4) * K_lo) := Nat.le_mul_of_pos_left _ ha
      have hc : (4 * K_del) * ((L_min + 4) * K_lo) = 4 * K_lo * K_del * (L_min + 4) := by grind only
      simp only [S_min] at hs_ge_Smin; omega
    have h2 : L_min + 4 ≤ s / K_lo := Nat.le_div_iff_mul_le (by omega : 0 < K_lo) |>.mpr h1
    simp only [L_lo]; omega
  have hDelta_ge1 : 1 ≤ Delta := by
    have h1 : 2 * K_del ≤ L_lo := by
      have ha : 2 * K_del * K_lo ≤ s := by
        have hb : 2 * K_del * K_lo ≤ 4 * K_lo * K_del * (L_min + 4) := by
          have : 2 * K_del * K_lo = 2 * (K_lo * K_del) := by grind only
          have : 4 * K_lo * K_del * (L_min + 4) = 4 * (L_min + 4) * (K_lo * K_del) := by grind only
          have := Nat.mul_le_mul_right (K_lo * K_del) (show 2 ≤ 4 * (L_min + 4) by omega)
          omega
        simp only [S_min] at hs_ge_Smin; omega
      exact Nat.le_div_iff_mul_le (by omega : 0 < K_lo) |>.mpr ha
    exact Nat.div_pos h1 (by omega)
  have hDelta_le_half_Llo : 2 * Delta ≤ L_lo := by
    have h1 : Delta * (2 * K_del) ≤ L_lo := Nat.div_mul_le_self L_lo (2 * K_del)
    have h2 : Delta * 2 ≤ Delta * (2 * K_del) := Nat.mul_le_mul_left Delta (by omega)
    omega
  have hCN_Lhi : C_N * (L_hi + 1) ≤ N := by
    have h1 : C_N * (L_hi + 1) ≤ (2 * C_N * K_hi) * s := by
      have ha : L_hi + 1 ≤ 2 * K_hi * s := by
        have h1' : 1 ≤ K_hi * s := Nat.mul_pos (by omega) hs_pos
        have h2' : 2 * K_hi * s = 2 * (K_hi * s) := Nat.mul_assoc 2 K_hi s
        simp only [L_hi]; omega
      have hb := Nat.mul_le_mul_left C_N ha
      have hc : C_N * (2 * K_hi * s) = (2 * C_N * K_hi) * s := by grind only
      rw [hc] at hb; exact hb
    have h2 : (2 * C_N * K_hi) * s ≤ s * s := by
      have h2a : 2 * (2 * C_N * K_hi) = 4 * C_N * K_hi := by grind only
      have : 2 * C_N * K_hi ≤ s := by simp only [S_min] at hs_ge_Smin; omega
      exact Nat.mul_le_mul_right s this
    omega
  have hLlo_le_Lhi : L_lo ≤ L_hi := by
    have h1 : L_lo ≤ s := Nat.div_le_self s K_lo
    have h2 : s ≤ K_hi * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  -- Get all 3 tail bounds from our standalone helpers:
  have ⟨hLlo_leN, _, hsmall0, hsmall_j0⟩ := hsmall_b N s hN1_le hs2_le hs2_hi
  have ⟨_, hLhi_leN, hlarge0⟩ := hlarge_b N s hN2_le hs2_le hs2_hi
  have hinvN := hinvN_b N hN3_le
  -- Bound 1 / Delta^2 ≤ (64 * K_lo^2 * K_del^2) / N:
  have hDelta_sq_ge : N ≤ 64 * K_lo * K_lo * K_del * K_del * (Delta * Delta) := by
    have h1 : s ≤ 4 * K_lo * K_del * Delta := by
      have ha : L_lo < (Delta + 1) * (2 * K_del) := by
        have hmod := Nat.div_add_mod L_lo (2 * K_del)
        have hrem := Nat.mod_lt L_lo (show 0 < 2 * K_del by omega)
        have : (Delta + 1) * (2 * K_del) = 2 * K_del * Delta + 2 * K_del := by grind only
        simp only [Delta] at this ⊢; omega
      have hb : L_lo ≤ 4 * K_del * Delta := by
        have : (Delta + 1) * (2 * K_del) ≤ 4 * K_del * Delta := by
          have : Delta + 1 ≤ 2 * Delta := by omega
          have := Nat.mul_le_mul_right (2 * K_del) this
          have hre1 : 2 * Delta * (2 * K_del) = 4 * K_del * Delta := by grind only
          omega
        omega
      have hc : s < (L_lo + 1) * K_lo := by
        have hmod := Nat.div_add_mod s K_lo
        have hrem := Nat.mod_lt s (show 0 < K_lo by omega)
        have : (L_lo + 1) * K_lo = K_lo * L_lo + K_lo := by grind only
        simp only [L_lo] at this ⊢; omega
      have hd : L_lo + 1 ≤ 2 * L_lo := by omega
      have he : s ≤ 2 * L_lo * K_lo := by
        have := Nat.mul_le_mul_right K_lo hd; omega
      -- Actually s ≤ 8 * K_lo * K_del * Delta? Wait: 2 * (4 * K_del * Delta) * K_lo = 8 * K_lo * K_del * Delta!
      -- Use 4 * K_lo * K_del * Delta directly: s < (L_lo + 1) * K_lo ≤ (4 * K_del * Delta + 1) * K_lo ≤ ...
      -- Even better: 4 * K_lo * K_del ≤ s / 4 since S_min ≥ 4 * K_lo * K_del * 8, so L_lo ≥ 2 * (2 * K_del),
      -- hence Delta ≥ 2, and s ≤ 4 * K_lo * K_del * Delta? Check: L_lo ≤ (Delta + 1) * 2 K_del ≤ 3 * K_del * Delta,
      -- s ≤ (L_lo + 1) * K_lo ≤ (3 * K_del * Delta + 1) * K_lo ≤ 4 * K_lo * K_del * Delta!
      have hD2 : 2 ≤ Delta := by
        have h1' : 4 * K_del * K_lo ≤ s := by
          have : 4 * K_del * K_lo = 4 * K_lo * K_del := by grind only
          have : 4 * K_lo * K_del ≤ 4 * K_lo * K_del * (L_min + 4) := Nat.le_mul_of_pos_right _ (by omega)
          simp only [S_min] at hs_ge_Smin; omega
        have h2' : 4 * K_del ≤ L_lo := Nat.le_div_iff_mul_le (by omega : 0 < K_lo) |>.mpr h1'
        exact Nat.le_div_iff_mul_le (by omega : 0 < 2 * K_del) |>.mpr (by omega)
      have h3 : L_lo + 1 ≤ 4 * K_del * Delta := by
        have h3a : (Delta + 1) * (2 * K_del) = 2 * (K_del * Delta) + 2 * K_del := by grind only
        have h3b : 2 * K_del ≤ K_del * Delta := by
          have := Nat.mul_le_mul_left K_del hD2; omega
        have h3c : 1 ≤ K_del * Delta := Nat.mul_pos (by omega) hDelta_ge1
        have h3d : 4 * K_del * Delta = 4 * (K_del * Delta) := Nat.mul_assoc 4 K_del Delta
        omega
      have h4 : (L_lo + 1) * K_lo ≤ (4 * K_del * Delta) * K_lo := Nat.mul_le_mul_right K_lo h3
      have h5 : (4 * K_del * Delta) * K_lo = 4 * K_lo * K_del * Delta := by grind only
      omega
    have h2 : s + 1 ≤ 8 * K_lo * K_del * Delta := by
      have h2a : 1 ≤ 4 * K_lo * K_del * Delta := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hDelta_ge1
      have h2b : 8 * K_lo * K_del * Delta = 2 * (4 * K_lo * K_del * Delta) := by grind only
      omega
    have hsq := Nat.mul_le_mul h2 h2
    have hre : (8 * K_lo * K_del * Delta) * (8 * K_lo * K_del * Delta) =
               64 * K_lo * K_lo * K_del * K_del * (Delta * Delta) := by grind only
    omega
  -- Rewrite T_N as path sum of frozenInnerE:
  have hTN_eq : T_N = (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w => if endPos w = 0 then frozenInnerE K N w else 0)) := by
    simp only [T_N]
    have hcongr : finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m) =
                  (1 / rpow 2 (2 * N)) * finSum (N + 1) (fun m =>
                    listSum ((allPaths (2 * N)).map (fun w =>
                      if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m else 0))) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro m _
      rw [P_vert_eq_path_sum]
      have hmul : listSum ((allPaths (2 * N)).map (fun w =>
          if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m else 0)) =
          u_ssrw m * listSum ((allPaths (2 * N)).map (fun w =>
            if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) else 0)) := by
        have h1 : (allPaths (2 * N)).map (fun w => if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) * u_ssrw m else 0) =
                  ((allPaths (2 * N)).map (fun w => if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) else 0)).map (fun x => u_ssrw m * x) := by
          rw [List.map_map]; apply List.map_congr_left; intro w _; simp only [Function.comp_apply]; split <;> grind only
        rw [h1, listSum_mul_left]
      rw [hmul]; grind only
    rw [hcongr, finSum_listSum_swap]
    congr 1; apply listSum_congr; intro w _
    by_cases h0 : endPos w = 0
    · simp only [h0, ite_true, frozenInnerE]
    · simp only [h0, ite_false]; exact finSum_eq_zero (fun _ _ => rfl)
  -- Non-negativity and ≤ 1 of frozenInnerE K N w:
  have hinner_bounds : ∀ w : List Bool, 0 ≤ frozenInnerE K N w ∧ frozenInnerE K N w ≤ 1 := by
    intro w
    have hps : ∀ q ∈ (visitPos w).map K.p, 0 < q ∧ q ≤ (1 : Rat) / 2 := fun q hq => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq; exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩
    constructor
    · exact finSum_nonneg (fun m _ => rat_mul_nonneg (geomSumProb_nonneg _ hps (2 * m)) (by have := u_ssrw_pos m; grind only))
    · have h1 : frozenInnerE K N w ≤ finSum (N + 1) (fun m => geomSumProb ((visitPos w).map K.p) (2 * m)) := by
        apply finSum_le; intro m _
        have := rat_mul_le_mul_of_nonneg_left (geomSumProb_nonneg _ hps (2 * m)) (u_ssrw_le_one m); grind only
      have h2 := finSum_even_le N (geomSumProb ((visitPos w).map K.p)) (geomSumProb_nonneg _ hps)
      have h3 : finSum (2 * N + 2) (geomSumProb ((visitPos w).map K.p)) ≤ 1 := by
        have := geomTail_nonneg _ hps (2 * N + 2); simp only [geomTail] at this; grind only
      exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  -- Bad-diff bound + zero-hit bound combined (with factor r_lo + 1) ≤ (eta / 8) * b_ref N:
  have hbad_plus_zero :
      (r_lo + 1) * (walkCount (2 * N) 0 j0 0 +
      (1 / rpow 2 (2 * N)) *
      listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0))) ≤ (eta / 8) * b_ref N := by
    have h0 := walkCount_bridge_zero_le N hN_pos j0
    have hbd := path_bad_diff_KComb K N Delta hDelta_ge1
    have hinv_le : 1 / ((Delta * Delta : Nat) : Rat) ≤ ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) / (N : Rat) := by
      have hD2_pos : (0 : Rat) < ((Delta * Delta : Nat) : Rat) := natCast_pos (Nat.mul_pos hDelta_ge1 hDelta_ge1)
      have hN_posR : (0 : Rat) < (N : Rat) := natCast_pos hN_pos
      rw [rat_div_le_iff hD2_pos]
      have hre : ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) / (N : Rat) * ((Delta * Delta : Nat) : Rat) =
                 (((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) * ((Delta * Delta : Nat) : Rat)) / (N : Rat) := by grind only
      rw [hre, rat_le_div_iff hN_posR]
      have hR := natCast_le hDelta_sq_ge
      rw [Rat.natCast_mul] at hR; grind only
    have hbd2 : 12 * (sum_abs_B : Rat) / ((Delta * Delta : Nat) : Rat) ≤
                12 * (sum_abs_B : Rat) * ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) / (N : Rat) := by
      have hnn : 0 ≤ 12 * (sum_abs_B : Rat) := rat_mul_nonneg (by grind only) (natCast_le (Nat.zero_le _))
      have hm := rat_mul_le_mul_of_nonneg_left hnn hinv_le
      grind only
    have hsum_eq : (r_lo + 1) * (((2 * d * d : Nat) : Rat) / (N : Rat) +
                   12 * (sum_abs_B : Rat) * ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) / (N : Rat)) =
                   C_err / (N : Rat) := by
      have hNne : (N : Rat) ≠ 0 := natCast_ne_zero hN_pos
      simp only [C_err]; grind only
    have hmul := rat_mul_le_mul_of_nonneg_left (show 0 ≤ r_lo + 1 by grind only) (show walkCount (2 * N) 0 j0 0 +
      (1 / rpow 2 (2 * N)) * listSum ((allPaths (2 * N)).map (fun w =>
        if endPos w = 0 ∧ ¬(∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                                        (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int))
        then (1 : Rat) else 0)) ≤ ((2 * d * d : Nat) : Rat) / (N : Rat) +
        12 * (sum_abs_B : Rat) * ((64 * K_lo * K_lo * K_del * K_del : Nat) : Rat) / (N : Rat) by grind only)
    rw [hsum_eq] at hmul
    exact Rat.le_trans hmul hinvN
  have hge1_loc0 : ∀ w : List Bool, 1 ≤ locTime w 0 := by
    intro w
    have : ∀ v : List Bool, 0 ∈ visitPos v := by
      intro v; induction v with | nil => simp [visitPos] | cons _ v ih => simp [visitPos, ih]
    have hmem : 0 ∈ (visitPos w).filter (fun y => decide (y = 0)) := List.mem_filter.mpr ⟨this w, by simp⟩
    have hne : (visitPos w).filter (fun y => decide (y = 0)) ≠ [] := by intro h; rw [h] at hmem; cases hmem
    simp only [locTime]; cases hf : (visitPos w).filter (fun y => decide (y = 0)) with
    | nil => exact absurd hf hne | cons _ _ => simp
  have hgood_pinch : ∀ w ∈ allPaths (2 * N),
      L_lo ≤ locTime w 0 - 1 → locTime w 0 - 1 ≤ L_hi →
      (∀ j ∈ K.B, (locTime w j : Int) - (locTime w 0 : Int) ≤ (Delta : Int) ∧
                  (locTime w 0 : Int) - (locTime w j : Int) ≤ (Delta : Int)) →
      r_lo * u_ssrw (locTime w 0 - 1) ≤ frozenInnerE K N w ∧ frozenInnerE K N w ≤ r_hi * u_ssrw (locTime w 0 - 1) := by
    intro w hw hlo hhi hdiff
    have h1 := hge1_loc0 w
    have hCN_w : C_N * ((locTime w 0 - 1) + 1) ≤ N := Nat.le_trans (Nat.mul_le_mul_left C_N (by omega)) hCN_Lhi
    have hDelta_le : Delta ≤ ((locTime w 0 - 1) + 1) / K_del := by
      have ha : Delta * K_del ≤ (locTime w 0 - 1) + 1 := by
        have h1' : Delta * (2 * K_del) ≤ L_lo := Nat.div_mul_le_self L_lo (2 * K_del)
        have h2' : Delta * K_del ≤ Delta * (2 * K_del) := Nat.mul_le_mul_left Delta (by omega)
        omega
      exact Nat.le_div_iff_mul_le (by omega : 0 < K_del) |>.mpr ha
    exact hgood_win N hN_pos w hw (Nat.le_trans hLlo_ge hlo) hCN_w (fun j hj => by
      have ⟨hd1, hd2⟩ := hdiff j hj
      have hle_int : (Delta : Int) ≤ (((locTime w 0 - 1 + 1) / K_del : Nat) : Int) := by omega
      have heq_int : ((locTime w 0 - 1 + 1 : Nat) : Int) = (locTime w 0 : Int) := by omega
      omega)
  -- LOWER BOUND: (r_lo - eta) * b_ref N ≤ T_N
  have hTN_lo : (r_lo - eta) * b_ref N ≤ T_N := by
    rw [hTN_eq]
    exact frozen_TN_lower_bound K N L_lo L_hi Delta j0 r_lo eta C_fac hN_pos hLlo_leN
      hrlo_pos heta_pos (by simp only [C_fac]; grind only) hinner_bounds
      (fun w hw hlo hhi hdiff => (hgood_pinch w hw hlo hhi hdiff).1) hsmall0 hlarge0 hbad_plus_zero
  -- UPPER BOUND: T_N ≤ (r_hi + eta) * b_ref N
  have hTN_hi : T_N ≤ (r_hi + eta) * b_ref N := by
    rw [hTN_eq]
    exact frozen_TN_upper_bound K N L_lo L_hi Delta j0 r_lo r_hi eta C_j0 C_fac hj0 hDelta_le_half_Llo
      hrlo_pos hrhi_pos heta_pos hCj0_pos
      (by simp only [C_fac]; grind only) (by simp only [C_fac]; grind only)
      hinner_bounds hge1_loc0 (fun w hw hj => hinner_j0 N hN_pos w hw hj)
      (fun w hw hlo hhi hdiff => (hgood_pinch w hw hlo hhi hdiff).2) hsmall_j0 hlarge0 hbad_plus_zero
  -- Final step: r_lo - eta ≤ T_N / b_ref N ≤ r_hi + eta ⇒ |(T_N / b_ref N)^2 - 1/(2 A_K)| < eps!
  have hb_pos : 0 < b_ref N := b_ref_pos N
  have hQ_lo : r_lo - eta ≤ T_N / b_ref N := by rw [rat_le_div_iff hb_pos]; exact hTN_lo
  have hQ_hi : T_N / b_ref N ≤ r_hi + eta := by rw [rat_div_le_iff hb_pos]; exact hTN_hi
  exact sq_sandwich_eps (T_N / b_ref N) r_lo r_hi eta (1 / (2 * A_K K)) eps
    hrlo_pos hrhi_pos hr_lt hlo_sq hhi_sq hdiff_sq heta_pos heta_le8 heta_le_rlo heta_le_raw heps hQ_lo hQ_hi

/-! ## Section 6E: Complete Resolution of Open Question 3 (General K-Comb & Standard 2D Comb) -/

/-- **Main Theorem (General K-Comb Return Probability Asymptotic — Resolution of Open Question 3):**
    For EVERY K-comb anisotropic random walk on Z^2 (finite non-empty B ⊂ Z, 0 < p_j < 1/2
    for j ∈ B, p_j = 1/2 for j ∉ B, A_K = sum_{j ∈ B} (1 / (2 p_j) - 1) > 0, whether 0 ∈ B or 0 ∉ B):

      lim_{N → ∞} (P_comb K.p (2*N) 0 0 / b_ref N)^2 = 1 / (8 * (K.p 0)^2 * A_K K).

    Equivalently, since b_ref N ~ 1 / (Gamma(1/4) * N^(3/4)) * sqrt(2) ... wait:
    b_ref N = (1/2) * C(2N, N) ... b_ref N = (-1)^N * C(-1/4, N) ~ 1 / (Gamma(1/4) * N^(3/4)),
    this proves:
      P(C(2N) = (0,0)) ~ 1 / (2 * sqrt(2) * K.p 0 * sqrt(A_K K) * Gamma(1/4) * N^(3/4)). -/
theorem kcomb_return_prob_asymptotic (K : KComb) (eps : Rat) (heps : 0 < eps) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ((P_comb K.p (2 * N) 0 0 / b_ref N) * (P_comb K.p (2 * N) 0 0 / b_ref N) -
        1 / (8 * (K.p 0 * K.p 0) * A_K K)).abs < eps := by
  have hp0_pos : 0 < K.p 0 := KComb_p_pos K 0
  have hAK_pos : 0 < A_K K := A_K_pos K
  -- Scale eps to S_N / b_ref N: P_comb = (1 / (2 * p0)) * S_N, so ratio^2 = (1 / (4 * p0^2)) * (S_N / b_ref N)^2!
  let epsS : Rat := 4 * (K.p 0 * K.p 0) * eps
  have hepsS_pos : 0 < epsS := rat_mul_pos (rat_mul_pos (by grind only) (rat_mul_pos hp0_pos hp0_pos)) heps
  -- Get T_N / b_ref N close to sqrt(1 / (2 * A_K K)) within epsS / 2:
  obtain ⟨N1, hN1⟩ := frozen_sum_asymptotic K (epsS / 2) (by grind only)
  -- Bound B_T on T_N / b_ref N: from (T_N / b_ref N)^2 ≤ 1 / (2 * A_K K) + epsS / 2 + 1:
  let B_T : Rat := 1 / (2 * A_K K) + epsS + 2
  have hBT_pos : 0 < B_T := by
    have := rat_div_pos (show (0 : Rat) < 1 by grind only) (show 0 < 2 * A_K K by grind only)
    simp only [B_T]; grind only
  -- Choose delta > 0 for freeze_r_bound_rel: |S_N - T_N| ≤ delta * T_N + delta * b_ref N
  -- ⇒ |S_N / b_ref N - T_N / b_ref N| ≤ delta * (B_T + 1),
  -- ⇒ |(S_N/b)^2 - (T_N/b)^2| ≤ delta * (B_T + 1) * (2 * B_T + delta * (B_T + 1)) < epsS / 2!
  let delta_raw : Rat := epsS / (8 * (B_T + 1) * (B_T + 1))
  let delta : Rat := if delta_raw ≤ 1 / 4 then delta_raw else 1 / 4
  have hdelta_pos : 0 < delta := by
    have hden_pos : 0 < 8 * (B_T + 1) * (B_T + 1) :=
      rat_mul_pos (rat_mul_pos (by grind only) (by grind only)) (by grind only)
    have hraw := rat_div_pos hepsS_pos hden_pos
    simp only [delta]; split <;> grind only
  have hdelta_le4 : delta ≤ 1 / 4 := by simp only [delta]; split <;> grind only
  have hdelta_le_raw : delta ≤ delta_raw := by simp only [delta]; split <;> grind only
  obtain ⟨N2, hN2⟩ := freeze_r_bound_rel K delta hdelta_pos
  refine ⟨N1 + N2 + 1, fun N hN => ?_⟩
  have hT_asymp := hN1 N (by omega)
  have hfreeze := hN2 N (by omega)
  let S_N : Rat := finSum (N + 1) (fun m => P_vert K.p (2 * (N - m)) 0 (2 * m) * u_ssrw m)
  let T_N : Rat := finSum (N + 1) (fun m => P_vert K.p (2 * N) 0 (2 * m) * u_ssrw m)
  have hmaster : P_comb K.p (2 * N) 0 0 = (1 / (2 * K.p 0)) * S_N := by
    have hm := master_prob_decomp K.p (show K.p 0 ≠ 0 by grind only) N
    rw [hm]; congr 1
    apply finSum_congr; intro m _
    have hsub : 2 * N - 2 * m = 2 * (N - m) := by omega
    rw [hsub]
  have hb_pos : 0 < b_ref N := b_ref_pos N
  have hb_ne : b_ref N ≠ 0 := by grind only
  -- Bound 0 ≤ T_N / b_ref N ≤ B_T:
  have hT_nn : 0 ≤ T_N := by
    apply finSum_nonneg; intro m _
    rw [P_vert_eq_path_sum]
    have hpow_nn : 0 ≤ 1 / rpow (2 : Rat) (2 * N) := by
      have := rpow_pos (show (0 : Rat) < 2 by grind only) (2 * N)
      have := rat_inv_pos this; grind only
    have h0 : listSum ((allPaths (2 * N)).map (fun _ => (0 : Rat))) = 0 := listSum_eq_zero _ _ (fun _ _ => rfl)
    have hle := listSum_le (allPaths (2 * N)) (fun _ => (0 : Rat))
      (fun w => if endPos w = 0 then geomSumProb ((visitPos w).map K.p) (2 * m) else 0) (fun w _ => by
        split
        · exact geomSumProb_nonneg _ (fun q hq => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq; exact ⟨KComb_p_pos K y, KComb_p_le_half K y⟩) _
        · exact Rat.le_refl)
    rw [h0] at hle
    exact rat_mul_nonneg (rat_mul_nonneg hpow_nn hle) (by have := u_ssrw_pos m; grind only)
  have hQ_T_nn : 0 ≤ T_N / b_ref N := by
    have := rat_div_le_div_of_nonneg hb_pos hT_nn; grind only
  have hQ_T_le : T_N / b_ref N ≤ B_T := by
    have hsq_le : (T_N / b_ref N) * (T_N / b_ref N) ≤ B_T := by
      simp only [Rat.abs] at hT_asymp
      split at hT_asymp <;> simp only [B_T] <;> grind only
    by_cases h1 : T_N / b_ref N ≤ 1
    · simp only [B_T] at hBT_pos ⊢
      have := rat_div_pos (show (0 : Rat) < 1 by grind only) (show 0 < 2 * A_K K by grind only)
      grind only
    · have hge1 : 1 ≤ T_N / b_ref N := by grind only
      have := rat_mul_le_mul_of_nonneg_left hQ_T_nn hge1; grind only
  -- Bound |S_N / b_ref N - T_N / b_ref N| ≤ delta * (B_T + 1):
  have hdiff_Q : (S_N / b_ref N - T_N / b_ref N).abs ≤ delta * (B_T + 1) := by
    have habs_div : (S_N / b_ref N - T_N / b_ref N).abs = (S_N - T_N).abs / b_ref N := by
      have hsub : S_N / b_ref N - T_N / b_ref N = (S_N - T_N) / b_ref N := by grind only
      rw [hsub]; simp only [Rat.abs]
      split <;> split
      · rfl
      · rename_i h1 h2
        have := rat_mul_pos (rat_inv_pos hb_pos) (show 0 < -(S_N - T_N) by grind only)
        have hdiv : (S_N - T_N) / b_ref N = (S_N - T_N) * (b_ref N)⁻¹ := by grind only
        grind only
      · rename_i h1 h2
        have := rat_div_le_div_of_nonneg hb_pos (show 0 ≤ S_N - T_N by grind only)
        grind only
      · grind only
    rw [habs_div, rat_div_le_iff hb_pos]
    have h1 : delta * T_N + delta * b_ref N ≤ delta * (B_T + 1) * b_ref N := by
      have hTB : T_N ≤ B_T * b_ref N := by rw [rat_div_le_iff hb_pos] at hQ_T_le; exact hQ_T_le
      have hm := rat_mul_le_mul_of_nonneg_left (show 0 ≤ delta by grind only) hTB
      grind only
    exact Rat.le_trans hfreeze h1
  -- Bound |(S_N / b_ref N)^2 - (T_N / b_ref N)^2| < epsS / 2:
  have hsq_diff : ((S_N / b_ref N) * (S_N / b_ref N) - (T_N / b_ref N) * (T_N / b_ref N)).abs < epsS / 2 := by
    have hsum_le : (S_N / b_ref N + T_N / b_ref N).abs ≤ 3 * (B_T + 1) := by
      have h1 : (S_N / b_ref N - T_N / b_ref N).abs ≤ B_T + 1 := by
        have := rat_mul_le_mul_of_nonneg_right (show 0 ≤ B_T + 1 by grind only) (show delta ≤ 1 by grind only)
        grind only
      simp only [Rat.abs] at h1 ⊢
      split at h1 <;> split <;> grind only
    have habs_mul : ∀ a b : Rat, (a * b).abs = a.abs * b.abs := by
      intro a b; simp only [Rat.abs]
      split <;> split <;> split
      · rfl
      · rename_i h1 h2 h3
        by_cases ha0 : a = 0
        · subst ha0; grind only
        · have := rat_mul_pos (show 0 < a by grind only) (show 0 < -b by grind only); grind only
      · rename_i h1 h2 h3
        by_cases hb0 : b = 0
        · subst hb0; grind only
        · have := rat_mul_pos (show 0 < -a by grind only) (show 0 < b by grind only); grind only
      · grind only
      · rename_i h1 h2 h3; have := rat_mul_nonneg (show 0 ≤ a by grind only) (show 0 ≤ b by grind only); grind only
      · grind only
      · grind only
      · rename_i h1 h2 h3; have := rat_mul_nonneg (show 0 ≤ -a by grind only) (show 0 ≤ -b by grind only); grind only
    have hfac : (S_N / b_ref N) * (S_N / b_ref N) - (T_N / b_ref N) * (T_N / b_ref N) =
                (S_N / b_ref N - T_N / b_ref N) * (S_N / b_ref N + T_N / b_ref N) := by grind only
    rw [hfac, habs_mul]
    have hnn1 : 0 ≤ (S_N / b_ref N - T_N / b_ref N).abs := by simp only [Rat.abs]; split <;> grind only
    have hprod_le : (S_N / b_ref N - T_N / b_ref N).abs * (S_N / b_ref N + T_N / b_ref N).abs ≤
                    (delta * (B_T + 1)) * (3 * (B_T + 1)) :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_left hnn1 hsum_le)
        (rat_mul_le_mul_of_nonneg_right (show 0 ≤ 3 * (B_T + 1) by grind only) hdiff_Q)
    have hdel_bound : (delta * (B_T + 1)) * (3 * (B_T + 1)) ≤ 3 * (epsS / 8) := by
      have h1 := rat_mul_le_mul_of_nonneg_right (rat_mul_nonneg (show 0 ≤ B_T + 1 by grind only) (show 0 ≤ B_T + 1 by grind only)) hdelta_le_raw
      have hne : B_T + 1 ≠ 0 := by grind only
      have h2 : delta_raw * ((B_T + 1) * (B_T + 1)) = epsS / 8 := by simp only [delta_raw]; grind only
      rw [h2] at h1; grind only
    grind only
  -- Triangle inequality: |(S_N/b)^2 - 1/(2 A_K)| < epsS, then divide by 4 * p0^2!
  have hS_asymp : ((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)).abs < epsS := by
    simp only [Rat.abs] at hT_asymp hsq_diff ⊢
    split at hT_asymp <;> split at hsq_diff <;> split <;> grind only
  have h4p2_pos : 0 < 4 * (K.p 0 * K.p 0) := rat_mul_pos (by grind only) (rat_mul_pos hp0_pos hp0_pos)
  have h4p2_ne : 4 * (K.p 0 * K.p 0) ≠ 0 := by grind only
  have hrew : (P_comb K.p (2 * N) 0 0 / b_ref N) * (P_comb K.p (2 * N) 0 0 / b_ref N) - 1 / (8 * (K.p 0 * K.p 0) * A_K K) =
              ((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)) / (4 * (K.p 0 * K.p 0)) := by
    rw [hmaster]
    have hAK_ne : A_K K ≠ 0 := by grind only
    have hp0_ne : K.p 0 ≠ 0 := by grind only
    grind only
  rw [hrew]
  have habs_div2 : (((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)) / (4 * (K.p 0 * K.p 0))).abs =
                   ((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)).abs / (4 * (K.p 0 * K.p 0)) := by
    simp only [Rat.abs]
    split <;> split
    · rfl
    · rename_i h1 h2
      have := rat_mul_pos (rat_inv_pos h4p2_pos) (show 0 < -((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)) by grind only)
      have hdiv : ((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)) / (4 * (K.p 0 * K.p 0)) =
                  ((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)) * (4 * (K.p 0 * K.p 0))⁻¹ := by grind only
      grind only
    · rename_i h1 h2
      have := rat_div_le_div_of_nonneg h4p2_pos (show 0 ≤ (S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K) by grind only)
      grind only
    · grind only
  rw [habs_div2]
  apply Classical.byContradiction; intro hge
  have hle : eps ≤ ((S_N / b_ref N) * (S_N / b_ref N) - 1 / (2 * A_K K)).abs / (4 * (K.p 0 * K.p 0)) := by grind only
  rw [rat_le_div_iff h4p2_pos] at hle
  simp only [epsS] at hS_asymp; grind only

/-- **Corollary 1 (Standard 2D Comb Return Probability Asymptotic — Probabilistic Proof of (23) with Exact Constant):**
    For the standard 2D comb (B = {0}, p_0 = 1/4, A_1 = 1):
      lim_{N → ∞} (P_comb stdComb.p (2*N) 0 0 / b_ref N)^2 = 2,
    i.e., P(C(2N) = (0,0)) ~ sqrt(2) / (Gamma(1/4) * N^(3/4)). -/
theorem standard_2d_comb_return_prob_asymptotic (eps : Rat) (heps : 0 < eps) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ((P_comb stdComb.p (2 * N) 0 0 / b_ref N) * (P_comb stdComb.p (2 * N) 0 0 / b_ref N) - 2).abs < eps := by
  obtain ⟨N0, hN0⟩ := kcomb_return_prob_asymptotic stdComb eps heps
  refine ⟨N0, fun N hN => ?_⟩
  have h := hN0 N hN
  have hp0 : stdComb.p 0 = (1 : Rat) / 4 := rfl
  have hA1 : A_K stdComb = 1 := A_K_stdComb
  have hval : 1 / (8 * (stdComb.p 0 * stdComb.p 0) * A_K stdComb) = 2 := by rw [hp0, hA1]; grind only
  rw [hval] at h; exact h

/-- **Corollary 2 (Exact Constant Correction to Equation (23) of Csáki & Földes 2024):**
    Equation (23) in Csáki & Földes (2024) printed P(C(2N) = (0,0)) ~ 1 / (sqrt(2) * Gamma(1/4) * N^(3/4)),
    whose squared ratio against b_ref N would be 1/2. The true squared limit is 2 (factor of 2 larger
    in amplitude, factor of 4 larger in square): for all sufficiently large N,
    |(P_comb stdComb.p (2*N) 0 0 / b_ref N)^2 - 1/2| > 1. -/
theorem standard_2d_comb_disproves_eq23_constant :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      1 < ((P_comb stdComb.p (2 * N) 0 0 / b_ref N) * (P_comb stdComb.p (2 * N) 0 0 / b_ref N) - (1 : Rat) / 2).abs := by
  obtain ⟨N0, hN0⟩ := standard_2d_comb_return_prob_asymptotic ((1 : Rat) / 4) (by grind only)
  refine ⟨N0, fun N hN => ?_⟩
  have h := hN0 N hN
  simp only [Rat.abs] at h ⊢
  split at h <;> split <;> grind only

end KCombReturnProb

#print axioms KCombReturnProb.master_prob_decomp
#print axioms KCombReturnProb.freeze_r_bound_rel
#print axioms KCombReturnProb.frozen_sum_asymptotic
#print axioms KCombReturnProb.kcomb_return_prob_asymptotic
#print axioms KCombReturnProb.standard_2d_comb_return_prob_asymptotic
#print axioms KCombReturnProb.standard_2d_comb_disproves_eq23_constant
