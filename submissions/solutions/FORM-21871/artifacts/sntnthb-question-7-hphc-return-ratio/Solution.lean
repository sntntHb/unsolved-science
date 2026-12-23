/-
  Exact Resolution of Open Question 7 from:
  E. Csáki & A. Földes (2024), "Some Open Questions About the Anisotropic Random Walks",
  Entropy 26(12), 1082 (DOI: 10.3390/e26121082).

  Question 7 asks for the mathematical reason why the asymptotic 2N-step return probability
  to the origin of the Half-Plane Half-Comb (HPHC) random walk on Z^2 is twice that of
  the simple symmetric random walk (SSRW) on Z^2.

  We prove from first principles (Init-only Lean 4, zero external imports):
  1. Exact 2D SSRW return probability: P^SSRW(S_{2N} = (0,0)) = u_N^2, u_N = C(2N,N) / 4^N.
  2. Exact HPHC bridge-skeleton decomposition for all N >= 0:
     P^HPHC(S_{2N} = (0,0)) = sum_{m=0}^N u_{N-m} * 4^{-m} * sum_{a=0}^{2m} N(m,a) * C(a+2(N-m), 2(N-m)) * 2^{-a-2(N-m)}.
  3. Exact closed form for the bridge occupation counts N(m, a):
     N(m, 2j-1) = N(m, 2j) = sum_{r=0}^{j-1} C_r * C_{m-1-r} (1 <= j <= m),
     where C_r is the r-th Catalan number, yielding exact Chung-Feller uniformity bounds
     (1/2)*(1 - u_j) <= N(m, 2j) / C_m <= (1/2)*(1 + u_{m-j}).
  4. Exact asymptotic ratio theorem:
     lim_{N -> infinity} P^HPHC(S_{2N} = (0,0)) / P^SSRW(S_{2N} = (0,0)) = 2,
     emerging directly from the Chung-Feller integral int_{1/2}^1 dx / (x * sqrt(x*(1-x))) = int_0^1 du / sqrt(u) = 2.
-/

namespace HPHCQuestion7

/-! ## Section 1: Basic Rat helpers, Finite Sums, Binomial Coefficients, and Central Probabilities -/

theorem rat_natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  exact Rat.natCast_add a b

theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  exact Rat.natCast_mul a b

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [rat_natCast_add]
    grind

theorem rat_zero_div (a : Rat) : (0 : Rat) / a = 0 := by
  rw [Rat.div_def]; exact Rat.zero_mul _

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_pow_pos {a : Rat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_pos ih ha

theorem rat_pow_ne_zero {a : Rat} (ha : 0 < a) (n : Nat) : a ^ n ≠ 0 := by
  have h := rat_pow_pos ha n
  intro hc; rw [hc] at h; exact Rat.lt_irrefl h

theorem rat_pow_two (a : Rat) : a ^ 2 = a * a := by
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind

theorem rat_mul_pow_two (a b : Rat) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  rw [rat_pow_two, rat_pow_two, rat_pow_two]; grind

theorem rat_pow4_eq_pow2 (n : Nat) : (4 : Rat) ^ n = (2 : Rat) ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [Rat.pow_succ, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]
    grind

theorem rat_natCast_pow (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [Nat.pow_succ, Rat.pow_succ, rat_natCast_mul, ih]

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

def ratSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => ratSum f n + f n

theorem natSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natSum_add (f g : Nat → Nat) (n : Nat) :
    natSum (fun i => f i + g i) n = natSum f n + natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum, ih]; omega

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    natSum (fun i => c * f i) n = c * natSum f n := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => simp only [natSum, ih, Nat.mul_add]

theorem natSum_mul_right (f : Nat → Nat) (c : Nat) (n : Nat) :
    natSum (fun i => f i * c) n = natSum f n * c := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => simp only [natSum, ih, Nat.add_mul]

theorem natSum_zero (n : Nat) : natSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natSum, ih]

theorem natSum_eq_zero {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = 0) :
    natSum f n = 0 := by
  rw [natSum_congr h, natSum_zero]

theorem natSum_succ_shift (f : Nat → Nat) (n : Nat) :
    natSum f (n + 1) = f 0 + natSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => simp only [natSum] at ih ⊢; omega

theorem natSum_swap (f : Nat → Nat → Nat) (m n : Nat) :
    natSum (fun i => natSum (fun j => f i j) n) m =
    natSum (fun j => natSum (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [natSum]; symm; exact natSum_zero n
  | succ k ih => simp only [natSum, ih]; rw [← natSum_add]

theorem ratSum_congr {f g : Nat → Rat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    ratSum f n = ratSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [ratSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem ratSum_add (f g : Nat → Rat) (n : Nat) :
    ratSum (fun i => f i + g i) n = ratSum f n + ratSum g n := by
  induction n with
  | zero => simp only [ratSum]; grind
  | succ k ih => simp only [ratSum, ih]; grind

theorem ratSum_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratSum (fun i => c * f i) n = c * ratSum f n := by
  induction n with
  | zero => simp only [ratSum]; grind
  | succ k ih => simp only [ratSum, ih]; grind

theorem ratSum_mul_right (f : Nat → Rat) (c : Rat) (n : Nat) :
    ratSum (fun i => f i * c) n = ratSum f n * c := by
  induction n with
  | zero => simp only [ratSum]; grind
  | succ k ih => simp only [ratSum, ih]; grind

theorem ratSum_zero (n : Nat) : ratSum (fun _ => (0 : Rat)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ratSum, ih]; grind

theorem ratSum_eq_zero {f : Nat → Rat} {n : Nat} (h : ∀ i, i < n → f i = 0) :
    ratSum f n = 0 := by
  rw [ratSum_congr h, ratSum_zero]

theorem ratSum_succ (f : Nat → Rat) (n : Nat) :
    ratSum f (n + 1) = ratSum f n + f n := rfl

theorem ratSum_succ_shift (f : Nat → Rat) (n : Nat) :
    ratSum f (n + 1) = f 0 + ratSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp only [ratSum]; grind
  | succ k ih => simp only [ratSum] at ih ⊢; grind

theorem ratSum_le {f g : Nat → Rat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    ratSum f n ≤ ratSum g n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [ratSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem ratSum_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ ratSum f n := by
  rw [← ratSum_zero n]
  exact ratSum_le h

theorem ratSum_split (f : Nat → Rat) (a b : Nat) :
    ratSum f (a + b) = ratSum f a + ratSum (fun i => f (a + i)) b := by
  induction b with
  | zero => simp only [Nat.add_zero, ratSum]; grind
  | succ k ih => rw [Nat.add_succ, ratSum, ih, ratSum]; grind

theorem ratSum_swap (f : Nat → Nat → Rat) (m n : Nat) :
    ratSum (fun i => ratSum (fun j => f i j) n) m =
    ratSum (fun j => ratSum (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [ratSum]; symm; exact ratSum_zero n
  | succ k ih => simp only [ratSum, ih]; rw [← ratSum_add]

theorem ratSum_natCast (f : Nat → Nat) (n : Nat) :
    ratSum (fun i => (f i : Rat)) n = (natSum f n : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ratSum, natSum, ih, rat_natCast_add]

/-! ### Binomial Coefficients and Central Probabilities -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self k)]

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n k = choose n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n' ih =>
    cases k with
    | zero => simp [choose_zero_right, choose_self]
    | succ k' =>
      by_cases hkn : k' = n'
      · subst hkn; simp [choose_self, choose_zero_right]
      · have hk1 : k' ≤ n' := by omega
        have hk2 : k' + 1 ≤ n' := by omega
        have hsub : n' + 1 - (k' + 1) = (n' - (k' + 1)) + 1 := by omega
        rw [hsub]
        simp only [choose]
        have h1 := ih hk1
        have h2 := ih hk2
        have hsub2 : n' - k' = (n' - (k' + 1)) + 1 := by omega
        rw [hsub2] at h1
        omega

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [choose, choose_zero_right, ih]; omega

theorem choose_succ_mul (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [choose]
  | succ n' ih =>
    cases k with
    | zero =>
      rw [choose_one, choose_zero_right]; omega
    | succ k' =>
      have h1 : (k' + 1) * choose (n' + 1) (k' + 1) = (n' + 1) * choose n' k' := ih k'
      have h2 : (k' + 2) * choose (n' + 1) (k' + 2) = (n' + 1) * choose n' (k' + 1) := ih (k' + 1)
      have hpas : choose (n' + 2) (k' + 2) = choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2) := rfl
      have hpas' : choose (n' + 1) (k' + 1) = choose n' k' + choose n' (k' + 1) := rfl
      change (k' + 2) * choose (n' + 2) (k' + 2) = (n' + 2) * choose (n' + 1) (k' + 1)
      calc (k' + 2) * choose (n' + 2) (k' + 2)
          = (k' + 2) * choose (n' + 1) (k' + 1) + (k' + 2) * choose (n' + 1) (k' + 2) := by
              rw [hpas, Nat.mul_add]
        _ = (k' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) +
            (k' + 2) * choose (n' + 1) (k' + 2) := by
              rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ = (n' + 1) * choose n' k' + (choose n' k' + choose n' (k' + 1)) +
            (n' + 1) * choose n' (k' + 1) := by
              rw [h1, h2, hpas']
        _ = (n' + 2) * (choose n' k' + choose n' (k' + 1)) := by grind
        _ = (n' + 2) * choose (n' + 1) (k' + 1) := by rw [← hpas']

theorem choose_central_step (n : Nat) :
    (n + 1) * choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * choose (2 * n) n := by
  have hsym2 : choose (2 * n + 1) n = choose (2 * n + 1) (n + 1) := by
    have := choose_symm (n := 2 * n + 1) (k := n) (by omega)
    have heq : 2 * n + 1 - n = n + 1 := by omega
    rw [heq] at this
    exact this
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  have h4 := choose_succ_mul (2 * n + 1) n
  rw [hsym2] at h4
  have h5 := choose_succ_mul (2 * n) n
  have h6 : (n + 1) * ((n + 1) * choose (2 * n + 2) (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * choose (2 * n) n) := by
    calc (n + 1) * ((n + 1) * choose (2 * n + 2) (n + 1))
        = (n + 1) * ((2 * n + 2) * choose (2 * n + 1) (n + 1)) := by rw [h4]
      _ = (2 * n + 2) * ((n + 1) * choose (2 * n + 1) (n + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) (2 * n + 2), Nat.mul_assoc]
      _ = (2 * n + 2) * ((2 * n + 1) * choose (2 * n) n) := by rw [h5]
      _ = (n + 1) * (2 * (2 * n + 1) * choose (2 * n) n) := by
            rw [show 2 * n + 2 = (n + 1) * 2 by omega]
            simp only [Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h6

/-- Central binomial probability u_n = C(2n, n) / 4^n. -/
def centralProb (n : Nat) : Rat :=
  (choose (2 * n) n : Rat) / ((4 : Rat) ^ n)

theorem centralProb_zero : centralProb 0 = 1 := by
  simp only [centralProb, choose, Rat.pow_zero]; grind

theorem centralProb_succ (n : Nat) :
    centralProb (n + 1) = ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) * centralProb n := by
  unfold centralProb
  have hstep : ((n + 1 : Nat) : Rat) * (choose (2 * (n + 1)) (n + 1) : Rat) =
      ((2 * (2 * n + 1) : Nat) : Rat) * (choose (2 * n) n : Rat) := by
    rw [← rat_natCast_mul, ← rat_natCast_mul, choose_central_step]
  have h4 : (4 : Rat) ^ (n + 1) = (4 : Rat) ^ n * 4 := Rat.pow_succ 4 n
  have h4ne : (4 : Rat) ^ n ≠ 0 := rat_pow_ne_zero (by grind) n
  have hn_nn : (0 : Rat) ≤ (n : Rat) := rat_natCast_nonneg n
  have hn1 : ((n : Rat) + 1) ≠ 0 := by grind
  have h2n2 : (2 * (n : Rat) + 2) ≠ 0 := by grind
  rw [h4]
  have hstep' : ((n : Rat) + 1) * (choose (2 * (n + 1)) (n + 1) : Rat) =
      (2 * (2 * (n : Rat) + 1)) * (choose (2 * n) n : Rat) := by
    simpa [rat_natCast_add, rat_natCast_mul] using hstep
  have hmul : (choose (2 * (n + 1)) (n + 1) : Rat) =
      ((2 * (2 * (n : Rat) + 1)) / ((n : Rat) + 1)) * (choose (2 * n) n : Rat) := by
    grind
  rw [hmul]
  grind

theorem centralProb_pos (n : Nat) : 0 < centralProb n := by
  induction n with
  | zero => rw [centralProb_zero]; grind
  | succ k ih =>
    rw [centralProb_succ]
    have hk : (0 : Rat) ≤ (k : Rat) := rat_natCast_nonneg k
    have hnum : (0 : Rat) < 2 * (k : Rat) + 1 := by grind
    have hden : (0 : Rat) < 2 * (k : Rat) + 2 := by grind
    exact Rat.mul_pos (rat_div_pos hnum hden) ih

/-! ## Section 2: Exact Definitions of SSRW and HPHC on Z^2 -/

/-- 1D simple symmetric random walk probability: starting at x, hitting 0 in h steps. -/
def horizProb : Nat → Int → Rat
  | 0, x => if x = 0 then 1 else 0
  | h + 1, x => (1 / 2 : Rat) * (horizProb h (x + 1) + horizProb h (x - 1))

/-- 2D simple symmetric random walk probability: starting at (x, y), hitting (0, 0) in n steps. -/
def ssrwProb : Nat → Int → Int → Rat
  | 0, x, y => if x = 0 ∧ y = 0 then 1 else 0
  | n + 1, x, y =>
    (1 / 4 : Rat) * (ssrwProb n (x + 1) y + ssrwProb n (x - 1) y +
                     ssrwProb n x (y + 1) + ssrwProb n x (y - 1))

/-- Half-Plane Half-Comb (HPHC) random walk probability: starting at (x, y), hitting (0, 0) in n steps.
    For y >= 0: moves to each of the 4 neighbors with probability 1/4.
    For y < 0: moves vertically to (x, y +- 1) with probability 1/2 each (no horizontal edges). -/
def hphcProb : Nat → Int → Int → Rat
  | 0, x, y => if x = 0 ∧ y = 0 then 1 else 0
  | n + 1, x, y =>
    if 0 ≤ y then
      (1 / 4 : Rat) * (hphcProb n (x + 1) y + hphcProb n (x - 1) y +
                       hphcProb n x (y + 1) + hphcProb n x (y - 1))
    else
      (1 / 2 : Rat) * (hphcProb n x (y + 1) + hphcProb n x (y - 1))

/-- 2N-step return probability to the origin for the 2D SSRW. -/
def ssrwReturn (N : Nat) : Rat := ssrwProb (2 * N) 0 0

/-- 2N-step return probability to the origin for the HPHC walk. -/
def hphcReturn (N : Nat) : Rat := hphcProb (2 * N) 0 0

/-- 45-degree coordinate rotation factorization of 2D SSRW into two independent 1D walks. -/
theorem ssrwProb_eq_horiz_mul (n : Nat) (x y : Int) :
    ssrwProb n x y = horizProb n (x + y) * horizProb n (x - y) := by
  induction n generalizing x y with
  | zero =>
    simp only [ssrwProb, horizProb]
    by_cases h1 : x = 0 ∧ y = 0
    · rcases h1 with ⟨hx, hy⟩; subst hx; subst hy; simp
    · by_cases h2 : x + y = 0
      · by_cases h3 : x - y = 0
        · exfalso; apply h1; constructor <;> omega
        · simp [h1, h2, h3]
      · simp [h1, h2]
  | succ k ih =>
    simp only [ssrwProb, horizProb]
    rw [ih (x + 1) y, ih (x - 1) y, ih x (y + 1), ih x (y - 1)]
    have e1 : x + 1 + y = x + y + 1 := by omega
    have e2 : x + 1 - y = x - y + 1 := by omega
    have e3 : x - 1 + y = x + y - 1 := by omega
    have e4 : x - 1 - y = x - y - 1 := by omega
    have e5 : x + (y + 1) = x + y + 1 := by omega
    have e6 : x - (y + 1) = x - y - 1 := by omega
    have e7 : x + (y - 1) = x + y - 1 := by omega
    have e8 : x - (y - 1) = x - y + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    grind

/-- Exact binomial formula for 1D SSRW: horizProb h x = C(h, k) / 2^h when x = 2k - h. -/
theorem horizProb_eq_choose (h : Nat) (x : Int) :
    horizProb h x =
      if (h : Int) + x ≥ 0 ∧ ((h : Int) + x) % 2 = 0 then
        (choose h (((h : Int) + x) / 2).toNat : Rat) / ((2 : Rat) ^ h)
      else 0 := by
  induction h generalizing x with
  | zero =>
    simp only [horizProb, Int.ofNat_zero, Int.zero_add, Rat.pow_zero]
    by_cases hx : x = 0
    · subst hx
      have h0 : ((0 : Int) / 2).toNat = 0 := rfl
      simp only [h0, choose_zero_right]; grind
    · simp only [hx, ↓reduceIte]
      split
      · rename_i hc
        have hk : (x / 2).toNat > 0 := by omega
        rw [choose_eq_zero_of_lt hk]; grind
      · rfl
  | succ n ih =>
    simp only [horizProb]
    rw [ih (x + 1), ih (x - 1)]
    have hpow : (2 : Rat) ^ (n + 1) = (2 : Rat) ^ n * 2 := Rat.pow_succ 2 n
    have h2n : (2 : Rat) ^ n ≠ 0 := rat_pow_ne_zero (by grind) n
    by_cases hpar : ((n + 1 : Nat) : Int) + x ≥ 0 ∧ (((n + 1 : Nat) : Int) + x) % 2 = 0
    · simp only [hpar, and_self, ↓reduceIte]
      have hpar_plus : (n : Int) + (x + 1) ≥ 0 ∧ ((n : Int) + (x + 1)) % 2 = 0 := by omega
      simp only [hpar_plus, and_self, ↓reduceIte]
      by_cases hpar_minus : (n : Int) + (x - 1) ≥ 0
      · have hpm : (n : Int) + (x - 1) ≥ 0 ∧ ((n : Int) + (x - 1)) % 2 = 0 := by omega
        simp only [hpm, and_self, ↓reduceIte]
        let m := (((n : Int) + (x - 1)) / 2).toNat
        have hm1 : ((((n + 1 : Nat) : Int) + x) / 2).toNat = m + 1 := by omega
        have hm2 : (((n : Int) + (x + 1)) / 2).toNat = m + 1 := by omega
        have hm3 : (((n : Int) + (x - 1)) / 2).toNat = m := rfl
        rw [hm1, hm2, hm3]
        simp only [choose, rat_natCast_add, hpow]
        grind
      · simp only [hpar_minus, false_and, ↓reduceIte]
        have hz1 : ((((n + 1 : Nat) : Int) + x) / 2).toNat = 0 := by omega
        have hz2 : (((n : Int) + (x + 1)) / 2).toNat = 0 := by omega
        rw [hz1, hz2]
        simp only [choose_zero_right, hpow]
        grind
    · simp only [hpar, ↓reduceIte]
      have h1 : ¬ ((n : Int) + (x + 1) ≥ 0 ∧ ((n : Int) + (x + 1)) % 2 = 0) := by omega
      have h2 : ¬ ((n : Int) + (x - 1) ≥ 0 ∧ ((n : Int) + (x - 1)) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]; grind

theorem horizProb_zero_even (k : Nat) : horizProb (2 * k) 0 = centralProb k := by
  rw [horizProb_eq_choose]
  have hc : ((2 * k : Nat) : Int) + 0 ≥ 0 ∧ (((2 * k : Nat) : Int) + 0) % 2 = 0 := by omega
  simp only [hc, and_self, ↓reduceIte]
  have hk : ((((2 * k : Nat) : Int) + 0) / 2).toNat = k := by omega
  rw [hk]
  unfold centralProb
  have h42 : (4 : Rat) ^ k = (2 : Rat) ^ (2 * k) := by
    clear hc hk
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Rat.pow_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]
      grind
  rw [h42]

theorem horizProb_zero_odd (k : Nat) : horizProb (2 * k + 1) 0 = 0 := by
  rw [horizProb_eq_choose]
  have hc : ¬ (((2 * k + 1 : Nat) : Int) + 0 ≥ 0 ∧ (((2 * k + 1 : Nat) : Int) + 0) % 2 = 0) := by omega
  simp only [hc, ↓reduceIte]

/-- Exact 2D SSRW return probability formula: P^SSRW(S_{2N} = (0,0)) = u_N^2. -/
theorem ssrwReturn_eq (N : Nat) : ssrwReturn N = centralProb N * centralProb N := by
  unfold ssrwReturn
  rw [ssrwProb_eq_horiz_mul]
  simp only [Int.add_zero, Int.sub_zero, horizProb_zero_even]

theorem ssrwReturn_pos (N : Nat) : 0 < ssrwReturn N := by
  rw [ssrwReturn_eq]
  exact Rat.mul_pos (centralProb_pos N) (centralProb_pos N)

/-! ## Section 3: Exact HPHC Bridge-Skeleton Decomposition -/

/-- Number of 1D vertical paths of length v from y to 0 with exactly a steps departing from {y' >= 0}. -/
def bridgeCount : Nat → Int → Nat → Nat
  | 0, y, a => if y = 0 ∧ a = 0 then 1 else 0
  | v + 1, y, a =>
    if 0 ≤ y then
      match a with
      | 0 => 0
      | a' + 1 => bridgeCount v (y + 1) a' + bridgeCount v (y - 1) a'
    else
      bridgeCount v (y + 1) a + bridgeCount v (y - 1) a

theorem bridgeCount_eq_zero_of_gt {v : Nat} {y : Int} {a : Nat} (h : v < a) :
    bridgeCount v y a = 0 := by
  induction v generalizing y a with
  | zero =>
    simp only [bridgeCount]
    have : a ≠ 0 := by omega
    simp [this]
  | succ v' ih =>
    simp only [bridgeCount]
    split
    · cases a with
      | zero => rfl
      | succ a' => dsimp only; rw [ih (by omega), ih (by omega)]
    · rw [ih (by omega), ih (by omega)]

theorem bridgeCount_parity (v : Nat) (y : Int) (a : Nat)
    (hodd : ((v : Int) + y) % 2 ≠ 0) : bridgeCount v y a = 0 := by
  induction v generalizing y a with
  | zero =>
    simp only [bridgeCount]
    have : y ≠ 0 := by omega
    simp [this]
  | succ v' ih =>
    simp only [bridgeCount]
    split
    · cases a with
      | zero => rfl
      | succ a' =>
        dsimp only
        rw [ih (y + 1) a' (by omega), ih (y - 1) a' (by omega)]
    · rw [ih (y + 1) a (by omega), ih (y - 1) a (by omega)]

/-- Exact bridge-skeleton decomposition of hphcProb for ALL n, x, y. -/
theorem hphcProb_decomp_general (n : Nat) (x y : Int) :
    hphcProb n x y =
      ratSum (fun v =>
        horizProb (n - v) x *
        ratSum (fun a =>
          ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
          ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1) := by
  induction n generalizing x y with
  | zero =>
    simp only [hphcProb, ratSum, Nat.sub_zero, Nat.add_zero, bridgeCount, horizProb, choose_zero_right]
    by_cases hx : x = 0
    · subst hx
      by_cases hy : y = 0
      · subst hy; simp [Rat.pow_zero]; grind
      · simp [hy, Rat.pow_zero]; grind
    · simp [hx]; grind
  | succ n ih =>
    simp only [hphcProb]
    have hpow2 : ∀ k : Nat, (2 : Rat) ^ (k + 1) = (2 : Rat) ^ k * 2 := fun k => Rat.pow_succ 2 k
    have h2ne : ∀ k : Nat, (2 : Rat) ^ k ≠ 0 := fun k => rat_pow_ne_zero (by grind) k
    by_cases hy : 0 ≤ y
    · simp only [hy, ↓reduceIte]
      rw [ih (x + 1) y, ih (x - 1) y, ih x (y + 1), ih x (y - 1)]
      have h_vert :
          (1 / 4 : Rat) * (
            ratSum (fun v => horizProb (n - v) x *
              ratSum (fun a => ((bridgeCount v (y + 1) a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1) +
            ratSum (fun v => horizProb (n - v) x *
              ratSum (fun a => ((bridgeCount v (y - 1) a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1)) =
          ratSum (fun v => horizProb (n - v) x *
            ratSum (fun a =>
              (((bridgeCount v (y + 1) a + bridgeCount v (y - 1) a) * choose (a + (n - v)) (n - v) : Nat) : Rat) /
              ((2 : Rat) ^ (v + 1 + (a + 1) + (n - v)))) (v + 1)) (n + 1) := by
        rw [← ratSum_add, ← ratSum_mul_left]
        apply ratSum_congr; intro v hv
        rw [← Rat.mul_add, ← ratSum_add, ← Rat.mul_assoc, Rat.mul_comm (1 / 4 : Rat), Rat.mul_assoc,
            ← ratSum_mul_left]
        apply congrArg (horizProb (n - v) x * ·)
        apply ratSum_congr; intro a ha
        have heq : v + 1 + (a + 1) + (n - v) = (v + a + (n - v)) + 1 + 1 := by omega
        rw [heq, hpow2, hpow2]
        have hne := h2ne (v + a + (n - v))
        simp only [rat_natCast_mul, rat_natCast_add]
        grind
      have h_horiz :
          (1 / 4 : Rat) * (
            ratSum (fun v => horizProb (n - v) (x + 1) *
              ratSum (fun a => ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1) +
            ratSum (fun v => horizProb (n - v) (x - 1) *
              ratSum (fun a => ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1)) =
          ratSum (fun v => horizProb (n + 1 - v) x *
            ratSum (fun a =>
              ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
              ((2 : Rat) ^ (v + a + (n + 1 - v)))) (v + 1)) (n + 1) := by
        rw [← ratSum_add, ← ratSum_mul_left]
        apply ratSum_congr; intro v hv
        have hsub : n + 1 - v = (n - v) + 1 := by omega
        rw [hsub]
        simp only [horizProb]
        rw [← Rat.add_mul, ← Rat.mul_assoc]
        have h14 : (1 / 4 : Rat) * (horizProb (n - v) (x + 1) + horizProb (n - v) (x - 1)) =
            ((1 / 2 : Rat) * (horizProb (n - v) (x + 1) + horizProb (n - v) (x - 1))) * (1 / 2 : Rat) := by
          grind
        rw [h14, Rat.mul_assoc, ← ratSum_mul_left]
        congr 1
        apply ratSum_congr; intro a ha
        have heq : v + a + ((n - v) + 1) = (v + a + (n - v)) + 1 := by omega
        rw [heq, hpow2]
        have hne := h2ne (v + a + (n - v))
        grind
      have hlhs :
          (1 / 4 : Rat) * (
            ratSum (fun v => horizProb (n - v) (x + 1) *
              ratSum (fun a => ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1) +
            ratSum (fun v => horizProb (n - v) (x - 1) *
              ratSum (fun a => ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1) +
            ratSum (fun v => horizProb (n - v) x *
              ratSum (fun a => ((bridgeCount v (y + 1) a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1) +
            ratSum (fun v => horizProb (n - v) x *
              ratSum (fun a => ((bridgeCount v (y - 1) a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
                ((2 : Rat) ^ (v + a + (n - v)))) (v + 1)) (n + 1)) =
          ratSum (fun v => horizProb (n + 1 - v) x *
            ratSum (fun a =>
              ((bridgeCount v y a * choose (a + (n - v)) (n - v) : Nat) : Rat) /
              ((2 : Rat) ^ (v + a + (n + 1 - v)))) (v + 1)) (n + 1) +
          ratSum (fun v => horizProb (n - v) x *
            ratSum (fun a =>
              (((bridgeCount v (y + 1) a + bridgeCount v (y - 1) a) * choose (a + (n - v)) (n - v) : Nat) : Rat) /
              ((2 : Rat) ^ (v + 1 + (a + 1) + (n - v)))) (v + 1)) (n + 1) := by
        rw [← h_horiz, ← h_vert]
        grind
      rw [hlhs]
      rw [ratSum_succ_shift (n := n + 1)]
      rw [ratSum_succ_shift (n := n)]
      have hv0 :
          horizProb (n + 1 - 0) x *
            ratSum (fun a => ((bridgeCount 0 y a * choose (a + (n - 0)) (n - 0) : Nat) : Rat) /
              ((2 : Rat) ^ (0 + a + (n + 1 - 0)))) 1 =
          horizProb (n + 1 - 0) x *
            ratSum (fun a => ((bridgeCount 0 y a * choose (a + (n + 1 - 0)) (n + 1 - 0) : Nat) : Rat) /
              ((2 : Rat) ^ (0 + a + (n + 1 - 0)))) 1 := by
        simp [ratSum, choose_self]
      have hlast :
          horizProb (n - n) x *
            ratSum (fun a =>
              (((bridgeCount n (y + 1) a + bridgeCount n (y - 1) a) * choose (a + (n - n)) (n - n) : Nat) : Rat) /
              ((2 : Rat) ^ (n + 1 + (a + 1) + (n - n)))) (n + 1) =
          horizProb (n + 1 - (n + 1)) x *
            ratSum (fun a =>
              ((bridgeCount (n + 1) y a * choose (a + (n + 1 - (n + 1))) (n + 1 - (n + 1)) : Nat) : Rat) /
              ((2 : Rat) ^ (n + 1 + a + (n + 1 - (n + 1))))) (n + 1 + 1) := by
        simp only [Nat.sub_self, Nat.add_zero]
        apply congrArg (horizProb 0 x * ·)
        rw [ratSum_succ_shift (n := n + 1)]
        have h0 : ((bridgeCount (n + 1) y 0 * choose 0 0 : Nat) : Rat) / ((2 : Rat) ^ (n + 1 + 0)) = 0 := by
          simp only [bridgeCount, hy, ↓reduceIte, Nat.zero_mul]; grind
        rw [h0, Rat.zero_add]
        apply ratSum_congr; intro a ha
        simp [bridgeCount, hy, choose_zero_right]
      have hmid :
          ratSum (fun v' => horizProb (n + 1 - (v' + 1)) x *
            ratSum (fun a =>
              ((bridgeCount (v' + 1) y a * choose (a + (n - (v' + 1))) (n - (v' + 1)) : Nat) : Rat) /
              ((2 : Rat) ^ (v' + 1 + a + (n + 1 - (v' + 1))))) (v' + 1 + 1)) n +
          ratSum (fun v' => horizProb (n - v') x *
            ratSum (fun a =>
              (((bridgeCount v' (y + 1) a + bridgeCount v' (y - 1) a) * choose (a + (n - v')) (n - v') : Nat) : Rat) /
              ((2 : Rat) ^ (v' + 1 + (a + 1) + (n - v')))) (v' + 1)) n =
          ratSum (fun v' => horizProb (n + 1 - (v' + 1)) x *
            ratSum (fun a =>
              ((bridgeCount (v' + 1) y a * choose (a + (n + 1 - (v' + 1))) (n + 1 - (v' + 1)) : Nat) : Rat) /
              ((2 : Rat) ^ (v' + 1 + a + (n + 1 - (v' + 1))))) (v' + 1 + 1)) n := by
        rw [← ratSum_add]
        apply ratSum_congr; intro v' hv'
        have hsub1 : n + 1 - (v' + 1) = n - v' := by omega
        have hsub2 : n - v' = (n - (v' + 1)) + 1 := by omega
        rw [hsub1, ← Rat.mul_add]
        apply congrArg (horizProb (n - v') x * ·)
        rw [ratSum_succ_shift (n := v' + 1)]
        rw [ratSum_succ_shift (n := v' + 1)]
        have h0a : ((bridgeCount (v' + 1) y 0 * choose (0 + (n - (v' + 1))) (n - (v' + 1)) : Nat) : Rat) /
            ((2 : Rat) ^ (v' + 1 + 0 + (n - v'))) = 0 := by
          simp only [bridgeCount, hy, ↓reduceIte, Nat.zero_mul]; grind
        have h0b : ((bridgeCount (v' + 1) y 0 * choose (0 + (n - v')) (n - v') : Nat) : Rat) /
            ((2 : Rat) ^ (v' + 1 + 0 + (n - v'))) = 0 := by
          simp only [bridgeCount, hy, ↓reduceIte, Nat.zero_mul]; grind
        rw [h0a, h0b, Rat.zero_add, Rat.zero_add]
        rw [← ratSum_add]
        apply ratSum_congr; intro a ha
        let h := n - (v' + 1)
        have hpas : choose ((a + 1) + (h + 1)) (h + 1) =
            choose ((a + 1) + h) h + choose (a + (h + 1)) (h + 1) := by
          have : (a + 1) + (h + 1) = (a + h + 1) + 1 := by omega
          rw [this, choose]
          have e1 : a + h + 1 = (a + 1) + h := by omega
          have e2 : (a + 1) + h = a + (h + 1) := by omega
          rw [e1]
          exact congrArg (choose (a + 1 + h) h + ·) (by rw [e2])
        rw [hsub2]
        change ((bridgeCount (v' + 1) y (a + 1) * choose (a + 1 + h) h : Nat) : Rat) /
            ((2 : Rat) ^ (v' + 1 + (a + 1) + (h + 1))) +
          (((bridgeCount v' (y + 1) a + bridgeCount v' (y - 1) a) * choose (a + (h + 1)) (h + 1) : Nat) : Rat) /
            ((2 : Rat) ^ (v' + 1 + (a + 1) + (h + 1))) =
          ((bridgeCount (v' + 1) y (a + 1) * choose (a + 1 + (h + 1)) (h + 1) : Nat) : Rat) /
            ((2 : Rat) ^ (v' + 1 + (a + 1) + (h + 1)))
        have hbc : bridgeCount (v' + 1) y (a + 1) = bridgeCount v' (y + 1) a + bridgeCount v' (y - 1) a := by
          simp [bridgeCount, hy]
        rw [hpas, Nat.mul_add, ← hbc]
        simp only [rat_natCast_add, rat_natCast_mul]
        have hne := h2ne (v' + 1 + (a + 1) + (h + 1))
        grind
      rw [hv0]
      have hsplitL :
          ratSum (fun v => horizProb (n - v) x *
            ratSum (fun a => (((bridgeCount v (y + 1) a + bridgeCount v (y - 1) a) * choose (a + (n - v)) (n - v) : Nat) : Rat) /
              ((2 : Rat) ^ (v + 1 + (a + 1) + (n - v)))) (v + 1)) (n + 1) =
          ratSum (fun v => horizProb (n - v) x *
            ratSum (fun a => (((bridgeCount v (y + 1) a + bridgeCount v (y - 1) a) * choose (a + (n - v)) (n - v) : Nat) : Rat) /
              ((2 : Rat) ^ (v + 1 + (a + 1) + (n - v)))) (v + 1)) n +
          horizProb (n - n) x *
            ratSum (fun a => (((bridgeCount n (y + 1) a + bridgeCount n (y - 1) a) * choose (a + (n - n)) (n - n) : Nat) : Rat) /
              ((2 : Rat) ^ (n + 1 + (a + 1) + (n - n)))) (n + 1) := rfl
      have hsplitR :
          ratSum (fun i => horizProb (n + 1 - (i + 1)) x *
            ratSum (fun a => ((bridgeCount (i + 1) y a * choose (a + (n + 1 - (i + 1))) (n + 1 - (i + 1)) : Nat) : Rat) /
              ((2 : Rat) ^ (i + 1 + a + (n + 1 - (i + 1))))) (i + 1 + 1)) (n + 1) =
          ratSum (fun i => horizProb (n + 1 - (i + 1)) x *
            ratSum (fun a => ((bridgeCount (i + 1) y a * choose (a + (n + 1 - (i + 1))) (n + 1 - (i + 1)) : Nat) : Rat) /
              ((2 : Rat) ^ (i + 1 + a + (n + 1 - (i + 1))))) (i + 1 + 1)) n +
          horizProb (n + 1 - (n + 1)) x *
            ratSum (fun a => ((bridgeCount (n + 1) y a * choose (a + (n + 1 - (n + 1))) (n + 1 - (n + 1)) : Nat) : Rat) /
              ((2 : Rat) ^ (n + 1 + a + (n + 1 - (n + 1))))) (n + 1 + 1) := rfl
      rw [hsplitL, hsplitR, ← hlast]
      have hrearr :
          horizProb (n + 1 - 0) x *
              ratSum (fun a => ((bridgeCount 0 y a * choose (a + (n + 1 - 0)) (n + 1 - 0) : Nat) : Rat) /
                ((2 : Rat) ^ (0 + a + (n + 1 - 0)))) 1 +
            ratSum (fun v' => horizProb (n + 1 - (v' + 1)) x *
              ratSum (fun a => ((bridgeCount (v' + 1) y a * choose (a + (n - (v' + 1))) (n - (v' + 1)) : Nat) : Rat) /
                ((2 : Rat) ^ (v' + 1 + a + (n + 1 - (v' + 1))))) (v' + 1 + 1)) n +
          (ratSum (fun v' => horizProb (n - v') x *
              ratSum (fun a => (((bridgeCount v' (y + 1) a + bridgeCount v' (y - 1) a) * choose (a + (n - v')) (n - v') : Nat) : Rat) /
                ((2 : Rat) ^ (v' + 1 + (a + 1) + (n - v')))) (v' + 1)) n +
            horizProb (n - n) x *
              ratSum (fun a => (((bridgeCount n (y + 1) a + bridgeCount n (y - 1) a) * choose (a + (n - n)) (n - n) : Nat) : Rat) /
                ((2 : Rat) ^ (n + 1 + (a + 1) + (n - n)))) (n + 1)) =
          horizProb (n + 1 - 0) x *
              ratSum (fun a => ((bridgeCount 0 y a * choose (a + (n + 1 - 0)) (n + 1 - 0) : Nat) : Rat) /
                ((2 : Rat) ^ (0 + a + (n + 1 - 0)))) 1 +
          ((ratSum (fun v' => horizProb (n + 1 - (v' + 1)) x *
              ratSum (fun a => ((bridgeCount (v' + 1) y a * choose (a + (n - (v' + 1))) (n - (v' + 1)) : Nat) : Rat) /
                ((2 : Rat) ^ (v' + 1 + a + (n + 1 - (v' + 1))))) (v' + 1 + 1)) n +
            ratSum (fun v' => horizProb (n - v') x *
              ratSum (fun a => (((bridgeCount v' (y + 1) a + bridgeCount v' (y - 1) a) * choose (a + (n - v')) (n - v') : Nat) : Rat) /
                ((2 : Rat) ^ (v' + 1 + (a + 1) + (n - v')))) (v' + 1)) n) +
            horizProb (n - n) x *
              ratSum (fun a => (((bridgeCount n (y + 1) a + bridgeCount n (y - 1) a) * choose (a + (n - n)) (n - n) : Nat) : Rat) /
                ((2 : Rat) ^ (n + 1 + (a + 1) + (n - n)))) (n + 1)) := by grind
      rw [hrearr, hmid]
    · simp only [hy, ↓reduceIte]
      rw [ih x (y + 1), ih x (y - 1)]
      rw [← ratSum_add, ← ratSum_mul_left]
      rw [ratSum_succ_shift (n := n + 1)]
      have hy0 : y ≠ 0 := by omega
      have hv0 : horizProb (n + 1 - 0) x *
          ratSum (fun a => ((bridgeCount 0 y a * choose (a + (n + 1 - 0)) (n + 1 - 0) : Nat) : Rat) /
            ((2 : Rat) ^ (0 + a + (n + 1 - 0)))) 1 = 0 := by
        simp only [ratSum, bridgeCount, hy0, false_and, ↓reduceIte, Nat.zero_mul]
        grind
      rw [hv0, Rat.zero_add]
      apply ratSum_congr; intro v hv
      have hsub : n + 1 - (v + 1) = n - v := by omega
      rw [hsub, ← Rat.mul_add, ← ratSum_add, ← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat), Rat.mul_assoc,
          ← ratSum_mul_left]
      apply congrArg (horizProb (n - v) x * ·)
      rw [ratSum_succ _ (v + 1)]
      have htop : bridgeCount (v + 1) y (v + 1) = 0 := by
        simp only [bridgeCount, hy, ↓reduceIte]
        rw [bridgeCount_eq_zero_of_gt (by omega), bridgeCount_eq_zero_of_gt (by omega)]
      rw [htop]
      have hzero_top : ((0 * choose (v + 1 + (n - v)) (n - v) : Nat) : Rat) /
          ((2 : Rat) ^ (v + 1 + (v + 1) + (n - v))) = 0 := by
        simp only [Nat.zero_mul]; grind
      rw [hzero_top, Rat.add_zero]
      apply ratSum_congr; intro a ha
      simp only [bridgeCount, hy, ↓reduceIte, Nat.add_mul, rat_natCast_add, rat_natCast_mul]
      have heq : v + 1 + a + (n - v) = (v + a + (n - v)) + 1 := by omega
      rw [heq, hpow2]
      have hne := h2ne (v + a + (n - v))
      grind

/-- Exact 2N-step HPHC return probability decomposition over vertical bridge length 2m. -/
theorem hphcReturn_decomp (N : Nat) :
    hphcReturn N =
      ratSum (fun m =>
        centralProb (N - m) *
        ratSum (fun a =>
          ((bridgeCount (2 * m) 0 a * choose (a + 2 * (N - m)) (2 * (N - m)) : Nat) : Rat) /
          ((2 : Rat) ^ (2 * m + a + 2 * (N - m)))) (2 * m + 1)) (N + 1) := by
  unfold hphcReturn
  rw [hphcProb_decomp_general]
  have heven_sum : ∀ (f : Nat → Rat) (n : Nat),
      (∀ k, f (2 * k + 1) = 0) →
      ratSum f (2 * n + 1) = ratSum (fun m => f (2 * m)) (n + 1) := by
    intro f n hodd
    induction n with
    | zero => simp [ratSum]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, ratSum_succ, ratSum_succ, ih,
          hodd k, Rat.add_zero, ratSum_succ]
      rfl
  rw [heven_sum _ N]
  · apply ratSum_congr; intro m hm
    have hsub : 2 * N - 2 * m = 2 * (N - m) := by omega
    rw [hsub, horizProb_zero_even]
  · intro k
    by_cases hk : 2 * k + 1 ≤ 2 * N
    · have hsub : 2 * N - (2 * k + 1) = 2 * (N - k - 1) + 1 := by omega
      rw [hsub, horizProb_zero_odd]; grind
    · have h0 : 2 * N - (2 * k + 1) = 0 := by omega
      rw [h0]
      have hbc : ∀ a, bridgeCount (2 * k + 1) 0 a = 0 := fun a => bridgeCount_parity (2 * k + 1) 0 a (by omega)
      have hz : ratSum (fun a => ((bridgeCount (2 * k + 1) 0 a * choose (a + 0) 0 : Nat) : Rat) /
          ((2 : Rat) ^ (2 * k + 1 + a + 0))) (2 * k + 1 + 1) = 0 := by
        rw [← ratSum_zero (2 * k + 1 + 1)]
        apply ratSum_congr; intro a ha
        rw [hbc a]; simp only [Nat.zero_mul]; grind
      rw [hz]; grind

/-! ## Section 4: Dyck Paths, Catalan Numbers, and Exact Closed Form for bridgeCount -/

/-- Number of nonnegative paths of length n from y >= 0 to 0 (staying >= 0 at all times). -/
def dyck : Nat → Nat → Nat
  | 0, y => if y = 0 then 1 else 0
  | n + 1, 0 => dyck n 1
  | n + 1, y + 1 => dyck n y + dyck n (y + 2)

theorem dyck_parity (n y : Nat) (hodd : (n + y) % 2 ≠ 0) : dyck n y = 0 := by
  induction n generalizing y with
  | zero =>
    simp only [dyck]
    have : y ≠ 0 := by omega
    simp [this]
  | succ k ih =>
    cases y with
    | zero => simp only [dyck]; exact ih 1 (by omega)
    | succ y' =>
      simp only [dyck]
      rw [ih y' (by omega), ih (y' + 2) (by omega)]

theorem dyck_zero_of_lt (n y : Nat) (h : n < y) : dyck n y = 0 := by
  induction n generalizing y with
  | zero =>
    simp only [dyck]
    have : y ≠ 0 := by omega
    simp [this]
  | succ k ih =>
    cases y with
    | zero => omega
    | succ y' =>
      simp only [dyck]
      rw [ih y' (by omega), ih (y' + 2) (by omega)]

/-- Reflection principle for Dyck paths:
    dyck n y + (if n = y then 0 else choose n ((n - y) / 2 - 1)) = choose n ((n - y) / 2)
    whenever y <= n and (n + y) is even. -/
theorem dyck_reflection (n y : Nat) (hle : y ≤ n) (heven : (n + y) % 2 = 0) :
    dyck n y + (if n = y then 0 else choose n ((n - y) / 2 - 1)) = choose n ((n - y) / 2) := by
  induction n generalizing y with
  | zero =>
    have hy : y = 0 := by omega
    subst hy; simp [dyck, choose]
  | succ n' ih =>
    cases y with
    | zero =>
      simp only [dyck]
      have h1 : 1 ≤ n' := by omega
      have h2 : (n' + 1) % 2 = 0 := by omega
      have hih := ih 1 h1 h2
      have hneq : n' + 1 ≠ 0 := by omega
      simp only [hneq, ↓reduceIte, Nat.sub_zero]
      by_cases hn1 : n' = 1
      · subst hn1; simp [dyck, choose]
      · simp only [hn1, ↓reduceIte] at hih
        let k := (n' - 1) / 2
        have hkpos : 1 ≤ k := by omega
        have hk1 : (n' + 1) / 2 = k + 1 := by omega
        have hk3 : (n' - 1) / 2 = k := rfl
        rw [hk1]
        have hk2 : k + 1 - 1 = k := by omega
        rw [hk2]
        rw [hk3] at hih
        have hsym : choose n' (k + 1) = choose n' k := by
          have htmp := choose_symm (n := n') (k := k + 1) (by omega)
          have hsub : n' - (k + 1) = k := by omega
          rw [hsub] at htmp; exact htmp
        have hpas1 : choose (n' + 1) (k + 1) = choose n' k + choose n' (k + 1) := rfl
        have hpas2 : choose (n' + 1) k = choose n' (k - 1) + choose n' k := by
          have hk' : k = (k - 1) + 1 := by omega
          have hchoose : choose (n' + 1) ((k - 1) + 1) = choose n' (k - 1) + choose n' ((k - 1) + 1) := rfl
          rw [← hk'] at hchoose; exact hchoose
        rw [hpas1, hpas2, hsym]
        omega
    | succ y' =>
      simp only [dyck]
      by_cases hny : n' = y'
      · subst hny
        have hlt : n' < n' + 2 := by omega
        rw [dyck_zero_of_lt n' (n' + 2) hlt]
        have hih := ih n' (Nat.le_refl n') (by omega)
        simp only [↓reduceIte, Nat.sub_self] at hih ⊢
        have : (0 : Nat) / 2 = 0 := rfl
        rw [this, choose_zero_right] at hih ⊢
        omega
      · have hneq : n' + 1 ≠ y' + 1 := by omega
        simp only [hneq, ↓reduceIte]
        have hsub : n' + 1 - (y' + 1) = n' - y' := by omega
        rw [hsub]
        have hih1 := ih y' (by omega) (by omega)
        have hih2 := ih (y' + 2) (by omega) (by omega)
        simp only [hny, ↓reduceIte] at hih1
        let k := (n' - y') / 2
        have hk1 : 1 ≤ k := by omega
        have hk_eq : (n' - y') / 2 = k := rfl
        have hk2_eq : (n' - (y' + 2)) / 2 = k - 1 := by omega
        rw [hk_eq] at hih1 ⊢
        rw [hk2_eq] at hih2
        have hpas1 : choose (n' + 1) k = choose n' (k - 1) + choose n' k := by
          have hk' : k = (k - 1) + 1 := by omega
          have hchoose : choose (n' + 1) ((k - 1) + 1) = choose n' (k - 1) + choose n' ((k - 1) + 1) := rfl
          rw [← hk'] at hchoose; exact hchoose
        rw [hpas1]
        by_cases hny2 : n' = y' + 2
        · simp only [hny2, ↓reduceIte] at hih2
          have hk_is_1 : k = 1 := by omega
          have hk0 : k - 1 = 0 := by omega
          rw [hk0] at hih2
          rw [hk_is_1] at hih1 ⊢
          rw [hny2] at hih1 ⊢
          simp only [Nat.sub_self, choose_zero_right] at hih1 hih2 ⊢
          omega
        · simp only [hny2, ↓reduceIte] at hih2
          have hk2 : 2 ≤ k := by omega
          have hpas2 : choose (n' + 1) (k - 1) = choose n' (k - 2) + choose n' (k - 1) := by
            have hk' : k - 1 = (k - 2) + 1 := by omega
            have hchoose : choose (n' + 1) ((k - 2) + 1) = choose n' (k - 2) + choose n' ((k - 2) + 1) := rfl
            rw [← hk'] at hchoose; exact hchoose
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          rw [hsub2] at hih2
          rw [hpas2]
          omega

/-- Catalan number defined as the number of Dyck paths of semilength n. -/
def catalan (n : Nat) : Nat := dyck (2 * n) 0

theorem catalan_zero : catalan 0 = 1 := rfl

theorem catalan_mul_succ (n : Nat) : (n + 1) * catalan n = choose (2 * n) n := by
  unfold catalan
  cases n with
  | zero => simp [dyck, choose]
  | succ m =>
    have href := dyck_reflection (2 * (m + 1)) 0 (by omega) (by omega)
    have hneq : 2 * (m + 1) ≠ 0 := by omega
    simp only [hneq, ↓reduceIte, Nat.sub_zero] at href
    have hdiv : 2 * (m + 1) / 2 = m + 1 := by omega
    rw [hdiv, show m + 1 - 1 = m by omega] at href
    have hsym : choose (2 * m + 1) m = choose (2 * m + 1) (m + 1) := by
      have htmp := choose_symm (n := 2 * m + 1) (k := m) (by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at htmp; exact htmp
    have hrel : (m + 2) * choose (2 * (m + 1)) m = (m + 1) * choose (2 * (m + 1)) (m + 1) := by
      have hsym2 : choose (2 * (m + 1)) m = choose (2 * (m + 1)) (m + 2) := by
        have htmp := choose_symm (n := 2 * (m + 1)) (k := m) (by omega)
        have hsub : 2 * (m + 1) - m = m + 2 := by omega
        rw [hsub] at htmp; exact htmp
      rw [hsym2, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      have h1 : (m + 2) * choose (2 * m + 1 + 1) (m + 2) = (2 * m + 1 + 1) * choose (2 * m + 1) (m + 1) :=
        choose_succ_mul (2 * m + 1) (m + 1)
      have h2 : (m + 1) * choose (2 * m + 1 + 1) (m + 1) = (2 * m + 1 + 1) * choose (2 * m + 1) m :=
        choose_succ_mul (2 * m + 1) m
      rw [hsym] at h2
      rw [h1, ← h2]
    have hstep : (m + 2) * dyck (2 * (m + 1)) 0 + (m + 2) * choose (2 * (m + 1)) m =
        (m + 2) * choose (2 * (m + 1)) (m + 1) := by
      rw [← Nat.mul_add, href]
    rw [hrel] at hstep
    have hdiff : (m + 2) * choose (2 * (m + 1)) (m + 1) =
        (m + 1) * choose (2 * (m + 1)) (m + 1) + choose (2 * (m + 1)) (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hgoal : (m + 2) * dyck (2 * (m + 1)) 0 = choose (2 * (m + 1)) (m + 1) := by omega
    exact hgoal

/-- First-hit decomposition for Dyck paths starting at y + 1. -/
theorem dyck_first_hit (v y : Nat) :
    dyck v (y + 1) = natSum (fun k => dyck k y * dyck (v - (k + 1)) 0) v := by
  induction v generalizing y with
  | zero => simp [dyck, natSum]
  | succ v' ih =>
    simp only [dyck]
    rw [natSum_succ_shift]
    cases y with
    | zero =>
      have hd0 : dyck 0 0 = 1 := rfl
      rw [hd0, Nat.one_mul]
      have hih := ih 1
      rw [hih]
      have hsub : v' + 1 - (0 + 1) = v' := by omega
      rw [hsub]
      apply congrArg (dyck v' 0 + ·)
      apply natSum_congr; intro k hk
      have hsub2 : v' + 1 - (k + 1 + 1) = v' - (k + 1) := by omega
      rw [hsub2]
      rfl
    | succ y' =>
      have h0 : dyck 0 (y' + 1) = 0 := rfl
      rw [h0, Nat.zero_mul, Nat.zero_add]
      rw [ih y', ih (y' + 2), ← natSum_add]
      apply natSum_congr; intro k hk
      have hsub : v' + 1 - (k + 1 + 1) = v' - (k + 1) := by omega
      rw [hsub, ← Nat.add_mul]
      rfl

/-- Catalan convolution recurrence: C_{n+1} = sum_{r=0}^n C_r * C_{n - r}. -/
theorem catalan_succ (n : Nat) :
    catalan (n + 1) = natSum (fun r => catalan r * catalan (n - r)) (n + 1) := by
  unfold catalan
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, dyck, dyck_first_hit (2 * n + 1) 0]
  have heven : ∀ (f : Nat → Nat) (m : Nat),
      (∀ k, f (2 * k + 1) = 0) →
      natSum f (2 * m + 1) = natSum (fun r => f (2 * r)) (m + 1) := by
    intro f m hodd
    induction m with
    | zero => simp [natSum]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          natSum, natSum, ih, hodd k, Nat.add_zero, natSum]
      rfl
  rw [heven _ n]
  · apply natSum_congr; intro r hr
    have hsub : 2 * n + 1 - (2 * r + 1) = 2 * (n - r) := by omega
    rw [hsub]
  · intro k
    rw [dyck_parity (2 * k + 1) 0 (by omega), Nat.zero_mul]

/-- First-hit decomposition of bridgeCount for positive starting height y + 1. -/
theorem bridgeCount_pos_firstHit (v y a : Nat) :
    bridgeCount v ((y + 1 : Nat) : Int) a =
      natSum (fun k => dyck k y * (if k + 1 ≤ a then bridgeCount (v - (k + 1)) 0 (a - (k + 1)) else 0)) v := by
  induction v generalizing y a with
  | zero =>
    simp only [bridgeCount, natSum]
    split
    · rename_i h; omega
    · rfl
  | succ v' ih =>
    have hpos : (0 : Int) ≤ ((y + 1 : Nat) : Int) := by omega
    simp only [bridgeCount, hpos, ↓reduceIte]
    cases a with
    | zero =>
      dsimp only
      symm
      apply natSum_eq_zero; intro k hk
      have h0 : ¬ (k + 1 ≤ 0) := by omega
      simp [h0]
    | succ a' =>
      dsimp only
      rw [natSum_succ_shift]
      have he1 : ((y + 1 : Nat) : Int) + 1 = ((y + 2 : Nat) : Int) := by omega
      have he2 : ((y + 1 : Nat) : Int) - 1 = (y : Int) := by omega
      rw [he1, he2]
      cases y with
      | zero =>
        simp only [Int.ofNat_zero]
        have hih := ih 1 a'
        rw [hih]
        have h0 : dyck 0 0 * (if 0 + 1 ≤ a' + 1 then bridgeCount (v' + 1 - (0 + 1)) 0 (a' + 1 - (0 + 1)) else 0) =
            bridgeCount v' 0 a' := by
          have hc : 0 + 1 ≤ a' + 1 := by omega
          simp only [dyck, ↓reduceIte, hc, Nat.one_mul]
          have e1 : v' + 1 - 1 = v' := by omega
          have e2 : a' + 1 - 1 = a' := by omega
          rw [e1, e2]
        rw [h0, Nat.add_comm]
        apply congrArg (bridgeCount v' 0 a' + ·)
        apply natSum_congr; intro k hk
        have e1 : v' + 1 - (k + 1 + 1) = v' - (k + 1) := by omega
        have e2 : a' + 1 - (k + 1 + 1) = a' - (k + 1) := by omega
        have ec : (k + 1 + 1 ≤ a' + 1) ↔ (k + 1 ≤ a') := by omega
        have hd : dyck (k + 1) 0 = dyck k 1 := rfl
        rw [hd, e1, e2]
        by_cases hka : k + 1 ≤ a'
        · have hka' : k + 1 + 1 ≤ a' + 1 := by omega
          simp [hka, hka']
        · have hka' : ¬ (k + 1 + 1 ≤ a' + 1) := by omega
          simp [hka, hka']
      | succ y' =>
        have h0 : dyck 0 (y' + 1) = 0 := rfl
        rw [h0, Nat.zero_mul, Nat.zero_add]
        rw [ih (y' + 2) a', ih y' a', ← natSum_add]
        apply natSum_congr; intro k hk
        have e1 : v' + 1 - (k + 1 + 1) = v' - (k + 1) := by omega
        have e2 : a' + 1 - (k + 1 + 1) = a' - (k + 1) := by omega
        have hd : dyck (k + 1) (y' + 1) = dyck k y' + dyck k (y' + 2) := rfl
        rw [hd, e1, e2]
        by_cases hka : k + 1 ≤ a'
        · have hka' : k + 1 + 1 ≤ a' + 1 := by omega
          simp only [hka, hka', ↓reduceIte]
          rw [Nat.add_mul, Nat.add_comm]
        · have hka' : ¬ (k + 1 + 1 ≤ a' + 1) := by omega
          simp [hka, hka']

/-- First-hit decomposition of bridgeCount for negative starting height -(y + 1). -/
theorem bridgeCount_neg_firstHit (v y a : Nat) :
    bridgeCount v (-((y + 1 : Nat) : Int)) a =
      natSum (fun k => dyck k y * bridgeCount (v - (k + 1)) 0 a) v := by
  induction v generalizing y a with
  | zero =>
    simp only [bridgeCount, natSum]
    split
    · rename_i h; omega
    · rfl
  | succ v' ih =>
    have hneg : ¬ ((0 : Int) ≤ -((y + 1 : Nat) : Int)) := by omega
    simp only [bridgeCount, hneg, ↓reduceIte]
    rw [natSum_succ_shift]
    have he1 : -((y + 1 : Nat) : Int) + 1 = -(y : Int) := by omega
    have he2 : -((y + 1 : Nat) : Int) - 1 = -((y + 2 : Nat) : Int) := by omega
    rw [he1, he2]
    cases y with
    | zero =>
      simp only [Int.ofNat_zero, Int.neg_zero]
      rw [ih 1 a]
      have h0 : dyck 0 0 * bridgeCount (v' + 1 - (0 + 1)) 0 a = bridgeCount v' 0 a := by
        simp [dyck]
      rw [h0]
      apply congrArg (bridgeCount v' 0 a + ·)
      apply natSum_congr; intro k hk
      have e1 : v' + 1 - (k + 1 + 1) = v' - (k + 1) := by omega
      rw [e1]; rfl
    | succ y' =>
      have h0 : dyck 0 (y' + 1) = 0 := rfl
      rw [h0, Nat.zero_mul, Nat.zero_add]
      rw [ih y' a, ih (y' + 2) a, ← natSum_add]
      apply natSum_congr; intro k hk
      have e1 : v' + 1 - (k + 1 + 1) = v' - (k + 1) := by omega
      have hd : dyck (k + 1) (y' + 1) = dyck k y' + dyck k (y' + 2) := rfl
      rw [e1, hd, Nat.add_mul]

/-- Exact renewal recurrence for bridgeCount (2*m) 0 a. -/
theorem bridgeCount_zero_renewal (m a : Nat) (hm : 1 ≤ m) (ha : 1 ≤ a) :
    bridgeCount (2 * m) 0 a =
      natSum (fun s =>
        catalan s *
          ((if 2 * (s + 1) ≤ a then bridgeCount (2 * (m - (s + 1))) 0 (a - 2 * (s + 1)) else 0) +
           bridgeCount (2 * (m - (s + 1))) 0 (a - 1))) m := by
  have hm' : 2 * m = (2 * m - 1) + 1 := by omega
  have ha' : a = (a - 1) + 1 := by omega
  have hstep : bridgeCount (2 * m) 0 a =
      bridgeCount (2 * m - 1) (0 + 1) (a - 1) + bridgeCount (2 * m - 1) (0 - 1) (a - 1) := by
    have h0 : bridgeCount ((2 * m - 1) + 1) 0 ((a - 1) + 1) =
        bridgeCount (2 * m - 1) (0 + 1) (a - 1) + bridgeCount (2 * m - 1) (0 - 1) (a - 1) := by
      simp [bridgeCount]
    rw [← hm', ← ha'] at h0; exact h0
  rw [hstep]
  simp only [Int.zero_add, Int.zero_sub]
  rw [show (1 : Int) = ((0 + 1 : Nat) : Int) from rfl,
      bridgeCount_pos_firstHit, bridgeCount_neg_firstHit, ← natSum_add]
  have heven : ∀ (f : Nat → Nat) (n : Nat),
      (∀ k, f (2 * k + 1) = 0) →
      natSum f (2 * n) = natSum (fun s => f (2 * s)) n := by
    intro f n hodd
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, natSum, natSum, ih, hodd k, Nat.add_zero, natSum]
  have hv : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  -- Sum over k < 2*m - 1; note odd k have dyck k 0 = 0!
  have hlen : 2 * m - 1 + 1 = 2 * m := by omega
  -- Actually natSum has length 2*m - 1 = 2*(m-1) + 1, so we can extend by 1 term (k = 2*m - 1, which is odd, dyck (2*m-1) 0 = 0!)
  have hext : ∀ f : Nat → Nat, f (2 * m - 1) = 0 →
      natSum f (2 * m - 1) = natSum f (2 * m) := by
    intro f hf
    have hsum : natSum f ((2 * m - 1) + 1) = natSum f (2 * m - 1) + f (2 * m - 1) := rfl
    rw [hlen, hf, Nat.add_zero] at hsum
    exact hsum.symm
  rw [hext]
  · rw [heven _ m]
    · apply natSum_congr; intro s hs
      have hsub1 : 2 * m - 1 - (2 * s + 1) = 2 * (m - (s + 1)) := by omega
      have hsub2 : a - 1 - (2 * s + 1) = a - 2 * (s + 1) := by omega
      have hcond : (2 * s + 1 ≤ a - 1) ↔ (2 * (s + 1) ≤ a) := by omega
      rw [hsub1, hsub2, ← Nat.mul_add]
      unfold catalan
      by_cases hc : 2 * (s + 1) ≤ a
      · have hc' : 2 * s + 1 ≤ a - 1 := by omega
        simp [hc, hc']
      · have hc' : ¬ (2 * s + 1 ≤ a - 1) := by omega
        simp [hc, hc']
    · intro k
      rw [dyck_parity (2 * k + 1) 0 (by omega), Nat.zero_mul, Nat.zero_mul]
  · rw [dyck_parity (2 * m - 1) 0 (by omega), Nat.zero_mul, Nat.zero_mul]

/-- Partial Catalan convolution S(m, j) = sum_{r=0}^{j-1} C_r * C_{m-1-r}. -/
def catPartial (m j : Nat) : Nat :=
  natSum (fun r => catalan r * catalan (m - 1 - r)) j

/-- Key 3-line inductive Catalan convolution identity:
    sum_{s=0}^{k-j} C_s * S(k - s, j) = C_k for 1 <= j <= k. -/
theorem catalan_conv_const (k j : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    natSum (fun s => catalan s * catPartial (k - s) j) (k + 1 - j) = catalan k := by
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero =>
      -- Base case j = 1: sum_{s=0}^{k-1} C_s * (C_0 * C_{k-s-1}) = C_k
      have hlen : k + 1 - 1 = k := by omega
      rw [hlen]
      cases k with
      | zero => omega
      | succ k' =>
        rw [catalan_succ]
        apply natSum_congr; intro s hs
        unfold catPartial
        simp only [natSum, Nat.zero_add, catalan_zero, Nat.one_mul]
        have : k' + 1 - s - 1 - 0 = k' - s := by omega
        rw [this]
    | succ j'' =>
      -- Step j' = j'' + 1 -> j' + 1 = j'' + 2 <= k
      have hih := ih (by omega) (by omega)
      -- Split natSum over s = 0 .. k - (j'' + 2) vs s = 0 .. k - (j'' + 1)
      have hlen1 : k + 1 - (j'' + 1) = (k + 1 - (j'' + 2)) + 1 := by omega
      rw [hlen1, natSum] at hih
      -- On LHS, each catPartial (k - s) (j'' + 2) = catPartial (k - s) (j'' + 1) + C_{j''+1} * C_{k - s - 1 - (j''+1)}
      have hstep :
          natSum (fun s => catalan s * catPartial (k - s) (j'' + 2)) (k + 1 - (j'' + 2)) =
          natSum (fun s => catalan s * catPartial (k - s) (j'' + 1)) (k + 1 - (j'' + 2)) +
          catalan (j'' + 1) * catalan (k - (j'' + 1)) := by
        have hsplit :
            natSum (fun s => catalan s * catPartial (k - s) (j'' + 2)) (k + 1 - (j'' + 2)) =
            natSum (fun s => catalan s * catPartial (k - s) (j'' + 1) +
                             catalan s * (catalan (j'' + 1) * catalan (k - s - 1 - (j'' + 1))))
                   (k + 1 - (j'' + 2)) := by
          apply natSum_congr; intro s hs
          unfold catPartial
          rw [natSum, Nat.mul_add]
        rw [hsplit, natSum_add]
        congr 1
        have hrem : k - (j'' + 1) = (k - (j'' + 2)) + 1 := by omega
        rw [hrem, catalan_succ (k - (j'' + 2))]
        have hlen2 : k + 1 - (j'' + 2) = (k - (j'' + 2)) + 1 := by omega
        rw [hlen2, ← natSum_mul_left]
        apply natSum_congr; intro s hs
        have heq : k - s - 1 - (j'' + 1) = k - (j'' + 2) - s := by omega
        rw [heq, ← Nat.mul_assoc, Nat.mul_comm (catalan s) (catalan (j'' + 1)), Nat.mul_assoc]
      have hdrop : catalan (k + 1 - (j'' + 2)) * catPartial (k - (k + 1 - (j'' + 2))) (j'' + 1) =
          catalan (j'' + 1) * catalan (k - (j'' + 1)) := by
        have e1 : k + 1 - (j'' + 2) = k - (j'' + 1) := by omega
        have e2 : k - (k - (j'' + 1)) = j'' + 1 := by omega
        rw [e1, e2]
        have hcat : catPartial (j'' + 1) (j'' + 1) = catalan (j'' + 1) := by
          unfold catPartial
          rw [catalan_succ]
          apply natSum_congr; intro r hr
          have : j'' + 1 - 1 - r = j'' - r := by omega
          rw [this]
        rw [hcat, Nat.mul_comm]
      rw [hstep, ← hdrop, hih]

/-- Closed-form formula for bridgeCount (2*m) 0 a:
    for m >= 1 and 1 <= j <= m, bridgeCount (2*m) 0 (2*j - 1) = bridgeCount (2*m) 0 (2*j) = catPartial m j. -/
def bridgeClosed (m a : Nat) : Nat :=
  if m = 0 then (if a = 0 then 1 else 0)
  else if a = 0 ∨ 2 * m < a then 0
  else catPartial m ((a + 1) / 2)

theorem bridgeCount_eq_closed (m : Nat) :
    ∀ a, bridgeCount (2 * m) 0 a = bridgeClosed m a := by
  -- Strong induction on m
  suffices hstrong : ∀ M m, m ≤ M → ∀ a, bridgeCount (2 * m) 0 a = bridgeClosed m a from
    fun a => hstrong m m (Nat.le_refl m) a
  intro M
  induction M with
  | zero =>
    intro m hm a
    have hm0 : m = 0 := by omega
    subst hm0
    simp [bridgeCount, bridgeClosed]
  | succ M' ih =>
    intro m hm a
    by_cases hm0 : m = 0
    · subst hm0; simp [bridgeCount, bridgeClosed]
    · by_cases ha0 : a = 0
      · subst ha0
        have hm1 : 2 * m = (2 * m - 1) + 1 := by omega
        rw [hm1]; simp [bridgeCount, bridgeClosed, hm0]
      · by_cases hagt : 2 * m < a
        · rw [bridgeCount_eq_zero_of_gt hagt]
          simp [bridgeClosed, hm0, ha0, hagt]
        · rw [bridgeCount_zero_renewal m a (by omega) (by omega)]
          have hih_use : ∀ s, s < m → ∀ b, bridgeCount (2 * (m - (s + 1))) 0 b = bridgeClosed (m - (s + 1)) b :=
            fun s hs b => ih (m - (s + 1)) (by omega) b
          -- Rewrite using IH
          have hrew :
              natSum (fun s => catalan s *
                ((if 2 * (s + 1) ≤ a then bridgeCount (2 * (m - (s + 1))) 0 (a - 2 * (s + 1)) else 0) +
                 bridgeCount (2 * (m - (s + 1))) 0 (a - 1))) m =
              natSum (fun s => catalan s *
                (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) m +
              natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) m := by
            rw [← natSum_add]
            apply natSum_congr; intro s hs
            rw [hih_use s hs (a - 2 * (s + 1)), hih_use s hs (a - 1), Nat.mul_add]
          rw [hrew]
          let j := (a + 1) / 2
          have hj1 : 1 ≤ j := by omega
          have hjm : j ≤ m := by omega
          -- Evaluate first sum: sum_{s=0}^{m-1} C_s * [2(s+1) <= a] * bridgeClosed (m-s-1) (a - 2(s+1))
          -- For 0 <= s < j - 1: bridgeClosed (m-s-1) (a - 2(s+1)) = catPartial (m-s-1) (j - s - 1).
          -- Summing s = 0 .. j - 2 gives sum_{t=1}^{j-1} C_t * C_{m-1-t}!
          have hsum1 :
              natSum (fun s => catalan s *
                (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) m =
              (if j = m ∧ a = 2 * m then catalan (m - 1) else 0) +
              natSum (fun t => catalan (t + 1) * catalan (m - 1 - (t + 1))) (j - 1) := by
            -- Split into s < j - 1 and s >= j - 1
            have h1 :
                natSum (fun s => catalan s *
                  (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) (j - 1) =
                natSum (fun t => catalan (t + 1) * catalan (m - 1 - (t + 1))) (j - 1) := by
              -- Double sum identity: sum_{s=0}^{j-2} C_s * sum_{r=0}^{j-s-2} C_r * C_{m-s-2-r}
              -- = sum_{t=0}^{j-2} (sum_{s=0}^t C_s * C_{t-s}) * C_{m-2-t} = sum_{t=0}^{j-2} C_{t+1} * C_{m-2-t}
              have hinner :
                  natSum (fun s => catalan s *
                    (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) (j - 1) =
                  natSum (fun s => natSum (fun t =>
                    if s ≤ t then catalan s * catalan (t - s) * catalan (m - 1 - (t + 1)) else 0) (j - 1)) (j - 1) := by
                apply natSum_congr; intro s hs
                have hle : 2 * (s + 1) ≤ a := by omega
                have hne1 : m - (s + 1) ≠ 0 := by omega
                have hne2 : a - 2 * (s + 1) ≠ 0 := by omega
                have hle2 : ¬ (2 * (m - (s + 1)) < a - 2 * (s + 1)) := by omega
                have hdiv : (a - 2 * (s + 1) + 1) / 2 = j - 1 - s := by omega
                simp only [hle, ↓reduceIte, bridgeClosed, hne1, hne2, hle2, or_self, hdiv]
                unfold catPartial
                rw [← natSum_mul_left]
                -- Align sum_{r < j-1-s} with sum_{t < j-1} [s <= t]
                have hshift : ∀ (g : Nat → Nat) (n p : Nat), p ≤ n →
                    natSum (fun r => g (p + r)) (n - p) =
                    natSum (fun t => if p ≤ t then g t else 0) n := by
                  intro g n p hp
                  induction n with
                  | zero =>
                    have : p = 0 := by omega
                    subst this; rfl
                  | succ n' ihn =>
                    by_cases hpn : p = n' + 1
                    · subst hpn
                      rw [Nat.sub_self]
                      change 0 = natSum (fun t => if n' + 1 ≤ t then g t else 0) (n' + 1)
                      symm
                      apply natSum_eq_zero; intro t ht
                      have h0 : ¬ (n' + 1 ≤ t) := by omega
                      simp [h0]
                    · have hsub : n' + 1 - p = (n' - p) + 1 := by omega
                      rw [hsub, natSum, ihn (by omega), natSum]
                      have hple : p ≤ n' := by omega
                      have heq : p + (n' - p) = n' := by omega
                      simp [hple, heq]
                rw [← hshift (fun t => catalan s * catalan (t - s) * catalan (m - 1 - (t + 1))) (j - 1) s (by omega)]
                apply natSum_congr; intro r hr
                have e1 : s + r - s = r := by omega
                have e2 : m - (s + 1) - 1 - r = m - 1 - (s + r + 1) := by omega
                rw [e1, e2, Nat.mul_assoc]
              rw [hinner, natSum_swap]
              apply natSum_congr; intro t ht
              -- sum_{s < j-1} [s <= t] C_s * C_{t-s} * C_{m-1-(t+1)} = C_{t+1} * C_{m-1-(t+1)}
              have htrunc : ∀ (g : Nat → Nat) (n t : Nat), t < n →
                  natSum (fun s => if s ≤ t then g s else 0) n = natSum g (t + 1) := by
                intro g n t ht
                induction n with
                | zero => omega
                | succ n' ihn =>
                  rw [natSum]
                  by_cases htn : t = n'
                  · subst htn
                    have hle : t ≤ t := Nat.le_refl t
                    simp only [hle, ↓reduceIte]
                    rw [natSum]
                    apply congrArg (· + g t)
                    apply natSum_congr; intro s hs
                    have : s ≤ t := by omega
                    simp [this]
                  · have hlt : t < n' := by omega
                    have hnot : ¬ (n' ≤ t) := by omega
                    simp only [hnot, ↓reduceIte, Nat.add_zero]
                    exact ihn hlt
              rw [htrunc _ (j - 1) t ht, natSum_mul_right, ← catalan_succ]
            -- Now add the remaining terms s = j - 1 .. m - 1
            have hsplit : m = (j - 1) + (m - (j - 1)) := by omega
            have h2 :
                natSum (fun s => catalan s *
                  (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) m =
                natSum (fun s => catalan s *
                  (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) (j - 1) +
                (if j = m ∧ a = 2 * m then catalan (m - 1) else 0) := by
              have hnat_split : ∀ (f : Nat → Nat) (p q : Nat),
                  natSum f (p + q) = natSum f p + natSum (fun i => f (p + i)) q := by
                intro f p q
                induction q with
                | zero => simp [natSum]
                | succ q' ihq => rw [Nat.add_succ, natSum, ihq, natSum]; omega
              have hsplit_eq :
                  natSum (fun s => catalan s *
                    (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) m =
                  natSum (fun s => catalan s *
                    (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) (j - 1) +
                  natSum (fun i => catalan (j - 1 + i) *
                    (if 2 * (j - 1 + i + 1) ≤ a then bridgeClosed (m - (j - 1 + i + 1)) (a - 2 * (j - 1 + i + 1)) else 0))
                    (m - (j - 1)) := by
                have htmp := hnat_split (fun s => catalan s *
                  (if 2 * (s + 1) ≤ a then bridgeClosed (m - (s + 1)) (a - 2 * (s + 1)) else 0)) (j - 1) (m - (j - 1))
                rw [← hsplit] at htmp; exact htmp
              rw [hsplit_eq]
              congr 1
              -- In the tail i = 0 .. m - j:
              -- i = 0 corresponds to s = j - 1: 2*(s+1) = 2*j.
              --   Only nonzero if a = 2*j AND m - j = 0 (i.e. j = m and a = 2*m)!
              -- i >= 1 corresponds to s >= j: 2*(s+1) >= 2*j + 2 > a, so 0!
              have hq : m - (j - 1) = (m - j) + 1 := by omega
              rw [hq, natSum_succ_shift]
              have htail0 : natSum (fun i => catalan (j - 1 + (i + 1)) *
                  (if 2 * (j - 1 + (i + 1) + 1) ≤ a then
                    bridgeClosed (m - (j - 1 + (i + 1) + 1)) (a - 2 * (j - 1 + (i + 1) + 1)) else 0)) (m - j) = 0 := by
                apply natSum_eq_zero; intro i hi
                have h0 : ¬ (2 * (j - 1 + (i + 1) + 1) ≤ a) := by omega
                simp [h0]
              rw [htail0, Nat.add_zero]
              by_cases htop : j = m ∧ a = 2 * m
              · rcases htop with ⟨hjm_eq, ham_eq⟩
                simp only [hjm_eq, ham_eq, and_self, ↓reduceIte]
                have e1 : m - 1 + 0 = m - 1 := Nat.add_zero (m - 1)
                have hle : 2 * (m - 1 + 0 + 1) ≤ 2 * m := by omega
                have e2 : m - (m - 1 + 0 + 1) = 0 := by omega
                have e3 : 2 * m - 2 * (m - 1 + 0 + 1) = 0 := by omega
                simp only [e1, hle, ↓reduceIte, e2, e3, bridgeClosed]
                simp
              · simp only [htop, ↓reduceIte]
                by_cases hle : 2 * (j - 1 + 0 + 1) ≤ a
                · have ha_eq : a = 2 * j := by omega
                  have hj_lt : j < m := by omega
                  have e2 : m - (j - 1 + 0 + 1) ≠ 0 := by omega
                  have e3 : a - 2 * (j - 1 + 0 + 1) = 0 := by omega
                  simp [hle, bridgeClosed, e2, e3]
                · simp [hle]
            rw [h2, h1, Nat.add_comm]
          -- Evaluate second sum: sum_{s=0}^{m-1} C_s * bridgeClosed (m - (s+1)) (a - 1)
          have hsum2 :
              natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) m =
              (if j = m ∧ a = 2 * m then 0 else catalan (m - 1)) := by
            by_cases htop : j = m ∧ a = 2 * m
            · rcases htop with ⟨hjm_eq, ham_eq⟩
              simp only [hjm_eq, ham_eq, and_self, ↓reduceIte]
              rw [← natSum_zero m]
              apply natSum_congr; intro s hs
              by_cases hsm : m - (s + 1) = 0
              · have ha1 : 2 * m - 1 ≠ 0 := by omega
                simp [bridgeClosed, hsm, ha1]
              · have hgt : 2 * (m - (s + 1)) < 2 * m - 1 := by omega
                simp [bridgeClosed, hsm, hgt]
            · simp only [htop, ↓reduceIte]
              by_cases ha1 : a = 1
              · -- a - 1 = 0: only s = m - 1 contributes C_{m-1} * 1
                have hm1 : m = (m - 1) + 1 := by omega
                have hsplit_last :
                    natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) m =
                    natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) (m - 1) +
                    catalan (m - 1) * bridgeClosed (m - m) (a - 1) := by
                  have htmp : natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) ((m - 1) + 1) =
                      natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) (m - 1) +
                      catalan (m - 1) * bridgeClosed (m - (m - 1 + 1)) (a - 1) := rfl
                  rw [← hm1] at htmp; exact htmp
                rw [hsplit_last]
                have hprev : natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) (m - 1) = 0 := by
                  rw [← natSum_zero (m - 1)]
                  apply natSum_congr; intro s hs
                  have hne : m - (s + 1) ≠ 0 := by omega
                  have hz : a - 1 = 0 := by omega
                  simp [bridgeClosed, hne, hz]
                rw [hprev, Nat.zero_add]
                have e1 : m - m = 0 := Nat.sub_self m
                have e2 : a - 1 = 0 := by omega
                simp [bridgeClosed, e1, e2]
              · -- a >= 2 and not (j = m /\ a = 2*m)
                let j' := a / 2
                have hj'1 : 1 ≤ j' := by omega
                have hj'm : j' ≤ m - 1 := by omega
                -- Terms s < m - j' have m - (s+1) >= j' and 2*(m-(s+1)) >= a - 1, giving catPartial (m-1-s) j'!
                -- Terms s >= m - j' have 2*(m-(s+1)) < a - 1 (or m-(s+1) = 0 with a-1 > 0), giving 0!
                have hsplit : m = (m - j') + j' := by omega
                have hnat_split : ∀ (f : Nat → Nat) (p q : Nat),
                    natSum f (p + q) = natSum f p + natSum (fun i => f (p + i)) q := by
                  intro f p q
                  induction q with
                  | zero => simp [natSum]
                  | succ q' ihq => rw [Nat.add_succ, natSum, ihq, natSum]; omega
                have hsplit_eq :
                    natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) m =
                    natSum (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) (m - j') +
                    natSum (fun i => catalan (m - j' + i) * bridgeClosed (m - (m - j' + i + 1)) (a - 1)) j' := by
                  have htmp := hnat_split (fun s => catalan s * bridgeClosed (m - (s + 1)) (a - 1)) (m - j') j'
                  rw [← hsplit] at htmp; exact htmp
                rw [hsplit_eq]
                have htail0 : natSum (fun i => catalan (m - j' + i) *
                    bridgeClosed (m - (m - j' + i + 1)) (a - 1)) j' = 0 := by
                  rw [← natSum_zero j']
                  apply natSum_congr; intro i hi
                  by_cases h0 : m - (m - j' + i + 1) = 0
                  · have ha1' : a - 1 ≠ 0 := by omega
                    simp [bridgeClosed, h0, ha1']
                  · have hgt : 2 * (m - (m - j' + i + 1)) < a - 1 := by omega
                    simp [bridgeClosed, h0, hgt]
                rw [htail0, Nat.add_zero]
                have hconv := catalan_conv_const (m - 1) j' hj'1 hj'm
                have hlen : m - 1 + 1 - j' = m - j' := by omega
                rw [hlen] at hconv
                rw [← hconv]
                apply natSum_congr; intro s hs
                have hne1 : m - 1 - s ≠ 0 := by omega
                have hne2 : a - 1 ≠ 0 := by omega
                have hle : ¬ (2 * (m - 1 - s) < a - 1) := by omega
                have hdiv : (a - 1 + 1) / 2 = j' := by omega
                have hsub : m - (s + 1) = m - 1 - s := by omega
                rw [hsub]
                simp [bridgeClosed, hne1, hne2, hle, hdiv]
          rw [hsum1, hsum2]
          simp only [bridgeClosed, hm0, ha0, hagt, or_self, ↓reduceIte]
          change _ = catPartial m j
          unfold catPartial
          have hj_eq : j = (j - 1) + 1 := by omega
          have hcat_shift :
              natSum (fun r => catalan r * catalan (m - 1 - r)) j =
              catalan 0 * catalan (m - 1 - 0) +
              natSum (fun t => catalan (t + 1) * catalan (m - 1 - (t + 1))) (j - 1) := by
            have htmp := natSum_succ_shift (fun r => catalan r * catalan (m - 1 - r)) (j - 1)
            rw [← hj_eq] at htmp; exact htmp
          rw [hcat_shift]
          simp only [catalan_zero, Nat.one_mul, Nat.sub_zero]
          by_cases htop : j = m ∧ a = 2 * m
          · simp [htop]
          · simp [htop, Nat.add_comm]

/-! ## Section 5: Telescoping Identities, Uniformity Bounds, Wallis Monotonicity, and Finite Chebyshev -/

/-- Exact telescoping sum: sum_{k=0}^K u_k = 2 * (K + 1) * u_{K + 1}. -/
theorem centralProb_sum (K : Nat) :
    ratSum centralProb (K + 1) = 2 * ((K + 1 : Rat) * centralProb (K + 1)) := by
  induction K with
  | zero =>
    simp only [ratSum, centralProb_succ, centralProb_zero]
    grind
  | succ k ih =>
    rw [ratSum_succ, ih]
    have hs := centralProb_succ (k + 1)
    have hk : (0 : Rat) ≤ (k : Rat) := rat_natCast_nonneg k
    have hden : 2 * ((k + 1 : Nat) : Rat) + 2 ≠ 0 := by
      rw [rat_natCast_add]; grind
    rw [hs]
    simp only [rat_natCast_add] at hden ⊢
    grind

/-- Exact Catalan weighted sum: sum_{r=0}^{K-1} C_r / 4^r = 2 * (1 - u_K). -/
theorem catalan_weighted_sum (K : Nat) :
    ratSum (fun r => (catalan r : Rat) / ((4 : Rat) ^ r)) K = 2 * (1 - centralProb K) := by
  induction K with
  | zero =>
    simp only [ratSum, centralProb_zero]; grind
  | succ k ih =>
    rw [ratSum_succ, ih]
    have hcm : ((k + 1 : Nat) : Rat) * (catalan k : Rat) = (choose (2 * k) k : Rat) := by
      rw [← rat_natCast_mul, catalan_mul_succ]
    have h4ne : (4 : Rat) ^ k ≠ 0 := rat_pow_ne_zero (by grind) k
    have hk : (0 : Rat) ≤ (k : Rat) := rat_natCast_nonneg k
    have hk1 : (k : Rat) + 1 ≠ 0 := by grind
    have hcat : (catalan k : Rat) / ((4 : Rat) ^ k) = centralProb k / ((k : Rat) + 1) := by
      unfold centralProb
      simp only [rat_natCast_add] at hcm
      grind
    rw [hcat, centralProb_succ k]
    have h2k2 : 2 * (k : Rat) + 2 ≠ 0 := by grind
    grind

/-- Catalan growth bound: C_{n+1} <= 4 * C_n. -/
theorem catalan_succ_le_four (n : Nat) : catalan (n + 1) ≤ 4 * catalan n := by
  have h1 := catalan_mul_succ (n + 1)
  have h2 := catalan_mul_succ n
  have h3 := choose_central_step n
  -- (n+1)*(n+2)*C_{n+1} = (n+1)*choose(2n+2,n+1) = 2*(2n+1)*choose(2n,n) = 2*(2n+1)*(n+1)*C_n
  -- So (n+2)*C_{n+1} = (4n+2)*C_n <= 4*(n+2)*C_n!
  have hstep : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc (n + 1) * ((n + 2) * catalan (n + 1))
        = (n + 1) * choose (2 * (n + 1)) (n + 1) := by rw [h1]
      _ = 2 * (2 * n + 1) * choose (2 * n) n := h3
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [← h2]
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by grind
  have heq : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hstep
  have hle : (n + 2) * catalan (n + 1) ≤ (n + 2) * (4 * catalan n) := by
    rw [heq]
    have h4 : 2 * (2 * n + 1) ≤ (n + 2) * 4 := by omega
    calc 2 * (2 * n + 1) * catalan n
        ≤ (n + 2) * 4 * catalan n := Nat.mul_le_mul_right (catalan n) h4
      _ = (n + 2) * (4 * catalan n) := Nat.mul_assoc (n + 2) 4 (catalan n)
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos (n + 1))

theorem catalan_pow4_le (m r : Nat) (hr : r ≤ m) :
    (catalan m : Rat) / ((4 : Rat) ^ r) ≤ (catalan (m - r) : Rat) := by
  induction r generalizing m with
  | zero =>
    simp only [Nat.sub_zero, Rat.pow_zero]; grind
  | succ r' ih =>
    have hm1 : 1 ≤ m := by omega
    have hstep : (catalan m : Rat) ≤ 4 * (catalan (m - 1) : Rat) := by
      have hnat : catalan m ≤ 4 * catalan (m - 1) := by
        have hm' : m = (m - 1) + 1 := by omega
        have h := catalan_succ_le_four (m - 1)
        rw [← hm'] at h; exact h
      have hcast : (catalan m : Rat) ≤ ((4 * catalan (m - 1) : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
      simpa [rat_natCast_mul] using hcast
    have hih := ih (m - 1) (by omega)
    have hsub : m - 1 - r' = m - (r' + 1) := by omega
    rw [hsub] at hih
    have h4pos : (0 : Rat) < (4 : Rat) ^ r' := rat_pow_pos (by grind) r'
    have h4ne : (4 : Rat) ^ r' ≠ 0 := rat_pow_ne_zero (by grind) r'
    have hdiv : (catalan m : Rat) / ((4 : Rat) ^ (r' + 1)) ≤ (catalan (m - 1) : Rat) / ((4 : Rat) ^ r') := by
      rw [Rat.pow_succ]
      have hdiv_step : (catalan m : Rat) / ((4 : Rat) ^ r' * 4) =
          ((catalan m : Rat) / 4) / ((4 : Rat) ^ r') := by grind
      rw [hdiv_step, Rat.div_def, Rat.div_def]
      apply Rat.mul_le_mul_of_nonneg_right
      · grind
      · exact Rat.le_of_lt (Rat.inv_pos.mpr h4pos)
    exact Rat.le_trans hdiv hih

/-- Exact symmetry of catPartial: S(m, j) + S(m, m - j) = C_m for 0 <= j <= m. -/
theorem catPartial_symm (m j : Nat) (hm : 1 ≤ m) (hj : j ≤ m) :
    catPartial m j + catPartial m (m - j) = catalan m := by
  unfold catPartial
  have hrev : natSum (fun r => catalan r * catalan (m - 1 - r)) (m - j) =
      natSum (fun i => catalan (j + i) * catalan (m - 1 - (j + i))) (m - j) := by
    -- Reverse index r <-> (m - 1 - j) - r
    have hrev_gen : ∀ (f : Nat → Nat) (n : Nat),
        natSum f n = natSum (fun i => f (n - 1 - i)) n := by
      intro f n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [natSum, natSum_succ_shift]
        have h0 : k + 1 - 1 - 0 = k := by omega
        rw [h0, Nat.add_comm]
        apply congrArg (f k + ·)
        rw [ih]
        apply natSum_congr; intro i hi
        have : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
        rw [this]
    rw [hrev_gen _ (m - j)]
    apply natSum_congr; intro i hi
    have e1 : m - 1 - (m - j - 1 - i) = j + i := by omega
    have e2 : m - 1 - (j + i) = m - j - 1 - i := by omega
    rw [e1, e2, Nat.mul_comm]
  rw [hrev]
  have hnat_split : ∀ (f : Nat → Nat) (p q : Nat),
      natSum f (p + q) = natSum f p + natSum (fun i => f (p + i)) q := by
    intro f p q
    induction q with
    | zero => simp [natSum]
    | succ q' ihq => rw [Nat.add_succ, natSum, ihq, natSum]; omega
  rw [← hnat_split (fun r => catalan r * catalan (m - 1 - r)) j (m - j)]
  have hsum : j + (m - j) = m := by omega
  rw [hsum]
  have hm' : m = (m - 1) + 1 := by omega
  have hcat := catalan_succ (m - 1)
  rw [← hm'] at hcat
  exact hcat.symm

theorem catPartial_le_catalan (m j : Nat) (hm : 1 ≤ m) (hj : j ≤ m) :
    catPartial m j ≤ catalan m := by
  have h := catPartial_symm m j hm hj
  omega

/-- Exact lower bound: S(m, j) >= (1/2) * (1 - u_j) * C_m for all 1 <= m, j <= m. -/
theorem catPartial_lower (m j : Nat) (_hm : 1 ≤ m) (hj : j ≤ m) :
    (1 / 2 : Rat) * (1 - centralProb j) * (catalan m : Rat) ≤ (catPartial m j : Rat) := by
  have hsum := catalan_weighted_sum j
  have hgoal : (1 / 2 : Rat) * (1 - centralProb j) * (catalan m : Rat) =
      ratSum (fun r => (catalan r : Rat) * ((catalan m : Rat) / ((4 : Rat) ^ (r + 1)))) j := by
    have hmul : ratSum (fun r => (catalan r : Rat) * ((catalan m : Rat) / ((4 : Rat) ^ (r + 1)))) j =
        ((catalan m : Rat) / 4) * ratSum (fun r => (catalan r : Rat) / ((4 : Rat) ^ r)) j := by
      rw [← ratSum_mul_left]
      apply ratSum_congr; intro r hr
      rw [Rat.pow_succ]
      have h4ne : (4 : Rat) ^ r ≠ 0 := rat_pow_ne_zero (by grind) r
      grind
    rw [hmul, hsum]
    grind
  rw [hgoal]
  unfold catPartial
  rw [← ratSum_natCast]
  apply ratSum_le; intro r hr
  rw [rat_natCast_mul]
  apply Rat.mul_le_mul_of_nonneg_left
  · have hle := catalan_pow4_le m (r + 1) (by omega)
    have hsub : m - (r + 1) = m - 1 - r := by omega
    rw [hsub] at hle
    exact hle
  · exact rat_natCast_nonneg (catalan r)

/-- Exact upper bound: S(m, j) <= (1/2) * (1 + u_{m - j}) * C_m for all 1 <= m, j <= m. -/
theorem catPartial_upper (m j : Nat) (hm : 1 ≤ m) (hj : j ≤ m) :
    (catPartial m j : Rat) ≤ (1 / 2 : Rat) * (1 + centralProb (m - j)) * (catalan m : Rat) := by
  have hsym : (catPartial m j : Rat) + (catPartial m (m - j) : Rat) = (catalan m : Rat) := by
    rw [← rat_natCast_add, catPartial_symm m j hm hj]
  have hlo := catPartial_lower m (m - j) hm (by omega)
  grind

/-! ### Wallis Monotonicity Bounds on centralProb -/

theorem wallis_lower_inc (n : Nat) (hn : 1 ≤ n) :
    (n : Rat) * centralProb n ^ 2 ≤ ((n + 1 : Nat) : Rat) * centralProb (n + 1) ^ 2 := by
  rw [centralProb_succ, rat_mul_pow_two]
  have hu2 : 0 ≤ centralProb n ^ 2 := by
    have h := Rat.le_of_lt (centralProb_pos n)
    rw [rat_pow_two]; exact Rat.mul_nonneg h h
  have hn_pos : (1 : Rat) ≤ (n : Rat) := by
    have h := Rat.natCast_le_natCast.mpr hn; simpa using h
  have h2n2 : (2 * (n : Rat) + 2) ≠ 0 := by grind
  have hcoeff : (n : Rat) ≤ ((n + 1 : Nat) : Rat) * ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) ^ 2 := by
    rw [rat_natCast_add, rat_pow_two]
    have hnum_pos : (0 : Rat) < (2 * (n : Rat) + 2) * (2 * (n : Rat) + 2) :=
      Rat.mul_pos (by grind) (by grind)
    have hdiff : ((n : Rat) + 1) * (2 * (n : Rat) + 1) * (2 * (n : Rat) + 1) -
        (n : Rat) * (2 * (n : Rat) + 2) * (2 * (n : Rat) + 2) = (n : Rat) + 1 := by grind
    have hge : (n : Rat) * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2)) ≤
        ((n : Rat) + 1) * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)) := by grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt (Rat.inv_pos.mpr hnum_pos))
    have hL : (n : Rat) * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2)) *
        ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2))⁻¹ = (n : Rat) := by grind
    have hR : ((n : Rat) + 1) * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)) *
        ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2))⁻¹ =
        ((n : Rat) + 1) * (((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) *
        ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2))) := by grind
    rw [hL, hR] at hdiv
    exact hdiv
  calc (n : Rat) * centralProb n ^ 2
      ≤ (((n + 1 : Nat) : Rat) * ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) ^ 2) * centralProb n ^ 2 :=
        Rat.mul_le_mul_of_nonneg_right hcoeff hu2
    _ = ((n + 1 : Nat) : Rat) * (((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) ^ 2 * centralProb n ^ 2) := by
        grind

theorem wallis_upper_dec (n : Nat) :
    (((n + 1 : Nat) : Rat) + 1 / 2) * centralProb (n + 1) ^ 2 ≤
    ((n : Rat) + 1 / 2) * centralProb n ^ 2 := by
  rw [centralProb_succ, rat_mul_pow_two]
  have hu2 : 0 ≤ centralProb n ^ 2 := by
    have h := Rat.le_of_lt (centralProb_pos n)
    rw [rat_pow_two]; exact Rat.mul_nonneg h h
  have hn_nn : (0 : Rat) ≤ (n : Rat) := rat_natCast_nonneg n
  have h2n2 : (2 * (n : Rat) + 2) ≠ 0 := by grind
  have hcoeff : (((n + 1 : Nat) : Rat) + 1 / 2) * ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) ^ 2 ≤
      (n : Rat) + 1 / 2 := by
    rw [rat_natCast_add, rat_pow_two]
    have hden_pos : (0 : Rat) < (2 * (n : Rat) + 2) * (2 * (n : Rat) + 2) :=
      Rat.mul_pos (by grind) (by grind)
    have hle : ((n : Rat) + 1 + 1 / 2) * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)) ≤
        ((n : Rat) + 1 / 2) * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2)) := by
      have hdiff : ((n : Rat) + 1 / 2) * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2)) -
          ((n : Rat) + 1 + 1 / 2) * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)) =
          (n : Rat) + 1 / 2 := by grind
      grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
    have hL : ((n : Rat) + 1 + 1 / 2) * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 1)) *
        ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2))⁻¹ =
        ((n : Rat) + 1 + 1 / 2) * (((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) *
        ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2))) := by grind
    have hR : ((n : Rat) + 1 / 2) * ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2)) *
        ((2 * (n : Rat) + 2) * (2 * (n : Rat) + 2))⁻¹ = (n : Rat) + 1 / 2 := by grind
    rw [hL, hR] at hdiv
    exact hdiv
  calc (((n + 1 : Nat) : Rat) + 1 / 2) * (((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) ^ 2 * centralProb n ^ 2)
      = ((((n + 1 : Nat) : Rat) + 1 / 2) * ((2 * (n : Rat) + 1) / (2 * (n : Rat) + 2)) ^ 2) * centralProb n ^ 2 := by
        grind
    _ ≤ ((n : Rat) + 1 / 2) * centralProb n ^ 2 := Rat.mul_le_mul_of_nonneg_right hcoeff hu2

theorem wallis_lower_le_upper (m N : Nat) (hm : 1 ≤ m) :
    (m : Rat) * centralProb m ^ 2 ≤ ((N : Rat) + 1 / 2) * centralProb N ^ 2 := by
  have hmono_inc : ∀ (a b : Nat), 1 ≤ a → a ≤ b → (a : Rat) * centralProb a ^ 2 ≤ (b : Rat) * centralProb b ^ 2 := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ b' ih =>
      by_cases h : a = b' + 1
      · subst h; exact Rat.le_refl
      · exact Rat.le_trans (ih (by omega)) (wallis_lower_inc b' (by omega))
  have hmono_dec : ∀ (a b : Nat), a ≤ b →
      ((b : Rat) + 1 / 2) * centralProb b ^ 2 ≤ ((a : Rat) + 1 / 2) * centralProb a ^ 2 := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Rat.le_refl
    | succ b' ih =>
      by_cases h : a = b' + 1
      · subst h; exact Rat.le_refl
      · exact Rat.le_trans (wallis_upper_dec b') (ih (by omega))
  let M := max m N
  have h1 : (m : Rat) * centralProb m ^ 2 ≤ (M : Rat) * centralProb M ^ 2 :=
    hmono_inc m M hm (Nat.le_max_left m N)
  have h2 : (M : Rat) * centralProb M ^ 2 ≤ ((M : Rat) + 1 / 2) * centralProb M ^ 2 := by
    have hu2 : 0 ≤ centralProb M ^ 2 := by
      have h := Rat.le_of_lt (centralProb_pos M)
      rw [rat_pow_two]; exact Rat.mul_nonneg h h
    have : (M : Rat) ≤ (M : Rat) + 1 / 2 := by grind
    exact Rat.mul_le_mul_of_nonneg_right this hu2
  have h3 : ((M : Rat) + 1 / 2) * centralProb M ^ 2 ≤ ((N : Rat) + 1 / 2) * centralProb N ^ 2 :=
    hmono_dec N M (Nat.le_max_right m N)
  exact Rat.le_trans (Rat.le_trans h1 h2) h3

theorem centralProb_sq_le (n : Nat) :
    centralProb n ^ 2 ≤ 1 / (2 * (n : Rat) + 1) := by
  have hdec : ∀ (k : Nat), ((k : Rat) + 1 / 2) * centralProb k ^ 2 ≤ 1 / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [centralProb_zero, rat_pow_two]; grind
    | succ k' ih =>
      exact Rat.le_trans (wallis_upper_dec k') ih
  have h := hdec n
  have hn : (0 : Rat) ≤ (n : Rat) := rat_natCast_nonneg n
  have hpos : (0 : Rat) < (n : Rat) + 1 / 2 := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
  have hL : ((n : Rat) + 1 / 2) * centralProb n ^ 2 * ((n : Rat) + 1 / 2)⁻¹ = centralProb n ^ 2 := by grind
  have hR : (1 / 2 : Rat) * ((n : Rat) + 1 / 2)⁻¹ = 1 / (2 * (n : Rat) + 1) := by grind
  rw [hL, hR] at hmul
  exact hmul

theorem centralProb_sq_ge (n : Nat) (hn : 1 ≤ n) :
    1 / (4 * (n : Rat)) ≤ centralProb n ^ 2 := by
  have hinc : ∀ (k : Nat), 1 ≤ k → (1 / 4 : Rat) ≤ (k : Rat) * centralProb k ^ 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        simp only [centralProb_succ, centralProb_zero, rat_pow_two]; grind
      | succ k'' =>
        exact Rat.le_trans (ih (by omega)) (wallis_lower_inc (k'' + 1) (by omega))
  have h := hinc n hn
  have hn_pos : (0 : Rat) < (n : Rat) := by
    have := Rat.natCast_le_natCast.mpr hn; grind
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
  have hL : (1 / 4 : Rat) * (n : Rat)⁻¹ = 1 / (4 * (n : Rat)) := by grind
  have hR : (n : Rat) * centralProb n ^ 2 * (n : Rat)⁻¹ = centralProb n ^ 2 := by grind
  rw [hL, hR] at hmul
  exact hmul

theorem centralProb_ratio_sq_le (m N : Nat) (hm : 1 ≤ m) :
    (centralProb m / centralProb N) ^ 2 ≤ ((N : Rat) + 1 / 2) / (m : Rat) := by
  have h := wallis_lower_le_upper m N hm
  have hm_pos : (0 : Rat) < (m : Rat) := by
    have := Rat.natCast_le_natCast.mpr hm; grind
  have huN_pos : 0 < centralProb N ^ 2 := by
    have := centralProb_pos N; rw [rat_pow_two]; exact Rat.mul_pos this this
  have hden_pos : 0 < (m : Rat) * centralProb N ^ 2 := Rat.mul_pos hm_pos huN_pos
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
  have hL : (m : Rat) * centralProb m ^ 2 * ((m : Rat) * centralProb N ^ 2)⁻¹ =
      (centralProb m / centralProb N) ^ 2 := by
    have h1 : (m : Rat) ≠ 0 := by grind
    have h2 : centralProb N ≠ 0 := by have := centralProb_pos N; grind
    rw [rat_pow_two, rat_pow_two, rat_pow_two]
    grind
  have hR : ((N : Rat) + 1 / 2) * centralProb N ^ 2 * ((m : Rat) * centralProb N ^ 2)⁻¹ =
      ((N : Rat) + 1 / 2) / (m : Rat) := by
    have h1 : (m : Rat) ≠ 0 := by grind
    have h2 : centralProb N ^ 2 ≠ 0 := by grind
    grind
  rw [hL, hR] at hmul
  exact hmul

theorem centralProb_ratio_sq_ge (m N : Nat) (hN : 1 ≤ N) :
    (N : Rat) / ((m : Rat) + 1 / 2) ≤ (centralProb m / centralProb N) ^ 2 := by
  have h := wallis_lower_le_upper N m hN
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
  have hm_pos : (0 : Rat) < (m : Rat) + 1 / 2 := by grind
  have huN_pos : 0 < centralProb N ^ 2 := by
    have := centralProb_pos N; rw [rat_pow_two]; exact Rat.mul_pos this this
  have hden_pos : 0 < ((m : Rat) + 1 / 2) * centralProb N ^ 2 := Rat.mul_pos hm_pos huN_pos
  have hmul := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
  have hL : (N : Rat) * centralProb N ^ 2 * (((m : Rat) + 1 / 2) * centralProb N ^ 2)⁻¹ =
      (N : Rat) / ((m : Rat) + 1 / 2) := by
    have h1 : (m : Rat) + 1 / 2 ≠ 0 := by grind
    have h2 : centralProb N ^ 2 ≠ 0 := by grind
    grind
  have hR : ((m : Rat) + 1 / 2) * centralProb m ^ 2 * (((m : Rat) + 1 / 2) * centralProb N ^ 2)⁻¹ =
      (centralProb m / centralProb N) ^ 2 := by
    have h1 : (m : Rat) + 1 / 2 ≠ 0 := by grind
    have h2 : centralProb N ≠ 0 := by have := centralProb_pos N; grind
    rw [rat_pow_two, rat_pow_two, rat_pow_two]
    grind
  rw [hL, hR] at hmul
  exact hmul

/-! ### Exact Finite NegBin-Binomial Identity and Finite Binomial Chebyshev Inequality -/

def binomProb (n j : Nat) : Rat :=
  (choose n j : Rat) / ((2 : Rat) ^ n)

def negBinProb (r a : Nat) : Rat :=
  (choose (a + r) a : Rat) / ((2 : Rat) ^ (a + r + 1))

theorem binomProb_nonneg (n j : Nat) : 0 ≤ binomProb n j :=
  rat_div_nonneg (rat_natCast_nonneg _) (rat_pow_pos (by grind) n)

theorem negBinProb_nonneg (r a : Nat) : 0 ≤ negBinProb r a :=
  rat_div_nonneg (rat_natCast_nonneg _) (rat_pow_pos (by grind) _)

theorem binomProb_succ (n j : Nat) :
    binomProb (n + 1) (j + 1) = (1 / 2 : Rat) * (binomProb n j + binomProb n (j + 1)) := by
  unfold binomProb
  rw [choose, rat_natCast_add, Rat.pow_succ]
  have h2ne : (2 : Rat) ^ n ≠ 0 := rat_pow_ne_zero (by grind) n
  grind

theorem binom_sum_one (n : Nat) : ratSum (binomProb n) (n + 1) = 1 := by
  induction n with
  | zero =>
    simp only [ratSum, binomProb, choose_zero_right, Rat.pow_zero]; grind
  | succ k ih =>
    rw [ratSum_succ_shift]
    have h0 : binomProb (k + 1) 0 = (1 / 2 : Rat) * binomProb k 0 := by
      unfold binomProb; simp only [choose_zero_right, Rat.pow_succ]
      have h2ne : (2 : Rat) ^ k ≠ 0 := rat_pow_ne_zero (by grind) k
      grind
    have hrest : ratSum (fun i => binomProb (k + 1) (i + 1)) (k + 1) =
        (1 / 2 : Rat) * ratSum (binomProb k) (k + 1) +
        (1 / 2 : Rat) * ratSum (fun i => binomProb k (i + 1)) (k + 1) := by
      rw [← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_add]
      apply ratSum_congr; intro i hi
      rw [binomProb_succ]; grind
    rw [h0, hrest]
    have hshift : ratSum (fun i => binomProb k (i + 1)) (k + 1) =
        ratSum (binomProb k) (k + 1) - binomProb k 0 := by
      have h1 := ratSum_succ_shift (binomProb k) k
      have htop : binomProb k (k + 1) = 0 := by
        unfold binomProb; rw [choose_eq_zero_of_lt (Nat.lt_succ_self k)]; grind
      rw [ratSum_succ _ k, htop, Rat.add_zero]
      grind
    rw [hshift, ih]
    grind

/-- Exact finite identity: sum_{a=0}^B NegBin(r+1, 1/2)(a) = P(Bin(B + r + 1, 1/2) >= r + 1). -/
theorem negBin_eq_binom_tail (r B : Nat) :
    ratSum (negBinProb r) (B + 1) =
    ratSum (fun j => if r + 1 ≤ j then binomProb (B + r + 1) j else 0) (B + r + 2) := by
  induction B with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
    have hL : ratSum (negBinProb r) 1 = negBinProb r 0 := by
      simp only [ratSum]; grind
    rw [hL, ratSum_succ _ (r + 1)]
    have htail : ratSum (fun j => if r + 1 ≤ j then binomProb (r + 1) j else 0) (r + 1) = 0 := by
      apply ratSum_eq_zero; intro j hj
      have hlt : ¬ (r + 1 ≤ j) := by omega
      simp [hlt]
    rw [htail, Rat.zero_add]
    have hle : r + 1 ≤ r + 1 := Nat.le_refl (r + 1)
    simp only [hle, ↓reduceIte]
    unfold negBinProb binomProb
    simp [choose_zero_right, choose_self]
  | succ b ih =>
    rw [ratSum_succ, ih]
    -- On RHS, let n = b + r + 1; expand binomProb (n + 1) j for j >= r + 1
    let n := b + r + 1
    have hn_eq : b + 1 + r + 1 = n + 1 := by omega
    have hn_eq2 : b + 1 + r + 2 = n + 2 := by omega
    rw [hn_eq, hn_eq2]
    have hstep :
        ratSum (fun j => if r + 1 ≤ j then binomProb (n + 1) j else 0) (n + 2) =
        ratSum (fun j => if r + 1 ≤ j then binomProb n j else 0) (n + 1) +
        (1 / 2 : Rat) * binomProb n r := by
      rw [ratSum_succ_shift (n := n + 1)]
      have h0 : ¬ (r + 1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, Rat.zero_add]
      have h1 :
          ratSum (fun i => if r + 1 ≤ i + 1 then binomProb (n + 1) (i + 1) else 0) (n + 1) =
          (1 / 2 : Rat) * ratSum (fun i => if r ≤ i then binomProb n i else 0) (n + 1) +
          (1 / 2 : Rat) * ratSum (fun i => if r + 1 ≤ i + 1 then binomProb n (i + 1) else 0) (n + 1) := by
        rw [← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_add]
        apply ratSum_congr; intro i hi
        by_cases hri : r ≤ i
        · have hri' : r + 1 ≤ i + 1 := by omega
          simp only [hri, hri', ↓reduceIte, binomProb_succ]; grind
        · have hri' : ¬ (r + 1 ≤ i + 1) := by omega
          simp only [hri, hri', ↓reduceIte]; grind
      rw [h1]
      -- First sum: [r <= i] = [i = r] + [r + 1 <= i]
      have hA : ratSum (fun i => if r ≤ i then binomProb n i else 0) (n + 1) =
          binomProb n r + ratSum (fun i => if r + 1 ≤ i then binomProb n i else 0) (n + 1) := by
        have hpt : ratSum (fun i => if r ≤ i then binomProb n i else 0) (n + 1) =
            ratSum (fun i => (if i = r then binomProb n r else 0) +
                             (if r + 1 ≤ i then binomProb n i else 0)) (n + 1) := by
          apply ratSum_congr; intro i hi
          by_cases hir : i = r
          · rw [hir]
            have h1 : r ≤ r := Nat.le_refl r
            have h2 : ¬ (r + 1 ≤ r) := by omega
            simp only [h1, h2, ↓reduceIte]; grind
          · by_cases hlt : r ≤ i
            · have h2 : r + 1 ≤ i := by omega
              simp only [hir, hlt, h2, ↓reduceIte]; grind
            · have h2 : ¬ (r + 1 ≤ i) := by omega
              simp only [hir, hlt, h2, ↓reduceIte]; grind
        rw [hpt, ratSum_add]
        congr 1
        have hkronecker : ∀ (m k : Nat) (v : Rat), k < m →
            ratSum (fun i => if i = k then v else 0) m = v := by
          intro m k v hkm
          induction m with
          | zero => omega
          | succ m' ihm =>
            rw [ratSum_succ]
            by_cases h : m' = k
            · subst h
              have hz : ratSum (fun i => if i = m' then v else 0) m' = 0 := by
                apply ratSum_eq_zero; intro i hi
                have : i ≠ m' := by omega
                simp [this]
              simp only [hz, ↓reduceIte]; grind
            · simp only [h, ↓reduceIte, Rat.add_zero]
              exact ihm (by omega)
        exact hkronecker (n + 1) r (binomProb n r) (by omega)
      -- Second sum: shift i + 1 -> j, top term binomProb n (n+1) = 0
      have hB : ratSum (fun i => if r + 1 ≤ i + 1 then binomProb n (i + 1) else 0) (n + 1) =
          ratSum (fun j => if r + 1 ≤ j then binomProb n j else 0) (n + 1) := by
        have htop : (if r + 1 ≤ n + 1 then binomProb n (n + 1) else 0) = 0 := by
          unfold binomProb; rw [choose_eq_zero_of_lt (Nat.lt_succ_self n)]
          split <;> grind
        rw [ratSum_succ _ n, htop, Rat.add_zero]
        rw [ratSum_succ_shift (n := n)]
        have h0' : ¬ (r + 1 ≤ 0) := by omega
        simp only [h0', ↓reduceIte, Rat.zero_add]
      rw [hA, hB]
      grind
    rw [hstep]
    congr 1
    unfold negBinProb binomProb
    have hsym : choose (b + 1 + r) (b + 1) = choose n r := by
      have hn' : b + 1 + r = n := by omega
      rw [hn']
      have h := choose_symm (n := n) (k := b + 1) (by omega)
      have hsub : n - (b + 1) = r := by omega
      rw [hsub] at h; exact h
    rw [hsym]
    have hexp : b + 1 + r + 1 = n + 1 := by omega
    rw [hexp, Rat.pow_succ]
    have h2ne : (2 : Rat) ^ n ≠ 0 := rat_pow_ne_zero (by grind) n
    grind

theorem negBin_sum_le_one (r B : Nat) : ratSum (negBinProb r) (B + 1) ≤ 1 := by
  rw [negBin_eq_binom_tail]
  rw [← binom_sum_one (B + r + 1)]
  apply ratSum_le; intro j hj
  by_cases h : r + 1 ≤ j
  · simp only [h, ↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]; exact binomProb_nonneg _ _

/-- Exact Binomial variance: sum_{j=0}^n (j - n/2)^2 * binomProb n j = n / 4. -/
theorem binom_variance (n : Nat) :
    ratSum (fun j => ((j : Rat) - (n : Rat) / 2) ^ 2 * binomProb n j) (n + 1) = (n : Rat) / 4 := by
  induction n with
  | zero =>
    simp only [ratSum, binomProb, choose_zero_right, Rat.pow_zero, rat_pow_two]; grind
  | succ k ih =>
    rw [ratSum_succ_shift]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    have hb0 : binomProb (k + 1) 0 = (1 / 2 : Rat) * binomProb k 0 := by
      unfold binomProb; simp only [choose_zero_right, Rat.pow_succ]
      have h2ne : (2 : Rat) ^ k ≠ 0 := rat_pow_ne_zero (by grind) k
      grind
    have hrest :
        ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb (k + 1) (i + 1)) (k + 1) =
        (1 / 2 : Rat) * ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k i) (k + 1) +
        (1 / 2 : Rat) * ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k (i + 1)) (k + 1) := by
      rw [← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_add]
      apply ratSum_congr; intro i hi
      rw [binomProb_succ]; grind
    rw [hb0, hrest]
    have hsecond :
        ((0 : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * ((1 / 2 : Rat) * binomProb k 0) +
        (1 / 2 : Rat) * ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k (i + 1)) (k + 1) =
        (1 / 2 : Rat) * ratSum (fun j => ((j : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k j) (k + 1) := by
      have htop : (((k + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k (k + 1) = 0 := by
        unfold binomProb; rw [choose_eq_zero_of_lt (Nat.lt_succ_self k)]; grind
      rw [ratSum_succ _ k, htop, Rat.add_zero]
      rw [ratSum_succ_shift (f := fun j => ((j : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k j) k]
      grind
    have hcomb :
        (((0 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * ((1 / 2 : Rat) * binomProb k 0) +
        ((1 / 2 : Rat) * ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k i) (k + 1) +
         (1 / 2 : Rat) * ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k (i + 1)) (k + 1)) =
        (1 / 2 : Rat) * ratSum (fun i => (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k i) (k + 1) +
        (1 / 2 : Rat) * ratSum (fun j => ((j : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k j) (k + 1) := by
      rw [h0, ← hsecond]; grind
    rw [hcomb, ← Rat.mul_add, ← ratSum_add]
    have hpoint :
        ratSum (fun i =>
          (((i + 1 : Nat) : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k i +
          ((i : Rat) - ((k + 1 : Nat) : Rat) / 2) ^ 2 * binomProb k i) (k + 1) =
        2 * ratSum (fun i => ((i : Rat) - (k : Rat) / 2) ^ 2 * binomProb k i) (k + 1) +
        (1 / 2 : Rat) * ratSum (binomProb k) (k + 1) := by
      rw [← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_add]
      apply ratSum_congr; intro i hi
      simp only [rat_natCast_add, rat_pow_two]
      grind
    rw [hpoint, ih, binom_sum_one, rat_natCast_add]
    grind

/-- Finite Binomial Chebyshev upper tail: P(Bin(n, 1/2) >= n/2 + d) <= n / (4 * d^2). -/
theorem binom_chebyshev_upper (n : Nat) (d : Rat) (hd : 0 < d) :
    ratSum (fun j => if (n : Rat) / 2 + d ≤ (j : Rat) then binomProb n j else 0) (n + 1) ≤
    (n : Rat) / (4 * d ^ 2) := by
  have hd2 : 0 < d ^ 2 := by rw [rat_pow_two]; exact Rat.mul_pos hd hd
  have h1 : d ^ 2 * ratSum (fun j => if (n : Rat) / 2 + d ≤ (j : Rat) then binomProb n j else 0) (n + 1) ≤
      (n : Rat) / 4 := by
    rw [← binom_variance n, ← ratSum_mul_left]
    apply ratSum_le; intro j hj
    by_cases hc : (n : Rat) / 2 + d ≤ (j : Rat)
    · simp only [hc, ↓reduceIte]
      apply Rat.mul_le_mul_of_nonneg_right _ (binomProb_nonneg n j)
      have hsub : d ≤ (j : Rat) - (n : Rat) / 2 := by grind
      rw [rat_pow_two, rat_pow_two]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsub (Rat.le_of_lt hd))
                         (Rat.mul_le_mul_of_nonneg_right hsub (by grind))
    · simp only [hc, ↓reduceIte, Rat.mul_zero]
      have hsq : 0 ≤ ((j : Rat) - (n : Rat) / 2) ^ 2 := by
        rw [rat_pow_two]
        by_cases hs : 0 ≤ (j : Rat) - (n : Rat) / 2
        · exact Rat.mul_nonneg hs hs
        · have hneg : 0 ≤ -((j : Rat) - (n : Rat) / 2) := by grind
          have := Rat.mul_nonneg hneg hneg
          grind
      exact Rat.mul_nonneg hsq (binomProb_nonneg n j)
  have hmul := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hd2))
  have hL : d ^ 2 * ratSum (fun j => if (n : Rat) / 2 + d ≤ (j : Rat) then binomProb n j else 0) (n + 1) *
      (d ^ 2)⁻¹ = ratSum (fun j => if (n : Rat) / 2 + d ≤ (j : Rat) then binomProb n j else 0) (n + 1) := by
    have : d ^ 2 ≠ 0 := by grind
    grind
  have hR : ((n : Rat) / 4) * (d ^ 2)⁻¹ = (n : Rat) / (4 * d ^ 2) := by
    have : d ^ 2 ≠ 0 := by grind
    grind
  rw [hL, hR] at hmul
  exact hmul

/-- Finite Binomial Chebyshev lower tail: P(Bin(n, 1/2) <= n/2 - d) <= n / (4 * d^2). -/
theorem binom_chebyshev_lower (n : Nat) (d : Rat) (hd : 0 < d) :
    ratSum (fun j => if (j : Rat) ≤ (n : Rat) / 2 - d then binomProb n j else 0) (n + 1) ≤
    (n : Rat) / (4 * d ^ 2) := by
  have hd2 : 0 < d ^ 2 := by rw [rat_pow_two]; exact Rat.mul_pos hd hd
  have h1 : d ^ 2 * ratSum (fun j => if (j : Rat) ≤ (n : Rat) / 2 - d then binomProb n j else 0) (n + 1) ≤
      (n : Rat) / 4 := by
    rw [← binom_variance n, ← ratSum_mul_left]
    apply ratSum_le; intro j hj
    by_cases hc : (j : Rat) ≤ (n : Rat) / 2 - d
    · simp only [hc, ↓reduceIte]
      apply Rat.mul_le_mul_of_nonneg_right _ (binomProb_nonneg n j)
      have hsub : d ≤ (n : Rat) / 2 - (j : Rat) := by grind
      rw [rat_pow_two, rat_pow_two]
      have hsq : d * d ≤ ((n : Rat) / 2 - (j : Rat)) * ((n : Rat) / 2 - (j : Rat)) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsub (Rat.le_of_lt hd))
                     (Rat.mul_le_mul_of_nonneg_right hsub (by grind))
      have heq : ((j : Rat) - (n : Rat) / 2) * ((j : Rat) - (n : Rat) / 2) =
          ((n : Rat) / 2 - (j : Rat)) * ((n : Rat) / 2 - (j : Rat)) := by grind
      rw [heq]; exact hsq
    · simp only [hc, ↓reduceIte, Rat.mul_zero]
      have hsq : 0 ≤ ((j : Rat) - (n : Rat) / 2) ^ 2 := by
        rw [rat_pow_two]
        by_cases hs : 0 ≤ (j : Rat) - (n : Rat) / 2
        · exact Rat.mul_nonneg hs hs
        · have hneg : 0 ≤ -((j : Rat) - (n : Rat) / 2) := by grind
          have := Rat.mul_nonneg hneg hneg
          grind
      exact Rat.mul_nonneg hsq (binomProb_nonneg n j)
  have hmul := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hd2))
  have hL : d ^ 2 * ratSum (fun j => if (j : Rat) ≤ (n : Rat) / 2 - d then binomProb n j else 0) (n + 1) *
      (d ^ 2)⁻¹ = ratSum (fun j => if (j : Rat) ≤ (n : Rat) / 2 - d then binomProb n j else 0) (n + 1) := by
    have : d ^ 2 ≠ 0 := by grind
    grind
  have hR : ((n : Rat) / 4) * (d ^ 2)⁻¹ = (n : Rat) / (4 * d ^ 2) := by
    have : d ^ 2 ≠ 0 := by grind
    grind
  rw [hL, hR] at hmul
  exact hmul

/-! ## Section 6: Exact Ratio Decomposition, Tail Bounds, Rational Grid, and Main Theorem -/

theorem rat_le_of_sq_le {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by grind
    have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hb
    have h2 : b * a < a * a := by
      have hpos : 0 < a := by grind
      have hdiff : 0 < (a - b) * a := Rat.mul_pos (by grind) hpos
      grind
    rw [rat_pow_two, rat_pow_two] at hsq
    grind

/-- Exact floor bounds for Nat division cast to Rat. -/
theorem natDiv_le_ratDiv (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : Rat) ≤ (a : Rat) / (b : Rat) := by
  have hmul : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hcast : ((a / b : Nat) : Rat) * (b : Rat) ≤ (a : Rat) := by
    have := Rat.natCast_le_natCast.mpr hmul
    simpa [rat_natCast_mul] using this
  have hb_pos : (0 : Rat) < (b : Rat) := by
    have := Rat.natCast_le_natCast.mpr hb; grind
  have hdiv := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt (Rat.inv_pos.mpr hb_pos))
  have hL : ((a / b : Nat) : Rat) * (b : Rat) * (b : Rat)⁻¹ = ((a / b : Nat) : Rat) := by
    have : (b : Rat) ≠ 0 := by grind
    grind
  rw [hL, ← Rat.div_def] at hdiv
  exact hdiv

theorem ratDiv_lt_natDiv_succ (a b : Nat) (hb : 0 < b) :
    (a : Rat) / (b : Rat) < ((a / b + 1 : Nat) : Rat) := by
  have hlt : a < (a / b + 1) * b := by
    have hmod := Nat.mod_lt a hb
    have hdiv := Nat.div_add_mod a b
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]
    omega
  have hcast : (a : Rat) < ((a / b + 1 : Nat) : Rat) * (b : Rat) := by
    have := Rat.natCast_lt_natCast.mpr hlt
    simpa [rat_natCast_mul] using this
  have hb_pos : (0 : Rat) < (b : Rat) := by
    have := Rat.natCast_le_natCast.mpr hb; grind
  have hdiv := Rat.mul_lt_mul_of_pos_right hcast (Rat.inv_pos.mpr hb_pos)
  have hR : ((a / b + 1 : Nat) : Rat) * (b : Rat) * (b : Rat)⁻¹ = ((a / b + 1 : Nat) : Rat) := by
    have : (b : Rat) ≠ 0 := by grind
    grind
  rw [hR, ← Rat.div_def] at hdiv
  exact hdiv

theorem choose_central_pos (m : Nat) : (0 : Rat) < (choose (2 * m) m : Rat) := by
  have hu := centralProb_pos m
  unfold centralProb at hu
  have h4pos : (0 : Rat) < (4 : Rat) ^ m := rat_pow_pos (by grind) m
  have h := Rat.mul_pos hu h4pos
  have hne : (4 : Rat) ^ m ≠ 0 := by grind
  have heq : (choose (2 * m) m : Rat) / (4 : Rat) ^ m * (4 : Rat) ^ m = (choose (2 * m) m : Rat) := by grind
  rw [heq] at h
  exact h

theorem centralProb_antitone {p q : Nat} (hpq : p ≤ q) : centralProb q ≤ centralProb p := by
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    rw [hp0]; exact Rat.le_refl
  | succ q' ihq =>
    by_cases h : p = q' + 1
    · rw [h]; exact Rat.le_refl
    · have hstep : centralProb (q' + 1) ≤ centralProb q' := by
        rw [centralProb_succ]
        have hq' : (0 : Rat) ≤ (q' : Rat) := rat_natCast_nonneg q'
        have hpos : (0 : Rat) < 2 * (q' : Rat) + 2 := by grind
        have h1 : 2 * (q' : Rat) + 1 ≤ 2 * (q' : Rat) + 2 := by grind
        have hle1 : (2 * (q' : Rat) + 1) / (2 * (q' : Rat) + 2) ≤ 1 := by
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
          have hR : (2 * (q' : Rat) + 2) * (2 * (q' : Rat) + 2)⁻¹ = 1 := by grind
          rw [← Rat.div_def, hR] at h2; exact h2
        have h3 := Rat.mul_le_mul_of_nonneg_right hle1 (Rat.le_of_lt (centralProb_pos q'))
        grind
      exact Rat.le_trans hstep (ihq (by omega))

/-- Weight function W(m, k) = 2 * sum_{a=0}^{2m} (N(m, a) / C(2m, m)) * NegBin(2k + 1, 1/2)(a). -/
def W (m k : Nat) : Rat :=
  2 * ratSum (fun a => ((bridgeCount (2 * m) 0 a : Rat) / (choose (2 * m) m : Rat)) * negBinProb (2 * k) a)
             (2 * m + 1)

/-- Summand of hphcReturn N / ssrwReturn N at vertical bridge semilength m. -/
def ratioTerm (N m : Nat) : Rat :=
  ((centralProb m * centralProb (N - m)) / (centralProb N * centralProb N)) * W m (N - m)

theorem W_nonneg (m k : Nat) : 0 ≤ W m k := by
  unfold W
  apply Rat.mul_nonneg (by grind)
  apply ratSum_nonneg; intro a ha
  exact Rat.mul_nonneg (rat_div_nonneg (rat_natCast_nonneg _) (choose_central_pos m)) (negBinProb_nonneg (2 * k) a)

theorem ratioTerm_nonneg (N m : Nat) : 0 ≤ ratioTerm N m := by
  unfold ratioTerm
  have h1 := Rat.mul_pos (centralProb_pos m) (centralProb_pos (N - m))
  have h2 := Rat.mul_pos (centralProb_pos N) (centralProb_pos N)
  exact Rat.mul_nonneg (Rat.le_of_lt (rat_div_pos h1 h2)) (W_nonneg m (N - m))

/-- Exact decomposition of the HPHC/SSRW return probability ratio. -/
theorem hphc_ratio_eq (N : Nat) :
    hphcReturn N / ssrwReturn N = ratSum (ratioTerm N) (N + 1) := by
  rw [hphcReturn_decomp, ssrwReturn_eq]
  rw [Rat.div_def, Rat.mul_comm, ← ratSum_mul_left]
  apply ratSum_congr; intro m hm
  unfold ratioTerm W
  have h42 : (4 : Rat) ^ m = (2 : Rat) ^ (2 * m) := by
    clear hm
    induction m with
    | zero => rfl
    | succ j ih =>
      rw [Rat.pow_succ, ih, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]
      grind
  have hch_ne : (choose (2 * m) m : Rat) ≠ 0 := by have := choose_central_pos m; grind
  have h4ne : (4 : Rat) ^ m ≠ 0 := rat_pow_ne_zero (by grind) m
  have huN_ne : centralProb N * centralProb N ≠ 0 := by
    have := Rat.mul_pos (centralProb_pos N) (centralProb_pos N); grind
  have hinner :
      ratSum (fun a =>
        ((bridgeCount (2 * m) 0 a * choose (a + 2 * (N - m)) (2 * (N - m)) : Nat) : Rat) /
        ((2 : Rat) ^ (2 * m + a + 2 * (N - m)))) (2 * m + 1) =
      centralProb m *
      (2 * ratSum (fun a =>
        ((bridgeCount (2 * m) 0 a : Rat) / (choose (2 * m) m : Rat)) * negBinProb (2 * (N - m)) a)
        (2 * m + 1)) := by
    rw [← Rat.mul_assoc, ← ratSum_mul_left]
    apply ratSum_congr; intro a ha
    unfold centralProb negBinProb
    have hsym : choose (a + 2 * (N - m)) (2 * (N - m)) = choose (a + 2 * (N - m)) a := by
      have h := choose_symm (n := a + 2 * (N - m)) (k := 2 * (N - m)) (by omega)
      have hsub : a + 2 * (N - m) - 2 * (N - m) = a := by omega
      rw [hsub] at h; exact h
    rw [hsym, rat_natCast_mul]
    have hpow_split : (2 : Rat) ^ (2 * m + a + 2 * (N - m)) * 2 =
        (4 : Rat) ^ m * (2 : Rat) ^ (a + 2 * (N - m) + 1) := by
      rw [h42]
      have hadd : ∀ p q : Nat, (2 : Rat) ^ (p + q) = (2 : Rat) ^ p * (2 : Rat) ^ q := by
        intro p q
        induction q with
        | zero => simp [Rat.pow_zero]
        | succ q' ihq => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ihq]; grind
      have e1 : 2 * m + a + 2 * (N - m) + 1 = 2 * m + (a + 2 * (N - m) + 1) := by omega
      rw [← Rat.pow_succ, e1, hadd]
    have h2a_ne : (2 : Rat) ^ (a + 2 * (N - m) + 1) ≠ 0 := rat_pow_ne_zero (by grind) _
    have h2all_ne : (2 : Rat) ^ (2 * m + a + 2 * (N - m)) ≠ 0 := rat_pow_ne_zero (by grind) _
    grind
  rw [hinner]
  grind

/-- Pointwise upper bound on bridgeCount (2*m) 0 a / choose (2*m) m <= 1 / (m + 1) for m >= 1. -/
theorem bridgeRatio_le_inv_succ (m a : Nat) (hm : 1 ≤ m) :
    (bridgeCount (2 * m) 0 a : Rat) / (choose (2 * m) m : Rat) ≤ 1 / ((m : Rat) + 1) := by
  rw [bridgeCount_eq_closed]
  have hm0 : m ≠ 0 := by omega
  have hcm : ((m + 1 : Nat) : Rat) * (catalan m : Rat) = (choose (2 * m) m : Rat) := by
    rw [← rat_natCast_mul, catalan_mul_succ]
  have hch_pos := choose_central_pos m
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
  have hm1_pos : (0 : Rat) < (m : Rat) + 1 := by grind
  unfold bridgeClosed
  by_cases ha : a = 0 ∨ 2 * m < a
  · simp only [hm0, ha, ↓reduceIte]
    have h0 : ((0 : Nat) : Rat) / (choose (2 * m) m : Rat) = 0 := by grind
    rw [h0]; exact Rat.le_of_lt (rat_div_pos (by grind) hm1_pos)
  · simp only [hm0, ha, ↓reduceIte]
    have hj_le : (a + 1) / 2 ≤ m := by omega
    have hcat_le : (catPartial m ((a + 1) / 2) : Rat) ≤ (catalan m : Rat) :=
      Rat.natCast_le_natCast.mpr (catPartial_le_catalan m ((a + 1) / 2) hm hj_le)
    have hdiv := Rat.mul_le_mul_of_nonneg_right hcat_le (Rat.le_of_lt (Rat.inv_pos.mpr hch_pos))
    have hR : (catalan m : Rat) * (choose (2 * m) m : Rat)⁻¹ = 1 / ((m : Rat) + 1) := by
      rw [← hcm, rat_natCast_add]
      have hcat_ne : (catalan m : Rat) ≠ 0 := by rw [← hcm, rat_natCast_add] at hch_pos; grind
      grind
    rw [← Rat.div_def, hR] at hdiv
    exact hdiv

/-- Global bound: W m k <= (2 / (m + 1)) * sum_{a=0}^{2m} negBinProb (2*k) a. -/
theorem W_le_two_div_mul_tail (m k : Nat) (hm : 1 ≤ m) :
    W m k ≤ (2 / ((m : Rat) + 1)) * ratSum (negBinProb (2 * k)) (2 * m + 1) := by
  unfold W
  have h : (2 / ((m : Rat) + 1)) * ratSum (negBinProb (2 * k)) (2 * m + 1) =
      2 * ratSum (fun a => (1 / ((m : Rat) + 1)) * negBinProb (2 * k) a) (2 * m + 1) := by
    rw [ratSum_mul_left]; grind
  rw [h]
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  apply ratSum_le; intro a ha
  exact Rat.mul_le_mul_of_nonneg_right (bridgeRatio_le_inv_succ m a hm) (negBinProb_nonneg (2 * k) a)

theorem W_le_two_div (m k : Nat) (hm : 1 ≤ m) :
    W m k ≤ 2 / ((m : Rat) + 1) := by
  have h1 := W_le_two_div_mul_tail m k hm
  have h2 := negBin_sum_le_one (2 * k) (2 * m)
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
  have hpos : (0 : Rat) ≤ 2 / ((m : Rat) + 1) := rat_div_nonneg (by grind) (by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 hpos
  grind

/-- Left-tail Chebyshev bound on W m (N - m) when 2*(N - m) + 1 >= (2*N + 1)/2 + d. -/
theorem W_left_tail_bound (N m : Nat) (d : Rat) (hm : 1 ≤ m) (hmN : m ≤ N) (hd : 0 < d)
    (hgap : ((2 * N + 1 : Nat) : Rat) / 2 + d ≤ ((2 * (N - m) + 1 : Nat) : Rat)) :
    W m (N - m) ≤ (2 / ((m : Rat) + 1)) * (((2 * N + 1 : Nat) : Rat) / (4 * d ^ 2)) := by
  have h1 := W_le_two_div_mul_tail m (N - m) hm
  have h2 : ratSum (negBinProb (2 * (N - m))) (2 * m + 1) ≤ ((2 * N + 1 : Nat) : Rat) / (4 * d ^ 2) := by
    rw [negBin_eq_binom_tail]
    have hn : 2 * m + 2 * (N - m) + 1 = 2 * N + 1 := by omega
    have hn2 : 2 * m + 2 * (N - m) + 2 = 2 * N + 2 := by omega
    rw [hn, hn2]
    have hle :
        ratSum (fun j => if 2 * (N - m) + 1 ≤ j then binomProb (2 * N + 1) j else 0) (2 * N + 2) ≤
        ratSum (fun j => if ((2 * N + 1 : Nat) : Rat) / 2 + d ≤ (j : Rat) then binomProb (2 * N + 1) j else 0) (2 * N + 2) := by
      apply ratSum_le; intro j hj
      by_cases hc1 : 2 * (N - m) + 1 ≤ j
      · have hc2 : ((2 * N + 1 : Nat) : Rat) / 2 + d ≤ (j : Rat) := by
          have hj_rat := Rat.natCast_le_natCast.mpr hc1
          exact Rat.le_trans hgap hj_rat
        simp only [hc1, hc2, ↓reduceIte]; exact Rat.le_refl
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : ((2 * N + 1 : Nat) : Rat) / 2 + d ≤ (j : Rat)
        · simp only [hc2, ↓reduceIte]; exact binomProb_nonneg _ _
        · simp only [hc2, ↓reduceIte]; exact Rat.le_refl
    exact Rat.le_trans hle (binom_chebyshev_upper (2 * N + 1) d hd)
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
  have hpos : (0 : Rat) ≤ 2 / ((m : Rat) + 1) := rat_div_nonneg (by grind) (by grind)
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left h2 hpos)

/-- NegBin lower tail bound: sum_{a=0}^{k-1} negBinProb (2*k) a <= 3 / k for k >= 2. -/
theorem negBin_lower_tail (k : Nat) (hk : 2 ≤ k) :
    ratSum (negBinProb (2 * k)) k ≤ 3 / (k : Rat) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hnb := negBin_eq_binom_tail (2 * k) (k - 1)
  rw [← hk_eq] at hnb
  have hn : k - 1 + 2 * k + 1 = 3 * k := by omega
  have hn2 : k - 1 + 2 * k + 2 = 3 * k + 1 := by omega
  rw [hn, hn2] at hnb
  rw [hnb]
  have hd_pos : (0 : Rat) < (k : Rat) / 2 := by
    have := Rat.natCast_le_natCast.mpr hk; grind
  have hcheb := binom_chebyshev_upper (3 * k) ((k : Rat) / 2) hd_pos
  have hle :
      ratSum (fun j => if 2 * k + 1 ≤ j then binomProb (3 * k) j else 0) (3 * k + 1) ≤
      ratSum (fun j => if ((3 * k : Nat) : Rat) / 2 + (k : Rat) / 2 ≤ (j : Rat)
                       then binomProb (3 * k) j else 0) (3 * k + 1) := by
    apply ratSum_le; intro j hj
    by_cases hc : 2 * k + 1 ≤ j
    · have hc2 : ((3 * k : Nat) : Rat) / 2 + (k : Rat) / 2 ≤ (j : Rat) := by
        have hjr := Rat.natCast_le_natCast.mpr hc
        simp only [rat_natCast_add, rat_natCast_mul] at hjr ⊢; grind
      simp only [hc, hc2, ↓reduceIte]; exact Rat.le_refl
    · simp only [hc, ↓reduceIte]
      by_cases hc2 : ((3 * k : Nat) : Rat) / 2 + (k : Rat) / 2 ≤ (j : Rat)
      · simp only [hc2, ↓reduceIte]; exact binomProb_nonneg _ _
      · simp only [hc2, ↓reduceIte]; exact Rat.le_refl
  have hsimp : ((3 * k : Nat) : Rat) / (4 * ((k : Rat) / 2) ^ 2) = 3 / (k : Rat) := by
    have hk_ne : (k : Rat) ≠ 0 := by have := Rat.natCast_le_natCast.mpr hk; grind
    rw [rat_natCast_mul, rat_pow_two]; grind
  rw [hsimp] at hcheb
  exact Rat.le_trans hle hcheb

/-- NegBin upper tail bound: 1 - sum_{a=0}^{m+k} negBinProb (2*k) a <= (m + 3k + 1) / (m - k)^2 for k < m. -/
theorem negBin_upper_tail (m k : Nat) (hkm : k < m) :
    1 - ratSum (negBinProb (2 * k)) (m + k + 1) ≤
    ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2) := by
  rw [negBin_eq_binom_tail]
  have hn : m + k + 2 * k + 1 = m + 3 * k + 1 := by omega
  have hn2 : m + k + 2 * k + 2 = m + 3 * k + 2 := by omega
  rw [hn, hn2]
  have hcomp :
      ratSum (fun j => if 2 * k + 1 ≤ j then binomProb (m + 3 * k + 1) j else 0) (m + 3 * k + 2) +
      ratSum (fun j => if j ≤ 2 * k then binomProb (m + 3 * k + 1) j else 0) (m + 3 * k + 2) = 1 := by
    rw [← ratSum_add, ← binom_sum_one (m + 3 * k + 1)]
    apply ratSum_congr; intro j hj
    by_cases hc : 2 * k + 1 ≤ j
    · have hc' : ¬ (j ≤ 2 * k) := by omega
      simp only [hc, hc', ↓reduceIte]; grind
    · have hc' : j ≤ 2 * k := by omega
      simp only [hc, hc', ↓reduceIte]; grind
  have hd_pos : (0 : Rat) < ((m - k : Nat) : Rat) / 2 := by
    have : 1 ≤ m - k := by omega
    have := Rat.natCast_le_natCast.mpr this; grind
  have hcheb := binom_chebyshev_lower (m + 3 * k + 1) (((m - k : Nat) : Rat) / 2) hd_pos
  have hle :
      ratSum (fun j => if j ≤ 2 * k then binomProb (m + 3 * k + 1) j else 0) (m + 3 * k + 2) ≤
      ratSum (fun j => if (j : Rat) ≤ ((m + 3 * k + 1 : Nat) : Rat) / 2 - ((m - k : Nat) : Rat) / 2
                       then binomProb (m + 3 * k + 1) j else 0) (m + 3 * k + 2) := by
    apply ratSum_le; intro j hj
    by_cases hc : j ≤ 2 * k
    · have hc2 : (j : Rat) ≤ ((m + 3 * k + 1 : Nat) : Rat) / 2 - ((m - k : Nat) : Rat) / 2 := by
        have hjr := Rat.natCast_le_natCast.mpr hc
        have hsub : (m + 3 * k + 1 : Nat) = (m - k) + 4 * k + 1 := by omega
        rw [hsub, rat_natCast_add, rat_natCast_add, rat_natCast_mul]
        simp only [rat_natCast_mul] at hjr
        grind
      simp only [hc, hc2, ↓reduceIte]; exact Rat.le_refl
    · simp only [hc, ↓reduceIte]
      by_cases hc2 : (j : Rat) ≤ ((m + 3 * k + 1 : Nat) : Rat) / 2 - ((m - k : Nat) : Rat) / 2
      · simp only [hc2, ↓reduceIte]; exact binomProb_nonneg _ _
      · simp only [hc2, ↓reduceIte]; exact Rat.le_refl
  have h4d2 : 4 * (((m - k : Nat) : Rat) / 2) ^ 2 = ((m - k : Nat) : Rat) ^ 2 := by
    rw [rat_pow_two, rat_pow_two]; grind
  rw [h4d2] at hcheb
  have hbound := Rat.le_trans hle hcheb
  grind

/-- Bulk lower bound on W m k when 2 <= k < m. -/
theorem W_bulk_lower (m k : Nat) (hk : 2 ≤ k) (hkm : k < m) :
    (1 / ((m : Rat) + 1)) * (1 - centralProb (k / 2)) *
      (1 - 3 / (k : Rat) - (((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2))) ≤
    W m k := by
  have hch_pos := choose_central_pos m
  have hcm : ((m + 1 : Nat) : Rat) * (catalan m : Rat) = (choose (2 * m) m : Rat) := by
    rw [← rat_natCast_mul, catalan_mul_succ]
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
  have hcat_eq : (catalan m : Rat) / (choose (2 * m) m : Rat) = 1 / ((m : Rat) + 1) := by
    rw [← hcm, rat_natCast_add]
    have hcat_ne : (catalan m : Rat) ≠ 0 := by rw [← hcm, rat_natCast_add] at hch_pos; grind
    grind
  have hpoint : ∀ a, k ≤ a → a ≤ m + k →
      (1 / 2 : Rat) * (1 - centralProb (k / 2)) * (1 / ((m : Rat) + 1)) ≤
      (bridgeCount (2 * m) 0 a : Rat) / (choose (2 * m) m : Rat) := by
    intro a ha1 ha2
    rw [bridgeCount_eq_closed]
    have hm0 : m ≠ 0 := by omega
    have ha0 : ¬ (a = 0 ∨ 2 * m < a) := by omega
    simp only [bridgeClosed, hm0, ha0, ↓reduceIte]
    have hlo := catPartial_lower m ((a + 1) / 2) (by omega) (by omega)
    have hu_dec : centralProb ((a + 1) / 2) ≤ centralProb (k / 2) :=
      centralProb_antitone (by omega)
    have hlo2 : (1 / 2 : Rat) * (1 - centralProb (k / 2)) * (catalan m : Rat) ≤
        (catPartial m ((a + 1) / 2) : Rat) := by
      have h1 : 1 - centralProb (k / 2) ≤ 1 - centralProb ((a + 1) / 2) := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ 1 / 2)
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 (rat_natCast_nonneg (catalan m))
      exact Rat.le_trans h3 hlo
    have hdiv := Rat.mul_le_mul_of_nonneg_right hlo2 (Rat.le_of_lt (Rat.inv_pos.mpr hch_pos))
    have hL : (1 / 2 : Rat) * (1 - centralProb (k / 2)) * (catalan m : Rat) * (choose (2 * m) m : Rat)⁻¹ =
        (1 / 2 : Rat) * (1 - centralProb (k / 2)) * (1 / ((m : Rat) + 1)) := by
      rw [Rat.mul_assoc, ← Rat.div_def, hcat_eq]
    rw [hL, ← Rat.div_def] at hdiv
    exact hdiv
  have hmass_sub :
      ratSum (fun a => if k ≤ a ∧ a ≤ m + k then negBinProb (2 * k) a else 0) (2 * m + 1) =
      ratSum (negBinProb (2 * k)) (m + k + 1) - ratSum (negBinProb (2 * k)) k := by
    have hsplit1 : 2 * m + 1 = (m + k + 1) + (m - k) := by omega
    rw [hsplit1, ratSum_split]
    have htail0 : ratSum (fun i => if k ≤ m + k + 1 + i ∧ m + k + 1 + i ≤ m + k then
        negBinProb (2 * k) (m + k + 1 + i) else 0) (m - k) = 0 := by
      apply ratSum_eq_zero; intro i hi
      have : ¬ (k ≤ m + k + 1 + i ∧ m + k + 1 + i ≤ m + k) := by omega
      simp [this]
    rw [htail0, Rat.add_zero]
    have hsplit2 : m + k + 1 = k + (m + 1) := by omega
    rw [hsplit2, ratSum_split (a := k) (b := m + 1), ratSum_split (negBinProb (2 * k)) k (m + 1)]
    have hhead0 : ratSum (fun a => if k ≤ a ∧ a ≤ m + k then negBinProb (2 * k) a else 0) k = 0 := by
      apply ratSum_eq_zero; intro a ha
      have : ¬ (k ≤ a ∧ a ≤ m + k) := by omega
      simp [this]
    rw [hhead0, Rat.zero_add]
    have hmid : ratSum (fun i => if k ≤ k + i ∧ k + i ≤ m + k then negBinProb (2 * k) (k + i) else 0) (m + 1) =
        ratSum (fun i => negBinProb (2 * k) (k + i)) (m + 1) := by
      apply ratSum_congr; intro i hi
      have hc : k ≤ k + i ∧ k + i ≤ m + k := by omega
      simp [hc]
    rw [hmid]; grind
  have hupper_tail := negBin_upper_tail m k hkm
  have hlower_tail := negBin_lower_tail k hk
  have hu_le1 : centralProb (k / 2) ≤ 1 := by
    rw [← centralProb_zero]; exact centralProb_antitone (Nat.zero_le _)
  have hc_nn : 0 ≤ (1 / ((m : Rat) + 1)) * (1 - centralProb (k / 2)) :=
    Rat.mul_nonneg (rat_div_nonneg (by grind) (by grind)) (by grind)
  have hmass_lo : 1 - 3 / (k : Rat) - ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2) ≤
      ratSum (fun a => if k ≤ a ∧ a ≤ m + k then negBinProb (2 * k) a else 0) (2 * m + 1) := by
    rw [hmass_sub]; grind
  have hstep1 := Rat.mul_le_mul_of_nonneg_left hmass_lo hc_nn
  have hstep2 :
      (1 / ((m : Rat) + 1)) * (1 - centralProb (k / 2)) *
        ratSum (fun a => if k ≤ a ∧ a ≤ m + k then negBinProb (2 * k) a else 0) (2 * m + 1) ≤
      W m k := by
    unfold W
    have heq :
        (1 / ((m : Rat) + 1)) * (1 - centralProb (k / 2)) *
          ratSum (fun a => if k ≤ a ∧ a ≤ m + k then negBinProb (2 * k) a else 0) (2 * m + 1) =
        2 * ratSum (fun a => if k ≤ a ∧ a ≤ m + k then
            ((1 / 2 : Rat) * (1 - centralProb (k / 2)) * (1 / ((m : Rat) + 1))) * negBinProb (2 * k) a
          else 0) (2 * m + 1) := by
      have hfactor :
          ratSum (fun a => if k ≤ a ∧ a ≤ m + k then
            ((1 / 2 : Rat) * (1 - centralProb (k / 2)) * (1 / ((m : Rat) + 1))) * negBinProb (2 * k) a
          else 0) (2 * m + 1) =
          ((1 / 2 : Rat) * (1 - centralProb (k / 2)) * (1 / ((m : Rat) + 1))) *
          ratSum (fun a => if k ≤ a ∧ a ≤ m + k then negBinProb (2 * k) a else 0) (2 * m + 1) := by
        rw [← ratSum_mul_left]
        apply ratSum_congr; intro a ha
        by_cases hc : k ≤ a ∧ a ≤ m + k <;> simp [hc]
      rw [hfactor]; grind
    rw [heq]
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    apply ratSum_le; intro a ha
    by_cases hc : k ≤ a ∧ a ≤ m + k
    · simp only [hc, and_self, ↓reduceIte]
      exact Rat.mul_le_mul_of_nonneg_right (hpoint a hc.1 hc.2) (negBinProb_nonneg (2 * k) a)
    · simp only [hc, ↓reduceIte]
      exact Rat.mul_nonneg (rat_div_nonneg (rat_natCast_nonneg _) hch_pos) (negBinProb_nonneg (2 * k) a)
  exact Rat.le_trans hstep1 hstep2

/-- Bulk upper bound on W m k when 2 <= k < m. -/
theorem W_bulk_upper (m k : Nat) (hk : 2 ≤ k) (hkm : k < m) :
    W m k ≤ (1 / ((m : Rat) + 1)) *
      (1 + centralProb ((m - k) / 2) +
       2 * (3 / (k : Rat) + (((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2)))) := by
  have hch_pos := choose_central_pos m
  have hcm : ((m + 1 : Nat) : Rat) * (catalan m : Rat) = (choose (2 * m) m : Rat) := by
    rw [← rat_natCast_mul, catalan_mul_succ]
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
  have hcat_eq : (catalan m : Rat) / (choose (2 * m) m : Rat) = 1 / ((m : Rat) + 1) := by
    rw [← hcm, rat_natCast_add]
    have hcat_ne : (catalan m : Rat) ≠ 0 := by rw [← hcm, rat_natCast_add] at hch_pos; grind
    grind
  have hpoint : ∀ a, k ≤ a → a ≤ m + k →
      (bridgeCount (2 * m) 0 a : Rat) / (choose (2 * m) m : Rat) ≤
      (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (1 / ((m : Rat) + 1)) := by
    intro a ha1 ha2
    rw [bridgeCount_eq_closed]
    have hm0 : m ≠ 0 := by omega
    have ha0 : ¬ (a = 0 ∨ 2 * m < a) := by omega
    simp only [bridgeClosed, hm0, ha0, ↓reduceIte]
    have hup := catPartial_upper m ((a + 1) / 2) (by omega) (by omega)
    have hu_dec : centralProb (m - (a + 1) / 2) ≤ centralProb ((m - k) / 2) :=
      centralProb_antitone (by omega)
    have hup2 : (catPartial m ((a + 1) / 2) : Rat) ≤
        (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (catalan m : Rat) := by
      have h1 : 1 + centralProb (m - (a + 1) / 2) ≤ 1 + centralProb ((m - k) / 2) := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ 1 / 2)
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 (rat_natCast_nonneg (catalan m))
      exact Rat.le_trans hup h3
    have hdiv := Rat.mul_le_mul_of_nonneg_right hup2 (Rat.le_of_lt (Rat.inv_pos.mpr hch_pos))
    have hR : (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (catalan m : Rat) * (choose (2 * m) m : Rat)⁻¹ =
        (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (1 / ((m : Rat) + 1)) := by
      rw [Rat.mul_assoc, ← Rat.div_def, hcat_eq]
    rw [← Rat.div_def, hR] at hdiv
    exact hdiv
  have houtside :
      ratSum (fun a => if k ≤ a ∧ a ≤ m + k then 0 else negBinProb (2 * k) a) (2 * m + 1) ≤
      3 / (k : Rat) + ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2) := by
    have hsplit :
        ratSum (fun a => if k ≤ a ∧ a ≤ m + k then 0 else negBinProb (2 * k) a) (2 * m + 1) =
        ratSum (negBinProb (2 * k)) k +
        (ratSum (negBinProb (2 * k)) (2 * m + 1) - ratSum (negBinProb (2 * k)) (m + k + 1)) := by
      have h1 : 2 * m + 1 = (m + k + 1) + (m - k) := by omega
      rw [h1, ratSum_split, ratSum_split (negBinProb (2 * k))]
      have htail : ratSum (fun i => if k ≤ m + k + 1 + i ∧ m + k + 1 + i ≤ m + k then 0
          else negBinProb (2 * k) (m + k + 1 + i)) (m - k) =
          ratSum (fun i => negBinProb (2 * k) (m + k + 1 + i)) (m - k) := by
        apply ratSum_congr; intro i hi
        have : ¬ (k ≤ m + k + 1 + i ∧ m + k + 1 + i ≤ m + k) := by omega
        simp [this]
      rw [htail]
      have h2 : m + k + 1 = k + (m + 1) := by omega
      rw [h2, ratSum_split]
      have hhead : ratSum (fun a => if k ≤ a ∧ a ≤ m + k then 0 else negBinProb (2 * k) a) k =
          ratSum (negBinProb (2 * k)) k := by
        apply ratSum_congr; intro a ha
        have : ¬ (k ≤ a ∧ a ≤ m + k) := by omega
        simp [this]
      have hmid : ratSum (fun i => if k ≤ k + i ∧ k + i ≤ m + k then 0 else negBinProb (2 * k) (k + i)) (m + 1) = 0 := by
        apply ratSum_eq_zero; intro i hi
        have hc : k ≤ k + i ∧ k + i ≤ m + k := by omega
        simp [hc]
      rw [hhead, hmid]; grind
    rw [hsplit]
    have hle1 := negBin_sum_le_one (2 * k) (2 * m)
    have hlt1 := negBin_lower_tail k hk
    have hlt2 := negBin_upper_tail m k hkm
    grind
  unfold W
  have hbound_sum :
      ratSum (fun a => ((bridgeCount (2 * m) 0 a : Rat) / (choose (2 * m) m : Rat)) * negBinProb (2 * k) a) (2 * m + 1) ≤
      ((1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (1 / ((m : Rat) + 1))) *
        ratSum (negBinProb (2 * k)) (2 * m + 1) +
      (1 / ((m : Rat) + 1)) *
        ratSum (fun a => if k ≤ a ∧ a ≤ m + k then 0 else negBinProb (2 * k) a) (2 * m + 1) := by
    rw [← ratSum_mul_left, ← ratSum_mul_left, ← ratSum_add]
    apply ratSum_le; intro a ha
    by_cases hc : k ≤ a ∧ a ≤ m + k
    · simp only [hc, and_self, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
      exact Rat.mul_le_mul_of_nonneg_right (hpoint a hc.1 hc.2) (negBinProb_nonneg (2 * k) a)
    · simp only [hc, ↓reduceIte]
      have h1 := Rat.mul_le_mul_of_nonneg_right (bridgeRatio_le_inv_succ m a (by omega)) (negBinProb_nonneg (2 * k) a)
      have h2 : 0 ≤ ((1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (1 / ((m : Rat) + 1))) * negBinProb (2 * k) a := by
        have hpos1 : 0 ≤ (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) :=
          Rat.mul_nonneg (by grind) (by have := centralProb_pos ((m - k) / 2); grind)
        exact Rat.mul_nonneg (Rat.mul_nonneg hpos1 (rat_div_nonneg (by grind) (by grind))) (negBinProb_nonneg (2 * k) a)
      grind
  have hstep1 := Rat.mul_le_mul_of_nonneg_left hbound_sum (by grind : (0 : Rat) ≤ 2)
  have hle1 := negBin_sum_le_one (2 * k) (2 * m)
  have hpos_coeff : 0 ≤ (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (1 / ((m : Rat) + 1)) := by
    have hpos1 : 0 ≤ (1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) :=
      Rat.mul_nonneg (by grind) (by have := centralProb_pos ((m - k) / 2); grind)
    exact Rat.mul_nonneg hpos1 (rat_div_nonneg (by grind) (by grind))
  have hm1_nn : (0 : Rat) ≤ 1 / ((m : Rat) + 1) := rat_div_nonneg (by grind) (by grind)
  have hstep2 :
      2 * (((1 / 2 : Rat) * (1 + centralProb ((m - k) / 2)) * (1 / ((m : Rat) + 1))) *
            ratSum (negBinProb (2 * k)) (2 * m + 1) +
           (1 / ((m : Rat) + 1)) *
            ratSum (fun a => if k ≤ a ∧ a ≤ m + k then 0 else negBinProb (2 * k) a) (2 * m + 1)) ≤
      (1 / ((m : Rat) + 1)) *
        (1 + centralProb ((m - k) / 2) +
         2 * (3 / (k : Rat) + (((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2)))) := by
    have hA := Rat.mul_le_mul_of_nonneg_left hle1 hpos_coeff
    have hB := Rat.mul_le_mul_of_nonneg_left houtside hm1_nn
    grind
  exact Rat.le_trans hstep1 hstep2

/-! ### Rational Grid Partition, Three Tail Bounds, and Bulk Riemann Sandwich -/

/-- Exact integer grid point floor(M^2 * N / (M^2 + i^2)) = floor(x_i * N) for x_i = 1 / (1 + (i/M)^2). -/
def gridPt (M N i : Nat) : Nat := (M * M * N) / (M * M + i * i)

theorem gridPt_antitone (M N : Nat) {i j : Nat} (hij : i ≤ j) :
    gridPt M N j ≤ gridPt M N i := by
  unfold gridPt
  by_cases hM : M = 0
  · subst hM; simp
  · have hpos : 0 < M * M + i * i := by
      have : 0 < M * M := Nat.mul_pos (Nat.pos_of_ne_zero hM) (Nat.pos_of_ne_zero hM)
      omega
    have hle : M * M + i * i ≤ M * M + j * j := by
      have : i * i ≤ j * j := Nat.mul_le_mul hij hij
      omega
    exact Nat.div_le_div_left hle hpos

theorem gridPt_le_N (M N i : Nat) : gridPt M N i ≤ N := by
  unfold gridPt
  by_cases hM : M = 0
  · subst hM; simp
  · have hpos : 0 < M * M := Nat.mul_pos (Nat.pos_of_ne_zero hM) (Nat.pos_of_ne_zero hM)
    have hle : M * M ≤ M * M + i * i := Nat.le_add_right _ _
    calc (M * M * N) / (M * M + i * i)
        ≤ (M * M * N) / (M * M) := Nat.div_le_div_left hle hpos
      _ = N := Nat.mul_div_cancel_left N hpos

/-- Telescoping partition of a sum over (gridPt M N iEnd, gridPt M N iStart] into grid cells. -/
theorem ratSum_grid_partition (f : Nat → Rat) (M N a b : Nat) (hab : a ≤ b) :
    ratSum (fun j => f (gridPt M N b + 1 + j)) (gridPt M N a - gridPt M N b) =
    ratSum (fun idx =>
      let i := a + idx
      ratSum (fun j => f (gridPt M N (i + 1) + 1 + j)) (gridPt M N i - gridPt M N (i + 1))) (b - a) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [ratSum]
  | succ b' ih =>
    by_cases h : a = b' + 1
    · subst h; simp [ratSum]
    · have hab' : a ≤ b' := by omega
      have hlen : b' + 1 - a = (b' - a) + 1 := by omega
      rw [hlen, ratSum_succ, ← ih hab']
      have hidx : a + (b' - a) = b' := by omega
      dsimp only
      rw [hidx]
      have hge1 : gridPt M N (b' + 1) ≤ gridPt M N b' := gridPt_antitone M N (Nat.le_succ b')
      have hge2 : gridPt M N b' ≤ gridPt M N a := gridPt_antitone M N hab'
      have hsplit : gridPt M N a - gridPt M N (b' + 1) =
          (gridPt M N b' - gridPt M N (b' + 1)) + (gridPt M N a - gridPt M N b') := by omega
      rw [hsplit, ratSum_split, Rat.add_comm]
      congr 1
      apply ratSum_congr; intro j hj
      have heq : gridPt M N (b' + 1) + 1 + (gridPt M N b' - gridPt M N (b' + 1) + j) =
          gridPt M N b' + 1 + j := by omega
      rw [heq]

/-- Helper: 4^n >= n^2 for all n : Nat (used only for the m = 0 term). -/
theorem pow4_ge_sq (n : Nat) : n * n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have h1 : (k' + 2) * (k' + 2) ≤ 4 * ((k' + 1) * (k' + 1)) := by grind
      calc (k' + 2) * (k' + 2)
          ≤ 4 * ((k' + 1) * (k' + 1)) := h1
        _ ≤ 4 * 4 ^ (k' + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k' + 2) := by rw [Nat.pow_succ 4 (k' + 1), Nat.mul_comm]

/-- Left-tail bound: for K >= 10 and N >= 100 * K^6,
    sum_{m < N/2 - N/(4*K)} ratioTerm N m <= 7 / K. -/
theorem left_tail_bound (K N : Nat) (hK : 10 ≤ K) (hN : 100 * K ^ 6 ≤ N) :
    ratSum (ratioTerm N) (N / 2 - N / (4 * K)) ≤ 7 / (K : Rat) := by
  let mL := N / 2 - N / (4 * K)
  have hmL_pos : 1 ≤ mL := by
    have hK6 : 10 ^ 6 ≤ K ^ 6 := Nat.pow_le_pow_left hK 6
    have : 4 * K ≤ N := by
      have : K ≤ K ^ 6 := Nat.le_self_pow (by omega) K
      omega
    have hdiv : N / (4 * K) ≤ N / 40 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hmL_le : mL ≤ N / 2 := Nat.sub_le _ _
  -- Peel m = 0 term
  have hmL_eq : mL = (mL - 1) + 1 := by omega
  change ratSum (ratioTerm N) mL ≤ 7 / (K : Rat)
  rw [hmL_eq, ratSum_succ_shift]
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hN_pos : (0 : Rat) < (N : Rat) := by
    have h1 : 1 ≤ N := by
      have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
      omega
    have := Rat.natCast_le_natCast.mpr h1; grind
  -- Bound m = 0 term: ratioTerm N 0 = (1 / u_N) * (2 / 2^{2N+1}) = 1 / (u_N * 4^N) <= 1 / K
  have hm0 : ratioTerm N 0 ≤ 1 / (K : Rat) := by
    unfold ratioTerm W
    simp only [Nat.sub_zero, Nat.mul_zero, centralProb_zero, Rat.one_mul]
    have hW0 : 2 * ratSum (fun a => (bridgeCount 0 0 a : Rat) / (choose 0 0 : Rat) * negBinProb (2 * N) a) 1 =
        1 / ((4 : Rat) ^ N) := by
      simp only [ratSum, Rat.zero_add, bridgeCount, choose_zero_right, negBinProb, Nat.zero_add]
      have h42 : (4 : Rat) ^ N = (2 : Rat) ^ (2 * N) := rat_pow4_eq_pow2 N
      rw [Rat.pow_succ, ← h42]
      have h4ne : (4 : Rat) ^ N ≠ 0 := rat_pow_ne_zero (by grind) N
      grind
    rw [hW0]
    have hsimp : centralProb N / (centralProb N * centralProb N) * (1 / (4 : Rat) ^ N) =
        1 / (centralProb N * (4 : Rat) ^ N) := by
      have huN : centralProb N ≠ 0 := by have := centralProb_pos N; grind
      have h4ne : (4 : Rat) ^ N ≠ 0 := rat_pow_ne_zero (by grind) N
      grind
    rw [hsimp]
    -- Show (1 / (u_N * 4^N))^2 <= (1 / K)^2 using u_N^2 >= 1 / (4*N) and 4^N >= N^2
    apply rat_le_of_sq_le
      (rat_div_nonneg (by grind) (Rat.mul_pos (centralProb_pos N) (rat_pow_pos (by grind) N)))
      (rat_div_nonneg (by grind) hK_pos)
    have huN2 := centralProb_sq_ge N (by
      have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega); omega)
    have h4N : ((N * N : Nat) : Rat) ≤ (4 : Rat) ^ N := by
      have h1 := Rat.natCast_le_natCast.mpr (pow4_ge_sq N)
      have hpow_cast : ((4 ^ N : Nat) : Rat) = (4 : Rat) ^ N := rat_natCast_pow 4 N
      rw [← hpow_cast]; exact h1
    have h4N2 : (4 : Rat) * (N : Rat) * ((K : Rat) * (K : Rat)) ≤ (4 : Rat) ^ N * (4 : Rat) ^ N := by
      have hK2N : 4 * K * K ≤ N * N := by
        have hK2 : K * K ≤ K ^ 6 := by
          calc K * K = K ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            _ ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 4 * (K * K) ≤ N := by omega
        have h1' : 4 * K * K ≤ N := by grind
        have h2 : N ≤ N * N := Nat.le_mul_self N
        omega
      have hK2N_r : 4 * (K : Rat) * (K : Rat) ≤ (N : Rat) * (N : Rat) := by
        have := Rat.natCast_le_natCast.mpr hK2N
        simpa [rat_natCast_mul] using this
      have hNN : (N : Rat) * (N : Rat) ≤ (4 : Rat) ^ N := by
        simpa [rat_natCast_mul] using h4N
      have hN_le_4N : (N : Rat) ≤ (4 : Rat) ^ N := by
        have h1 : N ≤ N * N := Nat.le_mul_self N
        have h2 := Rat.natCast_le_natCast.mpr h1
        simp only [rat_natCast_mul] at h2
        exact Rat.le_trans h2 hNN
      have hprod1 : 4 * (K : Rat) * (K : Rat) ≤ (4 : Rat) ^ N := Rat.le_trans hK2N_r hNN
      have hprod2 := Rat.mul_le_mul_of_nonneg_left hprod1 (Rat.le_of_lt hN_pos)
      have hprod3 := Rat.mul_le_mul_of_nonneg_right hN_le_4N (Rat.le_of_lt (rat_pow_pos (by grind : (0 : Rat) < 4) N))
      have h4_eq : (4 : Rat) * (N : Rat) * ((K : Rat) * (K : Rat)) = (N : Rat) * (4 * (K : Rat) * (K : Rat)) := by grind
      rw [h4_eq]
      exact Rat.le_trans hprod2 hprod3
    have hden_ge : (K : Rat) ^ 2 ≤ (centralProb N * (4 : Rat) ^ N) ^ 2 := by
      rw [rat_mul_pow_two, rat_pow_two]
      have h4pos : (0 : Rat) < (4 : Rat) ^ N := rat_pow_pos (by grind : (0 : Rat) < 4) N
      have h4sq : ((4 : Rat) ^ N) ^ 2 = (4 : Rat) ^ N * (4 : Rat) ^ N := rat_pow_two _
      rw [h4sq]
      have h2 := Rat.mul_le_mul_of_nonneg_left huN2 (Rat.le_of_lt (Rat.mul_pos h4pos h4pos))
      have h3 := Rat.mul_le_mul_of_nonneg_left h4N2 (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < 4 * (N : Rat)))
      have hL : (1 / (4 * (N : Rat))) * (4 * (N : Rat) * ((K : Rat) * (K : Rat))) = (K : Rat) * (K : Rat) := by grind
      have hR : (1 / (4 * (N : Rat))) * ((4 : Rat) ^ N * (4 : Rat) ^ N) =
          ((4 : Rat) ^ N * (4 : Rat) ^ N) * (1 / (4 * (N : Rat))) := by grind
      have hR2 : ((4 : Rat) ^ N * (4 : Rat) ^ N) * centralProb N ^ 2 =
          centralProb N ^ 2 * ((4 : Rat) ^ N * (4 : Rat) ^ N) := by grind
      rw [hL, hR] at h3
      rw [hR2] at h2
      exact Rat.le_trans h3 h2
    have hK2_pos : 0 < (K : Rat) ^ 2 := by rw [rat_pow_two]; exact Rat.mul_pos hK_pos hK_pos
    have hD2_pos : 0 < (centralProb N * (4 : Rat) ^ N) ^ 2 := by
      rw [rat_pow_two]; exact Rat.mul_pos (Rat.mul_pos (centralProb_pos N) (rat_pow_pos (by grind) N))
                                         (Rat.mul_pos (centralProb_pos N) (rat_pow_pos (by grind) N))
    have hmul := Rat.mul_le_mul_of_nonneg_right hden_ge (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK2_pos hD2_pos)))
    have hL : (K : Rat) ^ 2 * ((K : Rat) ^ 2 * (centralProb N * (4 : Rat) ^ N) ^ 2)⁻¹ =
        (1 / (centralProb N * (4 : Rat) ^ N)) ^ 2 := by
      rw [rat_pow_two, rat_pow_two, rat_pow_two]
      have h1 : (K : Rat) ≠ 0 := by grind
      have h2 : centralProb N * (4 : Rat) ^ N ≠ 0 := by
        have := Rat.mul_pos (centralProb_pos N) (rat_pow_pos (by grind : (0 : Rat) < 4) N); grind
      grind
    have hR : (centralProb N * (4 : Rat) ^ N) ^ 2 * ((K : Rat) ^ 2 * (centralProb N * (4 : Rat) ^ N) ^ 2)⁻¹ =
        (1 / (K : Rat)) ^ 2 := by
      rw [rat_pow_two, rat_pow_two, rat_pow_two]
      have h1 : (K : Rat) ≠ 0 := by grind
      have h2 : centralProb N * (4 : Rat) ^ N ≠ 0 := by
        have := Rat.mul_pos (centralProb_pos N) (rat_pow_pos (by grind : (0 : Rat) < 4) N); grind
      grind
    rw [hL, hR] at hmul
    exact hmul
  -- Bound the sum over m = 1 .. mL - 1 by 6 / K
  have hrest : ratSum (fun i => ratioTerm N (i + 1)) (mL - 1) ≤ 6 / (K : Rat) := by
    let d : Rat := (N : Rat) / (2 * (K : Rat))
    have hd_pos : 0 < d := rat_div_pos hN_pos (by grind)
    -- Bound 1 / (N * u_N) <= 1 / (4 * K^3)
    have hinv_NuN : 1 / ((N : Rat) * centralProb N) ≤ 1 / (4 * (K : Rat) ^ 3) := by
      have hK3_pos : (0 : Rat) < 4 * (K : Rat) ^ 3 := Rat.mul_pos (by grind) (rat_pow_pos hK_pos 3)
      apply rat_le_of_sq_le
        (rat_div_nonneg (by grind) (Rat.mul_pos hN_pos (centralProb_pos N)))
        (rat_div_nonneg (by grind) hK3_pos)
      have huN2 := centralProb_sq_ge N (by have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega); omega)
      have hK6_r : 64 * (K : Rat) ^ 6 ≤ (N : Rat) := by
        have h1 : 64 * K ^ 6 ≤ N := by omega
        have h2 := Rat.natCast_le_natCast.mpr h1
        have hpow_c : ((K ^ 6 : Nat) : Rat) = (K : Rat) ^ 6 := by
          clear h1 h2
          induction 6 with
          | zero => rfl
          | succ j ih => rw [Nat.pow_succ, Rat.pow_succ, rat_natCast_mul, ih]
        rw [rat_natCast_mul, hpow_c] at h2; exact h2
      have hK6_eq : (4 * (K : Rat) ^ 3) ^ 2 = 16 * (K : Rat) ^ 6 := by
        rw [rat_pow_two]
        have h3 : (K : Rat) ^ 6 = (K : Rat) ^ 3 * (K : Rat) ^ 3 := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind
        rw [h3]; grind
      have hden_ge : (4 * (K : Rat) ^ 3) ^ 2 ≤ ((N : Rat) * centralProb N) ^ 2 := by
        rw [hK6_eq, rat_mul_pow_two]
        have h1 := Rat.mul_le_mul_of_nonneg_left huN2 (Rat.le_of_lt (Rat.mul_pos hN_pos hN_pos))
        have hL : (N : Rat) * (N : Rat) * (1 / (4 * (N : Rat))) = (N : Rat) / 4 := by grind
        rw [rat_pow_two]
        rw [hL] at h1
        have h2 : 16 * (K : Rat) ^ 6 ≤ (N : Rat) / 4 := by grind
        exact Rat.le_trans h2 h1
      have hA_pos : 0 < (4 * (K : Rat) ^ 3) ^ 2 := by rw [rat_pow_two]; exact Rat.mul_pos hK3_pos hK3_pos
      have hB_pos : 0 < ((N : Rat) * centralProb N) ^ 2 := by
        rw [rat_pow_two]; exact Rat.mul_pos (Rat.mul_pos hN_pos (centralProb_pos N))
                                           (Rat.mul_pos hN_pos (centralProb_pos N))
      have hmul := Rat.mul_le_mul_of_nonneg_right hden_ge (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hA_pos hB_pos)))
      have hL : (4 * (K : Rat) ^ 3) ^ 2 * ((4 * (K : Rat) ^ 3) ^ 2 * ((N : Rat) * centralProb N) ^ 2)⁻¹ =
          (1 / ((N : Rat) * centralProb N)) ^ 2 := by
        rw [rat_pow_two, rat_pow_two, rat_pow_two]
        have h1 : 4 * (K : Rat) ^ 3 ≠ 0 := by grind
        have h2 : (N : Rat) * centralProb N ≠ 0 := by have := Rat.mul_pos hN_pos (centralProb_pos N); grind
        grind
      have hR : ((N : Rat) * centralProb N) ^ 2 * ((4 * (K : Rat) ^ 3) ^ 2 * ((N : Rat) * centralProb N) ^ 2)⁻¹ =
          (1 / (4 * (K : Rat) ^ 3)) ^ 2 := by
        rw [rat_pow_two, rat_pow_two, rat_pow_two]
        have h1 : 4 * (K : Rat) ^ 3 ≠ 0 := by grind
        have h2 : (N : Rat) * centralProb N ≠ 0 := by have := Rat.mul_pos hN_pos (centralProb_pos N); grind
        grind
      rw [hL, hR] at hmul
      exact hmul
    -- Pointwise bound on ratioTerm N (i + 1) for i < mL - 1
    have hpt : ∀ i, i < mL - 1 →
        ratioTerm N (i + 1) ≤ (12 * (K : Rat) ^ 2 / ((N : Rat) * centralProb N)) *
          ((catalan (i + 1) : Rat) / ((4 : Rat) ^ (i + 1))) := by
      intro i hi
      let m := i + 1
      have hm1 : 1 ≤ m := by omega
      have hm_lt : m < mL := by omega
      have hmN : m ≤ N := by omega
      -- u_{N - m} / u_N <= 2 (since N - m >= N / 2)
      have hu_ratio : centralProb (N - m) / centralProb N ≤ 2 := by
        apply rat_le_of_sq_le (rat_div_nonneg (Rat.le_of_lt (centralProb_pos _)) (centralProb_pos N)) (by grind)
        have h1 := centralProb_ratio_sq_le (N - m) N (by omega)
        have h2 : ((N : Rat) + 1 / 2) / ((N - m : Nat) : Rat) ≤ 2 ^ 2 := by
          have hnm : N / 2 ≤ N - m := by omega
          have hnm2 : N ≤ 2 * (N - m) + 1 := by omega
          have hnm_r : (N : Rat) ≤ 2 * ((N - m : Nat) : Rat) + 1 := by
            have := Rat.natCast_le_natCast.mpr hnm2
            simpa [rat_natCast_add, rat_natCast_mul] using this
          have hnm_pos : (0 : Rat) < ((N - m : Nat) : Rat) := by
            have : 1 ≤ N - m := by omega
            have := Rat.natCast_le_natCast.mpr this; grind
          have hnm_ge1 : (1 : Rat) ≤ ((N - m : Nat) : Rat) := by
            have : 1 ≤ N - m := by omega
            exact Rat.natCast_le_natCast.mpr this
          have hle : (N : Rat) + 1 / 2 ≤ 4 * ((N - m : Nat) : Rat) := by grind
          have hdiv := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr hnm_pos))
          have hR : 4 * ((N - m : Nat) : Rat) * ((N - m : Nat) : Rat)⁻¹ = 4 := by grind
          rw [← Rat.div_def, hR] at hdiv; rw [rat_pow_two]; grind
        exact Rat.le_trans h1 h2
      -- Gap condition for W_left_tail_bound
      have hgap : ((2 * N + 1 : Nat) : Rat) / 2 + d ≤ ((2 * (N - m) + 1 : Nat) : Rat) := by
        -- 2*(N - m) + 1 - (2*N + 1)/2 = N - 2*m + 1/2 >= 2*(N/(4K)) + 1/2 >= N/(2K) = d!
        have hnat : 2 * m + 2 * (N / (4 * K)) + 2 ≤ N := by omega
        have hdiv_ge : (N : Rat) / (4 * (K : Rat)) - 1 ≤ ((N / (4 * K) : Nat) : Rat) := by
          have hlt := ratDiv_lt_natDiv_succ N (4 * K) (by omega)
          simp only [rat_natCast_add, rat_natCast_mul] at hlt
          grind
        have hnat_r : 2 * (m : Rat) + 2 * ((N / (4 * K) : Nat) : Rat) + 2 ≤ (N : Rat) := by
          have := Rat.natCast_le_natCast.mpr hnat
          simpa [rat_natCast_add, rat_natCast_mul] using this
        have hsub_r : ((N - m : Nat) : Rat) = (N : Rat) - (m : Rat) := by
          have hadd : (N - m) + m = N := Nat.sub_add_cancel hmN
          have := congrArg (fun x : Nat => (x : Rat)) hadd
          rw [rat_natCast_add] at this; grind
        have h24 : 2 * ((N : Rat) / (4 * (K : Rat))) = (N : Rat) / (2 * (K : Rat)) := by
          have : (K : Rat) ≠ 0 := by grind
          grind
        simp only [rat_natCast_add, rat_natCast_mul, hsub_r]
        dsimp only [d]
        grind
      have hW := W_left_tail_bound N m d hm1 hmN hd_pos hgap
      -- Simplify (2*N + 1) / (4 * d^2) <= 3 * K^2 / N
      have hcheb_simp : ((2 * N + 1 : Nat) : Rat) / (4 * d ^ 2) ≤ 3 * (K : Rat) ^ 2 / (N : Rat) := by
        dsimp only [d]
        rw [rat_pow_two, rat_pow_two]
        have hK_ne : (K : Rat) ≠ 0 := by grind
        have hN_ne : (N : Rat) ≠ 0 := by grind
        have heq : ((2 * N + 1 : Nat) : Rat) / (4 * (((N : Rat) / (2 * (K : Rat))) * ((N : Rat) / (2 * (K : Rat))))) =
            ((2 * (N : Rat) + 1) * ((K : Rat) * (K : Rat))) / ((N : Rat) * (N : Rat)) := by
          simp only [rat_natCast_add, rat_natCast_mul]; grind
        rw [heq]
        have h1 : 2 * (N : Rat) + 1 ≤ 3 * (N : Rat) := by
          have : (1 : Rat) ≤ (N : Rat) := by
            have : 1 ≤ N := by have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega); omega
            exact Rat.natCast_le_natCast.mpr this
          grind
        have hK2_nn : 0 ≤ (K : Rat) * (K : Rat) := Rat.mul_nonneg (Rat.le_of_lt hK_pos) (Rat.le_of_lt hK_pos)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 hK2_nn
        have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hN_pos hN_pos)))
        have hR : 3 * (N : Rat) * ((K : Rat) * (K : Rat)) * ((N : Rat) * (N : Rat))⁻¹ =
            3 * ((K : Rat) * (K : Rat)) / (N : Rat) := by grind
        rw [← Rat.div_def, hR] at h3
        exact h3
      have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
      have hW2 : W m (N - m) ≤ (2 / ((m : Rat) + 1)) * (3 * (K : Rat) ^ 2 / (N : Rat)) :=
        Rat.le_trans hW (Rat.mul_le_mul_of_nonneg_left hcheb_simp (rat_div_nonneg (by grind) (by grind)))
      -- Combine with ratioTerm N m = (u_m / u_N) * (u_{N-m} / u_N) * W m (N - m)
      have hcat_eq : centralProb m / ((m : Rat) + 1) = (catalan m : Rat) / ((4 : Rat) ^ m) := by
        unfold centralProb
        have hcm : ((m + 1 : Nat) : Rat) * (catalan m : Rat) = (choose (2 * m) m : Rat) := by
          rw [← rat_natCast_mul, catalan_mul_succ]
        rw [rat_natCast_add] at hcm
        have h4ne : (4 : Rat) ^ m ≠ 0 := rat_pow_ne_zero (by grind) m
        have hm1ne : (m : Rat) + 1 ≠ 0 := by grind
        grind
      unfold ratioTerm
      have hrew : centralProb m * centralProb (N - m) / (centralProb N * centralProb N) * W m (N - m) =
          (centralProb m / centralProb N) * ((centralProb (N - m) / centralProb N) * W m (N - m)) := by
        have huN : centralProb N ≠ 0 := by have := centralProb_pos N; grind
        grind
      rw [hrew]
      have hprod1 : (centralProb (N - m) / centralProb N) * W m (N - m) ≤
          2 * ((2 / ((m : Rat) + 1)) * (3 * (K : Rat) ^ 2 / (N : Rat))) := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hW2 (rat_div_nonneg (Rat.le_of_lt (centralProb_pos (N - m))) (centralProb_pos N))
        have h2 := Rat.mul_le_mul_of_nonneg_right hu_ratio
          (Rat.mul_nonneg (rat_div_nonneg (by grind : (0 : Rat) ≤ 2) (by grind : (0 : Rat) < (m : Rat) + 1))
            (rat_div_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 3) (Rat.le_of_lt (rat_pow_pos hK_pos 2))) hN_pos))
        exact Rat.le_trans h1 h2
      have hprod2 := Rat.mul_le_mul_of_nonneg_left hprod1 (rat_div_nonneg (Rat.le_of_lt (centralProb_pos m)) (centralProb_pos N))
      have hRHS : (centralProb m / centralProb N) * (2 * ((2 / ((m : Rat) + 1)) * (3 * (K : Rat) ^ 2 / (N : Rat)))) =
          (12 * (K : Rat) ^ 2 / ((N : Rat) * centralProb N)) * ((catalan m : Rat) / ((4 : Rat) ^ m)) := by
        rw [← hcat_eq]
        have huN : centralProb N ≠ 0 := by have := centralProb_pos N; grind
        have hN_ne : (N : Rat) ≠ 0 := by grind
        have hm1ne : (m : Rat) + 1 ≠ 0 := by grind
        grind
      rw [hRHS] at hprod2
      exact hprod2
    -- Sum hpt over i = 0 .. mL - 2
    have hsum1 : ratSum (fun i => ratioTerm N (i + 1)) (mL - 1) ≤
        (12 * (K : Rat) ^ 2 / ((N : Rat) * centralProb N)) *
        ratSum (fun i => (catalan (i + 1) : Rat) / ((4 : Rat) ^ (i + 1))) (mL - 1) := by
      rw [← ratSum_mul_left]
      exact ratSum_le hpt
    have hcat_sum : ratSum (fun i => (catalan (i + 1) : Rat) / ((4 : Rat) ^ (i + 1))) (mL - 1) ≤ 2 := by
      have hfull := catalan_weighted_sum mL
      rw [hmL_eq, ratSum_succ_shift] at hfull
      have h0 : (catalan 0 : Rat) / (4 : Rat) ^ 0 = 1 := by
        simp only [catalan_zero, Rat.pow_zero]; grind
      have hu_pos : 0 < centralProb ((mL - 1) + 1) := centralProb_pos _
      rw [h0] at hfull
      grind
    have hcoeff_nn : 0 ≤ 12 * (K : Rat) ^ 2 / ((N : Rat) * centralProb N) :=
      rat_div_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt (rat_pow_pos hK_pos 2)))
                     (Rat.mul_pos hN_pos (centralProb_pos N))
    have hsum2 := Rat.le_trans hsum1 (Rat.mul_le_mul_of_nonneg_left hcat_sum hcoeff_nn)
    have hsum3 : (12 * (K : Rat) ^ 2 / ((N : Rat) * centralProb N)) * 2 ≤ 6 / (K : Rat) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hinv_NuN
        (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 24) (Rat.le_of_lt (rat_pow_pos hK_pos 2)))
      have hL : 24 * (K : Rat) ^ 2 * (1 / ((N : Rat) * centralProb N)) =
          (12 * (K : Rat) ^ 2 / ((N : Rat) * centralProb N)) * 2 := by
        have : (N : Rat) * centralProb N ≠ 0 := by have := Rat.mul_pos hN_pos (centralProb_pos N); grind
        grind
      have hR : 24 * (K : Rat) ^ 2 * (1 / (4 * (K : Rat) ^ 3)) = 6 / (K : Rat) := by
        have hK_ne : (K : Rat) ≠ 0 := by grind
        have hK3 : (K : Rat) ^ 3 = (K : Rat) ^ 2 * (K : Rat) := Rat.pow_succ _ 2
        have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
        rw [hK3]; grind
      rw [hL, hR] at h1
      exact h1
    exact Rat.le_trans hsum2 hsum3
  grind

/-- Middle-strip bound: sum over m in [mL, m1] is <= 80 / K. -/
theorem middle_strip_bound (K N : Nat) (hK : 10 ≤ K) (hN : 100 * K ^ 6 ≤ N) :
    let M := K ^ 4
    let iEnd := K ^ 4 - K ^ 3
    let mL := N / 2 - N / (4 * K)
    let m1 := gridPt M N iEnd
    ratSum (fun j => ratioTerm N (mL + j)) (m1 + 1 - mL) ≤ 80 / (K : Rat) := by
  intro M iEnd mL m1
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hN_pos : (0 : Rat) < (N : Rat) := by
    have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
    have : 1 ≤ N := by omega
    have := Rat.natCast_le_natCast.mpr this; grind
  -- Show m1 <= N/2 + N/K + 2, so m1 + 1 - mL <= 2*N / K
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hm1_upper : m1 ≤ N / 2 + N / K + 2 := by
    have hK_alg : 2 * K * (M * M) ≤ (M * M + iEnd * iEnd) * (K + 2) := by
      have hM_eq : M = K * K ^ 3 := by
        change K ^ 4 = K * K ^ 3; rw [Nat.pow_succ, Nat.mul_comm]
      have hi_eq : iEnd = (K - 1) * K ^ 3 := by
        change M - K ^ 3 = (K - 1) * K ^ 3
        rw [hM_eq, Nat.sub_mul, Nat.one_mul]
      let P := K ^ 3 * K ^ 3
      have hMM : M * M = K * K * P := by rw [hM_eq]; dsimp only [P]; grind
      have hii : iEnd * iEnd = (K - 1) * (K - 1) * P := by rw [hi_eq]; dsimp only [P]; grind
      rw [hMM, hii, ← Nat.add_mul]
      have hcoeff : 2 * K * (K * K) ≤ (K * K + (K - 1) * (K - 1)) * (K + 2) := by
        let K' := K - 10
        have hKe : K = K' + 10 := by omega
        have hKe1 : K - 1 = K' + 9 := by omega
        rw [hKe1, hKe]; grind
      calc 2 * K * (K * K * P)
          = (2 * K * (K * K)) * P := by grind
        _ ≤ ((K * K + (K - 1) * (K - 1)) * (K + 2)) * P := Nat.mul_le_mul_right P hcoeff
        _ = (K * K + (K - 1) * (K - 1)) * P * (K + 2) := by grind
    have hN_est : (K + 2) * N ≤ 2 * K * (N / 2 + N / K + 2) := by
      have h1 : N ≤ 2 * (N / 2) + 1 := by omega
      have h2 : N ≤ K * (N / K) + K := by
        have hm := Nat.mod_lt N (by omega : 0 < K)
        have hd := Nat.div_add_mod N K
        omega
      have a1 := Nat.mul_le_mul_left K h1
      have a2 := Nat.mul_le_mul_left 2 h2
      have h4 : (K + 2) * N = K * N + 2 * N := Nat.add_mul K 2 N
      have h5 : K * (2 * (N / 2) + 1) + 2 * (K * (N / K) + K) ≤ 2 * K * (N / 2 + N / K + 2) := by grind
      omega
    have hmul : 2 * K * (M * M * N) ≤ 2 * K * ((M * M + iEnd * iEnd) * (N / 2 + N / K + 2)) := by
      calc 2 * K * (M * M * N)
          = (2 * K * (M * M)) * N := by grind
        _ ≤ ((M * M + iEnd * iEnd) * (K + 2)) * N := Nat.mul_le_mul_right N hK_alg
        _ = (M * M + iEnd * iEnd) * ((K + 2) * N) := by grind
        _ ≤ (M * M + iEnd * iEnd) * (2 * K * (N / 2 + N / K + 2)) := Nat.mul_le_mul_left _ hN_est
        _ = 2 * K * ((M * M + iEnd * iEnd) * (N / 2 + N / K + 2)) := by grind
    have hle : M * M * N ≤ (M * M + iEnd * iEnd) * (N / 2 + N / K + 2) :=
      Nat.le_of_mul_le_mul_left hmul (by omega)
    have hden_pos : 0 < M * M + iEnd * iEnd := by
      have : 0 < M * M := Nat.mul_pos hM_pos hM_pos; omega
    unfold m1 gridPt
    calc (M * M * N) / (M * M + iEnd * iEnd)
        ≤ ((M * M + iEnd * iEnd) * (N / 2 + N / K + 2)) / (M * M + iEnd * iEnd) := Nat.div_le_div_right hle
      _ = N / 2 + N / K + 2 := Nat.mul_div_cancel_left _ hden_pos
  -- Bound each term ratioTerm N m for m in [mL, m1] by 40 / N
  have hK6 : 10 ^ 6 ≤ K ^ 6 := Nat.pow_le_pow_left hK 6
  have hNK : 4 * K ≤ N := by
    have : K ≤ K ^ 6 := Nat.le_self_pow (by omega) K; omega
  have hterm : ∀ j, j < m1 + 1 - mL → ratioTerm N (mL + j) ≤ 40 / (N : Rat) := by
    intro j hj
    let m := mL + j
    have hm_lo : N / 4 ≤ m := by
      have hdiv : N / (4 * K) ≤ N / 40 := Nat.div_le_div_left (by omega) (by omega)
      omega
    have hm_hi : m ≤ 3 * N / 4 := by
      have hdiv : N / K ≤ N / 10 := Nat.div_le_div_left (by omega) (by omega)
      omega
    have hm1 : 1 ≤ m := by omega
    have hnm1 : 1 ≤ N - m := by omega
    have hW := W_le_two_div m (N - m) hm1
    have hW8 : W m (N - m) ≤ 8 / (N : Rat) := by
      have h1 : N ≤ 4 * (m + 1) := by omega
      have h1r : (N : Rat) ≤ 4 * ((m : Rat) + 1) := by
        have := Rat.natCast_le_natCast.mpr h1
        simpa [rat_natCast_add, rat_natCast_mul] using this
      have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
      have h2 : 2 / ((m : Rat) + 1) ≤ 8 / (N : Rat) := by
        have hpos := Rat.mul_pos hN_pos (by grind : (0 : Rat) < (m : Rat) + 1)
        have hmul := Rat.mul_le_mul_of_nonneg_right h1r (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
        have h2' := Rat.mul_le_mul_of_nonneg_left hmul (by grind : (0 : Rat) ≤ 2)
        have hL : 2 * ((N : Rat) * ((N : Rat) * ((m : Rat) + 1))⁻¹) = 2 / ((m : Rat) + 1) := by
          have : (N : Rat) ≠ 0 := by grind
          have : (m : Rat) + 1 ≠ 0 := by grind
          grind
        have hR : 2 * (4 * ((m : Rat) + 1) * ((N : Rat) * ((m : Rat) + 1))⁻¹) = 8 / (N : Rat) := by
          have : (N : Rat) ≠ 0 := by grind
          have : (m : Rat) + 1 ≠ 0 := by grind
          grind
        rw [hL, hR] at h2'; exact h2'
      exact Rat.le_trans hW h2
    -- Bound (u_m * u_{N-m}) / (u_N * u_N) <= 5
    have hur : (centralProb m * centralProb (N - m)) / (centralProb N * centralProb N) ≤ 5 := by
      have hnn := rat_div_nonneg (Rat.le_of_lt (Rat.mul_pos (centralProb_pos m) (centralProb_pos (N - m))))
                                 (Rat.mul_pos (centralProb_pos N) (centralProb_pos N))
      apply rat_le_of_sq_le hnn (by grind)
      have heq : ((centralProb m * centralProb (N - m)) / (centralProb N * centralProb N)) ^ 2 =
          (centralProb m / centralProb N) ^ 2 * (centralProb (N - m) / centralProb N) ^ 2 := by
        rw [rat_pow_two, rat_pow_two, rat_pow_two]
        have huN : centralProb N ≠ 0 := by have := centralProb_pos N; grind
        grind
      rw [heq]
      have h1 := centralProb_ratio_sq_le m N hm1
      have h2 := centralProb_ratio_sq_le (N - m) N hnm1
      have hsq_nn1 : 0 ≤ (centralProb m / centralProb N) ^ 2 := by
        rw [rat_pow_two]; have := Rat.le_of_lt (rat_div_pos (centralProb_pos m) (centralProb_pos N))
        exact Rat.mul_nonneg this this
      have hsq_nn2 : 0 ≤ ((N : Rat) + 1 / 2) / ((N - m : Nat) : Rat) :=
        rat_div_nonneg (by grind) (by have := Rat.natCast_le_natCast.mpr hnm1; grind)
      have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2 hsq_nn1)
                                 (Rat.mul_le_mul_of_nonneg_right h1 hsq_nn2)
      -- Each factor ((N + 1/2) / m) <= 5 and ((N + 1/2) / (N - m)) <= 5!
      have hbnd : ∀ x : Nat, N / 4 ≤ x → ((N : Rat) + 1 / 2) / (x : Rat) ≤ 5 := by
        intro x hx
        have hx1 : 1 ≤ x := by omega
        have hx_pos : (0 : Rat) < (x : Rat) := by have := Rat.natCast_le_natCast.mpr hx1; grind
        have hnat : N + 1 ≤ 5 * x := by omega
        have hrat : (N : Rat) + 1 / 2 ≤ 5 * (x : Rat) := by
          have := Rat.natCast_le_natCast.mpr hnat
          simp only [rat_natCast_add, rat_natCast_mul] at this; grind
        have hdiv := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hx_pos))
        have hR : 5 * (x : Rat) * (x : Rat)⁻¹ = 5 := by grind
        rw [← Rat.div_def, hR] at hdiv; exact hdiv
      have hf1 := hbnd m hm_lo
      have hf2 := hbnd (N - m) (by omega)
      have h25 : (((N : Rat) + 1 / 2) / (m : Rat)) * (((N : Rat) + 1 / 2) / ((N - m : Nat) : Rat)) ≤ 5 ^ 2 := by
        have hm_pos : (0 : Rat) < (m : Rat) := by have := Rat.natCast_le_natCast.mpr hm1; grind
        have h1' := Rat.mul_le_mul_of_nonneg_left hf2 (rat_div_nonneg (by grind : (0 : Rat) ≤ (N : Rat) + 1 / 2) hm_pos)
        have h2' := Rat.mul_le_mul_of_nonneg_right hf1 (by grind : (0 : Rat) ≤ 5)
        rw [rat_pow_two]; exact Rat.le_trans h1' h2'
      exact Rat.le_trans hprod h25
    unfold ratioTerm
    have h1 := Rat.mul_le_mul_of_nonneg_left hW8
      (rat_div_nonneg (Rat.le_of_lt (Rat.mul_pos (centralProb_pos m) (centralProb_pos (N - m))))
                      (Rat.mul_pos (centralProb_pos N) (centralProb_pos N)))
    have h2 := Rat.mul_le_mul_of_nonneg_right hur (rat_div_nonneg (by grind : (0 : Rat) ≤ 8) hN_pos)
    have h40 : 5 * (8 / (N : Rat)) = 40 / (N : Rat) := by grind
    rw [h40] at h2
    exact Rat.le_trans h1 h2
  -- Sum hterm over m1 + 1 - mL terms
  have hsum_const : ∀ (c : Rat) (len : Nat), ratSum (fun _ => c) len = (len : Rat) * c := by
    intro c len
    induction len with
    | zero => simp only [ratSum]; grind
    | succ l ihl => rw [ratSum_succ, ihl, rat_natCast_add]; grind
  have hsum1 : ratSum (fun j => ratioTerm N (mL + j)) (m1 + 1 - mL) ≤
      ((m1 + 1 - mL : Nat) : Rat) * (40 / (N : Rat)) := by
    rw [← hsum_const]
    exact ratSum_le hterm
  -- Bound m1 + 1 - mL <= 2 * N / K (as Rationals: (m1 + 1 - mL : Rat) <= 2 * N / K)
  have hlen_le : ((m1 + 1 - mL : Nat) : Rat) ≤ 2 * (N : Rat) / (K : Rat) := by
    have hdiv_le : N / (4 * K) ≤ N / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h1 : m1 + 1 - mL ≤ N / K + N / (4 * K) + 3 := by
      have hm1_u : m1 ≤ N / 2 + N / K + 2 := hm1_upper
      have hmL_e : mL + N / (4 * K) = N / 2 := Nat.sub_add_cancel hdiv_le
      apply Nat.sub_le_of_le_add
      calc m1 + 1 ≤ (N / 2 + N / K + 2) + 1 := Nat.add_le_add_right hm1_u 1
        _ = (mL + N / (4 * K)) + N / K + 3 := by rw [hmL_e]
        _ = N / K + N / (4 * K) + 3 + mL := by omega
    have h2 : (m1 + 1 - mL) * K ≤ 2 * N := by
      have ha : (N / K) * K ≤ N := Nat.div_mul_le_self N K
      have hb : (N / (4 * K)) * (4 * K) ≤ N := Nat.div_mul_le_self N (4 * K)
      have hb' : 4 * ((N / (4 * K)) * K) ≤ N := by grind
      have h3K : 3 * K ≤ N / 4 := by
        have : K ≤ K ^ 6 := Nat.le_self_pow (by omega) K; omega
      have hmul1 : (m1 + 1 - mL) * K ≤ (N / K + N / (4 * K) + 3) * K := Nat.mul_le_mul_right K h1
      have hmul2 : (N / K + N / (4 * K) + 3) * K = (N / K) * K + (N / (4 * K)) * K + 3 * K := by grind
      omega
    have h2r : ((m1 + 1 - mL : Nat) : Rat) * (K : Rat) ≤ 2 * (N : Rat) := by
      have := Rat.natCast_le_natCast.mpr h2
      simpa [rat_natCast_mul] using this
    have hdiv := Rat.mul_le_mul_of_nonneg_right h2r (Rat.le_of_lt (Rat.inv_pos.mpr hK_pos))
    have hL : ((m1 + 1 - mL : Nat) : Rat) * (K : Rat) * (K : Rat)⁻¹ = ((m1 + 1 - mL : Nat) : Rat) := by grind
    rw [hL, ← Rat.div_def] at hdiv
    exact hdiv
  have hfinal := Rat.mul_le_mul_of_nonneg_right hlen_le (rat_div_nonneg (by grind : (0 : Rat) ≤ 40) hN_pos)
  have hR : 2 * (N : Rat) / (K : Rat) * (40 / (N : Rat)) = 80 / (K : Rat) := by
    have : (N : Rat) ≠ 0 := by grind
    have : (K : Rat) ≠ 0 := by grind
    grind
  rw [hR] at hfinal
  exact Rat.le_trans hsum1 hfinal

/-- Right-tail bound: sum over m in (m2, N] is <= 4 / K. -/
theorem right_tail_bound (K N : Nat) (hK : 10 ≤ K) (hN : 100 * K ^ 6 ≤ N) :
    let M := K ^ 4
    let iStart := K ^ 2
    let m2 := gridPt M N iStart
    ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) ≤ 4 / (K : Rat) := by
  intro M iStart m2
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hK4_pos : 0 < K ^ 4 := Nat.pow_pos (by omega)
  have hN_ge : 100 * K ^ 4 ≤ N := by
    have hle : K ^ 4 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hN_pos : (0 : Rat) < (N : Rat) := by
    have : 1 ≤ N := by omega
    have := Rat.natCast_le_natCast.mpr this; grind
  have hm2_le : m2 ≤ N := gridPt_le_N M N iStart
  -- Show N - m2 <= N / K^4 + 1
  have htail_len : N - m2 ≤ N / K ^ 4 + 1 := by
    -- m2 = M^2 * N / (M^2 + iStart^2) = K^8 * N / (K^8 + K^4) = K^4 * N / (K^4 + 1)
    -- So (N - m2) * (K^4 + 1) <= N + K^4
    have hMM : M * M = K ^ 4 * K ^ 4 := by rfl
    have hii : iStart * iStart = K ^ 4 := by
      change K ^ 2 * K ^ 2 = K ^ 4
      simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have hm2_eq : m2 = (K ^ 4 * N) / (K ^ 4 + 1) := by
      unfold m2 gridPt
      rw [hMM, hii]
      have hnum : K ^ 4 * K ^ 4 * N = K ^ 4 * (K ^ 4 * N) := by grind
      have hden : K ^ 4 * K ^ 4 + K ^ 4 = K ^ 4 * (K ^ 4 + 1) := by grind
      rw [hnum, hden, Nat.mul_div_mul_left _ _ hK4_pos]
    have hdiv_ge : K ^ 4 * N ≤ (m2 + 1) * (K ^ 4 + 1) := by
      rw [hm2_eq]
      have hmod := Nat.mod_lt (K ^ 4 * N) (by omega : 0 < K ^ 4 + 1)
      have hdiv := Nat.div_add_mod (K ^ 4 * N) (K ^ 4 + 1)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (K ^ 4 + 1)]
      omega
    -- Hence (N - (m2 + 1)) * K^4 <= N? Wait: (m2 + 1)*(K^4 + 1) = (m2 + 1)*K^4 + m2 + 1 <= (m2 + 1)*K^4 + N + 1
    -- So K^4 * N <= (m2 + 1) * K^4 + N + 1 => (N - m2 - 1) * K^4 <= N + 1!
    -- Even simpler: (N - m2 - 1) * K^4 <= N => N - m2 - 1 <= N / K^4 => N - m2 <= N / K^4 + 1!
    by_cases h0 : N = m2
    · rw [h0, Nat.sub_self]; exact Nat.zero_le _
    · have hm2_lt : m2 + 1 ≤ N := by omega
      have hstep : (N - (m2 + 1)) * K ^ 4 ≤ N := by
        have h1 : K ^ 4 * N = (N - (m2 + 1)) * K ^ 4 + (m2 + 1) * K ^ 4 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hm2_lt, Nat.mul_comm]
        have h2 : (m2 + 1) * (K ^ 4 + 1) = (m2 + 1) * K ^ 4 + (m2 + 1) := by grind
        omega
      have hdiv_le : N - (m2 + 1) ≤ N / K ^ 4 := by
        calc N - (m2 + 1)
            = ((N - (m2 + 1)) * K ^ 4) / K ^ 4 := (Nat.mul_div_cancel _ hK4_pos).symm
          _ ≤ N / K ^ 4 := Nat.div_le_div_right hstep
      omega
  -- Reverse index: k = N - (m2 + 1 + j) runs from 0 to N - m2 - 1
  have hrev :
      ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) =
      ratSum (fun k => ratioTerm N (N - k)) (N - m2) := by
    have hrev_gen : ∀ (f : Nat → Rat) (n : Nat),
        ratSum f n = ratSum (fun i => f (n - 1 - i)) n := by
      intro f n
      induction n with
      | zero => rfl
      | succ l ihl =>
        rw [ratSum_succ, ratSum_succ_shift]
        have h0 : l + 1 - 1 - 0 = l := by omega
        rw [h0, Rat.add_comm]
        congr 1
        rw [ihl]
        apply ratSum_congr; intro i hi
        have : l + 1 - 1 - (i + 1) = l - 1 - i := by omega
        rw [this]
    rw [hrev_gen _ (N - m2)]
    apply ratSum_congr; intro k hk
    have : m2 + 1 + (N - m2 - 1 - k) = N - k := by omega
    rw [this]
  rw [hrev]
  -- Pointwise bound: for k < N - m2, ratioTerm N (N - k) <= (8 / (N * u_N)) * u_k
  have hpt : ∀ k, k < N - m2 →
      ratioTerm N (N - k) ≤ (8 / ((N : Rat) * centralProb N)) * centralProb k := by
    intro k hk
    have hm_ge : N / 2 ≤ N - k := by
      have hK4_ge : 10000 ≤ K ^ 4 := by
        have : 10 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hK 4; omega
      have hdiv : N / K ^ 4 ≤ N / 10000 := Nat.div_le_div_left hK4_ge (by omega)
      omega
    have hm1 : 1 ≤ N - k := by omega
    have hW := W_le_two_div (N - k) k hm1
    have hW4 : W (N - k) k ≤ 4 / (N : Rat) := by
      have h1 : N ≤ 2 * ((N - k) + 1) := by omega
      have h1r : (N : Rat) ≤ 2 * (((N - k : Nat) : Rat) + 1) := by
        have := Rat.natCast_le_natCast.mpr h1
        simpa [rat_natCast_add, rat_natCast_mul] using this
      have hnn := rat_natCast_nonneg (N - k)
      have hpos := Rat.mul_pos hN_pos (by grind : (0 : Rat) < ((N - k : Nat) : Rat) + 1)
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_right h1r (Rat.le_of_lt (Rat.inv_pos.mpr hpos))) (by grind : (0 : Rat) ≤ 2)
      have hL : 2 * ((N : Rat) * ((N : Rat) * (((N - k : Nat) : Rat) + 1))⁻¹) =
          2 / (((N - k : Nat) : Rat) + 1) := by
        have : (N : Rat) ≠ 0 := by grind
        have : ((N - k : Nat) : Rat) + 1 ≠ 0 := by grind
        grind
      have hR : 2 * (2 * (((N - k : Nat) : Rat) + 1) * ((N : Rat) * (((N - k : Nat) : Rat) + 1))⁻¹) =
          4 / (N : Rat) := by
        have : (N : Rat) ≠ 0 := by grind
        have : ((N - k : Nat) : Rat) + 1 ≠ 0 := by grind
        grind
      rw [hL, hR] at h2
      exact Rat.le_trans hW h2
    have hu_rat : centralProb (N - k) / centralProb N ≤ 2 := by
      apply rat_le_of_sq_le (rat_div_nonneg (Rat.le_of_lt (centralProb_pos _)) (centralProb_pos N)) (by grind)
      have h1 := centralProb_ratio_sq_le (N - k) N hm1
      have h2 : ((N : Rat) + 1 / 2) / ((N - k : Nat) : Rat) ≤ 2 ^ 2 := by
        have hnat : N + 1 ≤ 4 * (N - k) := by omega
        have hrat : (N : Rat) + 1 / 2 ≤ 4 * ((N - k : Nat) : Rat) := by
          have := Rat.natCast_le_natCast.mpr hnat
          simp only [rat_natCast_add, rat_natCast_mul] at this; grind
        have hpos : (0 : Rat) < ((N - k : Nat) : Rat) := by have := Rat.natCast_le_natCast.mpr hm1; grind
        have hdiv := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
        have hR : 4 * ((N - k : Nat) : Rat) * ((N - k : Nat) : Rat)⁻¹ = 4 := by grind
        rw [← Rat.div_def, hR] at hdiv; rw [rat_pow_two]; grind
      exact Rat.le_trans h1 h2
    unfold ratioTerm
    have hsub : N - (N - k) = k := by omega
    rw [hsub]
    have hrew : centralProb (N - k) * centralProb k / (centralProb N * centralProb N) * W (N - k) k =
        (centralProb k / centralProb N) * ((centralProb (N - k) / centralProb N) * W (N - k) k) := by
      have huN : centralProb N ≠ 0 := by have := centralProb_pos N; grind
      grind
    rw [hrew]
    have hprod1 : (centralProb (N - k) / centralProb N) * W (N - k) k ≤ 2 * (4 / (N : Rat)) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hW4 (rat_div_nonneg (Rat.le_of_lt (centralProb_pos (N - k))) (centralProb_pos N))
      have h2 := Rat.mul_le_mul_of_nonneg_right hu_rat (rat_div_nonneg (by grind : (0 : Rat) ≤ 4) hN_pos)
      exact Rat.le_trans h1 h2
    have hprod2 := Rat.mul_le_mul_of_nonneg_left hprod1 (rat_div_nonneg (Rat.le_of_lt (centralProb_pos k)) (centralProb_pos N))
    have hR : (centralProb k / centralProb N) * (2 * (4 / (N : Rat))) =
        (8 / ((N : Rat) * centralProb N)) * centralProb k := by
      have : (N : Rat) ≠ 0 := by grind
      have : centralProb N ≠ 0 := by have := centralProb_pos N; grind
      grind
    rw [hR] at hprod2
    exact hprod2
  -- Sum hpt over k < N - m2
  by_cases hlen0 : N - m2 = 0
  · rw [hlen0]; simp only [ratSum]; exact rat_div_nonneg (by grind) hK_pos
  · have hsum1 : ratSum (fun k => ratioTerm N (N - k)) (N - m2) ≤
        (8 / ((N : Rat) * centralProb N)) * ratSum centralProb (N - m2) := by
      rw [← ratSum_mul_left]
      exact ratSum_le hpt
    have hL_eq : N - m2 = (N - m2 - 1) + 1 := by omega
    have htele : ratSum centralProb (N - m2) = 2 * (((N - m2 : Nat) : Rat) * centralProb (N - m2)) := by
      have h := centralProb_sum (N - m2 - 1)
      have hcast : (((N - m2 - 1 : Nat) : Rat) + 1) = ((N - m2 : Nat) : Rat) := by
        rw [hL_eq, rat_natCast_add]; grind
      rw [← hL_eq] at h
      rw [h, hcast]
    rw [htele] at hsum1
    have hfinal : (8 / ((N : Rat) * centralProb N)) * (2 * (((N - m2 : Nat) : Rat) * centralProb (N - m2))) ≤
        4 / (K : Rat) := by
      have hrew : (8 / ((N : Rat) * centralProb N)) * (2 * (((N - m2 : Nat) : Rat) * centralProb (N - m2))) =
          (16 * ((N - m2 : Nat) : Rat) / (N : Rat)) * (centralProb (N - m2) / centralProb N) := by
        have : (N : Rat) ≠ 0 := by grind
        have : centralProb N ≠ 0 := by have := centralProb_pos N; grind
        grind
      rw [hrew]
      have hnn : 0 ≤ (16 * ((N - m2 : Nat) : Rat) / (N : Rat)) * (centralProb (N - m2) / centralProb N) :=
        Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 16) (rat_natCast_nonneg _)) hN_pos)
                       (rat_div_nonneg (Rat.le_of_lt (centralProb_pos _)) (centralProb_pos N))
      apply rat_le_of_sq_le hnn (rat_div_nonneg (by grind : (0 : Rat) ≤ 4) hK_pos)
      rw [rat_mul_pow_two]
      have hrat_sq := centralProb_ratio_sq_le (N - m2) N (by omega)
      have hsq_nn : 0 ≤ (16 * ((N - m2 : Nat) : Rat) / (N : Rat)) ^ 2 := by
        rw [rat_pow_two]
        have := rat_div_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 16) (rat_natCast_nonneg (N - m2))) hN_pos
        exact Rat.mul_nonneg this this
      have h1 := Rat.mul_le_mul_of_nonneg_left hrat_sq hsq_nn
      -- Simplify: (16*(N-m2)/N)^2 * ((N+1/2)/(N-m2)) = 256 * (N-m2) * (N+1/2) / N^2
      -- Since N - m2 <= N / K^4 + 1 <= 2*N / K^4 and N + 1/2 <= 2*N:
      -- <= 256 * (2*N / K^4) * (2*N) / N^2 = 1024 / K^4 <= 16 / K^2 = (4 / K)^2 (since K >= 10 => K^2 >= 100 >= 64)!
      have hlen2 : ((N - m2 : Nat) : Rat) ≤ 2 * (N : Rat) / ((K : Rat) ^ 4) := by
        have hnat : (N - m2) * K ^ 4 ≤ 2 * N := by
          have ha : (N / K ^ 4) * K ^ 4 ≤ N := Nat.div_mul_le_self N (K ^ 4)
          have hmul := Nat.mul_le_mul_right (K ^ 4) htail_len
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hpow_c : ((K ^ 4 : Nat) : Rat) = (K : Rat) ^ 4 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Rat.pow_succ, Rat.pow_zero, rat_natCast_mul]; grind
        have hrat : ((N - m2 : Nat) : Rat) * (K : Rat) ^ 4 ≤ 2 * (N : Rat) := by
          have := Rat.natCast_le_natCast.mpr hnat
          rw [rat_natCast_mul, rat_natCast_mul, hpow_c] at this; exact this
        have hK4_r : (0 : Rat) < (K : Rat) ^ 4 := rat_pow_pos hK_pos 4
        have hdiv := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hK4_r))
        have hL : ((N - m2 : Nat) : Rat) * (K : Rat) ^ 4 * ((K : Rat) ^ 4)⁻¹ = ((N - m2 : Nat) : Rat) := by
          have : (K : Rat) ^ 4 ≠ 0 := by grind
          grind
        rw [hL, ← Rat.div_def] at hdiv; exact hdiv
      have hsimp : (16 * ((N - m2 : Nat) : Rat) / (N : Rat)) ^ 2 * (((N : Rat) + 1 / 2) / ((N - m2 : Nat) : Rat)) =
          256 * ((N - m2 : Nat) : Rat) * ((N : Rat) + 1 / 2) / ((N : Rat) * (N : Rat)) := by
        rw [rat_pow_two]
        have hN_ne : (N : Rat) ≠ 0 := by grind
        have hL_ne : ((N - m2 : Nat) : Rat) ≠ 0 := by
          have : 1 ≤ N - m2 := by omega
          have := Rat.natCast_le_natCast.mpr this; grind
        grind
      rw [hsimp] at h1
      have hN2 : (N : Rat) + 1 / 2 ≤ 2 * (N : Rat) := by
        have : (1 : Rat) ≤ (N : Rat) := by
          have : 1 ≤ N := by omega
          exact Rat.natCast_le_natCast.mpr this
        grind
      have hnum : 256 * ((N - m2 : Nat) : Rat) * ((N : Rat) + 1 / 2) ≤
          256 * (2 * (N : Rat) / (K : Rat) ^ 4) * (2 * (N : Rat)) := by
        have ha := Rat.mul_le_mul_of_nonneg_left hlen2 (by grind : (0 : Rat) ≤ 256)
        have hb := Rat.mul_le_mul_of_nonneg_right ha (by grind : (0 : Rat) ≤ (N : Rat) + 1 / 2)
        have hc := Rat.mul_le_mul_of_nonneg_left hN2
          (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 256)
            (rat_div_nonneg (by grind : (0 : Rat) ≤ 2 * (N : Rat)) (rat_pow_pos hK_pos 4)))
        exact Rat.le_trans hb hc
      have hdivN2 := Rat.mul_le_mul_of_nonneg_right hnum (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hN_pos hN_pos)))
      have hR_simp : 256 * (2 * (N : Rat) / (K : Rat) ^ 4) * (2 * (N : Rat)) * ((N : Rat) * (N : Rat))⁻¹ =
          1024 / (K : Rat) ^ 4 := by
        have : (N : Rat) ≠ 0 := by grind
        have : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
        grind
      rw [← Rat.div_def, hR_simp] at hdivN2
      have hK4_bnd : 1024 / (K : Rat) ^ 4 ≤ (4 / (K : Rat)) ^ 2 := by
        have hK_ge10 : (10 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hK
        have hK2_ge : (64 : Rat) ≤ (K : Rat) ^ 2 := by
          rw [rat_pow_two]
          have := Rat.mul_le_mul_of_nonneg_left hK_ge10 (by grind : (0 : Rat) ≤ 10)
          have := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt hK_pos)
          grind
        have hK4_eq : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind
        have h16 : (1024 : Rat) ≤ 16 * (K : Rat) ^ 2 := by grind
        have hK4_pos_r : (0 : Rat) < (K : Rat) ^ 4 := rat_pow_pos hK_pos 4
        have hmul := Rat.mul_le_mul_of_nonneg_right h16 (Rat.le_of_lt (Rat.inv_pos.mpr hK4_pos_r))
        have hR2 : 16 * (K : Rat) ^ 2 * ((K : Rat) ^ 4)⁻¹ = (4 / (K : Rat)) ^ 2 := by
          rw [hK4_eq, rat_pow_two, rat_pow_two]
          have : (K : Rat) ≠ 0 := by grind
          grind
        rw [← Rat.div_def, hR2] at hmul; exact hmul
      exact Rat.le_trans (Rat.le_trans h1 hdivN2) hK4_bnd
    exact Rat.le_trans hsum1 hfinal

/-- Cell-level algebraic bounds for the rational grid x_i = 1 / (1 + (i/M)^2), t_i = i / M. -/
theorem rat_mul_inv_cancel (a b : Rat) (hb : b ≠ 0) : a * b * b⁻¹ = a := by grind

theorem rat_cancel_right (a b c : Rat) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * b * (c * b)⁻¹ = a / c := by grind

theorem rat_cancel_left (a b c : Rat) (ha : a ≠ 0) (hc : c ≠ 0) :
    b * a * (a * c)⁻¹ = b / c := by grind

theorem rat_alg_upper (t0 t1 d : Rat) (ht1 : t1 = t0 + d)
    (h1 : 1 + t0 * t0 ≠ 0) (h2 : 1 + t1 * t1 ≠ 0) (h3 : t0 ≠ 0) :
    (1 / (1 + t0 * t0) - 1 / (1 + t1 * t1)) / ((1 / (1 + t1 * t1)) * (1 / (1 + t1 * t1)) * t0) =
    d * (((t1 + t0) / t0) * ((1 + t1 * t1) / (1 + t0 * t0))) := by
  have hinv2 : (1 / (1 + t1 * t1)) ≠ 0 := by grind
  have hden : (1 / (1 + t1 * t1)) * (1 / (1 + t1 * t1)) * t0 ≠ 0 := by grind
  rw [ht1] at h2 hinv2 hden ⊢
  grind

theorem rat_alg_lower (t0 t1 d : Rat) (ht1 : t1 = t0 + d)
    (h1 : 1 + t0 * t0 ≠ 0) (h2 : 1 + t1 * t1 ≠ 0) (h3 : t1 ≠ 0) :
    (1 / (1 + t0 * t0) - 1 / (1 + t1 * t1)) / ((1 / (1 + t0 * t0)) * (1 / (1 + t0 * t0)) * t1) =
    d * (((t1 + t0) / t1) * ((1 + t0 * t0) / (1 + t1 * t1))) := by
  have hinv1 : (1 / (1 + t0 * t0)) ≠ 0 := by grind
  have hden : (1 / (1 + t0 * t0)) * (1 / (1 + t0 * t0)) * t1 ≠ 0 := by grind
  rw [ht1] at h2 h3 hden ⊢
  grind

theorem rat_quad_half_upper (k : Rat) (hk : k ≠ 0) :
    (1 / 2 + 1 / (4 * k)) * (1 + (1 - 1 / k) * (1 - 1 / k)) =
    1 - (2 * k * k - 1) / (4 * k * k * k) := by
  have hden : 4 * k * k * k ≠ 0 := by grind
  grind

theorem grid_cell_upper_alg (K M i : Nat) (hK : 10 ≤ K) (hM : M = K ^ 4)
    (hi1 : K ^ 2 ≤ i) (hi2 : i < K ^ 4 - K ^ 3) :
    let t0 : Rat := (i : Rat) / (M : Rat)
    let t1 : Rat := ((i + 1 : Nat) : Rat) / (M : Rat)
    let x0 : Rat := 1 / (1 + t0 ^ 2)
    let x1 : Rat := 1 / (1 + t1 ^ 2)
    (x0 - x1) / (x1 ^ 2 * t0) ≤ (2 + 8 / (K : Rat)) / (M : Rat) := by
  intro t0 t1 x0 x1
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hM_pos_n : 0 < M := by rw [hM]; exact Nat.pow_pos (by omega)
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM_pos_n; grind
  have hi_pos : 0 < i := by have : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega); omega
  have ht0_pos : 0 < t0 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr hi_pos; grind) hM_pos
  have ht1_pos : 0 < t1 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr (Nat.succ_pos i); grind) hM_pos
  have ht1_le1 : t1 ≤ 1 := by
    have hle : i + 1 ≤ M := by omega
    have hler := Rat.natCast_le_natCast.mpr hle
    have hdiv := Rat.mul_le_mul_of_nonneg_right hler (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hR : (M : Rat) * (M : Rat)⁻¹ = 1 := by grind
    rw [← Rat.div_def, hR] at hdiv; exact hdiv
  have ht0_ge : 1 / (K : Rat) ^ 2 ≤ t0 := by
    have hle : K ^ 2 ≤ i := hi1
    have hler : (K : Rat) ^ 2 ≤ (i : Rat) := by
      have := Rat.natCast_le_natCast.mpr hle; rw [rat_natCast_pow] at this; exact this
    have hdiv := Rat.mul_le_mul_of_nonneg_right hler (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hL : (K : Rat) ^ 2 * (M : Rat)⁻¹ = 1 / (K : Rat) ^ 2 := by
      rw [hM, rat_natCast_pow]
      have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by
        simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
      rw [hK4]; grind
    rw [hL, ← Rat.div_def] at hdiv; exact hdiv
  have ht1_eq : t1 = t0 + 1 / (M : Rat) := by
    dsimp only [t0, t1]; rw [rat_natCast_add]; grind
  have ht0_le_t1 : t0 ≤ t1 := by rw [ht1_eq]; have := rat_div_pos (by grind : (0 : Rat) < 1) hM_pos; grind
  have hd0_pos : 0 < 1 + t0 ^ 2 := by
    rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind
  have hd1_pos : 0 < 1 + t1 ^ 2 := by
    rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
  -- Algebraic identity: (x0 - x1) / (x1^2 * t0) = (1 / M) * ((t1 + t0) / t0) * ((1 + t1^2) / (1 + t0^2))
  have halg : (x0 - x1) / (x1 ^ 2 * t0) =
      (1 / (M : Rat)) * (((t1 + t0) / t0) * ((1 + t1 ^ 2) / (1 + t0 ^ 2))) := by
    dsimp only [x0, x1]
    rw [rat_pow_two, rat_pow_two, rat_pow_two]
    exact rat_alg_upper t0 t1 (1 / (M : Rat)) ht1_eq
      (by rw [← rat_pow_two]; grind) (by rw [← rat_pow_two]; grind) (by grind)
  rw [halg]
  -- Bound (t1 + t0) / t0 = 2 + 1 / (M * t0) <= 2 + 1 / K^2 <= 2 + 1 / K
  have hf1 : (t1 + t0) / t0 ≤ 2 + 1 / (K : Rat) := by
    have hK2_pos : 0 < (K : Rat) ^ 2 := rat_pow_pos hK_pos 2
    have h1 : 1 / (M : Rat) ≤ (1 / (K : Rat)) * t0 := by
      -- 1 / M = 1 / K^4 <= (1 / K) * (1 / K^2) = 1 / K^3 <= (1 / K) * t0
      have hK_ge1 : (1 : Rat) ≤ (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
      have h1a : 1 / (M : Rat) ≤ 1 / (K : Rat) ^ 3 := by
        rw [hM, rat_natCast_pow]
        have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 3 * (K : Rat) := Rat.pow_succ _ 3
        have hK3_pos : 0 < (K : Rat) ^ 3 := rat_pow_pos hK_pos 3
        have hle : (K : Rat) ^ 3 ≤ (K : Rat) ^ 4 := by
          rw [hK4]; have := Rat.mul_le_mul_of_nonneg_left hK_ge1 (Rat.le_of_lt hK3_pos); grind
        have hdiv := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK3_pos (rat_pow_pos hK_pos 4))))
        have hL : (K : Rat) ^ 3 * ((K : Rat) ^ 3 * (K : Rat) ^ 4)⁻¹ = 1 / (K : Rat) ^ 4 := by
          have : (K : Rat) ^ 3 ≠ 0 := by grind
          have : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
          grind
        have hR : (K : Rat) ^ 4 * ((K : Rat) ^ 3 * (K : Rat) ^ 4)⁻¹ = 1 / (K : Rat) ^ 3 := by
          have : (K : Rat) ^ 3 ≠ 0 := by grind
          have : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
          grind
        rw [hL, hR] at hdiv; exact hdiv
      have h1b : 1 / (K : Rat) ^ 3 = (1 / (K : Rat)) * (1 / (K : Rat) ^ 2) := by
        have hK3 : (K : Rat) ^ 3 = (K : Rat) ^ 2 * (K : Rat) := Rat.pow_succ _ 2
        have : (K : Rat) ≠ 0 := by grind
        have : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
        rw [hK3]; grind
      have h1c := Rat.mul_le_mul_of_nonneg_left ht0_ge (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos)
      rw [← h1b] at h1c
      exact Rat.le_trans h1a h1c
    have h2 : t1 + t0 ≤ (2 + 1 / (K : Rat)) * t0 := by rw [ht1_eq]; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.inv_pos.mpr ht0_pos))
    have hR := rat_mul_inv_cancel (2 + 1 / (K : Rat)) t0 (by grind)
    rw [← Rat.div_def, hR] at hdiv; exact hdiv
  -- Bound (1 + t1^2) / (1 + t0^2) <= 1 + 2 / K
  have hf2 : (1 + t1 ^ 2) / (1 + t0 ^ 2) ≤ 1 + 2 / (K : Rat) := by
    have hdiff : t1 ^ 2 - t0 ^ 2 ≤ 2 / (M : Rat) := by
      rw [rat_pow_two, rat_pow_two]
      have heq : t1 * t1 - t0 * t0 = (t1 - t0) * (t1 + t0) := by grind
      have hsum : t1 + t0 ≤ 2 := by grind
      rw [heq, ht1_eq]
      have h1 := Rat.mul_le_mul_of_nonneg_left (show t0 + 1 / (M : Rat) + t0 ≤ 2 by rw [← ht1_eq]; exact hsum) (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hM_pos)
      grind
    have hM_ge_K : (K : Rat) ≤ (M : Rat) := by
      have : K ≤ K ^ 4 := Nat.le_self_pow (by omega) K
      rw [hM]; exact Rat.natCast_le_natCast.mpr this
    have h2MK : 2 / (M : Rat) ≤ 2 / (K : Rat) := by
      have hdiv := Rat.mul_le_mul_of_nonneg_right hM_ge_K (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK_pos hM_pos)))
      have h2 := Rat.mul_le_mul_of_nonneg_left hdiv (by grind : (0 : Rat) ≤ 2)
      have hK_ne : (K : Rat) ≠ 0 := by grind
      have hM_ne : (M : Rat) ≠ 0 := by grind
      have hL : 2 * ((K : Rat) * ((K : Rat) * (M : Rat))⁻¹) = 2 / (M : Rat) := by grind
      have hR : 2 * ((M : Rat) * ((K : Rat) * (M : Rat))⁻¹) = 2 / (K : Rat) := by grind
      rw [hL, hR] at h2; exact h2
    have h1 : 1 + t1 ^ 2 ≤ (1 + 2 / (K : Rat)) * (1 + t0 ^ 2) := by
      have hd0_ge1 : 1 ≤ 1 + t0 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind
      have h2K_nn : 0 ≤ 2 / (K : Rat) := rat_div_nonneg (by grind : (0 : Rat) ≤ 2) hK_pos
      have hmul := Rat.mul_le_mul_of_nonneg_left hd0_ge1 h2K_nn
      grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hd0_pos))
    have hR := rat_mul_inv_cancel (1 + 2 / (K : Rat)) (1 + t0 ^ 2) (by grind)
    rw [← Rat.div_def, hR] at hdiv; exact hdiv
  have hprod : ((t1 + t0) / t0) * ((1 + t1 ^ 2) / (1 + t0 ^ 2)) ≤ 2 + 8 / (K : Rat) := by
    have ha := Rat.mul_le_mul_of_nonneg_left hf2 (rat_div_nonneg (by grind : 0 ≤ t1 + t0) ht0_pos)
    have hb := Rat.mul_le_mul_of_nonneg_right hf1 (by have := rat_div_nonneg (by grind : (0 : Rat) ≤ 2) hK_pos; grind : (0 : Rat) ≤ 1 + 2 / (K : Rat))
    have hc : (2 + 1 / (K : Rat)) * (1 + 2 / (K : Rat)) ≤ 2 + 8 / (K : Rat) := by
      have hK_ge1 : (1 : Rat) ≤ (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
      have h1K : 1 / (K : Rat) ≤ 1 := by
        have hdiv := Rat.mul_le_mul_of_nonneg_right hK_ge1 (Rat.le_of_lt (Rat.inv_pos.mpr hK_pos))
        have hR : (K : Rat) * (K : Rat)⁻¹ = 1 := by grind
        rw [hR] at hdiv; grind
      have hsq : (1 / (K : Rat)) * (2 / (K : Rat)) ≤ 2 / (K : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_right h1K (rat_div_nonneg (by grind : (0 : Rat) ≤ 2) hK_pos)
        grind
      have h1K_nn : (0 : Rat) ≤ 1 / (K : Rat) := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
      grind
    exact Rat.le_trans (Rat.le_trans ha hb) hc
  have hfinal := Rat.mul_le_mul_of_nonneg_left hprod (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hM_pos)
  have hR : 1 / (M : Rat) * (2 + 8 / (K : Rat)) = (2 + 8 / (K : Rat)) / (M : Rat) := by grind
  rw [hR] at hfinal; exact hfinal

theorem grid_cell_lower_alg (K M i : Nat) (hK : 10 ≤ K) (hM : M = K ^ 4)
    (hi1 : K ^ 2 ≤ i) (hi2 : i < K ^ 4 - K ^ 3) :
    let t0 : Rat := (i : Rat) / (M : Rat)
    let t1 : Rat := ((i + 1 : Nat) : Rat) / (M : Rat)
    let x0 : Rat := 1 / (1 + t0 ^ 2)
    let x1 : Rat := 1 / (1 + t1 ^ 2)
    (2 - 6 / (K : Rat)) / (M : Rat) ≤ (x0 - x1) / (x0 ^ 2 * t1) := by
  intro t0 t1 x0 x1
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hM_pos_n : 0 < M := by rw [hM]; exact Nat.pow_pos (by omega)
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM_pos_n; grind
  have hi_pos : 0 < i := by have : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega); omega
  have ht0_pos : 0 < t0 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr hi_pos; grind) hM_pos
  have ht1_eq : t1 = t0 + 1 / (M : Rat) := by
    dsimp only [t0, t1]; rw [rat_natCast_add]; grind
  have ht0_le_t1 : t0 ≤ t1 := by rw [ht1_eq]; have := rat_div_pos (by grind : (0 : Rat) < 1) hM_pos; grind
  have ht1_pos : 0 < t1 := by rw [ht1_eq]; have := rat_div_pos (by grind : (0 : Rat) < 1) hM_pos; grind
  have ht1_le1 : t1 ≤ 1 := by
    have hle : i + 1 ≤ M := by omega
    have hler := Rat.natCast_le_natCast.mpr hle
    have hdiv := Rat.mul_le_mul_of_nonneg_right hler (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hR : (M : Rat) * (M : Rat)⁻¹ = 1 := by grind
    rw [← Rat.div_def, hR] at hdiv; exact hdiv
  have ht0_ge : 1 / (K : Rat) ^ 2 ≤ t0 := by
    have hler : (K : Rat) ^ 2 ≤ (i : Rat) := by
      have := Rat.natCast_le_natCast.mpr hi1; rw [rat_natCast_pow] at this; exact this
    have hdiv := Rat.mul_le_mul_of_nonneg_right hler (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hL : (K : Rat) ^ 2 * (M : Rat)⁻¹ = 1 / (K : Rat) ^ 2 := by
      rw [hM, rat_natCast_pow]
      have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by
        simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
      rw [hK4]; grind
    rw [hL, ← Rat.div_def] at hdiv; exact hdiv
  have hd0_pos : 0 < 1 + t0 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind
  have hd1_pos : 0 < 1 + t1 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
  have halg : (x0 - x1) / (x0 ^ 2 * t1) =
      (1 / (M : Rat)) * (((t1 + t0) / t1) * ((1 + t0 ^ 2) / (1 + t1 ^ 2))) := by
    dsimp only [x0, x1]
    rw [rat_pow_two, rat_pow_two, rat_pow_two]
    exact rat_alg_lower t0 t1 (1 / (M : Rat)) ht1_eq
      (by rw [← rat_pow_two]; grind) (by rw [← rat_pow_two]; grind) (by grind)
  rw [halg]
  -- Bound (t1 + t0) / t1 = 2 - (1/M) / t1 >= 2 - 1 / K
  have hf1 : 2 - 1 / (K : Rat) ≤ (t1 + t0) / t1 := by
    have h1M_le : 1 / (M : Rat) ≤ (1 / (K : Rat)) * t1 := by
      have hK_ge1 : (1 : Rat) ≤ (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
      have h1a : 1 / (M : Rat) ≤ 1 / (K : Rat) ^ 3 := by
        rw [hM, rat_natCast_pow]
        have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 3 * (K : Rat) := Rat.pow_succ _ 3
        have hK3_pos : 0 < (K : Rat) ^ 3 := rat_pow_pos hK_pos 3
        have hle : (K : Rat) ^ 3 ≤ (K : Rat) ^ 4 := by
          rw [hK4]; have := Rat.mul_le_mul_of_nonneg_left hK_ge1 (Rat.le_of_lt hK3_pos); grind
        have hdiv := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK3_pos (rat_pow_pos hK_pos 4))))
        have hL : (K : Rat) ^ 3 * ((K : Rat) ^ 3 * (K : Rat) ^ 4)⁻¹ = 1 / (K : Rat) ^ 4 := by
          have : (K : Rat) ^ 3 ≠ 0 := by grind
          have : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
          grind
        have hR : (K : Rat) ^ 4 * ((K : Rat) ^ 3 * (K : Rat) ^ 4)⁻¹ = 1 / (K : Rat) ^ 3 := by
          have : (K : Rat) ^ 3 ≠ 0 := by grind
          have : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
          grind
        rw [hL, hR] at hdiv; exact hdiv
      have h1b : 1 / (K : Rat) ^ 3 = (1 / (K : Rat)) * (1 / (K : Rat) ^ 2) := by
        have hK3 : (K : Rat) ^ 3 = (K : Rat) ^ 2 * (K : Rat) := Rat.pow_succ _ 2
        have : (K : Rat) ≠ 0 := by grind
        have : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
        rw [hK3]; grind
      have ht1_ge : 1 / (K : Rat) ^ 2 ≤ t1 := by rw [ht1_eq]; have := rat_div_pos (by grind : (0 : Rat) < 1) hM_pos; grind
      have h1c := Rat.mul_le_mul_of_nonneg_left ht1_ge (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos)
      rw [← h1b] at h1c
      exact Rat.le_trans h1a h1c
    have h2 : (2 - 1 / (K : Rat)) * t1 ≤ t1 + t0 := by rw [ht1_eq]; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.inv_pos.mpr ht1_pos))
    have hL := rat_mul_inv_cancel (2 - 1 / (K : Rat)) t1 (by grind)
    rw [hL, ← Rat.div_def] at hdiv; exact hdiv
  -- Bound (1 + t0^2) / (1 + t1^2) = 1 - (t1^2 - t0^2)/(1 + t1^2) >= 1 - 2 / K
  have hf2 : 1 - 2 / (K : Rat) ≤ (1 + t0 ^ 2) / (1 + t1 ^ 2) := by
    have hdiff : t1 ^ 2 - t0 ^ 2 ≤ 2 / (M : Rat) := by
      rw [rat_pow_two, rat_pow_two]
      have heq : t1 * t1 - t0 * t0 = (t1 - t0) * (t1 + t0) := by grind
      have hsum : t1 + t0 ≤ 2 := by grind
      rw [heq, ht1_eq]
      have h1 := Rat.mul_le_mul_of_nonneg_left (show t0 + 1 / (M : Rat) + t0 ≤ 2 by rw [← ht1_eq]; exact hsum) (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hM_pos)
      grind
    have hM_ge_K : (K : Rat) ≤ (M : Rat) := by
      have : K ≤ K ^ 4 := Nat.le_self_pow (by omega) K
      rw [hM]; exact Rat.natCast_le_natCast.mpr this
    have h2MK : 2 / (M : Rat) ≤ 2 / (K : Rat) := by
      have hdiv := Rat.mul_le_mul_of_nonneg_right hM_ge_K (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK_pos hM_pos)))
      have h2 := Rat.mul_le_mul_of_nonneg_left hdiv (by grind : (0 : Rat) ≤ 2)
      have hK_ne : (K : Rat) ≠ 0 := by grind
      have hM_ne : (M : Rat) ≠ 0 := by grind
      have hL : 2 * ((K : Rat) * ((K : Rat) * (M : Rat))⁻¹) = 2 / (M : Rat) := by grind
      have hR : 2 * ((M : Rat) * ((K : Rat) * (M : Rat))⁻¹) = 2 / (K : Rat) := by grind
      rw [hL, hR] at h2; exact h2
    have h1 : (1 - 2 / (K : Rat)) * (1 + t1 ^ 2) ≤ 1 + t0 ^ 2 := by
      have hd1_ge1 : 1 ≤ 1 + t1 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
      have h2K_nn : 0 ≤ 2 / (K : Rat) := rat_div_nonneg (by grind : (0 : Rat) ≤ 2) hK_pos
      have hmul := Rat.mul_le_mul_of_nonneg_left hd1_ge1 h2K_nn
      grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hd1_pos))
    have hL := rat_mul_inv_cancel (1 - 2 / (K : Rat)) (1 + t1 ^ 2) (by grind)
    rw [hL, ← Rat.div_def] at hdiv; exact hdiv
  have hprod : 2 - 6 / (K : Rat) ≤ ((t1 + t0) / t1) * ((1 + t0 ^ 2) / (1 + t1 ^ 2)) := by
    have hK_ge10 : (10 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hK
    have h1K_le : 1 / (K : Rat) ≤ 1 / 10 := by
      have hdiv := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 10) hK_pos)))
      have hL : 10 * (10 * (K : Rat))⁻¹ = 1 / (K : Rat) := by grind
      have hR : (K : Rat) * (10 * (K : Rat))⁻¹ = 1 / 10 := by grind
      rw [hL, hR] at hdiv; exact hdiv
    have ha := Rat.mul_le_mul_of_nonneg_left hf2 (by grind : 0 ≤ 2 - 1 / (K : Rat))
    have hb := Rat.mul_le_mul_of_nonneg_right hf1 (rat_div_nonneg (Rat.le_of_lt hd0_pos) hd1_pos)
    have hc : 2 - 6 / (K : Rat) ≤ (2 - 1 / (K : Rat)) * (1 - 2 / (K : Rat)) := by
      have h1K_nn : 0 ≤ 1 / (K : Rat) := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
      have hsq_nn : 0 ≤ (1 / (K : Rat)) * (2 / (K : Rat)) :=
        Rat.mul_nonneg h1K_nn (rat_div_nonneg (by grind : (0 : Rat) ≤ 2) hK_pos)
      grind
    exact Rat.le_trans (Rat.le_trans hc ha) hb
  have hfinal := Rat.mul_le_mul_of_nonneg_left hprod (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hM_pos)
  have hL : 1 / (M : Rat) * (2 - 6 / (K : Rat)) = (2 - 6 / (K : Rat)) / (M : Rat) := by grind
  rw [hL] at hfinal; exact hfinal

/-- Helper: M^2 / (M^2 + i^2) = 1 / (1 + (i/M)^2) for M > 0. -/
theorem grid_x_eq (M i : Nat) (hM : 0 < M) :
    ((M * M : Nat) : Rat) / ((M * M + i * i : Nat) : Rat) =
    1 / (1 + ((i : Rat) / (M : Rat)) ^ 2) := by
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM; grind
  simp only [rat_natCast_add, rat_natCast_mul, rat_pow_two]
  have hM_ne : (M : Rat) ≠ 0 := by grind
  have hi_nn := rat_natCast_nonneg i
  have hden1 : (M : Rat) * (M : Rat) + (i : Rat) * (i : Rat) ≠ 0 := by
    have := Rat.mul_pos hM_pos hM_pos
    have := Rat.mul_nonneg hi_nn hi_nn
    grind
  have hden2 : 1 + (i : Rat) / (M : Rat) * ((i : Rat) / (M : Rat)) ≠ 0 := by
    have := Rat.mul_nonneg (rat_div_nonneg hi_nn hM_pos) (rat_div_nonneg hi_nn hM_pos)
    grind
  grind

/-- Bulk W(m, N - m) bounds for m1 < m <= m2 when K >= 10 and N >= 1000 * K^10. -/
theorem bulk_W_bounds (K N m : Nat) (hK : 10 ≤ K) (hN : 1000 * K ^ 10 ≤ N)
    (hm1_lt : gridPt (K ^ 4) N (K ^ 4 - K ^ 3) < m)
    (hm2_le : m ≤ gridPt (K ^ 4) N (K ^ 2)) :
    (1 - 4 / (K : Rat)) / ((m : Rat) + 1) ≤ W m (N - m) ∧
    W m (N - m) ≤ (1 + 5 / (K : Rat)) / ((m : Rat) + 1) := by
  let M := K ^ 4
  let iStart := K ^ 2
  let iEnd := K ^ 4 - K ^ 3
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hK_ge10 : (10 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hK
  have h1K_le : 1 / (K : Rat) ≤ 1 / 10 := by
    have hdiv := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 10) hK_pos)))
    have hL : 10 * (10 * (K : Rat))⁻¹ = 1 / (K : Rat) := by grind
    have hR : (K : Rat) * (10 * (K : Rat))⁻¹ = 1 / 10 := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have hM_pos_n : 0 < M := Nat.pow_pos (by omega)
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM_pos_n; grind
  have hN_ge1 : 1 ≤ N := by have : 1 ≤ K ^ 10 := Nat.one_le_pow 10 K (by omega); omega
  have hN_pos : (0 : Rat) < (N : Rat) := by have := Rat.natCast_le_natCast.mpr hN_ge1; grind
  have hm_lower_r : (1 / 2 + 1 / (4 * (K : Rat))) * (N : Rat) < (m : Rat) := by
    have hden_pos : 0 < M * M + iEnd * iEnd := by
      have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have hlt := ratDiv_lt_natDiv_succ (M * M * N) (M * M + iEnd * iEnd) hden_pos
    have hm_ge : ((gridPt M N iEnd + 1 : Nat) : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr hm1_lt
    have h1 : ((M * M * N : Nat) : Rat) / ((M * M + iEnd * iEnd : Nat) : Rat) < (m : Rat) := by
      have hlt' : ((M * M * N : Nat) : Rat) / ((M * M + iEnd * iEnd : Nat) : Rat) < ((gridPt M N iEnd + 1 : Nat) : Rat) := hlt
      grind
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + iEnd * iEnd : Nat) : Rat) =
        (1 / (1 + ((iEnd : Rat) / (M : Rat)) ^ 2)) * (N : Rat) := by
      rw [rat_natCast_mul, ← grid_x_eq M iEnd hM_pos_n]; grind
    rw [hsplit] at h1
    have hti : (iEnd : Rat) / (M : Rat) = 1 - 1 / (K : Rat) := by
      have hM_eq : M = K * K ^ 3 := by change K ^ 4 = K * K ^ 3; rw [Nat.pow_succ, Nat.mul_comm]
      have hi_eq : iEnd + K ^ 3 = M := Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
      have hir : (iEnd : Rat) + (K : Rat) ^ 3 = (M : Rat) := by
        have := congrArg (fun x : Nat => (x : Rat)) hi_eq
        rw [rat_natCast_add, rat_natCast_pow] at this; exact this
      have hMr : (M : Rat) = (K : Rat) * (K : Rat) ^ 3 := by
        have := congrArg (fun x : Nat => (x : Rat)) hM_eq
        rw [rat_natCast_mul, rat_natCast_pow] at this; exact this
      have hK3_ne : (K : Rat) ^ 3 ≠ 0 := rat_pow_ne_zero hK_pos 3
      have hK_ne : (K : Rat) ≠ 0 := by grind
      have hi_eq' : (iEnd : Rat) = ((K : Rat) - 1) * (K : Rat) ^ 3 := by rw [hMr] at hir; grind
      have hKM_ne : (K : Rat) * (K : Rat) ^ 3 ≠ 0 := by grind
      rw [hi_eq', hMr]; grind
    have hx_ge : 1 / 2 + 1 / (4 * (K : Rat)) ≤ 1 / (1 + ((iEnd : Rat) / (M : Rat)) ^ 2) := by
      rw [hti, rat_pow_two]
      have hden_p : 0 < 1 + (1 - 1 / (K : Rat)) * (1 - 1 / (K : Rat)) := by
        have hnn := Rat.mul_nonneg (by grind : 0 ≤ 1 - 1 / (K : Rat)) (by grind : 0 ≤ 1 - 1 / (K : Rat)); grind
      have hmul_le : (1 / 2 + 1 / (4 * (K : Rat))) * (1 + (1 - 1 / (K : Rat)) * (1 - 1 / (K : Rat))) ≤ 1 := by
        have hK_ne : (K : Rat) ≠ 0 := by grind
        rw [rat_quad_half_upper (K : Rat) hK_ne]
        have hnum : 0 ≤ 2 * (K : Rat) * (K : Rat) - 1 := by
          have := Rat.mul_le_mul_of_nonneg_left hK_ge10 (by grind : (0 : Rat) ≤ 10)
          have := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt hK_pos)
          grind
        have hden3 : 0 < 4 * (K : Rat) * (K : Rat) * (K : Rat) :=
          Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by grind : (0 : Rat) < 4) hK_pos) hK_pos) hK_pos
        have := rat_div_nonneg hnum hden3; grind
      have hdiv := Rat.mul_le_mul_of_nonneg_right hmul_le (Rat.le_of_lt (Rat.inv_pos.mpr hden_p))
      have hL := rat_mul_inv_cancel (1 / 2 + 1 / (4 * (K : Rat))) (1 + (1 - 1 / (K : Rat)) * (1 - 1 / (K : Rat))) (by grind)
      rw [hL, ← Rat.div_def] at hdiv; exact hdiv
    have h2 := Rat.mul_le_mul_of_nonneg_right hx_ge (Rat.le_of_lt hN_pos)
    grind
  have hm_upper_r : (m : Rat) ≤ (1 - 1 / (2 * (K : Rat) ^ 4)) * (N : Rat) := by
    have hden_pos : 0 < M * M + iStart * iStart := by
      have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have hle := natDiv_le_ratDiv (M * M * N) (M * M + iStart * iStart) hden_pos
    have hm_le : (m : Rat) ≤ (gridPt M N iStart : Rat) := Rat.natCast_le_natCast.mpr hm2_le
    have h1 : (m : Rat) ≤ ((M * M * N : Nat) : Rat) / ((M * M + iStart * iStart : Nat) : Rat) :=
      Rat.le_trans hm_le hle
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + iStart * iStart : Nat) : Rat) =
        (1 / (1 + ((iStart : Rat) / (M : Rat)) ^ 2)) * (N : Rat) := by
      rw [rat_natCast_mul, ← grid_x_eq M iStart hM_pos_n]; grind
    rw [hsplit] at h1
    have hti : ((iStart : Rat) / (M : Rat)) ^ 2 = 1 / (K : Rat) ^ 4 := by
      dsimp only [iStart, M]
      rw [rat_natCast_pow, rat_natCast_pow, rat_pow_two]
      have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
      rw [hK4]; grind
    have hx_le : 1 / (1 + ((iStart : Rat) / (M : Rat)) ^ 2) ≤ 1 - 1 / (2 * (K : Rat) ^ 4) := by
      rw [hti]
      have hK4_pos : 0 < (K : Rat) ^ 4 := rat_pow_pos hK_pos 4
      have hden_p : 0 < 1 + 1 / (K : Rat) ^ 4 := by have := rat_div_pos (by grind : (0 : Rat) < 1) hK4_pos; grind
      have hK4_ge1 : (1 : Rat) ≤ (K : Rat) ^ 4 := by
        have : 1 ≤ K ^ 4 := Nat.one_le_pow 4 K (by omega)
        have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow] at this; exact this
      have hmul_ge : 1 ≤ (1 - 1 / (2 * (K : Rat) ^ 4)) * (1 + 1 / (K : Rat) ^ 4) := by
        have hK4_ne : (K : Rat) ^ 4 ≠ 0 := by grind
        have hexp : (1 - 1 / (2 * (K : Rat) ^ 4)) * (1 + 1 / (K : Rat) ^ 4) =
            1 + ((K : Rat) ^ 4 - 1) / (2 * (K : Rat) ^ 4 * (K : Rat) ^ 4) := by grind
        rw [hexp]
        have := rat_div_nonneg (by grind : 0 ≤ (K : Rat) ^ 4 - 1) (Rat.mul_pos (Rat.mul_pos (by grind : (0 : Rat) < 2) hK4_pos) hK4_pos)
        grind
      have hdiv := Rat.mul_le_mul_of_nonneg_right hmul_ge (Rat.le_of_lt (Rat.inv_pos.mpr hden_p))
      have hR := rat_mul_inv_cancel (1 - 1 / (2 * (K : Rat) ^ 4)) (1 + 1 / (K : Rat) ^ 4) (by grind)
      rw [← Rat.div_def, hR] at hdiv; exact hdiv
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hx_le (Rat.le_of_lt hN_pos))
  let k := N - m
  have hm_le_N : m ≤ N := Nat.le_trans hm2_le (gridPt_le_N M N iStart)
  have hk_rat : (k : Rat) = (N : Rat) - (m : Rat) := by
    have := congrArg (fun x : Nat => (x : Rat)) (Nat.sub_add_cancel hm_le_N)
    rw [rat_natCast_add] at this; grind
  have hk_ge_r : (N : Rat) / (2 * (K : Rat) ^ 4) ≤ (k : Rat) := by rw [hk_rat]; grind
  have hmk_ge_r : (N : Rat) / (2 * (K : Rat)) ≤ (m : Rat) - (k : Rat) := by
    have hK_ne : (K : Rat) ≠ 0 := by grind
    have h2 : (N : Rat) / (2 * (K : Rat)) = 2 * (1 / (4 * (K : Rat))) * (N : Rat) := by grind
    rw [hk_rat, h2]; grind
  have hK10_r : 1000 * (K : Rat) ^ 10 ≤ (N : Rat) := by
    have := Rat.natCast_le_natCast.mpr hN; rw [rat_natCast_mul, rat_natCast_pow] at this; exact this
  have hk_ge_K6 : 500 * (K : Rat) ^ 6 ≤ (k : Rat) := by
    have hK4_pos : 0 < (K : Rat) ^ 4 := rat_pow_pos hK_pos 4
    have hdiv := Rat.mul_le_mul_of_nonneg_right hK10_r (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 2) hK4_pos)))
    have hL : 1000 * (K : Rat) ^ 10 * (2 * (K : Rat) ^ 4)⁻¹ = 500 * (K : Rat) ^ 6 := by
      have h10 : (K : Rat) ^ 10 = (K : Rat) ^ 6 * (K : Rat) ^ 4 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have : (K : Rat) ^ 4 ≠ 0 := by grind
      rw [h10]; grind
    rw [hL, ← Rat.div_def] at hdiv; exact Rat.le_trans hdiv hk_ge_r
  have hmk_ge_K9 : 500 * (K : Rat) ^ 9 ≤ (m : Rat) - (k : Rat) := by
    have hdiv := Rat.mul_le_mul_of_nonneg_right hK10_r (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 2) hK_pos)))
    have hL : 1000 * (K : Rat) ^ 10 * (2 * (K : Rat))⁻¹ = 500 * (K : Rat) ^ 9 := by
      have h10 : (K : Rat) ^ 10 = (K : Rat) ^ 9 * (K : Rat) := Rat.pow_succ _ 9
      have : (K : Rat) ≠ 0 := by grind
      rw [h10]; grind
    rw [hL, ← Rat.div_def] at hdiv; exact Rat.le_trans hdiv hmk_ge_r
  have hk_ge2 : 2 ≤ k := by
    have h1 : (2 : Rat) ≤ (k : Rat) := by
      have hK6 : (1 : Rat) ≤ (K : Rat) ^ 6 := by
        have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
        have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow] at this; exact this
      grind
    exact Rat.natCast_le_natCast.mp h1
  have hkm : k < m := by
    have hpos : (0 : Rat) < (m : Rat) - (k : Rat) := by have := rat_pow_pos hK_pos 9; grind
    exact Rat.natCast_lt_natCast.mp (by grind : (k : Rat) < (m : Rat))
  have hmk_rat : ((m - k : Nat) : Rat) = (m : Rat) - (k : Rat) := by
    have := congrArg (fun x : Nat => (x : Rat)) (Nat.sub_add_cancel (Nat.le_of_lt hkm))
    rw [rat_natCast_add] at this; grind
  have herr1 : 3 / (k : Rat) ≤ 1 / (K : Rat) := by
    have h3K : 3 * (K : Rat) ≤ (k : Rat) := by
      have hK5 : (1 : Rat) ≤ (K : Rat) ^ 5 := by
        have : 1 ≤ K ^ 5 := Nat.one_le_pow 5 K (by omega)
        have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow] at this; exact this
      have hK6 : (K : Rat) ^ 6 = (K : Rat) ^ 5 * (K : Rat) := Rat.pow_succ _ 5
      have := Rat.mul_le_mul_of_nonneg_right hK5 (Rat.le_of_lt hK_pos)
      rw [← hK6] at this; grind
    have hk_pos : (0 : Rat) < (k : Rat) := by have := Rat.natCast_le_natCast.mpr hk_ge2; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right h3K (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK_pos hk_pos)))
    have hL : 3 * (K : Rat) * ((K : Rat) * (k : Rat))⁻¹ = 3 / (k : Rat) := by grind
    have hR : (k : Rat) * ((K : Rat) * (k : Rat))⁻¹ = 1 / (K : Rat) := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have herr2 : ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2) ≤ 1 / (K : Rat) := by
    have hnum : ((m + 3 * k + 1 : Nat) : Rat) ≤ 4 * (N : Rat) := by
      have h1 : m + 3 * k + 1 ≤ 4 * N := by omega
      have := Rat.natCast_le_natCast.mpr h1; simpa [rat_natCast_mul] using this
    have hmk_pos : (0 : Rat) < ((m - k : Nat) : Rat) := by rw [hmk_rat]; have := rat_pow_pos hK_pos 9; grind
    have hmk2_pos : 0 < ((m - k : Nat) : Rat) ^ 2 := by rw [rat_pow_two]; exact Rat.mul_pos hmk_pos hmk_pos
    have hden_ge : 4 * (N : Rat) * (K : Rat) ≤ ((m - k : Nat) : Rat) ^ 2 := by
      rw [hmk_rat, rat_pow_two]
      have h1 := Rat.mul_le_mul_of_nonneg_left hmk_ge_K9 (rat_div_nonneg (Rat.le_of_lt hN_pos) (by grind : (0 : Rat) < 2 * (K : Rat)))
      have h2 := Rat.mul_le_mul_of_nonneg_right hmk_ge_r (Rat.le_of_lt (show (0 : Rat) < (m : Rat) - (k : Rat) by rw [← hmk_rat]; exact hmk_pos))
      have h3 : (N : Rat) / (2 * (K : Rat)) * (500 * (K : Rat) ^ 9) = 250 * (N : Rat) * (K : Rat) ^ 8 := by
        have h9 : (K : Rat) ^ 9 = (K : Rat) ^ 8 * (K : Rat) := Rat.pow_succ _ 8
        have : (K : Rat) ≠ 0 := by grind
        rw [h9]; grind
      have hK8 : (K : Rat) ≤ (K : Rat) ^ 8 := by
        have : K ≤ K ^ 8 := Nat.le_self_pow (by omega) K
        have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow] at this; exact this
      have h4 := Rat.mul_le_mul_of_nonneg_left hK8 (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4) (Rat.le_of_lt hN_pos))
      have h5 : 4 * (N : Rat) * (K : Rat) ^ 8 ≤ 250 * (N : Rat) * (K : Rat) ^ 8 := by
        have := Rat.mul_pos hN_pos (rat_pow_pos hK_pos 8); grind
      rw [h3] at h1
      exact Rat.le_trans (Rat.le_trans h4 h5) (Rat.le_trans h1 h2)
    have hdiv := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hnum (Rat.le_of_lt hK_pos)) hden_ge)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK_pos hmk2_pos)))
    have hL : ((m + 3 * k + 1 : Nat) : Rat) * (K : Rat) * ((K : Rat) * ((m - k : Nat) : Rat) ^ 2)⁻¹ =
        ((m + 3 * k + 1 : Nat) : Rat) / ((m - k : Nat) : Rat) ^ 2 := by
      have : (K : Rat) ≠ 0 := by grind
      have : ((m - k : Nat) : Rat) ^ 2 ≠ 0 := by grind
      grind
    have hR : ((m - k : Nat) : Rat) ^ 2 * ((K : Rat) * ((m - k : Nat) : Rat) ^ 2)⁻¹ = 1 / (K : Rat) := by
      have : (K : Rat) ≠ 0 := by grind
      have : ((m - k : Nat) : Rat) ^ 2 ≠ 0 := by grind
      grind
    rw [hL, hR] at hdiv; exact hdiv
  have herr_u : ∀ x : Nat, (K : Rat) ^ 2 ≤ (x : Rat) → centralProb (x / 2) ≤ 1 / (K : Rat) := by
    intro x hx
    apply rat_le_of_sq_le (Rat.le_of_lt (centralProb_pos _)) (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos)
    have hsq := centralProb_sq_le (x / 2)
    have h2x : (K : Rat) ^ 2 ≤ 2 * ((x / 2 : Nat) : Rat) + 1 := by
      have hnat : x ≤ 2 * (x / 2) + 1 := by omega
      have hrat : (x : Rat) ≤ 2 * ((x / 2 : Nat) : Rat) + 1 := by
        have := Rat.natCast_le_natCast.mpr hnat; simpa [rat_natCast_add, rat_natCast_mul] using this
      exact Rat.le_trans hx hrat
    have hK2_pos : 0 < (K : Rat) ^ 2 := rat_pow_pos hK_pos 2
    have h2x_pos : 0 < 2 * ((x / 2 : Nat) : Rat) + 1 := by grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right h2x (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK2_pos h2x_pos)))
    have hL : (K : Rat) ^ 2 * ((K : Rat) ^ 2 * (2 * ((x / 2 : Nat) : Rat) + 1))⁻¹ =
        1 / (2 * ((x / 2 : Nat) : Rat) + 1) := by grind
    have hR : (2 * ((x / 2 : Nat) : Rat) + 1) * ((K : Rat) ^ 2 * (2 * ((x / 2 : Nat) : Rat) + 1))⁻¹ =
        (1 / (K : Rat)) ^ 2 := by rw [rat_pow_two, rat_pow_two]; grind
    rw [hL, hR] at hdiv; exact Rat.le_trans hsq hdiv
  have hK2_le_K6 : (K : Rat) ^ 2 ≤ (K : Rat) ^ 6 := by
    have : K ^ 2 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow, rat_natCast_pow] at this; exact this
  have hK2_le_K9 : (K : Rat) ^ 2 ≤ (K : Rat) ^ 9 := by
    have : K ^ 2 ≤ K ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow, rat_natCast_pow] at this; exact this
  have hu1 : centralProb (k / 2) ≤ 1 / (K : Rat) := herr_u k (by have := rat_pow_pos hK_pos 6; grind)
  have hu2 : centralProb ((m - k) / 2) ≤ 1 / (K : Rat) := herr_u (m - k) (by rw [hmk_rat]; have := rat_pow_pos hK_pos 9; grind)
  have hm_nn := rat_natCast_nonneg m
  have hm1_nn : (0 : Rat) ≤ 1 / ((m : Rat) + 1) := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < (m : Rat) + 1)
  constructor
  · have hlo := W_bulk_lower m k hk_ge2 hkm
    have hA : 1 - 1 / (K : Rat) ≤ 1 - centralProb (k / 2) := by grind
    have hB : 1 - 2 / (K : Rat) ≤ 1 - 3 / (k : Rat) - ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2) := by grind
    have hAB : 1 - 4 / (K : Rat) ≤ (1 - centralProb (k / 2)) *
        (1 - 3 / (k : Rat) - ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2)) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hB (by grind : 0 ≤ 1 - 1 / (K : Rat))
      have h2 := Rat.mul_le_mul_of_nonneg_right hA (by grind : 0 ≤ 1 - 3 / (k : Rat) - ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2))
      have h3 : 1 - 4 / (K : Rat) ≤ (1 - 1 / (K : Rat)) * (1 - 2 / (K : Rat)) := by
        have h1K_nn : 0 ≤ 1 / (K : Rat) := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
        have := Rat.mul_nonneg h1K_nn (rat_div_nonneg (by grind : (0 : Rat) ≤ 2) hK_pos)
        grind
      exact Rat.le_trans (Rat.le_trans h3 h1) h2
    have hmul := Rat.mul_le_mul_of_nonneg_left hAB hm1_nn
    have hL : 1 / ((m : Rat) + 1) * (1 - 4 / (K : Rat)) = (1 - 4 / (K : Rat)) / ((m : Rat) + 1) := by grind
    rw [hL, ← Rat.mul_assoc] at hmul
    exact Rat.le_trans hmul hlo
  · have hup := W_bulk_upper m k hk_ge2 hkm
    have hC : 1 + centralProb ((m - k) / 2) +
        2 * (3 / (k : Rat) + ((m + 3 * k + 1 : Nat) : Rat) / (((m - k : Nat) : Rat) ^ 2)) ≤ 1 + 5 / (K : Rat) := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hC hm1_nn
    have hR : 1 / ((m : Rat) + 1) * (1 + 5 / (K : Rat)) = (1 + 5 / (K : Rat)) / ((m : Rat) + 1) := by grind
    rw [hR] at hmul
    exact Rat.le_trans hup hmul

/-- Pointwise bounds on ratioTerm N m inside cell i (gridPt M N (i+1) < m <= gridPt M N i). -/
theorem bulk_point_bounds (K N i m : Nat) (hK : 10 ≤ K) (hN : 1000 * K ^ 10 ≤ N)
    (hi1 : K ^ 2 ≤ i) (hi2 : i < K ^ 4 - K ^ 3)
    (hm_lo : gridPt (K ^ 4) N (i + 1) < m) (hm_hi : m ≤ gridPt (K ^ 4) N i) :
    let M := K ^ 4
    let t0 : Rat := (i : Rat) / (M : Rat)
    let t1 : Rat := ((i + 1 : Nat) : Rat) / (M : Rat)
    let x0 : Rat := 1 / (1 + t0 ^ 2)
    let x1 : Rat := 1 / (1 + t1 ^ 2)
    (1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1) ≤ ratioTerm N m ∧
    ratioTerm N m ≤ (1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0) := by
  intro M t0 t1 x0 x1
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hK_ge10 : (10 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hK
  have h1K_le : 1 / (K : Rat) ≤ 1 / 10 := by
    have hdiv := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 10) hK_pos)))
    have hL : 10 * (10 * (K : Rat))⁻¹ = 1 / (K : Rat) := by grind
    have hR : (K : Rat) * (10 * (K : Rat))⁻¹ = 1 / 10 := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have hM_pos_n : 0 < M := Nat.pow_pos (by omega)
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM_pos_n; grind
  have hN_ge1 : 1 ≤ N := by have : 1 ≤ K ^ 10 := Nat.one_le_pow 10 K (by omega); omega
  have hN_pos : (0 : Rat) < (N : Rat) := by have := Rat.natCast_le_natCast.mpr hN_ge1; grind
  have hi_pos : 0 < i := by have : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega); omega
  have ht0_pos : 0 < t0 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr hi_pos; grind) hM_pos
  have ht1_pos : 0 < t1 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr (Nat.succ_pos i); grind) hM_pos
  have ht0_le_t1 : t0 ≤ t1 := by
    dsimp only [t0, t1]; rw [rat_natCast_add]; have := rat_div_pos (by grind : (0 : Rat) < 1) hM_pos; grind
  have ht1_le1 : t1 ≤ 1 := by
    have hle : i + 1 ≤ M := by dsimp only [M]; omega
    have hdiv := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle) (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hR : (M : Rat) * (M : Rat)⁻¹ = 1 := by grind
    rw [← Rat.div_def, hR] at hdiv; exact hdiv
  have ht0_ge : 1 / (K : Rat) ^ 2 ≤ t0 := by
    have hler : (K : Rat) ^ 2 ≤ (i : Rat) := by
      have := Rat.natCast_le_natCast.mpr hi1; rw [rat_natCast_pow] at this; exact this
    have hdiv := Rat.mul_le_mul_of_nonneg_right hler (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hL : (K : Rat) ^ 2 * (M : Rat)⁻¹ = 1 / (K : Rat) ^ 2 := by
      dsimp only [M]; rw [rat_natCast_pow]
      have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
      rw [hK4]; grind
    rw [hL, ← Rat.div_def] at hdiv; exact hdiv
  have hx0_pos : 0 < x0 := rat_div_pos (by grind : (0 : Rat) < 1) (by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind)
  have hx1_pos : 0 < x1 := rat_div_pos (by grind : (0 : Rat) < 1) (by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind)
  have hx1_le_x0 : x1 ≤ x0 := by
    have hd_le : 1 + t0 ^ 2 ≤ 1 + t1 ^ 2 := by
      rw [rat_pow_two, rat_pow_two]
      have := Rat.mul_le_mul_of_nonneg_left ht0_le_t1 (Rat.le_of_lt ht0_pos)
      have := Rat.mul_le_mul_of_nonneg_right ht0_le_t1 (Rat.le_of_lt ht1_pos); grind
    have hd0_p : 0 < 1 + t0 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind
    have hd1_p : 0 < 1 + t1 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right hd_le (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hd0_p hd1_p)))
    have hL : (1 + t0 ^ 2) * ((1 + t0 ^ 2) * (1 + t1 ^ 2))⁻¹ = x1 := by dsimp only [x1]; grind
    have hR : (1 + t1 ^ 2) * ((1 + t0 ^ 2) * (1 + t1 ^ 2))⁻¹ = x0 := by dsimp only [x0]; grind
    rw [hL, hR] at hdiv; exact hdiv
  have hx1_ge_half : 1 / 2 ≤ x1 := by
    have hd1 : 1 + t1 ^ 2 ≤ 2 := by
      rw [rat_pow_two]
      have := Rat.mul_le_mul_of_nonneg_left ht1_le1 (Rat.le_of_lt ht1_pos)
      have := Rat.mul_le_mul_of_nonneg_right ht1_le1 (by grind : (0 : Rat) ≤ 1); grind
    have hd1_pos : 0 < 1 + t1 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right hd1 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 2) hd1_pos)))
    have hL : (1 + t1 ^ 2) * (2 * (1 + t1 ^ 2))⁻¹ = 1 / 2 := by grind
    have hR : 2 * (2 * (1 + t1 ^ 2))⁻¹ = x1 := by dsimp only [x1]; grind
    rw [hL, hR] at hdiv; exact hdiv
  have hx0_ge_half : 1 / 2 ≤ x0 := Rat.le_trans hx1_ge_half hx1_le_x0
  have hm_gt_m1 : gridPt M N (K ^ 4 - K ^ 3) < m := by
    have h1 := gridPt_antitone M N (show i + 1 ≤ K ^ 4 - K ^ 3 by omega)
    dsimp only [M] at h1 ⊢
    omega
  have hm_le_m2 : m ≤ gridPt M N (K ^ 2) := Nat.le_trans hm_hi (gridPt_antitone M N hi1)
  have hW_bnds := bulk_W_bounds K N m hK hN hm_gt_m1 hm_le_m2
  have hm_gt_x1N : x1 * (N : Rat) < (m : Rat) := by
    have hden_pos : 0 < M * M + (i + 1) * (i + 1) := by have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have hlt := ratDiv_lt_natDiv_succ (M * M * N) (M * M + (i + 1) * (i + 1)) hden_pos
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + (i + 1) * (i + 1) : Nat) : Rat) = x1 * (N : Rat) := by
      have hgx := grid_x_eq M (i + 1) hM_pos_n
      rw [rat_natCast_mul]; dsimp only [x1, t1]; grind
    have hm_ge : ((gridPt M N (i + 1) + 1 : Nat) : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr hm_lo
    rw [hsplit] at hlt
    have hlt' : x1 * (N : Rat) < ((gridPt M N (i + 1) + 1 : Nat) : Rat) := hlt
    grind
  have hm_le_x0N : (m : Rat) ≤ x0 * (N : Rat) := by
    have hden_pos : 0 < M * M + i * i := by have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have hle := natDiv_le_ratDiv (M * M * N) (M * M + i * i) hden_pos
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + i * i : Nat) : Rat) = x0 * (N : Rat) := by
      have hgx := grid_x_eq M i hM_pos_n
      rw [rat_natCast_mul]; dsimp only [x0, t0]; grind
    rw [hsplit] at hle
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr hm_hi) hle
  have hm_ge_halfN : (N : Rat) / 2 < (m : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right hx1_ge_half (Rat.le_of_lt hN_pos); grind
  have hm_pos : (0 : Rat) < (m : Rat) := by grind
  have hm_ge1 : 1 ≤ m := by
    have hN2 : (2 : Rat) ≤ (N : Rat) := by
      have : 2 ≤ N := by have : 1 ≤ K ^ 10 := Nat.one_le_pow 10 K (by omega); omega
      exact Rat.natCast_le_natCast.mpr this
    exact Rat.natCast_le_natCast.mp (by grind : (1 : Rat) ≤ (m : Rat))
  have hnm_rat : ((N - m : Nat) : Rat) = (N : Rat) - (m : Rat) := by
    have hmN : m ≤ N := Nat.le_trans hm_le_m2 (gridPt_le_N M N (K ^ 2))
    have := congrArg (fun x : Nat => (x : Rat)) (Nat.sub_add_cancel hmN)
    rw [rat_natCast_add] at this; grind
  have h1_sub_x0 : 1 - x0 = x0 * t0 ^ 2 := by
    dsimp only [x0]; have : 1 + t0 ^ 2 ≠ 0 := by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind
    grind
  have h1_sub_x1 : 1 - x1 = x1 * t1 ^ 2 := by
    dsimp only [x1]; have : 1 + t1 ^ 2 ≠ 0 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
    grind
  have hnm_ge_r : x0 * t0 ^ 2 * (N : Rat) ≤ ((N - m : Nat) : Rat) := by
    rw [hnm_rat]; have : (1 - x0) * (N : Rat) ≤ (N : Rat) - (m : Rat) := by grind
    rw [h1_sub_x0] at this; exact this
  have hnm_lt_r : ((N - m : Nat) : Rat) < x1 * t1 ^ 2 * (N : Rat) := by
    rw [hnm_rat]; have : (N : Rat) - (m : Rat) < (1 - x1) * (N : Rat) := by grind
    rw [h1_sub_x1] at this; exact this
  have hnm_ge_500K6 : 500 * (K : Rat) ^ 6 ≤ ((N - m : Nat) : Rat) := by
    have hK10_r : 1000 * (K : Rat) ^ 10 ≤ (N : Rat) := by
      have := Rat.natCast_le_natCast.mpr hN; rw [rat_natCast_mul, rat_natCast_pow] at this; exact this
    have ht0_sq : 1 / (K : Rat) ^ 4 ≤ t0 ^ 2 := by
      rw [rat_pow_two]
      have h1 := Rat.mul_le_mul_of_nonneg_left ht0_ge (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (rat_pow_pos hK_pos 2))
      have h2 := Rat.mul_le_mul_of_nonneg_right ht0_ge (Rat.le_of_lt ht0_pos)
      have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
      have hL : (1 / (K : Rat) ^ 2) * (1 / (K : Rat) ^ 2) = 1 / (K : Rat) ^ 4 := by rw [hK4]; grind
      rw [hL] at h1; exact Rat.le_trans h1 h2
    have hprod1 := Rat.mul_le_mul_of_nonneg_left ht0_sq (by grind : (0 : Rat) ≤ 1 / 2)
    have hprod2 := Rat.mul_le_mul_of_nonneg_right hx0_ge_half (Rat.le_of_lt (rat_pow_pos ht0_pos 2))
    have hprod3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hprod1 hprod2) (Rat.le_of_lt hN_pos)
    have hprod4 := Rat.mul_le_mul_of_nonneg_left hK10_r (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (rat_pow_pos hK_pos 4)))
    have hsimp : (1 / 2 : Rat) * (1 / (K : Rat) ^ 4) * (1000 * (K : Rat) ^ 10) = 500 * (K : Rat) ^ 6 := by
      have h10 : (K : Rat) ^ 10 = (K : Rat) ^ 6 * (K : Rat) ^ 4 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
      rw [h10]; grind
    rw [hsimp] at hprod4
    exact Rat.le_trans hprod4 (Rat.le_trans hprod3 hnm_ge_r)
  have hnm_pos : (0 : Rat) < ((N - m : Nat) : Rat) := by have := rat_pow_pos hK_pos 6; grind
  have hnm_ge1 : 1 ≤ N - m := by
    have hK6 : (1 : Rat) ≤ (K : Rat) ^ 6 := by
      have : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
      have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow] at this; exact this
    exact Rat.natCast_le_natCast.mp (by grind : (1 : Rat) ≤ ((N - m : Nat) : Rat))
  let v : Rat := (1 / ((m : Rat) + 1)) * ((centralProb m * centralProb (N - m)) / (centralProb N * centralProb N))
  have hv_pos : 0 < v :=
    Rat.mul_pos (rat_div_pos (by grind : (0 : Rat) < 1) (by grind : (0 : Rat) < (m : Rat) + 1))
                (rat_div_pos (Rat.mul_pos (centralProb_pos m) (centralProb_pos (N - m)))
                             (Rat.mul_pos (centralProb_pos N) (centralProb_pos N)))
  have hv_upper : v ≤ (1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0) := by
    have hden_pos : 0 < (N : Rat) * x1 ^ 2 * t0 :=
      Rat.mul_pos (Rat.mul_pos hN_pos (by rw [rat_pow_two]; exact Rat.mul_pos hx1_pos hx1_pos)) ht0_pos
    have h1K_nn : (0 : Rat) ≤ 1 + 1 / (K : Rat) := by have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos; grind
    apply rat_le_of_sq_le (Rat.le_of_lt hv_pos) (rat_div_nonneg h1K_nn hden_pos)
    have hv2 : v ^ 2 ≤ ((N : Rat) + 1 / 2) ^ 2 / ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) := by
      dsimp only [v]; rw [rat_mul_pow_two]
      have hu_eq : ((centralProb m * centralProb (N - m)) / (centralProb N * centralProb N)) ^ 2 =
          (centralProb m / centralProb N) ^ 2 * (centralProb (N - m) / centralProb N) ^ 2 := by
        rw [rat_pow_two, rat_pow_two, rat_pow_two]; have : centralProb N ≠ 0 := by have := centralProb_pos N; grind
        grind
      rw [hu_eq]
      have h1 := centralProb_ratio_sq_le m N hm_ge1
      have h2 := centralProb_ratio_sq_le (N - m) N hnm_ge1
      have h12 : (centralProb m / centralProb N) ^ 2 * (centralProb (N - m) / centralProb N) ^ 2 ≤
          (((N : Rat) + 1 / 2) / (m : Rat)) * (((N : Rat) + 1 / 2) / ((N - m : Nat) : Rat)) := by
        have ha := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt (rat_pow_pos (rat_div_pos (centralProb_pos m) (centralProb_pos N)) 2))
        have hb := Rat.mul_le_mul_of_nonneg_right h1 (rat_div_nonneg (by grind : (0 : Rat) ≤ (N : Rat) + 1 / 2) hnm_pos)
        exact Rat.le_trans ha hb
      have hm1_le : (1 / ((m : Rat) + 1)) ^ 2 ≤ (1 / (m : Rat)) ^ 2 := by
        have hle : (m : Rat) ≤ (m : Rat) + 1 := by grind
        have hdiv := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hm_pos (by grind : (0 : Rat) < (m : Rat) + 1))))
        have hL : (m : Rat) * ((m : Rat) * ((m : Rat) + 1))⁻¹ = 1 / ((m : Rat) + 1) := by grind
        have hR : ((m : Rat) + 1) * ((m : Rat) * ((m : Rat) + 1))⁻¹ = 1 / (m : Rat) := by grind
        rw [hL, hR] at hdiv; rw [rat_pow_two, rat_pow_two]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hdiv (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < (m : Rat) + 1)))
                           (Rat.mul_le_mul_of_nonneg_right hdiv (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hm_pos))
      have hprod := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left h12 (by rw [rat_pow_two]; have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) < (m : Rat) + 1); exact Rat.mul_nonneg this this))
        (Rat.mul_le_mul_of_nonneg_right hm1_le (Rat.mul_nonneg (rat_div_nonneg (by grind : (0 : Rat) ≤ (N : Rat) + 1 / 2) hm_pos) (rat_div_nonneg (by grind : (0 : Rat) ≤ (N : Rat) + 1 / 2) hnm_pos)))
      have hsimp : (1 / (m : Rat)) ^ 2 * (((N : Rat) + 1 / 2) / (m : Rat) * (((N : Rat) + 1 / 2) / ((N - m : Nat) : Rat))) =
          ((N : Rat) + 1 / 2) ^ 2 / ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) := by
        simp only [Rat.pow_succ, Rat.pow_zero]
        have : (m : Rat) ≠ 0 := by grind
        have : ((N - m : Nat) : Rat) ≠ 0 := by grind
        grind
      rw [hsimp] at hprod; exact hprod
    have hden_ge : ((N : Rat) * x1 ^ 2 * t0) ^ 2 * (N : Rat) ^ 2 ≤ (m : Rat) ^ 3 * ((N - m : Nat) : Rat) := by
      have hm3_ge : (x1 * (N : Rat)) ^ 3 ≤ (m : Rat) ^ 3 := by
        have hm_le' : x1 * (N : Rat) ≤ (m : Rat) := Rat.le_of_lt hm_gt_x1N
        have hsq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hm_le' (Rat.le_of_lt (Rat.mul_pos hx1_pos hN_pos)))
                                 (Rat.mul_le_mul_of_nonneg_right hm_le' (Rat.le_of_lt hm_pos))
        have h3 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hm_le' (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hx1_pos hN_pos) (Rat.mul_pos hx1_pos hN_pos))))
                                (Rat.mul_le_mul_of_nonneg_right hsq (Rat.le_of_lt hm_pos))
        simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hnm_ge2 : x1 * t0 ^ 2 * (N : Rat) ≤ ((N - m : Nat) : Rat) := by
        have h1 := Rat.mul_le_mul_of_nonneg_right hx1_le_x0 (Rat.le_of_lt (Rat.mul_pos (rat_pow_pos ht0_pos 2) hN_pos))
        have hL : x1 * (t0 ^ 2 * (N : Rat)) = x1 * t0 ^ 2 * (N : Rat) := by grind
        have hR : x0 * (t0 ^ 2 * (N : Rat)) = x0 * t0 ^ 2 * (N : Rat) := by grind
        rw [hL, hR] at h1; exact Rat.le_trans h1 hnm_ge_r
      have hprod := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left hnm_ge2 (Rat.le_of_lt (rat_pow_pos (Rat.mul_pos hx1_pos hN_pos) 3)))
        (Rat.mul_le_mul_of_nonneg_right hm3_ge (Rat.le_of_lt hnm_pos))
      have hL_eq : ((N : Rat) * x1 ^ 2 * t0) ^ 2 * (N : Rat) ^ 2 = (x1 * (N : Rat)) ^ 3 * (x1 * t0 ^ 2 * (N : Rat)) := by
        simp only [Rat.pow_succ, Rat.pow_zero]; grind
      rw [hL_eq]; exact hprod
    have hnum_le : ((N : Rat) + 1 / 2) ^ 2 ≤ (1 + 1 / (K : Rat)) ^ 2 * (N : Rat) ^ 2 := by
      have h1 : (N : Rat) + 1 / 2 ≤ (1 + 1 / (K : Rat)) * (N : Rat) := by
        have hK_le_N : (K : Rat) ≤ (N : Rat) := by
          have : K ≤ N := by have : K ≤ K ^ 10 := Nat.le_self_pow (by omega) K; omega
          exact Rat.natCast_le_natCast.mpr this
        have hdiv := Rat.mul_le_mul_of_nonneg_right hK_le_N (Rat.le_of_lt (Rat.inv_pos.mpr hK_pos))
        have hL : (K : Rat) * (K : Rat)⁻¹ = 1 := by grind
        rw [hL, ← Rat.div_def] at hdiv; grind
      have h1K_nn : (0 : Rat) ≤ 1 + 1 / (K : Rat) := by have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos; grind
      rw [← rat_mul_pow_two, rat_pow_two, rat_pow_two]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (by grind : (0 : Rat) ≤ (N : Rat) + 1 / 2))
                         (Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg h1K_nn (Rat.le_of_lt hN_pos)))
    have hm3nm_pos : 0 < (m : Rat) ^ 3 * ((N - m : Nat) : Rat) := Rat.mul_pos (rat_pow_pos hm_pos 3) hnm_pos
    have hD_pos : 0 < ((N : Rat) * x1 ^ 2 * t0) ^ 2 * (N : Rat) ^ 2 :=
      Rat.mul_pos (rat_pow_pos hden_pos 2) (rat_pow_pos hN_pos 2)
    have hcross : ((N : Rat) + 1 / 2) ^ 2 * (((N : Rat) * x1 ^ 2 * t0) ^ 2 * (N : Rat) ^ 2) ≤
        ((1 + 1 / (K : Rat)) ^ 2 * (N : Rat) ^ 2) * ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hden_ge (Rat.le_of_lt (rat_pow_pos (by grind : (0 : Rat) < (N : Rat) + 1 / 2) 2)))
                   (Rat.mul_le_mul_of_nonneg_right hnum_le (Rat.le_of_lt hm3nm_pos))
    have hdiv := Rat.mul_le_mul_of_nonneg_right hcross (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hm3nm_pos hD_pos)))
    have hL := rat_cancel_right (((N : Rat) + 1 / 2) ^ 2) (((N : Rat) * x1 ^ 2 * t0) ^ 2 * (N : Rat) ^ 2)
      ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) (by grind) (by grind)
    have hR : ((1 + 1 / (K : Rat)) ^ 2 * (N : Rat) ^ 2) * ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) *
        (((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) * (((N : Rat) * x1 ^ 2 * t0) ^ 2 * (N : Rat) ^ 2))⁻¹ =
        ((1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0)) ^ 2 := by
      rw [rat_cancel_left _ ((1 + 1 / (K : Rat)) ^ 2 * (N : Rat) ^ 2) _ (by grind) (by grind)]
      have hN_ne : (N : Rat) ≠ 0 := by grind
      have hd_ne : (N : Rat) * x1 ^ 2 * t0 ≠ 0 := by grind
      have : ∀ a b c : Rat, b ≠ 0 → c ≠ 0 → (a ^ 2 * c ^ 2) / (b ^ 2 * c ^ 2) = (a / b) ^ 2 := by
        intro a b c hb hc; rw [rat_pow_two, rat_pow_two, rat_pow_two, rat_pow_two]
        have : b * b ≠ 0 := by grind
        have : c * c ≠ 0 := by grind
        have : b * b * (c * c) ≠ 0 := by grind
        grind
      exact this _ _ _ hd_ne hN_ne
    rw [hL, hR] at hdiv; exact Rat.le_trans hv2 hdiv
  have hv_lower : (1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1) ≤ v := by
    have hden_pos : 0 < (N : Rat) * x0 ^ 2 * t1 :=
      Rat.mul_pos (Rat.mul_pos hN_pos (by rw [rat_pow_two]; exact Rat.mul_pos hx0_pos hx0_pos)) ht1_pos
    apply rat_le_of_sq_le (rat_div_nonneg (by grind : 0 ≤ 1 - 1 / (K : Rat)) hden_pos) (Rat.le_of_lt hv_pos)
    have hv2 : (N : Rat) ^ 2 / (((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) ≤ v ^ 2 := by
      dsimp only [v]; rw [rat_mul_pow_two]
      have hu_eq : ((centralProb m * centralProb (N - m)) / (centralProb N * centralProb N)) ^ 2 =
          (centralProb m / centralProb N) ^ 2 * (centralProb (N - m) / centralProb N) ^ 2 := by
        rw [rat_pow_two, rat_pow_two, rat_pow_two]; have : centralProb N ≠ 0 := by have := centralProb_pos N; grind
        grind
      rw [hu_eq]
      have h1 := centralProb_ratio_sq_ge m N hN_ge1
      have h2 := centralProb_ratio_sq_ge (N - m) N hN_ge1
      have h12 := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left h2 (rat_div_nonneg (Rat.le_of_lt hN_pos) (by grind : (0 : Rat) < (m : Rat) + 1 / 2)))
        (Rat.mul_le_mul_of_nonneg_right h1 (by rw [rat_pow_two]; have := rat_div_nonneg (Rat.le_of_lt (centralProb_pos (N - m))) (centralProb_pos N); exact Rat.mul_nonneg this this))
      have hmul := Rat.mul_le_mul_of_nonneg_left h12 (Rat.le_of_lt (rat_pow_pos (rat_div_pos (by grind : (0 : Rat) < 1) (by grind : (0 : Rat) < (m : Rat) + 1)) 2))
      have hL : (1 / ((m : Rat) + 1)) ^ 2 * ((N : Rat) / ((m : Rat) + 1 / 2) * ((N : Rat) / (((N - m : Nat) : Rat) + 1 / 2))) =
          (N : Rat) ^ 2 / (((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) := by
        rw [rat_pow_two, rat_pow_two, rat_pow_two]
        have : (m : Rat) + 1 ≠ 0 := by grind
        have : (m : Rat) + 1 / 2 ≠ 0 := by grind
        have : ((N - m : Nat) : Rat) + 1 / 2 ≠ 0 := by grind
        grind
      rw [hL] at hmul; exact hmul
    have hden_le : (1 - 1 / (K : Rat)) ^ 2 * (((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) ≤
        ((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2 := by
      have hm_ge_4K : 4 * (K : Rat) ≤ (m : Rat) := by
        have h1 : 8 * K ≤ N := by have : K ≤ K ^ 10 := Nat.le_self_pow (by omega) K; omega
        have h1r : 8 * (K : Rat) ≤ (N : Rat) := by have := Rat.natCast_le_natCast.mpr h1; simpa [rat_natCast_mul] using this
        grind
      have hnm_ge_4K : 4 * (K : Rat) ≤ ((N - m : Nat) : Rat) := by
        have hK_le_K6 : (K : Rat) ≤ (K : Rat) ^ 6 := by
          have : K ≤ K ^ 6 := Nat.le_self_pow (by omega) K
          have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow] at this; exact this
        grind
      have h_m1 : (m : Rat) + 1 ≤ (1 + 1 / (4 * (K : Rat))) * (m : Rat) := by
        have hdiv := Rat.mul_le_mul_of_nonneg_right hm_ge_4K (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : (0 : Rat) < 4 * (K : Rat))))
        have hL : 4 * (K : Rat) * (4 * (K : Rat))⁻¹ = 1 := by grind
        rw [hL] at hdiv; grind
      have h_mhalf : (m : Rat) + 1 / 2 ≤ (1 + 1 / (4 * (K : Rat))) * (m : Rat) := by grind
      have h_nmhalf : ((N - m : Nat) : Rat) + 1 / 2 ≤ (1 + 1 / (4 * (K : Rat))) * ((N - m : Nat) : Rat) := by
        have hdiv := Rat.mul_le_mul_of_nonneg_right hnm_ge_4K (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : (0 : Rat) < 4 * (K : Rat))))
        have hL : 4 * (K : Rat) * (4 * (K : Rat))⁻¹ = 1 := by grind
        rw [hL] at hdiv; grind
      have hc_pos : (0 : Rat) < 1 + 1 / (4 * (K : Rat)) := by have := rat_div_pos (by grind : (0 : Rat) < 1) (by grind : (0 : Rat) < 4 * (K : Rat)); grind
      have h4fac : ((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2) ≤
          (1 + 1 / (4 * (K : Rat))) ^ 4 * ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) := by
        have hsq1 : ((m : Rat) + 1) ^ 2 ≤ ((1 + 1 / (4 * (K : Rat))) * (m : Rat)) ^ 2 := by
          rw [rat_pow_two, rat_pow_two]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h_m1 (by grind : (0 : Rat) ≤ (m : Rat) + 1))
                             (Rat.mul_le_mul_of_nonneg_right h_m1 (Rat.le_of_lt (Rat.mul_pos hc_pos hm_pos)))
        have h3 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h_mhalf (by rw [rat_pow_two]; exact Rat.mul_nonneg (by grind : (0 : Rat) ≤ (m : Rat) + 1) (by grind)))
                                (Rat.mul_le_mul_of_nonneg_right hsq1 (Rat.le_of_lt (Rat.mul_pos hc_pos hm_pos)))
        have h4 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h_nmhalf (Rat.mul_nonneg (by rw [rat_pow_two]; exact Rat.mul_nonneg (by grind : (0 : Rat) ≤ (m : Rat) + 1) (by grind)) (by grind : (0 : Rat) ≤ (m : Rat) + 1 / 2)))
                                (Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (Rat.mul_pos hc_pos hnm_pos)))
        have hR_eq : ((1 + 1 / (4 * (K : Rat))) * (m : Rat)) ^ 2 * ((1 + 1 / (4 * (K : Rat))) * (m : Rat)) *
            ((1 + 1 / (4 * (K : Rat))) * ((N - m : Nat) : Rat)) =
            (1 + 1 / (4 * (K : Rat))) ^ 4 * ((m : Rat) ^ 3 * ((N - m : Nat) : Rat)) := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind
        rw [hR_eq] at h4; exact h4
      have h1K_cancel : (1 - 1 / (K : Rat)) ^ 2 * (1 + 1 / (4 * (K : Rat))) ^ 4 ≤ 1 := by
        have hhalf : (1 - 1 / (K : Rat)) * (1 + 1 / (4 * (K : Rat))) ^ 2 ≤ 1 := by
          rw [rat_pow_two]; have hK_ne : (K : Rat) ≠ 0 := by grind
          have hexp : (1 - 1 / (K : Rat)) * ((1 + 1 / (4 * (K : Rat))) * (1 + 1 / (4 * (K : Rat)))) =
              1 - (8 * (K : Rat) * (K : Rat) + 7 * (K : Rat) + 1) / (16 * (K : Rat) * (K : Rat) * (K : Rat)) := by grind
          rw [hexp]
          have hnum : 0 ≤ 8 * (K : Rat) * (K : Rat) + 7 * (K : Rat) + 1 := by have := Rat.mul_pos hK_pos hK_pos; grind
          have hden3 : 0 < 16 * (K : Rat) * (K : Rat) * (K : Rat) :=
            Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by grind) hK_pos) hK_pos) hK_pos
          have := rat_div_nonneg hnum hden3; grind
        have hhalf_nn : 0 ≤ (1 - 1 / (K : Rat)) * (1 + 1 / (4 * (K : Rat))) ^ 2 :=
          Rat.mul_nonneg (by grind) (by rw [rat_pow_two]; exact Rat.le_of_lt (Rat.mul_pos hc_pos hc_pos))
        have hsq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hhalf hhalf_nn)
                                 (Rat.mul_le_mul_of_nonneg_right hhalf (by grind : (0 : Rat) ≤ 1))
        have hL_eq : (1 - 1 / (K : Rat)) ^ 2 * (1 + 1 / (4 * (K : Rat))) ^ 4 =
            ((1 - 1 / (K : Rat)) * (1 + 1 / (4 * (K : Rat))) ^ 2) * ((1 - 1 / (K : Rat)) * (1 + 1 / (4 * (K : Rat))) ^ 2) := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind
        rw [hL_eq]; grind
      have hm3nm_le : (m : Rat) ^ 3 * ((N - m : Nat) : Rat) ≤ ((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2 := by
        have hm3_le : (m : Rat) ^ 3 ≤ (x0 * (N : Rat)) ^ 3 := by
          have hsq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hm_le_x0N (Rat.le_of_lt hm_pos))
                                   (Rat.mul_le_mul_of_nonneg_right hm_le_x0N (Rat.le_of_lt (Rat.mul_pos hx0_pos hN_pos)))
          have h3 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hm_le_x0N (Rat.le_of_lt (Rat.mul_pos hm_pos hm_pos)))
                                  (Rat.mul_le_mul_of_nonneg_right hsq (Rat.le_of_lt (Rat.mul_pos hx0_pos hN_pos)))
          simp only [Rat.pow_succ, Rat.pow_zero]; grind
        have hnm_le2 : ((N - m : Nat) : Rat) ≤ x0 * t1 ^ 2 * (N : Rat) := by
          have h1 := Rat.mul_le_mul_of_nonneg_right hx1_le_x0 (Rat.le_of_lt (Rat.mul_pos (rat_pow_pos ht1_pos 2) hN_pos))
          have hL : x1 * (t1 ^ 2 * (N : Rat)) = x1 * t1 ^ 2 * (N : Rat) := by grind
          have hR : x0 * (t1 ^ 2 * (N : Rat)) = x0 * t1 ^ 2 * (N : Rat) := by grind
          rw [hL, hR] at h1; exact Rat.le_trans (Rat.le_of_lt hnm_lt_r) h1
        have hprod := Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_left hnm_le2 (Rat.le_of_lt (rat_pow_pos hm_pos 3)))
          (Rat.mul_le_mul_of_nonneg_right hm3_le (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hx0_pos (rat_pow_pos ht1_pos 2)) hN_pos)))
        have hR_eq : (x0 * (N : Rat)) ^ 3 * (x0 * t1 ^ 2 * (N : Rat)) = ((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2 := by
          simp only [Rat.pow_succ, Rat.pow_zero]; grind
        rw [hR_eq] at hprod; exact hprod
      have hstep1 := Rat.mul_le_mul_of_nonneg_left h4fac (Rat.le_of_lt (rat_pow_pos (by grind : (0 : Rat) < 1 - 1 / (K : Rat)) 2))
      have hstep2 : (1 - 1 / (K : Rat)) ^ 2 * ((1 + 1 / (4 * (K : Rat))) ^ 4 * ((m : Rat) ^ 3 * ((N - m : Nat) : Rat))) ≤
          (m : Rat) ^ 3 * ((N - m : Nat) : Rat) := by
        have h := Rat.mul_le_mul_of_nonneg_right h1K_cancel (Rat.le_of_lt (Rat.mul_pos (rat_pow_pos hm_pos 3) hnm_pos))
        grind
      exact Rat.le_trans (Rat.le_trans hstep1 hstep2) hm3nm_le
    have hD1_pos : 0 < ((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2) :=
      Rat.mul_pos (Rat.mul_pos (rat_pow_pos (by grind : (0 : Rat) < (m : Rat) + 1) 2) (by grind)) (by grind)
    have hD2_pos : 0 < ((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2 :=
      Rat.mul_pos (rat_pow_pos hden_pos 2) (rat_pow_pos hN_pos 2)
    have hdiv := Rat.mul_le_mul_of_nonneg_right hden_le (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hD1_pos hD2_pos)))
    have hmulN2 := Rat.mul_le_mul_of_nonneg_left hdiv (Rat.le_of_lt (rat_pow_pos hN_pos 2))
    have hL : (N : Rat) ^ 2 * ((1 - 1 / (K : Rat)) ^ 2 * (((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) *
        ((((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) * (((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2))⁻¹) =
        ((1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1)) ^ 2 := by
      rw [rat_cancel_left _ ((1 - 1 / (K : Rat)) ^ 2) _ (by grind) (by grind)]
      have hN_ne : (N : Rat) ≠ 0 := by grind
      have hd_ne : (N : Rat) * x0 ^ 2 * t1 ≠ 0 := by grind
      have : ∀ a b c : Rat, b ≠ 0 → c ≠ 0 → c ^ 2 * (a ^ 2 / (b ^ 2 * c ^ 2)) = (a / b) ^ 2 := by
        intro a b c hb hc; rw [rat_pow_two, rat_pow_two, rat_pow_two, rat_pow_two]
        have : b * b ≠ 0 := by grind
        have : c * c ≠ 0 := by grind
        have : b * b * (c * c) ≠ 0 := by grind
        grind
      exact this _ _ _ hd_ne hN_ne
    have hR : (N : Rat) ^ 2 * ((((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2) *
        ((((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) * (((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2))⁻¹) =
        (N : Rat) ^ 2 / (((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) := by
      have hc := rat_cancel_right (1 : Rat) (((N : Rat) * x0 ^ 2 * t1) ^ 2 * (N : Rat) ^ 2)
        (((m : Rat) + 1) ^ 2 * ((m : Rat) + 1 / 2) * (((N - m : Nat) : Rat) + 1 / 2)) (by grind) (by grind)
      rw [Rat.one_mul] at hc; rw [hc]; grind
    rw [hL, hR] at hmulN2; exact Rat.le_trans hmulN2 hv2
  have hrt_eq : ratioTerm N m = v * (((m : Rat) + 1) * W m (N - m)) := by
    unfold ratioTerm; dsimp only [v]
    have : (m : Rat) + 1 ≠ 0 := by grind
    grind
  rw [hrt_eq]
  have hW_lo : 1 - 4 / (K : Rat) ≤ ((m : Rat) + 1) * W m (N - m) := by
    have h := Rat.mul_le_mul_of_nonneg_left hW_bnds.1 (by grind : (0 : Rat) ≤ (m : Rat) + 1)
    have hL : ((m : Rat) + 1) * ((1 - 4 / (K : Rat)) / ((m : Rat) + 1)) = 1 - 4 / (K : Rat) := by grind
    rw [hL] at h; exact h
  have hW_hi : ((m : Rat) + 1) * W m (N - m) ≤ 1 + 5 / (K : Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_left hW_bnds.2 (by grind : (0 : Rat) ≤ (m : Rat) + 1)
    have hR : ((m : Rat) + 1) * ((1 + 5 / (K : Rat)) / ((m : Rat) + 1)) = 1 + 5 / (K : Rat) := by grind
    rw [hR] at h; exact h
  constructor
  · have h1 := Rat.mul_le_mul_of_nonneg_left hW_lo (Rat.le_of_lt hv_pos)
    have h2 := Rat.mul_le_mul_of_nonneg_right hv_lower (by grind : 0 ≤ 1 - 4 / (K : Rat))
    have hL : (1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1) * (1 - 4 / (K : Rat)) =
        (1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1) := by grind
    rw [hL] at h2; exact Rat.le_trans h2 h1
  · have h1 := Rat.mul_le_mul_of_nonneg_left hW_hi (Rat.le_of_lt hv_pos)
    have h2 := Rat.mul_le_mul_of_nonneg_right hv_upper (by grind : 0 ≤ 1 + 5 / (K : Rat))
    have hR : (1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0) * (1 + 5 / (K : Rat)) =
        (1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0) := by grind
    rw [hR] at h2; exact Rat.le_trans h1 h2

/-- Per-cell Riemann sum bounds over (gridPt M N (i+1), gridPt M N i]. -/
theorem bulk_cell_bounds (K N i : Nat) (hK : 10 ≤ K) (hN : 1000 * K ^ 10 ≤ N)
    (hi1 : K ^ 2 ≤ i) (hi2 : i < K ^ 4 - K ^ 3) :
    let M := K ^ 4
    ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) / (M : Rat) ≤
      ratSum (fun j => ratioTerm N (gridPt M N (i + 1) + 1 + j)) (gridPt M N i - gridPt M N (i + 1)) ∧
    ratSum (fun j => ratioTerm N (gridPt M N (i + 1) + 1 + j)) (gridPt M N i - gridPt M N (i + 1)) ≤
      ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat))) / (M : Rat) := by
  intro M
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hK_ge10 : (10 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hK
  have h1K_le : 1 / (K : Rat) ≤ 1 / 10 := by
    have hdiv := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 10) hK_pos)))
    have hL : 10 * (10 * (K : Rat))⁻¹ = 1 / (K : Rat) := by grind
    have hR : (K : Rat) * (10 * (K : Rat))⁻¹ = 1 / 10 := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have hM_pos_n : 0 < M := Nat.pow_pos (by omega)
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM_pos_n; grind
  have hN_ge1 : 1 ≤ N := by have : 1 ≤ K ^ 10 := Nat.one_le_pow 10 K (by omega); omega
  have hN_pos : (0 : Rat) < (N : Rat) := by have := Rat.natCast_le_natCast.mpr hN_ge1; grind
  let t0 : Rat := (i : Rat) / (M : Rat)
  let t1 : Rat := ((i + 1 : Nat) : Rat) / (M : Rat)
  let x0 : Rat := 1 / (1 + t0 ^ 2)
  let x1 : Rat := 1 / (1 + t1 ^ 2)
  have hi_pos : 0 < i := by have : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega); omega
  have ht0_pos : 0 < t0 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr hi_pos; grind) hM_pos
  have ht1_pos : 0 < t1 := rat_div_pos (by have := Rat.natCast_le_natCast.mpr (Nat.succ_pos i); grind) hM_pos
  have ht0_le_t1 : t0 ≤ t1 := by dsimp only [t0, t1]; rw [rat_natCast_add]; have := rat_div_pos (by grind : (0 : Rat) < 1) hM_pos; grind
  have ht1_le1 : t1 ≤ 1 := by
    have hle : i + 1 ≤ M := by dsimp only [M]; omega
    have hdiv := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle) (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hR : (M : Rat) * (M : Rat)⁻¹ = 1 := by grind
    rw [← Rat.div_def, hR] at hdiv; exact hdiv
  have ht0_ge : 1 / (K : Rat) ^ 2 ≤ t0 := by
    have hler : (K : Rat) ^ 2 ≤ (i : Rat) := by have := Rat.natCast_le_natCast.mpr hi1; rw [rat_natCast_pow] at this; exact this
    have hdiv := Rat.mul_le_mul_of_nonneg_right hler (Rat.le_of_lt (Rat.inv_pos.mpr hM_pos))
    have hL : (K : Rat) ^ 2 * (M : Rat)⁻¹ = 1 / (K : Rat) ^ 2 := by
      dsimp only [M]; rw [rat_natCast_pow]
      have hK4 : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
      rw [hK4]; grind
    rw [hL, ← Rat.div_def] at hdiv; exact hdiv
  have hx0_pos : 0 < x0 := rat_div_pos (by grind : (0 : Rat) < 1) (by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind)
  have hx1_pos : 0 < x1 := rat_div_pos (by grind : (0 : Rat) < 1) (by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind)
  have hx1_le_x0 : x1 ≤ x0 := by
    have hd_le : 1 + t0 ^ 2 ≤ 1 + t1 ^ 2 := by
      rw [rat_pow_two, rat_pow_two]
      have := Rat.mul_le_mul_of_nonneg_left ht0_le_t1 (Rat.le_of_lt ht0_pos)
      have := Rat.mul_le_mul_of_nonneg_right ht0_le_t1 (Rat.le_of_lt ht1_pos); grind
    have hd0_p : 0 < 1 + t0 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht0_pos ht0_pos; grind
    have hd1_p : 0 < 1 + t1 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right hd_le (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hd0_p hd1_p)))
    have hL : (1 + t0 ^ 2) * ((1 + t0 ^ 2) * (1 + t1 ^ 2))⁻¹ = x1 := by dsimp only [x1]; grind
    have hR : (1 + t1 ^ 2) * ((1 + t0 ^ 2) * (1 + t1 ^ 2))⁻¹ = x0 := by dsimp only [x0]; grind
    rw [hL, hR] at hdiv; exact hdiv
  have hx1_ge_half : 1 / 2 ≤ x1 := by
    have hd1 : 1 + t1 ^ 2 ≤ 2 := by
      rw [rat_pow_two]
      have := Rat.mul_le_mul_of_nonneg_left ht1_le1 (Rat.le_of_lt ht1_pos)
      have := Rat.mul_le_mul_of_nonneg_right ht1_le1 (by grind : (0 : Rat) ≤ 1); grind
    have hd1_pos : 0 < 1 + t1 ^ 2 := by rw [rat_pow_two]; have := Rat.mul_pos ht1_pos ht1_pos; grind
    have hdiv := Rat.mul_le_mul_of_nonneg_right hd1 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 2) hd1_pos)))
    have hL : (1 + t1 ^ 2) * (2 * (1 + t1 ^ 2))⁻¹ = 1 / 2 := by grind
    have hR : 2 * (2 * (1 + t1 ^ 2))⁻¹ = x1 := by dsimp only [x1]; grind
    rw [hL, hR] at hdiv; exact hdiv
  have hg0_le : (gridPt M N i : Rat) ≤ x0 * (N : Rat) := by
    have hden_pos : 0 < M * M + i * i := by have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have h := natDiv_le_ratDiv (M * M * N) (M * M + i * i) hden_pos
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + i * i : Nat) : Rat) = x0 * (N : Rat) := by
      have hgx := grid_x_eq M i hM_pos_n
      rw [rat_natCast_mul]; dsimp only [x0, t0]; grind
    rw [hsplit] at h; exact h
  have hg0_gt : x0 * (N : Rat) - 1 < (gridPt M N i : Rat) := by
    have hden_pos : 0 < M * M + i * i := by have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have h := ratDiv_lt_natDiv_succ (M * M * N) (M * M + i * i) hden_pos
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + i * i : Nat) : Rat) = x0 * (N : Rat) := by
      have hgx := grid_x_eq M i hM_pos_n
      rw [rat_natCast_mul]; dsimp only [x0, t0]; grind
    rw [hsplit] at h
    have h' : x0 * (N : Rat) < ((gridPt M N i + 1 : Nat) : Rat) := h
    rw [rat_natCast_add] at h'; grind
  have hg1_le : (gridPt M N (i + 1) : Rat) ≤ x1 * (N : Rat) := by
    have hden_pos : 0 < M * M + (i + 1) * (i + 1) := by have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have h := natDiv_le_ratDiv (M * M * N) (M * M + (i + 1) * (i + 1)) hden_pos
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + (i + 1) * (i + 1) : Nat) : Rat) = x1 * (N : Rat) := by
      have hgx := grid_x_eq M (i + 1) hM_pos_n
      rw [rat_natCast_mul]; dsimp only [x1, t1]; grind
    rw [hsplit] at h; exact h
  have hg1_gt : x1 * (N : Rat) - 1 < (gridPt M N (i + 1) : Rat) := by
    have hden_pos : 0 < M * M + (i + 1) * (i + 1) := by have : 0 < M * M := Nat.mul_pos hM_pos_n hM_pos_n; omega
    have h := ratDiv_lt_natDiv_succ (M * M * N) (M * M + (i + 1) * (i + 1)) hden_pos
    have hsplit : ((M * M * N : Nat) : Rat) / ((M * M + (i + 1) * (i + 1) : Nat) : Rat) = x1 * (N : Rat) := by
      have hgx := grid_x_eq M (i + 1) hM_pos_n
      rw [rat_natCast_mul]; dsimp only [x1, t1]; grind
    rw [hsplit] at h
    have h' : x1 * (N : Rat) < ((gridPt M N (i + 1) + 1 : Nat) : Rat) := h
    rw [rat_natCast_add] at h'; grind
  let L := gridPt M N i - gridPt M N (i + 1)
  have hsum_const : ∀ (c : Rat) (len : Nat), ratSum (fun _ => c) len = (len : Rat) * c := by
    intro c len; induction len with
    | zero => simp only [ratSum]; grind
    | succ l ihl => rw [ratSum_succ, ihl, rat_natCast_add]; grind
  have hL_rat : (L : Rat) = (gridPt M N i : Rat) - (gridPt M N (i + 1) : Rat) := by
    have := congrArg (fun x : Nat => (x : Rat)) (Nat.sub_add_cancel (gridPt_antitone M N (Nat.le_succ i)))
    rw [rat_natCast_add] at this; grind
  have hround1 : 1 / ((N : Rat) * x1 ^ 2 * t0) ≤ 1 / ((K : Rat) * (M : Rat)) := by
    have hden_ge : (K : Rat) * (M : Rat) ≤ (N : Rat) * x1 ^ 2 * t0 := by
      have hx1_sq : (1 / 4 : Rat) ≤ x1 ^ 2 := by
        rw [rat_pow_two]
        have := Rat.mul_le_mul_of_nonneg_left hx1_ge_half (by grind : (0 : Rat) ≤ 1 / 2)
        have := Rat.mul_le_mul_of_nonneg_right hx1_ge_half (Rat.le_of_lt hx1_pos); grind
      have hprod1 := Rat.mul_le_mul_of_nonneg_left ht0_ge (by grind : (0 : Rat) ≤ 1 / 4)
      have hprod2 := Rat.mul_le_mul_of_nonneg_right hx1_sq (Rat.le_of_lt ht0_pos)
      have hprod3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hprod1 hprod2) (Rat.le_of_lt hN_pos)
      have hK10_r : 1000 * (K : Rat) ^ 10 ≤ (N : Rat) := by
        have := Rat.natCast_le_natCast.mpr hN; rw [rat_natCast_mul, rat_natCast_pow] at this; exact this
      have hprod4 := Rat.mul_le_mul_of_nonneg_right hK10_r (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (rat_pow_pos hK_pos 2)))
      have hsimp : 1000 * (K : Rat) ^ 10 * (1 / 4 * (1 / (K : Rat) ^ 2)) = 250 * (K : Rat) ^ 8 := by
        have h10 : (K : Rat) ^ 10 = (K : Rat) ^ 8 * (K : Rat) ^ 2 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
        have : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2; rw [h10]; grind
      have hKM_le : (K : Rat) * (M : Rat) ≤ 250 * (K : Rat) ^ 8 := by
        dsimp only [M]; rw [rat_natCast_pow]
        have h5 : (K : Rat) * (K : Rat) ^ 4 = (K : Rat) ^ 5 := by rw [Rat.mul_comm]; exact (Rat.pow_succ (K : Rat) 4).symm
        have h58 : (K : Rat) ^ 5 ≤ (K : Rat) ^ 8 := by
          have : K ^ 5 ≤ K ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          have := Rat.natCast_le_natCast.mpr this; rw [rat_natCast_pow, rat_natCast_pow] at this; exact this
        have h8pos := rat_pow_pos hK_pos 8; rw [h5]; grind
      rw [hsimp] at hprod4
      have hR_eq : (N : Rat) * (x1 ^ 2 * t0) = (N : Rat) * x1 ^ 2 * t0 := by grind
      rw [hR_eq] at hprod3; exact Rat.le_trans hKM_le (Rat.le_trans hprod4 hprod3)
    have hKM_pos := Rat.mul_pos hK_pos hM_pos
    have hD_pos : 0 < (N : Rat) * x1 ^ 2 * t0 :=
      Rat.mul_pos (Rat.mul_pos hN_pos (by rw [rat_pow_two]; exact Rat.mul_pos hx1_pos hx1_pos)) ht0_pos
    have hdiv := Rat.mul_le_mul_of_nonneg_right hden_ge (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hKM_pos hD_pos)))
    have hL : (K : Rat) * (M : Rat) * (((K : Rat) * (M : Rat)) * ((N : Rat) * x1 ^ 2 * t0))⁻¹ = 1 / ((N : Rat) * x1 ^ 2 * t0) := by grind
    have hR : (N : Rat) * x1 ^ 2 * t0 * (((K : Rat) * (M : Rat)) * ((N : Rat) * x1 ^ 2 * t0))⁻¹ = 1 / ((K : Rat) * (M : Rat)) := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have hround0 : 1 / ((N : Rat) * x0 ^ 2 * t1) ≤ 1 / ((K : Rat) * (M : Rat)) := by
    have hden_ge : (N : Rat) * x1 ^ 2 * t0 ≤ (N : Rat) * x0 ^ 2 * t1 := by
      have hsq : x1 ^ 2 ≤ x0 ^ 2 := by
        rw [rat_pow_two, rat_pow_two]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hx1_le_x0 (Rat.le_of_lt hx1_pos))
                           (Rat.mul_le_mul_of_nonneg_right hx1_le_x0 (Rat.le_of_lt hx0_pos))
      have h1 := Rat.mul_le_mul_of_nonneg_left ht0_le_t1 (Rat.le_of_lt (rat_pow_pos hx1_pos 2))
      have h2 := Rat.mul_le_mul_of_nonneg_right hsq (Rat.le_of_lt ht1_pos)
      have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 h2) (Rat.le_of_lt hN_pos)
      grind
    have hD1_pos : 0 < (N : Rat) * x1 ^ 2 * t0 := Rat.mul_pos (Rat.mul_pos hN_pos (by rw [rat_pow_two]; exact Rat.mul_pos hx1_pos hx1_pos)) ht0_pos
    have hD0_pos : 0 < (N : Rat) * x0 ^ 2 * t1 := Rat.mul_pos (Rat.mul_pos hN_pos (by rw [rat_pow_two]; exact Rat.mul_pos hx0_pos hx0_pos)) ht1_pos
    have hdiv := Rat.mul_le_mul_of_nonneg_right hden_ge (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hD1_pos hD0_pos)))
    have hL : (N : Rat) * x1 ^ 2 * t0 * (((N : Rat) * x1 ^ 2 * t0) * ((N : Rat) * x0 ^ 2 * t1))⁻¹ = 1 / ((N : Rat) * x0 ^ 2 * t1) := by grind
    have hR : (N : Rat) * x0 ^ 2 * t1 * (((N : Rat) * x1 ^ 2 * t0) * ((N : Rat) * x0 ^ 2 * t1))⁻¹ = 1 / ((N : Rat) * x1 ^ 2 * t0) := by grind
    rw [hL, hR] at hdiv; exact Rat.le_trans hdiv hround1
  have hge_g : gridPt M N (i + 1) ≤ gridPt M N i := gridPt_antitone M N (Nat.le_succ i)
  constructor
  · have hlo_sum : (L : Rat) * ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1)) ≤
        ratSum (fun j => ratioTerm N (gridPt M N (i + 1) + 1 + j)) L := by
      rw [← hsum_const]
      exact ratSum_le (fun j hj => (bulk_point_bounds K N i (gridPt M N (i + 1) + 1 + j) hK hN hi1 hi2
        (by dsimp only [M]; omega) (by dsimp only [M, L] at hj ⊢; omega)).1)
    have hL_ge : (x0 - x1) * (N : Rat) - 1 ≤ (L : Rat) := by rw [hL_rat]; grind
    have hcoeff_nn : 0 ≤ (1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) := Rat.mul_nonneg (by grind) (by grind)
    have hD0_pos : 0 < (N : Rat) * x0 ^ 2 * t1 := Rat.mul_pos (Rat.mul_pos hN_pos (rat_pow_pos hx0_pos 2)) ht1_pos
    have hstep1 := Rat.mul_le_mul_of_nonneg_right hL_ge (rat_div_nonneg hcoeff_nn hD0_pos)
    have hstep2 : ((x0 - x1) * (N : Rat) - 1) * ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) / ((N : Rat) * x0 ^ 2 * t1)) =
        ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat))) * ((x0 - x1) / (x0 ^ 2 * t1) - 1 / ((N : Rat) * x0 ^ 2 * t1)) := by
      have hN_ne : (N : Rat) ≠ 0 := by grind
      have hD_ne : x0 ^ 2 * t1 ≠ 0 := by have := Rat.mul_pos (rat_pow_pos hx0_pos 2) ht1_pos; grind
      have : ∀ a b c n d : Rat, n ≠ 0 → d ≠ 0 →
          ((a - b) * n - 1) * (c / (n * d)) = c * ((a - b) / d - 1 / (n * d)) := by
        intro a b c n d hn hd
        have : n * d ≠ 0 := by grind
        grind
      have heq := this x0 x1 ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat))) (N : Rat) (x0 ^ 2 * t1) hN_ne hD_ne
      rw [← Rat.mul_assoc] at heq; exact heq
    have halg_lo := grid_cell_lower_alg K M i hK rfl hi1 hi2
    have hdiff_ge : (2 - 7 / (K : Rat)) / (M : Rat) ≤ (x0 - x1) / (x0 ^ 2 * t1) - 1 / ((N : Rat) * x0 ^ 2 * t1) := by
      have hK_ne : (K : Rat) ≠ 0 := by grind
      have hM_ne : (M : Rat) ≠ 0 := by grind
      have h1KM : 1 / ((K : Rat) * (M : Rat)) = (1 / (K : Rat)) / (M : Rat) := by
        have : ∀ a b : Rat, a ≠ 0 → b ≠ 0 → 1 / (a * b) = (1 / a) / b := by
          intro a b ha hb
          have : a * b ≠ 0 := by grind
          grind
        exact this _ _ hK_ne hM_ne
      rw [h1KM] at hround0
      have : (2 - 7 / (K : Rat)) / (M : Rat) = (2 - 6 / (K : Rat)) / (M : Rat) - (1 / (K : Rat)) / (M : Rat) := by grind
      grind
    have hstep3 := Rat.mul_le_mul_of_nonneg_left hdiff_ge hcoeff_nn
    have hL_eq : ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat))) * ((2 - 7 / (K : Rat)) / (M : Rat)) =
        ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) / (M : Rat) := by grind
    rw [hL_eq] at hstep3; rw [hstep2] at hstep1
    exact Rat.le_trans (Rat.le_trans hstep3 hstep1) hlo_sum
  · have hhi_sum : ratSum (fun j => ratioTerm N (gridPt M N (i + 1) + 1 + j)) L ≤
        (L : Rat) * ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0)) := by
      rw [← hsum_const]
      exact ratSum_le (fun j hj => (bulk_point_bounds K N i (gridPt M N (i + 1) + 1 + j) hK hN hi1 hi2
        (by dsimp only [M]; omega) (by dsimp only [M, L] at hj ⊢; omega)).2)
    have hL_le : (L : Rat) ≤ (x0 - x1) * (N : Rat) + 1 := by rw [hL_rat]; grind
    have h1K_nn : (0 : Rat) ≤ 1 / (K : Rat) := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
    have hcoeff_nn : 0 ≤ (1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) := Rat.mul_nonneg (by grind) (by grind)
    have hD1_pos : 0 < (N : Rat) * x1 ^ 2 * t0 := Rat.mul_pos (Rat.mul_pos hN_pos (rat_pow_pos hx1_pos 2)) ht0_pos
    have hstep1 := Rat.mul_le_mul_of_nonneg_right hL_le (rat_div_nonneg hcoeff_nn hD1_pos)
    have hstep2 : ((x0 - x1) * (N : Rat) + 1) * ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) / ((N : Rat) * x1 ^ 2 * t0)) =
        ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat))) * ((x0 - x1) / (x1 ^ 2 * t0) + 1 / ((N : Rat) * x1 ^ 2 * t0)) := by
      have hN_ne : (N : Rat) ≠ 0 := by grind
      have hD_ne : x1 ^ 2 * t0 ≠ 0 := by have := Rat.mul_pos (rat_pow_pos hx1_pos 2) ht0_pos; grind
      have : ∀ a b c n d : Rat, n ≠ 0 → d ≠ 0 →
          ((a - b) * n + 1) * (c / (n * d)) = c * ((a - b) / d + 1 / (n * d)) := by
        intro a b c n d hn hd
        have : n * d ≠ 0 := by grind
        grind
      have heq := this x0 x1 ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat))) (N : Rat) (x1 ^ 2 * t0) hN_ne hD_ne
      rw [← Rat.mul_assoc] at heq; exact heq
    have halg_hi := grid_cell_upper_alg K M i hK rfl hi1 hi2
    have hsum_le : (x0 - x1) / (x1 ^ 2 * t0) + 1 / ((N : Rat) * x1 ^ 2 * t0) ≤ (2 + 9 / (K : Rat)) / (M : Rat) := by
      have hK_ne : (K : Rat) ≠ 0 := by grind
      have hM_ne : (M : Rat) ≠ 0 := by grind
      have h1KM : 1 / ((K : Rat) * (M : Rat)) = (1 / (K : Rat)) / (M : Rat) := by
        have : ∀ a b : Rat, a ≠ 0 → b ≠ 0 → 1 / (a * b) = (1 / a) / b := by
          intro a b ha hb
          have : a * b ≠ 0 := by grind
          grind
        exact this _ _ hK_ne hM_ne
      rw [h1KM] at hround1
      have : (2 + 9 / (K : Rat)) / (M : Rat) = (2 + 8 / (K : Rat)) / (M : Rat) + (1 / (K : Rat)) / (M : Rat) := by grind
      grind
    have hstep3 := Rat.mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    have hR_eq : ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat))) * ((2 + 9 / (K : Rat)) / (M : Rat)) =
        ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat))) / (M : Rat) := by grind
    rw [hR_eq] at hstep3; rw [hstep2] at hstep1
    exact Rat.le_trans (Rat.le_trans hhi_sum hstep1) hstep3

/-- Bulk upper and lower sandwich: for K >= 10 and N >= 1000 * K^10,
    2 - 40 / K <= sum_{m in (m1, m2]} ratioTerm N m <= 2 + 40 / K. -/
theorem bulk_sandwich (K N : Nat) (hK : 10 ≤ K) (hN : 1000 * K ^ 10 ≤ N) :
    let M := K ^ 4
    let iStart := K ^ 2
    let iEnd := K ^ 4 - K ^ 3
    let m1 := gridPt M N iEnd
    let m2 := gridPt M N iStart
    2 - 40 / (K : Rat) ≤ ratSum (fun j => ratioTerm N (m1 + 1 + j)) (m2 - m1) ∧
    ratSum (fun j => ratioTerm N (m1 + 1 + j)) (m2 - m1) ≤ 2 + 40 / (K : Rat) := by
  intro M iStart iEnd m1 m2
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK; grind
  have hK_ge10 : (10 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hK
  have h1K_le : 1 / (K : Rat) ≤ 1 / 10 := by
    have hdiv := Rat.mul_le_mul_of_nonneg_right hK_ge10 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by grind : (0 : Rat) < 10) hK_pos)))
    have hL : 10 * (10 * (K : Rat))⁻¹ = 1 / (K : Rat) := by grind
    have hR : (K : Rat) * (10 * (K : Rat))⁻¹ = 1 / 10 := by grind
    rw [hL, hR] at hdiv; exact hdiv
  have hM_pos_n : 0 < M := Nat.pow_pos (by omega)
  have hM_pos : (0 : Rat) < (M : Rat) := by have := Rat.natCast_le_natCast.mpr hM_pos_n; grind
  have hi_le : iStart ≤ iEnd := by
    have h1 : K ^ 4 = K * K * K ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have h2 : K ^ 3 = K * K ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have hK_sq : 1 + K ≤ K * K := by
      let K' := K - 10
      have hKe : K = K' + 10 := by omega
      rw [hKe]; grind
    have h3 : K ^ 2 + K ^ 3 ≤ K ^ 4 := by
      rw [h1, h2]
      have h4 := Nat.mul_le_mul_right (K ^ 2) hK_sq
      grind
    dsimp only [iStart, iEnd]; omega
  rw [ratSum_grid_partition (ratioTerm N) M N iStart iEnd hi_le]
  have hsum_const : ∀ (c : Rat) (len : Nat), ratSum (fun _ => c) len = (len : Rat) * c := by
    intro c len; induction len with
    | zero => simp only [ratSum]; grind
    | succ l ihl => rw [ratSum_succ, ihl, rat_natCast_add]; grind
  have hlen_rat : ((iEnd - iStart : Nat) : Rat) / (M : Rat) = 1 - 1 / (K : Rat) - 1 / (K : Rat) ^ 2 := by
    have hadd : (iEnd - iStart) + iStart + K ^ 3 = M := by
      have h1 : (iEnd - iStart) + iStart = iEnd := Nat.sub_add_cancel hi_le
      have h2 : iEnd + K ^ 3 = M := Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hrat := congrArg (fun x : Nat => (x : Rat)) hadd
    simp only [rat_natCast_add] at hrat
    dsimp only [iStart, M] at hrat ⊢
    simp only [rat_natCast_pow] at hrat ⊢
    have hK4a : (K : Rat) ^ 4 = (K : Rat) ^ 3 * (K : Rat) := Rat.pow_succ _ 3
    have hK4b : (K : Rat) ^ 4 = (K : Rat) ^ 2 * (K : Rat) ^ 2 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hK_ne : (K : Rat) ≠ 0 := by grind
    have hK2_ne : (K : Rat) ^ 2 ≠ 0 := rat_pow_ne_zero hK_pos 2
    have hK3_ne : (K : Rat) ^ 3 ≠ 0 := rat_pow_ne_zero hK_pos 3
    have hK4_ne : (K : Rat) ^ 4 ≠ 0 := rat_pow_ne_zero hK_pos 4
    grind
  have hlen_ge : 1 - 2 / (K : Rat) ≤ ((iEnd - iStart : Nat) : Rat) / (M : Rat) := by
    rw [hlen_rat]
    have h1K2 : 1 / (K : Rat) ^ 2 ≤ 1 / (K : Rat) := by
      have hK_ge1 : (1 : Rat) ≤ (K : Rat) := by grind
      have hK12 : (K : Rat) ≤ (K : Rat) ^ 2 := by rw [rat_pow_two]; have := Rat.mul_le_mul_of_nonneg_left hK_ge1 (Rat.le_of_lt hK_pos); grind
      have hdiv := Rat.mul_le_mul_of_nonneg_right hK12 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hK_pos (rat_pow_pos hK_pos 2))))
      have hL : (K : Rat) * ((K : Rat) * (K : Rat) ^ 2)⁻¹ = 1 / (K : Rat) ^ 2 := by grind
      have hR : (K : Rat) ^ 2 * ((K : Rat) * (K : Rat) ^ 2)⁻¹ = 1 / (K : Rat) := by grind
      rw [hL, hR] at hdiv; exact hdiv
    grind
  have hlen_le : ((iEnd - iStart : Nat) : Rat) / (M : Rat) ≤ 1 := by
    rw [hlen_rat]
    have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
    have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (rat_pow_pos hK_pos 2); grind
  constructor
  · have h1 : ((iEnd - iStart : Nat) : Rat) * (((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) / (M : Rat)) ≤
        ratSum (fun idx => ratSum (fun j => ratioTerm N (gridPt M N (iStart + idx + 1) + 1 + j))
          (gridPt M N (iStart + idx) - gridPt M N (iStart + idx + 1))) (iEnd - iStart) := by
      rw [← hsum_const]
      exact ratSum_le (fun idx hidx => (bulk_cell_bounds K N (iStart + idx) hK hN (by dsimp only [iStart]; omega) (by dsimp only [iStart, iEnd]; omega)).1)
    have hrew : ((iEnd - iStart : Nat) : Rat) * (((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) / (M : Rat)) =
        (((iEnd - iStart : Nat) : Rat) / (M : Rat)) * ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) := by
      have : (M : Rat) ≠ 0 := by grind
      grind
    rw [hrew] at h1
    have hprod_nn : 0 ≤ (1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat)) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_right hlen_ge hprod_nn
    have h3 : 2 - 40 / (K : Rat) ≤ (1 - 2 / (K : Rat)) * ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) := by
      let u := 1 / (K : Rat)
      have hu_nn : 0 ≤ u := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
      have hu_le : u ≤ 1 / 10 := h1K_le
      have h1a : 1 - 6 * u ≤ (1 - 2 * u) * (1 - 4 * u) := by have := Rat.mul_nonneg hu_nn hu_nn; grind
      have h1b : 1 - 7 * u ≤ (1 - 6 * u) * (1 - u) := by have := Rat.mul_nonneg hu_nn hu_nn; grind
      have h1c : 1 - 7 * u ≤ (1 - 2 * u) * (1 - 4 * u) * (1 - u) :=
        Rat.le_trans h1b (Rat.mul_le_mul_of_nonneg_right h1a (by grind))
      have h1d : 2 - 21 * u ≤ (1 - 7 * u) * (2 - 7 * u) := by have := Rat.mul_nonneg hu_nn hu_nn; grind
      have h1e := Rat.le_trans h1d (Rat.mul_le_mul_of_nonneg_right h1c (by grind : 0 ≤ 2 - 7 * u))
      have h21 : 2 - 40 * u ≤ 2 - 21 * u := by grind
      have heq : (1 - 2 * u) * (1 - 4 * u) * (1 - u) * (2 - 7 * u) =
          (1 - 2 / (K : Rat)) * ((1 - 4 / (K : Rat)) * (1 - 1 / (K : Rat)) * (2 - 7 / (K : Rat))) := by dsimp only [u]; grind
      have heqL : 2 - 40 * u = 2 - 40 / (K : Rat) := by dsimp only [u]; grind
      rw [← heq, ← heqL]; exact Rat.le_trans h21 h1e
    exact Rat.le_trans (Rat.le_trans h3 h2) h1
  · have h1 : ratSum (fun idx => ratSum (fun j => ratioTerm N (gridPt M N (iStart + idx + 1) + 1 + j))
          (gridPt M N (iStart + idx) - gridPt M N (iStart + idx + 1))) (iEnd - iStart) ≤
        ((iEnd - iStart : Nat) : Rat) * (((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat))) / (M : Rat)) := by
      rw [← hsum_const]
      exact ratSum_le (fun idx hidx => (bulk_cell_bounds K N (iStart + idx) hK hN (by dsimp only [iStart]; omega) (by dsimp only [iStart, iEnd]; omega)).2)
    have hrew : ((iEnd - iStart : Nat) : Rat) * (((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat))) / (M : Rat)) =
        (((iEnd - iStart : Nat) : Rat) / (M : Rat)) * ((1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat))) := by
      have : (M : Rat) ≠ 0 := by grind
      grind
    rw [hrew] at h1
    have hprod_nn : 0 ≤ (1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat)) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_right hlen_le hprod_nn
    rw [Rat.one_mul] at h2
    have h3 : (1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat)) ≤ 2 + 40 / (K : Rat) := by
      let u := 1 / (K : Rat)
      have hu_nn : 0 ≤ u := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hK_pos
      have hu_le : u ≤ 1 / 10 := h1K_le
      have hu2 : u * u ≤ u / 10 := by have := Rat.mul_le_mul_of_nonneg_left hu_le hu_nn; grind
      have h1a : (1 + 5 * u) * (1 + u) ≤ 1 + 7 * u := by grind
      have h1b := Rat.mul_le_mul_of_nonneg_right h1a (by grind : 0 ≤ 2 + 9 * u)
      have h1c : (1 + 7 * u) * (2 + 9 * u) ≤ 2 + 40 * u := by grind
      have heq : (1 + 5 * u) * (1 + u) * (2 + 9 * u) =
          (1 + 5 / (K : Rat)) * (1 + 1 / (K : Rat)) * (2 + 9 / (K : Rat)) := by dsimp only [u]; grind
      have heqR : 2 + 40 * u = 2 + 40 / (K : Rat) := by dsimp only [u]; grind
      rw [← heq, ← heqR]; exact Rat.le_trans h1b h1c
    exact Rat.le_trans (Rat.le_trans h1 h2) h3

theorem rat_inv_den_le {ε : Rat} (hε : 0 < ε) : 1 / (ε.den : Rat) ≤ ε := by
  have hnum : 0 < ε.num := by
    have h := (Rat.lt_iff 0 ε).mp hε
    simp at h; exact h
  have hden : 0 < ε.den := Nat.pos_of_ne_zero ε.den_nz
  have hdiv : (1 : Rat) / (ε.den : Rat) = Rat.divInt 1 ε.den := by
    rw [Rat.divInt_eq_div]; rfl
  rw [hdiv, Rat.le_iff]
  have hmk : Rat.divInt 1 ε.den = Rat.normalize 1 ε.den ε.den_nz := by
    unfold Rat.divInt mkRat; simp [ε.den_nz]
  have hnum1 : (Rat.divInt 1 ε.den).num = 1 := by
    rw [hmk]; unfold Rat.normalize; simp [Nat.gcd_one_left]
  have hden1 : (Rat.divInt 1 ε.den).den = ε.den := by
    rw [hmk]; unfold Rat.normalize; simp [Nat.gcd_one_left]
  rw [hnum1, hden1]
  have h1 : (1 : Int) ≤ ε.num := by omega
  have := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg ε.den)
  simpa using this

/-- Main Theorem resolving Open Question 7 of Csáki & Földes (2024):
    The ratio of the 2N-step return probability of the Half-Plane Half-Comb (HPHC) walk
    to that of the 2D Simple Symmetric Random Walk (SSRW) converges to 2 as N -> infinity. -/
theorem hphc_return_ratio_tendsto_two :
    ∀ ε : Rat, 0 < ε → ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      2 - ε < hphcReturn N / ssrwReturn N ∧ hphcReturn N / ssrwReturn N < 2 + ε := by
  intro ε hε
  let K : Nat := max 10 (132 * ε.den + 1)
  have hK10 : 10 ≤ K := Nat.le_max_left 10 _
  have hK_pos : (0 : Rat) < (K : Rat) := by have := Rat.natCast_le_natCast.mpr hK10; grind
  have h131_lt : 131 / (K : Rat) < ε := by
    have hden_pos_n : 0 < ε.den := Nat.pos_of_ne_zero ε.den_nz
    have hden_pos : (0 : Rat) < (ε.den : Rat) := by have := Rat.natCast_le_natCast.mpr hden_pos_n; grind
    have hε_ge := rat_inv_den_le hε
    have hlt_n : 131 * ε.den < K := by
      have : 132 * ε.den + 1 ≤ K := Nat.le_max_right 10 _; omega
    have hlt_r : 131 * (ε.den : Rat) < (K : Rat) := by
      have := Rat.natCast_lt_natCast.mpr hlt_n; simpa [rat_natCast_mul] using this
    have hdiv := Rat.mul_lt_mul_of_pos_right hlt_r (Rat.inv_pos.mpr (Rat.mul_pos hK_pos hden_pos))
    have hL : 131 * (ε.den : Rat) * ((K : Rat) * (ε.den : Rat))⁻¹ = 131 / (K : Rat) := by grind
    have hR : (K : Rat) * ((K : Rat) * (ε.den : Rat))⁻¹ = 1 / (ε.den : Rat) := by grind
    rw [hL, hR] at hdiv; grind
  refine ⟨1000 * K ^ 10, fun N hN => ?_⟩
  have hN6 : 100 * K ^ 6 ≤ N := by
    have : K ^ 6 ≤ K ^ 10 := Nat.pow_le_pow_right (by omega) (by omega); omega
  rw [hphc_ratio_eq N]
  let M := K ^ 4
  let iStart := K ^ 2
  let iEnd := K ^ 4 - K ^ 3
  let mL := N / 2 - N / (4 * K)
  let m1 := gridPt M N iEnd
  let m2 := gridPt M N iStart
  have hi_le : iStart ≤ iEnd := by
    have h1 : K ^ 4 = K * K * K ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have h2 : K ^ 3 = K * K ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    have hK_sq : 1 + K ≤ K * K := by
      let K' := K - 10
      have hKe : K = K' + 10 := by omega
      rw [hKe]; grind
    have h3 : K ^ 2 + K ^ 3 ≤ K ^ 4 := by
      rw [h1, h2]; have h4 := Nat.mul_le_mul_right (K ^ 2) hK_sq; grind
    dsimp only [iStart, iEnd]; omega
  have hmL_le_m1 : mL ≤ m1 + 1 := by
    have hm1_ge : N / 2 ≤ m1 := by
      have hM_pos : 0 < M := Nat.pow_pos (by omega)
      have hi_le_M : iEnd ≤ M := Nat.sub_le _ _
      have hden : M * M + iEnd * iEnd ≤ 2 * (M * M) := by
        have := Nat.mul_le_mul hi_le_M hi_le_M; omega
      have hden_pos : 0 < M * M + iEnd * iEnd := by have := Nat.mul_pos hM_pos hM_pos; omega
      have hMM_pos : 0 < M * M := Nat.mul_pos hM_pos hM_pos
      unfold m1 gridPt
      calc N / 2 = (M * M * N) / (M * M * 2) := (Nat.mul_div_mul_left N 2 hMM_pos).symm
        _ = (M * M * N) / (2 * (M * M)) := by rw [Nat.mul_comm (M * M) 2]
        _ ≤ (M * M * N) / (M * M + iEnd * iEnd) := Nat.div_le_div_left hden hden_pos
    have : mL ≤ N / 2 := Nat.sub_le _ _
    omega
  have hm1_le_m2 : m1 ≤ m2 := gridPt_antitone M N hi_le
  have hm2_le_N : m2 ≤ N := gridPt_le_N M N iStart
  have hsplit_all :
      ratSum (ratioTerm N) (N + 1) =
      ratSum (ratioTerm N) mL +
      ratSum (fun j => ratioTerm N (mL + j)) (m1 + 1 - mL) +
      ratSum (fun j => ratioTerm N (m1 + 1 + j)) (m2 - m1) +
      ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) := by
    calc ratSum (ratioTerm N) (N + 1)
        = ratSum (ratioTerm N) ((m2 + 1) + (N - m2)) := by rw [show N + 1 = (m2 + 1) + (N - m2) by omega]
      _ = ratSum (ratioTerm N) (m2 + 1) + ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) := ratSum_split _ _ _
      _ = ratSum (ratioTerm N) ((m1 + 1) + (m2 - m1)) + ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) := by
            rw [show m2 + 1 = (m1 + 1) + (m2 - m1) by omega]
      _ = ratSum (ratioTerm N) (m1 + 1) + ratSum (fun j => ratioTerm N (m1 + 1 + j)) (m2 - m1) +
          ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) := by rw [ratSum_split]
      _ = ratSum (ratioTerm N) (mL + (m1 + 1 - mL)) + ratSum (fun j => ratioTerm N (m1 + 1 + j)) (m2 - m1) +
          ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) := by
            congr 3; omega
      _ = ratSum (ratioTerm N) mL + ratSum (fun j => ratioTerm N (mL + j)) (m1 + 1 - mL) +
          ratSum (fun j => ratioTerm N (m1 + 1 + j)) (m2 - m1) +
          ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) := by rw [ratSum_split]
  rw [hsplit_all]
  have hleft := left_tail_bound K N hK10 hN6
  have hmid := middle_strip_bound K N hK10 hN6
  have hright := right_tail_bound K N hK10 hN6
  have hbulk := bulk_sandwich K N hK10 hN
  have hleft_nn : 0 ≤ ratSum (ratioTerm N) mL := ratSum_nonneg (fun i _ => ratioTerm_nonneg N i)
  have hmid_nn : 0 ≤ ratSum (fun j => ratioTerm N (mL + j)) (m1 + 1 - mL) :=
    ratSum_nonneg (fun j _ => ratioTerm_nonneg N _)
  have hright_nn : 0 ≤ ratSum (fun j => ratioTerm N (m2 + 1 + j)) (N - m2) :=
    ratSum_nonneg (fun j _ => ratioTerm_nonneg N _)
  have h40_lt : 40 / (K : Rat) < ε := by
    have : 40 / (K : Rat) ≤ 131 / (K : Rat) := by
      have h := Rat.mul_le_mul_of_nonneg_right (by grind : (40 : Rat) ≤ 131) (Rat.le_of_lt (Rat.inv_pos.mpr hK_pos))
      rw [← Rat.div_def, ← Rat.div_def] at h; exact h
    grind
  constructor
  · have := hbulk.1; grind
  · have := hbulk.2
    have h7 : 7 / (K : Rat) + 80 / (K : Rat) + (2 + 40 / (K : Rat)) + 4 / (K : Rat) = 2 + 131 / (K : Rat) := by grind
    grind

end HPHCQuestion7

#print axioms HPHCQuestion7.ssrwReturn_eq
#print axioms HPHCQuestion7.hphcReturn_decomp
#print axioms HPHCQuestion7.bridgeCount_eq_closed
#print axioms HPHCQuestion7.hphc_return_ratio_tendsto_two
