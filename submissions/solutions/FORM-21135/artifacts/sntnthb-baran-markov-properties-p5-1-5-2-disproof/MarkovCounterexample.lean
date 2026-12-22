/-
  Counterexample resolving Problem 5.1 and Problem 5.2 of
  M. Baran, L. Bialas-Ciez, R. Eggink, A. Kowalska, B. Nagy, and R. Pierzchala (2017),
  "Selected open problems in polynomial approximation and potential theory",
  Dolomites Research Notes on Approximation (DRNA) 10, 161-168.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace MarkovCounterexample

/-! ## Section 1: Pure Natural Number Arithmetic for Sawtooth Weights and Factorial Bounds -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [fact]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left (fact n) (Nat.succ_pos n))

def fallingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => n * fallingFact (n - 1) k

theorem fallingFact_eq_mul_fact (n k : Nat) (h : k ≤ n) :
    fallingFact n k * fact (n - k) = fact n := by
  induction k generalizing n with
  | zero =>
    simp [fallingFact]
  | succ k ih =>
    have hn : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) h
    have hsub : k ≤ n - 1 := by omega
    have h1 : n - (k + 1) = (n - 1) - k := by omega
    rw [fallingFact, h1, Nat.mul_assoc, ih (n - 1) hsub]
    cases n with
    | zero => omega
    | succ m => simp [fact]

theorem fallingFact_ge_pow (n k : Nat) (h : k ≤ n) :
    (n - k) ^ k ≤ fallingFact n k := by
  induction k generalizing n with
  | zero => simp [fallingFact]
  | succ k ih =>
    have h1 : k ≤ n - 1 := by omega
    have h2 : n - (k + 1) = (n - 1) - k := by omega
    rw [fallingFact, Nat.pow_succ, Nat.mul_comm]
    have hle1 : n - (k + 1) ≤ n := by omega
    have hle2 : (n - (k + 1)) ^ k ≤ fallingFact (n - 1) k := by
      rw [h2]; exact ih (n - 1) h1
    exact Nat.mul_le_mul hle1 hle2

theorem fact_le_fallingFact (n k : Nat) (h : k ≤ n) :
    fact k ≤ fallingFact n k := by
  induction k generalizing n with
  | zero => simp [fact, fallingFact]
  | succ k ih =>
    have h1 : k ≤ n - 1 := by omega
    rw [fact, fallingFact]
    exact Nat.mul_le_mul h (ih (n - 1) h1)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_mul_fact_le_pow (n k : Nat) :
    binom n k * fact k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [binom, fact]
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom, fact]
    | succ k =>
      rw [binom, Nat.add_mul]
      have h1 : binom n k * fact (k + 1) = (k + 1) * (binom n k * fact k) := by
        simp [fact]; ac_rfl
      have h2 : binom n k * fact (k + 1) ≤ (k + 1) * n ^ k := by
        rw [h1]; exact Nat.mul_le_mul_left (k + 1) (ih k)
      have h3 : binom n (k + 1) * fact (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
      -- Compare (k + 1) * n^k + n^(k+1) with (n + 1)^(k + 1)
      have hpow : ∀ m, (m + 1) * n ^ m + n ^ (m + 1) ≤ (n + 1) ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp; omega
        | succ m ihm =>
          have step : (n + 1) ^ (m + 2) = (n + 1) ^ (m + 1) * n + (n + 1) ^ (m + 1) := by
            rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
          rw [step]
          have hge1 : ((m + 1) * n ^ m + n ^ (m + 1)) * n ≤ (n + 1) ^ (m + 1) * n :=
            Nat.mul_le_mul_right n ihm
          have hge2 : n ^ (m + 1) ≤ (n + 1) ^ (m + 1) :=
            Nat.pow_le_pow_left (Nat.le_succ n) (m + 1)
          have hcomb : ((m + 1) * n ^ m + n ^ (m + 1)) * n + n ^ (m + 1) ≤
              (n + 1) ^ (m + 1) * n + (n + 1) ^ (m + 1) := Nat.add_le_add hge1 hge2
          have hlhs : (m + 2) * n ^ (m + 1) + n ^ (m + 2) =
              ((m + 1) * n ^ m + n ^ (m + 1)) * n + n ^ (m + 1) := by
            have h1' : ((m + 1) * n ^ m + n ^ (m + 1)) * n =
                (m + 1) * n ^ (m + 1) + n ^ (m + 2) := by
              rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_succ]
            rw [h1']
            have h2' : (m + 2) * n ^ (m + 1) = (m + 1) * n ^ (m + 1) + n ^ (m + 1) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            omega
          rw [hlhs]; exact hcomb
      exact Nat.le_trans (Nat.add_le_add h2 h3) (hpow k)

theorem two_pow_le_fact (j : Nat) (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ fact j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ m =>
      have h1 : 2 ^ m ≤ fact (m + 1) := ih (Nat.succ_pos m)
      show 2 ^ (m + 1) ≤ (m + 2) * fact (m + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) h1

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => natSum f n + f (n + 1)

theorem natSum_le_natSum (f g : Nat → Nat) (n : Nat) (h : ∀ j ≤ n, f j ≤ g j) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp [natSum]
    exact Nat.add_le_add (ih (fun j hj => h j (Nat.le_succ_of_le hj))) (h (n + 1) (Nat.le_refl _))

theorem natSum_mul_right (f : Nat → Nat) (c n : Nat) :
    natSum (fun j => f j * c) n = natSum f n * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natSum, ih, Nat.add_mul]

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    natSum (fun j => c * f j) n = c * natSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natSum, ih, Nat.mul_add]

theorem binomial_theorem (a b n : Nat) :
    (a + b) ^ n = natSum (fun j => binom n j * a ^ (n - j) * b ^ j) n := by
  induction n with
  | zero => simp [natSum, binom]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add]
    -- Expand sum * a + sum * b
    have hsplit : ∀ m, m ≤ n →
        natSum (fun j => binom (n + 1) j * a ^ (n + 1 - j) * b ^ j) m +
        binom n m * a ^ (n - m) * b ^ (m + 1) =
        natSum (fun j => binom n j * a ^ (n - j) * b ^ j) m * a +
        natSum (fun j => binom n j * a ^ (n - j) * b ^ j) m * b := by
      intro m hm
      induction m with
      | zero =>
        simp [natSum, binom, Nat.pow_succ]
      | succ m ihm =>
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        have hih := ihm hm'
        simp only [natSum, Nat.add_mul]
        have hexp : binom (n + 1) (m + 1) * a ^ (n + 1 - (m + 1)) * b ^ (m + 1) =
            binom n m * a ^ (n - m) * b ^ (m + 1) +
            binom n (m + 1) * a ^ (n - (m + 1)) * b ^ (m + 1) * a := by
          rw [binom, Nat.add_mul, Nat.add_mul]
          have hsub1 : n + 1 - (m + 1) = n - m := by omega
          have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
          rw [hsub1]
          congr 1
          rw [hsub2, Nat.pow_succ]
          ac_rfl
        have hterm2 : binom n (m + 1) * a ^ (n - (m + 1)) * b ^ (m + 1) * b =
            binom n (m + 1) * a ^ (n - (m + 1)) * b ^ (m + 1 + 1) := by
          rw [Nat.pow_succ b (m + 1), Nat.mul_assoc]
        rw [hexp, hterm2]
        omega
    have hfull := hsplit n (Nat.le_refl n)
    have hlast : binom (n + 1) (n + 1) = 1 := by
      clear ih hsplit hfull
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [binom]
        have hzero : binom (n + 1) (n + 2) = 0 := by
          clear ihn
          have hgt : ∀ x y, x < y → binom x y = 0 := by
            intro x
            induction x with
            | zero =>
              intro y hy
              cases y with
              | zero => omega
              | succ y => rfl
            | succ x ihx =>
              intro y hy
              cases y with
              | zero => omega
              | succ y =>
                rw [binom, ihx y (by omega), ihx (y + 1) (by omega)]
          exact hgt (n + 1) (n + 2) (by omega)
        rw [ihn, hzero]
    have hlast_n : binom n n = 1 := by
      clear ih hsplit hfull hlast
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [binom]
        have hgt : ∀ x y, x < y → binom x y = 0 := by
          intro x
          induction x with
          | zero =>
            intro y hy; cases y with | zero => omega | succ y => rfl
          | succ x ihx =>
            intro y hy; cases y with | zero => omega | succ y =>
              rw [binom, ihx y (by omega), ihx (y + 1) (by omega)]
        rw [ihn, hgt n (n + 1) (by omega)]
    show natSum (fun j => binom n j * a ^ (n - j) * b ^ j) n * a +
         natSum (fun j => binom n j * a ^ (n - j) * b ^ j) n * b =
         natSum (fun j => binom (n + 1) j * a ^ (n + 1 - j) * b ^ j) n +
         binom (n + 1) (n + 1) * a ^ (n + 1 - (n + 1)) * b ^ (n + 1)
    rw [← hfull, hlast, hlast_n]
    simp

theorem sum_two_pow (k : Nat) :
    natSum (fun j => if j = 0 then 0 else 2 ^ (k - j)) k ≤ 2 ^ k := by
  have haux : ∀ m, m ≤ k →
      natSum (fun j => if j = 0 then 0 else 2 ^ (k - j)) m + 2 ^ (k - m) = 2 ^ k := by
    intro m hm
    induction m with
    | zero => simp [natSum]
    | succ m ihm =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      have h1 := ihm hm'
      simp only [natSum, Nat.succ_ne_zero, ↓reduceIte]
      have hpow : 2 ^ (k - m) = 2 ^ (k - (m + 1)) + 2 ^ (k - (m + 1)) := by
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ]; omega
      omega
  have h := haux k (Nat.le_refl k)
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)

theorem succ_pow_le_three_mul_pow (k : Nat) (hk : 1 ≤ k) :
    (k + 1) ^ k ≤ 3 * k ^ k := by
  rw [binomial_theorem k 1 k]
  have h1 : natSum (fun j => binom k j * k ^ (k - j) * 1 ^ j) k =
      k ^ k + natSum (fun j => if j = 0 then 0 else binom k j * k ^ (k - j)) k := by
    have haux : ∀ m, natSum (fun j => binom k j * k ^ (k - j) * 1 ^ j) m =
        k ^ k + natSum (fun j => if j = 0 then 0 else binom k j * k ^ (k - j)) m := by
      intro m
      induction m with
      | zero => simp [natSum, binom]
      | succ m ihm =>
        rw [natSum, natSum, ihm]
        simp [Nat.add_assoc]
    exact haux k
  rw [h1]
  suffices htail : natSum (fun j => if j = 0 then 0 else binom k j * k ^ (k - j)) k ≤ 2 * k ^ k by
    omega
  have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← natSum_mul_right]
  have hterm : ∀ j ≤ k,
      (if j = 0 then 0 else binom k j * k ^ (k - j)) * 2 ^ (k - 1) ≤
      k ^ k * (if j = 0 then 0 else 2 ^ (k - j)) := by
    intro j hj
    cases j with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h2f : 2 ^ m ≤ fact (m + 1) := two_pow_le_fact (m + 1) (Nat.succ_pos m)
      have hbf : binom k (m + 1) * fact (m + 1) ≤ k ^ (m + 1) := binom_mul_fact_le_pow k (m + 1)
      have hb2 : binom k (m + 1) * 2 ^ m ≤ k ^ (m + 1) :=
        Nat.le_trans (Nat.mul_le_mul_left _ h2f) hbf
      have hpow2 : 2 ^ (k - 1) = 2 ^ m * 2 ^ (k - (m + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpowk : k ^ (m + 1) * k ^ (k - (m + 1)) = k ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow2]
      calc binom k (m + 1) * k ^ (k - (m + 1)) * (2 ^ m * 2 ^ (k - (m + 1)))
          = (binom k (m + 1) * 2 ^ m) * k ^ (k - (m + 1)) * 2 ^ (k - (m + 1)) := by ac_rfl
        _ ≤ k ^ (m + 1) * k ^ (k - (m + 1)) * 2 ^ (k - (m + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb2)
        _ = k ^ k * 2 ^ (k - (m + 1)) := by rw [hpowk]
  have hsum := natSum_le_natSum _ _ k hterm
  rw [natSum_mul_left] at hsum
  have hgeo := sum_two_pow k
  have hbound : k ^ k * natSum (fun j => if j = 0 then 0 else 2 ^ (k - j)) k ≤ k ^ k * 2 ^ k :=
    Nat.mul_le_mul_left _ hgeo
  have hrhs : k ^ k * 2 ^ k = 2 * k ^ k * 2 ^ (k - 1) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => rw [Nat.pow_succ, Nat.mul_comm]; simp
    rw [this]; ac_rfl
  rw [hrhs] at hbound
  exact Nat.le_trans hsum hbound

theorem pow_le_three_pow_mul_fact (k : Nat) (hk : 1 ≤ k) :
    k ^ k ≤ 3 ^ k * fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hm
      have hstep := succ_pow_le_three_mul_pow (m + 1) hm
      show (m + 2) ^ (m + 2) ≤ 3 ^ (m + 2) * fact (m + 2)
      rw [Nat.pow_succ (m + 2) (m + 1)]
      calc (m + 2) ^ (m + 1) * (m + 2)
          ≤ (3 * (m + 1) ^ (m + 1)) * (m + 2) := Nat.mul_le_mul_right _ hstep
        _ ≤ (3 * (3 ^ (m + 1) * fact (m + 1))) * (m + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hih)
        _ = 3 ^ (m + 2) * fact (m + 2) := by
            have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
            rw [Nat.pow_succ 3 (m + 1), hf]; ac_rfl

theorem two_mul_pow_le_six_pow_mul_fact (k : Nat) (hk : 1 ≤ k) :
    (2 * k) ^ k ≤ 6 ^ k * fact k := by
  rw [Nat.mul_pow]
  have h6 : 6 ^ k = 2 ^ k * 3 ^ k := by rw [← Nat.mul_pow]
  rw [h6, Nat.mul_assoc]
  exact Nat.mul_le_mul_left (2 ^ k) (pow_le_three_pow_mul_fact k hk)

/-! ## Section 2: Sawtooth Weight Function and Exact Ratio Bounds -/

def log4Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, j => if j < 4 then 0 else 1 + log4Aux fuel (j / 4)

theorem log4Aux_spec (fuel j : Nat) (hfuel : j ≤ fuel) (hj : 1 ≤ j) :
    4 ^ log4Aux fuel j ≤ j ∧ j < 4 ^ (log4Aux fuel j + 1) := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    simp only [log4Aux]
    split
    · rename_i hlt
      exact ⟨by omega, by omega⟩
    · rename_i hge
      have hj4_pos : 1 ≤ j / 4 := by omega
      have hj4_le : j / 4 ≤ fuel := by omega
      have ⟨hl, hu⟩ := ih (j / 4) hj4_le hj4_pos
      have hadd1 : 1 + log4Aux fuel (j / 4) = log4Aux fuel (j / 4) + 1 := Nat.add_comm _ _
      rw [hadd1]
      constructor
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

def log4 (j : Nat) : Nat := log4Aux j j

theorem log4_spec (j : Nat) (hj : 1 ≤ j) :
    4 ^ log4 j ≤ j ∧ j < 4 ^ (log4 j + 1) :=
  log4Aux_spec j j (Nat.le_refl j) hj

theorem log4_unique (j r : Nat) (hl : 4 ^ r ≤ j) (hu : j < 4 ^ (r + 1)) :
    log4 j = r := by
  have hj : 1 ≤ j := Nat.le_trans (Nat.pow_pos (by decide)) hl
  have ⟨hl', hu'⟩ := log4_spec j hj
  rcases Nat.lt_trichotomy (log4 j) r with hlt | heq | hgt
  · have hstep : 4 ^ (log4 j + 1) ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hlt
    omega
  · exact heq
  · have hstep : 4 ^ (r + 1) ≤ 4 ^ log4 j := Nat.pow_le_pow_right (by decide) hgt
    omega

def weight (j : Nat) : Nat :=
  let r := log4 j
  if r = 0 then 1
  else if j ≤ 2 * 4 ^ r then r ^ (2 * 4 ^ r - j)
  else 1

theorem weight_pos (j : Nat) : 1 ≤ weight j := by
  unfold weight
  dsimp only
  split
  · exact Nat.le_refl 1
  · rename_i hne
    split
    · exact Nat.pow_pos (Nat.pos_of_ne_zero hne)
    · exact Nat.le_refl 1

theorem weight_at_block_start (r : Nat) (hr : 1 ≤ r) :
    weight (4 ^ r) = r ^ (4 ^ r) := by
  have hlog : log4 (4 ^ r) = r := by
    apply log4_unique
    · exact Nat.le_refl _
    · rw [Nat.pow_succ]
      have hpos : 0 < 4 ^ r := Nat.pow_pos (by decide)
      omega
  unfold weight
  rw [hlog]
  have hne : r ≠ 0 := by omega
  have hle : 4 ^ r ≤ 2 * 4 ^ r := by omega
  simp [hne, hle]
  have hsub : 2 * 4 ^ r - 4 ^ r = 4 ^ r := by omega
  rw [hsub]

theorem weight_at_block_end (r : Nat) (hr : 1 ≤ r) :
    weight (2 * 4 ^ r) = 1 := by
  have hlog : log4 (2 * 4 ^ r) = r := by
    apply log4_unique
    · omega
    · rw [Nat.pow_succ]
      have hpos : 0 < 4 ^ r := Nat.pow_pos (by decide)
      omega
  unfold weight
  rw [hlog]
  have hne : r ≠ 0 := by omega
  simp [hne]

theorem weight_outside (r j : Nat) (hl : 2 * 4 ^ r < j) (hu : j < 4 ^ (r + 1)) :
    weight j = 1 := by
  have hlog : log4 j = r := by
    apply log4_unique
    · omega
    · exact hu
  unfold weight
  rw [hlog]
  dsimp only
  split
  · rfl
  · split
    · omega
    · rfl

theorem weight_pred_le (j : Nat) (hj : 1 ≤ j) :
    weight (j - 1) ≤ (if log4 j = 0 then 1 else log4 j) * weight j := by
  have ⟨hl, hu⟩ := log4_spec j hj
  generalize hr_eq : log4 j = r at hl hu ⊢
  by_cases hr0 : r = 0
  · have hj4 : j < 4 := by
      have : 4 ^ (r + 1) = 4 := by rw [hr0]
      omega
    have hlogp : log4 (j - 1) = 0 := by
      cases j with
      | zero => omega
      | succ m =>
        cases m with
        | zero => rfl
        | succ m' =>
          apply log4_unique
          · simp
          · simp; omega
    have hwj : weight j = 1 := by unfold weight; rw [hr_eq]; simp [hr0]
    have hwp : weight (j - 1) = 1 := by unfold weight; rw [hlogp]; simp
    simp [hr0, hwj, hwp]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    simp only [hr0, ↓reduceIte]
    by_cases hjeq : j = 4 ^ r
    · have hwp : weight (j - 1) = 1 := by
        cases r with
        | zero => omega
        | succ m =>
          cases m with
          | zero =>
            have : j - 1 = 3 := by omega
            rw [this]; decide
          | succ m' =>
            apply weight_outside (m' + 1) (j - 1)
            · have h4 : 4 ^ (m' + 2) = 4 * 4 ^ (m' + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm]
              have hpos : 1 ≤ 4 ^ (m' + 1) := Nat.pow_pos (by decide)
              omega
            · omega
      rw [hwp]
      have hwpos : 1 ≤ weight j := weight_pos j
      exact Nat.le_trans hwpos (Nat.le_mul_of_pos_left (weight j) hr1)
    · by_cases hjmid : j ≤ 2 * 4 ^ r
      · have hlogp : log4 (j - 1) = r := by
          apply log4_unique
          · omega
          · omega
        have hwj : weight j = r ^ (2 * 4 ^ r - j) := by
          unfold weight; rw [hr_eq]; simp [hr0, hjmid]
        have hwp : weight (j - 1) = r ^ (2 * 4 ^ r - (j - 1)) := by
          unfold weight; rw [hlogp]
          have hle' : j - 1 ≤ 2 * 4 ^ r := by omega
          simp [hr0, hle']
        rw [hwj, hwp]
        have hsub : 2 * 4 ^ r - (j - 1) = (2 * 4 ^ r - j) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
        exact Nat.le_refl _
      · have hwj : weight j = 1 := by
          unfold weight; rw [hr_eq]; simp [hr0, hjmid]
        have hwp : weight (j - 1) = 1 := by
          by_cases hprev : j - 1 = 2 * 4 ^ r
          · rw [hprev]; exact weight_at_block_end r hr1
          · exact weight_outside r (j - 1) (by omega) (by omega)
        rw [hwj, hwp]
        omega

theorem succ_le_four_pow (q : Nat) : q + 1 ≤ 4 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_le_pow_mul_four_pow (r s : Nat) (hs : 1 ≤ s) :
    r ^ s ≤ s ^ s * 4 ^ r := by
  let q := r / s
  have hlt : r ≤ (q + 1) * s := by
    have := Nat.lt_mul_div_succ r (Nat.pos_of_ne_zero (by omega : s ≠ 0))
    rw [Nat.mul_comm] at this
    exact Nat.le_of_lt this
  have hmul : q * s ≤ r := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le r s
  have h1 : r ^ s ≤ ((q + 1) * s) ^ s := Nat.pow_le_pow_left hlt s
  have h2 : ((q + 1) * s) ^ s = (q + 1) ^ s * s ^ s := Nat.mul_pow (q + 1) s s
  have h3 : (q + 1) ^ s ≤ (4 ^ q) ^ s := Nat.pow_le_pow_left (succ_le_four_pow q) s
  have h4 : (4 ^ q) ^ s = 4 ^ (q * s) := (Nat.pow_mul 4 q s).symm
  have h5 : 4 ^ (q * s) ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hmul
  calc r ^ s
      ≤ (q + 1) ^ s * s ^ s := by rw [← h2]; exact h1
    _ ≤ 4 ^ (q * s) * s ^ s := by rw [← h4]; exact Nat.mul_le_mul_right _ h3
    _ ≤ 4 ^ r * s ^ s := Nat.mul_le_mul_right _ h5
    _ = s ^ s * 4 ^ r := Nat.mul_comm _ _

theorem weight_ratio_pow_le (j s : Nat) (hj : 1 ≤ j) (hs : 1 ≤ s) :
    (weight (j - 1)) ^ s ≤ s ^ s * j * (weight j) ^ s := by
  have hpred := weight_pred_le j hj
  have ⟨hl, _⟩ := log4_spec j hj
  by_cases hr0 : log4 j = 0
  · simp only [hr0, ↓reduceIte, Nat.one_mul] at hpred
    have h1 : (weight (j - 1)) ^ s ≤ (weight j) ^ s := Nat.pow_le_pow_left hpred s
    have hcoeff : 1 ≤ s ^ s * j := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hcoeff)
  · simp only [hr0, ↓reduceIte] at hpred
    have h1 : (weight (j - 1)) ^ s ≤ (log4 j * weight j) ^ s := Nat.pow_le_pow_left hpred s
    rw [Nat.mul_pow] at h1
    have h2 : (log4 j) ^ s ≤ s ^ s * 4 ^ (log4 j) := pow_le_pow_mul_four_pow (log4 j) s hs
    have h3 : s ^ s * 4 ^ (log4 j) ≤ s ^ s * j := Nat.mul_le_mul_left _ hl
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_trans h2 h3))

/-! ## Section 3: Archimedean Ordered Fields and Normed Coefficient Fields -/

class ArchField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  archimedean : ∀ x : R, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

namespace ArchField

variable {R : Type} [F : ArchField R]

def ofNat (n : Nat) : R :=
  Nat.rec F.zero (fun _ acc => F.add acc F.one) n

def pow (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (pow a n) a

def div (a b : R) : R := F.mul a (F.inv b)

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel (a b c : R) (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := by rw [h]
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel (F.mul a F.zero) (F.mul a F.zero) F.zero h

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_zero : F.neg F.zero = F.zero := by
  have h := F.add_neg F.zero
  rw [F.zero_add] at h
  exact h

theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt {a b : R} (h : F.lt a b) : ¬ F.le b a :=
  (F.lt_iff_le_not_le a b).mp h |>.2

theorem lt_of_le_of_lt {a b c : R} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans a b c h1 h2.1, fun hca => h2.2 (F.le_trans c a b hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans a b c h1.1 h2, fun hca => h1.2 (F.le_trans b c a h2 hca)⟩

theorem lt_trans {a b c : R} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem ne_of_gt {a b : R} (h : F.lt b a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact (F.lt_iff_le_not_le b b).mp h |>.2 (F.le_refl b)

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem sub_nonneg {a b : R} (h : F.le a b) : F.le F.zero (F.add b (F.neg a)) := by
  have h1 := add_le_add_right (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (F.add b (F.neg a))) : F.le a b := by
  have h1 := add_le_add_right a h
  rw [F.zero_add, F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, add_zero] at h1
  exact h1

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_neg, mul_zero, F.add_neg]
  exact add_left_cancel _ _ _ h

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg
  have h1 : F.add (F.mul c b) (F.neg (F.mul c a)) = F.mul c (F.add b (F.neg a)) := by
    rw [F.left_distrib, mul_neg]
  rw [h1]
  exact F.mul_nonneg c _ hc (sub_nonneg h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : R} (h1 : F.le a b) (h2 : F.le c d)
    (hc : F.le F.zero c) (hb : F.le F.zero b) :
    F.le (F.mul a c) (F.mul b d) :=
  F.le_trans _ _ _ (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem sub_pos {a b : R} (h : F.lt a b) : F.lt F.zero (F.add b (F.neg a)) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨sub_nonneg h.1, fun hle => h.2 ?_⟩
  have h1 := add_le_add_right a hle
  rw [F.zero_add, F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, add_zero] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : F.lt F.zero (F.add b (F.neg a))) : F.lt a b := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨le_of_sub_nonneg h.1, fun hle => h.2 ?_⟩
  have h1 := add_le_add_right (F.neg a) hle
  rw [F.add_neg] at h1
  exact h1

theorem mul_lt_mul_of_pos_left {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  apply lt_of_sub_pos
  have h1 : F.add (F.mul c b) (F.neg (F.mul c a)) = F.mul c (F.add b (F.neg a)) := by
    rw [F.left_distrib, mul_neg]
  rw [h1]
  exact F.mul_pos c _ hc (sub_pos h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.le_total (F.inv a) F.zero with hle | hge
  · have h1 : F.le (F.mul a (F.inv a)) (F.mul a F.zero) :=
      mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [F.mul_inv a (ne_of_gt ha), mul_zero] at h1
    exact False.elim (not_le_of_lt F.zero_lt_one h1)
  · rw [F.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have heq : F.inv a = F.zero := F.le_antisymm _ _ hle hge
    have h1 := F.mul_inv a (ne_of_gt ha)
    rw [heq, mul_zero] at h1
    exact ne_of_gt F.zero_lt_one h1.symm

theorem div_le_div_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.lt F.zero c) :
    F.le (div a c) (div b c) :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem div_lt_div_of_pos_right {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (div a c) (div b c) :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

theorem ofNat_zero : (ofNat 0 : R) = F.zero := rfl

theorem ofNat_succ (n : Nat) : (ofNat (n + 1) : R) = F.add (ofNat n) F.one := rfl

theorem ofNat_one : (ofNat 1 : R) = F.one := F.zero_add F.one

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = F.add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, ofNat_succ, ih, ofNat_succ, F.add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = F.mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat_zero, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, F.left_distrib, mul_one]

theorem ofNat_pow (m n : Nat) : (ofNat (m ^ n) : R) = pow (ofNat m) n := by
  induction n with
  | zero => simp [pow, ofNat_one]
  | succ n ih =>
    rw [Nat.pow_succ, ofNat_mul, ih, pow]

theorem ofNat_nonneg (n : Nat) : F.le F.zero (ofNat n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    rw [ofNat_succ]
    have h1 := add_le_add ih (le_of_lt F.zero_lt_one)
    rw [F.zero_add] at h1
    exact h1

theorem ofNat_pos (n : Nat) (hn : 1 ≤ n) : F.lt F.zero (ofNat n) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [ofNat_succ]
    have h0 := ofNat_nonneg (R := R) m
    have h1 := add_le_add_right F.one h0
    rw [F.zero_add] at h1
    exact lt_of_lt_of_le F.zero_lt_one h1

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : F.le (ofNat m : R) (ofNat n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNat_add]
  have h1 := F.add_le_add_left F.zero (ofNat k : R) (ofNat m : R) (ofNat_nonneg (R := R) k)
  rw [add_zero] at h1
  exact h1

theorem pow_nonneg {a : R} (ha : F.le F.zero a) (n : Nat) : F.le F.zero (pow a n) := by
  induction n with
  | zero => exact le_of_lt F.zero_lt_one
  | succ n ih => exact F.mul_nonneg _ _ ih ha

theorem pow_pos {a : R} (ha : F.lt F.zero a) (n : Nat) : F.lt F.zero (pow a n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ n ih => exact F.mul_pos _ _ ih ha

theorem pow_one_val (n : Nat) : pow (F.one : R) n = F.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow, ih, mul_one]

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = F.mul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih => rw [Nat.add_succ, pow, ih, pow, F.mul_assoc]

theorem pow_mul (a : R) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow]

theorem mul_pow (a b : R) (n : Nat) : pow (F.mul a b) n = F.mul (pow a n) (pow b n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih =>
    rw [pow, ih, pow, pow]
    rw [F.mul_assoc, F.mul_assoc]
    congr 1
    rw [← F.mul_assoc (pow b n), F.mul_comm (pow b n) a, F.mul_assoc]

theorem pow_le_pow_left {a b : R} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (pow a n) (pow b n) := by
  induction n with
  | zero => exact F.le_refl F.one
  | succ n ih =>
    have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
    exact mul_le_mul ih hab ha (pow_nonneg hb n)

theorem pow_lt_pow_left {a b : R} (ha : F.le F.zero a) (hab : F.lt a b) (n : Nat) (hn : 1 ≤ n) :
    F.lt (pow a n) (pow b n) := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      simp only [pow, F.one_mul]
      exact hab
    | succ m ih =>
      have hb : F.lt F.zero b := lt_of_le_of_lt ha hab
      have h1 : F.le (F.mul (pow a (m + 1)) a) (F.mul (pow a (m + 1)) b) :=
        mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg ha (m + 1))
      have h2 : F.lt (F.mul (pow a (m + 1)) b) (F.mul (pow b (m + 1)) b) :=
        mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) hb
      exact lt_of_le_of_lt h1 h2

theorem le_of_pow_le_pow {a b : R} (_ha : F.le F.zero a) (hb : F.le F.zero b)
    (s : Nat) (hs : 1 ≤ s) (h : F.le (pow a s) (pow b s)) : F.le a b := by
  rcases F.le_total a b with hle | hge
  · exact hle
  · rcases Classical.em (a = b) with heq | hne
    · rw [heq]; exact F.le_refl b
    · have hlt : F.lt b a := by
        rw [F.lt_iff_le_not_le]
        exact ⟨hge, fun hab => hne (F.le_antisymm a b hab hge)⟩
      have hplt := pow_lt_pow_left hb hlt s hs
      exact False.elim (not_le_of_lt hplt h)

def rSum (f : Nat → R) : Nat → R
  | 0 => f 0
  | n + 1 => F.add (rSum f n) (f (n + 1))

theorem rSum_nonneg (f : Nat → R) (n : Nat) (h : ∀ j ≤ n, F.le F.zero (f j)) :
    F.le F.zero (rSum f n) := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [rSum]
    have h1 := add_le_add (ih (fun j hj => h j (Nat.le_succ_of_le hj))) (h (n + 1) (Nat.le_refl _))
    rw [F.zero_add] at h1
    exact h1

theorem rSum_le_rSum (f g : Nat → R) (n : Nat) (h : ∀ j ≤ n, F.le (f j) (g j)) :
    F.le (rSum f n) (rSum g n) := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [rSum]
    exact add_le_add (ih (fun j hj => h j (Nat.le_succ_of_le hj))) (h (n + 1) (Nat.le_refl _))

theorem rSum_congr (f g : Nat → R) (n : Nat) (h : ∀ j ≤ n, f j = g j) :
    rSum f n = rSum g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [rSum]
    rw [ih (fun j hj => h j (Nat.le_succ_of_le hj)), h (n + 1) (Nat.le_refl _)]

theorem rSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    rSum (fun j => F.mul c (f j)) n = F.mul c (rSum f n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rSum, ih, F.left_distrib]

theorem rSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    rSum (fun j => F.mul (f j) c) n = F.mul (rSum f n) c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rSum, ih, right_distrib]

theorem rSum_add (f g : Nat → R) (n : Nat) :
    rSum (fun j => F.add (f j) (g j)) n = F.add (rSum f n) (rSum g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rSum, ih]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc (rSum g n), F.add_comm (rSum g n) (f (n + 1)), F.add_assoc]

theorem rSum_eq_of_zero_above (f : Nat → R) (m n : Nat) (hmn : m ≤ n)
    (hz : ∀ j, m < j → f j = F.zero) :
    rSum f n = rSum f m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases hle : m ≤ n
    · simp only [rSum, ih hle, hz (n + 1) (by omega), add_zero]
    · have : m = n + 1 := by omega
      rw [this]

theorem rSum_single (f : Nat → R) (k n : Nat) (hk : k ≤ n)
    (hz : ∀ j, j ≠ k → f j = F.zero) :
    rSum f n = f k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    rw [this]; rfl
  | succ n ih =>
    by_cases hle : k ≤ n
    · simp only [rSum, ih hle, hz (n + 1) (by omega), add_zero]
    · have hkeq : k = n + 1 := by omega
      rw [hkeq]
      have hzero : rSum f n = F.zero := by
        have h0 : rSum (fun _ => F.zero) n = F.zero := by
          clear ih hz hle hkeq hk
          induction n with
          | zero => rfl
          | succ m ihm => simp [rSum, ihm, F.zero_add]
        rw [← h0]
        apply rSum_congr
        intro j hj
        exact hz j (by omega)
      simp only [rSum, hzero, F.zero_add]

theorem rSum_ge_term (f : Nat → R) (n k : Nat) (hk : k ≤ n)
    (hnn : ∀ j ≤ n, F.le F.zero (f j)) :
    F.le (f k) (rSum f n) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    rw [this]; exact F.le_refl _
  | succ n ih =>
    simp only [rSum]
    by_cases hle : k ≤ n
    · have h1 := ih hle (fun j hj => hnn j (Nat.le_succ_of_le hj))
      have h2 := add_le_add h1 (hnn (n + 1) (Nat.le_refl _))
      rw [add_zero] at h2
      exact h2
    · have hkeq : k = n + 1 := by omega
      rw [hkeq]
      have h1 := rSum_nonneg f n (fun j hj => hnn j (Nat.le_succ_of_le hj))
      have h2 := add_le_add_right (f (n + 1)) h1
      rw [F.zero_add] at h2
      exact h2

theorem rSum_eq_zero_iff (f : Nat → R) (n : Nat) (hnn : ∀ j ≤ n, F.le F.zero (f j)) :
    rSum f n = F.zero ↔ ∀ j ≤ n, f j = F.zero := by
  constructor
  · intro hsum j hj
    have hge := rSum_ge_term f n j hj hnn
    rw [hsum] at hge
    exact F.le_antisymm _ _ hge (hnn j hj)
  · intro hall
    have h0 : rSum (fun _ => F.zero) n = F.zero := by
      clear hall hnn
      induction n with
      | zero => rfl
      | succ m ihm => simp [rSum, ihm, F.zero_add]
    rw [← h0]
    exact rSum_congr f (fun _ => F.zero) n hall

/-- Key root-free power-sum inequality: if 0 ≤ f j, 0 ≤ g j, 0 ≤ C, s ≥ 1, and
    (f j)^s ≤ C * (g j)^s for all j ≤ n, then (∑ f j)^s ≤ C * (∑ g j)^s. -/
theorem rSum_pow_le (f g : Nat → R) (n s : Nat) (C : R)
    (hs : 1 ≤ s) (hC : F.le F.zero C)
    (hf : ∀ j ≤ n, F.le F.zero (f j))
    (hg : ∀ j ≤ n, F.le F.zero (g j))
    (hbound : ∀ j ≤ n, F.le (pow (f j) s) (F.mul C (pow (g j) s))) :
    F.le (pow (rSum f n) s) (F.mul C (pow (rSum g n) s)) := by
  have haux : ∀ k, k ≤ s → ∀ u v : R, F.le F.zero u → F.le F.zero v →
      F.le (pow u s) (F.mul (pow C (s - k)) (pow v s)) →
      F.le (F.mul u (pow (rSum f n) k)) (F.mul (F.mul C v) (pow (rSum g n) k)) := by
    intro k
    induction k with
    | zero =>
      intro _ u v hu hv huv
      simp only [Nat.sub_zero, pow, mul_one] at huv ⊢
      rw [← mul_pow C v s] at huv
      exact le_of_pow_le_pow hu (F.mul_nonneg C v hC hv) s hs huv
    | succ k ih =>
      intro hks u v hu hv huv
      have hk : k ≤ s := Nat.le_of_succ_le hks
      have hpf : pow (rSum f n) (k + 1) = F.mul (pow (rSum f n) k) (rSum f n) := rfl
      have hpg : pow (rSum g n) (k + 1) = F.mul (pow (rSum g n) k) (rSum g n) := rfl
      rw [hpf, ← F.mul_assoc, F.mul_comm u (pow (rSum f n) k), F.mul_assoc,
          ← rSum_mul_left u f n, ← rSum_mul_left (pow (rSum f n) k)]
      rw [hpg, ← F.mul_assoc, F.mul_comm (F.mul C v) (pow (rSum g n) k), F.mul_assoc,
          ← rSum_mul_left (F.mul C v) g n, ← rSum_mul_left (pow (rSum g n) k)]
      apply rSum_le_rSum
      intro j hj
      rw [F.mul_comm (pow (rSum f n) k) (F.mul u (f j))]
      rw [F.mul_comm (pow (rSum g n) k) (F.mul (F.mul C v) (g j))]
      rw [F.mul_assoc C v (g j)]
      apply ih hk (F.mul u (f j)) (F.mul v (g j))
      · exact F.mul_nonneg u (f j) hu (hf j hj)
      · exact F.mul_nonneg v (g j) hv (hg j hj)
      · rw [mul_pow u (f j) s, mul_pow v (g j) s]
        have hstep := mul_le_mul huv (hbound j hj) (pow_nonneg (hf j hj) s)
          (F.mul_nonneg _ _ (pow_nonneg hC (s - (k + 1))) (pow_nonneg hv s))
        have hsub : s - k = (s - (k + 1)) + 1 := by omega
        have hrhs : F.mul (F.mul (pow C (s - (k + 1))) (pow v s)) (F.mul C (pow (g j) s)) =
            F.mul (pow C (s - k)) (F.mul (pow v s) (pow (g j) s)) := by
          rw [hsub, pow]
          rw [F.mul_assoc (pow C (s - (k + 1))), F.mul_assoc (pow C (s - (k + 1)))]
          congr 1
          rw [← F.mul_assoc (pow v s) C, F.mul_comm (pow v s) C, F.mul_assoc]
        rw [← hrhs]
        exact hstep
  have hfinal := haux s (Nat.le_refl s) F.one F.one (le_of_lt F.zero_lt_one) (le_of_lt F.zero_lt_one)
    (by simp [Nat.sub_self, pow, F.one_mul, pow_one_val, F.le_refl])
  rw [F.one_mul, mul_one] at hfinal
  exact hfinal

end ArchField

class AbsField (K : Type) (R : outParam Type) [ArchField R] where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  abs : K → R
  abs_nonneg : ∀ x, ArchField.le ArchField.zero (abs x)
  abs_zero : abs zero = ArchField.zero
  abs_eq_zero : ∀ x, abs x = ArchField.zero → x = zero
  abs_one : abs one = ArchField.one
  abs_mul : ∀ x y, abs (mul x y) = ArchField.mul (abs x) (abs y)
  abs_add : ∀ x y, ArchField.le (abs (add x y)) (ArchField.add (abs x) (abs y))
  abs_ofNat : ∀ n : Nat,
    abs (Nat.rec zero (fun _ acc => add acc one) n) = ArchField.ofNat n

namespace AbsField

variable {K R : Type} [F : ArchField R] [AK : AbsField K R]

def ofNatK (n : Nat) : K :=
  Nat.rec AK.zero (fun _ acc => AK.add acc AK.one) n

theorem add_zero (a : K) : AK.add a AK.zero = a := by
  rw [AK.add_comm, AK.zero_add]

theorem mul_one (a : K) : AK.mul a AK.one = a := by
  rw [AK.mul_comm, AK.one_mul]

theorem mul_zero (a : K) : AK.mul a AK.zero = AK.zero := by
  apply AK.abs_eq_zero
  rw [AK.abs_mul, AK.abs_zero, ArchField.mul_zero]

theorem zero_mul (a : K) : AK.mul AK.zero a = AK.zero := by
  rw [AK.mul_comm, mul_zero]

theorem ofNatK_zero : (ofNatK 0 : K) = AK.zero := rfl
theorem ofNatK_succ (n : Nat) : (ofNatK (n + 1) : K) = AK.add (ofNatK n) AK.one := rfl
theorem ofNatK_one : (ofNatK 1 : K) = AK.one := AK.zero_add AK.one

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = AK.add (ofNatK m) (ofNatK n) := by
  induction n with
  | zero => simp [ofNatK_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, ofNatK_succ, ih, ofNatK_succ, AK.add_assoc]

theorem ofNatK_mul (m n : Nat) : (ofNatK (m * n) : K) = AK.mul (ofNatK m) (ofNatK n) := by
  induction n with
  | zero => simp [ofNatK_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, ofNatK_add, ih, ofNatK_succ, AK.left_distrib, mul_one]

theorem abs_ofNatK (n : Nat) : AK.abs (ofNatK n : K) = ArchField.ofNat n :=
  AK.abs_ofNat n

end AbsField

/-! ## Section 4: Polynomials P(K), Derivatives, Sawtooth Norm, and Main Counterexample -/

section Polynomials

variable {K R : Type} [F : ArchField R] [AK : AbsField K R]

/-- The linear space P(K) of univariate polynomials over K. -/
abbrev Poly (K : Type) {R : Type} [ArchField R] [AK : AbsField K R] :=
  { c : Nat → K // ∃ N : Nat, ∀ j, N < j → c j = AK.zero }

def polyZero : Poly (K := K) (R := R) :=
  ⟨fun _ => AK.zero, ⟨0, fun _ _ => rfl⟩⟩

def polyAdd (P Q : Poly (K := K) (R := R)) : Poly (K := K) (R := R) :=
  ⟨fun j => AK.add (P.val j) (Q.val j), by
    obtain ⟨N1, h1⟩ := P.property
    obtain ⟨N2, h2⟩ := Q.property
    refine ⟨max N1 N2, fun j hj => ?_⟩
    dsimp only
    rw [h1 j (by omega), h2 j (by omega), AK.zero_add]⟩

def polySmul (c : K) (P : Poly (K := K) (R := R)) : Poly (K := K) (R := R) :=
  ⟨fun j => AK.mul c (P.val j), by
    obtain ⟨N, h⟩ := P.property
    refine ⟨N, fun j hj => ?_⟩
    dsimp only
    rw [h j hj, AbsField.mul_zero]⟩

def monomial (n : Nat) : Poly (K := K) (R := R) :=
  ⟨fun j => if j = n then AK.one else AK.zero, ⟨n, fun j hj => by
    have hne : j ≠ n := by omega
    simp [hne]⟩⟩

/-- P ∈ P_n(K): polynomial of degree at most n. -/
def DegLe (P : Poly (K := K) (R := R)) (n : Nat) : Prop :=
  ∀ j, n < j → P.val j = AK.zero

/-- P ∈ M_n(K): monic polynomial of degree n. -/
def IsMonic (P : Poly (K := K) (R := R)) (n : Nat) : Prop :=
  P.val n = AK.one ∧ DegLe P n

/-- Formal first derivative P'. -/
def deriv (P : Poly (K := K) (R := R)) : Poly (K := K) (R := R) :=
  ⟨fun j => AK.mul (AbsField.ofNatK (j + 1)) (P.val (j + 1)), by
    obtain ⟨N, h⟩ := P.property
    refine ⟨N, fun j hj => ?_⟩
    dsimp only
    rw [h (j + 1) (by omega), AbsField.mul_zero]⟩

/-- Formal k-th derivative P^(k). -/
def iterDeriv : Nat → Poly (K := K) (R := R) → Poly (K := K) (R := R)
  | 0, P => P
  | k + 1, P => deriv (iterDeriv k P)

theorem deriv_degLe {P : Poly (K := K) (R := R)} {n : Nat} (h : DegLe P n) :
    DegLe (deriv P) n := by
  intro j hj
  show AK.mul (AbsField.ofNatK (j + 1)) (P.val (j + 1)) = AK.zero
  rw [h (j + 1) (by omega), AbsField.mul_zero]

theorem iterDeriv_degLe (k : Nat) {P : Poly (K := K) (R := R)} {n : Nat} (h : DegLe P n) :
    DegLe (iterDeriv k P) n := by
  induction k with
  | zero => exact h
  | succ k ih => exact deriv_degLe ih

theorem iterDeriv_coeff (k : Nat) (P : Poly (K := K) (R := R)) (j : Nat) :
    (iterDeriv k P).val j =
      AK.mul (AbsField.ofNatK (fallingFact (j + k) k)) (P.val (j + k)) := by
  induction k generalizing j with
  | zero =>
    simp [iterDeriv, fallingFact, AbsField.ofNatK_one, AK.one_mul]
  | succ k ih =>
    show AK.mul (AbsField.ofNatK (j + 1)) ((iterDeriv k P).val (j + 1)) = _
    rw [ih (j + 1), ← AK.mul_assoc, ← AbsField.ofNatK_mul]
    have hidx : j + 1 + k = j + (k + 1) := by omega
    rw [hidx]
    congr 1
    have hff : (j + 1) * fallingFact (j + (k + 1)) k = fallingFact (j + (k + 1)) (k + 1) := by
      clear ih hidx
      -- Prove by induction on k: (j + 1) * fallingFact (j + 1 + k) k = fallingFact (j + 1 + k) (k + 1)
      have hcomm : ∀ a m, fallingFact (a + m) m * a = fallingFact (a + m) (m + 1) := by
        intro a m
        induction m generalizing a with
        | zero => simp [fallingFact]
        | succ m ihm =>
          rw [fallingFact, fallingFact]
          have h1 : a + (m + 1) - 1 = a + m := by omega
          rw [h1, Nat.mul_assoc, ihm a]
      have h2 := hcomm (j + 1) k
      have h3 : j + 1 + k = j + (k + 1) := by omega
      rw [h3] at h2
      rw [Nat.mul_comm, h2]
    rw [hff]

/-- The sawtooth weighted l1 norm q(P) = ∑_j w_j |a_j| on P(K). -/
noncomputable def sawtoothNorm (P : Poly (K := K) (R := R)) : R :=
  ArchField.rSum (fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j)))
    (Classical.choose P.property)

theorem sawtoothNorm_eq_rSum {P : Poly (K := K) (R := R)} {N : Nat} (hN : DegLe P N) :
    sawtoothNorm P =
      ArchField.rSum (fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j))) N := by
  unfold sawtoothNorm
  let M := Classical.choose P.property
  have hM : ∀ j, M < j → P.val j = AK.zero := Classical.choose_spec P.property
  let f : Nat → R := fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j))
  have hfM : ∀ j, M < j → f j = F.zero := fun j hj => by
    simp [f, hM j hj, AK.abs_zero, ArchField.mul_zero]
  have hfN : ∀ j, N < j → f j = F.zero := fun j hj => by
    simp [f, hN j hj, AK.abs_zero, ArchField.mul_zero]
  have h1 := ArchField.rSum_eq_of_zero_above f M (max M N) (Nat.le_max_left M N) hfM
  have h2 := ArchField.rSum_eq_of_zero_above f N (max M N) (Nat.le_max_right M N) hfN
  exact h1.symm.trans h2

/-! ### Theorem 1: sawtoothNorm is a norm on P(K) -/

theorem sawtoothNorm_nonneg (P : Poly (K := K) (R := R)) :
    F.le F.zero (sawtoothNorm P) := by
  unfold sawtoothNorm
  apply ArchField.rSum_nonneg
  intro j _
  exact F.mul_nonneg _ _ (ArchField.ofNat_nonneg (weight j)) (AK.abs_nonneg (P.val j))

theorem sawtoothNorm_eq_zero_iff (P : Poly (K := K) (R := R)) :
    sawtoothNorm P = F.zero ↔ P = polyZero := by
  obtain ⟨N, hN⟩ := P.property
  rw [sawtoothNorm_eq_rSum hN]
  have hnn : ∀ j ≤ N, F.le F.zero (F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j))) :=
    fun j _ => F.mul_nonneg _ _ (ArchField.ofNat_nonneg (weight j)) (AK.abs_nonneg (P.val j))
  rw [ArchField.rSum_eq_zero_iff _ N hnn]
  constructor
  · intro hall
    apply Subtype.ext
    funext j
    by_cases hj : j ≤ N
    · have hterm := hall j hj
      have hwpos : F.lt F.zero (ArchField.ofNat (weight j)) :=
        ArchField.ofNat_pos (weight j) (weight_pos j)
      have habs : AK.abs (P.val j) = F.zero := by
        have h1 : F.mul (F.inv (ArchField.ofNat (weight j)))
            (F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j))) = F.zero := by
          rw [hterm, ArchField.mul_zero]
        rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ (ArchField.ne_of_gt hwpos), F.one_mul] at h1
        exact h1
      exact AK.abs_eq_zero (P.val j) habs
    · exact hN j (by omega)
  · intro hzero j _
    rw [hzero]
    show F.mul (ArchField.ofNat (weight j)) (AK.abs AK.zero) = F.zero
    rw [AK.abs_zero, ArchField.mul_zero]

theorem sawtoothNorm_smul (c : K) (P : Poly (K := K) (R := R)) :
    sawtoothNorm (polySmul c P) = F.mul (AK.abs c) (sawtoothNorm P) := by
  obtain ⟨N, hN⟩ := P.property
  have hcN : DegLe (polySmul c P) N := fun j hj => by
    show AK.mul c (P.val j) = AK.zero
    rw [hN j hj, AbsField.mul_zero]
  rw [sawtoothNorm_eq_rSum hcN, sawtoothNorm_eq_rSum hN, ← ArchField.rSum_mul_left]
  apply ArchField.rSum_congr
  intro j _
  show F.mul (ArchField.ofNat (weight j)) (AK.abs (AK.mul c (P.val j))) =
       F.mul (AK.abs c) (F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j)))
  rw [AK.abs_mul, ← F.mul_assoc, F.mul_comm (ArchField.ofNat (weight j)) (AK.abs c), F.mul_assoc]

theorem sawtoothNorm_add (P Q : Poly (K := K) (R := R)) :
    F.le (sawtoothNorm (polyAdd P Q)) (F.add (sawtoothNorm P) (sawtoothNorm Q)) := by
  obtain ⟨N1, h1⟩ := P.property
  obtain ⟨N2, h2⟩ := Q.property
  let N := max N1 N2
  have hP : DegLe P N := fun j hj => h1 j (by omega)
  have hQ : DegLe Q N := fun j hj => h2 j (by omega)
  have hPQ : DegLe (polyAdd P Q) N := fun j hj => by
    show AK.add (P.val j) (Q.val j) = AK.zero
    rw [hP j hj, hQ j hj, AK.zero_add]
  rw [sawtoothNorm_eq_rSum hPQ, sawtoothNorm_eq_rSum hP, sawtoothNorm_eq_rSum hQ, ← ArchField.rSum_add]
  apply ArchField.rSum_le_rSum
  intro j _
  rw [← F.left_distrib]
  exact ArchField.mul_le_mul_of_nonneg_left (AK.abs_add (P.val j) (Q.val j))
    (ArchField.ofNat_nonneg (weight j))

theorem sawtoothNorm_monomial (n : Nat) :
    sawtoothNorm (monomial (K := K) (R := R) n) = ArchField.ofNat (weight n) := by
  have hdeg : DegLe (monomial (K := K) (R := R) n) n := fun j hj => by
    show (if j = n then AK.one else AK.zero) = AK.zero
    have hne : j ≠ n := by omega
    simp [hne]
  rw [sawtoothNorm_eq_rSum hdeg]
  have hsingle := ArchField.rSum_single
    (fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs ((monomial (K := K) (R := R) n).val j)))
    n n (Nat.le_refl n)
    (fun j hj => by
      show F.mul (ArchField.ofNat (weight j)) (AK.abs (if j = n then AK.one else AK.zero)) = F.zero
      simp [hj, AK.abs_zero, ArchField.mul_zero])
  rw [hsingle]
  show F.mul (ArchField.ofNat (weight n)) (AK.abs (if n = n then AK.one else AK.zero)) = _
  simp [AK.abs_one, ArchField.mul_one]

/-! ### Theorem 2: Chebyshev constant t(q) = 1 > 0 -/

theorem chebyshev_lower_bound (n : Nat) (P : Poly (K := K) (R := R)) (hm : IsMonic P n) :
    F.le (ArchField.ofNat (weight n)) (sawtoothNorm P) := by
  rw [sawtoothNorm_eq_rSum hm.2]
  have hge := ArchField.rSum_ge_term
    (fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j)))
    n n (Nat.le_refl n)
    (fun j _ => F.mul_nonneg _ _ (ArchField.ofNat_nonneg (weight j)) (AK.abs_nonneg (P.val j)))
  rw [hm.1, AK.abs_one, ArchField.mul_one] at hge
  exact hge

theorem chebyshev_constant_ge_one (n : Nat) (P : Poly (K := K) (R := R)) (hm : IsMonic P n) :
    F.le (ArchField.pow F.one n) (sawtoothNorm P) := by
  rw [ArchField.pow_one_val]
  have h1 : F.le F.one (ArchField.ofNat (weight n)) := by
    rw [← ArchField.ofNat_one]
    exact ArchField.ofNat_le_ofNat (weight_pos n)
  exact F.le_trans _ _ _ h1 (chebyshev_lower_bound n P hm)

theorem chebyshev_constant_attained_one (r : Nat) (hr : 1 ≤ r) :
    IsMonic (monomial (K := K) (R := R) (2 * 4 ^ r)) (2 * 4 ^ r) ∧
    sawtoothNorm (monomial (K := K) (R := R) (2 * 4 ^ r)) = F.one := by
  constructor
  · constructor
    · show (if 2 * 4 ^ r = 2 * 4 ^ r then AK.one else AK.zero) = AK.one
      simp
    · intro j hj
      show (if j = 2 * 4 ^ r then AK.one else AK.zero) = AK.zero
      have hne : j ≠ 2 * 4 ^ r := by omega
      simp [hne]
  · rw [sawtoothNorm_monomial, weight_at_block_end r hr, ArchField.ofNat_one]

/-! ### Theorem 3: A.Markov's property for every exponent 1 + 1/s (so m(q) ≤ 1 and m_k(q) ≤ k) -/

theorem a_markov_all_exponents_gt_one (s n : Nat) (hs : 1 ≤ s) (_hn : 1 ≤ n)
    (P : Poly (K := K) (R := R)) (hdeg : DegLe P n) :
    F.le (ArchField.pow (sawtoothNorm (deriv P)) s)
      (F.mul (F.mul (ArchField.pow (ArchField.ofNat s) s)
        (ArchField.pow (ArchField.ofNat n) (s + 1)))
        (ArchField.pow (sawtoothNorm P) s)) := by
  have hd : DegLe (deriv P) n := deriv_degLe hdeg
  rw [sawtoothNorm_eq_rSum hd, sawtoothNorm_eq_rSum hdeg]
  -- Reindex sum for deriv P: term j uses P.val (j + 1), which vanishes at j = n
  let f : Nat → R := fun j =>
    if j = 0 then F.zero
    else F.mul (ArchField.ofNat (weight (j - 1)))
      (F.mul (ArchField.ofNat j) (AK.abs (P.val j)))
  let g : Nat → R := fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs (P.val j))
  have hshift : ArchField.rSum
      (fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs ((deriv P).val j))) n =
      ArchField.rSum f n := by
    have haux : ∀ m, m ≤ n →
        ArchField.rSum (fun j => F.mul (ArchField.ofNat (weight j)) (AK.abs ((deriv P).val j))) m =
        F.add (ArchField.rSum f m)
          (F.mul (ArchField.ofNat (weight m)) (F.mul (ArchField.ofNat (m + 1)) (AK.abs (P.val (m + 1))))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [ArchField.rSum, f, ↓reduceIte, F.zero_add]
        show F.mul (ArchField.ofNat (weight 0)) (AK.abs (AK.mul (AbsField.ofNatK 1) (P.val 1))) = _
        rw [AK.abs_mul, AbsField.abs_ofNatK]
      | succ m ih =>
        intro hm
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        simp only [ArchField.rSum]
        rw [ih hm']
        have hfm : f (m + 1) =
            F.mul (ArchField.ofNat (weight m)) (F.mul (ArchField.ofNat (m + 1)) (AK.abs (P.val (m + 1)))) := by
          simp [f]
        rw [← hfm]
        congr 1
        show F.mul (ArchField.ofNat (weight (m + 1))) (AK.abs (AK.mul (AbsField.ofNatK (m + 2)) (P.val (m + 2)))) = _
        rw [AK.abs_mul, AbsField.abs_ofNatK]
    have hfull := haux n (Nat.le_refl n)
    rw [hdeg (n + 1) (by omega), AK.abs_zero, ArchField.mul_zero, ArchField.mul_zero, ArchField.add_zero] at hfull
    exact hfull
  rw [hshift]
  let C : R := F.mul (ArchField.pow (ArchField.ofNat s) s) (ArchField.pow (ArchField.ofNat n) (s + 1))
  have hC : F.le F.zero C :=
    F.mul_nonneg _ _ (ArchField.pow_nonneg (ArchField.ofNat_nonneg s) s)
      (ArchField.pow_nonneg (ArchField.ofNat_nonneg n) (s + 1))
  apply ArchField.rSum_pow_le f g n s C hs hC
  · intro j _
    by_cases hj : j = 0
    · simp [f, hj, F.le_refl]
    · simp only [f, hj, ↓reduceIte]
      exact F.mul_nonneg _ _ (ArchField.ofNat_nonneg _)
        (F.mul_nonneg _ _ (ArchField.ofNat_nonneg _) (AK.abs_nonneg _))
  · intro j _
    exact F.mul_nonneg _ _ (ArchField.ofNat_nonneg _) (AK.abs_nonneg _)
  · intro j hj
    by_cases hj0 : j = 0
    · simp only [f, hj0, ↓reduceIte]
      have h0 : ArchField.pow (F.zero : R) s = F.zero := by
        cases s with
        | zero => omega
        | succ m => rw [ArchField.pow, ArchField.mul_zero]
      rw [h0]
      exact F.mul_nonneg _ _ hC (ArchField.pow_nonneg
        (F.mul_nonneg _ _ (ArchField.ofNat_nonneg _) (AK.abs_nonneg _)) s)
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      simp only [f, g, hj0, ↓reduceIte]
      rw [ArchField.mul_pow, ArchField.mul_pow, ArchField.mul_pow]
      -- Need: (w_{j-1}^s * (j^s * |a_j|^s)) ≤ (s^s * n^(s+1)) * (w_j^s * |a_j|^s)
      have hnat : (weight (j - 1)) ^ s * j ^ s ≤ (s ^ s * n ^ (s + 1)) * (weight j) ^ s := by
        have hr := weight_ratio_pow_le j s hj1 hs
        have h1 : (weight (j - 1)) ^ s * j ^ s ≤ (s ^ s * j * (weight j) ^ s) * j ^ s :=
          Nat.mul_le_mul_right (j ^ s) hr
        have hjpow : j * j ^ s ≤ n ^ (s + 1) := by
          have : j * j ^ s = j ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this]
          exact Nat.pow_le_pow_left hj (s + 1)
        calc (weight (j - 1)) ^ s * j ^ s
            ≤ (s ^ s * j * (weight j) ^ s) * j ^ s := h1
          _ = (s ^ s * (j * j ^ s)) * (weight j) ^ s := by ac_rfl
          _ ≤ (s ^ s * n ^ (s + 1)) * (weight j) ^ s :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjpow)
      have hR := ArchField.ofNat_le_ofNat (R := R) hnat
      rw [ArchField.ofNat_mul, ArchField.ofNat_pow, ArchField.ofNat_pow,
          ArchField.ofNat_mul, ArchField.ofNat_mul,
          ArchField.ofNat_pow, ArchField.ofNat_pow, ArchField.ofNat_pow] at hR
      have hmul := ArchField.mul_le_mul_of_nonneg_right hR
        (ArchField.pow_nonneg (AK.abs_nonneg (P.val j)) s)
      rw [← F.mul_assoc (ArchField.pow (ArchField.ofNat (weight (j - 1))) s)]
      rw [← F.mul_assoc C]
      exact hmul

/-- Problem 5.1: A.Markov's property holds explicitly with M = 1, m = 2. -/
theorem a_markov_property (n : Nat) (hn : 1 ≤ n)
    (P : Poly (K := K) (R := R)) (hdeg : DegLe P n) :
    F.le (sawtoothNorm (deriv P))
      (F.mul (ArchField.pow (ArchField.ofNat n) 2) (sawtoothNorm P)) := by
  have h := a_markov_all_exponents_gt_one (K := K) (R := R) 1 n (Nat.le_refl 1) hn P hdeg
  have h1 : ArchField.pow (sawtoothNorm (deriv P)) 1 = sawtoothNorm (deriv P) := F.one_mul _
  have h2 : ArchField.pow (sawtoothNorm P) 1 = sawtoothNorm P := F.one_mul _
  have h3 : ArchField.pow (ArchField.ofNat 1 : R) 1 = F.one := by
    rw [ArchField.ofNat_one, ArchField.pow_one_val]
  rw [h1, h2, h3, F.one_mul] at h
  exact h

/-- Iterated A.Markov inequality: for every k ≥ 1 and s ≥ 1, m_k(q) ≤ k (1 + 1/s). -/
theorem iterDeriv_all_exponents_gt_k (k s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n)
    (P : Poly (K := K) (R := R)) (hdeg : DegLe P n) :
    F.le (ArchField.pow (sawtoothNorm (iterDeriv k P)) s)
      (F.mul (F.mul (ArchField.pow (ArchField.ofNat s) (k * s))
        (ArchField.pow (ArchField.ofNat n) (k * (s + 1))))
        (ArchField.pow (sawtoothNorm P) s)) := by
  induction k with
  | zero =>
    simp only [iterDeriv, Nat.zero_mul, ArchField.pow, F.one_mul]
    exact F.le_refl _
  | succ k ih =>
    have hdk : DegLe (iterDeriv k P) n := iterDeriv_degLe k hdeg
    have hstep := a_markov_all_exponents_gt_one (K := K) (R := R) s n hs hn (iterDeriv k P) hdk
    have hCnn : F.le F.zero (F.mul (ArchField.pow (ArchField.ofNat s) s)
        (ArchField.pow (ArchField.ofNat n) (s + 1))) :=
      F.mul_nonneg _ _ (ArchField.pow_nonneg (ArchField.ofNat_nonneg s) s)
        (ArchField.pow_nonneg (ArchField.ofNat_nonneg n) (s + 1))
    have hcomb := F.le_trans _ _ _ hstep (ArchField.mul_le_mul_of_nonneg_left ih hCnn)
    have hpow_s : (k + 1) * s = s + k * s := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hpow_n : (k + 1) * (s + 1) = (s + 1) + k * (s + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have heq : F.mul (F.mul (ArchField.pow (ArchField.ofNat s) s)
          (ArchField.pow (ArchField.ofNat n) (s + 1)))
        (F.mul (F.mul (ArchField.pow (ArchField.ofNat s) (k * s))
          (ArchField.pow (ArchField.ofNat n) (k * (s + 1))))
          (ArchField.pow (sawtoothNorm P) s)) =
        F.mul (F.mul (ArchField.pow (ArchField.ofNat s) ((k + 1) * s))
          (ArchField.pow (ArchField.ofNat n) ((k + 1) * (s + 1))))
          (ArchField.pow (sawtoothNorm P) s) := by
      rw [hpow_s, hpow_n,
          ArchField.pow_add (ArchField.ofNat s : R) s (k * s),
          ArchField.pow_add (ArchField.ofNat n : R) (s + 1) (k * (s + 1))]
      let A := ArchField.pow (ArchField.ofNat s : R) s
      let B := ArchField.pow (ArchField.ofNat n : R) (s + 1)
      let C := ArchField.pow (ArchField.ofNat s : R) (k * s)
      let D := ArchField.pow (ArchField.ofNat n : R) (k * (s + 1))
      let E := ArchField.pow (sawtoothNorm P) s
      change F.mul (F.mul A B) (F.mul (F.mul C D) E) = F.mul (F.mul (F.mul A C) (F.mul B D)) E
      rw [← F.mul_assoc (F.mul A B) (F.mul C D) E]
      congr 1
      rw [F.mul_assoc A B (F.mul C D), ← F.mul_assoc B C D, F.mul_comm B C,
          F.mul_assoc C B D, ← F.mul_assoc A C (F.mul B D)]
    rw [← heq]
    exact hcomb

/-! ### Theorem 4: Lower bound m_k(q) ≥ k for every k ≥ 1 (so m(q) = 1 and m*(q) = 1) -/

theorem sawtoothNorm_iterDeriv_monomial (n k : Nat) (hk : k ≤ n) :
    sawtoothNorm (iterDeriv k (monomial (K := K) (R := R) n)) =
      F.mul (ArchField.ofNat (weight (n - k))) (ArchField.ofNat (fallingFact n k)) := by
  have hdeg : DegLe (iterDeriv k (monomial (K := K) (R := R) n)) n :=
    iterDeriv_degLe k (fun j hj => by
      show (if j = n then AK.one else AK.zero) = AK.zero
      have hne : j ≠ n := by omega
      simp [hne])
  rw [sawtoothNorm_eq_rSum hdeg]
  have hsingle := ArchField.rSum_single
    (fun j => F.mul (ArchField.ofNat (weight j))
      (AK.abs ((iterDeriv k (monomial (K := K) (R := R) n)).val j)))
    (n - k) n (Nat.sub_le n k)
    (fun j hj => by
      rw [iterDeriv_coeff]
      have hne : j + k ≠ n := by omega
      show F.mul (ArchField.ofNat (weight j))
        (AK.abs (AK.mul (AbsField.ofNatK (fallingFact (j + k) k))
          (if j + k = n then AK.one else AK.zero))) = F.zero
      simp [hne, AbsField.mul_zero, AK.abs_zero, ArchField.mul_zero])
  rw [hsingle, iterDeriv_coeff]
  have hnk : n - k + k = n := Nat.sub_add_cancel hk
  rw [hnk]
  show F.mul (ArchField.ofNat (weight (n - k)))
    (AK.abs (AK.mul (AbsField.ofNatK (fallingFact n k))
      (if n = n then AK.one else AK.zero))) = _
  simp [AbsField.mul_one, AbsField.abs_ofNatK]

theorem markov_exponent_lower_bound (k s p : Nat) (hk : 1 ≤ k) (_hs : 1 ≤ s) (hp : p < k * s)
    (C : R) (_hC : F.lt F.zero C) :
    ∃ n : Nat, 1 ≤ n ∧ ∃ P : Poly (K := K) (R := R), DegLe P n ∧
      F.lt (F.mul (F.mul (ArchField.pow C s) (ArchField.pow (ArchField.ofNat n) p))
        (ArchField.pow (sawtoothNorm P) s))
        (ArchField.pow (sawtoothNorm (iterDeriv k P)) s) := by
  -- Choose r large enough that 4^r > 2k + 2 and 4^r - 1 > (2^k * C)^s
  obtain ⟨B, hB⟩ := F.archimedean (ArchField.pow (F.mul (ArchField.ofNat (2 ^ k)) C) s)
  let r := max (2 * k + 3) (B + 2)
  have hr1 : 1 ≤ r := by omega
  have h4r_ge : r + 1 ≤ 4 ^ r := succ_le_four_pow r
  -- Also 4^(r-1) >= r
  have h4rm1_ge : r ≤ 4 ^ (r - 1) := by
    have := succ_le_four_pow (r - 1)
    omega
  let n := 4 ^ r - 1
  have hn_pos : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by omega
  have h2k_le_n : 2 * k ≤ n := by omega
  have h4eq : 4 ^ r = 4 * 4 ^ (r - 1) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv => lhs; rw [hr_eq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hwn : weight n = 1 := by
    apply weight_outside (r - 1) n
    · omega
    · have : r - 1 + 1 = r := by omega
      rw [this]; omega
  have hwnk : weight (n - k) = 1 := by
    apply weight_outside (r - 1) (n - k)
    · omega
    · have : r - 1 + 1 = r := by omega
      rw [this]; omega
  refine ⟨n, hn_pos, monomial n, ?_, ?_⟩
  · intro j hj
    show (if j = n then AK.one else AK.zero) = AK.zero
    have hne : j ≠ n := by omega
    simp [hne]
  · rw [sawtoothNorm_monomial, hwn, ArchField.ofNat_one, ArchField.pow_one_val, ArchField.mul_one]
    rw [sawtoothNorm_iterDeriv_monomial n k hk_le_n, hwnk, ArchField.ofNat_one, F.one_mul]
    -- Show 2^k * fallingFact n k >= n^k
    have hff_nat : n ^ k ≤ 2 ^ k * fallingFact n k := by
      have h1 : n ≤ 2 * (n - k) := by omega
      have h2 : n ^ k ≤ (2 * (n - k)) ^ k := Nat.pow_le_pow_left h1 k
      rw [Nat.mul_pow] at h2
      exact Nat.le_trans h2 (Nat.mul_le_mul_left (2 ^ k) (fallingFact_ge_pow n k hk_le_n))
    have hff_R : F.le (ArchField.pow (ArchField.ofNat n : R) k)
        (F.mul (ArchField.ofNat (2 ^ k)) (ArchField.ofNat (fallingFact n k))) := by
      have h := ArchField.ofNat_le_ofNat (R := R) hff_nat
      rw [ArchField.ofNat_pow, ArchField.ofNat_mul] at h
      exact h
    -- Raise to s-th power
    have hpow_R := ArchField.pow_le_pow_left
      (ArchField.pow_nonneg (ArchField.ofNat_nonneg n) k) hff_R s
    rw [← ArchField.pow_mul, ArchField.mul_pow] at hpow_R
    -- Multiply desired strict inequality by (2^k)^s > 0
    have h2ks_pos : F.lt F.zero (ArchField.pow (ArchField.ofNat (2 ^ k) : R) s) :=
      ArchField.pow_pos (ArchField.ofNat_pos (2 ^ k) (Nat.pow_pos (by decide))) s
    -- Show (2^k)^s * (C^s * n^p) < n^(k*s)
    have hB_lt_n : F.lt (ArchField.pow (F.mul (ArchField.ofNat (2 ^ k)) C) s) (ArchField.ofNat n) := by
      have hBn : B ≤ n := by omega
      exact ArchField.lt_of_lt_of_le hB (ArchField.ofNat_le_ofNat hBn)
    have hnp_pos : F.lt F.zero (ArchField.pow (ArchField.ofNat n : R) p) :=
      ArchField.pow_pos (ArchField.ofNat_pos n hn_pos) p
    have hlt1 : F.lt
        (F.mul (ArchField.pow (F.mul (ArchField.ofNat (2 ^ k)) C) s)
          (ArchField.pow (ArchField.ofNat n) p))
        (F.mul (ArchField.ofNat n) (ArchField.pow (ArchField.ofNat n) p)) :=
      ArchField.mul_lt_mul_of_pos_right hB_lt_n hnp_pos
    have hn_ge_one : F.le F.one (ArchField.ofNat n : R) := by
      rw [← ArchField.ofNat_one]; exact ArchField.ofNat_le_ofNat hn_pos
    have hpow_mono : F.le (F.mul (ArchField.ofNat n) (ArchField.pow (ArchField.ofNat n) p))
        (ArchField.pow (ArchField.ofNat n : R) (k * s)) := by
      have hexp : F.mul (ArchField.ofNat n) (ArchField.pow (ArchField.ofNat n) p) =
          ArchField.pow (ArchField.ofNat n : R) (p + 1) := by
        rw [ArchField.pow, F.mul_comm]
      rw [hexp]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hp)
      have hd' : k * s = (p + 1) + d := hd
      rw [hd', ArchField.pow_add (ArchField.ofNat n : R) (p + 1) d]
      have hd1 : F.le F.one (ArchField.pow (ArchField.ofNat n : R) d) := by
        rw [← ArchField.pow_one_val d]
        exact ArchField.pow_le_pow_left (ArchField.le_of_lt F.zero_lt_one) hn_ge_one d
      have hmul := ArchField.mul_le_mul_of_nonneg_left hd1
        (ArchField.pow_nonneg (ArchField.ofNat_nonneg n) (p + 1))
      rw [ArchField.mul_one] at hmul
      exact hmul
    have hlt2 := ArchField.lt_of_lt_of_le hlt1 (F.le_trans _ _ _ hpow_mono hpow_R)
    rw [ArchField.mul_pow, F.mul_assoc] at hlt2
    -- Cancel (2^k)^s > 0 on the left
    have hinv := ArchField.mul_lt_mul_of_pos_left hlt2 (ArchField.inv_pos h2ks_pos)
    rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ (ArchField.ne_of_gt h2ks_pos), F.one_mul] at hinv
    rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ (ArchField.ne_of_gt h2ks_pos), F.one_mul] at hinv
    exact hinv

/-! ### Theorem 5: Failure of V.Markov's property (resolving Problem 5.1 and Problem 5.2) -/

theorem not_v_markov_property (M1 : R) (hM1 : F.lt F.zero M1) (d : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧
      ∃ P : Poly (K := K) (R := R), DegLe P n ∧
        F.lt (F.mul (F.mul (ArchField.pow M1 k)
            (ArchField.pow (ArchField.div (ArchField.pow (ArchField.ofNat n) k)
              (ArchField.ofNat (fact k))) d))
          (sawtoothNorm P))
          (ArchField.div (sawtoothNorm (iterDeriv k P)) (ArchField.ofNat (fact k))) := by
  obtain ⟨r0, hr0⟩ := F.archimedean (F.mul M1 (ArchField.pow (ArchField.ofNat 6) d))
  let r := max 1 r0
  have hr1 : 1 ≤ r := Nat.le_max_left 1 r0
  have hr_gt : F.lt (F.mul M1 (ArchField.pow (ArchField.ofNat 6) d)) (ArchField.ofNat r) :=
    ArchField.lt_of_lt_of_le hr0 (ArchField.ofNat_le_ofNat (Nat.le_max_right 1 r0))
  let k := 4 ^ r
  let n := 2 * k
  have hk_pos : 1 ≤ k := Nat.pow_pos (by decide)
  have hn_pos : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by omega
  refine ⟨n, hn_pos, k, hk_pos, hk_le_n, monomial n, ?_, ?_⟩
  · intro j hj
    show (if j = n then AK.one else AK.zero) = AK.zero
    have hne : j ≠ n := by omega
    simp [hne]
  · -- Evaluate ||P|| = w_{2k} = 1
    rw [sawtoothNorm_monomial, weight_at_block_end r hr1, ArchField.ofNat_one, ArchField.mul_one]
    -- Evaluate ||P^(k)|| = w_k * fallingFact(2k, k) = r^k * fallingFact(2k, k)
    rw [sawtoothNorm_iterDeriv_monomial n k hk_le_n]
    have hsub : n - k = k := by omega
    rw [hsub, weight_at_block_start r hr1]
    -- Show (n^k / k!) <= 6^k
    have hfk_pos : F.lt F.zero (ArchField.ofNat (fact k) : R) :=
      ArchField.ofNat_pos (fact k) (fact_pos k)
    have h6_nat : n ^ k ≤ 6 ^ k * fact k := two_mul_pow_le_six_pow_mul_fact k hk_pos
    have h6_R : F.le (ArchField.div (ArchField.pow (ArchField.ofNat n : R) k)
        (ArchField.ofNat (fact k))) (ArchField.pow (ArchField.ofNat 6) k) := by
      have h : F.le (ArchField.ofNat (n ^ k) : R) (ArchField.ofNat (6 ^ k * fact k)) :=
        ArchField.ofNat_le_ofNat (R := R) h6_nat
      rw [ArchField.ofNat_pow n k, ArchField.ofNat_mul (6 ^ k) (fact k), ArchField.ofNat_pow 6 k] at h
      have hd := ArchField.div_le_div_of_nonneg_right h hfk_pos
      unfold ArchField.div at hd ⊢
      rw [F.mul_assoc, F.mul_inv _ (ArchField.ne_of_gt hfk_pos), ArchField.mul_one] at hd
      exact hd
    -- Raise to d-th power and multiply by M1^k
    have hdiv_nn : F.le F.zero (ArchField.div (ArchField.pow (ArchField.ofNat n : R) k)
        (ArchField.ofNat (fact k))) :=
      F.mul_nonneg _ _ (ArchField.pow_nonneg (ArchField.ofNat_nonneg n) k)
        (ArchField.le_of_lt (ArchField.inv_pos hfk_pos))
    have hpow_d := ArchField.pow_le_pow_left hdiv_nn h6_R d
    have hM1k_nn : F.le F.zero (ArchField.pow M1 k) :=
      ArchField.pow_nonneg (ArchField.le_of_lt hM1) k
    have hlhs_le : F.le
        (F.mul (ArchField.pow M1 k)
          (ArchField.pow (ArchField.div (ArchField.pow (ArchField.ofNat n) k)
            (ArchField.ofNat (fact k))) d))
        (ArchField.pow (F.mul M1 (ArchField.pow (ArchField.ofNat 6) d)) k) := by
      have h1 := ArchField.mul_le_mul_of_nonneg_left hpow_d hM1k_nn
      have h2 : F.mul (ArchField.pow M1 k) (ArchField.pow (ArchField.pow (ArchField.ofNat 6) k) d) =
          ArchField.pow (F.mul M1 (ArchField.pow (ArchField.ofNat 6) d)) k := by
        rw [ArchField.mul_pow, ← ArchField.pow_mul, ← ArchField.pow_mul, Nat.mul_comm k d]
      rw [← h2]
      exact h1
    -- Strict inequality: (M1 * 6^d)^k < r^k
    have hbase_nn : F.le F.zero (F.mul M1 (ArchField.pow (ArchField.ofNat 6) d)) :=
      F.mul_nonneg _ _ (ArchField.le_of_lt hM1) (ArchField.pow_nonneg (ArchField.ofNat_nonneg 6) d)
    have hstrict := ArchField.pow_lt_pow_left hbase_nn hr_gt k hk_pos
    -- Lower bound on RHS: r^k <= (r^k * fallingFact(2k, k)) / k!
    have hff_ge : F.le (ArchField.ofNat (fact k) : R) (ArchField.ofNat (fallingFact n k)) :=
      ArchField.ofNat_le_ofNat (fact_le_fallingFact n k hk_le_n)
    have hrhs_ge : F.le (ArchField.pow (ArchField.ofNat r : R) k)
        (ArchField.div (F.mul (ArchField.ofNat (r ^ k)) (ArchField.ofNat (fallingFact n k)))
          (ArchField.ofNat (fact k))) := by
      rw [ArchField.ofNat_pow]
      have h1 := ArchField.mul_le_mul_of_nonneg_left hff_ge
        (ArchField.pow_nonneg (ArchField.ofNat_nonneg r) k)
      have h2 := ArchField.div_le_div_of_nonneg_right h1 hfk_pos
      unfold ArchField.div at h2 ⊢
      rw [F.mul_assoc, F.mul_inv _ (ArchField.ne_of_gt hfk_pos), ArchField.mul_one] at h2
      exact h2
    exact ArchField.lt_of_lt_of_le (ArchField.lt_of_le_of_lt hlhs_le hstrict) hrhs_ge

/-! ### Master Theorem: Simultaneous Counterexample to Problem 5.1 and Problem 5.2 -/

theorem problem_5_1_and_5_2_counterexample :
    -- (1) sawtoothNorm is a norm on P(K)
    (∀ P : Poly (K := K) (R := R), F.le F.zero (sawtoothNorm P)) ∧
    (∀ P : Poly (K := K) (R := R), sawtoothNorm P = F.zero ↔ P = polyZero) ∧
    (∀ c : K, ∀ P : Poly (K := K) (R := R),
      sawtoothNorm (polySmul c P) = F.mul (AK.abs c) (sawtoothNorm P)) ∧
    (∀ P Q : Poly (K := K) (R := R),
      F.le (sawtoothNorm (polyAdd P Q)) (F.add (sawtoothNorm P) (sawtoothNorm Q))) ∧
    -- (2) Chebyshev constant t(q) = 1 > 0
    (∀ n : Nat, ∀ P : Poly (K := K) (R := R), IsMonic P n →
      F.le (ArchField.pow F.one n) (sawtoothNorm P)) ∧
    (∀ r : Nat, 1 ≤ r →
      IsMonic (monomial (K := K) (R := R) (2 * 4 ^ r)) (2 * 4 ^ r) ∧
      sawtoothNorm (monomial (K := K) (R := R) (2 * 4 ^ r)) = F.one) ∧
    -- (3) A.Markov's property holds (explicitly with M = 1, m = 2, and for every exponent 1 + 1/s)
    (∀ n : Nat, 1 ≤ n → ∀ P : Poly (K := K) (R := R), DegLe P n →
      F.le (sawtoothNorm (deriv P))
        (F.mul (ArchField.pow (ArchField.ofNat n) 2) (sawtoothNorm P))) ∧
    (∀ k s n : Nat, 1 ≤ s → 1 ≤ n → ∀ P : Poly (K := K) (R := R), DegLe P n →
      F.le (ArchField.pow (sawtoothNorm (iterDeriv k P)) s)
        (F.mul (F.mul (ArchField.pow (ArchField.ofNat s) (k * s))
          (ArchField.pow (ArchField.ofNat n) (k * (s + 1))))
          (ArchField.pow (sawtoothNorm P) s))) ∧
    -- (4) Lower bound m_k(q) >= k for all k >= 1 (so m(q) = 1 and m*(q) = 1)
    (∀ k s p : Nat, 1 ≤ k → 1 ≤ s → p < k * s → ∀ C : R, F.lt F.zero C →
      ∃ n : Nat, 1 ≤ n ∧ ∃ P : Poly (K := K) (R := R), DegLe P n ∧
        F.lt (F.mul (F.mul (ArchField.pow C s) (ArchField.pow (ArchField.ofNat n) p))
          (ArchField.pow (sawtoothNorm P) s))
          (ArchField.pow (sawtoothNorm (iterDeriv k P)) s)) ∧
    -- (5) V.Markov's property FAILS
    (∀ M1 : R, F.lt F.zero M1 → ∀ d : Nat,
      ∃ n : Nat, 1 ≤ n ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧
        ∃ P : Poly (K := K) (R := R), DegLe P n ∧
          F.lt (F.mul (F.mul (ArchField.pow M1 k)
              (ArchField.pow (ArchField.div (ArchField.pow (ArchField.ofNat n) k)
                (ArchField.ofNat (fact k))) d))
            (sawtoothNorm P))
            (ArchField.div (sawtoothNorm (iterDeriv k P)) (ArchField.ofNat (fact k)))) :=
  ⟨sawtoothNorm_nonneg,
   sawtoothNorm_eq_zero_iff,
   sawtoothNorm_smul,
   sawtoothNorm_add,
   chebyshev_constant_ge_one,
   chebyshev_constant_attained_one,
   a_markov_property,
   iterDeriv_all_exponents_gt_k,
   markov_exponent_lower_bound,
   not_v_markov_property⟩

end Polynomials

/-! ## Section 5: Non-Vacuity Witness (Exact Rationals Q as ArchField and AbsField) -/

section ConcreteWitness

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QPair) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QPair} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QPair} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl

instance qSetoid : Setoid QPair where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

abbrev RatQ := Quotient qSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk qSetoid ⟨n, d, hd⟩
def zero : RatQ := mk 0 1 (by decide)
def one : RatQ := mk 1 1 (by decide)

def addPair (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negPair (a : QPair) : QPair := ⟨-a.num, a.den, a.den_pos⟩

def mulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invPair (a : QPair) : QPair :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else if a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def absPair (a : QPair) : QPair := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def lePair (a b : QPair) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def ltPair (a b : QPair) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem addPair_respect (a1 a2 b1 b2 : QPair) (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (addPair a1 b1) (addPair a2 b2) := by
  unfold qEquiv addPair at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have h2 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
  have h3 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  have h4 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
  rw [h1, h2, h3, h4, ha, hb]

theorem negPair_respect (a1 a2 : QPair) (ha : qEquiv a1 a2) :
    qEquiv (negPair a1) (negPair a2) := by
  unfold qEquiv negPair at *
  simp only [Int.neg_mul]
  rw [ha]

theorem mulPair_respect (a1 a2 b1 b2 : QPair) (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (mulPair a1 b1) (mulPair a2 b2) := by
  unfold qEquiv mulPair at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

theorem invPair_respect (a1 a2 : QPair) (ha : qEquiv a1 a2) :
    qEquiv (invPair a1) (invPair a2) := by
  unfold qEquiv at ha
  have hd1 : (0 : Int) < (a1.den : Int) := Int.natCast_pos.mpr a1.den_pos
  have hd2 : (0 : Int) < (a2.den : Int) := Int.natCast_pos.mpr a2.den_pos
  by_cases h1 : a1.num = 0
  · have h2 : a2.num = 0 := by
      rw [h1, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · omega
    simp [invPair, h1, h2, qEquiv]
  · have h2 : a2.num ≠ 0 := by
      intro hz; rw [hz, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h1 h
      · omega
    unfold invPair
    simp only [h1, h2, ↓reduceDIte]
    have hsgn : a1.num < 0 ↔ a2.num < 0 := by
      constructor
      · intro hlt
        have : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hlt hd2
        rw [ha] at this
        by_cases hge : 0 ≤ a2.num
        · have : 0 ≤ a2.num * (a1.den : Int) := Int.mul_nonneg hge (Int.le_of_lt hd1)
          omega
        · omega
      · intro hlt
        have : a2.num * (a1.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hlt hd1
        rw [← ha] at this
        by_cases hge : 0 ≤ a1.num
        · have : 0 ≤ a1.num * (a2.den : Int) := Int.mul_nonneg hge (Int.le_of_lt hd2)
          omega
        · omega
    by_cases hlt1 : a1.num < 0
    · have hlt2 : a2.num < 0 := hsgn.mp hlt1
      simp only [hlt1, hlt2, ↓reduceIte, qEquiv]
      have ha1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have ha2 : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
    · have hlt2 : ¬ a2.num < 0 := fun h => hlt1 (hsgn.mpr h)
      simp only [hlt1, hlt2, ↓reduceIte, qEquiv]
      have ha1 : (a1.num.natAbs : Int) = a1.num := by omega
      have ha2 : (a2.num.natAbs : Int) = a2.num := by omega
      rw [ha1, ha2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]

theorem absPair_respect (a1 a2 : QPair) (ha : qEquiv a1 a2) :
    qEquiv (absPair a1) (absPair a2) := by
  unfold qEquiv absPair at *
  have h1 : (a1.num * (a2.den : Int)).natAbs = (a2.num * (a1.den : Int)).natAbs := by rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((a1.num.natAbs * a2.den : Nat) : Int) = ((a2.num.natAbs * a1.den : Nat) : Int) :=
    congrArg Int.ofNat h1
  simpa only [Int.natCast_mul] using h2

theorem lePair_respect (a1 a2 b1 b2 : QPair) (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    lePair a1 b1 = lePair a2 b2 := by
  apply propext
  unfold lePair qEquiv at *
  have hd1 : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a1.den_pos) (Int.natCast_pos.mpr b1.den_pos)
  have hd2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a2.den_pos) (Int.natCast_pos.mpr b2.den_pos)
  constructor
  · intro h
    have hmul : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
        b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
      calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * (b1.den : Int) * (b2.den : Int) := by ac_rfl
        _ = (a2.num * (a1.den : Int)) * (b1.den : Int) * (b2.den : Int) := by rw [ha]
        _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    have hr : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
      calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * (a1.den : Int) * (a2.den : Int) := by ac_rfl
        _ = (b2.num * (b1.den : Int)) * (a1.den : Int) * (a2.den : Int) := by rw [hb]
        _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hd1
  · intro h
    have hmul : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) ≤
        b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    have hl : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
      calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (a2.num * (a1.den : Int)) * (b1.den : Int) * (b2.den : Int) := by ac_rfl
        _ = (a1.num * (a2.den : Int)) * (b1.den : Int) * (b2.den : Int) := by rw [← ha]
        _ = (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    have hr : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
      calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (b2.num * (b1.den : Int)) * (a1.den : Int) * (a2.den : Int) := by ac_rfl
        _ = (b1.num * (b2.den : Int)) * (a1.den : Int) * (a2.den : Int) := by rw [← hb]
        _ = (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hd2

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addPair a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addPair_respect _ _ _ _ ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qSetoid (negPair a))
    (fun _ _ ha => Quotient.sound (negPair_respect _ _ ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulPair a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulPair_respect _ _ _ _ ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qSetoid (invPair a))
    (fun _ _ ha => Quotient.sound (invPair_respect _ _ ha))

def abs : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk qSetoid (absPair a))
    (fun _ _ ha => Quotient.sound (absPair_respect _ _ ha))

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ lePair (fun a1 b1 a2 b2 ha hb => lePair_respect a1 a2 b1 b2 ha hb)

def lt (a b : RatQ) : Prop := le a b ∧ ¬ le b a

theorem ofNat_eq (n : Nat) :
    Nat.rec zero (fun _ acc => add acc one) n = mk (n : Int) 1 (by decide) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show add (Nat.rec zero (fun _ acc => add acc one) n) one = mk ((n + 1 : Nat) : Int) 1 (by decide)
    rw [ih]
    apply Quotient.sound
    show ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * (1 * 1)
    omega

instance : ArchField RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  le := le
  lt := lt
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
          ((a.den * b.den * c.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
        (a.den : Int) * (b.den : Int) * (c.den : Int) := (Int.mul_assoc _ _ _).symm
    rw [h1]
    have h2 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
      Int.mul_assoc _ _ _
    have h3 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have h4 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [h2, h3, h4, Int.add_assoc]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
    rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]
  zero_add a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    show (0 * (a.den : Int) + a.num * 1) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp
  add_neg a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * 1 = 0 * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    show a.num * b.num * c.num * ((a.den * (b.den * c.den) : Nat) : Int) =
         a.num * (b.num * c.num) * ((a.den * b.den * c.den : Nat) : Int)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    show a.num * b.num * ((b.den * a.den : Nat) : Int) =
         b.num * a.num * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  one_mul a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    show (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    show a.num * (b.num * (c.den : Int) + c.num * (b.den : Int)) *
          (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         (a.num * b.num * ((a.den * c.den : Nat) : Int) +
          a.num * c.num * ((a.den * b.den : Nat) : Int)) *
          ((a.den * (b.den * c.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl
  mul_inv a ha := by
    refine Quotient.inductionOn a (fun a ha => Quotient.sound ?_) ha
    have hnz : a.num ≠ 0 := by
      intro hz
      apply ha
      apply Quotient.sound
      show a.num * 1 = 0 * (a.den : Int)
      simp [hz]
    show qEquiv (mulPair a (invPair a)) ⟨1, 1, by decide⟩
    unfold mulPair invPair qEquiv
    simp only [hnz, ↓reduceDIte]
    by_cases hlt : a.num < 0
    · simp only [hlt, ↓reduceIte, Int.natCast_mul]
      have ha_abs : (a.num.natAbs : Int) = -a.num := by omega
      rw [ha_abs]
      simp only [Int.mul_neg, Int.one_mul]
      change -(a.num * (a.den : Int)) * 1 = -((a.den : Int) * a.num)
      rw [Int.mul_one, Int.mul_comm]
    · simp only [hlt, ↓reduceIte, Int.natCast_mul]
      have ha_abs : (a.num.natAbs : Int) = a.num := by omega
      rw [ha_abs]
      simp only [Int.one_mul]
      change (a.num * (a.den : Int)) * 1 = (a.den : Int) * a.num
      rw [Int.mul_one, Int.mul_comm]
  zero_lt_one := ⟨by show (0 : Int) * 1 ≤ 1 * 1; omega, by show ¬ ((1 : Int) * 1 ≤ 0 * 1); omega⟩
  le_refl a := Quotient.inductionOn a (fun a => Int.le_refl _)
  le_trans a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c h1 h2 => ?_)
    show a.num * (c.den : Int) ≤ c.num * (a.den : Int)
    have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
    have had : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
    have hcd : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
    have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hcd)
    have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt had)
    have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have hl : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
    have hr : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    rw [hmid] at m1
    have hcomb := Int.le_trans m1 m2
    rw [hl, hr] at hcomb
    exact Int.le_of_mul_le_mul_right hcomb hbd
  le_antisymm a b := by
    refine Quotient.inductionOn₂ a b (fun a b h1 h2 => Quotient.sound ?_)
    exact Int.le_antisymm h1 h2
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Int.le_total _ _)
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c h => ?_)
    show (c.num * (a.den : Int) + a.num * (c.den : Int)) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * (b.den : Int) + b.num * (c.den : Int)) * ((c.den * a.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    have hcd2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg c.den) (Int.natCast_nonneg c.den)
    have hmul : a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) ≤
        b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h hcd2
    have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
        c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
    have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    have h3 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    rw [h1, h2, h3]
    exact Int.add_le_add_left hmul _
  mul_nonneg a b := by
    refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_)
    show (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
    have ha' : 0 ≤ a.num := by
      have : (0 : Int) * (a.den : Int) ≤ a.num * 1 := ha
      omega
    have hb' : 0 ≤ b.num := by
      have : (0 : Int) * (b.den : Int) ≤ b.num * 1 := hb
      omega
    simp only [Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg ha' hb'
  mul_pos a b := by
    refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_)
    have ha' : 0 < a.num := by
      have h1 : (0 : Int) * (a.den : Int) ≤ a.num * 1 := ha.1
      have h2 : ¬ (a.num * 1 ≤ 0 * (a.den : Int)) := ha.2
      omega
    have hb' : 0 < b.num := by
      have h1 : (0 : Int) * (b.den : Int) ≤ b.num * 1 := hb.1
      have h2 : ¬ (b.num * 1 ≤ 0 * (b.den : Int)) := hb.2
      omega
    have hpos : 0 < a.num * b.num := Int.mul_pos ha' hb'
    exact ⟨by show (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ a.num * b.num * 1; simp; omega,
           by show ¬ (a.num * b.num * 1 ≤ 0 * ((a.den * b.den : Nat) : Int)); simp; omega⟩
  archimedean x := by
    refine Quotient.inductionOn x (fun a => ?_)
    refine ⟨a.num.natAbs + 1, ?_⟩
    have hrec := ofNat_eq (a.num.natAbs + 1)
    rw [hrec]
    have hd : (1 : Int) ≤ (a.den : Int) := Int.ofNat_le.mpr a.den_pos
    have hle_abs : a.num ≤ (a.num.natAbs : Int) := by omega
    have hlt_num : a.num < ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) := by
      have h1 : ((a.num.natAbs + 1 : Nat) : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) := by
        have := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int))
        simpa using this
      omega
    exact ⟨by show a.num * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int); omega,
           by show ¬ (((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) ≤ a.num * 1); omega⟩

instance : AbsField RatQ RatQ where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc := ArchField.add_assoc
  add_comm := ArchField.add_comm
  zero_add := ArchField.zero_add
  mul_assoc := ArchField.mul_assoc
  mul_comm := ArchField.mul_comm
  one_mul := ArchField.one_mul
  left_distrib := ArchField.left_distrib
  abs := abs
  abs_nonneg x := by
    refine Quotient.inductionOn x (fun a => ?_)
    show (0 : Int) * (a.den : Int) ≤ (a.num.natAbs : Int) * 1
    omega
  abs_zero := rfl
  abs_eq_zero x := by
    refine Quotient.inductionOn x (fun a h => Quotient.sound ?_)
    have hq : qEquiv (absPair a) ⟨0, 1, by decide⟩ := Quotient.exact h
    unfold qEquiv absPair at hq
    have hz : a.num = 0 := by
      have h1 : (a.num.natAbs : Int) * 1 = 0 * (a.den : Int) := hq
      have h2 : (a.num.natAbs : Int) = 0 := by
        rw [Int.mul_one, Int.zero_mul] at h1
        exact h1
      have hna : a.num.natAbs = 0 := Int.ofNat.inj h2
      exact Int.natAbs_eq_zero.mp hna
    show a.num * 1 = 0 * (a.den : Int)
    simp [hz]
  abs_one := rfl
  abs_mul x y := by
    refine Quotient.inductionOn₂ x y (fun a b => Quotient.sound ?_)
    show ((a.num * b.num).natAbs : Int) * ((a.den * b.den : Nat) : Int) =
         ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * ((a.den * b.den : Nat) : Int)
    rw [Int.natAbs_mul, Int.natCast_mul]
  abs_add x y := by
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    show (((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int)) *
          ((a.den * b.den : Nat) : Int) ≤
         ((a.num.natAbs : Int) * (b.den : Int) + (b.num.natAbs : Int) * (a.den : Int)) *
          ((a.den * b.den : Nat) : Int)
    have hd : (0 : Int) ≤ ((a.den * b.den : Nat) : Int) := Int.natCast_nonneg _
    apply Int.mul_le_mul_of_nonneg_right _ hd
    have h1 : a.num * (b.den : Int) ≤ (a.num.natAbs : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg b.den)
    have h2 : b.num * (a.den : Int) ≤ (b.num.natAbs : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg a.den)
    have h3 : -(a.num * (b.den : Int)) ≤ (a.num.natAbs : Int) * (b.den : Int) := by
      rw [← Int.neg_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg b.den)
    have h4 : -(b.num * (a.den : Int)) ≤ (b.num.natAbs : Int) * (a.den : Int) := by
      rw [← Int.neg_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg a.den)
    omega
  abs_ofNat n := by
    change abs (Nat.rec zero (fun _ acc => add acc one) n) =
      Nat.rec zero (fun _ acc => add acc one) n
    rw [ofNat_eq]
    apply Quotient.sound
    show (((n : Int).natAbs : Int)) * 1 = (n : Int) * 1
    simp

end RatQ

/-- Concrete non-vacuity instantiation on exact rationals Q. -/
theorem problem_5_1_and_5_2_counterexample_RatQ :
    (∀ P : Poly (K := RatQ) (R := RatQ), ArchField.le ArchField.zero (sawtoothNorm P)) ∧
    (∀ P : Poly (K := RatQ) (R := RatQ), sawtoothNorm P = ArchField.zero ↔ P = polyZero) ∧
    (∀ c : RatQ, ∀ P : Poly (K := RatQ) (R := RatQ),
      sawtoothNorm (polySmul c P) = ArchField.mul (AbsField.abs c) (sawtoothNorm P)) ∧
    (∀ P Q : Poly (K := RatQ) (R := RatQ),
      ArchField.le (sawtoothNorm (polyAdd P Q)) (ArchField.add (sawtoothNorm P) (sawtoothNorm Q))) ∧
    (∀ n : Nat, ∀ P : Poly (K := RatQ) (R := RatQ), IsMonic P n →
      ArchField.le (ArchField.pow ArchField.one n) (sawtoothNorm P)) ∧
    (∀ r : Nat, 1 ≤ r →
      IsMonic (monomial (K := RatQ) (R := RatQ) (2 * 4 ^ r)) (2 * 4 ^ r) ∧
      sawtoothNorm (monomial (K := RatQ) (R := RatQ) (2 * 4 ^ r)) = ArchField.one) ∧
    (∀ n : Nat, 1 ≤ n → ∀ P : Poly (K := RatQ) (R := RatQ), DegLe P n →
      ArchField.le (sawtoothNorm (deriv P))
        (ArchField.mul (ArchField.pow (ArchField.ofNat n) 2) (sawtoothNorm P))) ∧
    (∀ k s n : Nat, 1 ≤ s → 1 ≤ n → ∀ P : Poly (K := RatQ) (R := RatQ), DegLe P n →
      ArchField.le (ArchField.pow (sawtoothNorm (iterDeriv k P)) s)
        (ArchField.mul (ArchField.mul (ArchField.pow (ArchField.ofNat s) (k * s))
          (ArchField.pow (ArchField.ofNat n) (k * (s + 1))))
          (ArchField.pow (sawtoothNorm P) s))) ∧
    (∀ k s p : Nat, 1 ≤ k → 1 ≤ s → p < k * s → ∀ C : RatQ, ArchField.lt ArchField.zero C →
      ∃ n : Nat, 1 ≤ n ∧ ∃ P : Poly (K := RatQ) (R := RatQ), DegLe P n ∧
        ArchField.lt (ArchField.mul (ArchField.mul (ArchField.pow C s) (ArchField.pow (ArchField.ofNat n) p))
          (ArchField.pow (sawtoothNorm P) s))
          (ArchField.pow (sawtoothNorm (iterDeriv k P)) s)) ∧
    (∀ M1 : RatQ, ArchField.lt ArchField.zero M1 → ∀ d : Nat,
      ∃ n : Nat, 1 ≤ n ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧
        ∃ P : Poly (K := RatQ) (R := RatQ), DegLe P n ∧
          ArchField.lt (ArchField.mul (ArchField.mul (ArchField.pow M1 k)
              (ArchField.pow (ArchField.div (ArchField.pow (ArchField.ofNat n) k)
                (ArchField.ofNat (fact k))) d))
            (sawtoothNorm P))
            (ArchField.div (sawtoothNorm (iterDeriv k P)) (ArchField.ofNat (fact k)))) :=
  @problem_5_1_and_5_2_counterexample RatQ RatQ _ _

end ConcreteWitness

end MarkovCounterexample

#print axioms MarkovCounterexample.problem_5_1_and_5_2_counterexample
#print axioms MarkovCounterexample.problem_5_1_and_5_2_counterexample_RatQ

