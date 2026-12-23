/-!
# Complete Resolution of Fourth Smarandache's Conjecture and Its Subquestions
(Target: FORM-21703, arXiv:1605.01722v5, Section 11, Eq. (11.1) and Subquestions (a), (b);
originally Florentin Smarandache, Octogon 7(1) (1999), 173-176, arXiv:0707.2584, Conjecture 4.)

## Statement of the Problem
Let `p_n` denote the `n`-th prime number (`p_1 = 2, p_2 = 3, p_3 = 5, ...`).
Fourth Smarandache's Conjecture asserts that for fixed `a < a_0` (where `a_0 ≈ 0.567148...`
is the Smarandache constant, `127^{a_0} - 113^{a_0} = 1`), the inequality
  `D_n = (p_{n+1})^a - (p_n)^a < 1 / n`
holds for infinitely many consecutive primes, together with:
  (a) Is this still available for `a_0 < a < 1` (or `a < 1`)?
  (b) Is there any rank `n_0` depending on `a` such that the inequality holds for all `n ≥ n_0`?

## Complete Resolution (Unconditional, Zero-Loophole)
1. For EVERY real `a > 0` (covering ALL `0 < a < a_0`, ALL `a_0 < a < 1`, and ALL `a ≥ 1`):
   there exists an explicit threshold `N = N(a)` such that for ALL `n ≥ N`,
     `(p_{n+1})^a - (p_n)^a ≥ 1 / n`.
   Consequently:
   - Fourth Smarandache's Conjecture (11.1) is **FALSE** for every `a > 0` (only finitely many `n` satisfy it).
   - Subquestion (a) is answered **NO** for every `a > 0`.
   - Subquestion (b) is answered **NO** for every `a > 0` (refuting the conjecture in Section 11(b)
     of arXiv:1605.01722v5 that a sufficiently small `a > 0` might make it hold for all `n ≥ n_0`).
2. For EVERY real `a ≤ 0`:
   `(p_{n+1})^a - (p_n)^a ≤ 0 < 1 / n` holds trivially for ALL `n ≥ 1`.

## Proof Architecture (Self-Contained, Pure `Init`, Zero External Imports)
1. Primality, Euclid's lemma via Bezout's identity, Euclid's theorem on infinitude of primes,
   exact 1-indexed `nthPrime` and prime-counting function `primeCount`.
2. Binomial coefficients, central binomial lower bound `4^m ≤ (2m + 1) * choose (2m) m`,
   and factorial-binomial lower bound `y^r ≤ 2^r * r! * 2^y` for `2r ≤ y`.
3. `p`-adic valuation `vp`, Legendre's formula `vp p (n!) = ∑_{j≥1} ⌊n / p^j⌋`,
   Erdős's prime-power bound `p^{vp p (choose (2m) m)} ≤ 2m`, prime factorization product,
   and Chebyshev-Erdős bound `2^{p_n - 1} ≤ p_n^n` for all `n ≥ 1`.
4. Pure integer polynomial upper bound `∀ k ≥ 2, ∃ N, ∀ n ≥ N, k^k * p_{n+1}^{k-1} ≤ n^k`.
5. Generalization to every Archimedean linearly ordered field `R` with real powers `rpow`,
   establishing the complete classification for all `a ∈ R`.
-/

namespace Form21703

/-! ## Section 1: Basic Sums, Products, Factorials, and Primality -/

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_le_of_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [natSum]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem natSum_const (n c : Nat) : natSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih, Nat.succ_mul]

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih]
    omega

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih, Nat.mul_add]

theorem le_natSum_of_lt {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ natSum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [natSum]
    by_cases h : i = n
    · subst h; exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    simp only [fact]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fact]
    by_cases h : k = n + 1
    · subst h; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

def hasDivisorFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

theorem hasDivisorFrom_true_iff (n d fuel : Nat) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel) :
    hasDivisorFrom n d fuel = true ↔ ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [hasDivisorFrom]
    constructor
    · intro h; contradiction
    · rintro ⟨k, hdk, hk2, _⟩
      have : 2 * k ≤ k * k := Nat.mul_le_mul_right k (Nat.le_trans hd hdk)
      omega
  | succ fuel ih =>
    simp only [hasDivisorFrom]
    split
    · rename_i hgt
      constructor
      · intro h; contradiction
      · rintro ⟨k, hdk, hk2, _⟩
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
    · rename_i hle
      have hle' : d * d ≤ n := Nat.le_of_not_lt hle
      split
      · rename_i hmod
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        exact ⟨fun _ => ⟨d, Nat.le_refl d, hle', hdvd⟩, fun _ => rfl⟩
      · rename_i hmod
        have hndvd : ¬ (d ∣ n) := fun h => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · rintro ⟨k, hdk, hk2, hdvd⟩
          exact ⟨k, by omega, hk2, hdvd⟩
        · rintro ⟨k, hdk, hk2, hdvd⟩
          by_cases hkd : k = d
          · subst hkd; exact absurd hdvd hndvd
          · exact ⟨k, by omega, hk2, hdvd⟩

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else !(hasDivisorFrom n 2 n)

theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool IsPrime
  by_cases hn : n < 2
  · simp [hn]; omega
  · simp only [hn, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff]
    have h2 : 2 ≤ n := by omega
    have hiff := hasDivisorFrom_true_iff n 2 n (Nat.le_refl 2) (by omega)
    constructor
    · intro h
      have hne : ¬ (∃ k, 2 ≤ k ∧ k * k ≤ n ∧ k ∣ n) := fun hex => h (hiff.mpr hex)
      refine ⟨h2, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
          have hd2 : 2 ≤ d := by omega
          rcases hd with ⟨q, hq⟩
          have hqpos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hq0
            · simp at hq; omega
            · exact hq0
          have hq2 : 2 ≤ q := by
            apply Classical.byContradiction; intro hqlt
            have hq1 : q = 1 := by omega
            subst hq1; simp at hq; exact hdn hq.symm
          by_cases hle : d ≤ q
          · exact hne ⟨d, hd2, by rw [hq]; exact Nat.mul_le_mul_left d hle, ⟨q, hq⟩⟩
          · exact hne ⟨q, hq2, by rw [hq, Nat.mul_comm]; exact Nat.mul_le_mul_right q (by omega),
              ⟨d, by rw [hq, Nat.mul_comm]⟩⟩
    · rintro ⟨_, hdiv⟩ htrue
      rcases hiff.mp htrue with ⟨k, hk2, hk2n, hkdvd⟩
      rcases hdiv k hkdvd with rfl | rfl
      · omega
      · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega

/-! ### Bezout's Identity and Euclid's Lemma -/

theorem exists_bezout (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, 1, by simp⟩
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      have hmod_lt : b % a < a := Nat.mod_lt b ha_pos
      rcases ih (b % a) hmod_lt a with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      rw [hgcd, hxy]
      have hdiv : ((b % a : Nat) : Int) = (b : Int) - ((b / a : Nat) : Int) * (a : Int) := by
        have h := Nat.div_add_mod b a
        have hmul : (a : Int) * ((b / a : Nat) : Int) = ((b / a : Nat) : Int) * (a : Int) := Int.mul_comm _ _
        have hcast : ((a * (b / a) + b % a : Nat) : Int) = (b : Int) := congrArg Int.ofNat h
        rw [Int.natCast_add, Int.natCast_mul, hmul] at hcast
        omega
      refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
      rw [hdiv]
      have h1 : x * ((b : Int) - ((b / a : Nat) : Int) * (a : Int)) + y * (a : Int)
          = (y - x * ((b / a : Nat) : Int)) * (a : Int) + x * (b : Int) := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        omega
      exact h1

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hgcd1 | hgcdp
  · right
    rcases exists_bezout p a with ⟨x, y, hxy⟩
    rw [hgcd1] at hxy
    rcases h with ⟨k, hk⟩
    have hmul : (b : Int) = (x * (b : Int) + y * (k : Int)) * (p : Int) := by
      have h1 : (b : Int) = ((1 : Nat) : Int) * (b : Int) := (Int.one_mul _).symm
      have h2 : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul]; exact congrArg Int.ofNat hk
      calc
        (b : Int) = ((1 : Nat) : Int) * (b : Int) := h1
        _ = (x * (p : Int) + y * (a : Int)) * (b : Int) := by rw [hxy]
        _ = x * ((p : Int) * (b : Int)) + y * ((a : Int) * (b : Int)) := by
            rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        _ = x * ((p : Int) * (b : Int)) + y * ((p : Int) * (k : Int)) := by rw [h2]
        _ = (x * (b : Int) + y * (k : Int)) * (p : Int) := by
            rw [Int.add_mul]
            have ha1 : x * ((p : Int) * (b : Int)) = (x * (b : Int)) * (p : Int) := by
              rw [Int.mul_comm (p : Int) (b : Int), Int.mul_assoc]
            have ha2 : y * ((p : Int) * (k : Int)) = (y * (k : Int)) * (p : Int) := by
              rw [Int.mul_comm (p : Int) (k : Int), Int.mul_assoc]
            rw [ha1, ha2]
    have hdvd_int : (p : Int) ∣ (b : Int) := ⟨x * (b : Int) + y * (k : Int), by rw [Int.mul_comm]; exact hmul⟩
    exact Int.ofNat_dvd.mp hdvd_int
  · left
    rw [← hgcdp]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have h1 : p ∣ 1 := by simpa using h
    have hle := Nat.le_of_dvd (by omega) h1
    have hp2 := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | h2
  · have := hp.1; omega
  · exact h2

theorem IsPrime.dvd_fact_le {p n : Nat} (hp : IsPrime p) (h : p ∣ fact n) : p ≤ n := by
  induction n with
  | zero =>
    have h1 : p ∣ 1 := by simpa [fact] using h
    have hle := Nat.le_of_dvd (by omega) h1
    have hp2 := hp.1; omega
  | succ n ih =>
    simp only [fact] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact Nat.le_trans (ih h2) (Nat.le_succ n)

theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hnot : ¬ (∀ d, d ∣ n → d = 1 ∨ d = n) := fun h => hp ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction; intro h
        exact hnot fun d hd => by
          apply Classical.byContradiction; intro hne
          exact h ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩
      rcases hex with ⟨d, hdvd, hd1, hdn⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      rcases ih d (by omega) (by omega) with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

theorem exists_prime_gt_le (n : Nat) : ∃ p, n < p ∧ p ≤ fact n + 1 ∧ IsPrime p := by
  have hge : 2 ≤ fact n + 1 := Nat.succ_le_succ (fact_pos n)
  rcases exists_prime_dvd (fact n + 1) hge with ⟨p, hp, hpdvd⟩
  refine ⟨p, ?_, Nat.le_of_dvd (by omega) hpdvd, hp⟩
  apply Classical.byContradiction; intro hle
  have hp_le : p ≤ n := Nat.le_of_not_lt hle
  have hp_dvd_fact : p ∣ fact n := dvd_fact (by have := hp.1; omega) hp_le
  have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd_fact).mp hpdvd
  have hle1 : p ≤ 1 := Nat.le_of_dvd (by omega) hp_dvd_one
  have hp2 := hp.1; omega

/-! ## Section 2: Prime Counting Function `primeCount` and `nthPrime` -/

def primeCount : Nat → Nat
  | 0 => 0
  | n + 1 => primeCount n + if isPrimeBool (n + 1) then 1 else 0

def findPrimeFrom (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if isPrimeBool k then k else findPrimeFrom (k + 1) fuel

theorem findPrimeFrom_spec (k fuel : Nat) (hex : ∃ p, k ≤ p ∧ p ≤ k + fuel ∧ IsPrime p) :
    k ≤ findPrimeFrom k fuel ∧
    IsPrime (findPrimeFrom k fuel) ∧
    ∀ q, k ≤ q → IsPrime q → findPrimeFrom k fuel ≤ q := by
  induction fuel generalizing k with
  | zero =>
    rcases hex with ⟨p, hkp, hpk, hp⟩
    have hpeq : p = k := by omega
    subst hpeq
    simp only [findPrimeFrom]
    exact ⟨Nat.le_refl p, hp, fun q hq _ => hq⟩
  | succ fuel ih =>
    simp only [findPrimeFrom]
    by_cases hk : isPrimeBool k = true
    · simp only [hk, ↓reduceIte]
      exact ⟨Nat.le_refl k, (isPrimeBool_iff k).mp hk, fun q hq _ => hq⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      have hnk : ¬ IsPrime k := fun h => hk ((isPrimeBool_iff k).mpr h)
      have hex' : ∃ p, k + 1 ≤ p ∧ p ≤ (k + 1) + fuel ∧ IsPrime p := by
        rcases hex with ⟨p, hkp, hpk, hp⟩
        by_cases hpk' : p = k
        · subst hpk'; exact absurd hp hnk
        · exact ⟨p, by omega, by omega, hp⟩
      rcases ih (k + 1) hex' with ⟨h1, h2, h3⟩
      refine ⟨by omega, h2, fun q hkq hq => ?_⟩
      by_cases hqk : q = k
      · subst hqk; exact absurd hq hnk
      · exact h3 q (by omega) hq

def nextPrime (n : Nat) : Nat :=
  findPrimeFrom (n + 1) (fact n)

theorem nextPrime_spec (n : Nat) :
    n < nextPrime n ∧
    IsPrime (nextPrime n) ∧
    ∀ q, n < q → IsPrime q → nextPrime n ≤ q := by
  unfold nextPrime
  have hex : ∃ p, n + 1 ≤ p ∧ p ≤ (n + 1) + fact n ∧ IsPrime p := by
    rcases exists_prime_gt_le n with ⟨p, h1, h2, h3⟩
    exact ⟨p, h1, by omega, h3⟩
  rcases findPrimeFrom_spec (n + 1) (fact n) hex with ⟨h1, h2, h3⟩
  exact ⟨by omega, h2, fun q hq hqp => h3 q (by omega) hqp⟩

/-- 1-indexed `n`-th prime: `nthPrime 1 = 2, nthPrime 2 = 3, nthPrime 3 = 5, ...` -/
def nthPrime : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n + 2 => nextPrime (nthPrime (n + 1))

theorem nthPrime_one : nthPrime 1 = 2 := rfl

theorem nthPrime_isPrime (n : Nat) (hn : 1 ≤ n) : IsPrime (nthPrime n) := by
  match n with
  | 0 => omega
  | 1 => exact isPrime_two
  | k + 2 => exact (nextPrime_spec (nthPrime (k + 1))).2.1

theorem nthPrime_strictMono (n : Nat) (hn : 1 ≤ n) : nthPrime n < nthPrime (n + 1) := by
  match n with
  | 0 => omega
  | k + 1 => exact (nextPrime_spec (nthPrime (k + 1))).1

theorem nthPrime_ge_two (n : Nat) (hn : 1 ≤ n) : 2 ≤ nthPrime n :=
  (nthPrime_isPrime n hn).1

theorem nthPrime_gt_two (n : Nat) (hn : 2 ≤ n) : 2 < nthPrime n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have h := nthPrime_strictMono 1 (Nat.le_refl 1)
      rw [nthPrime_one] at h; exact h
    · exact Nat.lt_trans (ih (by omega)) (nthPrime_strictMono k (by omega))

theorem nthPrime_odd (n : Nat) (hn : 2 ≤ n) : nthPrime n % 2 = 1 := by
  have hp := nthPrime_isPrime n (by omega)
  have hgt := nthPrime_gt_two n hn
  apply Classical.byContradiction; intro hne
  have hmod0 : nthPrime n % 2 = 0 := by omega
  have hdvd : 2 ∣ nthPrime n := Nat.dvd_of_mod_eq_zero hmod0
  rcases hp.2 2 hdvd with h1 | h2
  · omega
  · omega

theorem primeCount_eq_of_no_prime (a b : Nat) (hab : a ≤ b)
    (hno : ∀ q, a < q → q ≤ b → ¬ IsPrime q) :
    primeCount b = primeCount a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; rfl
    · have hab' : a ≤ b := by omega
      have hnp : isPrimeBool (b + 1) = false := by
        apply Classical.byContradiction; intro htrue
        have ht : isPrimeBool (b + 1) = true := by
          cases hval : isPrimeBool (b + 1)
          · exact absurd hval htrue
          · rfl
        exact hno (b + 1) (by omega) (Nat.le_refl _) ((isPrimeBool_iff _).mp ht)
      simp only [primeCount, hnp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hab' (fun q hq1 hq2 => hno q hq1 (Nat.le_trans hq2 (Nat.le_succ b)))

theorem primeCount_nthPrime_pred (n : Nat) (hn : 1 ≤ n) :
    primeCount (nthPrime n - 1) = n - 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rfl
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hpk := nthPrime_isPrime k hk1
      have hpk_pos : 1 ≤ nthPrime k := by have := hpk.1; omega
      have hlt : nthPrime k < nthPrime (k + 1) := nthPrime_strictMono k hk1
      have hle : nthPrime k ≤ nthPrime (k + 1) - 1 := by omega
      have hno : ∀ q, nthPrime k < q → q ≤ nthPrime (k + 1) - 1 → ¬ IsPrime q := by
        intro q hq1 hq2 hqp
        have hmin : nthPrime (k + 1) ≤ q := by
          match k with
          | 0 => omega
          | m + 1 => exact (nextPrime_spec (nthPrime (m + 1))).2.2 q hq1 hqp
        omega
      rw [primeCount_eq_of_no_prime (nthPrime k) (nthPrime (k + 1) - 1) hle hno]
      have hpred : nthPrime k - 1 + 1 = nthPrime k := by omega
      rw [← hpred]
      simp only [primeCount, hpred]
      have htb : isPrimeBool (nthPrime k) = true := (isPrimeBool_iff _).mpr hpk
      simp only [htb, ↓reduceIte, hih]
      omega

/-! ## Section 3: Binomial Coefficients and Central Binomial Bounds -/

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
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_mul_fact (n k : Nat) (hkn : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose_zero_right, fact, Nat.sub_zero, Nat.one_mul]
    | succ k =>
      by_cases hkn' : k = n
      · subst hkn'
        simp only [choose_self, Nat.sub_self, fact, Nat.one_mul, Nat.mul_one]
      · have hle1 : k ≤ n := by omega
        have hle2 : k + 1 ≤ n := by omega
        simp only [choose]
        have h1 := ih k hle1
        have h2 := ih (k + 1) hle2
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          have hf : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
          rw [← hsub] at hf; exact hf
        have hfact_k : fact (k + 1) = (k + 1) * fact k := rfl
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2, Nat.add_mul, Nat.add_mul]
        -- Term 1: choose n k * fact (k+1) * fact (n-k) = (k+1) * fact n
        have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          rw [hfact_k]
          have : choose n k * ((k + 1) * fact k) * fact (n - k)
              = (k + 1) * (choose n k * fact k * fact (n - k)) := by
            rw [Nat.mul_left_comm (choose n k) (k + 1) (fact k), Nat.mul_assoc, Nat.mul_assoc]
          rw [this, h1]
        -- Term 2: choose n (k+1) * fact (k+1) * fact (n-k) = (n-k) * fact n
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          rw [hfact_sub]
          have : choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1)))
              = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
            rw [Nat.mul_left_comm (choose n (k + 1) * fact (k + 1)) (n - k) (fact (n - (k + 1))),
                ← Nat.mul_assoc]
          rw [this, h2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem choose_succ_mul (n k : Nat) (hkn : k < n) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := choose_mul_fact n k (by omega)
  have h2 := choose_mul_fact n (k + 1) (by omega)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
    have hf : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
    rw [← hsub] at hf; exact hf
  have hfact_k : fact (k + 1) = (k + 1) * fact k := rfl
  have heq : (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1)))
      = (n - k) * choose n k * (fact k * fact (n - (k + 1))) := by
    have lhs : (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1)))
        = choose n (k + 1) * fact (k + 1) * fact (n - (k + 1)) := by
      rw [hfact_k]
      rw [Nat.mul_comm (k + 1) (choose n (k + 1))]
      rw [Nat.mul_assoc (choose n (k + 1)) (k + 1) _, ← Nat.mul_assoc (k + 1) (fact k) _]
      rw [← Nat.mul_assoc]
    have rhs : (n - k) * choose n k * (fact k * fact (n - (k + 1)))
        = choose n k * fact k * fact (n - k) := by
      rw [hfact_sub]
      rw [Nat.mul_comm (n - k) (choose n k)]
      rw [Nat.mul_assoc (choose n k) (n - k) _, Nat.mul_left_comm (n - k) (fact k) _]
      rw [← Nat.mul_assoc]
    rw [lhs, rhs, h1, h2]
  have hpos : 0 < fact k * fact (n - (k + 1)) :=
    Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))
  exact Nat.eq_of_mul_eq_mul_right hpos heq

theorem sum_choose (n : Nat) : natSum (n + 1) (fun k => choose n k) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : natSum (n + 2) (fun k => choose (n + 1) k)
        = natSum (n + 1) (fun k => choose n k) + natSum (n + 1) (fun k => choose n k) := by
      have hsplit : ∀ m, natSum (m + 1) (fun k => choose (n + 1) k)
          = natSum m (fun k => choose n k) + natSum (m + 1) (fun k => choose n k) := by
        intro m
        induction m with
        | zero => simp [natSum, choose]
        | succ m ihm =>
          simp only [natSum, choose] at ihm ⊢
          omega
      rw [hsplit (n + 1)]
      have h0 : natSum (n + 2) (fun k => choose n k) = natSum (n + 1) (fun k => choose n k) := by
        simp only [natSum, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]
      rw [h0]
    rw [hstep, ih, Nat.pow_succ]
    omega

theorem choose_le_two_pow (n k : Nat) : choose n k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · rw [← sum_choose n]
    exact le_natSum_of_lt (fun j => choose n j) (by omega)
  · rw [choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem choose_le_central (m k : Nat) (hk : k ≤ 2 * m) :
    choose (2 * m) k ≤ choose (2 * m) m := by
  by_cases hle : k ≤ m
  · -- upward induction from k to m
    have hup : ∀ d, k + d ≤ m → choose (2 * m) k ≤ choose (2 * m) (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        have hstep : choose (2 * m) (k + d) ≤ choose (2 * m) (k + d + 1) := by
          have hmul := choose_succ_mul (2 * m) (k + d) (by omega)
          have hcoef : k + d + 1 ≤ 2 * m - (k + d) := by omega
          have h1 : (k + d + 1) * choose (2 * m) (k + d) ≤ (2 * m - (k + d)) * choose (2 * m) (k + d) :=
            Nat.mul_le_mul_right _ hcoef
          rw [← hmul] at h1
          exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos _)
        exact Nat.le_trans (ih (by omega)) hstep
    have := hup (m - k) (by omega)
    have heq : k + (m - k) = m := by omega
    rw [heq] at this; exact this
  · -- downward induction from k to m
    have hdown : ∀ d, m + d ≤ 2 * m → choose (2 * m) (m + d) ≤ choose (2 * m) m := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ d ih =>
        intro hd
        have hstep : choose (2 * m) (m + d + 1) ≤ choose (2 * m) (m + d) := by
          have hmul := choose_succ_mul (2 * m) (m + d) (by omega)
          have hcoef : 2 * m - (m + d) ≤ m + d + 1 := by omega
          have h1 : (m + d + 1) * choose (2 * m) (m + d + 1) ≤ (m + d + 1) * choose (2 * m) (m + d) := by
            rw [hmul]; exact Nat.mul_le_mul_right _ hcoef
          exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos _)
        exact Nat.le_trans hstep (ih (by omega))
    have := hdown (k - m) (by omega)
    have heq : m + (k - m) = k := by omega
    rw [heq] at this; exact this

theorem four_pow_le_central_choose (m : Nat) :
    4 ^ m ≤ (2 * m + 1) * choose (2 * m) m := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, ih]
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]
      omega
  rw [h4, ← sum_choose (2 * m)]
  have hle := natSum_le_of_le (2 * m + 1) (fun k => choose (2 * m) k) (fun _ => choose (2 * m) m)
    (fun k hk => choose_le_central m k (by omega))
  rw [natSum_const] at hle
  exact hle

theorem pow_mul_fact_le_two_pow_mul_fact (r y : Nat) (h : 2 * r ≤ y) :
    y ^ r * fact (y - r) ≤ 2 ^ r * fact y := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : 2 * r ≤ y := by omega
    have hih := ih hr
    have hsub : y - r = (y - (r + 1)) + 1 := by omega
    have hfact_sub : fact (y - r) = (y - r) * fact (y - (r + 1)) := by
      have hf : fact ((y - (r + 1)) + 1) = ((y - (r + 1)) + 1) * fact (y - (r + 1)) := rfl
      rw [← hsub] at hf; exact hf
    have h2yr : y ≤ 2 * (y - r) := by omega
    calc
      y ^ (r + 1) * fact (y - (r + 1))
        = y ^ r * (y * fact (y - (r + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ y ^ r * (2 * (y - r) * fact (y - (r + 1))) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2yr)
      _ = 2 * (y ^ r * fact (y - r)) := by
          rw [hfact_sub, Nat.mul_assoc 2, Nat.mul_left_comm (y ^ r) 2]
      _ ≤ 2 * (2 ^ r * fact y) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ (r + 1) * fact y := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]

theorem pow_le_two_pow_mul_fact_mul_two_pow (r y : Nat) (h : 2 * r ≤ y) :
    y ^ r ≤ 2 ^ r * fact r * 2 ^ y := by
  have h1 := pow_mul_fact_le_two_pow_mul_fact r y h
  have h2 := choose_mul_fact y r (by omega)
  rw [← h2] at h1
  have h3 : y ^ r * fact (y - r) ≤ (2 ^ r * fact r * choose y r) * fact (y - r) := by
    have heq : 2 ^ r * (choose y r * fact r * fact (y - r))
        = (2 ^ r * fact r * choose y r) * fact (y - r) := by
      rw [Nat.mul_comm (choose y r) (fact r), Nat.mul_assoc (2 ^ r), Nat.mul_assoc (2 ^ r)]
    rw [← heq]; exact h1
  have h4 : y ^ r ≤ 2 ^ r * fact r * choose y r :=
    Nat.le_of_mul_le_mul_right h3 (fact_pos (y - r))
  exact Nat.le_trans h4 (Nat.mul_le_mul_left _ (choose_le_two_pow y r))

/-! ## Section 4: `p`-adic Valuation, Legendre's Formula, and Chebyshev-Erdős Bound -/

def vpAux (p n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if 2 ≤ p ∧ 1 ≤ n ∧ n % p == 0 then 1 + vpAux p (n / p) fuel else 0

def vp (p n : Nat) : Nat := vpAux p n n

theorem vpAux_eq (p n f1 f2 : Nat) (hp : 2 ≤ p) (hn1 : n ≤ f1) (hn2 : n ≤ f2) :
    vpAux p n f1 = vpAux p n f2 := by
  induction f1 generalizing n f2 with
  | zero =>
    have : n = 0 := by omega
    subst this
    cases f2 with
    | zero => rfl
    | succ f2 => simp [vpAux]
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have : n = 0 := by omega
      subst this; simp [vpAux]
    | succ f2 =>
      simp only [vpAux]
      split
      · rename_i hcond
        have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
        congr 1
        exact ih (n / p) f2 (by omega) (by omega)
      · rfl

theorem vp_eq_zero_of_not_dvd {p n : Nat} (_hp : 2 ≤ p) (h : ¬ (p ∣ n)) : vp p n = 0 := by
  unfold vp
  cases n with
  | zero => rfl
  | succ n =>
    simp only [vpAux]
    split
    · rename_i hc
      exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hc.2.2)) h
    · rfl

theorem vp_mul_self {p k : Nat} (hp : 2 ≤ p) (hk : 1 ≤ k) : vp p (p * k) = 1 + vp p k := by
  unfold vp
  have hpos : 1 ≤ p * k := Nat.mul_pos (by omega) hk
  have hmod : (p * k) % p = 0 := Nat.mul_mod_right p k
  have hdiv : (p * k) / p = k := Nat.mul_div_right k (by omega)
  have hlt : k ≤ p * k - 1 := by
    have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
    omega
  cases hpk : p * k with
  | zero => omega
  | succ m =>
    simp only [vpAux]
    have hc : 2 ≤ p ∧ 1 ≤ m + 1 ∧ ((m + 1) % p == 0) = true := by
      refine ⟨hp, Nat.succ_pos m, beq_iff_eq.mpr ?_⟩
      rw [← hpk]; exact hmod
    simp only [hc, and_self, ↓reduceIte]
    congr 1
    rw [← hpk, hdiv]
    exact vpAux_eq p k m k hp (by omega) (Nat.le_refl k)

theorem pow_vp_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) : p ^ vp p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · rcases hd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hn
        · exact h
      have hlt : k < p * k := by
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
        omega
      rw [vp_mul_self hp hk, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ p]
      exact Nat.mul_dvd_mul_left p (ih k hlt hk)
    · rw [vp_eq_zero_of_not_dvd hp hd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow_succ_vp_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) : ¬ (p ^ (vp p n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · rcases hd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hn
        · exact h
      have hlt : k < p * k := by
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
        omega
      rw [vp_mul_self hp hk]
      intro hbad
      have hpow : p ^ (1 + vp p k + 1) = p * p ^ (vp p k + 1) := by
        have : 1 + vp p k + 1 = (vp p k + 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hbad
      exact ih k hlt hk (Nat.dvd_of_mul_dvd_mul_left (by omega) hbad)
    · rw [vp_eq_zero_of_not_dvd hp hd]
      simpa using hd

theorem pow_dvd_iff_le_vp {p n e : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p ^ e ∣ n ↔ e ≤ vp p n := by
  constructor
  · intro hd
    apply Classical.byContradiction; intro hlt
    have hle : vp p n + 1 ≤ e := by omega
    have hd1 : p ^ (vp p n + 1) ∣ p ^ e := Nat.pow_dvd_pow p hle
    exact not_pow_succ_vp_dvd p n hp hn (Nat.dvd_trans hd1 hd)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_vp_dvd p n hp hn)

theorem vp_le_self (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) : vp p n ≤ n := by
  have hd := pow_vp_dvd p n hp hn
  have hle : p ^ vp p n ≤ n := Nat.le_of_dvd hn hd
  have hpow : ∀ e, e ≤ p ^ e := by
    intro e
    induction e with
    | zero => exact Nat.zero_le 1
    | succ e ih =>
      rw [Nat.pow_succ]
      have : 1 ≤ p ^ e := Nat.pow_pos (by omega)
      have : 2 * p ^ e ≤ p ^ e * p := by rw [Nat.mul_comm (p ^ e) p]; exact Nat.mul_le_mul_right _ hp
      omega
  exact Nat.le_trans (hpow (vp p n)) hle

theorem vp_mul {p a b : Nat} (hp : IsPrime p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vp p (a * b) = vp p a + vp p b := by
  have hp2 : 2 ≤ p := hp.1
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  apply Nat.le_antisymm
  · -- vp p (a * b) ≤ vp p a + vp p b
    apply Classical.byContradiction; intro hgt
    have hle : vp p a + vp p b + 1 ≤ vp p (a * b) := by omega
    have hd : p ^ (vp p a + vp p b + 1) ∣ a * b :=
      (pow_dvd_iff_le_vp hp2 hab).mpr hle
    rcases pow_vp_dvd p a hp2 ha with ⟨qa, hqa⟩
    rcases pow_vp_dvd p b hp2 hb with ⟨qb, hqb⟩
    have hna : ¬ (p ∣ qa) := by
      intro h
      rcases h with ⟨r, rfl⟩
      have : p ^ (vp p a + 1) ∣ a := ⟨r, by rw [Nat.pow_succ, Nat.mul_assoc, ← hqa]⟩
      exact not_pow_succ_vp_dvd p a hp2 ha this
    have hnb : ¬ (p ∣ qb) := by
      intro h
      rcases h with ⟨r, rfl⟩
      have : p ^ (vp p b + 1) ∣ b := ⟨r, by rw [Nat.pow_succ, Nat.mul_assoc, ← hqb]⟩
      exact not_pow_succ_vp_dvd p b hp2 hb this
    have hprod : a * b = p ^ (vp p a + vp p b) * (qa * qb) := by
      rw [Nat.pow_add]
      calc
        a * b = (p ^ vp p a * qa) * (p ^ vp p b * qb) := by rw [← hqa, ← hqb]
        _ = p ^ vp p a * (qa * (p ^ vp p b * qb)) := by rw [Nat.mul_assoc]
        _ = p ^ vp p a * (p ^ vp p b * (qa * qb)) := by rw [Nat.mul_left_comm qa (p ^ vp p b) qb]
        _ = p ^ vp p a * p ^ vp p b * (qa * qb) := by rw [← Nat.mul_assoc]
    have hd2 : p ^ (vp p a + vp p b) * p ∣ p ^ (vp p a + vp p b) * (qa * qb) := by
      rw [← Nat.pow_succ, ← hprod]; exact hd
    have hdp : p ∣ qa * qb :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega : 0 < p)) hd2
    rcases hp.dvd_mul hdp with h1 | h2
    · exact hna h1
    · exact hnb h2
  · -- vp p a + vp p b ≤ vp p (a * b)
    apply (pow_dvd_iff_le_vp hp2 hab).mp
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (pow_vp_dvd p a hp2 ha) (pow_vp_dvd p b hp2 hb)

theorem div_succ_eq (n d : Nat) (hd : 1 ≤ d) :
    (n + 1) / d = n / d + if d ∣ (n + 1) then 1 else 0 := by
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.div_add_mod (n + 1) d
  have hm1 : n % d < d := Nat.mod_lt n hd
  have hm2 : (n + 1) % d < d := Nat.mod_lt (n + 1) hd
  by_cases hdvd : d ∣ (n + 1)
  · simp only [hdvd, ↓reduceIte]
    have hmod0 : (n + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod0, Nat.add_zero] at h2
    have hq : d * ((n + 1) / d) = d * (n / d) + (n % d + 1) := by omega
    have hlt : n % d + 1 ≤ d := by omega
    have hge : d * (n / d + 1) ≤ d * ((n + 1) / d) := by
      apply Classical.byContradiction; intro hlt2
      have : (n + 1) / d ≤ n / d := by
        have := Nat.lt_of_not_ge hlt2
        have h3 : (n + 1) / d < n / d + 1 := Nat.lt_of_mul_lt_mul_left this
        omega
      have : d * ((n + 1) / d) ≤ d * (n / d) := Nat.mul_le_mul_left d this
      omega
    have hle : d * ((n + 1) / d) ≤ d * (n / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.le_antisymm hle hge)
  · simp only [hdvd, ↓reduceIte, Nat.add_zero]
    have hmodpos : 1 ≤ (n + 1) % d := by
      apply Classical.byContradiction; intro h0
      exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hge : d * (n / d) ≤ d * ((n + 1) / d) := Nat.mul_le_mul_left d (Nat.div_le_div_right (Nat.le_succ n))
    have hlt : d * ((n + 1) / d) < d * (n / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hlt' : (n + 1) / d < n / d + 1 := Nat.lt_of_mul_lt_mul_left hlt
    have hge' : n / d ≤ (n + 1) / d := Nat.div_le_div_right (Nat.le_succ n)
    omega

theorem natSum_indicator_le (M v : Nat) (hv : v ≤ M) :
    natSum M (fun j => if j + 1 ≤ v then 1 else 0) = v := by
  induction M generalizing v with
  | zero =>
    have : v = 0 := by omega
    subst this; rfl
  | succ M ih =>
    simp only [natSum]
    by_cases h : M + 1 ≤ v
    · have hveq : v = M + 1 := by omega
      subst hveq
      have heq : natSum M (fun j => if j + 1 ≤ M + 1 then 1 else 0)
          = natSum M (fun j => if j + 1 ≤ M then 1 else 0) := by
        have h1 : ∀ j, j < M → (if j + 1 ≤ M + 1 then 1 else 0) = (if j + 1 ≤ M then 1 else 0) := by
          intro j hj
          have hjm : j + 1 ≤ M := hj
          have hjm1 : j + 1 ≤ M + 1 := by omega
          simp [hjm, hjm1]
        exact Nat.le_antisymm
          (natSum_le_of_le M _ _ (fun j hj => by rw [h1 j hj]; exact Nat.le_refl _))
          (natSum_le_of_le M _ _ (fun j hj => by rw [h1 j hj]; exact Nat.le_refl _))
      rw [heq, ih M (Nat.le_refl M)]
      simp
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ih v (by omega)

theorem legendre_vp_fact {p : Nat} (hp : IsPrime p) (n : Nat) :
    vp p (fact n) = natSum n (fun j => n / p ^ (j + 1)) := by
  have hp2 : 2 ≤ p := hp.1
  induction n with
  | zero =>
    simp only [fact, natSum]
    exact vp_eq_zero_of_not_dvd hp2 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  | succ n ih =>
    simp only [fact]
    rw [vp_mul hp (Nat.succ_pos n) (fact_pos n), ih]
    -- Extend sum from n to n+1: term at j = n is n / p^(n+1) = 0
    have hzero : n / p ^ (n + 1) = 0 := by
      apply Nat.div_eq_of_lt
      have hpow : ∀ e, e < p ^ e := by
        intro e
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [Nat.pow_succ]
          have : 2 * p ^ e ≤ p ^ e * p := by rw [Nat.mul_comm (p ^ e) p]; exact Nat.mul_le_mul_right _ hp2
          omega
      exact Nat.lt_trans (Nat.lt_succ_self n) (hpow (n + 1))
    have hsplit : natSum (n + 1) (fun j => (n + 1) / p ^ (j + 1))
        = natSum (n + 1) (fun j => n / p ^ (j + 1))
          + natSum (n + 1) (fun j => if j + 1 ≤ vp p (n + 1) then 1 else 0) := by
      rw [← natSum_add]
      apply Nat.le_antisymm
      · apply natSum_le_of_le
        intro j _
        rw [div_succ_eq n (p ^ (j + 1)) (Nat.pow_pos (by omega))]
        have hiff := pow_dvd_iff_le_vp hp2 (Nat.succ_pos n) (e := j + 1)
        by_cases hd : p ^ (j + 1) ∣ (n + 1)
        · have hle := hiff.mp hd
          simp [hd, hle]
        · have hgt : ¬ (j + 1 ≤ vp p (n + 1)) := fun h => hd (hiff.mpr h)
          simp [hd, hgt]
      · apply natSum_le_of_le
        intro j _
        rw [div_succ_eq n (p ^ (j + 1)) (Nat.pow_pos (by omega))]
        have hiff := pow_dvd_iff_le_vp hp2 (Nat.succ_pos n) (e := j + 1)
        by_cases hd : p ^ (j + 1) ∣ (n + 1)
        · have hle := hiff.mp hd
          simp [hd, hle]
        · have hgt : ¬ (j + 1 ≤ vp p (n + 1)) := fun h => hd (hiff.mpr h)
          simp [hd, hgt]
    rw [hsplit, natSum_indicator_le (n + 1) (vp p (n + 1)) (vp_le_self p (n + 1) hp2 (Nat.succ_pos n))]
    simp only [natSum, hzero, Nat.add_zero]
    exact Nat.add_comm _ _

theorem two_mul_div_le (m d : Nat) : 2 * (m / d) ≤ (2 * m) / d ∧ (2 * m) / d ≤ 2 * (m / d) + 1 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have h1 := Nat.div_add_mod m d
    have h2 := Nat.div_add_mod (2 * m) d
    have hm1 : m % d < d := Nat.mod_lt m hdpos
    have hm2 : (2 * m) % d < d := Nat.mod_lt (2 * m) hdpos
    constructor
    · have hle : d * (2 * (m / d)) ≤ 2 * m := by
        have : d * (2 * (m / d)) = 2 * (d * (m / d)) := by rw [Nat.mul_left_comm]
        omega
      have hlt : d * (2 * (m / d)) < d * ((2 * m) / d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hlt' : 2 * (m / d) < (2 * m) / d + 1 := Nat.lt_of_mul_lt_mul_left hlt
      omega
    · have hlt : d * ((2 * m) / d) < d * (2 * (m / d) + 2) := by
        rw [Nat.mul_add]
        have heq1 : d * (2 * (m / d)) = 2 * (d * (m / d)) := by rw [Nat.mul_left_comm]
        have heq2 : d * 2 = 2 * d := Nat.mul_comm d 2
        omega
      have hlt' : (2 * m) / d < 2 * (m / d) + 2 := Nat.lt_of_mul_lt_mul_left hlt
      omega

theorem pow_vp_central_choose_le {p : Nat} (hp : IsPrime p) (m : Nat) (hm : 1 ≤ m) :
    p ^ vp p (choose (2 * m) m) ≤ 2 * m := by
  have hp2 : 2 ≤ p := hp.1
  have hcm_pos : 1 ≤ choose (2 * m) m := by
    have h4 := four_pow_le_central_choose m
    have h4pos : 1 ≤ 4 ^ m := Nat.pow_pos (by omega)
    rcases Nat.eq_zero_or_pos (choose (2 * m) m) with h0 | hpos
    · rw [h0, Nat.mul_zero] at h4; omega
    · exact hpos
  have hfact := choose_mul_fact (2 * m) m (by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hfact
  have hvp_eq : vp p (choose (2 * m) m) + 2 * vp p (fact m) = vp p (fact (2 * m)) := by
    have h1 : vp p (choose (2 * m) m * fact m * fact m) = vp p (fact (2 * m)) := by rw [hfact]
    rw [vp_mul hp (Nat.mul_pos hcm_pos (fact_pos m)) (fact_pos m),
        vp_mul hp hcm_pos (fact_pos m)] at h1
    omega
  rw [legendre_vp_fact hp m, legendre_vp_fact hp (2 * m)] at hvp_eq
  -- Extend m sum to 2*m sum (extra terms are 0 since j+1 > m implies p^(j+1) > m)
  have hpow_gt : ∀ e, e < p ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ e ihe =>
      rw [Nat.pow_succ]
      have : 2 * p ^ e ≤ p ^ e * p := by rw [Nat.mul_comm (p ^ e) p]; exact Nat.mul_le_mul_right _ hp2
      omega
  have hext : natSum (2 * m) (fun j => m / p ^ (j + 1)) = natSum m (fun j => m / p ^ (j + 1)) := by
    have haux : ∀ d, natSum (m + d) (fun j => m / p ^ (j + 1)) = natSum m (fun j => m / p ^ (j + 1)) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
        have h1 : m + (d + 1) = (m + d) + 1 := by omega
        rw [h1]
        simp only [natSum]
        have hdiv0 : m / p ^ (m + d + 1) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (by omega : m ≤ m + d + 1) (hpow_gt (m + d + 1)))
        rw [hdiv0, Nat.add_zero]
        exact ihd
    have heq : 2 * m = m + m := by omega
    rw [heq]; exact haux m
  rw [← hext] at hvp_eq
  -- Each term (2m)/p^(j+1) - 2*(m/p^(j+1)) ≤ (if p^(j+1) ≤ 2m then 1 else 0)
  have hsum_le : vp p (choose (2 * m) m)
      ≤ natSum (2 * m) (fun j => if p ^ (j + 1) ≤ 2 * m then 1 else 0) := by
    have h1 : natSum (2 * m) (fun j => (2 * m) / p ^ (j + 1))
        ≤ 2 * natSum (2 * m) (fun j => m / p ^ (j + 1))
          + natSum (2 * m) (fun j => if p ^ (j + 1) ≤ 2 * m then 1 else 0) := by
      rw [← natSum_mul_left, ← natSum_add]
      apply natSum_le_of_le
      intro j _
      by_cases hle : p ^ (j + 1) ≤ 2 * m
      · simp only [hle, ↓reduceIte]
        exact (two_mul_div_le m (p ^ (j + 1))).2
      · simp only [hle, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hle)]
        exact Nat.zero_le _
    omega
  -- Now prove: if e ≤ natSum M (fun j => if p^(j+1) ≤ B then 1 else 0) and 1 ≤ B, then p^e ≤ B
  have hcount_pow : ∀ M e, e ≤ natSum M (fun j => if p ^ (j + 1) ≤ 2 * m then 1 else 0) →
      p ^ e ≤ 2 * m := by
    intro M
    induction M with
    | zero =>
      intro e he
      simp [natSum] at he
      subst he; simp; omega
    | succ M ih =>
      intro e he
      simp only [natSum] at he
      by_cases hle : p ^ (M + 1) ≤ 2 * m
      · simp only [hle, ↓reduceIte] at he
        have hle_M : natSum M (fun j => if p ^ (j + 1) ≤ 2 * m then 1 else 0) ≤ M := by
          have := natSum_le_of_le M (fun j => if p ^ (j + 1) ≤ 2 * m then 1 else 0) (fun _ => 1)
            (fun j _ => by split <;> omega)
          rw [natSum_const] at this; omega
        have heM : e ≤ M + 1 := by omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) heM) hle
      · simp only [hle, ↓reduceIte, Nat.add_zero] at he
        exact ih e he
  exact hcount_pow (2 * m) (vp p (choose (2 * m) m)) hsum_le

/-! ### Prime Factorization Product -/

def prodPrimesUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | B + 1, f => prodPrimesUpTo B f * if isPrimeBool (B + 1) then f (B + 1) else 1

theorem prodPrimesUpTo_le (B C : Nat) (f : Nat → Nat)
    (hf : ∀ p, p ≤ B → IsPrime p → f p ≤ C) :
    prodPrimesUpTo B f ≤ C ^ primeCount B := by
  induction B with
  | zero => simp [prodPrimesUpTo, primeCount]
  | succ B ih =>
    simp only [prodPrimesUpTo, primeCount]
    by_cases hp : isPrimeBool (B + 1) = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul (ih (fun p hpB hpp => hf p (Nat.le_trans hpB (Nat.le_succ B)) hpp))
        (hf (B + 1) (Nat.le_refl _) ((isPrimeBool_iff _).mp hp))
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.add_zero]
      exact ih (fun p hpB hpp => hf p (Nat.le_trans hpB (Nat.le_succ B)) hpp)

theorem prodPrimesUpTo_one (B : Nat) : prodPrimesUpTo B (fun _ => 1) = 1 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [prodPrimesUpTo, ih, Nat.one_mul]
    split <;> rfl

theorem prodPrimesUpTo_congr (B : Nat) (f g : Nat → Nat)
    (h : ∀ p, p ≤ B → IsPrime p → f p = g p) :
    prodPrimesUpTo B f = prodPrimesUpTo B g := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [prodPrimesUpTo]
    rw [ih (fun p hpB hpp => h p (Nat.le_trans hpB (Nat.le_succ B)) hpp)]
    by_cases hp : isPrimeBool (B + 1) = true
    · simp only [hp, ↓reduceIte]
      rw [h (B + 1) (Nat.le_refl _) ((isPrimeBool_iff _).mp hp)]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]

theorem prodPrimesUpTo_mul_at (B q : Nat) (f g : Nat → Nat)
    (hqB : q ≤ B) (hqp : IsPrime q)
    (hfg_eq : ∀ p, p ≤ B → IsPrime p → p ≠ q → f p = g p)
    (hfg_q : f q = q * g q) :
    prodPrimesUpTo B f = q * prodPrimesUpTo B g := by
  induction B with
  | zero => have := hqp.1; omega
  | succ B ih =>
    simp only [prodPrimesUpTo]
    by_cases hqeq : q = B + 1
    · subst hqeq
      have htb : isPrimeBool (B + 1) = true := (isPrimeBool_iff (B + 1)).mpr hqp
      simp only [htb, ↓reduceIte]
      have hcongr := prodPrimesUpTo_congr B f g
        (fun p hpB hpp => hfg_eq p (Nat.le_trans hpB (Nat.le_succ B)) hpp (by omega))
      rw [hcongr, hfg_q, Nat.mul_left_comm]
    · have hqle : q ≤ B := by omega
      rw [ih hqle (fun p hpB hpp hneq => hfg_eq p (Nat.le_trans hpB (Nat.le_succ B)) hpp hneq)]
      by_cases hp : isPrimeBool (B + 1) = true
      · simp only [hp, ↓reduceIte]
        rw [hfg_eq (B + 1) (Nat.le_refl _) ((isPrimeBool_iff _).mp hp) (fun h => hqeq h.symm)]
        rw [Nat.mul_assoc]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]

theorem eq_prodPrimesUpTo (N B : Nat) (hN : 1 ≤ N)
    (hB : ∀ p, IsPrime p → p ∣ N → p ≤ B) :
    N = prodPrimesUpTo B (fun p => p ^ vp p N) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      symm
      rw [prodPrimesUpTo_congr B (fun p => p ^ vp p 1) (fun _ => 1)]
      · exact prodPrimesUpTo_one B
      · intro p _ hp
        rw [vp_eq_zero_of_not_dvd hp.1 (fun h => by have := Nat.le_of_dvd (by omega) h; have := hp.1; omega)]
        rfl
    · have hN2 : 2 ≤ N := by omega
      rcases exists_prime_dvd N hN2 with ⟨q, hqp, hqdvd⟩
      rcases hqdvd with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hN
        · exact h
      have hq2 : 2 ≤ q := hqp.1
      have hklt : k < q * k := by
        have : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq2
        omega
      have hkB : ∀ p, IsPrime p → p ∣ k → p ≤ B :=
        fun p hpp hpk => hB p hpp (Nat.dvd_trans hpk (Nat.dvd_mul_left k q))
      have hih := ih k hklt hk1 hkB
      have hqB : q ≤ B := hB q hqp (Nat.dvd_mul_right q k)
      have hmul := prodPrimesUpTo_mul_at B q
        (fun p => p ^ vp p (q * k)) (fun p => p ^ vp p k) hqB hqp
        (fun p _ hpp hneq => by
          rw [vp_mul hpp (by omega) hk1]
          have hvp0 : vp p q = 0 := vp_eq_zero_of_not_dvd hpp.1 (fun h => hneq (hpp.dvd_prime hqp h))
          rw [hvp0, Nat.zero_add])
        (by
          rw [vp_mul_self hq2 hk1, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ q])
      rw [hmul, ← hih]

theorem central_choose_le_pow_primeCount (m : Nat) (hm : 1 ≤ m) :
    choose (2 * m) m ≤ (2 * m) ^ primeCount (2 * m) := by
  have hcm_pos : 1 ≤ choose (2 * m) m := by
    have h4 := four_pow_le_central_choose m
    have h4pos : 1 ≤ 4 ^ m := Nat.pow_pos (by omega)
    rcases Nat.eq_zero_or_pos (choose (2 * m) m) with h0 | hpos
    · rw [h0, Nat.mul_zero] at h4; omega
    · exact hpos
  have hfact := choose_mul_fact (2 * m) m (by omega)
  have hB : ∀ p, IsPrime p → p ∣ choose (2 * m) m → p ≤ 2 * m := by
    intro p hp hd
    have hdf : p ∣ fact (2 * m) := by
      rw [← hfact]
      exact Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    exact hp.dvd_fact_le hdf
  rw [eq_prodPrimesUpTo (choose (2 * m) m) (2 * m) hcm_pos hB]
  exact prodPrimesUpTo_le (2 * m) (2 * m) (fun p => p ^ vp p (choose (2 * m) m))
    (fun p _ hp => pow_vp_central_choose_le hp m hm)

/-- Chebyshev-Erdős elementary upper bound on `p_n`: `2^{p_n - 1} ≤ p_n^n` for all `n ≥ 1`. -/
theorem chebyshev_nthPrime_bound (n : Nat) (hn : 1 ≤ n) :
    2 ^ (nthPrime n - 1) ≤ (nthPrime n) ^ n := by
  by_cases hn1 : n = 1
  · subst hn1; decide
  · have hn2 : 2 ≤ n := by omega
    have hodd := nthPrime_odd n hn2
    have hgt2 := nthPrime_gt_two n hn2
    let m := (nthPrime n - 1) / 2
    have hm1 : 1 ≤ m := by omega
    have hpn : nthPrime n = 2 * m + 1 := by omega
    have h2m : nthPrime n - 1 = 2 * m := by omega
    have hpc : primeCount (2 * m) = n - 1 := by
      rw [← h2m]; exact primeCount_nthPrime_pred n hn
    have h4 : 2 ^ (nthPrime n - 1) = 4 ^ m := by
      rw [h2m]
      clear hpn h2m hpc hodd hgt2
      induction m with
      | zero => rfl
      | succ m ih =>
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
        omega
    calc
      2 ^ (nthPrime n - 1)
        = 4 ^ m := h4
      _ ≤ (2 * m + 1) * choose (2 * m) m := four_pow_le_central_choose m
      _ ≤ (2 * m + 1) * (2 * m) ^ primeCount (2 * m) :=
          Nat.mul_le_mul_left _ (central_choose_le_pow_primeCount m hm1)
      _ ≤ (2 * m + 1) * (2 * m + 1) ^ primeCount (2 * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (2 * m + 1) ^ (primeCount (2 * m) + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
      _ = (nthPrime n) ^ n := by
          rw [← hpn, hpc, show n - 1 + 1 = n by omega]

/-! ## Section 5: Pure Integer Polynomial Upper Bound on `p_{n+1}` -/

theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have hlt : b < a := Nat.lt_of_not_ge hgt
  have hpow_lt : b ^ k < a ^ k := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Explicit constant `C(k)` such that `p_{n+1}^k ≤ C(k) * (n+1)^{k+1}` for all `n ≥ 1`. -/
def polyConst (k : Nat) : Nat :=
  2 ^ (2 * k + 2) * fact (k + 1) + (2 * (k + 1)) ^ k

theorem nthPrime_pow_le_polyConst (k n : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (nthPrime (n + 1)) ^ k ≤ polyConst k * (n + 1) ^ (k + 1) := by
  let p := nthPrime (n + 1)
  let d := n + 1
  have hd : 1 ≤ d := by omega
  have hcheb : 2 ^ (p - 1) ≤ p ^ d := chebyshev_nthPrime_bound (n + 1) (by omega)
  let y := (p - 1) / d
  have hdy_le : d * y ≤ p - 1 := Nat.mul_div_le (p - 1) d
  have hp_le : p ≤ d * (y + 1) := by
    have hdiv : d * y + (p - 1) % d = p - 1 := Nat.div_add_mod (p - 1) d
    have hmod : (p - 1) % d < d := Nat.mod_lt (p - 1) hd
    rw [Nat.mul_add, Nat.mul_one]
    have hp1 : 1 ≤ p := by have := nthPrime_ge_two (n + 1) (by omega); omega
    omega
  have h2y_le_p : 2 ^ y ≤ p := by
    apply nat_le_of_pow_le_pow hd
    rw [← Nat.pow_mul, Nat.mul_comm y d]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdy_le) hcheb
  have h2y_le : 2 ^ y ≤ d * (y + 1) := Nat.le_trans h2y_le_p hp_le
  by_cases hy : 2 * (k + 1) ≤ y
  · have hy1 : 1 ≤ y := by omega
    have hbin := pow_le_two_pow_mul_fact_mul_two_pow (k + 1) y hy
    have hstep1 : y ^ (k + 1) ≤ 2 ^ (k + 1) * fact (k + 1) * (d * (y + 1)) :=
      Nat.le_trans hbin (Nat.mul_le_mul_left _ h2y_le)
    have hy_add : y + 1 ≤ 2 * y := by omega
    have hstep2 : y ^ k * y ≤ (2 ^ (k + 2) * fact (k + 1) * d) * y := by
      calc
        y ^ k * y = y ^ (k + 1) := (Nat.pow_succ y k).symm
        _ ≤ 2 ^ (k + 1) * fact (k + 1) * (d * (2 * y)) :=
            Nat.le_trans hstep1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d hy_add))
        _ = (2 ^ (k + 2) * fact (k + 1) * d) * y := by
            have h2k : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
            rw [h2k]
            calc
              2 ^ (k + 1) * fact (k + 1) * (d * (2 * y))
                = 2 ^ (k + 1) * fact (k + 1) * (2 * (d * y)) := by rw [Nat.mul_left_comm d 2 y]
              _ = (2 ^ (k + 1) * fact (k + 1) * 2) * (d * y) := by rw [← Nat.mul_assoc]
              _ = (2 ^ (k + 1) * 2 * fact (k + 1)) * (d * y) := by
                  rw [Nat.mul_right_comm (2 ^ (k + 1)) (fact (k + 1)) 2]
              _ = (2 ^ (k + 1) * 2 * fact (k + 1) * d) * y := by rw [← Nat.mul_assoc]
    have hyk : y ^ k ≤ 2 ^ (k + 2) * fact (k + 1) * d :=
      Nat.le_of_mul_le_mul_right hstep2 hy1
    have hp_le2 : p ≤ 2 * d * y := by
      calc
        p ≤ d * (y + 1) := hp_le
        _ ≤ d * (2 * y) := Nat.mul_le_mul_left d hy_add
        _ = 2 * d * y := by rw [Nat.mul_left_comm d 2 y, Nat.mul_assoc]
    calc
      p ^ k ≤ (2 * d * y) ^ k := Nat.pow_le_pow_left hp_le2 k
      _ = 2 ^ k * d ^ k * y ^ k := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ 2 ^ k * d ^ k * (2 ^ (k + 2) * fact (k + 1) * d) := Nat.mul_le_mul_left _ hyk
      _ = 2 ^ (2 * k + 2) * fact (k + 1) * d ^ (k + 1) := by
          have h2exp : 2 ^ k * 2 ^ (k + 2) = 2 ^ (2 * k + 2) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [Nat.pow_succ d k]
          -- rearrange: (2^k * d^k) * ((2^(k+2) * fact(k+1)) * d)
          --          = (2^k * 2^(k+2)) * fact(k+1) * (d^k * d)
          rw [← h2exp]
          calc
            2 ^ k * d ^ k * (2 ^ (k + 2) * fact (k + 1) * d)
              = 2 ^ k * (d ^ k * (2 ^ (k + 2) * fact (k + 1) * d)) := by rw [Nat.mul_assoc]
            _ = 2 ^ k * (2 ^ (k + 2) * fact (k + 1) * (d ^ k * d)) := by
                congr 1
                rw [← Nat.mul_assoc (2 ^ (k + 2) * fact (k + 1)) (d ^ k) d]
                rw [Nat.mul_left_comm (d ^ k) (2 ^ (k + 2) * fact (k + 1)) d]
                rw [Nat.mul_assoc (2 ^ (k + 2) * fact (k + 1)) (d ^ k) d]
            _ = 2 ^ k * 2 ^ (k + 2) * fact (k + 1) * (d ^ k * d) := by
                rw [← Nat.mul_assoc (2 ^ k) (2 ^ (k + 2) * fact (k + 1)) (d ^ k * d)]
                rw [← Nat.mul_assoc (2 ^ k) (2 ^ (k + 2)) (fact (k + 1))]
      _ ≤ polyConst k * d ^ (k + 1) := by
          unfold polyConst
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hy_small : y + 1 ≤ 2 * (k + 1) := by omega
    have hp_le2 : p ≤ 2 * (k + 1) * d := by
      calc
        p ≤ d * (y + 1) := hp_le
        _ ≤ d * (2 * (k + 1)) := Nat.mul_le_mul_left d hy_small
        _ = 2 * (k + 1) * d := Nat.mul_comm _ _
    have hdk : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right hd (Nat.le_succ k)
    calc
      p ^ k ≤ (2 * (k + 1) * d) ^ k := Nat.pow_le_pow_left hp_le2 k
      _ = (2 * (k + 1)) ^ k * d ^ k := Nat.mul_pow _ _ _
      _ ≤ (2 * (k + 1)) ^ k * d ^ (k + 1) := Nat.mul_le_mul_left _ hdk
      _ ≤ polyConst k * d ^ (k + 1) := by
          unfold polyConst
          exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- Explicit threshold `N(k)` beyond which `k^k * p_{n+1}^{k-1} ≤ n^k`. -/
def thresholdOfNat (k : Nat) : Nat :=
  k ^ (k * k) * (polyConst k) ^ (k - 1) * 2 ^ (k * k - 1) + 1

theorem nthPrime_poly_bound (k : Nat) (hk : 2 ≤ k) :
    ∀ n, thresholdOfNat k ≤ n → k ^ k * (nthPrime (n + 1)) ^ (k - 1) ≤ n ^ k := by
  intro n hn
  have hn1 : 1 ≤ n := by unfold thresholdOfNat at hn; omega
  have hpk := nthPrime_pow_le_polyConst k n hk hn1
  have h1 : (nthPrime (n + 1)) ^ (k * (k - 1)) ≤ (polyConst k) ^ (k - 1) * (n + 1) ^ ((k + 1) * (k - 1)) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hpk (k - 1)
  have hexp : (k + 1) * (k - 1) = k * k - 1 := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h1 : (m + 1 + 1) * m = m * m + 2 * m := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      rw [h1, h2]
      omega
  rw [hexp] at h1
  have hd2n : n + 1 ≤ 2 * n := by omega
  have h2 : (n + 1) ^ (k * k - 1) ≤ 2 ^ (k * k - 1) * n ^ (k * k - 1) := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hd2n _
  apply nat_le_of_pow_le_pow (by omega : 1 ≤ k)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [Nat.mul_comm (k - 1) k]
  have h3 : k ^ (k * k) * (nthPrime (n + 1)) ^ (k * (k - 1))
      ≤ k ^ (k * k) * (polyConst k) ^ (k - 1) * 2 ^ (k * k - 1) * n ^ (k * k - 1) := by
    calc
      k ^ (k * k) * (nthPrime (n + 1)) ^ (k * (k - 1))
        ≤ k ^ (k * k) * ((polyConst k) ^ (k - 1) * (n + 1) ^ (k * k - 1)) :=
            Nat.mul_le_mul_left _ h1
      _ ≤ k ^ (k * k) * ((polyConst k) ^ (k - 1) * (2 ^ (k * k - 1) * n ^ (k * k - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = k ^ (k * k) * (polyConst k) ^ (k - 1) * 2 ^ (k * k - 1) * n ^ (k * k - 1) := by
            rw [← Nat.mul_assoc (k ^ (k * k)) ((polyConst k) ^ (k - 1)) _,
                ← Nat.mul_assoc (k ^ (k * k) * (polyConst k) ^ (k - 1)) (2 ^ (k * k - 1)) _]
  have hcoef : k ^ (k * k) * (polyConst k) ^ (k - 1) * 2 ^ (k * k - 1) ≤ n := by
    unfold thresholdOfNat at hn; omega
  have h4 : k ^ (k * k) * (polyConst k) ^ (k - 1) * 2 ^ (k * k - 1) * n ^ (k * k - 1)
      ≤ n * n ^ (k * k - 1) := Nat.mul_le_mul_right _ hcoef
  have h5 : n * n ^ (k * k - 1) = n ^ (k * k) := by
    have hk2 : 1 ≤ k * k := by
      have : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
      omega
    have heq : k * k = (k * k - 1) + 1 := by omega
    have hpow : n ^ ((k * k - 1) + 1) = n ^ (k * k - 1) * n := Nat.pow_succ n (k * k - 1)
    rw [← heq] at hpow
    rw [Nat.mul_comm, ← hpow]
  exact Nat.le_trans h3 (h5 ▸ h4)

/-! ## Section 6: Archimedean Linearly Ordered Field with Real Powers (`RealPowerModel`)
and Complete Resolution of Fourth Smarandache's Conjecture (11.1) and Subquestions (a), (b) -/

/-- Axiomatic interface for an Archimedean linearly ordered field `R` (such as `ℝ`)
equipped with real exponentiation `rpow x a = x^a` for `x > 0` and `a ∈ R`. -/
structure RealPowerModel (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  rpow : R → R → R
  -- Field axioms
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  -- Linear order axioms
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  -- Archimedean property: for every `a > 0`, some integer `k ≥ 2` satisfies `1 ≤ k * a`
  ofNat : Nat → R := fun n =>
    let rec go : Nat → R
      | 0 => zero
      | m + 1 => add (go m) one
    go n
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n, ofNat (n + 1) = add (ofNat n) one
  archimedean : ∀ a, lt zero a → ∃ k : Nat, 2 ≤ k ∧ le one (mul (ofNat k) a)
  -- Standard laws of real exponentiation `rpow x a = x^a` (for `x > 0`)
  rpow_pos : ∀ x a, lt zero x → lt zero (rpow x a)
  rpow_zero : ∀ x, lt zero x → rpow x zero = one
  rpow_one : ∀ x, lt zero x → rpow x one = x
  rpow_add : ∀ x a b, lt zero x → rpow x (add a b) = mul (rpow x a) (rpow x b)
  rpow_mul_base : ∀ x y a, lt zero x → lt zero y → rpow (mul x y) a = mul (rpow x a) (rpow y a)
  rpow_mono_exp : ∀ x a b, le one x → le a b → le (rpow x a) (rpow x b)

namespace RealPowerModel

variable {R : Type} (M : RealPowerModel R)

def sub (a b : R) : R := M.add a (M.neg b)

def npow (a : R) : Nat → R
  | 0 => M.one
  | n + 1 => M.mul (npow a n) a

theorem add_zero (a : R) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem mul_one (a : R) : M.mul a M.one = a := by
  rw [M.mul_comm, M.one_mul]

theorem right_distrib (a b c : R) : M.mul (M.add a b) c = M.add (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm, M.left_distrib, M.mul_comm c a, M.mul_comm c b]

theorem mul_zero (a : R) : M.mul a M.zero = M.zero := by
  have h : M.mul a (M.add M.zero M.zero) = M.mul a M.zero := by rw [M.zero_add]
  rw [M.left_distrib] at h
  have h2 : M.add (M.add (M.mul a M.zero) (M.mul a M.zero)) (M.neg (M.mul a M.zero))
      = M.add (M.mul a M.zero) (M.neg (M.mul a M.zero)) := congrArg (fun t => M.add t _) h
  rw [M.add_assoc, M.add_neg, M.add_zero] at h2
  exact h2

theorem zero_mul (a : R) : M.mul M.zero a = M.zero := by
  rw [M.mul_comm, M.mul_zero]

theorem neg_mul (a b : R) : M.mul (M.neg a) b = M.neg (M.mul a b) := by
  have h : M.add (M.mul a b) (M.mul (M.neg a) b) = M.zero := by
    rw [← M.right_distrib, M.add_neg, M.zero_mul]
  have h2 : M.add (M.neg (M.mul a b)) (M.add (M.mul a b) (M.mul (M.neg a) b))
      = M.add (M.neg (M.mul a b)) M.zero := congrArg (M.add _) h
  rw [← M.add_assoc, M.add_comm (M.neg _) (M.mul a b), M.add_neg, M.zero_add, M.add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : M.mul a (M.neg b) = M.neg (M.mul a b) := by
  rw [M.mul_comm, M.neg_mul, M.mul_comm]

theorem mul_sub (a b c : R) : M.mul a (M.sub b c) = M.sub (M.mul a b) (M.mul a c) := by
  unfold sub
  rw [M.left_distrib, M.mul_neg]

theorem sub_mul (a b c : R) : M.mul (M.sub a b) c = M.sub (M.mul a c) (M.mul b c) := by
  unfold sub
  rw [M.right_distrib, M.neg_mul]

theorem le_of_lt {a b : R} (h : M.lt a b) : M.le a b :=
  (M.lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt {a b : R} (h : M.lt a b) : ¬ M.le b a :=
  (M.lt_iff_le_not_le a b).mp h |>.2

theorem not_lt_of_le {a b : R} (h : M.le a b) : ¬ M.lt b a :=
  fun hlt => (M.lt_iff_le_not_le b a).mp hlt |>.2 h

theorem ne_of_lt {a b : R} (h : M.lt a b) : a ≠ b :=
  fun heq => by subst heq; exact (M.lt_iff_le_not_le a a).mp h |>.2 (M.le_refl a)

theorem add_le_add_right {a b : R} (c : R) (h : M.le a b) : M.le (M.add a c) (M.add b c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : M.le a b) (h2 : M.le c d) :
    M.le (M.add a c) (M.add b d) :=
  M.le_trans _ _ _ (M.add_le_add_right c h1) (M.add_le_add_left c d b h2)

theorem sub_nonneg_of_le {a b : R} (h : M.le a b) : M.le M.zero (M.sub b a) := by
  unfold sub
  have h1 := M.add_le_add_right (M.neg a) h
  rw [M.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : M.le M.zero (M.sub b a)) : M.le a b := by
  unfold sub at h
  have h1 := M.add_le_add_right a h
  rw [M.zero_add, M.add_assoc, M.add_comm (M.neg a) a, M.add_neg, M.add_zero] at h1
  exact h1

theorem sub_nonpos_of_le {a b : R} (h : M.le a b) : M.le (M.sub a b) M.zero := by
  unfold sub
  have h1 := M.add_le_add_right (M.neg b) h
  rw [M.add_neg] at h1
  exact h1

theorem lt_of_le_of_lt {a b c : R} (h1 : M.le a b) (h2 : M.lt b c) : M.lt a c := by
  rw [M.lt_iff_le_not_le] at h2 ⊢
  exact ⟨M.le_trans _ _ _ h1 h2.1, fun hca => h2.2 (M.le_trans _ _ _ hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : M.lt a b) (h2 : M.le b c) : M.lt a c := by
  rw [M.lt_iff_le_not_le] at h1 ⊢
  exact ⟨M.le_trans _ _ _ h1.1 h2, fun hca => h1.2 (M.le_trans _ _ _ h2 hca)⟩

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : M.le M.zero c) (h : M.le a b) :
    M.le (M.mul c a) (M.mul c b) := by
  apply M.le_of_sub_nonneg
  rw [← M.mul_sub]
  exact M.mul_nonneg c (M.sub b a) hc (M.sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : M.le M.zero c) (h : M.le a b) :
    M.le (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_le_mul_of_nonneg_left hc h

theorem mul_le_mul {a b c d : R} (hab : M.le a b) (hcd : M.le c d)
    (hc0 : M.le M.zero c) (hb0 : M.le M.zero b) :
    M.le (M.mul a c) (M.mul b d) :=
  M.le_trans _ _ _ (M.mul_le_mul_of_nonneg_right hc0 hab) (M.mul_le_mul_of_nonneg_left hb0 hcd)

theorem inv_pos {a : R} (ha : M.lt M.zero a) : M.lt M.zero (M.inv a) := by
  rcases M.le_total M.zero (M.inv a) with hle | hge
  · rw [M.lt_iff_le_not_le]
    refine ⟨hle, fun hge' => ?_⟩
    have hmul : M.le (M.mul a (M.inv a)) M.zero := by
      have := M.mul_le_mul_of_nonneg_left (M.le_of_lt ha) hge'
      rw [M.mul_zero] at this; exact this
    rw [M.mul_inv a (M.ne_of_lt ha).symm] at hmul
    exact M.not_le_of_lt M.zero_lt_one hmul
  · exfalso
    have hmul : M.le (M.mul a (M.inv a)) M.zero := by
      have := M.mul_le_mul_of_nonneg_left (M.le_of_lt ha) hge
      rw [M.mul_zero] at this; exact this
    rw [M.mul_inv a (M.ne_of_lt ha).symm] at hmul
    exact M.not_le_of_lt M.zero_lt_one hmul

theorem ofNat_one : M.ofNat 1 = M.one := by
  rw [M.ofNat_succ, M.ofNat_zero, M.zero_add]

theorem ofNat_add (a b : Nat) : M.ofNat (a + b) = M.add (M.ofNat a) (M.ofNat b) := by
  induction b with
  | zero => rw [Nat.add_zero, M.ofNat_zero, M.add_zero]
  | succ b ih => rw [Nat.add_succ, M.ofNat_succ, M.ofNat_succ, ih, M.add_assoc]

theorem ofNat_mul (a b : Nat) : M.ofNat (a * b) = M.mul (M.ofNat a) (M.ofNat b) := by
  induction b with
  | zero => rw [Nat.mul_zero, M.ofNat_zero, M.mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, M.ofNat_add, M.ofNat_succ, M.left_distrib, M.mul_one, ih]

theorem ofNat_pow (a k : Nat) : M.ofNat (a ^ k) = M.npow (M.ofNat a) k := by
  induction k with
  | zero => rw [Nat.pow_zero, M.ofNat_one]; rfl
  | succ k ih => rw [Nat.pow_succ, M.ofNat_mul, ih]; rfl

theorem ofNat_mono {a b : Nat} (h : a ≤ b) : M.le (M.ofNat a) (M.ofNat b) := by
  have heq : b = a + (b - a) := by omega
  rw [heq, M.ofNat_add]
  have hnonneg : ∀ m, M.le M.zero (M.ofNat m) := by
    intro m
    induction m with
    | zero => rw [M.ofNat_zero]; exact M.le_refl _
    | succ m ih =>
      rw [M.ofNat_succ]
      have := M.add_le_add ih (M.le_of_lt M.zero_lt_one)
      rw [M.zero_add] at this; exact this
  have := M.add_le_add_left M.zero (M.ofNat (b - a)) (M.ofNat a) (hnonneg (b - a))
  rw [M.add_zero] at this; exact this

theorem ofNat_pos {n : Nat} (hn : 1 ≤ n) : M.lt M.zero (M.ofNat n) := by
  exact M.lt_of_lt_of_le M.zero_lt_one (by rw [← M.ofNat_one]; exact M.ofNat_mono hn)

theorem npow_nonneg {a : R} (ha : M.le M.zero a) (k : Nat) : M.le M.zero (M.npow a k) := by
  induction k with
  | zero => exact M.le_of_lt M.zero_lt_one
  | succ k ih => exact M.mul_nonneg _ _ ih ha

theorem npow_mono {a b : R} (ha : M.le M.zero a) (h : M.le a b) (k : Nat) :
    M.le (M.npow a k) (M.npow b k) := by
  induction k with
  | zero => exact M.le_refl _
  | succ k ih =>
    have hb : M.le M.zero b := M.le_trans _ _ _ ha h
    exact M.mul_le_mul ih h ha (M.npow_nonneg hb k)

theorem npow_mul (a b : R) (k : Nat) : M.npow (M.mul a b) k = M.mul (M.npow a k) (M.npow b k) := by
  induction k with
  | zero => simp [npow, M.one_mul]
  | succ k ih =>
    simp only [npow, ih]
    rw [M.mul_assoc (M.npow a k) (M.npow b k) (M.mul a b)]
    rw [← M.mul_assoc (M.npow b k) a b, M.mul_comm (M.npow b k) a, M.mul_assoc a (M.npow b k) b]
    rw [← M.mul_assoc (M.npow a k) a _]

theorem npow_add (a : R) (p q : Nat) :
    M.npow a (p + q) = M.mul (M.npow a p) (M.npow a q) := by
  induction q with
  | zero => simp [npow, M.mul_one]
  | succ q ih =>
    rw [Nat.add_succ]
    simp only [npow, ih, M.mul_assoc]

theorem npow_npow (a : R) (m n : Nat) : M.npow (M.npow a m) n = M.npow a (m * n) := by
  induction n with
  | zero => simp [npow]
  | succ n ih =>
    simp only [npow, ih, Nat.mul_succ]
    exact (M.npow_add a (m * n) m).symm

theorem le_of_npow_le_npow {a b : R} (_ha : M.le M.zero a) (hb : M.le M.zero b)
    {k : Nat} (hk : 1 ≤ k) (h : M.le (M.npow a k) (M.npow b k)) : M.le a b := by
  rcases M.le_total a b with hle | hge
  · exact hle
  · -- Suppose b ≤ a; if b < a then b^k < a^k, contradiction.
    apply Classical.byContradiction; intro hnot
    have hlt : M.lt b a := (M.lt_iff_le_not_le b a).mpr ⟨hge, hnot⟩
    have hpow_lt : ∀ m, 1 ≤ m → M.lt (M.npow b m) (M.npow a m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm0 : m = 0
        · subst hm0; simpa [npow, M.one_mul] using hlt
        · have h1 := ihm (by omega)
          have hba : M.lt M.zero a := M.lt_of_le_of_lt hb hlt
          -- b^(m+1) = b^m * b ≤ b^m * a < a^m * a
          have hle1 : M.le (M.mul (M.npow b m) b) (M.mul (M.npow b m) a) :=
            M.mul_le_mul_of_nonneg_left (M.npow_nonneg hb m) hge
          have hlt2 : M.lt (M.mul (M.npow b m) a) (M.mul (M.npow a m) a) := by
            have hdiff : M.lt M.zero (M.sub (M.npow a m) (M.npow b m)) := by
              rw [M.lt_iff_le_not_le]
              refine ⟨M.sub_nonneg_of_le (M.le_of_lt h1), fun hle0 => ?_⟩
              exact M.not_le_of_lt h1 (M.le_of_sub_nonneg (by
                have h2 := M.add_le_add_right (M.npow b m) hle0
                unfold sub at h2
                rw [M.zero_add, M.add_assoc, M.add_comm (M.neg _) _, M.add_neg, M.add_zero] at h2
                exact M.sub_nonneg_of_le h2))
            have hpos := M.mul_pos _ _ hdiff hba
            rw [M.sub_mul] at hpos
            rw [M.lt_iff_le_not_le] at hpos ⊢
            refine ⟨M.le_of_sub_nonneg hpos.1, fun hrev => hpos.2 (M.sub_nonpos_of_le hrev)⟩
          exact M.lt_of_le_of_lt hle1 hlt2
    exact M.not_le_of_lt (hpow_lt k hk) h

theorem npow_rpow (x a : R) (hx : M.lt M.zero x) (k : Nat) :
    M.npow (M.rpow x a) k = M.rpow x (M.mul (M.ofNat k) a) := by
  induction k with
  | zero =>
    simp only [npow, M.ofNat_zero, M.zero_mul]
    exact (M.rpow_zero x hx).symm
  | succ k ih =>
    simp only [npow, ih, M.ofNat_succ, M.right_distrib, M.one_mul]
    exact (M.rpow_add x _ _ hx).symm

/-- Key algebraic identity: `B^k - A^k ≤ k * B^{k-1} * (B - A)` for `0 ≤ A ≤ B` and `k ≥ 1`. -/
theorem npow_sub_le {A B : R} (hA : M.le M.zero A) (hAB : M.le A B) (k : Nat) (hk : 1 ≤ k) :
    M.le (M.sub (M.npow B k) (M.npow A k))
         (M.mul (M.mul (M.ofNat k) (M.npow B (k - 1))) (M.sub B A)) := by
  have hB : M.le M.zero B := M.le_trans _ _ _ hA hAB
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [npow, Nat.sub_self, M.one_mul, M.ofNat_one]
      exact M.le_refl _
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      -- B^(k+1) - A^(k+1) = (B^k - A^k) * B + A^k * (B - A)
      have hdecomp : M.sub (M.npow B (k + 1)) (M.npow A (k + 1))
          = M.add (M.mul (M.sub (M.npow B k) (M.npow A k)) B)
                  (M.mul (M.npow A k) (M.sub B A)) := by
        simp only [npow]
        rw [M.sub_mul, M.mul_sub]
        unfold sub
        rw [M.add_assoc, ← M.add_assoc (M.neg (M.mul (M.npow A k) B)),
            M.add_comm (M.neg _) (M.mul (M.npow A k) B), M.add_neg, M.zero_add]
      rw [hdecomp]
      have hterm1 : M.le (M.mul (M.sub (M.npow B k) (M.npow A k)) B)
          (M.mul (M.mul (M.ofNat k) (M.npow B k)) (M.sub B A)) := by
        have h1 := M.mul_le_mul_of_nonneg_right hB hih
        have heq : M.mul (M.mul (M.mul (M.ofNat k) (M.npow B (k - 1))) (M.sub B A)) B
            = M.mul (M.mul (M.ofNat k) (M.npow B k)) (M.sub B A) := by
          have hksub : k = (k - 1) + 1 := by omega
          have hBk : M.npow B k = M.mul (M.npow B (k - 1)) B := by
            have h : M.npow B ((k - 1) + 1) = M.mul (M.npow B (k - 1)) B := rfl
            rw [← hksub] at h; exact h
          rw [hBk]
          rw [M.mul_assoc (M.mul (M.ofNat k) (M.npow B (k - 1))) (M.sub B A) B]
          rw [M.mul_comm (M.sub B A) B]
          rw [← M.mul_assoc (M.mul (M.ofNat k) (M.npow B (k - 1))) B (M.sub B A)]
          rw [M.mul_assoc (M.ofNat k) (M.npow B (k - 1)) B]
        rw [← heq]; exact h1
      have hterm2 : M.le (M.mul (M.npow A k) (M.sub B A))
          (M.mul (M.npow B k) (M.sub B A)) :=
        M.mul_le_mul_of_nonneg_right (M.sub_nonneg_of_le hAB) (M.npow_mono hA hAB k)
      have hsum := M.add_le_add hterm1 hterm2
      have hsub_eq : k + 1 - 1 = k := by omega
      rw [hsub_eq, M.ofNat_succ, M.right_distrib, M.one_mul, M.right_distrib]
      exact hsum

/-- Monotonicity of `a ↦ B^a - A^a` in `a` for `1 ≤ A ≤ B` and `0 ≤ b ≤ a`. -/
theorem rpow_sub_mono_exp {A B a b : R} (hA1 : M.le M.one A) (hAB : M.le A B)
    (hb0 : M.le M.zero b) (hba : M.le b a) :
    M.le (M.sub (M.rpow B b) (M.rpow A b)) (M.sub (M.rpow B a) (M.rpow A a)) := by
  have hApos : M.lt M.zero A := M.lt_of_lt_of_le M.zero_lt_one hA1
  have hBpos : M.lt M.zero B := M.lt_of_lt_of_le hApos hAB
  have hAinv_pos : M.lt M.zero (M.inv A) := M.inv_pos hApos
  let r := M.mul B (M.inv A)
  have hrpos : M.lt M.zero r := M.mul_pos B (M.inv A) hBpos hAinv_pos
  have hr1 : M.le M.one r := by
    have := M.mul_le_mul_of_nonneg_right (M.le_of_lt hAinv_pos) hAB
    rw [M.mul_inv A (M.ne_of_lt hApos).symm] at this
    exact this
  have hB_eq : B = M.mul A r := by
    show B = M.mul A (M.mul B (M.inv A))
    rw [M.mul_comm B (M.inv A), ← M.mul_assoc, M.mul_inv A (M.ne_of_lt hApos).symm, M.one_mul]
  have hfactor : ∀ t, M.sub (M.rpow B t) (M.rpow A t)
      = M.mul (M.rpow A t) (M.sub (M.rpow r t) M.one) := by
    intro t
    rw [hB_eq, M.rpow_mul_base A r t hApos hrpos, M.mul_sub, M.mul_one]
  rw [hfactor b, hfactor a]
  have h1 : M.le (M.rpow A b) (M.rpow A a) := M.rpow_mono_exp A b a hA1 hba
  have h2 : M.le (M.rpow r b) (M.rpow r a) := M.rpow_mono_exp r b a hr1 hba
  have h3 : M.le M.one (M.rpow r b) := by
    rw [← M.rpow_zero r hrpos]; exact M.rpow_mono_exp r M.zero b hr1 hb0
  have hsub_le : M.le (M.sub (M.rpow r b) M.one) (M.sub (M.rpow r a) M.one) := by
    unfold sub; exact M.add_le_add_right (M.neg M.one) h2
  exact M.mul_le_mul h1 hsub_le (M.sub_nonneg_of_le h3) (M.le_of_lt (M.rpow_pos A a hApos))

/-- **Main Theorem 1 (Unconditional Lower Bound for Every `a > 0`):**
For every `a > 0` in `R`, there exists an explicit threshold `N ≥ 1` such that for ALL `n ≥ N`,
  `1 / n ≤ (p_{n+1})^a - (p_n)^a`,
and in particular `(p_{n+1})^a - (p_n)^a < 1 / n` is FALSE for every `n ≥ N`. -/
theorem fourth_smarandache_lower_bound (a : R) (ha : M.lt M.zero a) :
    ∃ N : Nat, 1 ≤ N ∧ ∀ n, N ≤ n →
      M.le (M.inv (M.ofNat n))
           (M.sub (M.rpow (M.ofNat (nthPrime (n + 1))) a)
                  (M.rpow (M.ofNat (nthPrime n)) a)) := by
  rcases M.archimedean a ha with ⟨k, hk2, hka⟩
  refine ⟨thresholdOfNat k, by unfold thresholdOfNat; omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by unfold thresholdOfNat at hn; omega
  have hpoly : k ^ k * (nthPrime (n + 1)) ^ (k - 1) ≤ n ^ k :=
    nthPrime_poly_bound k hk2 n hn
  have hkpos : M.lt M.zero (M.ofNat k) := M.ofNat_pos (by omega)
  have hnpos : M.lt M.zero (M.ofNat n) := M.ofNat_pos hn1
  let b := M.inv (M.ofNat k)
  have hbpos : M.lt M.zero b := M.inv_pos hkpos
  have hba : M.le b a := by
    have := M.mul_le_mul_of_nonneg_left (M.le_of_lt hbpos) hka
    rw [M.mul_one, ← M.mul_assoc, M.mul_comm b (M.ofNat k),
        M.mul_inv (M.ofNat k) (M.ne_of_lt hkpos).symm, M.one_mul] at this
    exact this
  let pn := M.ofNat (nthPrime n)
  let pn1 := M.ofNat (nthPrime (n + 1))
  have hpn_ge1 : M.le M.one pn := by
    rw [← M.ofNat_one]; exact M.ofNat_mono (by have := nthPrime_ge_two n hn1; omega)
  have hpn_pos : M.lt M.zero pn := M.lt_of_lt_of_le M.zero_lt_one hpn_ge1
  have hpn_lt : nthPrime n < nthPrime (n + 1) := nthPrime_strictMono n hn1
  have hpn_le : M.le pn pn1 := M.ofNat_mono (Nat.le_of_lt hpn_lt)
  have hpn1_pos : M.lt M.zero pn1 := M.lt_of_lt_of_le hpn_pos hpn_le
  let A := M.rpow pn b
  let B := M.rpow pn1 b
  have hApos : M.lt M.zero A := M.rpow_pos pn b hpn_pos
  have hBpos : M.lt M.zero B := M.rpow_pos pn1 b hpn1_pos
  have hAk : M.npow A k = pn := by
    rw [M.npow_rpow pn b hpn_pos k, M.mul_inv (M.ofNat k) (M.ne_of_lt hkpos).symm, M.rpow_one pn hpn_pos]
  have hBk : M.npow B k = pn1 := by
    rw [M.npow_rpow pn1 b hpn1_pos k, M.mul_inv (M.ofNat k) (M.ne_of_lt hkpos).symm, M.rpow_one pn1 hpn1_pos]
  have hAB : M.le A B := by
    apply M.le_of_npow_le_npow (M.le_of_lt hApos) (M.le_of_lt hBpos) (by omega : 1 ≤ k)
    rw [hAk, hBk]; exact hpn_le
  -- Step 1: 1 ≤ pn1 - pn = B^k - A^k ≤ k * B^{k-1} * (B - A)
  have hgap : M.le M.one (M.sub pn1 pn) := by
    have hnat : nthPrime n + 1 ≤ nthPrime (n + 1) := hpn_lt
    have h1 := M.ofNat_mono hnat
    rw [M.ofNat_succ] at h1
    apply M.le_of_sub_nonneg
    have h2 := M.sub_nonneg_of_le h1
    have heq : M.sub (M.sub pn1 pn) M.one = M.sub pn1 (M.add pn M.one) := by
      unfold sub
      have hneg : M.neg (M.add pn M.one) = M.add (M.neg pn) (M.neg M.one) := by
        have hz : M.add (M.add pn M.one) (M.add (M.neg pn) (M.neg M.one)) = M.zero := by
          rw [M.add_assoc pn M.one _, ← M.add_assoc M.one (M.neg pn) _,
              M.add_comm M.one (M.neg pn), M.add_assoc (M.neg pn) M.one _,
              M.add_neg M.one, M.add_zero, M.add_neg]
        have h3 := congrArg (M.add (M.neg (M.add pn M.one))) hz
        rw [← M.add_assoc, M.add_comm (M.neg _) (M.add pn M.one), M.add_neg, M.zero_add, M.add_zero] at h3
        exact h3.symm
      rw [hneg, M.add_assoc]
    rw [heq]; exact h2
  have hstep1 : M.le M.one (M.mul (M.mul (M.ofNat k) (M.npow B (k - 1))) (M.sub B A)) := by
    have h2 := M.npow_sub_le (M.le_of_lt hApos) hAB k (by omega)
    rw [hAk, hBk] at h2
    exact M.le_trans _ _ _ hgap h2
  -- Step 2: k * B^{k-1} ≤ n (taking k-th roots of `k^k * p_{n+1}^{k-1} ≤ n^k`)
  have hstep2 : M.le (M.mul (M.ofNat k) (M.npow B (k - 1))) (M.ofNat n) := by
    apply M.le_of_npow_le_npow
      (M.mul_nonneg _ _ (M.le_of_lt hkpos) (M.npow_nonneg (M.le_of_lt hBpos) (k - 1)))
      (M.le_of_lt hnpos) (by omega : 1 ≤ k)
    rw [M.npow_mul, M.npow_npow, Nat.mul_comm (k - 1) k, ← M.npow_npow, hBk]
    rw [← M.ofNat_pow, ← M.ofNat_pow, ← M.ofNat_mul, ← M.ofNat_pow]
    exact M.ofNat_mono hpoly
  -- Step 3: 1 ≤ n * (B - A), hence 1/n ≤ B - A ≤ p_{n+1}^a - p_n^a
  have hstep3 : M.le M.one (M.mul (M.ofNat n) (M.sub B A)) :=
    M.le_trans _ _ _ hstep1 (M.mul_le_mul_of_nonneg_right (M.sub_nonneg_of_le hAB) hstep2)
  have hstep4 : M.le (M.inv (M.ofNat n)) (M.sub B A) := by
    have := M.mul_le_mul_of_nonneg_left (M.le_of_lt (M.inv_pos hnpos)) hstep3
    rw [M.mul_one, ← M.mul_assoc, M.mul_comm (M.inv (M.ofNat n)) (M.ofNat n),
        M.mul_inv (M.ofNat n) (M.ne_of_lt hnpos).symm, M.one_mul] at this
    exact this
  have hmono := M.rpow_sub_mono_exp hpn_ge1 hpn_le (M.le_of_lt hbpos) hba
  exact M.le_trans _ _ _ hstep4 hmono

/-- **Main Theorem 2 (Disproof of Fourth Smarandache's Conjecture (11.1) and Subquestion (a)):**
For EVERY `a > 0` in `R` (covering all `0 < a < a_0` and all `a_0 < a < 1`), it is FALSE that
`(p_{n+1})^a - (p_n)^a < 1 / n` holds for infinitely many `n`. -/
theorem fourth_smarandache_disproved (a : R) (ha : M.lt M.zero a) :
    ¬ (∀ N : Nat, ∃ n, N ≤ n ∧ 1 ≤ n ∧
        M.lt (M.sub (M.rpow (M.ofNat (nthPrime (n + 1))) a)
                    (M.rpow (M.ofNat (nthPrime n)) a))
             (M.inv (M.ofNat n))) := by
  intro hinf
  rcases M.fourth_smarandache_lower_bound a ha with ⟨N, _, hN⟩
  rcases hinf N with ⟨n, hn, _, hlt⟩
  exact M.not_lt_of_le (hN n hn) hlt

/-- **Main Theorem 3 (Disproof of Subquestion (b)):**
For EVERY `a > 0` in `R`, there is NO rank `n_0` such that `(p_{n+1})^a - (p_n)^a < 1 / n`
holds for all `n ≥ n_0`. (Refutes Section 11(b) of arXiv:1605.01722v5.) -/
theorem fourth_smarandache_part_b_disproved (a : R) (ha : M.lt M.zero a) :
    ¬ (∃ n0 : Nat, ∀ n, n0 ≤ n → 1 ≤ n →
        M.lt (M.sub (M.rpow (M.ofNat (nthPrime (n + 1))) a)
                    (M.rpow (M.ofNat (nthPrime n)) a))
             (M.inv (M.ofNat n))) := by
  rintro ⟨n0, hn0⟩
  rcases M.fourth_smarandache_lower_bound a ha with ⟨N, hN1, hN⟩
  let n := max n0 N
  have h1 : n0 ≤ n := Nat.le_max_left n0 N
  have h2 : N ≤ n := Nat.le_max_right n0 N
  have h3 : 1 ≤ n := Nat.le_trans hN1 h2
  exact M.not_lt_of_le (hN n h2) (hn0 n h1 h3)

/-- **Main Theorem 4 (Complete Classification — Nonpositive Regime `a ≤ 0`):**
For EVERY `a ≤ 0` in `R` and EVERY `n ≥ 1`, `(p_{n+1})^a - (p_n)^a < 1 / n` holds trivially. -/
theorem fourth_smarandache_nonpositive_trivial (a : R) (ha : M.le a M.zero) (n : Nat) (hn : 1 ≤ n) :
    M.lt (M.sub (M.rpow (M.ofNat (nthPrime (n + 1))) a)
                (M.rpow (M.ofNat (nthPrime n)) a))
         (M.inv (M.ofNat n)) := by
  let pn := M.ofNat (nthPrime n)
  let pn1 := M.ofNat (nthPrime (n + 1))
  have hpn_ge1 : M.le M.one pn := by
    rw [← M.ofNat_one]; exact M.ofNat_mono (by have := nthPrime_ge_two n hn; omega)
  have hpn_pos : M.lt M.zero pn := M.lt_of_lt_of_le M.zero_lt_one hpn_ge1
  have hpn_le : M.le pn pn1 := M.ofNat_mono (Nat.le_of_lt (nthPrime_strictMono n hn))
  have hpn1_pos : M.lt M.zero pn1 := M.lt_of_lt_of_le hpn_pos hpn_le
  have hAinv_pos : M.lt M.zero (M.inv pn) := M.inv_pos hpn_pos
  let r := M.mul pn1 (M.inv pn)
  have hrpos : M.lt M.zero r := M.mul_pos pn1 (M.inv pn) hpn1_pos hAinv_pos
  have hr1 : M.le M.one r := by
    have := M.mul_le_mul_of_nonneg_right (M.le_of_lt hAinv_pos) hpn_le
    rw [M.mul_inv pn (M.ne_of_lt hpn_pos).symm] at this
    exact this
  have hpn1_eq : pn1 = M.mul pn r := by
    show pn1 = M.mul pn (M.mul pn1 (M.inv pn))
    rw [M.mul_comm pn1 (M.inv pn), ← M.mul_assoc, M.mul_inv pn (M.ne_of_lt hpn_pos).symm, M.one_mul]
  have hra : M.le (M.rpow r a) M.one := by
    rw [← M.rpow_zero r hrpos]; exact M.rpow_mono_exp r a M.zero hr1 ha
  have hle0 : M.le (M.sub (M.rpow pn1 a) (M.rpow pn a)) M.zero := by
    rw [hpn1_eq, M.rpow_mul_base pn r a hpn_pos hrpos]
    apply M.sub_nonpos_of_le
    have := M.mul_le_mul_of_nonneg_left (M.le_of_lt (M.rpow_pos pn a hpn_pos)) hra
    rw [M.mul_one] at this; exact this
  exact M.lt_of_le_of_lt hle0 (M.inv_pos (M.ofNat_pos hn))

end RealPowerModel

end Form21703

#print axioms Form21703.chebyshev_nthPrime_bound
#print axioms Form21703.nthPrime_poly_bound
#print axioms Form21703.RealPowerModel.fourth_smarandache_lower_bound
#print axioms Form21703.RealPowerModel.fourth_smarandache_disproved
#print axioms Form21703.RealPowerModel.fourth_smarandache_part_b_disproved
#print axioms Form21703.RealPowerModel.fourth_smarandache_nonpositive_trivial
