/-
Disproof of Open Problem 36 of Pieter Moree (2012),
"Artin's Primitive Root Conjecture - A Survey", Integers 12A (2012), #A13
(arXiv:math/0412262, Section 10, Open Problem 36),
originally formulated as "A weak form of Artin's Conjecture on primitive roots"
by David W. Farmer and Kevin Wilson (arXiv:math/0408221, Section 4;
The Ramanujan Journal 15 (2008), 205-218).

Statement refuted:
  "If gcd(d, bM) = 1, then there exist integers k and n such that
   b ≡ 2^n (mod d + kM)."

Counterexample:
  b = 3, d = 7, M = 24  (with gcd(7, 3 * 24) = 1).
  More generally, for any integer m with m ≡ 7 or 17 (mod 24), the Jacobi
  symbols satisfy (2 / |m|) = +1 and (3 / |m|) = -1, which obstructs both
  2^n ≡ 3 (mod m) (for all n ≥ 0) and 3 * 2^r ≡ 1 (mod m) (for all r ≥ 0).
  This refutes the conjecture for all integer exponents n ∈ ℤ and all k ∈ ℤ,
  as well as the exact matrix-generation form 2^n * b + α * (d + b * N * k) = 1
  used in Farmer-Wilson Proposition 4.3 (witness: N = 8, b = 3, d = 7).

Pure Lean 4 (Init-only, zero external imports).
-/

namespace FarmerWilsonDisproof

-- ============================================================================
-- Section 1: Primality, Euclid's Lemma, and Factorial Non-Divisibility
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1
  omega

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hprime : IsPrime n
    · exact ⟨n, hprime, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        unfold IsPrime at hprime
        exact Classical.byContradiction fun hall => by
          apply hprime
          refine ⟨hn, ?_⟩
          intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (hall ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 0 < d := by
        rcases hd with ⟨k, hk⟩
        cases d with
        | zero => omega
        | succ _ => exact Nat.succ_pos _
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < n := by omega
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- Euclid's lemma for `IsPrime` via `Nat.gcd` and `Nat.dvd_mul_left` / Bezout-free descent. -/
theorem nat_dvd_mul_of_coprime : ∀ a b c : Nat, Nat.gcd a b = 1 → a ∣ b * c → a ∣ c := by
  intro a b c hg hdvd
  -- Use Nat.Coprime.dvd_of_dvd_mul_left from Init
  exact (Nat.Coprime.dvd_of_dvd_mul_left hg hdvd)

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (nat_dvd_mul_of_coprime p a b (hp.coprime_of_not_dvd ha) h)

theorem IsPrime.int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have h1 : (p : Int).natAbs ∣ (a * b).natAbs := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using h1
  rcases hp.dvd_mul hnat with ha | hb
  · left
    exact Int.ofNat_dvd_left.mpr ha
  · right
    exact Int.ofNat_dvd_left.mpr hb

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem IsPrime.not_dvd_fact {p n : Nat} (hp : IsPrime p) (hn : n < p) : ¬ p ∣ fact n := by
  induction n with
  | zero =>
    intro h
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    intro h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih (by omega) h1
    · have hle : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h2
      omega

-- ============================================================================
-- Section 2: Products over {1, ..., h} and Bijection Product Invariance
-- ============================================================================

def prodNat (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodNat f n * f (n + 1)

def prodInt (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prodInt f n * f (n + 1)

theorem prodNat_id (n : Nat) : prodNat (fun x => x) n = fact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [prodNat, fact, ih]

theorem prodNat_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ x, 1 ≤ x → x ≤ n → f x = g x) : prodNat f n = prodNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodNat]
    rw [ih (fun x hx1 hxk => h x hx1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem prodInt_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ x, 1 ≤ x → x ≤ n → f x = g x) : prodInt f n = prodInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodInt]
    rw [ih (fun x hx1 hxk => h x hx1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem prodInt_const (c : Int) (n : Nat) : prodInt (fun _ => c) n = c ^ n := by
  induction n with
  | zero => simp [prodInt]
  | succ k ih =>
    simp [prodInt, Int.pow_succ, ih]

theorem prodInt_mul (f g : Nat → Int) (n : Nat) :
    prodInt (fun x => f x * g x) n = prodInt f n * prodInt g n := by
  induction n with
  | zero => simp [prodInt]
  | succ k ih =>
    simp only [prodInt, ih]
    rw [Int.mul_assoc, Int.mul_left_comm (prodInt g k) (f (k + 1)), ← Int.mul_assoc]

theorem prodInt_natCast (f : Nat → Nat) (n : Nat) :
    prodInt (fun x => (f x : Int)) n = (prodNat f n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [prodInt, prodNat, ih]

/-- Replacing one factor at index `k ∈ {1, ..., n}` inside `prodNat`. -/
theorem prodNat_update {f : Nat → Nat} {n k v : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    prodNat (fun x => if x = k then v else f x) n * f k = prodNat f n * v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [prodNat]
    by_cases hkm : k = m + 1
    · subst hkm
      have hcongr : prodNat (fun x => if x = m + 1 then v else f x) m = prodNat f m := by
        apply prodNat_congr
        intro x _ hxm
        have hne : x ≠ m + 1 := by omega
        simp [hne]
      rw [hcongr]
      simp only [ite_true]
      rw [Nat.mul_assoc, Nat.mul_comm v (f (m + 1)), ← Nat.mul_assoc]
    · have hk_le_m : k ≤ m := by omega
      have hne : ¬ (m + 1 = k) := by omega
      simp only [hne, ite_false]
      have hih := ih hk_le_m
      calc
        prodNat (fun x => if x = k then v else f x) m * f (m + 1) * f k
            = (prodNat (fun x => if x = k then v else f x) m * f k) * f (m + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm (f (m + 1)) (f k), ← Nat.mul_assoc]
        _ = (prodNat f m * v) * f (m + 1) := by rw [hih]
        _ = prodNat f m * f (m + 1) * v := by
              rw [Nat.mul_assoc, Nat.mul_comm v (f (m + 1)), ← Nat.mul_assoc]

/-- Pigeonhole principle on `{1, ..., n+1} → {1, ..., n}`. -/
theorem pigeonhole_nat : ∀ n : Nat, ∀ f : Nat → Nat,
    (∀ x, 1 ≤ x → x ≤ n + 1 → 1 ≤ f x ∧ f x ≤ n) →
    (∀ x y, 1 ≤ x → x ≤ n + 1 → 1 ≤ y → y ≤ n + 1 → f x = f y → x = y) →
    False := by
  intro n
  induction n with
  | zero =>
    intro f hrange _
    have := hrange 1 (by omega) (by omega)
    omega
  | succ m ih =>
    intro f hrange hinj
    by_cases hex : ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧ f k = m + 1
    · rcases hex with ⟨k, hk1, hkm, hfk⟩
      let g : Nat → Nat := fun x => if x = k then f (m + 2) else f x
      apply ih g
      · intro x hx1 hxm
        dsimp only [g]
        by_cases hxk : x = k
        · rw [hxk]
          simp only [ite_true]
          have h1 := hrange (m + 2) (by omega) (by omega)
          have hne : f (m + 2) ≠ m + 1 := by
            intro heq
            have := hinj (m + 2) k (by omega) (by omega) hk1 (by omega) (by omega)
            omega
          omega
        · simp only [hxk, ite_false]
          have h1 := hrange x hx1 (by omega)
          have hne : f x ≠ m + 1 := by
            intro heq
            have := hinj x k hx1 (by omega) hk1 (by omega) (by omega)
            exact hxk this
          omega
      · intro x y hx1 hxm hy1 hym hxy
        dsimp only [g] at hxy
        by_cases hxk : x = k <;> by_cases hyk : y = k
        · omega
        · simp only [hxk, hyk, ite_true, ite_false] at hxy
          have := hinj (m + 2) y (by omega) (by omega) hy1 (by omega) hxy
          omega
        · simp only [hxk, hyk, ite_true, ite_false] at hxy
          have := hinj x (m + 2) hx1 (by omega) (by omega) (by omega) hxy
          omega
        · simp only [hxk, hyk, ite_false] at hxy
          exact hinj x y hx1 (by omega) hy1 (by omega) hxy
    · apply ih f
      · intro x hx1 hxm
        have h1 := hrange x hx1 (by omega)
        have hne : f x ≠ m + 1 := fun heq => hex ⟨x, hx1, hxm, heq⟩
        omega
      · intro x y hx1 hxm hy1 hym hxy
        exact hinj x y hx1 (by omega) hy1 (by omega) hxy

/-- Any injective self-map on `{1, ..., n}` has the same product as `n!`. -/
theorem prodNat_bijection : ∀ n : Nat, ∀ f : Nat → Nat,
    (∀ x, 1 ≤ x → x ≤ n → 1 ≤ f x ∧ f x ≤ n) →
    (∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → f x = f y → x = y) →
    prodNat f n = fact n := by
  intro n
  induction n with
  | zero =>
    intro _ _ _
    rfl
  | succ m ih =>
    intro f hrange hinj
    by_cases htop : f (m + 1) = m + 1
    · simp only [prodNat, fact, htop]
      congr 1
      apply ih f
      · intro x hx1 hxm
        have h1 := hrange x hx1 (by omega)
        have hne : f x ≠ m + 1 := by
          intro heq
          have := hinj x (m + 1) hx1 (by omega) (by omega) (by omega) (by omega)
          omega
        omega
      · intro x y hx1 hxm hy1 hym hxy
        exact hinj x y hx1 (by omega) hy1 (by omega) hxy
    · have hex : ∃ k, 1 ≤ k ∧ k ≤ m ∧ f k = m + 1 :=
        Classical.byContradiction fun hno =>
          pigeonhole_nat m f (fun x hx1 hxm => by
            have h1 := hrange x hx1 hxm
            by_cases hxm' : x = m + 1
            · subst hxm'
              omega
            · have hne : f x ≠ m + 1 := fun heq => hno ⟨x, hx1, by omega, heq⟩
              omega) hinj
      rcases hex with ⟨k, hk1, hkm, hfk⟩
      let g : Nat → Nat := fun x => if x = k then f (m + 1) else f x
      have hg : prodNat g m = fact m := by
        apply ih g
        · intro x hx1 hxm
          dsimp only [g]
          by_cases hxk : x = k
          · subst hxk
            simp only [ite_true]
            have h1 := hrange (m + 1) (by omega) (by omega)
            omega
          · simp only [hxk, ite_false]
            have h1 := hrange x hx1 (by omega)
            have hne : f x ≠ m + 1 := by
              intro heq
              have := hinj x k hx1 (by omega) hk1 (by omega) (by omega)
              exact hxk this
            omega
        · intro x y hx1 hxm hy1 hym hxy
          dsimp only [g] at hxy
          by_cases hxk : x = k <;> by_cases hyk : y = k
          · omega
          · simp only [hxk, hyk, ite_true, ite_false] at hxy
            have := hinj (m + 1) y (by omega) (by omega) hy1 (by omega) hxy
            omega
          · simp only [hxk, hyk, ite_true, ite_false] at hxy
            have := hinj x (m + 1) hx1 (by omega) (by omega) (by omega) hxy
            omega
          · simp only [hxk, hyk, ite_false] at hxy
            exact hinj x y hx1 (by omega) hy1 (by omega) hxy
      have hupd := prodNat_update (f := f) (n := m) (k := k) (v := f (m + 1)) hk1 hkm
      simp only [prodNat, fact]
      calc
        prodNat f m * f (m + 1) = prodNat g m * f k := hupd.symm
        _ = fact m * (m + 1) := by rw [hg, hfk]

-- ============================================================================
-- Section 3: Congruence Helpers and Gauss's Lemma
-- ============================================================================

theorem int_dvd_sub_refl (m a : Int) : m ∣ (a - a) := by
  simp

theorem int_dvd_sub_trans {m a b c : Int} (h1 : m ∣ (a - b)) (h2 : m ∣ (b - c)) :
    m ∣ (a - c) := by
  have : a - c = (a - b) + (b - c) := by omega
  rw [this]
  exact Int.dvd_add h1 h2

theorem int_dvd_sub_mul {m a b c d : Int} (h1 : m ∣ (a - b)) (h2 : m ∣ (c - d)) :
    m ∣ (a * c - b * d) := by
  have h : a * c - b * d = (a - b) * c + b * (c - d) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [h]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h1) (Int.dvd_mul_of_dvd_right h2)

theorem int_dvd_sub_pow {m a b : Int} (h : m ∣ (a - b)) (n : Nat) :
    m ∣ (a ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Int.pow_succ]
    exact int_dvd_sub_mul ih h

theorem prodInt_dvd_sub {m : Int} {f g : Nat → Int} {n : Nat}
    (h : ∀ x, 1 ≤ x → x ≤ n → m ∣ (f x - g x)) :
    m ∣ (prodInt f n - prodInt g n) := by
  induction n with
  | zero => simp [prodInt]
  | succ k ih =>
    simp only [prodInt]
    exact int_dvd_sub_mul
      (ih (fun x hx1 hxk => h x hx1 (by omega)))
      (h (k + 1) (by omega) (by omega))

def gaussSign (p a x : Nat) : Int :=
  if (a * x) % p ≤ (p - 1) / 2 then 1 else -1

def gaussRefl (p a x : Nat) : Nat :=
  if (a * x) % p ≤ (p - 1) / 2 then (a * x) % p else p - (a * x) % p

theorem gaussRefl_range {p a x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hna : ¬ p ∣ a) (hx1 : 1 ≤ x) (hxh : x ≤ (p - 1) / 2) :
    1 ≤ gaussRefl p a x ∧ gaussRefl p a x ≤ (p - 1) / 2 := by
  have hp2 := hp.1
  have hrem_pos : 0 < (a * x) % p := by
    by_cases hz : (a * x) % p = 0
    · exfalso
      have hdvd : p ∣ a * x := Nat.dvd_of_mod_eq_zero hz
      rcases hp.dvd_mul hdvd with ha | hx
      · exact hna ha
      · have hle : p ≤ x := Nat.le_of_dvd (by omega) hx
        omega
    · omega
  have hrem_lt : (a * x) % p < p := Nat.mod_lt _ (by omega)
  unfold gaussRefl
  split
  · omega
  · omega

theorem gaussRefl_inj {p a x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hna : ¬ p ∣ a)
    (hx1 : 1 ≤ x) (hxh : x ≤ (p - 1) / 2)
    (hy1 : 1 ≤ y) (hyh : y ≤ (p - 1) / 2)
    (heq : gaussRefl p a x = gaussRefl p a y) : x = y := by
  have hp2 := hp.1
  have hremx_lt : (a * x) % p < p := Nat.mod_lt _ (by omega)
  have hremy_lt : (a * y) % p < p := Nat.mod_lt _ (by omega)
  -- Either (a*x)%p = (a*y)%p or (a*x)%p + (a*y)%p = p
  have hcases : (a * x) % p = (a * y) % p ∨ (a * x) % p + (a * y) % p = p := by
    unfold gaussRefl at heq
    split at heq <;> split at heq <;> omega
  rcases hcases with hsame | hsum
  · -- p ∣ a * (x - y) or p ∣ a * (y - x)
    by_cases hxy : x ≤ y
    · have hdvd : p ∣ a * (y - x) := by
        have hsub : a * y - a * x = a * (y - x) := (Nat.mul_sub_left_distrib a y x).symm
        have hmod : (a * y) % p = (a * x) % p := hsame.symm
        have hdiv : (a * y - a * x) % p = 0 := by
          have h1 : a * y = p * (a * y / p) + (a * y) % p := (Nat.div_add_mod (a * y) p).symm
          have h2 : a * x = p * (a * x / p) + (a * x) % p := (Nat.div_add_mod (a * x) p).symm
          have hle_div : a * x / p ≤ a * y / p := Nat.div_le_div_right (Nat.mul_le_mul_left a hxy)
          have hdiff : a * y - a * x = p * (a * y / p - a * x / p) := by
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [hdiff, Nat.mul_mod_right]
        rw [← hsub]
        exact Nat.dvd_of_mod_eq_zero hdiv
      rcases hp.dvd_mul hdvd with ha | hyx
      · exact False.elim (hna ha)
      · by_cases h0 : y - x = 0
        · omega
        · have hle : p ≤ y - x := Nat.le_of_dvd (by omega) hyx
          omega
    · have hyx_le : y ≤ x := by omega
      have hdvd : p ∣ a * (x - y) := by
        have hsub : a * x - a * y = a * (x - y) := (Nat.mul_sub_left_distrib a x y).symm
        have hdiv : (a * x - a * y) % p = 0 := by
          have h1 : a * x = p * (a * x / p) + (a * x) % p := (Nat.div_add_mod (a * x) p).symm
          have h2 : a * y = p * (a * y / p) + (a * y) % p := (Nat.div_add_mod (a * y) p).symm
          have hle_div : a * y / p ≤ a * x / p := Nat.div_le_div_right (Nat.mul_le_mul_left a hyx_le)
          have hdiff : a * x - a * y = p * (a * x / p - a * y / p) := by
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [hdiff, Nat.mul_mod_right]
        rw [← hsub]
        exact Nat.dvd_of_mod_eq_zero hdiv
      rcases hp.dvd_mul hdvd with ha | hxy'
      · exact False.elim (hna ha)
      · have hle : p ≤ x - y := Nat.le_of_dvd (by omega) hxy'
        omega
  · -- p ∣ a * (x + y), impossible since 1 ≤ x + y < p
    have hdvd : p ∣ a * (x + y) := by
      have h1 : a * x = p * (a * x / p) + (a * x) % p := (Nat.div_add_mod (a * x) p).symm
      have h2 : a * y = p * (a * y / p) + (a * y) % p := (Nat.div_add_mod (a * y) p).symm
      have hadd : a * (x + y) = p * (a * x / p + a * y / p + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      exact ⟨a * x / p + a * y / p + 1, hadd⟩
    rcases hp.dvd_mul hdvd with ha | hxy
    · exact False.elim (hna ha)
    · have hle : p ≤ x + y := Nat.le_of_dvd (by omega) hxy
      omega

theorem gauss_term_cong {p : Nat} (hp : 0 < p) (a x : Nat) :
    (p : Int) ∣ ((a : Int) * (x : Int) - gaussSign p a x * (gaussRefl p a x : Int)) := by
  have hdiv : a * x = p * (a * x / p) + a * x % p := (Nat.div_add_mod (a * x) p).symm
  have hdivZ : (a : Int) * (x : Int) =
      (p : Int) * ((a * x / p : Nat) : Int) + ((a * x % p : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add]
    exact congrArg (fun n : Nat => (n : Int)) hdiv
  unfold gaussSign gaussRefl
  split
  · refine ⟨((a * x / p : Nat) : Int), ?_⟩
    omega
  · have hlt : (a * x) % p ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp)
    have hsubZ : ((p - (a * x) % p : Nat) : Int) = (p : Int) - ((a * x) % p : Int) :=
      Int.ofNat_sub hlt
    refine ⟨(((a * x / p : Nat) : Int) + 1), ?_⟩
    rw [hsubZ]
    have hmul : (p : Int) * ((((a * x / p : Nat) : Int) + 1)) =
        (p : Int) * ((a * x / p : Nat) : Int) + (p : Int) := by
      rw [Int.mul_add, Int.mul_one]
    omega

/-- Gauss's Lemma: for an odd prime `p` and `p ∤ a`,
    `a^((p-1)/2) ≡ ∏_{x=1}^{(p-1)/2} gaussSign p a x (mod p)`. -/
theorem gauss_lemma {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) :
    (p : Int) ∣ ((a : Int) ^ ((p - 1) / 2) - prodInt (gaussSign p a) ((p - 1) / 2)) := by
  let h := (p - 1) / 2
  have hprod_cong :
      (p : Int) ∣ (prodInt (fun x => (a : Int) * (x : Int)) h -
                   prodInt (fun x => gaussSign p a x * (gaussRefl p a x : Int)) h) := by
    apply prodInt_dvd_sub
    intro x _ _
    exact gauss_term_cong (isPrime_pos hp) a x
  have hlhs : prodInt (fun x => (a : Int) * (x : Int)) h = (a : Int) ^ h * (fact h : Int) := by
    rw [prodInt_mul, prodInt_const, prodInt_natCast, prodNat_id]
  have hbij : prodNat (gaussRefl p a) h = fact h := by
    apply prodNat_bijection h (gaussRefl p a)
    · intro x hx1 hxh
      exact gaussRefl_range hp hodd hna hx1 hxh
    · intro x y hx1 hxh hy1 hyh heq
      exact gaussRefl_inj hp hodd hna hx1 hxh hy1 hyh heq
  have hrhs : prodInt (fun x => gaussSign p a x * (gaussRefl p a x : Int)) h =
      prodInt (gaussSign p a) h * (fact h : Int) := by
    rw [prodInt_mul, prodInt_natCast, hbij]
  rw [hlhs, hrhs, ← Int.sub_mul] at hprod_cong
  rcases hp.int_dvd_mul hprod_cong with hres | hfact
  · exact hres
  · exfalso
    have hnat : p ∣ fact h := by
      have h1 : (p : Int).natAbs ∣ (fact h : Int).natAbs := Int.natAbs_dvd_natAbs.mpr hfact
      simpa using h1
    have hlt : h < p := by
      have := hp.1
      dsimp only [h]
      omega
    exact hp.not_dvd_fact hlt hnat

-- ============================================================================
-- Section 4: Explicit Characters χ₂ and χ₃ and Evaluation of Gauss's Lemma
-- ============================================================================

def chi2 (n : Nat) : Int :=
  match n % 8 with
  | 1 | 7 => 1
  | 3 | 5 => -1
  | _ => 0

def chi3 (n : Nat) : Int :=
  match n % 12 with
  | 1 | 11 => 1
  | 5 | 7 => -1
  | _ => 0

theorem chi2_mod (n : Nat) : chi2 (n % 8) = chi2 n := by
  simp [chi2]

theorem chi3_mod (n : Nat) : chi3 (n % 12) = chi3 n := by
  simp [chi3]

private theorem chi2_mul_fin :
    ∀ a : Fin 8, ∀ b : Fin 8, chi2 ((a.val * b.val) % 8) = chi2 a.val * chi2 b.val := by
  decide

private theorem chi3_mul_fin :
    ∀ a : Fin 12, ∀ b : Fin 12, chi3 ((a.val * b.val) % 12) = chi3 a.val * chi3 b.val := by
  decide

theorem chi2_mul (a b : Nat) : chi2 (a * b) = chi2 a * chi2 b := by
  have ha : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hb : b % 8 < 8 := Nat.mod_lt b (by decide)
  have h := chi2_mul_fin ⟨a % 8, ha⟩ ⟨b % 8, hb⟩
  dsimp only at h
  rw [← Nat.mul_mod, chi2_mod, chi2_mod, chi2_mod] at h
  exact h

theorem chi3_mul (a b : Nat) : chi3 (a * b) = chi3 a * chi3 b := by
  have ha : a % 12 < 12 := Nat.mod_lt a (by decide)
  have hb : b % 12 < 12 := Nat.mod_lt b (by decide)
  have h := chi3_mul_fin ⟨a % 12, ha⟩ ⟨b % 12, hb⟩
  dsimp only at h
  rw [← Nat.mul_mod, chi3_mod, chi3_mod, chi3_mod] at h
  exact h

theorem prodInt_sign_interval (f : Nat → Int) (lo hi n : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (h1 : ∀ x, 1 ≤ x → x ≤ lo → f x = 1)
    (h2 : ∀ x, lo < x → x ≤ hi → f x = -1)
    (h3 : ∀ x, hi < x → x ≤ n → f x = 1) :
    prodInt f n = (-1 : Int) ^ (hi - lo) := by
  induction n with
  | zero =>
    have : hi - lo = 0 := by omega
    simp [prodInt, this]
  | succ k ih =>
    by_cases hkn : hi ≤ k
    · simp only [prodInt]
      rw [h3 (k + 1) (by omega) (by omega), Int.mul_one]
      exact ih hkn (fun x hxh hxk => h3 x hxh (by omega))
    · have hhi_eq : hi = k + 1 := by omega
      subst hhi_eq
      by_cases hlo_eq : lo = k + 1
      · subst hlo_eq
        have hall1 : prodInt f (k + 1) = 1 := by
          rw [prodInt_congr (g := fun _ => (1 : Int)) (fun x hx1 hxk => h1 x hx1 hxk)]
          rw [prodInt_const, Int.one_pow]
        have hsub0 : k + 1 - (k + 1) = 0 := Nat.sub_self _
        rw [hall1, hsub0]
        rfl
      · have hlo_le : lo ≤ k := by omega
        simp only [prodInt]
        rw [h2 (k + 1) (by omega) (by omega)]
        have hsub : k + 1 - lo = (k - lo) + 1 := by omega
        rw [hsub, Int.pow_succ]
        congr 1
        exact prodInt_sign_interval f lo k k hlo_le (Nat.le_refl k)
          (fun x hx1 hxl => h1 x hx1 hxl)
          (fun x hxl hxk => h2 x hxl (by omega))
          (fun x hxk hxk' => by omega)

theorem neg_one_pow_parity (k : Nat) :
    (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ, ih]
    by_cases h : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Second supplement to quadratic reciprocity: for any odd prime `p`,
    `2^((p-1)/2) ≡ χ₂(p) (mod p)`. -/
theorem gauss_two {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (p : Int) ∣ ((2 : Int) ^ ((p - 1) / 2) - chi2 p) := by
  have hp2 := hp.1
  have hna : ¬ p ∣ 2 := by
    intro h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
    omega
  have hg := gauss_lemma hp hodd hna
  have hprod : prodInt (gaussSign p 2) ((p - 1) / 2) =
      (-1 : Int) ^ ((p - 1) / 2 - (p - 1) / 4) := by
    apply prodInt_sign_interval (gaussSign p 2) ((p - 1) / 4) ((p - 1) / 2) ((p - 1) / 2)
    · omega
    · omega
    · intro x hx1 hxl
      unfold gaussSign
      have hlt : 2 * x < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hle : 2 * x ≤ (p - 1) / 2 := by omega
      simp [hle]
    · intro x hxl hxh
      unfold gaussSign
      have hlt : 2 * x < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hgt : ¬ (2 * x ≤ (p - 1) / 2) := by omega
      simp [hgt]
    · intro x hxh1 hxh2
      omega
  have hchi : (-1 : Int) ^ ((p - 1) / 2 - (p - 1) / 4) = chi2 p := by
    rw [neg_one_pow_parity]
    unfold chi2
    have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hmod8 with h | h | h | h <;> simp [h] <;> omega
  rw [hprod, hchi] at hg
  exact hg

/-- Quadratic character of 3: for any prime `p ≥ 5`,
    `3^((p-1)/2) ≡ χ₃(p) (mod p)`. -/
theorem gauss_three {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    (p : Int) ∣ ((3 : Int) ^ ((p - 1) / 2) - chi3 p) := by
  have hodd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · exfalso
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 2 h2 with h1 | h2' <;> omega
    · omega
  have hna : ¬ p ∣ 3 := by
    intro h
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h
    omega
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 3 h3 with h1 | h3' <;> omega
  have hg := gauss_lemma hp hodd hna
  have hprod : prodInt (gaussSign p 3) ((p - 1) / 2) =
      (-1 : Int) ^ ((p - 1) / 3 - (p - 1) / 6) := by
    apply prodInt_sign_interval (gaussSign p 3) ((p - 1) / 6) ((p - 1) / 3) ((p - 1) / 2)
    · omega
    · omega
    · intro x hx1 hxl
      unfold gaussSign
      have hlt : 3 * x < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hle : 3 * x ≤ (p - 1) / 2 := by omega
      simp [hle]
    · intro x hxl hxh
      unfold gaussSign
      have hlt : 3 * x < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hgt : ¬ (3 * x ≤ (p - 1) / 2) := by omega
      simp [hgt]
    · intro x hxh hxn
      unfold gaussSign
      have hge : p ≤ 3 * x := by omega
      have hlt : 3 * x - p < p := by omega
      have hmod : (3 * x) % p = 3 * x - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have hle : 3 * x - p ≤ (p - 1) / 2 := by omega
      simp [hle]
  have hchi : (-1 : Int) ^ ((p - 1) / 3 - (p - 1) / 6) = chi3 p := by
    rw [neg_one_pow_parity]
    unfold chi3
    have hmod12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
    rcases hmod12 with h | h | h | h <;> simp [h] <;> omega
  rw [hprod, hchi] at hg
  exact hg

-- ============================================================================
-- Section 5: Multiplicative Jacobi Obstruction via Strong Induction
-- ============================================================================

theorem eq_of_pm1_dvd {p : Nat} {x y : Int} (hp : 3 ≤ p)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hdvd : (p : Int) ∣ (x - y)) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso
    have hnat : p ∣ 2 := by
      have h1 : (p : Int).natAbs ∣ ((1 : Int) - (-1)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using h1
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
    omega
  · exfalso
    have hnat : p ∣ 2 := by
      have h1 : (p : Int).natAbs ∣ ((-1 : Int) - 1).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using h1
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
    omega
  · rfl

theorem chi2_pm1 {p : Nat} (hodd : p % 2 = 1) : chi2 p = 1 ∨ chi2 p = -1 := by
  unfold chi2
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [h]

theorem chi3_pm1 {p : Nat} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) : chi3 p = 1 ∨ chi3 p = -1 := by
  unfold chi3
  have h : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases h with h | h | h | h <;> simp [h]

theorem pm1_pow {x : Int} (hx : x = 1 ∨ x = -1) (n : Nat) : x ^ n = 1 ∨ x ^ n = -1 := by
  rcases hx with rfl | rfl
  · left
    exact Int.one_pow
  · rw [neg_one_pow_parity]
    split <;> simp

theorem prime_pow2_sub_three_chi {p n : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hdvd : (p : Int) ∣ ((2 : Int) ^ n - 3)) : chi3 p = (chi2 p) ^ n := by
  have hodd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · exfalso
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 2 h2 with h1 | h2' <;> omega
    · omega
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 3 h3 with h1 | h3' <;> omega
  -- Raise 2^n - 3 to the ((p-1)/2)-th power: p ∣ (2^n)^((p-1)/2) - 3^((p-1)/2)
  have hpow : (p : Int) ∣ (((2 : Int) ^ n) ^ ((p - 1) / 2) - (3 : Int) ^ ((p - 1) / 2)) :=
    int_dvd_sub_pow hdvd ((p - 1) / 2)
  have hcomm : ((2 : Int) ^ n) ^ ((p - 1) / 2) = ((2 : Int) ^ ((p - 1) / 2)) ^ n := by
    rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]
  rw [hcomm] at hpow
  have h2 : (p : Int) ∣ (((2 : Int) ^ ((p - 1) / 2)) ^ n - (chi2 p) ^ n) :=
    int_dvd_sub_pow (gauss_two hp hodd) n
  have h3 : (p : Int) ∣ ((3 : Int) ^ ((p - 1) / 2) - chi3 p) := gauss_three hp hp5
  -- Combine: p ∣ (chi3 p - (chi2 p)^n)
  have hdiff : (p : Int) ∣ (chi3 p - (chi2 p) ^ n) := by
    have hA : (p : Int) ∣ ((3 : Int) ^ ((p - 1) / 2) - (chi2 p) ^ n) := by
      have : (3 : Int) ^ ((p - 1) / 2) - (chi2 p) ^ n =
          (((2 : Int) ^ ((p - 1) / 2)) ^ n - (chi2 p) ^ n) -
          (((2 : Int) ^ ((p - 1) / 2)) ^ n - (3 : Int) ^ ((p - 1) / 2)) := by omega
      rw [this]
      exact Int.dvd_sub h2 hpow
    have : chi3 p - (chi2 p) ^ n =
        ((3 : Int) ^ ((p - 1) / 2) - (chi2 p) ^ n) -
        ((3 : Int) ^ ((p - 1) / 2) - chi3 p) := by omega
    rw [this]
    exact Int.dvd_sub hA h3
  exact eq_of_pm1_dvd (by omega) (chi3_pm1 hodd hp3) (pm1_pow (chi2_pm1 hodd) n) hdiff

theorem prime_three_mul_pow2_sub_one_chi {p r : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (hdvd : (p : Int) ∣ (3 * (2 : Int) ^ r - 1)) : chi3 p * (chi2 p) ^ r = 1 := by
  have hodd : p % 2 = 1 := by
    by_cases h0 : p % 2 = 0
    · exfalso
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 2 h2 with h1 | h2' <;> omega
    · omega
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 3 h3 with h1 | h3' <;> omega
  have hpow : (p : Int) ∣ ((3 * (2 : Int) ^ r) ^ ((p - 1) / 2) - (1 : Int) ^ ((p - 1) / 2)) :=
    int_dvd_sub_pow hdvd ((p - 1) / 2)
  have h1 : (1 : Int) ^ ((p - 1) / 2) = 1 := Int.one_pow
  have hsplit : (3 * (2 : Int) ^ r) ^ ((p - 1) / 2) =
      (3 : Int) ^ ((p - 1) / 2) * ((2 : Int) ^ ((p - 1) / 2)) ^ r := by
    rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]
  rw [hsplit, h1] at hpow
  have h2 : (p : Int) ∣ (((2 : Int) ^ ((p - 1) / 2)) ^ r - (chi2 p) ^ r) :=
    int_dvd_sub_pow (gauss_two hp hodd) r
  have h3 : (p : Int) ∣ ((3 : Int) ^ ((p - 1) / 2) - chi3 p) := gauss_three hp hp5
  have hmul : (p : Int) ∣ ((3 : Int) ^ ((p - 1) / 2) * ((2 : Int) ^ ((p - 1) / 2)) ^ r -
      chi3 p * (chi2 p) ^ r) := int_dvd_sub_mul h3 h2
  have hdiff : (p : Int) ∣ (chi3 p * (chi2 p) ^ r - 1) := by
    have : chi3 p * (chi2 p) ^ r - 1 =
        ((3 : Int) ^ ((p - 1) / 2) * ((2 : Int) ^ ((p - 1) / 2)) ^ r - 1) -
        ((3 : Int) ^ ((p - 1) / 2) * ((2 : Int) ^ ((p - 1) / 2)) ^ r - chi3 p * (chi2 p) ^ r) := by
      omega
    rw [this]
    exact Int.dvd_sub hpow hmul
  have hprod_pm1 : chi3 p * (chi2 p) ^ r = 1 ∨ chi3 p * (chi2 p) ^ r = -1 := by
    rcases chi3_pm1 hodd hp3 with hA | hA <;> rcases pm1_pow (chi2_pm1 hodd) r with hB | hB <;>
      simp [hA, hB]
  exact eq_of_pm1_dvd (by omega) hprod_pm1 (Or.inl rfl) hdiff

/-- Strong induction lifting the prime Legendre obstruction to all `u` coprime to `6`. -/
theorem dvd_pow2_sub_three_imp_chi : ∀ u : Nat,
    u % 2 = 1 → u % 3 ≠ 0 → ∀ n : Nat, (u : Int) ∣ ((2 : Int) ^ n - 3) →
    chi3 u = (chi2 u) ^ n := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu2 hu3 n hdvd
    by_cases hu1 : u = 1
    · subst hu1
      simp [chi2, chi3, Int.one_pow]
    · have hu_ge2 : 2 ≤ u := by omega
      rcases exists_prime_dvd u hu_ge2 with ⟨p, hp, hpu⟩
      rcases hpu with ⟨v, huv⟩
      have hp2 : p % 2 = 1 := by
        by_cases h0 : p % 2 = 0
        · exfalso
          have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have h2u : 2 ∣ u := Nat.dvd_trans h2 ⟨v, huv⟩
          omega
        · omega
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have h3u : 3 ∣ u := Nat.dvd_trans h3 ⟨v, huv⟩
        omega
      have hp5 : 5 ≤ p := by
        have := hp.1
        omega
      have hv_lt : v < u := by
        have hv_pos : 0 < v := by
          cases v with
          | zero => simp at huv; omega
          | succ _ => exact Nat.succ_pos _
        have hle : 2 * v ≤ p * v := Nat.mul_le_mul_right v hp.1
        omega
      have hv2 : v % 2 = 1 := by
        by_cases h0 : v % 2 = 0
        · exfalso
          have h2 : 2 ∣ v := Nat.dvd_of_mod_eq_zero h0
          have h2u : 2 ∣ u := Nat.dvd_trans h2 ⟨p, by rw [Nat.mul_comm]; exact huv⟩
          omega
        · omega
      have hv3 : v % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ v := Nat.dvd_of_mod_eq_zero h0
        have h3u : 3 ∣ u := Nat.dvd_trans h3 ⟨p, by rw [Nat.mul_comm]; exact huv⟩
        omega
      have hp_dvd : (p : Int) ∣ ((2 : Int) ^ n - 3) :=
        Int.dvd_trans ⟨(v : Int), by exact_mod_cast huv⟩ hdvd
      have hv_dvd : (v : Int) ∣ ((2 : Int) ^ n - 3) :=
        Int.dvd_trans ⟨(p : Int), by rw [Int.mul_comm]; exact_mod_cast huv⟩ hdvd
      have hcp := prime_pow2_sub_three_chi hp hp5 hp_dvd
      have hcv := ih v hv_lt hv2 hv3 n hv_dvd
      rw [huv, chi3_mul, chi2_mul, Int.mul_pow, hcp, hcv]

theorem dvd_three_mul_pow2_sub_one_imp_chi : ∀ u : Nat,
    u % 2 = 1 → u % 3 ≠ 0 → ∀ r : Nat, (u : Int) ∣ (3 * (2 : Int) ^ r - 1) →
    chi3 u * (chi2 u) ^ r = 1 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu2 hu3 r hdvd
    by_cases hu1 : u = 1
    · subst hu1
      simp [chi2, chi3, Int.one_pow]
    · have hu_ge2 : 2 ≤ u := by omega
      rcases exists_prime_dvd u hu_ge2 with ⟨p, hp, hpu⟩
      rcases hpu with ⟨v, huv⟩
      have hp2 : p % 2 = 1 := by
        by_cases h0 : p % 2 = 0
        · exfalso
          have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have h2u : 2 ∣ u := Nat.dvd_trans h2 ⟨v, huv⟩
          omega
        · omega
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have h3u : 3 ∣ u := Nat.dvd_trans h3 ⟨v, huv⟩
        omega
      have hp5 : 5 ≤ p := by
        have := hp.1
        omega
      have hv_lt : v < u := by
        have hv_pos : 0 < v := by
          cases v with
          | zero => simp at huv; omega
          | succ _ => exact Nat.succ_pos _
        have hle : 2 * v ≤ p * v := Nat.mul_le_mul_right v hp.1
        omega
      have hv2 : v % 2 = 1 := by
        by_cases h0 : v % 2 = 0
        · exfalso
          have h2 : 2 ∣ v := Nat.dvd_of_mod_eq_zero h0
          have h2u : 2 ∣ u := Nat.dvd_trans h2 ⟨p, by rw [Nat.mul_comm]; exact huv⟩
          omega
        · omega
      have hv3 : v % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ v := Nat.dvd_of_mod_eq_zero h0
        have h3u : 3 ∣ u := Nat.dvd_trans h3 ⟨p, by rw [Nat.mul_comm]; exact huv⟩
        omega
      have hp_dvd : (p : Int) ∣ (3 * (2 : Int) ^ r - 1) :=
        Int.dvd_trans ⟨(v : Int), by exact_mod_cast huv⟩ hdvd
      have hv_dvd : (v : Int) ∣ (3 * (2 : Int) ^ r - 1) :=
        Int.dvd_trans ⟨(p : Int), by rw [Int.mul_comm]; exact_mod_cast huv⟩ hdvd
      have hcp := prime_three_mul_pow2_sub_one_chi hp hp5 hp_dvd
      have hcv := ih v hv_lt hv2 hv3 r hv_dvd
      rw [huv, chi3_mul, chi2_mul, Int.mul_pow]
      calc
        chi3 p * chi3 v * (chi2 p ^ r * chi2 v ^ r)
            = (chi3 p * chi2 p ^ r) * (chi3 v * chi2 v ^ r) := by
              rw [Int.mul_assoc, Int.mul_left_comm (chi3 v) (chi2 p ^ r), ← Int.mul_assoc,
                  ← Int.mul_assoc]
        _ = 1 * 1 := by rw [hcp, hcv]
        _ = 1 := by decide

-- ============================================================================
-- Section 6: Exact Statement & Complete Disproof of the Farmer-Wilson Variant
-- ============================================================================

/-- Exact integer-exponent congruence `b ≡ 2^n (mod m)` for `n ∈ ℤ`:
    - for `n ≥ 0`: `m ∣ (2^n - b)`;
    - for `n < 0`: `m ∣ (b * 2^(-n) - 1)` (inverse of `2^(-n)` modulo `m`). -/
def Pow2Cong (b n m : Int) : Prop :=
  if 0 ≤ n then m ∣ ((2 : Int) ^ n.toNat - b)
  else m ∣ (b * (2 : Int) ^ (-n).toNat - 1)

/-- Formulation 1 (exact literal statement of Moree 2012 §10.36 & Farmer-Wilson 2005/2008 §4,
    allowing arbitrary integer exponents `n ∈ ℤ` and arbitrary `k ∈ ℤ`). -/
def FarmerWilsonConjectureInt : Prop :=
  ∀ b d M : Int, Int.gcd d (b * M) = 1 → ∃ k n : Int, Pow2Cong b n (d + k * M)

/-- Formulation 2 (positive-parameter, non-negative exponent version). -/
def FarmerWilsonConjecturePos : Prop :=
  ∀ b d M : Int, 0 < b → 0 < d → 0 < M → Int.gcd d (b * M) = 1 →
    ∃ k : Int, ∃ n : Nat, (d + k * M) ∣ ((2 : Int) ^ n - b)

/-- Formulation 3 (exact equation `2^n * b + α * (d + b * N * k) = 1` used in
    Farmer-Wilson Proposition 4.3). -/
def FarmerWilsonMatrixForm : Prop :=
  ∀ N b d : Int, 0 < N → 0 < b → 0 < d → Int.gcd d (b * N) = 1 →
    ∃ k : Int, ∃ n : Nat, ∃ α : Int, (2 : Int) ^ n * b + α * (d + b * N * k) = 1

theorem natAbs_mod24_of_mod24 {m : Int} (hm : m % 24 = 7 ∨ m % 24 = 17) :
    m.natAbs % 24 = 7 ∨ m.natAbs % 24 = 17 := by
  omega

theorem obstruction_mod24_pos {m : Int} (hm : m % 24 = 7 ∨ m % 24 = 17) (n : Nat) :
    ¬ (m ∣ ((2 : Int) ^ n - 3)) := by
  intro hdvd
  have hu_dvd : (m.natAbs : Int) ∣ ((2 : Int) ^ n - 3) :=
    Int.natAbs_dvd.mpr hdvd
  have hu24 := natAbs_mod24_of_mod24 hm
  have hu2 : m.natAbs % 2 = 1 := by omega
  have hu3 : m.natAbs % 3 ≠ 0 := by omega
  have hchi := dvd_pow2_sub_three_imp_chi m.natAbs hu2 hu3 n hu_dvd
  have h2 : chi2 m.natAbs = 1 := by
    unfold chi2
    have : m.natAbs % 8 = 7 ∨ m.natAbs % 8 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have h3 : chi3 m.natAbs = -1 := by
    unfold chi3
    have : m.natAbs % 12 = 7 ∨ m.natAbs % 12 = 5 := by omega
    rcases this with h | h <;> simp [h]
  rw [h2, h3, Int.one_pow] at hchi
  omega

theorem obstruction_mod24_neg {m : Int} (hm : m % 24 = 7 ∨ m % 24 = 17) (r : Nat) :
    ¬ (m ∣ (3 * (2 : Int) ^ r - 1)) := by
  intro hdvd
  have hu_dvd : (m.natAbs : Int) ∣ (3 * (2 : Int) ^ r - 1) :=
    Int.natAbs_dvd.mpr hdvd
  have hu24 := natAbs_mod24_of_mod24 hm
  have hu2 : m.natAbs % 2 = 1 := by omega
  have hu3 : m.natAbs % 3 ≠ 0 := by omega
  have hchi := dvd_three_mul_pow2_sub_one_imp_chi m.natAbs hu2 hu3 r hu_dvd
  have h2 : chi2 m.natAbs = 1 := by
    unfold chi2
    have : m.natAbs % 8 = 7 ∨ m.natAbs % 8 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have h3 : chi3 m.natAbs = -1 := by
    unfold chi3
    have : m.natAbs % 12 = 7 ∨ m.natAbs % 12 = 5 := by omega
    rcases this with h | h <;> simp [h]
  rw [h2, h3, Int.one_pow] at hchi
  omega

/-- Infinite family of counterexamples: for any `M` divisible by `24` and any `d ≡ ±7 (mod 24)`,
    no integers `k, n ∈ ℤ` satisfy `3 ≡ 2^n (mod d + kM)`. -/
theorem infinite_counterexample_family {d M : Int}
    (hM : (24 : Int) ∣ M) (hd : d % 24 = 7 ∨ d % 24 = 17) :
    ∀ k n : Int, ¬ Pow2Cong 3 n (d + k * M) := by
  intro k n hcong
  rcases hM with ⟨q, rfl⟩
  have hmod : (d + k * (24 * q)) % 24 = 7 ∨ (d + k * (24 * q)) % 24 = 17 := by
    have hre : d + k * (24 * q) = d + (k * q) * 24 := by
      rw [Int.mul_comm 24 q, ← Int.mul_assoc]
    rw [hre, Int.add_mul_emod_self_right]
    exact hd
  unfold Pow2Cong at hcong
  split at hcong
  · exact obstruction_mod24_pos hmod n.toNat hcong
  · exact obstruction_mod24_neg hmod (-n).toNat hcong

/-- Main Theorem 1: Complete disproof of the Farmer-Wilson variant of Artin's conjecture
    for all integer exponents `n ∈ ℤ` (witness: `b = 3, d = 7, M = 24`). -/
theorem disproof_farmer_wilson_int : ¬ FarmerWilsonConjectureInt := by
  intro hFW
  have hgcd : Int.gcd 7 (3 * 24) = 1 := by decide
  rcases hFW 3 7 24 hgcd with ⟨k, n, hcong⟩
  exact infinite_counterexample_family (d := 7) (M := 24) (Int.dvd_refl 24) (Or.inl (by decide))
    k n hcong

/-- Main Theorem 2: Complete disproof of the positive-parameter, non-negative exponent
    formulation of the Farmer-Wilson conjecture (witness: `b = 3, d = 7, M = 24`). -/
theorem disproof_farmer_wilson_pos : ¬ FarmerWilsonConjecturePos := by
  intro hFW
  have hgcd : Int.gcd 7 (3 * 24) = 1 := by decide
  rcases hFW 3 7 24 (by omega) (by omega) (by omega) hgcd with ⟨k, n, hdvd⟩
  have hmod : (7 + k * 24) % 24 = 7 ∨ (7 + k * 24) % 24 = 17 := Or.inl (by omega)
  exact obstruction_mod24_pos hmod n hdvd

/-- Main Theorem 3: Complete disproof of the exact matrix-generation equation
    `2^n * b + α * (d + b * N * k) = 1` from Farmer-Wilson Proposition 4.3
    (witness: `N = 8, b = 3, d = 7`). -/
theorem disproof_farmer_wilson_matrix_form : ¬ FarmerWilsonMatrixForm := by
  intro hFW
  have hgcd : Int.gcd 7 (3 * 8) = 1 := by decide
  rcases hFW 8 3 7 (by omega) (by omega) (by omega) hgcd with ⟨k, n, α, heq⟩
  have hmod : (7 + 3 * 8 * k) % 24 = 7 ∨ (7 + 3 * 8 * k) % 24 = 17 := Or.inl (by omega)
  have hdvd : (7 + 3 * 8 * k) ∣ (3 * (2 : Int) ^ n - 1) := by
    refine ⟨-α, ?_⟩
    have h1 : (7 + 3 * 8 * k) * (-α) = -(α * (7 + 3 * 8 * k)) := by
      rw [Int.mul_neg, Int.mul_comm]
    rw [h1]
    have h2 : 3 * (2 : Int) ^ n = (2 : Int) ^ n * 3 := Int.mul_comm _ _
    omega
  exact obstruction_mod24_neg hmod n hdvd

#print axioms infinite_counterexample_family
#print axioms disproof_farmer_wilson_int
#print axioms disproof_farmer_wilson_pos
#print axioms disproof_farmer_wilson_matrix_form

end FarmerWilsonDisproof
