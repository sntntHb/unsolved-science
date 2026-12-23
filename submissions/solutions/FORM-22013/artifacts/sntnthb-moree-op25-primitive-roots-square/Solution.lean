/-!
# Resolution of Open Problem 25 from Moree (2012)

Target paper:
  Pieter Moree, "Artin's Primitive Root Conjecture - a survey",
  Integers 12A (2012), #A13 (arXiv:math/0412262), Section 10, Open Problem 25:

  "Let q be an odd prime power. For each integer a with (a, q) = 1, is there a
  pair of primitive roots g_1 and g_2 modulo q such that a^2 ≡ g_1 g_2 (mod q)?"

Answer: YES, unconditionally for every odd prime power q = p^k (p odd prime, k >= 1)
and every integer a with gcd(a, q) = 1.

Self-contained pure Lean 4 (v4.36.0, Init only, zero external imports).
-/

namespace MoreeOpenProblem25

/-! ## Section 1: Basic Divisibility, Primes, Bezout Identity, and 2-Modulus CRT -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by omega) hp.1

theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem IsPrime.ge_three_of_odd {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.1; omega

/-- Extended Euclidean algorithm returning Bezout coefficients (x, y) such that
    a * x + b * y = gcd(a, b). -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q := b / (a + 1)
    let (x, y) := extGcd r (a + 1)
    (y - (q : Int) * x, x)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  match a with
  | 0 =>
    simp [extGcd]
  | a + 1 =>
    have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.succ_pos a)
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := by
      rw [Nat.gcd_rec]
    have hdiv : (b : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) + ((b % (a + 1) : Nat) : Int) := by
      have h := Nat.div_add_mod b (a + 1)
      have h' : (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) :=
        congrArg Int.ofNat h
      simp only [Int.natCast_add, Int.natCast_mul] at h'
      rw [Int.mul_comm ((b / (a + 1) : Nat) : Int) ((a + 1 : Nat) : Int)]
      exact h'.symm
    simp only [extGcd]
    rw [hgcd, ← ih]
    conv => lhs; arg 2; arg 1; rw [hdiv]
    have hring : ∀ (A Q R X Y : Int),
        A * (Y - Q * X) + (Q * A + R) * X = R * X + A * Y := by
      intro A Q R X Y
      rw [Int.mul_sub, Int.add_mul, Int.mul_assoc]
      have h1 : A * (Q * X) = Q * (A * X) := by
        rw [← Int.mul_assoc, Int.mul_comm A Q, Int.mul_assoc]
      omega
    exact hring ((a + 1 : Nat) : Int) ((b / (a + 1) : Nat) : Int) ((b % (a + 1) : Nat) : Int)
      (extGcd (b % (a + 1)) (a + 1)).1 (extGcd (b % (a + 1)) (a + 1)).2
termination_by a

theorem bezout (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) :=
  ⟨(extGcd a b).1, (extGcd a b).2, extGcd_spec a b⟩

theorem dvd_of_coprime_dvd_mul_left {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  rcases hdvd with ⟨k, hk⟩
  rcases bezout a b with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  have h1 : (a : Int) * (x * (c : Int) + y * (k : Int)) = (c : Int) := by
    have hmul : ((b * c : Nat) : Int) = ((a * k : Nat) : Int) := congrArg Int.ofNat hk
    simp only [Int.natCast_mul] at hmul
    have h2 : ((a : Int) * x + (b : Int) * y) * (c : Int) = 1 * (c : Int) :=
      congrArg (· * (c : Int)) hxy
    rw [Int.one_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc] at h2
    have h3 : (b : Int) * (y * (c : Int)) = y * ((b : Int) * (c : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (b : Int) y, Int.mul_assoc]
    rw [h3, hmul] at h2
    have h4 : y * ((a : Int) * (k : Int)) = (a : Int) * (y * (k : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm y (a : Int), Int.mul_assoc]
    rw [h4, ← Int.mul_add] at h2
    exact h2
  have hdvdI : (a : Int) ∣ (c : Int) := ⟨x * (c : Int) + y * (k : Int), h1.symm⟩
  exact Int.ofNat_dvd.mp hdvdI

theorem dvd_of_coprime_dvd_mul_right {a b c : Nat}
    (hcop : Nat.gcd a c = 1) (hdvd : a ∣ b * c) : a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact dvd_of_coprime_dvd_mul_left hcop hdvd

theorem coprime_mul_right {a b c : Nat}
    (h1 : Nat.gcd a b = 1) (h2 : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  have hd1 : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
  have hd2 : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hcop_b : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have hsub : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd1) (Nat.gcd_dvd_right _ _)
    rw [h1] at hsub
    exact Nat.dvd_one.mp hsub
  have hd_c : Nat.gcd a (b * c) ∣ c := dvd_of_coprime_dvd_mul_left hcop_b hd2
  have hsub2 : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd hd1 hd_c
  rw [h2] at hsub2
  exact Nat.dvd_one.mp hsub2

theorem coprime_mul_left {a b c : Nat}
    (h1 : Nat.gcd a c = 1) (h2 : Nat.gcd b c = 1) : Nat.gcd (a * b) c = 1 := by
  rw [Nat.gcd_comm] at h1 h2 ⊢
  exact coprime_mul_right h1 h2

theorem coprime_pow_right {a b : Nat} (k : Nat) (h : Nat.gcd a b = 1) :
    Nat.gcd a (b ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_right ih h

theorem coprime_pow_left {a b : Nat} (k : Nat) (h : Nat.gcd a b = 1) :
    Nat.gcd (a ^ k) b = 1 := by
  rw [Nat.gcd_comm] at h ⊢
  exact coprime_pow_right k h

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h | h
  · exact h
  · exfalso
    apply hnd
    rw [← h]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_coprime_dvd_mul_left (hp.coprime_of_not_dvd ha) hd)

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (hd : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at hd
    exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases hp.dvd_mul hd with h | h
    · exact ih h
    · exact h

theorem IsPrime.dvd_mul_int {p : Nat} {a b : Int} (hp : IsPrime p) (hd : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hd
  rcases hp.dvd_mul hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

theorem mul_dvd_of_coprime {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := by
    rw [Nat.gcd_comm] at hcop
    exact dvd_of_coprime_dvd_mul_left hcop hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem gcd_mod_eq {a n : Nat} : Nat.gcd (a % n) n = Nat.gcd a n := by
  rw [Nat.gcd_comm a n, ← Nat.gcd_rec]

theorem mod_eq_of_dvd_sub_int {a b m : Nat} (hm : 0 < m)
    (hd : (m : Int) ∣ (a : Int) - (b : Int)) : a % m = b % m := by
  rcases hd with ⟨k, hk⟩
  have h1 : ((a : Int) - (b : Int)) % (m : Int) = 0 := by
    rw [hk, Int.mul_emod_right]
  have h2 : (a : Int) % (m : Int) = (b : Int) % (m : Int) := by
    have hm0 : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm
    have hlt1 := Int.emod_lt_of_pos (a : Int) hm0
    have hlt2 := Int.emod_lt_of_pos (b : Int) hm0
    have hge1 := Int.emod_nonneg (a : Int) (Int.ne_of_gt hm0)
    have hge2 := Int.emod_nonneg (b : Int) (Int.ne_of_gt hm0)
    have hsub : ((a : Int) - (b : Int)) % (m : Int) =
        ((a : Int) % (m : Int) - (b : Int) % (m : Int)) % (m : Int) := by
      rw [Int.sub_emod]
    rw [h1] at hsub
    have hd2 : (m : Int) ∣ (a : Int) % (m : Int) - (b : Int) % (m : Int) :=
      Int.dvd_of_emod_eq_zero hsub.symm
    rcases hd2 with ⟨t, ht⟩
    have hbd : -(m : Int) < (a : Int) % (m : Int) - (b : Int) % (m : Int) ∧
        (a : Int) % (m : Int) - (b : Int) % (m : Int) < (m : Int) := by omega
    rw [ht] at hbd
    have ht0 : t = 0 := by
      by_cases hpos : t ≥ 1
      · have : (m : Int) * t ≥ (m : Int) * 1 := Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      · by_cases hneg : t ≤ -1
        · have : (m : Int) * t ≤ (m : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
          omega
        · omega
    rw [ht0] at ht
    omega
  have ha : ((a % m : Nat) : Int) = (a : Int) % (m : Int) := Int.natCast_emod a m
  have hb : ((b % m : Nat) : Int) = (b : Int) % (m : Int) := Int.natCast_emod b m
  omega

/-- Two-modulus Chinese Remainder Theorem on Nat. -/
theorem crt_two {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.gcd m n = 1)
    (a b : Nat) : ∃ x : Nat, x % m = a % m ∧ x % n = b % n := by
  rcases bezout m n with ⟨u, v, huv⟩
  rw [hcop] at huv
  let z : Int := (a : Int) + (m : Int) * u * ((b : Int) - (a : Int))
  let M : Nat := m * n
  have hM : 0 < M := Nat.mul_pos hm hn
  let x : Nat := (z % (M : Int)).toNat
  have hz_nonneg : 0 ≤ z % (M : Int) := Int.emod_nonneg z (Int.ne_of_gt (Int.natCast_pos.mpr hM))
  have hx_eq : (x : Int) = z % (M : Int) := Int.toNat_of_nonneg hz_nonneg
  have hxz : (M : Int) ∣ (x : Int) - z := by
    rw [hx_eq]
    have h := Int.emod_add_mul_ediv z (M : Int)
    refine ⟨-(z / (M : Int)), ?_⟩
    rw [Int.mul_neg]
    omega
  have hm_dvd_M : (m : Int) ∣ (M : Int) := ⟨(n : Int), by simp [M]⟩
  have hn_dvd_M : (n : Int) ∣ (M : Int) := ⟨(m : Int), by simp [M, Int.mul_comm]⟩
  have hxm : (m : Int) ∣ (x : Int) - (a : Int) := by
    have h1 : (m : Int) ∣ (x : Int) - z := Int.dvd_trans hm_dvd_M hxz
    have h2 : (m : Int) ∣ z - (a : Int) := by
      refine ⟨u * ((b : Int) - (a : Int)), ?_⟩
      simp only [z]
      rw [Int.mul_assoc]
      omega
    have h3 := Int.dvd_add h1 h2
    have h4 : (x : Int) - z + (z - (a : Int)) = (x : Int) - (a : Int) := by omega
    rwa [h4] at h3
  have hxn : (n : Int) ∣ (x : Int) - (b : Int) := by
    have h1 : (n : Int) ∣ (x : Int) - z := Int.dvd_trans hn_dvd_M hxz
    have h2 : (n : Int) ∣ z - (b : Int) := by
      refine ⟨-v * ((b : Int) - (a : Int)), ?_⟩
      have hmu : (m : Int) * u = 1 - (n : Int) * v := by omega
      simp only [z]
      rw [hmu, Int.sub_mul, Int.one_mul, Int.neg_mul, Int.mul_assoc]
      have hcomm : (n : Int) * (-(v * ((b : Int) - (a : Int)))) =
          -((n : Int) * v * ((b : Int) - (a : Int))) := by
        rw [Int.mul_neg, Int.mul_assoc]
      have hassoc : (n : Int) * (v * ((b : Int) - (a : Int))) =
          (n : Int) * v * ((b : Int) - (a : Int)) := by
        rw [Int.mul_assoc]
      rw [hcomm, hassoc]
      omega
    have h3 := Int.dvd_add h1 h2
    have h4 : (x : Int) - z + (z - (b : Int)) = (x : Int) - (b : Int) := by omega
    rwa [h4] at h3
  exact ⟨x, mod_eq_of_dvd_sub_int hm hxm, mod_eq_of_dvd_sub_int hn hxn⟩

/-! ## Section 2: Euler's Totient Function -/

def totient (n : Nat) : Nat :=
  ((List.range n).filter (fun x => Nat.gcd x n == 1)).length

theorem count_not_dvd_range (m p : Nat) (hp : 0 < p) :
    ((List.range (m * p)).filter (fun x => decide (x % p ≠ 0))).length = m * (p - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : (m + 1) * p = m * p + p := Nat.succ_mul m p
    rw [hadd, List.range_add, List.filter_append, List.length_append, ih]
    have hblock : (((List.range p).map (fun j => m * p + j)).filter
        (fun x => decide (x % p ≠ 0))).length = p - 1 := by
      rw [List.filter_map, List.length_map]
      have hpred : ((fun x => decide (x % p ≠ 0)) ∘ (fun j => m * p + j)) =
          (fun j => decide (j % p ≠ 0)) := by
        funext j
        simp only [Function.comp_apply]
        have : (m * p + j) % p = j % p := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [this]
      rw [hpred]
      cases p with
      | zero => omega
      | succ p' =>
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [Nat.zero_mod, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [List.filter_map, List.length_map]
        have hall : ((List.range p').filter ((fun j => decide ¬j % (p' + 1) = 0) ∘ Nat.succ)) =
            List.range p' := by
          apply List.filter_eq_self.mpr
          intro j hj
          rw [List.mem_range] at hj
          simp only [Function.comp_apply, decide_eq_true_eq]
          have hlt : j + 1 < p' + 1 := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
        rw [hall, List.length_range]
        omega
    rw [hblock, Nat.succ_mul]

theorem totient_prime_pow (p k : Nat) (hp : IsPrime p) (hk : 1 ≤ k) :
    totient (p ^ k) = p ^ (k - 1) * (p - 1) := by
  unfold totient
  have hpow : p ^ k = p ^ (k - 1) * p := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.pow_succ]
  have hpred : (fun x => Nat.gcd x (p ^ k) == 1) = (fun x => decide (x % p ≠ 0)) := by
    funext x
    cases h : decide (x % p ≠ 0)
    · simp only [decide_eq_false_iff_not, ne_eq] at h
      have h0 : x % p = 0 := Classical.byContradiction h
      have hpx : p ∣ x := Nat.dvd_of_mod_eq_zero h0
      have hpk : p ∣ p ^ k := by
        rw [hpow]
        exact ⟨p ^ (k - 1), by rw [Nat.mul_comm]⟩
      have hpg : p ∣ Nat.gcd x (p ^ k) := Nat.dvd_gcd hpx hpk
      have hne : Nat.gcd x (p ^ k) ≠ 1 := by
        intro h1
        rw [h1] at hpg
        exact hp.ne_one (Nat.dvd_one.mp hpg)
      simp [hne]
    · simp only [decide_eq_true_eq] at h
      have hnd : ¬ p ∣ x := by
        intro hd
        exact h (Nat.mod_eq_zero_of_dvd hd)
      have hcop : Nat.gcd x p = 1 := by
        rw [Nat.gcd_comm]
        exact hp.coprime_of_not_dvd hnd
      have hcopk : Nat.gcd x (p ^ k) = 1 := coprime_pow_right k hcop
      simp [hcopk]
  rw [hpred, hpow]
  exact count_not_dvd_range (p ^ (k - 1)) p hp.pos

theorem totient_prime (p : Nat) (hp : IsPrime p) : totient p = p - 1 := by
  have h := totient_prime_pow p 1 hp (Nat.le_refl 1)
  simpa using h

/-! ## Section 3: Binomial Theorem, Fermat's Little Theorem, and Lifting The Exponent -/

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

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_zero_right, ih]
    omega

theorem succ_mul_choose_eq (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose, choose_zero_right]
      have h1 : choose n 1 = n := choose_one_right n
      rw [Nat.zero_add, h1]
      omega
    | succ k' =>
      have ih1 := ih (k' + 1)
      have ih2 := ih k'
      change (k' + 2) * (choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2)) =
        (n + 2) * choose (n + 1) (k' + 1)
      rw [Nat.mul_add, ih1]
      have hlhs : (k' + 2) * choose (n + 1) (k' + 1) =
          (k' + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) := by
        rw [Nat.succ_mul]
      rw [hlhs, ih2]
      have hchoose : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
      have hrhs : (n + 2) * choose (n + 1) (k' + 1) =
          (n + 1) * (choose n k' + choose n (k' + 1)) + choose (n + 1) (k' + 1) := by
        rw [Nat.succ_mul]
        conv => lhs; arg 1; rw [hchoose]
      rw [hrhs, Nat.mul_add]
      omega

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have h1 : k * choose p k = p * choose (p - 1) (k - 1) := by
    cases p with
    | zero => have := hp.pos; omega
    | succ p' =>
      cases k with
      | zero => omega
      | succ k' => exact succ_mul_choose_eq p' k'
  have hdvd : p ∣ k * choose p k := ⟨choose (p - 1) (k - 1), h1⟩
  have hnd : ¬ p ∣ k := by
    intro h
    have := Nat.le_of_dvd hk0 h
    omega
  exact dvd_of_coprime_dvd_mul_left (hp.coprime_of_not_dvd hnd) hdvd

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, Nat.mul_add, ih]

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange] at ih ⊢
    rw [ih, Nat.add_assoc]

theorem dvd_sumRange {d n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → d ∣ f i) :
    d ∣ sumRange n f := by
  induction n with
  | zero => exact Nat.dvd_zero d
  | succ n ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem binomial_theorem (a b n : Nat) :
    (a + b) ^ n = sumRange (n + 1) (fun i => choose n i * a ^ i * b ^ (n - i)) := by
  induction n with
  | zero => simp [sumRange, choose]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add]
    have h1 : sumRange (n + 1) (fun i => choose n i * a ^ i * b ^ (n - i)) * a =
        sumRange (n + 1) (fun i => choose n i * a ^ (i + 1) * b ^ (n - i)) := by
      rw [Nat.mul_comm, sumRange_mul_left]
      apply sumRange_congr
      intro i _
      rw [Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h2 : sumRange (n + 1) (fun i => choose n i * a ^ i * b ^ (n - i)) * b =
        sumRange (n + 1) (fun i => choose n i * a ^ i * b ^ (n + 1 - i)) := by
      rw [Nat.mul_comm, sumRange_mul_left]
      apply sumRange_congr
      intro i hi
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, h2]
    -- Split RHS: term 0 + middle terms (1..n) + term (n+1)
    rw [sumRange_shift (n + 1)]
    simp only [choose_zero_right, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    have hrhs_top : sumRange (n + 1) (fun i => choose (n + 1) (i + 1) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) =
        sumRange n (fun i => choose (n + 1) (i + 1) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) + a ^ (n + 1) := by
      simp only [sumRange, choose_self, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    rw [hrhs_top]
    -- Split h1 at top (i = n) and h2 at bottom (i = 0)
    have hh1 : sumRange (n + 1) (fun i => choose n i * a ^ (i + 1) * b ^ (n - i)) =
        sumRange n (fun i => choose n i * a ^ (i + 1) * b ^ (n - i)) + a ^ (n + 1) := by
      simp only [sumRange, choose_self, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    rw [hh1]
    rw [sumRange_shift n (fun i => choose n i * a ^ i * b ^ (n + 1 - i))]
    simp only [choose_zero_right, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    -- Combine middle sums
    have hmid :
        sumRange n (fun i => choose n i * a ^ (i + 1) * b ^ (n - i)) +
        sumRange n (fun i => choose n (i + 1) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) =
        sumRange n (fun i => choose (n + 1) (i + 1) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hsub, choose, Nat.add_mul, Nat.add_mul]
    omega

theorem fermat_little_mod {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := Nat.ne_of_gt hp.pos
    rw [Nat.zero_pow hp.pos]
  | succ a ih =>
    have hbin : (a + 1) ^ p =
        sumRange (p + 1) (fun i => choose p i * a ^ i * 1 ^ (p - i)) := binomial_theorem a 1 p
    have hsplit : (a + 1) ^ p = 1 + sumRange (p - 1) (fun i => choose p (i + 1) * a ^ (i + 1)) + a ^ p := by
      rw [hbin, sumRange_shift]
      simp only [choose_zero_right, Nat.pow_zero, Nat.one_pow, Nat.mul_one]
      have hstep : sumRange p (fun i => choose p (i + 1) * a ^ (i + 1)) =
          sumRange (p - 1) (fun i => choose p (i + 1) * a ^ (i + 1)) + a ^ p := by
        cases p with
        | zero => have := hp.pos; omega
        | succ p' =>
          simp only [Nat.add_sub_cancel, sumRange, choose_self, Nat.one_mul]
      rw [hstep]
      omega
    have hdvd_mid : p ∣ sumRange (p - 1) (fun i => choose p (i + 1) * a ^ (i + 1)) := by
      apply dvd_sumRange
      intro i hi
      have h1 : 0 < i + 1 := Nat.succ_pos i
      have h2 : i + 1 < p := by have := hp.pos; omega
      exact Nat.dvd_mul_right_of_dvd (prime_dvd_choose hp h1 h2) _
    rcases hdvd_mid with ⟨k, hk⟩
    rw [hsplit, hk]
    have hmod : (1 + p * k + a ^ p) % p = (a ^ p + 1) % p := by
      have : 1 + p * k + a ^ p = (a ^ p + 1) + k * p := by
        rw [Nat.mul_comm p k]; omega
      rw [this, Nat.add_mul_mod_self_right]
    rw [hmod, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have h1 : a ^ p % p = a % p := fermat_little_mod hp a
  have h2 : a ^ p = a ^ (p - 1) * a := by
    cases p with
    | zero => have := hp.pos; omega
    | succ p' => simp [Nat.pow_succ]
  have hdvd : p ∣ (a ^ (p - 1) - 1) * a := by
    have hge : 1 ≤ a ^ (p - 1) := by
      have ha0 : 0 < a := by
        cases a with
        | zero => exfalso; exact hnd (Nat.dvd_zero p)
        | succ _ => exact Nat.succ_pos _
      exact Nat.one_le_pow (p - 1) a ha0
    have hsub : (a ^ (p - 1) - 1) * a + a = a ^ p := by
      rw [Nat.sub_mul, Nat.one_mul, ← h2]
      have : a ≤ a ^ (p - 1) * a := Nat.le_mul_of_pos_left a hge
      omega
    have hmod0 : ((a ^ (p - 1) - 1) * a) % p = 0 := by
      have hmod1 : ((a ^ (p - 1) - 1) * a + a) % p = a % p := by rw [hsub, h1]
      rw [Nat.add_mod] at hmod1
      have hlt1 := Nat.mod_lt ((a ^ (p - 1) - 1) * a) hp.pos
      have hlt2 := Nat.mod_lt a hp.pos
      by_cases hsum : ((a ^ (p - 1) - 1) * a) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hmod1; omega
      · have hge_p : p ≤ ((a ^ (p - 1) - 1) * a) % p + a % p := by omega
        have hlt_2p : ((a ^ (p - 1) - 1) * a) % p + a % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hlt_2p] at hmod1
        omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  have hdvd2 : p ∣ a ^ (p - 1) - 1 := dvd_of_coprime_dvd_mul_right (hp.coprime_of_not_dvd hnd) hdvd
  rcases hdvd2 with ⟨k, hk⟩
  have hge : 1 ≤ a ^ (p - 1) := by
    have ha0 : 0 < a := by
      cases a with
      | zero => exfalso; exact hnd (Nat.dvd_zero p)
      | succ _ => exact Nat.succ_pos _
    exact Nat.one_le_pow (p - 1) a ha0
  have heq : a ^ (p - 1) = 1 + k * p := by rw [Nat.mul_comm k p]; omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := hp.ge_two; omega)]

/-- Lifting The Exponent (LTE) step for odd prime p:
    (1 + c * p^j)^p ≡ 1 + c * p^(j+1) (mod p^(j+2)) for j >= 1. -/
theorem lte_step {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (c j : Nat) (hj : 1 ≤ j) :
    ∃ t : Nat, (1 + c * p ^ j) ^ p = 1 + c * p ^ (j + 1) + t * p ^ (j + 2) := by
  have hp3 : 3 ≤ p := hp.ge_three_of_odd hodd
  have hbin : (c * p ^ j + 1) ^ p =
      sumRange (p + 1) (fun i => choose p i * (c * p ^ j) ^ i * 1 ^ (p - i)) :=
    binomial_theorem (c * p ^ j) 1 p
  have hcomm : 1 + c * p ^ j = c * p ^ j + 1 := Nat.add_comm _ _
  rw [hcomm, hbin]
  -- Split off i = 0, i = 1, and i = 2..p
  rw [sumRange_shift]
  simp only [choose_zero_right, Nat.pow_zero, Nat.one_pow, Nat.mul_one]
  have hshift2 : sumRange p (fun i => choose p (i + 1) * (c * p ^ j) ^ (i + 1)) =
      c * p ^ (j + 1) + sumRange (p - 1) (fun i => choose p (i + 2) * (c * p ^ j) ^ (i + 2)) := by
    cases p with
    | zero => omega
    | succ p' =>
      rw [Nat.add_sub_cancel, sumRange_shift]
      simp only [Nat.zero_add, choose_one_right, Nat.pow_one]
      have hterm1 : (p' + 1) * (c * (p' + 1) ^ j) = c * (p' + 1) ^ (j + 1) := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm1]
  rw [hshift2]
  -- Every remaining term i+2 (for 0 <= i < p - 1) is divisible by p^(j+2)
  have hdvd_rem : p ^ (j + 2) ∣
      sumRange (p - 1) (fun i => choose p (i + 2) * (c * p ^ j) ^ (i + 2)) := by
    apply dvd_sumRange
    intro i hi
    rw [Nat.mul_pow, ← Nat.pow_mul]
    by_cases htop : i + 2 = p
    · -- i + 2 = p: j * p >= j + 2 since p >= 3 and j >= 1
      rw [htop]
      have hexp : j + 2 ≤ j * p := by
        have : j * 3 ≤ j * p := Nat.mul_le_mul_left j hp3
        omega
      have hpow_dvd : p ^ (j + 2) ∣ p ^ (j * p) := Nat.pow_dvd_pow p hexp
      have hmul : choose p p * (c ^ p * p ^ (j * p)) = (choose p p * c ^ p) * p ^ (j * p) := by
        rw [Nat.mul_assoc]
      rw [hmul]
      exact Nat.dvd_mul_left_of_dvd hpow_dvd _
    · -- 2 <= i + 2 < p: p | choose p (i+2) and p^(j+1) | p^(j*(i+2))
      have hlt : i + 2 < p := by omega
      have hd1 : p ∣ choose p (i + 2) := prime_dvd_choose hp (by omega) hlt
      have hexp : j + 1 ≤ j * (i + 2) := by
        have : j * 2 ≤ j * (i + 2) := Nat.mul_le_mul_left j (by omega)
        omega
      have hd2 : p ^ (j + 1) ∣ p ^ (j * (i + 2)) := Nat.pow_dvd_pow p hexp
      have hprod : p * p ^ (j + 1) ∣ choose p (i + 2) * p ^ (j * (i + 2)) :=
        Nat.mul_dvd_mul hd1 hd2
      have hpow_eq : p * p ^ (j + 1) = p ^ (j + 2) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      rw [hpow_eq] at hprod
      have hrearr : choose p (i + 2) * (c ^ (i + 2) * p ^ (j * (i + 2))) =
          c ^ (i + 2) * (choose p (i + 2) * p ^ (j * (i + 2))) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hrearr]
      exact Nat.dvd_mul_left_of_dvd hprod _
  rcases hdvd_rem with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [ht, Nat.mul_comm (p ^ (j + 2)) t]
  omega

/-! ## Section 4: Polynomial Root Bound mod p and Existence of a Primitive Root mod p -/

/-- Strong induction on Nat. -/
theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

/-- Horner evaluation of a polynomial with integer coefficients. -/
def evalPolyI : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyI cs x

/-- Factor theorem over Int: f(x) - f(r) = (x - r) * q(x) with exact degree and leading coeff. -/
theorem poly_factor_sub (f : List Int) (r : Int) :
    ∃ q : List Int,
      q.length = f.length - 1 ∧
      (2 ≤ f.length → q.getLast? = f.getLast?) ∧
      ∀ x : Int, evalPolyI f x - evalPolyI f r = (x - r) * evalPolyI q x := by
  induction f with
  | nil =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro hf; simp at hf
    · intro x; simp [evalPolyI]
  | cons c cs ih =>
    cases cs with
    | nil =>
      refine ⟨[], rfl, ?_, ?_⟩
      · intro hf; simp at hf
      · intro x; simp [evalPolyI]
    | cons c' cs' =>
      rcases ih with ⟨q', hlen', hlast', hfact'⟩
      refine ⟨evalPolyI (c' :: cs') r :: q', ?_, ?_, ?_⟩
      · simp [hlen']
      · intro _
        cases cs' with
        | nil =>
          have hq'nil : q' = [] := by
            cases q' with
            | nil => rfl
            | cons _ _ => simp at hlen'
          subst hq'nil
          simp [evalPolyI]
        | cons c'' cs'' =>
          have hq'ne : q' ≠ [] := by
            intro h; rw [h] at hlen'; simp at hlen'
          have h2 : 2 ≤ (c' :: c'' :: cs'').length := by simp
          have hl := hlast' h2
          cases q' with
          | nil => exact absurd rfl hq'ne
          | cons qh qt =>
            simp only [List.getLast?_cons_cons] at hl ⊢
            exact hl
      · intro x
        have h' := hfact' x
        have he1 : evalPolyI (c :: c' :: cs') x = c + x * evalPolyI (c' :: cs') x := rfl
        have he2 : evalPolyI (c :: c' :: cs') r = c + r * evalPolyI (c' :: cs') r := rfl
        have he3 : evalPolyI (evalPolyI (c' :: cs') r :: q') x =
            evalPolyI (c' :: cs') r + x * evalPolyI q' x := rfl
        rw [he1, he2, he3]
        have hstep : (c + x * evalPolyI (c' :: cs') x) - (c + r * evalPolyI (c' :: cs') r) =
            (x - r) * evalPolyI (c' :: cs') r + x * (evalPolyI (c' :: cs') x - evalPolyI (c' :: cs') r) := by
          rw [Int.sub_mul, Int.mul_sub]
          omega
        rw [hstep, h']
        have hcomm : x * ((x - r) * evalPolyI q' x) = (x - r) * (x * evalPolyI q' x) := by
          rw [← Int.mul_assoc, Int.mul_comm x (x - r), Int.mul_assoc]
        rw [hcomm, ← Int.mul_add]

theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, x ∈ l → p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp <;> omega
    · have hq : q a = true := h a (List.mem_cons_self) hp
      rw [hq]
      simp
      omega

theorem filter_length_le_succ_erase {α : Type} [DecidableEq α] (l : List α)
    (p : α → Bool) (r : α) (hr : r ∈ l) :
    (l.filter p).length ≤ (l.erase r |>.filter p).length + 1 := by
  induction l with
  | nil => cases hr
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases har : a = r
    · subst har
      simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons]
      cases p a <;> simp <;> omega
    · have hbeq : (a == r) = false := beq_false_of_ne har
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      have hrt : r ∈ t := by
        cases hr with
        | head => exact absurd rfl har
        | tail _ h => exact h
      have iht := ih hrt
      cases p a <;> simp <;> omega

theorem nodup_erase {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (r : α) :
    (l.erase r).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.erase_cons]
    by_cases har : a = r
    · subst har
      simp only [beq_self_eq_true, ↓reduceIte]
      exact h.2
    · rw [beq_false_of_ne har]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hmem => h.1 (List.mem_of_mem_erase hmem), ih h.2⟩

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (r : α) :
    r ∉ l.erase r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.erase_cons]
    by_cases har : a = r
    · subst har
      simp only [beq_self_eq_true, ↓reduceIte]
      exact h.1
    · rw [beq_false_of_ne har]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro hmem
      cases hmem with
      | head => exact har rfl
      | tail _ h' => exact ih h.2 h'

/-- Lagrange's polynomial root bound mod p: a polynomial of degree d with leading
    coefficient not divisible by prime p has at most d roots in any duplicate-free
    list of residues < p. -/
theorem poly_roots_le_deg {p : Nat} (hp : IsPrime p) (d : Nat) :
    ∀ (f : List Int) (S : List Nat) (lead : Int),
      f.length = d + 1 →
      f.getLast? = some lead →
      ¬ ((p : Int) ∣ lead) →
      S.Nodup →
      (∀ x, x ∈ S → x < p) →
      (S.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI f (x : Int)))).length ≤ d := by
  induction d with
  | zero =>
    intro f S lead hlen hlast hlead _ _
    cases f with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        have hempty : S.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI [c] (x : Int))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x _
          simp only [evalPolyI, Int.mul_zero, Int.add_zero, decide_eq_true_eq]
          exact hlead
        rw [hempty]
        simp
  | succ d ih =>
    intro f S lead hlen hlast hlead hnd hlt
    by_cases hex : ∃ r, r ∈ S ∧ (p : Int) ∣ evalPolyI f (r : Int)
    · rcases hex with ⟨r, hrS, hrRoot⟩
      rcases poly_factor_sub f (r : Int) with ⟨q, hqlen, hqlast, hqfact⟩
      have hqlen' : q.length = d + 1 := by omega
      have hqlast' : q.getLast? = some lead := by
        rw [hqlast (by omega), hlast]
      let S' := S.erase r
      have hS'nd : S'.Nodup := nodup_erase hnd r
      have hS'lt : ∀ x, x ∈ S' → x < p := fun x hx => hlt x (List.mem_of_mem_erase hx)
      have hsub : (S'.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI f (x : Int)))).length ≤
          (S'.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI q (x : Int)))).length := by
        apply filter_length_le_of_imp
        intro x hxS' hxRoot
        simp only [decide_eq_true_eq] at hxRoot ⊢
        have hne : x ≠ r := by
          intro heq
          subst heq
          exact not_mem_erase_of_nodup hnd x hxS'
        have hdsub : (p : Int) ∣ evalPolyI f (x : Int) - evalPolyI f (r : Int) :=
          Int.dvd_sub hxRoot hrRoot
        rw [hqfact (x : Int)] at hdsub
        rcases hp.dvd_mul_int hdsub with hxr | hqx
        · exfalso
          have hxp : x < p := hS'lt x hxS'
          have hrp : r < p := hlt r hrS
          rcases hxr with ⟨k, hk⟩
          have hbd : -(p : Int) < (x : Int) - (r : Int) ∧ (x : Int) - (r : Int) < (p : Int) := by omega
          rw [hk] at hbd
          have hk0 : k = 0 := by
            by_cases hpos : k ≥ 1
            · have : (p : Int) * k ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left hpos (by omega)
              omega
            · by_cases hneg : k ≤ -1
              · have : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
                omega
              · omega
          rw [hk0] at hk
          omega
        · exact hqx
      have hih := ih q S' lead hqlen' hqlast' hlead hS'nd hS'lt
      have hstep := filter_length_le_succ_erase S
        (fun x : Nat => decide ((p : Int) ∣ evalPolyI f (x : Int))) r hrS
      change (S.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI f (x : Int)))).length ≤
        (S'.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI f (x : Int)))).length + 1 at hstep
      omega
    · have hempty : S.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI f (x : Int))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp only [decide_eq_true_eq]
        intro hd
        exact hex ⟨x, hx, hd⟩
      rw [hempty]
      simp

/-- Polynomial X^d - 1 represented in Horner coefficient list form. -/
def xPowSubOne (d : Nat) : List Int :=
  match d with
  | 0 => [0]
  | d' + 1 => (-1 : Int) :: (List.replicate d' (0 : Int) ++ [1])

theorem evalPolyI_replicate_zero_append (k : Nat) (x : Int) :
    evalPolyI (List.replicate k (0 : Int) ++ [1]) x = x ^ k := by
  induction k with
  | zero => simp [evalPolyI]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalPolyI, Int.zero_add, ih]
    rw [Int.pow_succ, Int.mul_comm]

theorem evalPolyI_xPowSubOne (d : Nat) (hd : 1 ≤ d) (x : Int) :
    evalPolyI (xPowSubOne d) x = x ^ d - 1 := by
  cases d with
  | zero => omega
  | succ d' =>
    simp only [xPowSubOne, evalPolyI, evalPolyI_replicate_zero_append]
    rw [Int.pow_succ, Int.mul_comm]
    omega

theorem xPowSubOne_length (d : Nat) (hd : 1 ≤ d) : (xPowSubOne d).length = d + 1 := by
  cases d with
  | zero => omega
  | succ d' => simp [xPowSubOne]

theorem getLast?_append_singleton {α : Type} (l : List α) (a : α) :
    (l ++ [a]).getLast? = some a := by
  induction l with
  | nil => simp
  | cons h t ih =>
    cases t with
    | nil => simp
    | cons h2 t2 =>
      simp only [List.cons_append, List.getLast?_cons_cons]
      exact ih

theorem xPowSubOne_last? (d : Nat) (hd : 1 ≤ d) :
    (xPowSubOne d).getLast? = some 1 := by
  cases d with
  | zero => omega
  | succ d' =>
    simp only [xPowSubOne]
    have hne : (List.replicate d' (0 : Int) ++ [1]) ≠ [] := by simp
    cases h : List.replicate d' (0 : Int) ++ [1] with
    | nil => exact absurd h hne
    | cons a t =>
      simp only [List.getLast?_cons_cons]
      rw [← h]
      exact getLast?_append_singleton _ 1

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hbt, hfab⟩
    have := hinj b a hfab
    subst this
    exact h.1 hbt

/-- For prime p and 1 <= d < p - 1, there exists x in {1, ..., p - 1} with x^d % p != 1. -/
theorem exists_not_pow_eq_one {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hd2 : d < p - 1) :
    ∃ x : Nat, 1 ≤ x ∧ x < p ∧ x ^ d % p ≠ 1 := by
  let S := (List.range (p - 1)).map (· + 1)
  have hSlen : S.length = p - 1 := by simp [S]
  have hSnd : S.Nodup := nodup_map_inj (fun _ _ h => by omega) List.nodup_range
  have hSlt : ∀ x, x ∈ S → x < p := by
    intro x hx
    simp only [S, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have := hp.pos; omega
  have hlead : ¬ ((p : Int) ∣ (1 : Int)) := by
    intro hdvd
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    exact hp.ne_one (Nat.dvd_one.mp hnat)
  have hbound := poly_roots_le_deg hp d (xPowSubOne d) S 1 (xPowSubOne_length d hd1)
    (xPowSubOne_last? d hd1) hlead hSnd hSlt
  have hnotall : ¬ (∀ x, x ∈ S → decide ((p : Int) ∣ evalPolyI (xPowSubOne d) (x : Int)) = true) := by
    intro hall
    have heq : S.filter (fun x : Nat => decide ((p : Int) ∣ evalPolyI (xPowSubOne d) (x : Int))) = S :=
      List.filter_eq_self.mpr hall
    rw [heq, hSlen] at hbound
    omega
  have hex : ∃ x, x ∈ S ∧ ¬ ((p : Int) ∣ evalPolyI (xPowSubOne d) (x : Int)) := by
    apply Classical.byContradiction
    intro hno
    apply hnotall
    intro x hx
    simp only [decide_eq_true_eq]
    apply Classical.byContradiction
    intro hnd
    exact hno ⟨x, hx, hnd⟩
  rcases hex with ⟨x, hxS, hxnd⟩
  simp only [S, List.mem_map, List.mem_range] at hxS
  rcases hxS with ⟨y, hy, rfl⟩
  refine ⟨y + 1, by omega, by have := hp.pos; omega, ?_⟩
  intro hmod1
  apply hxnd
  rw [evalPolyI_xPowSubOne d hd1 ((y + 1 : Nat) : Int)]
  have hpow : ((y + 1) ^ d) % p = 1 := hmod1
  have hge1 : 1 ≤ (y + 1) ^ d := Nat.one_le_pow d (y + 1) (Nat.succ_pos y)
  have hdnat : p ∣ (y + 1) ^ d - 1 := by
    have hdiv := Nat.div_add_mod ((y + 1) ^ d) p
    rw [hpow] at hdiv
    exact ⟨(y + 1) ^ d / p, by omega⟩
  have hdint : (p : Int) ∣ (((y + 1) ^ d - 1 : Nat) : Int) := Int.ofNat_dvd.mpr hdnat
  have hcast : (((y + 1) ^ d - 1 : Nat) : Int) = ((y + 1 : Nat) : Int) ^ d - 1 := by
    rw [Int.ofNat_sub hge1, Int.natCast_pow]
    rfl
  rwa [hcast] at hdint

/-- Multiplicative order predicate: d is the exact multiplicative order of a modulo q. -/
def IsOrder (a q d : Nat) : Prop :=
  0 < d ∧ a ^ d % q = 1 ∧ ∀ k : Nat, 0 < k → k < d → a ^ k % q ≠ 1

theorem pow_mod_eq_one_of_dvd {a q d n : Nat} (h : a ^ d % q = 1) (hdvd : d ∣ n) :
    a ^ n % q = 1 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow]
  -- need 1 % q = 1; deduce from h : a^d % q = 1 that q >= 2 or q = 0
  have h1 : 1 % q = 1 := by
    cases q with
    | zero => simp
    | succ q' =>
      cases q' with
      | zero => simp [Nat.mod_one] at h
      | succ q'' => exact Nat.mod_eq_of_lt (by omega)
  exact h1

theorem order_dvd_of_pow_eq_one {a q d n : Nat} (hord : IsOrder a q d)
    (hpow : a ^ n % q = 1) : d ∣ n := by
  have hdiv := Nat.div_add_mod n d
  let r := n % d
  have hrlt : r < d := Nat.mod_lt n hord.1
  have hmod1 : a ^ r % q = 1 := by
    have h1 : a ^ n = a ^ (d * (n / d)) * a ^ r := by
      rw [← Nat.pow_add, hdiv]
    have h2 : a ^ (d * (n / d)) % q = 1 := pow_mod_eq_one_of_dvd hord.2.1 ⟨n / d, rfl⟩
    rw [h1, Nat.mul_mod, h2, Nat.one_mul, Nat.mod_mod] at hpow
    exact hpow
  cases hr0 : r with
  | zero => exact Nat.dvd_of_mod_eq_zero hr0
  | succ r' =>
    exfalso
    rw [hr0] at hrlt hmod1
    exact hord.2.2 (r' + 1) (Nat.succ_pos r') hrlt hmod1

theorem isOrder_mod {a q d : Nat} (hord : IsOrder a q d) : IsOrder (a % q) q d := by
  refine ⟨hord.1, ?_, ?_⟩
  · rw [← Nat.pow_mod]; exact hord.2.1
  · intro k hk1 hk2
    rw [← Nat.pow_mod]
    exact hord.2.2 k hk1 hk2

theorem isOrder_mul_of_coprime {a b q d₁ d₂ : Nat}
    (ha : IsOrder a q d₁) (hb : IsOrder b q d₂) (hcop : Nat.gcd d₁ d₂ = 1) :
    IsOrder (a * b % q) q (d₁ * d₂) := by
  have hpos : 0 < d₁ * d₂ := Nat.mul_pos ha.1 hb.1
  have h1q : 1 % q = 1 := by
    cases q with
    | zero => simp
    | succ q' =>
      cases q' with
      | zero => have := ha.2.1; simp [Nat.mod_one] at this
      | succ _ => exact Nat.mod_eq_of_lt (by omega)
  have hpow : (a * b % q) ^ (d₁ * d₂) % q = 1 := by
    rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]
    have ha1 : a ^ (d₁ * d₂) % q = 1 := pow_mod_eq_one_of_dvd ha.2.1 ⟨d₂, rfl⟩
    have hb1 : b ^ (d₁ * d₂) % q = 1 := pow_mod_eq_one_of_dvd hb.2.1 ⟨d₁, Nat.mul_comm d₁ d₂⟩
    rw [ha1, hb1, Nat.one_mul, h1q]
  refine ⟨hpos, hpow, ?_⟩
  intro k hk0 hklt hkeq
  rw [← Nat.pow_mod, Nat.mul_pow] at hkeq
  -- Raise to d₂: a^(k * d₂) ≡ 1 (mod q)
  have ha_kd2 : a ^ (k * d₂) % q = 1 := by
    have hpow2 : (a ^ k * b ^ k) ^ d₂ % q = 1 := by
      rw [Nat.pow_mod, hkeq, Nat.one_pow, h1q]
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_mod] at hpow2
    have hb_kd2 : b ^ (k * d₂) % q = 1 := pow_mod_eq_one_of_dvd hb.2.1 ⟨k, Nat.mul_comm k d₂⟩
    rw [hb_kd2, Nat.mul_one, Nat.mod_mod] at hpow2
    exact hpow2
  have hd1_dvd : d₁ ∣ k := dvd_of_coprime_dvd_mul_right hcop (order_dvd_of_pow_eq_one ha ha_kd2)
  have hb_kd1 : b ^ (k * d₁) % q = 1 := by
    have hpow1 : (a ^ k * b ^ k) ^ d₁ % q = 1 := by
      rw [Nat.pow_mod, hkeq, Nat.one_pow, h1q]
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_mod] at hpow1
    have ha_kd1 : a ^ (k * d₁) % q = 1 := pow_mod_eq_one_of_dvd ha.2.1 ⟨k, Nat.mul_comm k d₁⟩
    rw [ha_kd1, Nat.one_mul, Nat.mod_mod] at hpow1
    exact hpow1
  have hd2_dvd : d₂ ∣ k := by
    rw [Nat.gcd_comm] at hcop
    exact dvd_of_coprime_dvd_mul_right hcop (order_dvd_of_pow_eq_one hb hb_kd1)
  have hprod_dvd : d₁ * d₂ ∣ k := mul_dvd_of_coprime hcop hd1_dvd hd2_dvd
  have := Nat.le_of_dvd hk0 hprod_dvd
  omega

/-- Every divisor of a prime power l^e is l^j for some j <= e. -/
theorem dvd_prime_pow_iff {l e d : Nat} (hl : IsPrime l) (hd : d ∣ l ^ e) :
    ∃ j : Nat, j ≤ e ∧ d = l ^ j := by
  induction e generalizing d with
  | zero =>
    simp only [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl 0, Nat.dvd_one.mp hd⟩
  | succ e ih =>
    by_cases hld : l ∣ d
    · rcases hld with ⟨d', rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm (l ^ e) l] at hd
      have hd' : d' ∣ l ^ e := Nat.dvd_of_mul_dvd_mul_left hl.pos hd
      rcases ih hd' with ⟨j, hje, rfl⟩
      exact ⟨j + 1, Nat.succ_le_succ hje, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop : Nat.gcd l d = 1 := hl.coprime_of_not_dvd hld
      have hcop_pow : Nat.gcd (l ^ (e + 1)) d = 1 := coprime_pow_left (e + 1) hcop
      have hd1 : d ∣ 1 := by
        have : d ∣ Nat.gcd (l ^ (e + 1)) d := Nat.dvd_gcd hd (Nat.dvd_refl d)
        rwa [hcop_pow] at this
      exact ⟨0, Nat.zero_le _, Nat.dvd_one.mp hd1⟩

/-- Every integer n >= 2 has a prime factor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ l : Nat, IsPrime l ∧ l ∣ n := by
  refine nat_strong_ind (P := fun n => 2 ≤ n → ∃ l : Nat, IsPrime l ∧ l ∣ n) ?_ n hn
  intro n ih hn
  by_cases hp : ∀ d, d ∣ n → d = 1 ∨ d = n
  · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
  · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro hno
      apply hp
      intro d hd
      apply Classical.byContradiction
      intro hne
      exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
    rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
    have hdpos : 0 < d := by
      cases d with
      | zero => rcases hdn with ⟨k, hk⟩; simp at hk; omega
      | succ _ => exact Nat.succ_pos _
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have hdlt : d < n := by omega
    have hd2 : 2 ≤ d := by omega
    rcases ih d hdlt hd2 with ⟨l, hl, hld⟩
    exact ⟨l, hl, Nat.dvd_trans hld hdn⟩

/-- Peel off the full prime power l^e || n for a prime l dividing n > 0. -/
theorem peel_prime_pow {n l : Nat} (hn : 0 < n) (hl : IsPrime l) (hd : l ∣ n) :
    ∃ e m : Nat, 1 ≤ e ∧ ¬ l ∣ m ∧ n = l ^ e * m := by
  refine nat_strong_ind (P := fun n => 0 < n → l ∣ n → ∃ e m : Nat, 1 ≤ e ∧ ¬ l ∣ m ∧ n = l ^ e * m) ?_ n hn hd
  intro n ih hn hd
  rcases hd with ⟨k, rfl⟩
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hn
    | succ _ => exact Nat.succ_pos _
  by_cases hlk : l ∣ k
  · have hklt : k < l * k := by
      have := hl.ge_two
      have : 2 * k ≤ l * k := Nat.mul_le_mul_right k this
      omega
    rcases ih k hklt hkpos hlk with ⟨e, m, he1, hnd, hkeq⟩
    refine ⟨e + 1, m, by omega, hnd, ?_⟩
    rw [hkeq, Nat.pow_succ, Nat.mul_comm (l ^ e) l, Nat.mul_assoc]
  · exact ⟨1, k, Nat.le_refl 1, hlk, by simp⟩

/-- If y^a ≡ 1 and y^b ≡ 1 (mod m), then y^(gcd a b) ≡ 1 (mod m). -/
theorem pow_gcd_mod_eq_one {y m : Nat} :
    ∀ a b : Nat, y ^ a % m = 1 → y ^ b % m = 1 → y ^ (Nat.gcd a b) % m = 1 := by
  refine nat_strong_ind (P := fun a => ∀ b : Nat, y ^ a % m = 1 → y ^ b % m = 1 → y ^ (Nat.gcd a b) % m = 1) ?_
  intro a iha b ha hb
  cases a with
  | zero => rw [Nat.gcd_zero_left]; exact hb
  | succ a' =>
    rw [Nat.gcd_rec]
    have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
    have hrem : y ^ (b % (a' + 1)) % m = 1 := by
      have hdiv := Nat.div_add_mod b (a' + 1)
      have hmul : y ^ ((a' + 1) * (b / (a' + 1))) % m = 1 :=
        pow_mod_eq_one_of_dvd ha ⟨b / (a' + 1), rfl⟩
      have hb' : (y ^ ((a' + 1) * (b / (a' + 1))) * y ^ (b % (a' + 1))) % m = 1 := by
        rw [← Nat.pow_add, hdiv]; exact hb
      rw [Nat.mul_mod, hmul, Nat.one_mul, Nat.mod_mod] at hb'
      exact hb'
    exact iha (b % (a' + 1)) hlt (a' + 1) hrem ha

/-- For prime p and prime power l^e | (p - 1), there exists an element of order l^e mod p. -/
theorem exists_order_prime_pow_mod_prime {p l e : Nat} (hp : IsPrime p) (hl : IsPrime l)
    (he : 1 ≤ e) (hdvd : l ^ e ∣ p - 1) :
    ∃ y : Nat, IsOrder y p (l ^ e) := by
  have hl_dvd : l ∣ p - 1 := Nat.dvd_trans (by
    cases e with
    | zero => omega
    | succ e' => exact ⟨l ^ e', by rw [Nat.pow_succ, Nat.mul_comm]⟩) hdvd
  let d₁ := (p - 1) / l
  have hp1_pos : 0 < p - 1 := by have := hp.ge_two; omega
  have hd₁_mul : d₁ * l = p - 1 := Nat.div_mul_cancel hl_dvd
  have hd₁_pos : 1 ≤ d₁ := by
    cases hd1 : d₁ with
    | zero => rw [hd1] at hd₁_mul; simp at hd₁_mul; omega
    | succ _ => exact Nat.succ_pos _
  have hd₁_lt : d₁ < p - 1 := by
    have := hl.ge_two
    have : d₁ * 2 ≤ d₁ * l := Nat.mul_le_mul_left d₁ this
    omega
  rcases exists_not_pow_eq_one hp hd₁_pos hd₁_lt with ⟨x, hx1, hxp, hxd1⟩
  have hnd_x : ¬ p ∣ x := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  let q := (p - 1) / (l ^ e)
  have hq_mul : q * l ^ e = p - 1 := Nat.div_mul_cancel hdvd
  let y := x ^ q % p
  have hy_pow_le : y ^ (l ^ e) % p = 1 := by
    rw [← Nat.pow_mod, ← Nat.pow_mul, hq_mul]
    exact fermat_little hp hnd_x
  have hy_pow_prev : y ^ (l ^ (e - 1)) % p ≠ 1 := by
    rw [← Nat.pow_mod, ← Nat.pow_mul]
    have hexp : q * l ^ (e - 1) = d₁ := by
      have h1 : q * l ^ (e - 1) * l = d₁ * l := by
        rw [Nat.mul_assoc]
        have hle : l ^ (e - 1) * l = l ^ e := by
          cases e with
          | zero => omega
          | succ e' => simp [Nat.pow_succ]
        rw [hle, hq_mul, hd₁_mul]
      exact Nat.eq_of_mul_eq_mul_right hl.pos h1
    rw [hexp]
    exact hxd1
  refine ⟨y, Nat.pos_of_ne_zero (by intro h; have := Nat.pow_pos hl.pos (n := e); omega), hy_pow_le, ?_⟩
  intro k hk0 hklt hkeq
  have hg1 : y ^ (Nat.gcd k (l ^ e)) % p = 1 := pow_gcd_mod_eq_one k (l ^ e) hkeq hy_pow_le
  have hgdvd : Nat.gcd k (l ^ e) ∣ l ^ e := Nat.gcd_dvd_right k (l ^ e)
  rcases dvd_prime_pow_iff hl hgdvd with ⟨j, hje, hgeq⟩
  have hjlt : j < e := by
    by_cases hjeq : j = e
    · subst hjeq
      have hle : l ^ j ∣ k := by rw [← hgeq]; exact Nat.gcd_dvd_left k (l ^ j)
      have := Nat.le_of_dvd hk0 hle
      omega
    · omega
  have hjle : j ≤ e - 1 := by omega
  have hdvd_prev : l ^ j ∣ l ^ (e - 1) := Nat.pow_dvd_pow l hjle
  rw [hgeq] at hg1
  exact hy_pow_prev (pow_mod_eq_one_of_dvd hg1 hdvd_prev)

/-- For prime p and any positive divisor m of p - 1, there exists an element of order m mod p. -/
theorem exists_order_dvd_sub_one {p m : Nat} (hp : IsPrime p) (hm : 0 < m) (hdvd : m ∣ p - 1) :
    ∃ y : Nat, IsOrder y p m := by
  refine nat_strong_ind (P := fun m => 0 < m → m ∣ p - 1 → ∃ y : Nat, IsOrder y p m) ?_ m hm hdvd
  intro m ih hm hdvd
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨1, Nat.succ_pos 0, ?_, ?_⟩
    · rw [Nat.pow_one]; exact Nat.mod_eq_of_lt (by have := hp.ge_two; omega)
    · intro k hk0 hk1; omega
  · have hm2 : 2 ≤ m := by omega
    rcases exists_prime_dvd hm2 with ⟨l, hl, hlm⟩
    rcases peel_prime_pow hm hl hlm with ⟨e, m', he1, hnd, rfl⟩
    have hm'pos : 0 < m' := by
      cases m' with
      | zero => simp at hm
      | succ _ => exact Nat.succ_pos _
    have hle_gt1 : 1 < l ^ e := by
      have h1 : l ^ 1 ≤ l ^ e := Nat.pow_le_pow_right hl.pos he1
      have := hl.ge_two
      simp at h1; omega
    have hm'lt : m' < l ^ e * m' := by
      have : 2 * m' ≤ l ^ e * m' := Nat.mul_le_mul_right m' (by omega)
      omega
    have hdvd_le : l ^ e ∣ p - 1 := Nat.dvd_trans ⟨m', rfl⟩ hdvd
    have hdvd_m' : m' ∣ p - 1 := Nat.dvd_trans ⟨l ^ e, Nat.mul_comm (l ^ e) m'⟩ hdvd
    rcases exists_order_prime_pow_mod_prime hp hl he1 hdvd_le with ⟨y₁, hy₁⟩
    rcases ih m' hm'lt hm'pos hdvd_m' with ⟨y₂, hy₂⟩
    have hcop : Nat.gcd (l ^ e) m' = 1 := coprime_pow_left e (hl.coprime_of_not_dvd hnd)
    exact ⟨y₁ * y₂ % p, isOrder_mul_of_coprime hy₁ hy₂ hcop⟩

/-- Existence of a primitive root modulo every prime p. -/
theorem exists_primitive_root_prime {p : Nat} (hp : IsPrime p) :
    ∃ g : Nat, 1 ≤ g ∧ g < p ∧ IsOrder g p (p - 1) := by
  have hp1 : 0 < p - 1 := by have := hp.ge_two; omega
  rcases exists_order_dvd_sub_one hp hp1 (Nat.dvd_refl (p - 1)) with ⟨g0, hg0⟩
  let g := g0 % p
  have hg : IsOrder g p (p - 1) := isOrder_mod hg0
  have hglt : g < p := Nat.mod_lt g0 hp.pos
  have hgpos : 1 ≤ g := by
    cases hg0' : g with
    | zero =>
      have hpow := hg.2.1
      rw [hg0', Nat.zero_pow hp1, Nat.zero_mod] at hpow
      omega
    | succ _ => exact Nat.succ_pos _
  exact ⟨g, hgpos, hglt, hg⟩

/-! ## Section 5: Lifting a Primitive Root from p to p^k (Odd Prime p) -/

/-- Exact standard definition of a primitive root modulo q. -/
def IsPrimitiveRoot (g q : Nat) : Prop :=
  Nat.gcd g q = 1 ∧
  g ^ totient q % q = 1 ∧
  ∀ d : Nat, 0 < d → d < totient q → g ^ d % q ≠ 1

/-- Adjusting a primitive root mod p so that g^(p-1) ≢ 1 (mod p^2). -/
theorem exists_good_primitive_root_prime {p : Nat} (hp : IsPrime p) :
    ∃ g : Nat, 1 ≤ g ∧ IsOrder g p (p - 1) ∧ g ^ (p - 1) % (p * p) ≠ 1 := by
  rcases exists_primitive_root_prime hp with ⟨g, hg1, hgp, hgord⟩
  by_cases hmod : g ^ (p - 1) % (p * p) ≠ 1
  · exact ⟨g, hg1, hgord, hmod⟩
  · have hmod1 : g ^ (p - 1) % (p * p) = 1 := Classical.byContradiction hmod
    refine ⟨g + p, by omega, ?_, ?_⟩
    · have hgp_mod : (g + p) % p = g % p := by
        rw [Nat.add_mod_right]
      have h1 := isOrder_mod hgord
      rw [← hgp_mod] at h1
      -- isOrder_mod in reverse
      refine ⟨h1.1, ?_, ?_⟩
      · have := h1.2.1; rwa [← Nat.pow_mod] at this
      · intro k hk0 hklt hkeq
        apply h1.2.2 k hk0 hklt
        rwa [← Nat.pow_mod]
    · -- (g + p)^(p - 1) = g^(p - 1) + (p - 1) * g^(p - 2) * p + p^2 * (...)
      have hbin : (p + g) ^ (p - 1) =
          sumRange (p - 1 + 1) (fun i => choose (p - 1) i * p ^ i * g ^ (p - 1 - i)) :=
        binomial_theorem p g (p - 1)
      have hcomm : g + p = p + g := Nat.add_comm g p
      rw [hcomm, hbin]
      -- Split i = 0, i = 1, and i >= 2
      have hsplit : sumRange (p - 1 + 1) (fun i => choose (p - 1) i * p ^ i * g ^ (p - 1 - i)) =
          g ^ (p - 1) + (p - 1) * p * g ^ (p - 2) +
          sumRange (p - 2) (fun i => choose (p - 1) (i + 2) * p ^ (i + 2) * g ^ (p - 1 - (i + 2))) := by
        cases p with
        | zero => have := hp.ge_two; omega
        | succ p' =>
          cases p' with
          | zero => have := hp.ge_two; omega
          | succ p'' =>
            have h1 : p'' + 1 + 1 - 1 + 1 = p'' + 2 := by omega
            have h2 : p'' + 1 + 1 - 1 = p'' + 1 := by omega
            have h3 : p'' + 1 + 1 - 2 = p'' := by omega
            rw [h1, h2, h3, sumRange_shift, sumRange_shift]
            simp only [Nat.zero_add, choose_zero_right, choose_one_right, Nat.pow_zero,
              Nat.pow_one, Nat.one_mul, Nat.sub_zero, Nat.add_sub_cancel]
            have hcongr : sumRange p'' (fun i => choose (p'' + 1) (i + 1 + 1) *
                (p'' + 1 + 1) ^ (i + 1 + 1) * g ^ (p'' + 1 - (i + 1 + 1))) =
                sumRange p'' (fun i => choose (p'' + 1) (i + 2) *
                (p'' + 1 + 1) ^ (i + 2) * g ^ (p'' + 1 - (i + 2))) := rfl
            rw [hcongr]
            omega
      rw [hsplit]
      have hdvd_rem : p * p ∣
          sumRange (p - 2) (fun i => choose (p - 1) (i + 2) * p ^ (i + 2) * g ^ (p - 1 - (i + 2))) := by
        apply dvd_sumRange
        intro i _
        have hpow2 : p * p ∣ p ^ (i + 2) := by
          have : p ^ 2 ∣ p ^ (i + 2) := Nat.pow_dvd_pow p (by omega)
          simpa [Nat.pow_two] using this
        have hrearr : choose (p - 1) (i + 2) * p ^ (i + 2) * g ^ (p - 1 - (i + 2)) =
            (choose (p - 1) (i + 2) * g ^ (p - 1 - (i + 2))) * p ^ (i + 2) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        rw [hrearr]
        exact Nat.dvd_mul_left_of_dvd hpow2 _
      rcases hdvd_rem with ⟨R, hR⟩
      rw [hR]
      intro hcontra
      have hmod_mid : ((p - 1) * p * g ^ (p - 2)) % (p * p) = 0 := by
        have h1 : (g ^ (p - 1) + (p - 1) * p * g ^ (p - 2) + p * p * R) % (p * p) =
            (1 + ((p - 1) * p * g ^ (p - 2)) % (p * p)) % (p * p) := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.add_mod, hmod1]
        rw [h1] at hcontra
        have hpp_gt1 : 1 < p * p := by
          have := hp.ge_two
          have : 2 * 2 ≤ p * p := Nat.mul_le_mul this this
          omega
        have hlt := Nat.mod_lt ((p - 1) * p * g ^ (p - 2)) (Nat.mul_pos hp.pos hp.pos)
        by_cases hsum : 1 + ((p - 1) * p * g ^ (p - 2)) % (p * p) < p * p
        · rw [Nat.mod_eq_of_lt hsum] at hcontra; omega
        · have hge : p * p ≤ 1 + ((p - 1) * p * g ^ (p - 2)) % (p * p) := by omega
          have hlt2 : 1 + ((p - 1) * p * g ^ (p - 2)) % (p * p) - p * p < p * p := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hcontra
          omega
      have hdvd_pp : p * p ∣ (p - 1) * p * g ^ (p - 2) := Nat.dvd_of_mod_eq_zero hmod_mid
      have hrearr : (p - 1) * p * g ^ (p - 2) = p * ((p - 1) * g ^ (p - 2)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm]
      rw [hrearr] at hdvd_pp
      have hdvd_p : p ∣ (p - 1) * g ^ (p - 2) := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd_pp
      rcases hp.dvd_mul hdvd_p with h1 | h2
      · have hp1_pos : 0 < p - 1 := by have := hp.ge_two; omega
        have := Nat.le_of_dvd hp1_pos h1
        omega
      · have hpg : p ∣ g := hp.dvd_pow h2
        have := Nat.le_of_dvd (by omega) hpg
        omega

/-- LTE induction: for a good primitive root g mod odd prime p,
    g^(p^(j-1)*(p-1)) = 1 + c * p^j with ¬ p ∣ c for all j >= 1. -/
theorem good_root_lte {p g : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hgord : IsOrder g p (p - 1)) (hgn : g ^ (p - 1) % (p * p) ≠ 1) :
    ∀ j : Nat, 1 ≤ j → ∃ c : Nat, ¬ p ∣ c ∧ g ^ (p ^ (j - 1) * (p - 1)) = 1 + c * p ^ j := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j ih =>
    intro _
    cases j with
    | zero =>
      -- Base case j = 1: g^(p - 1) ≡ 1 (mod p) and ≢ 1 (mod p^2)
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      have hdiv := Nat.div_add_mod (g ^ (p - 1)) p
      rw [hgord.2.1] at hdiv
      have heq : g ^ (p - 1) = 1 + (g ^ (p - 1) / p) * p ^ 1 := by
        rw [Nat.pow_one, Nat.mul_comm (g ^ (p - 1) / p) p]; omega
      refine ⟨g ^ (p - 1) / p, ?_, heq⟩
      intro hpc
      rcases hpc with ⟨k, hk⟩
      apply hgn
      rw [heq, hk, Nat.pow_one]
      have hrearr : 1 + p * k * p = 1 + k * (p * p) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hrearr, Nat.add_mul_mod_self_right]
      have hpp_gt1 : 1 < p * p := by
        have := hp.ge_two
        have : 2 * 2 ≤ p * p := Nat.mul_le_mul this this
        omega
      exact Nat.mod_eq_of_lt hpp_gt1
    | succ j' =>
      -- Inductive step from j'+1 to j'+2
      rcases ih (Nat.succ_pos j') with ⟨c, hnd, heq⟩
      have hexp : p ^ (j' + 1) * (p - 1) = (p ^ j' * (p - 1)) * p := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      have hsub1 : j' + 1 + 1 - 1 = j' + 1 := Nat.add_sub_cancel (j' + 1) 1
      have hsub0 : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
      rw [hsub0] at heq
      rw [hsub1, hexp, Nat.pow_mul, heq]
      rcases lte_step hp hodd c (j' + 1) (Nat.succ_pos j') with ⟨t, ht⟩
      refine ⟨c + t * p, ?_, ?_⟩
      · intro hpc
        have htp : p ∣ t * p := ⟨t, Nat.mul_comm t p⟩
        have hc : p ∣ c := (Nat.dvd_add_left htp).mp hpc
        exact hnd hc
      · rw [ht, Nat.add_mul]
        have hpow : p * p ^ (j' + 2) = p ^ (j' + 3) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
        have hrearr : t * p * p ^ (j' + 2) = t * p ^ (j' + 3) := by
          rw [Nat.mul_assoc, hpow]
        have heq1 : j' + 1 + 1 = j' + 2 := rfl
        have heq2 : j' + 1 + 2 = j' + 3 := rfl
        rw [heq1, heq2, hrearr]
        omega

/-- Every odd prime power q = p^k (p odd prime, k >= 1) has a primitive root. -/
theorem exists_primitive_root_odd_prime_pow {p k : Nat} (hp : IsPrime p)
    (hodd : p % 2 = 1) (hk : 1 ≤ k) :
    ∃ g : Nat, IsPrimitiveRoot g (p ^ k) := by
  rcases exists_good_primitive_root_prime hp with ⟨g, _, hgord, hgn⟩
  have hlte := good_root_lte hp hodd hgord hgn
  have hphi : totient (p ^ k) = p ^ (k - 1) * (p - 1) := totient_prime_pow p k hp hk
  have hcop : Nat.gcd g (p ^ k) = 1 := by
    have hnd : ¬ p ∣ g := by
      intro hpg
      have h0 : g % p = 0 := Nat.mod_eq_zero_of_dvd hpg
      have h1 := hgord.2.1
      rw [Nat.pow_mod, h0, Nat.zero_pow (by have := hp.ge_two; omega), Nat.zero_mod] at h1
      omega
    have hc1 : Nat.gcd g p = 1 := by
      rw [Nat.gcd_comm]; exact hp.coprime_of_not_dvd hnd
    exact coprime_pow_right k hc1
  have hpow_phi : g ^ (totient (p ^ k)) % (p ^ k) = 1 := by
    rw [hphi]
    rcases hlte k hk with ⟨c, _, heq⟩
    rw [heq, Nat.add_mul_mod_self_right]
    have hpk_gt1 : 1 < p ^ k := by
      have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
      have := hp.ge_two
      simp at h1; omega
    exact Nat.mod_eq_of_lt hpk_gt1
  refine ⟨g, hcop, hpow_phi, ?_⟩
  intro d hd0 hdlt hdeq
  -- g^d ≡ 1 (mod p^k) implies g^d ≡ 1 (mod p), so (p - 1) ∣ d
  have hmod_p : g ^ d % p = 1 := by
    have hp_dvd : p ∣ p ^ k := by
      cases k with
      | zero => omega
      | succ k' => exact ⟨p ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rcases hp_dvd with ⟨m, hm⟩
    have h1 := Nat.mod_mul_right_mod (g ^ d) p m
    rw [← hm, hdeq, Nat.mod_eq_of_lt (by have := hp.ge_two; omega)] at h1
    exact h1.symm
  have hp1_dvd : (p - 1) ∣ d := order_dvd_of_pow_eq_one hgord hmod_p
  let d' := Nat.gcd d (totient (p ^ k))
  have hd'eq : g ^ d' % (p ^ k) = 1 := pow_gcd_mod_eq_one d (totient (p ^ k)) hdeq hpow_phi
  have hd'_dvd_phi : d' ∣ p ^ (k - 1) * (p - 1) := by
    rw [← hphi]; exact Nat.gcd_dvd_right d (totient (p ^ k))
  have hp1_dvd_d' : (p - 1) ∣ d' := Nat.dvd_gcd hp1_dvd (by rw [hphi]; exact ⟨p ^ (k - 1), Nat.mul_comm _ _⟩)
  rcases hp1_dvd_d' with ⟨s, hs⟩
  have hs_dvd : s ∣ p ^ (k - 1) := by
    rw [hs, Nat.mul_comm (p ^ (k - 1)) (p - 1)] at hd'_dvd_phi
    exact Nat.dvd_of_mul_dvd_mul_left (by have := hp.ge_two; omega) hd'_dvd_phi
  rcases dvd_prime_pow_iff hp hs_dvd with ⟨r, hrle, rfl⟩
  -- Since d' <= d < phi = p^(k-1)*(p-1), we must have r < k - 1
  have hd'le : d' ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d (totient (p ^ k)))
  have hrlt : r < k - 1 := by
    by_cases hreq : r = k - 1
    · subst hreq
      rw [hphi] at hdlt
      rw [hs, Nat.mul_comm] at hd'le
      omega
    · omega
  -- Thus k >= 2 and r <= k - 2, so d' = (p - 1) * p^r divides p^(k-2) * (p - 1)
  have hk2 : 2 ≤ k := by omega
  have hrle2 : r ≤ k - 2 := by omega
  have hd'_dvd_prev : d' ∣ p ^ (k - 2) * (p - 1) := by
    rw [hs, Nat.mul_comm (p - 1) (p ^ r)]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hrle2) (p - 1)
  have hprev1 : g ^ (p ^ (k - 2) * (p - 1)) % (p ^ k) = 1 :=
    pow_mod_eq_one_of_dvd hd'eq hd'_dvd_prev
  -- Contradiction with LTE at j = k - 1!
  rcases hlte (k - 1) (by omega) with ⟨c, hnd_c, heq_c⟩
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at heq_c
  rw [heq_c] at hprev1
  have hpk_eq : p ^ k = p ^ (k - 1) * p := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.pow_succ]
  have hdvd_pk : p ^ k ∣ c * p ^ (k - 1) := by
    have hdiv := Nat.div_add_mod (1 + c * p ^ (k - 1)) (p ^ k)
    rw [hprev1] at hdiv
    exact ⟨(1 + c * p ^ (k - 1)) / (p ^ k), by omega⟩
  rw [hpk_eq, Nat.mul_comm c (p ^ (k - 1))] at hdvd_pk
  exact hnd_c (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hdvd_pk)

/-! ## Section 6: Surjectivity of Powers of a Primitive Root onto Units mod q -/

theorem length_erase_of_mem {α : Type} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases hax : a = x
    · subst hax; simp
    · rw [beq_false_of_ne hax]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hxt : x ∈ t := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      have := ih hxt
      omega

theorem mem_erase_of_ne {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.erase_cons]
    by_cases hay : a = y
    · subst hay
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ h => exact h
    · rw [beq_false_of_ne hay]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ h => exact List.mem_cons_of_mem a (ih h)

/-- Pigeonhole surjectivity: a duplicate-free list L contained in U with L.length = U.length
    contains every element of U. -/
theorem mem_of_nodup_subset_eq_length {α : Type} [DecidableEq α] :
    ∀ (L U : List α), L.Nodup → (∀ x, x ∈ L → x ∈ U) → L.length = U.length →
      ∀ y, y ∈ U → y ∈ L := by
  intro L
  induction L with
  | nil =>
    intro U _ _ hlen y hy
    cases U with
    | nil => cases hy
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro U hnd hsub hlen y hy
    rw [List.nodup_cons] at hnd
    by_cases hya : y = a
    · subst hya; exact List.mem_cons_self
    · have haU : a ∈ U := hsub a List.mem_cons_self
      have hlen_erase : t.length = (U.erase a).length := by
        have h1 := length_erase_of_mem haU
        simp only [List.length_cons] at hlen
        omega
      have hsub_erase : ∀ x, x ∈ t → x ∈ U.erase a := by
        intro x hxt
        have hxa : x ≠ a := fun h => hnd.1 (h ▸ hxt)
        exact mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hxt)) hxa
      have hy_erase : y ∈ U.erase a := mem_erase_of_ne hy hya
      exact List.mem_cons_of_mem a (ih (U.erase a) hnd.2 hsub_erase hlen_erase y hy_erase)

/-- Cancellation of a coprime factor modulo q. -/
theorem mod_eq_of_coprime_mul_mod_eq {c x y q : Nat} (hq : 0 < q)
    (hcop : Nat.gcd c q = 1) (heq : (c * x) % q = (c * y) % q) : x % q = y % q := by
  have h1 : (q : Int) ∣ ((c * x : Nat) : Int) - ((c * y : Nat) : Int) := by
    have hx := Nat.div_add_mod (c * x) q
    have hy := Nat.div_add_mod (c * y) q
    refine ⟨((c * x / q : Nat) : Int) - ((c * y / q : Nat) : Int), ?_⟩
    have hxI : ((q * (c * x / q) + (c * x) % q : Nat) : Int) = ((c * x : Nat) : Int) :=
      congrArg Int.ofNat hx
    have hyI : ((q * (c * y / q) + (c * y) % q : Nat) : Int) = ((c * y : Nat) : Int) :=
      congrArg Int.ofNat hy
    simp only [Int.natCast_add, Int.natCast_mul] at hxI hyI
    rw [heq] at hxI
    rw [Int.mul_sub]
    omega
  have h2 : (q : Int) ∣ (c : Int) * ((x : Int) - (y : Int)) := by
    simp only [Int.natCast_mul] at h1
    rw [Int.mul_sub]
    exact h1
  rcases bezout q c with ⟨u, v, huv⟩
  rw [Nat.gcd_comm, hcop] at huv
  rcases h2 with ⟨k, hk⟩
  have h3 : (q : Int) ∣ (x : Int) - (y : Int) := by
    refine ⟨u * ((x : Int) - (y : Int)) + v * k, ?_⟩
    have hmul : ((q : Int) * u + (c : Int) * v) * ((x : Int) - (y : Int)) =
        1 * ((x : Int) - (y : Int)) := congrArg (· * ((x : Int) - (y : Int))) huv
    rw [Int.one_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc] at hmul
    have hcomm : (c : Int) * (v * ((x : Int) - (y : Int))) =
        v * ((c : Int) * ((x : Int) - (y : Int))) := by
      rw [← Int.mul_assoc, Int.mul_comm (c : Int) v, Int.mul_assoc]
    rw [hcomm, hk] at hmul
    have hcomm2 : v * ((q : Int) * k) = (q : Int) * (v * k) := by
      rw [← Int.mul_assoc, Int.mul_comm v (q : Int), Int.mul_assoc]
    rw [hcomm2, ← Int.mul_add] at hmul
    exact hmul.symm
  exact mod_eq_of_dvd_sub_int hq h3

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (h : l.Nodup)
    (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hbt, hfab⟩
    have := hinj b a (List.mem_cons_of_mem a hbt) List.mem_cons_self hfab
    subst this
    exact h.1 hbt

/-- Surjectivity of powers of a primitive root modulo q onto all units mod q. -/
theorem primitive_root_surj {g q : Nat} (hq : 2 ≤ q) (hpr : IsPrimitiveRoot g q)
    (a : Nat) (ha : Nat.gcd a q = 1) :
    ∃ m : Nat, m < totient q ∧ g ^ m % q = a % q := by
  let U := (List.range q).filter (fun x => Nat.gcd x q == 1)
  let L := (List.range (totient q)).map (fun m => g ^ m % q)
  have hLlen : L.length = U.length := by
    simp [L, U, totient]
  have hLsub : ∀ x, x ∈ L → x ∈ U := by
    intro x hx
    simp only [L, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨m, _, rfl⟩
    simp only [U, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [gcd_mod_eq]
    exact coprime_pow_left m hpr.1
  have hLnd : L.Nodup := by
    apply nodup_map_on List.nodup_range
    intro m₁ m₂ hm₁ hm₂ heq
    rw [List.mem_range] at hm₁ hm₂
    by_cases hlt : m₁ < m₂
    · exfalso
      have hdiff_pos : 0 < m₂ - m₁ := by omega
      have hdiff_lt : m₂ - m₁ < totient q := by omega
      have hmul : (g ^ m₁ * 1) % q = (g ^ m₁ * g ^ (m₂ - m₁)) % q := by
        rw [Nat.mul_one, ← Nat.pow_add]
        have : m₁ + (m₂ - m₁) = m₂ := by omega
        rw [this]
        exact heq
      have hcancel := mod_eq_of_coprime_mul_mod_eq (by omega) (coprime_pow_left m₁ hpr.1) hmul
      rw [Nat.mod_eq_of_lt (by omega)] at hcancel
      exact hpr.2.2 (m₂ - m₁) hdiff_pos hdiff_lt hcancel.symm
    · by_cases hgt : m₂ < m₁
      · exfalso
        have hdiff_pos : 0 < m₁ - m₂ := by omega
        have hdiff_lt : m₁ - m₂ < totient q := by omega
        have hmul : (g ^ m₂ * 1) % q = (g ^ m₂ * g ^ (m₁ - m₂)) % q := by
          rw [Nat.mul_one, ← Nat.pow_add]
          have : m₂ + (m₁ - m₂) = m₁ := by omega
          rw [this]
          exact heq.symm
        have hcancel := mod_eq_of_coprime_mul_mod_eq (by omega) (coprime_pow_left m₂ hpr.1) hmul
        rw [Nat.mod_eq_of_lt (by omega)] at hcancel
        exact hpr.2.2 (m₁ - m₂) hdiff_pos hdiff_lt hcancel.symm
      · omega
  have haU : a % q ∈ U := by
    simp only [U, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨Nat.mod_lt a (by omega), by rw [gcd_mod_eq]; exact ha⟩
  have haL : a % q ∈ L := mem_of_nodup_subset_eq_length L U hLnd hLsub hLlen (a % q) haU
  simp only [L, List.mem_map, List.mem_range] at haL
  rcases haL with ⟨m, hm, heq⟩
  exact ⟨m, hm, heq⟩

/-! ## Section 7: Additive Decomposition of Even Residues and Resolution of Open Problem 25 -/

/-- Auxiliary: if a % q = b % q in Nat, then (q : Int) ∣ (a : Int) - (b : Int). -/
theorem int_dvd_sub_of_nat_mod_eq {a b q : Nat} (h : a % q = b % q) :
    (q : Int) ∣ (a : Int) - (b : Int) := by
  have ha := Nat.div_add_mod a q
  have hb := Nat.div_add_mod b q
  refine ⟨((a / q : Nat) : Int) - ((b / q : Nat) : Int), ?_⟩
  have haI : ((q * (a / q) + a % q : Nat) : Int) = (a : Int) := congrArg Int.ofNat ha
  have hbI : ((q * (b / q) + b % q : Nat) : Int) = (b : Int) := congrArg Int.ofNat hb
  simp only [Int.natCast_add, Int.natCast_mul] at haI hbI
  rw [h] at haI
  rw [Int.mul_sub]
  omega

/-- For any positive even integer N and any m : Nat, there exist u, v coprime to N
    such that u + v ≡ 2 * m (mod N). -/
theorem exists_coprime_sum_even (N : Nat) (hN : 0 < N) (heven : 2 ∣ N) (m : Nat) :
    ∃ u v : Nat, Nat.gcd u N = 1 ∧ Nat.gcd v N = 1 ∧ (u + v) % N = (2 * m) % N := by
  refine nat_strong_ind
    (P := fun N => 0 < N → 2 ∣ N → ∃ u v : Nat, Nat.gcd u N = 1 ∧ Nat.gcd v N = 1 ∧ (u + v) % N = (2 * m) % N)
    ?_ N hN heven
  intro N ih hN heven
  have hprime2 : IsPrime 2 := by
    refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
    have hdpos : 0 < d := by
      cases d with
      | zero => rcases hd with ⟨k, hk⟩; simp at hk
      | succ _ => exact Nat.succ_pos _
    have hdle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  rcases peel_prime_pow hN hprime2 heven with ⟨e₂, M, he₂, h2ndM, hNeq⟩
  by_cases hM1 : M = 1
  · -- Base case: N = 2^e₂
    subst hM1
    rw [Nat.mul_one] at hNeq
    -- Take u = 1, v = 2 * m + N - 1
    have hNge2 : 2 ≤ N := by
      rw [hNeq]
      have h1 : 2 ^ 1 ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by omega) he₂
      simpa using h1
    refine ⟨1, 2 * m + N - 1, Nat.gcd_one_left N, ?_, ?_⟩
    · -- v = 2 * m + N - 1 is odd, so gcd(v, 2^e₂) = 1
      have hv_odd : ¬ 2 ∣ (2 * m + N - 1) := by
        rcases heven with ⟨k, hk⟩
        intro h2v
        rcases h2v with ⟨t, ht⟩
        omega
      have hcop2 : Nat.gcd (2 * m + N - 1) 2 = 1 := by
        rw [Nat.gcd_comm]
        exact hprime2.coprime_of_not_dvd hv_odd
      rw [hNeq] at hcop2 ⊢
      exact coprime_pow_right e₂ hcop2
    · have hsum : 1 + (2 * m + N - 1) = 2 * m + N := by omega
      rw [hsum, Nat.add_mod_right]
  · -- Inductive step: M >= 2 is odd, so M has an odd prime factor l
    have hMpos : 0 < M := by
      cases M with
      | zero => rw [Nat.mul_zero] at hNeq; omega
      | succ _ => exact Nat.succ_pos _
    have hM2 : 2 ≤ M := by omega
    rcases exists_prime_dvd hM2 with ⟨l, hl, hlM⟩
    have hl_ne2 : l ≠ 2 := by
      intro h; subst h; exact h2ndM hlM
    have hl_odd : 3 ≤ l := by
      have := hl.ge_two; omega
    have hlN : l ∣ N := by
      rw [hNeq]; exact Nat.dvd_mul_left_of_dvd hlM _
    rcases peel_prime_pow hN hl hlN with ⟨el, K, hel, hlndK, hNeq2⟩
    have hKpos : 0 < K := by
      cases K with
      | zero => rw [Nat.mul_zero] at hNeq2; omega
      | succ _ => exact Nat.succ_pos _
    have h2K : 2 ∣ K := by
      rw [hNeq2] at heven
      have hcop2l : Nat.gcd 2 (l ^ el) = 1 :=
        coprime_pow_right el (hprime2.coprime_of_not_dvd (by
          intro h2l
          rcases hl.2 2 h2l with h | h <;> omega))
      exact dvd_of_coprime_dvd_mul_left hcop2l heven
    have hle_gt1 : 1 < l ^ el := by
      have h1 : l ^ 1 ≤ l ^ el := Nat.pow_le_pow_right hl.pos hel
      simp at h1; omega
    have hKlt : K < N := by
      rw [hNeq2]
      have : 2 * K ≤ l ^ el * K := Nat.mul_le_mul_right K (by omega)
      omega
    -- Apply IH to K (which is positive, even, and < N)
    rcases ih K hKlt hKpos h2K with ⟨u₁, v₁, hu₁, hv₁, hsum₁⟩
    -- Solve mod l^el
    have hmod_le : ∃ u₂ v₂ : Nat, Nat.gcd u₂ (l ^ el) = 1 ∧ Nat.gcd v₂ (l ^ el) = 1 ∧
        (u₂ + v₂) % (l ^ el) = (2 * m) % (l ^ el) := by
      by_cases hlm : l ∣ m
      · refine ⟨1, 2 * m + l ^ el - 1, Nat.gcd_one_left _, ?_, ?_⟩
        · have hnd : ¬ l ∣ (2 * m + l ^ el - 1) := by
            intro hd
            have h1 : l ∣ 2 * m + l ^ el := Nat.dvd_add (Nat.dvd_mul_left_of_dvd hlm 2)
              (by cases el with
                  | zero => omega
                  | succ el' => exact ⟨l ^ el', by rw [Nat.pow_succ, Nat.mul_comm]⟩)
            have hge1 : 1 ≤ 2 * m + l ^ el := by omega
            rcases h1 with ⟨A, hA⟩
            rcases hd with ⟨B, hB⟩
            have h1dvd : l ∣ 1 := ⟨A - B, by
              have hBA : B ≤ A := by
                by_cases hle : B ≤ A
                · exact hle
                · have hAB : A + 1 ≤ B := by omega
                  have : l * (A + 1) ≤ l * B := Nat.mul_le_mul_left l hAB
                  rw [Nat.mul_add, Nat.mul_one] at this
                  omega
              rw [Nat.mul_sub]
              omega⟩
            exact hl.ne_one (Nat.dvd_one.mp h1dvd)
          exact coprime_pow_right el (by rw [Nat.gcd_comm]; exact hl.coprime_of_not_dvd hnd)
        · have hsum : 1 + (2 * m + l ^ el - 1) = 2 * m + l ^ el := by omega
          rw [hsum, Nat.add_mod_right]
      · refine ⟨m, m, ?_, ?_, ?_⟩
        · exact coprime_pow_right el (by rw [Nat.gcd_comm]; exact hl.coprime_of_not_dvd hlm)
        · exact coprime_pow_right el (by rw [Nat.gcd_comm]; exact hl.coprime_of_not_dvd hlm)
        · have : m + m = 2 * m := by omega
          rw [this]
    rcases hmod_le with ⟨u₂, v₂, hu₂, hv₂, hsum₂⟩
    have hcop_leK : Nat.gcd (l ^ el) K = 1 := coprime_pow_left el (hl.coprime_of_not_dvd hlndK)
    have hle_pos : 0 < l ^ el := Nat.pow_pos hl.pos
    rcases crt_two hle_pos hKpos hcop_leK u₂ u₁ with ⟨u, hule, huK⟩
    rcases crt_two hle_pos hKpos hcop_leK v₂ v₁ with ⟨v, hvle, hvK⟩
    refine ⟨u, v, ?_, ?_, ?_⟩
    · rw [hNeq2]
      apply coprime_mul_right
      · rw [← gcd_mod_eq, hule, gcd_mod_eq]; exact hu₂
      · rw [← gcd_mod_eq, huK, gcd_mod_eq]; exact hu₁
    · rw [hNeq2]
      apply coprime_mul_right
      · rw [← gcd_mod_eq, hvle, gcd_mod_eq]; exact hv₂
      · rw [← gcd_mod_eq, hvK, gcd_mod_eq]; exact hv₁
    · -- (u + v) ≡ 2*m mod l^el and mod K, hence mod N = l^el * K
      have hmod1 : (u + v) % (l ^ el) = (2 * m) % (l ^ el) := by
        rw [Nat.add_mod, hule, hvle, ← Nat.add_mod, hsum₂]
      have hmod2 : (u + v) % K = (2 * m) % K := by
        rw [Nat.add_mod, huK, hvK, ← Nat.add_mod, hsum₁]
      have hd1 : ((l ^ el : Nat) : Int) ∣ ((u + v : Nat) : Int) - ((2 * m : Nat) : Int) :=
        int_dvd_sub_of_nat_mod_eq hmod1
      have hd2 : (K : Int) ∣ ((u + v : Nat) : Int) - ((2 * m : Nat) : Int) :=
        int_dvd_sub_of_nat_mod_eq hmod2
      have hdN : (N : Int) ∣ ((u + v : Nat) : Int) - ((2 * m : Nat) : Int) := by
        have hnat : l ^ el * K ∣ (((u + v : Nat) : Int) - ((2 * m : Nat) : Int)).natAbs :=
          mul_dvd_of_coprime hcop_leK (Int.ofNat_dvd_left.mp hd1) (Int.ofNat_dvd_left.mp hd2)
        rw [← hNeq2] at hnat
        exact Int.ofNat_dvd_left.mpr hnat
      exact mod_eq_of_dvd_sub_int hN hdN

/-- If g is a primitive root mod q and gcd(u, totient q) = 1, then g^u % q is a primitive root mod q. -/
theorem isPrimitiveRoot_pow_of_coprime {g q u : Nat} (hq : 2 ≤ q)
    (hpr : IsPrimitiveRoot g q) (hcop : Nat.gcd u (totient q) = 1) :
    IsPrimitiveRoot (g ^ u % q) q := by
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [gcd_mod_eq]; exact coprime_pow_left u hpr.1
  · rw [← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm u (totient q)]
    exact pow_mod_eq_one_of_dvd hpr.2.1 ⟨u, rfl⟩
  · intro d hd0 hdlt hdeq
    rw [← Nat.pow_mod, ← Nat.pow_mul] at hdeq
    have hphi_pos : 0 < totient q := by
      cases h : totient q with
      | zero => omega
      | succ _ => exact Nat.succ_pos _
    have hord : IsOrder g q (totient q) := ⟨hphi_pos, hpr.2.1, hpr.2.2⟩
    have hdvd : totient q ∣ u * d := order_dvd_of_pow_eq_one hord hdeq
    have hcop' : Nat.gcd (totient q) u = 1 := by rw [Nat.gcd_comm]; exact hcop
    have hphi_dvd_d : totient q ∣ d := dvd_of_coprime_dvd_mul_left hcop' hdvd
    have := Nat.le_of_dvd hd0 hphi_dvd_d
    omega

/-- Main Theorem (Nat form) — Resolution of Moree (2012) Open Problem 25:
    For every odd prime power q = p^k (p odd prime, k >= 1) and every a : Nat
    with gcd(a, q) = 1, there exist primitive roots g₁, g₂ modulo q (with 1 <= g₁, g₂ < q)
    such that a^2 ≡ g₁ * g₂ (mod q). -/
theorem moree_open_problem_25_nat
    (p k : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (hk : 1 ≤ k)
    (a : Nat) (ha : Nat.gcd a (p ^ k) = 1) :
    ∃ g₁ g₂ : Nat,
      1 ≤ g₁ ∧ g₁ < p ^ k ∧
      1 ≤ g₂ ∧ g₂ < p ^ k ∧
      IsPrimitiveRoot g₁ (p ^ k) ∧
      IsPrimitiveRoot g₂ (p ^ k) ∧
      (a * a) % (p ^ k) = (g₁ * g₂) % (p ^ k) := by
  let q := p ^ k
  have hq2 : 2 ≤ q := by
    have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have := hp.ge_two
    simp at h1; omega
  have hqpos : 0 < q := by omega
  rcases exists_primitive_root_odd_prime_pow hp hodd hk with ⟨g, hpr⟩
  rcases primitive_root_surj hq2 hpr a ha with ⟨m, _, hgm⟩
  have hphi : totient q = p ^ (k - 1) * (p - 1) := totient_prime_pow p k hp hk
  have hphi_pos : 0 < totient q := by
    rw [hphi]
    exact Nat.mul_pos (Nat.pow_pos hp.pos) (by have := hp.ge_two; omega)
  have hphi_even : 2 ∣ totient q := by
    rw [hphi]
    have h2p1 : 2 ∣ p - 1 := by
      have := hp.ge_three_of_odd hodd
      exact ⟨(p - 1) / 2, by omega⟩
    exact Nat.dvd_mul_left_of_dvd h2p1 _
  rcases exists_coprime_sum_even (totient q) hphi_pos hphi_even m with ⟨u, v, hu, hv, huv⟩
  let g₁ := g ^ u % q
  let g₂ := g ^ v % q
  have hg₁_pr : IsPrimitiveRoot g₁ q := isPrimitiveRoot_pow_of_coprime hq2 hpr hu
  have hg₂_pr : IsPrimitiveRoot g₂ q := isPrimitiveRoot_pow_of_coprime hq2 hpr hv
  have hg₁_lt : g₁ < q := Nat.mod_lt _ hqpos
  have hg₂_lt : g₂ < q := Nat.mod_lt _ hqpos
  have hg₁_pos : 1 ≤ g₁ := by
    cases h : g₁ with
    | zero =>
      have hcop := hg₁_pr.1
      rw [h, Nat.gcd_zero_left] at hcop
      omega
    | succ _ => exact Nat.succ_pos _
  have hg₂_pos : 1 ≤ g₂ := by
    cases h : g₂ with
    | zero =>
      have hcop := hg₂_pr.1
      rw [h, Nat.gcd_zero_left] at hcop
      omega
    | succ _ => exact Nat.succ_pos _
  have hcong : (a * a) % q = (g₁ * g₂) % q := by
    have h1 : (a * a) % q = (g ^ (2 * m)) % q := by
      rw [Nat.mul_mod, ← hgm, ← Nat.mul_mod, ← Nat.pow_add]
      have : m + m = 2 * m := by omega
      rw [this]
    have h2 : (g₁ * g₂) % q = (g ^ (u + v)) % q := by
      simp only [g₁, g₂]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    have hpow_eq : ∀ x y : Nat, x % totient q = y % totient q → g ^ x % q = g ^ y % q := by
      intro x y hxy
      have hred : ∀ z : Nat, g ^ z % q = g ^ (z % totient q) % q := by
        intro z
        have hdiv := Nat.div_add_mod z (totient q)
        have hmul : g ^ (totient q * (z / totient q)) % q = 1 :=
          pow_mod_eq_one_of_dvd hpr.2.1 ⟨z / totient q, rfl⟩
        conv => lhs; rw [← hdiv]
        rw [Nat.pow_add, Nat.mul_mod, hmul, Nat.one_mul, Nat.mod_mod]
      rw [hred x, hred y, hxy]
    rw [h1, h2]
    exact (hpow_eq (u + v) (2 * m) huv).symm
  exact ⟨g₁, g₂, hg₁_pos, hg₁_lt, hg₂_pos, hg₂_lt, hg₁_pr, hg₂_pr, hcong⟩

/-- Main Theorem (Int form) — Complete Resolution of Moree (2012) Open Problem 25:
    For every odd prime power q = p^k (p odd prime, k >= 1) and every integer a : Int
    with gcd(a, q) = 1, there exists a pair of primitive roots g₁, g₂ modulo q
    (with 1 <= g₁, g₂ < q) such that a^2 ≡ g₁ * g₂ (mod q). -/
theorem moree_open_problem_25
    (p k : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (hk : 1 ≤ k)
    (a : Int) (ha : Int.gcd a (p ^ k) = 1) :
    ∃ g₁ g₂ : Nat,
      1 ≤ g₁ ∧ g₁ < p ^ k ∧
      1 ≤ g₂ ∧ g₂ < p ^ k ∧
      IsPrimitiveRoot g₁ (p ^ k) ∧
      IsPrimitiveRoot g₂ (p ^ k) ∧
      ((p ^ k : Int) ∣ (a * a - (g₁ * g₂ : Int))) := by
  have ha_nat : Nat.gcd a.natAbs (p ^ k) = 1 := by
    simpa [Int.gcd] using ha
  rcases moree_open_problem_25_nat p k hp hodd hk a.natAbs ha_nat with
    ⟨g₁, g₂, hg₁1, hg₁lt, hg₂1, hg₂lt, hg₁pr, hg₂pr, hcong⟩
  refine ⟨g₁, g₂, hg₁1, hg₁lt, hg₂1, hg₂lt, hg₁pr, hg₂pr, ?_⟩
  have hsq : a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by
    exact Int.natAbs_mul_self.symm
  rw [hsq]
  have hcast : ((g₁ * g₂ : Nat) : Int) = (g₁ : Int) * (g₂ : Int) := Int.natCast_mul g₁ g₂
  rw [← hcast]
  exact int_dvd_sub_of_nat_mod_eq hcong

end MoreeOpenProblem25

#print axioms MoreeOpenProblem25.moree_open_problem_25
#print axioms MoreeOpenProblem25.moree_open_problem_25_nat
#print axioms MoreeOpenProblem25.exists_primitive_root_odd_prime_pow
#print axioms MoreeOpenProblem25.exists_coprime_sum_even
