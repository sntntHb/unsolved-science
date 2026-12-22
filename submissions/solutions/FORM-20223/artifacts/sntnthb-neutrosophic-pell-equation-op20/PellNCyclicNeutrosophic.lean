/-
  Open Problem 20 from Basheer, Ahmad, and Ali (2022):
  "Find an algorithm to solve Pell's Diophantine equation in the
   n-cyclic refined neutrosophic ring of integers."

  Complete, constructive, Init-only Lean 4 formalization for all n >= 1.
-/

namespace PellNCyclicNeutrosophic

/-! ## Section 1: Finite Integer Sums (`natSum`) -/

def natSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => natSum k f + f k

theorem natSum_zero (f : Nat → Int) : natSum 0 f = 0 := rfl

theorem natSum_succ (k : Nat) (f : Nat → Int) :
    natSum (k + 1) f = natSum k f + f k := rfl

theorem natSum_congr {k : Nat} {f g : Nat → Int}
    (h : ∀ i, i < k → f i = g i) : natSum k f = natSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [natSum_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem natSum_const_zero (k : Nat) : natSum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [natSum_succ, ih]

theorem natSum_add (k : Nat) (f g : Nat → Int) :
    natSum k (fun i => f i + g i) = natSum k f + natSum k g := by
  induction k with
  | zero => simp [natSum_zero]
  | succ m ih =>
    simp only [natSum_succ, ih]
    omega

theorem natSum_neg (k : Nat) (f : Nat → Int) :
    natSum k (fun i => -f i) = -natSum k f := by
  induction k with
  | zero => simp [natSum_zero]
  | succ m ih =>
    simp only [natSum_succ, ih]
    omega

theorem natSum_sub (k : Nat) (f g : Nat → Int) :
    natSum k (fun i => f i - g i) = natSum k f - natSum k g := by
  induction k with
  | zero => simp [natSum_zero]
  | succ m ih =>
    simp only [natSum_succ, ih]
    omega

theorem natSum_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    natSum k (fun i => c * f i) = c * natSum k f := by
  induction k with
  | zero => simp [natSum_zero]
  | succ m ih =>
    simp only [natSum_succ, ih, Int.mul_add]

theorem natSum_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    natSum k (fun i => f i * c) = natSum k f * c := by
  induction k with
  | zero => simp [natSum_zero]
  | succ m ih =>
    simp only [natSum_succ, ih, Int.add_mul]

theorem natSum_comm (a b : Nat) (f : Nat → Nat → Int) :
    natSum a (fun i => natSum b (fun j => f i j)) =
    natSum b (fun j => natSum a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [natSum_zero]
    symm
    exact natSum_const_zero b
  | succ m ih =>
    simp only [natSum_succ, ih]
    rw [← natSum_add]

theorem natSum_single {k j : Nat} (hj : j < k) (f : Nat → Int)
    (h0 : ∀ i, i < k → i ≠ j → f i = 0) : natSum k f = f j := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    simp only [natSum_succ]
    by_cases hjm : j = m
    · subst hjm
      have hpre : natSum j f = 0 := by
        rw [natSum_congr (g := fun _ => 0) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact natSum_const_zero j
      rw [hpre, Int.zero_add]
    · have hjlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
      have hm0 : f m = 0 := h0 m (Nat.lt_succ_self m) (fun h => hjm h.symm)
      rw [ih hjlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne), hm0, Int.add_zero]

theorem natSum_dvd {k : Nat} {d : Int} {f : Nat → Int}
    (h : ∀ i, i < k → d ∣ f i) : d ∣ natSum k f := by
  induction k with
  | zero => exact Int.dvd_zero d
  | succ m ih =>
    simp only [natSum_succ]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem natSum_append (a b : Nat) (f : Nat → Int) :
    natSum (a + b) f = natSum a f + natSum b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [natSum_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, natSum_succ, ih, natSum_succ]
    omega

theorem natSum_rev (n : Nat) (f : Nat → Int) :
    natSum n (fun i => f (n - 1 - i)) = natSum n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : natSum (m + 1) (fun i => f (m - i)) =
        f m + natSum m (fun j => f (m - 1 - j)) := by
      have hsplit : m + 1 = 1 + m := Nat.add_comm m 1
      rw [hsplit, natSum_append]
      simp only [natSum_succ, natSum_zero, Int.zero_add, Nat.sub_zero]
      congr 1
      apply natSum_congr
      intro j hj
      have : m - (1 + j) = m - 1 - j := by omega
      rw [this]
    have h2 : natSum (m + 1) (fun i => f (m + 1 - 1 - i)) =
        natSum (m + 1) (fun i => f (m - i)) := by
      apply natSum_congr
      intro i _
      simp
    rw [h2, h1, ih, natSum_succ, Int.add_comm]

theorem natSum_shift_mod {n : Nat} (hn : n > 0) (s : Nat) (f : Nat → Int) :
    natSum n (fun i => f ((i + s) % n)) = natSum n (fun i => f (i % n)) := by
  have hs : s % n < n := Nat.mod_lt s hn
  let r := s % n
  have h1 : natSum n (fun i => f ((i + s) % n)) = natSum n (fun i => f ((i + r) % n)) := by
    apply natSum_congr
    intro i _
    have hmod : (i + s) % n = (i + r) % n := by
      rw [Nat.add_mod i s n, Nat.add_mod i r n]
      simp [r]
    rw [hmod]
  rw [h1]
  have hsplit : n = (n - r) + r := by omega
  have hL : natSum n (fun i => f ((i + r) % n)) =
      natSum (n - r) (fun i => f ((i + r) % n)) +
      natSum r (fun j => f (((n - r + j) + r) % n)) := by
    conv => lhs; arg 1; rw [hsplit]
    exact natSum_append (n - r) r (fun i => f ((i + r) % n))
  have hR : natSum n (fun i => f (i % n)) =
      natSum r (fun i => f (i % n)) +
      natSum (n - r) (fun j => f ((r + j) % n)) := by
    have hsplit2 : n = r + (n - r) := by omega
    conv => lhs; arg 1; rw [hsplit2]
    exact natSum_append r (n - r) (fun i => f (i % n))
  rw [hL, hR, Int.add_comm]
  congr 1
  · apply natSum_congr
    intro j hj
    have hmod : (n - r + j + r) % n = j % n := by
      have : n - r + j + r = j + n := by omega
      rw [this, Nat.add_mod_right]
    rw [hmod]
  · apply natSum_congr
    intro i _
    rw [Nat.add_comm]

theorem natSum_sub_mod {n : Nat} (hn : n > 0) (k : Nat) (f : Nat → Int) :
    natSum n (fun i => f ((n + k - i) % n)) = natSum n (fun i => f (i % n)) := by
  have hrev := natSum_rev n (fun i => f ((n + k - i) % n))
  rw [← hrev]
  have hshift := natSum_shift_mod hn (k + 1) f
  rw [← hshift]
  apply natSum_congr
  intro i hi
  have h1 : n + k - (n - 1 - i) = i + (k + 1) := by omega
  rw [h1]

/-! ## Section 2: Cyclic Group Ring `Z[C_n]` (`ZCn n`) -/

@[ext]
structure ZCn (n : Nat) where
  coeff : Fin n → Int

namespace ZCn

def zero (n : Nat) : ZCn n := ⟨fun _ => 0⟩

def one (n : Nat) : ZCn n := ⟨fun k => if k.val = 0 then 1 else 0⟩

def add {n : Nat} (x y : ZCn n) : ZCn n :=
  ⟨fun k => x.coeff k + y.coeff k⟩

def neg {n : Nat} (x : ZCn n) : ZCn n :=
  ⟨fun k => -x.coeff k⟩

def sub {n : Nat} (x y : ZCn n) : ZCn n :=
  ⟨fun k => x.coeff k - y.coeff k⟩

def smul {n : Nat} (c : Int) (x : ZCn n) : ZCn n :=
  ⟨fun k => c * x.coeff k⟩

def getCoeff {n : Nat} (x : ZCn n) (i : Nat) : Int :=
  if hi : i < n then x.coeff ⟨i, hi⟩ else 0

theorem getCoeff_lt {n : Nat} (x : ZCn n) {i : Nat} (hi : i < n) :
    x.getCoeff i = x.coeff ⟨i, hi⟩ := by
  simp [getCoeff, hi]

def mul {n : Nat} (x y : ZCn n) : ZCn n :=
  ⟨fun k => natSum n (fun i => x.getCoeff i * y.getCoeff ((n + k.val - i) % n))⟩

instance (n : Nat) : Zero (ZCn n) := ⟨zero n⟩
instance (n : Nat) : One (ZCn n) := ⟨one n⟩
instance (n : Nat) : Add (ZCn n) := ⟨add⟩
instance (n : Nat) : Neg (ZCn n) := ⟨neg⟩
instance (n : Nat) : Sub (ZCn n) := ⟨sub⟩
instance (n : Nat) : Mul (ZCn n) := ⟨mul⟩

theorem zero_coeff {n : Nat} (k : Fin n) : (0 : ZCn n).coeff k = 0 := rfl
theorem one_coeff {n : Nat} (k : Fin n) : (1 : ZCn n).coeff k = if k.val = 0 then 1 else 0 := rfl
theorem add_coeff {n : Nat} (x y : ZCn n) (k : Fin n) : (x + y).coeff k = x.coeff k + y.coeff k := rfl
theorem neg_coeff {n : Nat} (x : ZCn n) (k : Fin n) : (-x).coeff k = -x.coeff k := rfl
theorem sub_coeff {n : Nat} (x y : ZCn n) (k : Fin n) : (x - y).coeff k = x.coeff k - y.coeff k := rfl
theorem smul_coeff {n : Nat} (c : Int) (x : ZCn n) (k : Fin n) : (smul c x).coeff k = c * x.coeff k := rfl

theorem mul_coeff {n : Nat} (x y : ZCn n) (k : Fin n) :
    (x * y).coeff k = natSum n (fun i => x.getCoeff i * y.getCoeff ((n + k.val - i) % n)) := rfl

theorem add_comm {n : Nat} (x y : ZCn n) : x + y = y + x := by
  ext k; simp [add_coeff, Int.add_comm]

theorem add_assoc {n : Nat} (x y z : ZCn n) : (x + y) + z = x + (y + z) := by
  ext k; simp [add_coeff, Int.add_assoc]

theorem zero_add {n : Nat} (x : ZCn n) : 0 + x = x := by
  ext k; simp [add_coeff, zero_coeff]

theorem add_zero {n : Nat} (x : ZCn n) : x + 0 = x := by
  ext k; simp [add_coeff, zero_coeff]

theorem add_neg_cancel {n : Nat} (x : ZCn n) : x + (-x) = 0 := by
  ext k; simp [add_coeff, neg_coeff, zero_coeff]; omega

theorem sub_eq_add_neg {n : Nat} (x y : ZCn n) : x - y = x + (-y) := by
  ext k; simp [sub_coeff, add_coeff, neg_coeff]; omega

theorem mul_zero {n : Nat} (x : ZCn n) : x * 0 = 0 := by
  ext k
  simp only [mul_coeff, zero_coeff]
  rw [natSum_congr (g := fun _ => 0)]
  · exact natSum_const_zero n
  · intro i hi
    have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    simp [getCoeff, hmod, zero_coeff]

theorem zero_mul {n : Nat} (x : ZCn n) : 0 * x = 0 := by
  ext k
  simp only [mul_coeff, zero_coeff]
  rw [natSum_congr (g := fun _ => 0)]
  · exact natSum_const_zero n
  · intro i hi
    simp [getCoeff, hi, zero_coeff]

theorem left_distrib {n : Nat} (x y z : ZCn n) : x * (y + z) = x * y + x * z := by
  ext k
  simp only [mul_coeff, add_coeff]
  rw [← natSum_add]
  apply natSum_congr
  intro i hi
  have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp [getCoeff, hi, hmod, add_coeff, Int.mul_add]

theorem right_distrib {n : Nat} (x y z : ZCn n) : (x + y) * z = x * z + y * z := by
  ext k
  simp only [mul_coeff, add_coeff]
  rw [← natSum_add]
  apply natSum_congr
  intro i hi
  have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp [getCoeff, hi, hmod, add_coeff, Int.add_mul]

theorem mul_neg {n : Nat} (x y : ZCn n) : x * (-y) = -(x * y) := by
  ext k
  simp only [mul_coeff, neg_coeff]
  rw [← natSum_neg]
  apply natSum_congr
  intro i hi
  have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp [getCoeff, hi, hmod, neg_coeff, Int.mul_neg]

theorem neg_mul {n : Nat} (x y : ZCn n) : (-x) * y = -(x * y) := by
  ext k
  simp only [mul_coeff, neg_coeff]
  rw [← natSum_neg]
  apply natSum_congr
  intro i hi
  have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp [getCoeff, hi, hmod, neg_coeff, Int.neg_mul]

theorem mul_sub {n : Nat} (x y z : ZCn n) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul {n : Nat} (x y z : ZCn n) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem one_mul {n : Nat} (x : ZCn n) : 1 * x = x := by
  ext k
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [mul_coeff]
  rw [natSum_single hn]
  · have hmod : (n + k.val - 0) % n = k.val := by
      rw [Nat.sub_zero, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    rw [getCoeff_lt _ hn, hmod, getCoeff_lt _ k.isLt]
    simp [one_coeff]
  · intro i hi hne
    simp [getCoeff, hi, one_coeff, hne]

theorem mul_comm {n : Nat} (x y : ZCn n) : x * y = y * x := by
  ext k
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [mul_coeff]
  have hsub := natSum_sub_mod hn k.val
    (fun j => y.getCoeff j * x.getCoeff ((n + k.val - j) % n))
  have hR : natSum n (fun i => y.getCoeff i * x.getCoeff ((n + k.val - i) % n)) =
      natSum n (fun i => y.getCoeff (i % n) * x.getCoeff ((n + k.val - i % n) % n)) := by
    apply natSum_congr
    intro i hi
    rw [Nat.mod_eq_of_lt hi]
  rw [hR, ← hsub]
  apply natSum_congr
  intro i hi
  rw [Int.mul_comm]
  congr 1
  have h1 : (n + k.val - (n + k.val - i) % n) % n = i := by
    have hlt : (n + k.val - i) % n < n := Nat.mod_lt _ hn
    by_cases hki : i ≤ k.val
    · have h2 : (n + k.val - i) % n = k.val - i := by
        have : n + k.val - i = (k.val - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have : n + k.val - (k.val - i) = i + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h2 : (n + k.val - i) % n = n + k.val - i := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      have : n + k.val - (n + k.val - i) = i := by omega
      rw [this, Nat.mod_eq_of_lt hi]
  rw [h1]

theorem mul_one {n : Nat} (x : ZCn n) : x * 1 = x := by
  rw [mul_comm, one_mul]

private theorem mod_sub_sub_eq {n k i j : Nat} (hn : n > 0) (hk : k < n) (hi : i < n) (hj : j < n) :
    (n + (n + k - i) % n - j) % n = (n + (n + k - j) % n - i) % n := by
  have h1 : (n + (n + k - i) % n - j) % n = (2 * n + k - i - j) % n := by
    by_cases hki : i ≤ k
    · have ha : (n + k - i) % n = k - i := by
        have : n + k - i = (k - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha]
      have hb : 2 * n + k - i - j = (n + (k - i) - j) + n := by omega
      rw [hb, Nat.add_mod_right]
    · have ha : (n + k - i) % n = n + k - i := Nat.mod_eq_of_lt (by omega)
      rw [ha]
      have hb : n + (n + k - i) - j = 2 * n + k - i - j := by omega
      rw [hb]
  have h2 : (n + (n + k - j) % n - i) % n = (2 * n + k - j - i) % n := by
    by_cases hkj : j ≤ k
    · have ha : (n + k - j) % n = k - j := by
        have : n + k - j = (k - j) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [ha]
      have hb : 2 * n + k - j - i = (n + (k - j) - i) + n := by omega
      rw [hb, Nat.add_mod_right]
    · have ha : (n + k - j) % n = n + k - j := Nat.mod_eq_of_lt (by omega)
      rw [ha]
      have hb : n + (n + k - j) - i = 2 * n + k - j - i := by omega
      rw [hb]
  rw [h1, h2]
  have : 2 * n + k - i - j = 2 * n + k - j - i := by omega
  rw [this]

theorem mul_assoc {n : Nat} (x y z : ZCn n) : (x * y) * z = x * (y * z) := by
  ext k
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [mul_coeff]
  have hL : natSum n (fun a => (x * y).getCoeff a * z.getCoeff ((n + k.val - a) % n)) =
      natSum n (fun a => natSum n (fun i =>
        x.getCoeff i * y.getCoeff ((n + a - i) % n) * z.getCoeff ((n + k.val - a) % n))) := by
    apply natSum_congr
    intro a ha
    rw [getCoeff_lt _ ha, mul_coeff, ← natSum_mul_right]
  have hR : natSum n (fun i => x.getCoeff i * (y * z).getCoeff ((n + k.val - i) % n)) =
      natSum n (fun i => natSum n (fun j =>
        x.getCoeff i * (y.getCoeff j * z.getCoeff ((n + (n + k.val - i) % n - j) % n)))) := by
    apply natSum_congr
    intro i _
    have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ hn
    rw [getCoeff_lt _ hmod, mul_coeff, ← natSum_mul_left]
  rw [hL, hR, natSum_comm]
  apply natSum_congr
  intro i hi
  -- Inner sum: shift a = (j + i) % n
  have hshift := natSum_shift_mod hn i
    (fun a => x.getCoeff i * y.getCoeff ((n + a - i) % n) * z.getCoeff ((n + k.val - a) % n))
  have hinner : natSum n (fun a =>
        x.getCoeff i * y.getCoeff ((n + a - i) % n) * z.getCoeff ((n + k.val - a) % n)) =
      natSum n (fun a =>
        x.getCoeff i * y.getCoeff ((n + a % n - i) % n) * z.getCoeff ((n + k.val - a % n) % n)) := by
    apply natSum_congr
    intro a ha
    rw [Nat.mod_eq_of_lt ha]
  rw [hinner, ← hshift]
  apply natSum_congr
  intro j hj
  rw [Int.mul_assoc]
  have hmod1 : (n + (j + i) % n - i) % n = j := by
    by_cases hji : j + i < n
    · rw [Nat.mod_eq_of_lt hji]
      have : n + (j + i) - i = j + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hji2 : (j + i) % n = j + i - n := by
        have hlt : j + i - n < n := by omega
        have heq : j + i = (j + i - n) + n := by omega
        conv => lhs; rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hji2]
      have : n + (j + i - n) - i = j := by omega
      rw [this, Nat.mod_eq_of_lt hj]
  have hmod2 : (n + k.val - (j + i) % n) % n = (n + (n + k.val - i) % n - j) % n := by
    have hstep1 : (n + (n + k.val - i) % n - j) % n = (2 * n + k.val - i - j) % n := by
      by_cases hki : i ≤ k.val
      · have ha : (n + k.val - i) % n = k.val - i := by
          have : n + k.val - i = (k.val - i) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ha]
        have hb : 2 * n + k.val - i - j = (n + (k.val - i) - j) + n := by omega
        rw [hb, Nat.add_mod_right]
      · have ha : (n + k.val - i) % n = n + k.val - i := Nat.mod_eq_of_lt (by omega)
        rw [ha]
        have hb : n + (n + k.val - i) - j = 2 * n + k.val - i - j := by omega
        rw [hb]
    rw [hstep1]
    by_cases hji : j + i < n
    · rw [Nat.mod_eq_of_lt hji]
      by_cases hkj : j + i ≤ k.val
      · have ha : n + k.val - (j + i) = (k.val - j - i) + n := by omega
        have hb : 2 * n + k.val - i - j = (k.val - j - i) + n + n := by omega
        rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod_right]
      · have ha : 2 * n + k.val - i - j = (n + k.val - (j + i)) + n := by omega
        rw [ha, Nat.add_mod_right]
    · have hji2 : (j + i) % n = j + i - n := by
        have hlt : j + i - n < n := by omega
        have heq : j + i = (j + i - n) + n := by omega
        conv => lhs; rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hji2]
      have ha : n + k.val - (j + i - n) = 2 * n + k.val - i - j := by omega
      rw [ha]
  rw [hmod1, hmod2]

instance (n : Nat) : Std.Associative (α := ZCn n) (· * ·) := ⟨mul_assoc⟩
instance (n : Nat) : Std.Commutative (α := ZCn n) (· * ·) := ⟨mul_comm⟩

theorem smul_add {n : Nat} (c : Int) (x y : ZCn n) :
    smul c (x + y) = smul c x + smul c y := by
  ext k; simp [smul_coeff, add_coeff, Int.mul_add]

theorem smul_sub {n : Nat} (c : Int) (x y : ZCn n) :
    smul c (x - y) = smul c x - smul c y := by
  ext k; simp [smul_coeff, sub_coeff, Int.mul_sub]

theorem smul_zero {n : Nat} (c : Int) : smul c (0 : ZCn n) = 0 := by
  ext k; simp [smul_coeff, zero_coeff]

theorem zero_smul {n : Nat} (x : ZCn n) : smul 0 x = 0 := by
  ext k; simp [smul_coeff, zero_coeff]

theorem one_smul {n : Nat} (x : ZCn n) : smul 1 x = x := by
  ext k; simp [smul_coeff]

theorem smul_smul {n : Nat} (a b : Int) (x : ZCn n) :
    smul a (smul b x) = smul (a * b) x := by
  ext k; simp [smul_coeff, Int.mul_assoc]

theorem add_smul {n : Nat} (a b : Int) (x : ZCn n) :
    smul (a + b) x = smul a x + smul b x := by
  ext k; simp [smul_coeff, add_coeff, Int.add_mul]

theorem smul_mul_left {n : Nat} (c : Int) (x y : ZCn n) :
    smul c x * y = smul c (x * y) := by
  ext k
  simp only [mul_coeff, smul_coeff, ← natSum_mul_left]
  apply natSum_congr
  intro i hi
  simp [getCoeff, hi, smul_coeff, Int.mul_assoc]

theorem smul_mul_right {n : Nat} (c : Int) (x y : ZCn n) :
    x * smul c y = smul c (x * y) := by
  rw [mul_comm, smul_mul_left, mul_comm]

theorem smul_cancel {n : Nat} {c : Int} (hc : c ≠ 0) {x y : ZCn n}
    (h : smul c x = smul c y) : x = y := by
  ext k
  have hk := congrArg (fun z : ZCn n => z.coeff k) h
  simp only [smul_coeff] at hk
  exact Int.eq_of_mul_eq_mul_left hc hk

end ZCn

/-! ## Section 3: The n-Cyclic Refined Neutrosophic Ring `Z_n(I)` (`ZNInt n`) -/

/--
  An element `a_0 + a_1 I_1 + ... + a_n I_n` of the n-cyclic refined neutrosophic
  ring of integers `Z_n(I)`.
  Index convention on `indet : Fin n → Int`:
  - `indet ⟨0, _⟩` is the coefficient `a_n` of the idempotent `I_n` (since `n ≡ 0 (mod n)`),
  - `indet ⟨k, _⟩` for `1 ≤ k < n` is the coefficient `a_k` of `I_k`.
-/
@[ext]
structure ZNInt (n : Nat) where
  a0 : Int
  indet : Fin n → Int

namespace ZNInt

def zero (n : Nat) : ZNInt n := ⟨0, fun _ => 0⟩

def one (n : Nat) : ZNInt n := ⟨1, fun _ => 0⟩

def add {n : Nat} (x y : ZNInt n) : ZNInt n :=
  ⟨x.a0 + y.a0, fun k => x.indet k + y.indet k⟩

def neg {n : Nat} (x : ZNInt n) : ZNInt n :=
  ⟨-x.a0, fun k => -x.indet k⟩

def sub {n : Nat} (x y : ZNInt n) : ZNInt n :=
  ⟨x.a0 - y.a0, fun k => x.indet k - y.indet k⟩

def mul {n : Nat} (x y : ZNInt n) : ZNInt n :=
  ⟨x.a0 * y.a0,
   fun k => x.a0 * y.indet k + x.indet k * y.a0 +
            (ZCn.mul ⟨x.indet⟩ ⟨y.indet⟩).coeff k⟩

instance (n : Nat) : Zero (ZNInt n) := ⟨zero n⟩
instance (n : Nat) : One (ZNInt n) := ⟨one n⟩
instance (n : Nat) : Add (ZNInt n) := ⟨add⟩
instance (n : Nat) : Neg (ZNInt n) := ⟨neg⟩
instance (n : Nat) : Sub (ZNInt n) := ⟨sub⟩
instance (n : Nat) : Mul (ZNInt n) := ⟨mul⟩

/-- Explicit ring isomorphism `Phi : Z_n(I) -> Z x Z[C_n]`. -/
def Phi {n : Nat} (x : ZNInt n) : Int × ZCn n :=
  (x.a0, ⟨fun k => if k.val = 0 then x.a0 + x.indet k else x.indet k⟩)

/-- Explicit inverse `PhiInv : Z x Z[C_n] -> Z_n(I)`. -/
def PhiInv {n : Nat} (u : Int) (c : ZCn n) : ZNInt n :=
  ⟨u, fun k => if k.val = 0 then c.coeff k - u else c.coeff k⟩

theorem Phi_PhiInv {n : Nat} (u : Int) (c : ZCn n) :
    Phi (PhiInv u c) = (u, c) := by
  simp only [Phi, PhiInv, Prod.mk.injEq, true_and]
  ext k
  by_cases h0 : k.val = 0
  · simp [h0]; omega
  · simp [h0]

theorem PhiInv_Phi {n : Nat} (x : ZNInt n) :
    PhiInv (Phi x).1 (Phi x).2 = x := by
  ext
  · rfl
  · rename_i k
    simp only [Phi, PhiInv]
    by_cases h0 : k.val = 0
    · simp [h0]; omega
    · simp [h0]

theorem Phi_injective {n : Nat} {x y : ZNInt n} (h : Phi x = Phi y) : x = y := by
  have h1 := congrArg (fun p => PhiInv p.1 p.2) h
  rw [PhiInv_Phi, PhiInv_Phi] at h1
  exact h1

theorem Phi_zero (n : Nat) : Phi (0 : ZNInt n) = (0, 0) := by
  simp only [Phi, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  ext k
  change (if k.val = 0 then (0 : Int) + 0 else 0) = 0
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp [h0]

theorem Phi_one (n : Nat) : Phi (1 : ZNInt n) = (1, 1) := by
  simp only [Phi, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  ext k
  change (if k.val = 0 then (1 : Int) + 0 else 0) = (if k.val = 0 then 1 else 0)
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp [h0]

theorem Phi_add {n : Nat} (x y : ZNInt n) :
    Phi (x + y) = ((Phi x).1 + (Phi y).1, (Phi x).2 + (Phi y).2) := by
  simp only [Phi, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  ext k
  simp only [ZCn.add_coeff]
  change (if k.val = 0 then (x.a0 + y.a0) + (x.indet k + y.indet k) else x.indet k + y.indet k) = _
  by_cases h0 : k.val = 0
  · simp [h0]; omega
  · simp [h0]

theorem Phi_neg {n : Nat} (x : ZNInt n) :
    Phi (-x) = (-(Phi x).1, -(Phi x).2) := by
  simp only [Phi, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  ext k
  simp only [ZCn.neg_coeff]
  change (if k.val = 0 then -x.a0 + -x.indet k else -x.indet k) = _
  by_cases h0 : k.val = 0
  · simp [h0]; omega
  · simp [h0]

theorem Phi_sub {n : Nat} (x y : ZNInt n) :
    Phi (x - y) = ((Phi x).1 - (Phi y).1, (Phi x).2 - (Phi y).2) := by
  simp only [Phi, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  ext k
  simp only [ZCn.sub_coeff]
  change (if k.val = 0 then (x.a0 - y.a0) + (x.indet k - y.indet k) else x.indet k - y.indet k) = _
  by_cases h0 : k.val = 0
  · simp [h0]; omega
  · simp [h0]

private theorem Phi_snd_eq {n : Nat} (x : ZNInt n) :
    (Phi x).2 = ZCn.smul x.a0 (1 : ZCn n) + ⟨x.indet⟩ := by
  ext k
  simp only [Phi, ZCn.add_coeff, ZCn.smul_coeff, ZCn.one_coeff]
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp [h0]

theorem Phi_mul {n : Nat} (x y : ZNInt n) :
    Phi (x * y) = ((Phi x).1 * (Phi y).1, (Phi x).2 * (Phi y).2) := by
  apply Prod.ext
  · rfl
  · rw [Phi_snd_eq, Phi_snd_eq, Phi_snd_eq]
    change ZCn.smul (x.a0 * y.a0) (1 : ZCn n) +
      ⟨fun k => x.a0 * y.indet k + x.indet k * y.a0 + (ZCn.mul ⟨x.indet⟩ ⟨y.indet⟩).coeff k⟩ =
      (ZCn.smul x.a0 (1 : ZCn n) + ⟨x.indet⟩) * (ZCn.smul y.a0 (1 : ZCn n) + ⟨y.indet⟩)
    rw [ZCn.right_distrib, ZCn.left_distrib, ZCn.left_distrib]
    rw [ZCn.smul_mul_left, ZCn.smul_mul_right, ZCn.one_mul, ZCn.smul_smul]
    rw [ZCn.smul_mul_left, ZCn.one_mul]
    rw [ZCn.smul_mul_right, ZCn.mul_one]
    ext k
    change (x.a0 * y.a0 * if k.val = 0 then 1 else 0) +
      (x.a0 * y.indet k + x.indet k * y.a0 + (⟨x.indet⟩ * ⟨y.indet⟩ : ZCn n).coeff k) =
      ((x.a0 * y.a0 * if k.val = 0 then 1 else 0) + x.a0 * y.indet k) +
      (y.a0 * x.indet k + (⟨x.indet⟩ * ⟨y.indet⟩ : ZCn n).coeff k)
    rw [Int.mul_comm y.a0 (x.indet k)]
    omega

theorem mul_comm {n : Nat} (x y : ZNInt n) : x * y = y * x := by
  apply Phi_injective
  rw [Phi_mul, Phi_mul, Int.mul_comm, ZCn.mul_comm]

theorem mul_assoc {n : Nat} (x y z : ZNInt n) : (x * y) * z = x * (y * z) := by
  apply Phi_injective
  rw [Phi_mul, Phi_mul, Phi_mul, Phi_mul, Int.mul_assoc, ZCn.mul_assoc]

theorem one_mul {n : Nat} (x : ZNInt n) : 1 * x = x := by
  apply Phi_injective
  rw [Phi_mul, Phi_one, Int.one_mul, ZCn.one_mul]

theorem mul_one {n : Nat} (x : ZNInt n) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem add_comm {n : Nat} (x y : ZNInt n) : x + y = y + x := by
  apply Phi_injective
  rw [Phi_add, Phi_add, Int.add_comm, ZCn.add_comm]

theorem add_assoc {n : Nat} (x y z : ZNInt n) : (x + y) + z = x + (y + z) := by
  apply Phi_injective
  rw [Phi_add, Phi_add, Phi_add, Phi_add, Int.add_assoc, ZCn.add_assoc]

theorem zero_add {n : Nat} (x : ZNInt n) : 0 + x = x := by
  apply Phi_injective
  rw [Phi_add, Phi_zero, Int.zero_add, ZCn.zero_add]

theorem add_zero {n : Nat} (x : ZNInt n) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem left_distrib {n : Nat} (x y z : ZNInt n) : x * (y + z) = x * y + x * z := by
  apply Phi_injective
  rw [Phi_mul, Phi_add, Phi_add, Phi_mul, Phi_mul, Int.mul_add, ZCn.left_distrib]

theorem right_distrib {n : Nat} (x y z : ZNInt n) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

end ZNInt

/-! ## Section 4: Generalized Pell Equation and Brahmagupta Group Isomorphism -/

def IsGenPellInt (d c x y : Int) : Prop := x * x - d * (y * y) = c
def IsPellInt (d x y : Int) : Prop := IsGenPellInt d 1 x y

def IsGenPellZCn {n : Nat} (D C X Y : ZCn n) : Prop := X * X - D * (Y * Y) = C
def IsPellZCn {n : Nat} (D X Y : ZCn n) : Prop := IsGenPellZCn D 1 X Y

def IsGenPellZN {n : Nat} (D C X Y : ZNInt n) : Prop := X * X - D * (Y * Y) = C
def IsPellZN {n : Nat} (D X Y : ZNInt n) : Prop := IsGenPellZN D 1 X Y

/-- Theorem 1: Exact bijective reduction of the generalized Pell equation in `Z_n(I)`
    to `Z x Z[C_n]` for all `n >= 1`. -/
theorem genPell_ZN_iff {n : Nat} (D C X Y : ZNInt n) :
    IsGenPellZN D C X Y ↔
      IsGenPellInt (ZNInt.Phi D).1 (ZNInt.Phi C).1 (ZNInt.Phi X).1 (ZNInt.Phi Y).1 ∧
      IsGenPellZCn (ZNInt.Phi D).2 (ZNInt.Phi C).2 (ZNInt.Phi X).2 (ZNInt.Phi Y).2 := by
  unfold IsGenPellZN IsGenPellInt IsGenPellZCn
  constructor
  · intro h
    have hp := congrArg ZNInt.Phi h
    rw [ZNInt.Phi_sub, ZNInt.Phi_mul, ZNInt.Phi_mul, ZNInt.Phi_mul] at hp
    exact Prod.mk.inj hp
  · rintro ⟨h1, h2⟩
    apply ZNInt.Phi_injective
    rw [ZNInt.Phi_sub, ZNInt.Phi_mul, ZNInt.Phi_mul, ZNInt.Phi_mul]
    exact Prod.ext h1 h2

/-- Constructive reconstruction from `Z x Z[C_n]` solutions back to `Z_n(I)`. -/
theorem genPell_ZN_reconstruct {n : Nat} (D C : ZNInt n)
    (x0 y0 : Int) (Xc Yc : ZCn n)
    (h0 : IsGenPellInt (ZNInt.Phi D).1 (ZNInt.Phi C).1 x0 y0)
    (hc : IsGenPellZCn (ZNInt.Phi D).2 (ZNInt.Phi C).2 Xc Yc) :
    IsGenPellZN D C (ZNInt.PhiInv x0 Xc) (ZNInt.PhiInv y0 Yc) := by
  rw [genPell_ZN_iff, ZNInt.Phi_PhiInv, ZNInt.Phi_PhiInv]
  exact ⟨h0, hc⟩

/-- Brahmagupta composition in `Z`, `Z[C_n]`, and `Z_n(I)`. -/
def pellMulInt (d : Int) (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 + d * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

def pellPowInt (d : Int) (p : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => pellMulInt d (pellPowInt d p k) p

def pellMulZCn {n : Nat} (D : ZCn n) (p q : ZCn n × ZCn n) : ZCn n × ZCn n :=
  (p.1 * q.1 + D * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

def pellPowZCn {n : Nat} (D : ZCn n) (p : ZCn n × ZCn n) : Nat → ZCn n × ZCn n
  | 0 => (1, 0)
  | k + 1 => pellMulZCn D (pellPowZCn D p k) p

def pellMulZN {n : Nat} (D : ZNInt n) (p q : ZNInt n × ZNInt n) : ZNInt n × ZNInt n :=
  (p.1 * q.1 + D * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

def pellPowZN {n : Nat} (D : ZNInt n) (p : ZNInt n × ZNInt n) : Nat → ZNInt n × ZNInt n
  | 0 => (1, 0)
  | k + 1 => pellMulZN D (pellPowZN D p k) p

theorem pellMulZCn_comm {n : Nat} (D : ZCn n) (p q : ZCn n × ZCn n) :
    pellMulZCn D p q = pellMulZCn D q p := by
  simp only [pellMulZCn, Prod.mk.injEq]
  constructor
  · rw [ZCn.mul_comm p.1 q.1, ZCn.mul_comm p.2 q.2]
  · rw [ZCn.mul_comm p.1 q.2, ZCn.mul_comm p.2 q.1, ZCn.add_comm]

theorem pellMulZCn_assoc {n : Nat} (D : ZCn n) (p q r : ZCn n × ZCn n) :
    pellMulZCn D (pellMulZCn D p q) r = pellMulZCn D p (pellMulZCn D q r) := by
  simp only [pellMulZCn, Prod.mk.injEq]
  constructor
  · rw [ZCn.right_distrib, ZCn.left_distrib, ZCn.left_distrib, ZCn.right_distrib]
    rw [ZCn.left_distrib, ZCn.left_distrib]
    simp only [ZCn.mul_assoc]
    -- Rearrange 4-term sums
    have h1 : D * (p.2 * (q.2 * r.1)) = D * (p.2 * (q.2 * r.1)) := rfl
    have h2 : D * (p.1 * (q.2 * r.2)) = p.1 * (D * (q.2 * r.2)) := by
      rw [← ZCn.mul_assoc, ZCn.mul_comm D p.1, ZCn.mul_assoc]
    have h3 : D * (p.2 * (q.1 * r.2)) = D * (p.2 * (q.1 * r.2)) := rfl
    rw [h2]
    -- Both sides are a + b + (c + d) vs a + c + (d + b)
    ext k
    simp only [ZCn.add_coeff]
    omega
  · rw [ZCn.right_distrib, ZCn.right_distrib, ZCn.left_distrib, ZCn.left_distrib]
    simp only [ZCn.mul_assoc]
    have h1 : D * (p.2 * (q.2 * r.2)) = p.2 * (D * (q.2 * r.2)) := by
      rw [← ZCn.mul_assoc, ZCn.mul_comm D p.2, ZCn.mul_assoc]
    rw [h1]
    ext k
    simp only [ZCn.add_coeff]
    omega

theorem pellMulZCn_one_left {n : Nat} (D : ZCn n) (p : ZCn n × ZCn n) :
    pellMulZCn D (1, 0) p = p := by
  simp only [pellMulZCn, ZCn.one_mul, ZCn.zero_mul, ZCn.mul_zero, ZCn.add_zero]

theorem pellPowZCn_add {n : Nat} (D : ZCn n) (p : ZCn n × ZCn n) (a b : Nat) :
    pellPowZCn D p (a + b) = pellMulZCn D (pellPowZCn D p a) (pellPowZCn D p b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, pellPowZCn]
    rw [pellMulZCn_comm, pellMulZCn_one_left]
  | succ m ih =>
    rw [← Nat.add_assoc, pellPowZCn, ih, pellPowZCn, pellMulZCn_assoc]

theorem brahmagupta_ZCn {n : Nat} (D x1 y1 x2 y2 : ZCn n) :
    let p := pellMulZCn D (x1, y1) (x2, y2)
    p.1 * p.1 - D * (p.2 * p.2) =
    (x1 * x1 - D * (y1 * y1)) * (x2 * x2 - D * (y2 * y2)) := by
  dsimp only [pellMulZCn]
  ext k
  have hL :
      (x1 * x2 + D * (y1 * y2)) * (x1 * x2 + D * (y1 * y2)) -
      D * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
      (x1 * x1 - D * (y1 * y1)) * (x2 * x2 - D * (y2 * y2)) := by
    rw [ZCn.right_distrib, ZCn.left_distrib, ZCn.left_distrib]
    rw [ZCn.right_distrib, ZCn.left_distrib, ZCn.left_distrib]
    rw [ZCn.left_distrib, ZCn.left_distrib, ZCn.left_distrib]
    rw [ZCn.sub_mul, ZCn.mul_sub, ZCn.mul_sub]
    have t1 : (x1 * x2) * (x1 * x2) = (x1 * x1) * (x2 * x2) := by ac_rfl
    have t2 : (D * (y1 * y2)) * (D * (y1 * y2)) = (D * (y1 * y1)) * (D * (y2 * y2)) := by ac_rfl
    have t3 : (x1 * x2) * (D * (y1 * y2)) = D * ((x1 * y2) * (y1 * x2)) := by ac_rfl
    have t4 : (D * (y1 * y2)) * (x1 * x2) = D * ((y1 * x2) * (x1 * y2)) := by ac_rfl
    have t5 : D * ((x1 * y2) * (x1 * y2)) = (x1 * x1) * (D * (y2 * y2)) := by ac_rfl
    have t6 : D * ((y1 * x2) * (y1 * x2)) = (D * (y1 * y1)) * (x2 * x2) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
    ext j
    simp only [ZCn.add_coeff, ZCn.sub_coeff]
    omega
  rw [hL]

theorem pellMulZCn_isPell {n : Nat} {D x1 y1 x2 y2 : ZCn n}
    (h1 : IsPellZCn D x1 y1) (h2 : IsPellZCn D x2 y2) :
    IsPellZCn D (pellMulZCn D (x1, y1) (x2, y2)).1 (pellMulZCn D (x1, y1) (x2, y2)).2 := by
  unfold IsPellZCn IsGenPellZCn at *
  rw [brahmagupta_ZCn, h1, h2, ZCn.one_mul]

theorem pellPowZCn_isPell {n : Nat} {D x y : ZCn n}
    (h : IsPellZCn D x y) (k : Nat) :
    IsPellZCn D (pellPowZCn D (x, y) k).1 (pellPowZCn D (x, y) k).2 := by
  induction k with
  | zero =>
    unfold IsPellZCn IsGenPellZCn pellPowZCn
    rw [ZCn.one_mul, ZCn.zero_mul, ZCn.mul_zero, ZCn.sub_eq_add_neg]
    ext j; simp [ZCn.add_coeff, ZCn.neg_coeff, ZCn.zero_coeff]
  | succ m ih =>
    exact pellMulZCn_isPell ih h

theorem pellMulInt_isPell {d x1 y1 x2 y2 : Int}
    (h1 : IsPellInt d x1 y1) (h2 : IsPellInt d x2 y2) :
    IsPellInt d (pellMulInt d (x1, y1) (x2, y2)).1 (pellMulInt d (x1, y1) (x2, y2)).2 := by
  unfold IsPellInt IsGenPellInt pellMulInt at *
  have h : (x1 * x2 + d * y1 * y2) * (x1 * x2 + d * y1 * y2) -
      d * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
      (x1 * x1 - d * (y1 * y1)) * (x2 * x2 - d * (y2 * y2)) := by
    have a1 : (x1 * x2 + d * y1 * y2) * (x1 * x2 + d * y1 * y2) =
        x1 * x1 * (x2 * x2) + 2 * (d * x1 * x2 * y1 * y2) + d * d * (y1 * y1) * (y2 * y2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : x1 * x2 * (x1 * x2) = x1 * x1 * (x2 * x2) := by ac_rfl
      have c2 : x1 * x2 * (d * y1 * y2) = d * x1 * x2 * y1 * y2 := by ac_rfl
      have c3 : d * y1 * y2 * (x1 * x2) = d * x1 * x2 * y1 * y2 := by ac_rfl
      have c4 : d * y1 * y2 * (d * y1 * y2) = d * d * (y1 * y1) * (y2 * y2) := by ac_rfl
      rw [c1, c2, c3, c4]; omega
    have a2 : d * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
        d * (x1 * x1) * (y2 * y2) + 2 * (d * x1 * x2 * y1 * y2) + d * (y1 * y1) * (x2 * x2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have c1 : d * (x1 * y2 * (x1 * y2)) = d * (x1 * x1) * (y2 * y2) := by ac_rfl
      have c2 : d * (x1 * y2 * (y1 * x2)) = d * x1 * x2 * y1 * y2 := by ac_rfl
      have c3 : d * (y1 * x2 * (x1 * y2)) = d * x1 * x2 * y1 * y2 := by ac_rfl
      have c4 : d * (y1 * x2 * (y1 * x2)) = d * (y1 * y1) * (x2 * x2) := by ac_rfl
      rw [c1, c2, c3, c4]; omega
    have a3 : (x1 * x1 - d * (y1 * y1)) * (x2 * x2 - d * (y2 * y2)) =
        x1 * x1 * (x2 * x2) - d * (x1 * x1) * (y2 * y2) - d * (y1 * y1) * (x2 * x2) +
        d * d * (y1 * y1) * (y2 * y2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : x1 * x1 * (d * (y2 * y2)) = d * (x1 * x1) * (y2 * y2) := by ac_rfl
      have c2 : d * (y1 * y1) * (d * (y2 * y2)) = d * d * (y1 * y1) * (y2 * y2) := by ac_rfl
      rw [c1, c2]; omega
    rw [a1, a2, a3]
    omega
  rw [h, h1, h2]
  rfl

theorem pellPowInt_isPell {d x y : Int} (h : IsPellInt d x y) (k : Nat) :
    IsPellInt d (pellPowInt d (x, y) k).1 (pellPowInt d (x, y) k).2 := by
  induction k with
  | zero => simp [IsPellInt, IsGenPellInt, pellPowInt]
  | succ m ih => exact pellMulInt_isPell ih h

theorem Phi_pellMul {n : Nat} (D : ZNInt n) (p q : ZNInt n × ZNInt n) :
    (ZNInt.Phi (pellMulZN D p q).1, ZNInt.Phi (pellMulZN D p q).2) =
    (((pellMulInt (ZNInt.Phi D).1 ((ZNInt.Phi p.1).1, (ZNInt.Phi p.2).1)
        ((ZNInt.Phi q.1).1, (ZNInt.Phi q.2).1)).1,
      (pellMulZCn (ZNInt.Phi D).2 ((ZNInt.Phi p.1).2, (ZNInt.Phi p.2).2)
        ((ZNInt.Phi q.1).2, (ZNInt.Phi q.2).2)).1),
     ((pellMulInt (ZNInt.Phi D).1 ((ZNInt.Phi p.1).1, (ZNInt.Phi p.2).1)
        ((ZNInt.Phi q.1).1, (ZNInt.Phi q.2).1)).2,
      (pellMulZCn (ZNInt.Phi D).2 ((ZNInt.Phi p.1).2, (ZNInt.Phi p.2).2)
        ((ZNInt.Phi q.1).2, (ZNInt.Phi q.2).2)).2)) := by
  simp only [pellMulZN, pellMulInt, pellMulZCn, ZNInt.Phi_add, ZNInt.Phi_mul, Int.mul_assoc]

theorem pellMulZN_isPell {n : Nat} {D X1 Y1 X2 Y2 : ZNInt n}
    (h1 : IsPellZN D X1 Y1) (h2 : IsPellZN D X2 Y2) :
    IsPellZN D (pellMulZN D (X1, Y1) (X2, Y2)).1 (pellMulZN D (X1, Y1) (X2, Y2)).2 := by
  unfold IsPellZN at *
  rw [genPell_ZN_iff, ZNInt.Phi_one] at h1 h2 ⊢
  simp only [pellMulZN, ZNInt.Phi_add, ZNInt.Phi_mul]
  constructor
  · have h := pellMulInt_isPell h1.1 h2.1
    unfold IsPellInt IsGenPellInt pellMulInt at h
    unfold IsGenPellInt
    rw [← Int.mul_assoc]
    exact h
  · exact pellMulZCn_isPell h1.2 h2.2

theorem pellPowZN_isPell {n : Nat} {D X Y : ZNInt n}
    (h : IsPellZN D X Y) (k : Nat) :
    IsPellZN D (pellPowZN D (X, Y) k).1 (pellPowZN D (X, Y) k).2 := by
  induction k with
  | zero =>
    unfold IsPellZN pellPowZN
    rw [genPell_ZN_iff, ZNInt.Phi_one, ZNInt.Phi_zero]
    constructor
    · simp [IsGenPellInt]
    · unfold IsGenPellZCn
      rw [ZCn.one_mul, ZCn.zero_mul, ZCn.mul_zero, ZCn.sub_eq_add_neg]
      ext j; simp [ZCn.add_coeff, ZCn.neg_coeff, ZCn.zero_coeff]
  | succ m ih => exact pellMulZN_isPell ih h

/-! ## Section 5: Mobius Function and Ramanujan Idempotents in `Z[C_n]` -/

def natSumLt : (k : Nat) → ((i : Nat) → i < k → Int) → Int
  | 0, _ => 0
  | k + 1, f => natSumLt k (fun i hi => f i (Nat.lt_succ_of_lt hi)) + f k (Nat.lt_succ_self k)

theorem natSumLt_eq_natSum (k : Nat) (f : Nat → Int) :
    natSumLt k (fun i _ => f i) = natSum k f := by
  induction k with
  | zero => rfl
  | succ m ih => simp [natSumLt, natSum_succ, ih]

/-- Classical Mobius function defined by its defining divisor-sum recurrence. -/
def mobius : Nat → Int
  | 0 => 0
  | 1 => 1
  | m + 2 => -natSumLt (m + 2) (fun d _ => if d ≥ 1 ∧ d ∣ (m + 2) then mobius d else 0)
termination_by m => m

theorem sum_mobius_divisors (m : Nat) (hm : m ≥ 1) :
    natSum (m + 1) (fun d => if d ≥ 1 ∧ d ∣ m then mobius d else 0) =
      if m = 1 then 1 else 0 := by
  match m, hm with
  | 1, _ =>
    simp [natSum_succ, natSum_zero, mobius]
  | k + 2, _ =>
    rw [natSum_succ]
    have hself : k + 2 ≥ 1 ∧ (k + 2) ∣ (k + 2) := ⟨by omega, Nat.dvd_refl _⟩
    simp only [hself, and_self, ite_true]
    have hdef : mobius (k + 2) =
        -natSum (k + 2) (fun d => if d ≥ 1 ∧ d ∣ (k + 2) then mobius d else 0) := by
      rw [mobius, natSumLt_eq_natSum]
    rw [hdef]
    simp only [show ¬(k + 2 = 1) by omega, ite_false]
    omega

/-- Quotient-reindexing of divisor sums: `sum_{d | q} f(q / d) = sum_{d | q} f(d)`. -/
theorem sum_divisors_quot (q : Nat) (hq : q ≥ 1) (f : Nat → Int) :
    natSum (q + 1) (fun d => if d ≥ 1 ∧ d ∣ q then f (q / d) else 0) =
    natSum (q + 1) (fun d => if d ≥ 1 ∧ d ∣ q then f d else 0) := by
  -- Use double sum with Kronecker delta `q / d = e`
  have hL : natSum (q + 1) (fun d => if d ≥ 1 ∧ d ∣ q then f (q / d) else 0) =
      natSum (q + 1) (fun d => natSum (q + 1) (fun e =>
        if d ≥ 1 ∧ d ∣ q ∧ e ≥ 1 ∧ e ∣ q ∧ d * e = q then f e else 0)) := by
    apply natSum_congr
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ q
    · rcases hd with ⟨hd1, hdq⟩
      have hqd_pos : q / d ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) (by omega)
      have hqd_le : q / d < q + 1 := Nat.lt_succ_of_le (Nat.div_le_self q d)
      have hqd_mul : d * (q / d) = q := Nat.mul_div_cancel' hdq
      have hqd_dvd : (q / d) ∣ q := ⟨d, by rw [Nat.mul_comm, hqd_mul]⟩
      rw [natSum_single hqd_le]
      · simp [hd1, hdq, hqd_pos, hqd_dvd, hqd_mul]
      · intro e _ hne
        have hnot : ¬(d * e = q) := by
          intro hmul
          have : e = q / d := by
            rw [← hmul, Nat.mul_div_cancel_left e (by omega)]
          exact hne this
        simp [hnot]
    · simp only [hd, ite_false]
      symm
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero (q + 1)
      · intro e _
        have hnot : ¬(d ≥ 1 ∧ d ∣ q ∧ e ≥ 1 ∧ e ∣ q ∧ d * e = q) := fun h => hd ⟨h.1, h.2.1⟩
        simp [hnot]
  have hR : natSum (q + 1) (fun e => if e ≥ 1 ∧ e ∣ q then f e else 0) =
      natSum (q + 1) (fun e => natSum (q + 1) (fun d =>
        if d ≥ 1 ∧ d ∣ q ∧ e ≥ 1 ∧ e ∣ q ∧ d * e = q then f e else 0)) := by
    apply natSum_congr
    intro e _
    by_cases he : e ≥ 1 ∧ e ∣ q
    · rcases he with ⟨he1, heq⟩
      have hqe_pos : q / e ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) heq) (by omega)
      have hqe_le : q / e < q + 1 := Nat.lt_succ_of_le (Nat.div_le_self q e)
      have hqe_mul : (q / e) * e = q := Nat.div_mul_cancel heq
      have hqe_dvd : (q / e) ∣ q := ⟨e, hqe_mul.symm⟩
      rw [natSum_single hqe_le]
      · simp [he1, heq, hqe_pos, hqe_dvd, hqe_mul]
      · intro d _ hne
        have hnot : ¬(d * e = q) := by
          intro hmul
          have : d = q / e := by
            rw [← hmul, Nat.mul_div_cancel d (by omega)]
          exact hne this
        simp [hnot]
    · simp only [he, ite_false]
      symm
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero (q + 1)
      · intro d _
        have hnot : ¬(d ≥ 1 ∧ d ∣ q ∧ e ≥ 1 ∧ e ∣ q ∧ d * e = q) := fun h => he ⟨h.2.2.1, h.2.2.2.1⟩
        simp [hnot]
  rw [hL, hR, natSum_comm]

/-- Sum of `mobius (m / d)` over `d` with `e | d | m` equals `1` if `e = m` else `0`. -/
theorem sum_mobius_interval {e m : Nat} (he : e ≥ 1) (hm : m ≥ 1) (hem : e ∣ m) :
    natSum (m + 1) (fun d => if d ≥ 1 ∧ e ∣ d ∧ d ∣ m then mobius (m / d) else 0) =
      if e = m then 1 else 0 := by
  let q := m / e
  have hmq : e * q = m := Nat.mul_div_cancel' hem
  have hq : q ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hem) (by omega)
  have hstep : natSum (m + 1) (fun d => if d ≥ 1 ∧ e ∣ d ∧ d ∣ m then mobius (m / d) else 0) =
      natSum (q + 1) (fun t => if t ≥ 1 ∧ t ∣ q then mobius (q / t) else 0) := by
    have hL : natSum (m + 1) (fun d => if d ≥ 1 ∧ e ∣ d ∧ d ∣ m then mobius (m / d) else 0) =
        natSum (m + 1) (fun d => natSum (q + 1) (fun t =>
          if t ≥ 1 ∧ t ∣ q ∧ d = e * t then mobius (q / t) else 0)) := by
      apply natSum_congr
      intro d _
      by_cases hd : d ≥ 1 ∧ e ∣ d ∧ d ∣ m
      · rcases hd with ⟨hd1, hed, hdm⟩
        let t0 := d / e
        have het0 : e * t0 = d := Nat.mul_div_cancel' hed
        have ht0_pos : t0 ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hed) (by omega)
        have ht0_dvd : t0 ∣ q := by
          rcases hdm with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : e * q = e * (t0 * c) := by rw [hmq, hc, ← het0, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        have ht0_lt : t0 < q + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) ht0_dvd)
        have hdiv : m / d = q / t0 := by
          rw [← hmq, ← het0, Nat.mul_div_mul_left q t0 (by omega)]
        rw [natSum_single ht0_lt]
        · simp [hd1, hed, hdm, ht0_pos, ht0_dvd, het0, hdiv]
        · intro t _ hne
          have hnot : ¬(d = e * t) := by
            intro hde
            apply hne
            have : t = t0 := by
              have h1 : e * t = e * t0 := by rw [← hde, het0]
              exact Nat.eq_of_mul_eq_mul_left (by omega) h1
            exact this
          simp [hnot]
      · simp only [hd, ite_false]
        symm
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_const_zero (q + 1)
        · intro t _
          have hnot : ¬(t ≥ 1 ∧ t ∣ q ∧ d = e * t) := by
            rintro ⟨ht1, htq, hde⟩
            apply hd
            refine ⟨?_, ⟨t, hde⟩, ?_⟩
            · rw [hde]; exact Nat.mul_pos (by omega) (by omega)
            · rcases htq with ⟨c, hc⟩
              exact ⟨c, by rw [← hmq, hc, hde, Nat.mul_assoc]⟩
          simp [hnot]
    have hR : natSum (q + 1) (fun t => if t ≥ 1 ∧ t ∣ q then mobius (q / t) else 0) =
        natSum (q + 1) (fun t => natSum (m + 1) (fun d =>
          if t ≥ 1 ∧ t ∣ q ∧ d = e * t then mobius (q / t) else 0)) := by
      apply natSum_congr
      intro t _
      by_cases ht : t ≥ 1 ∧ t ∣ q
      · rcases ht with ⟨ht1, htq⟩
        have het_lt : e * t < m + 1 := by
          have : t ≤ q := Nat.le_of_dvd (by omega) htq
          have : e * t ≤ e * q := Nat.mul_le_mul_left e this
          omega
        rw [natSum_single het_lt]
        · simp [ht1, htq]
        · intro d _ hne
          simp [hne]
      · simp only [ht, ite_false]
        symm
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_const_zero (m + 1)
        · intro d _
          have hnot : ¬(t ≥ 1 ∧ t ∣ q ∧ d = e * t) := fun h => ht ⟨h.1, h.2.1⟩
          simp [hnot]
    rw [hL, hR, natSum_comm]
  rw [hstep, sum_divisors_quot q hq mobius, sum_mobius_divisors q hq]
  have hiff : q = 1 ↔ e = m := by
    constructor
    · intro hq1; rw [← hmq, hq1, Nat.mul_one]
    · intro hem'; subst hem'; exact Nat.div_self (by omega)
  by_cases h1 : e = m
  · simp [h1, hiff.mpr h1]
  · have hq1 : q ≠ 1 := fun h => h1 (hiff.mp h)
    simp [h1, hq1]

/-- Finite sum in `Z[C_n]`. -/
def zcnSum (n : Nat) (k : Nat) (f : Nat → ZCn n) : ZCn n :=
  ⟨fun j => natSum k (fun i => (f i).coeff j)⟩

theorem zcnSum_coeff {n k : Nat} (f : Nat → ZCn n) (j : Fin n) :
    (zcnSum n k f).coeff j = natSum k (fun i => (f i).coeff j) := rfl

theorem zcnSum_congr {n k : Nat} {f g : Nat → ZCn n}
    (h : ∀ i, i < k → f i = g i) : zcnSum n k f = zcnSum n k g := by
  ext j
  simp only [zcnSum_coeff]
  exact natSum_congr (fun i hi => congrArg (fun z : ZCn n => z.coeff j) (h i hi))

theorem zcnSum_comm {n a b : Nat} (f : Nat → Nat → ZCn n) :
    zcnSum n a (fun i => zcnSum n b (fun j => f i j)) =
    zcnSum n b (fun j => zcnSum n a (fun i => f i j)) := by
  ext c
  simp only [zcnSum_coeff]
  exact natSum_comm a b (fun i j => (f i j).coeff c)

theorem zcnSum_smul_left {n k : Nat} (c : Int) (f : Nat → ZCn n) :
    zcnSum n k (fun i => ZCn.smul c (f i)) = ZCn.smul c (zcnSum n k f) := by
  ext j
  simp only [zcnSum_coeff, ZCn.smul_coeff]
  exact natSum_mul_left k c (fun i => (f i).coeff j)

theorem zcnSum_smul_right {n k : Nat} (f : Nat → Int) (x : ZCn n) :
    zcnSum n k (fun i => ZCn.smul (f i) x) = ZCn.smul (natSum k f) x := by
  ext j
  simp only [zcnSum_coeff, ZCn.smul_coeff]
  exact natSum_mul_right k f (x.coeff j)

theorem zcnSum_mul_left {n k : Nat} (x : ZCn n) (f : Nat → ZCn n) :
    x * zcnSum n k f = zcnSum n k (fun i => x * f i) := by
  induction k with
  | zero =>
    have h0 : zcnSum n 0 f = 0 := by ext j; rfl
    have h0' : zcnSum n 0 (fun i => x * f i) = 0 := by ext j; rfl
    rw [h0, h0', ZCn.mul_zero]
  | succ m ih =>
    have h1 : zcnSum n (m + 1) f = zcnSum n m f + f m := by ext j; rfl
    have h2 : zcnSum n (m + 1) (fun i => x * f i) =
        zcnSum n m (fun i => x * f i) + x * f m := by ext j; rfl
    rw [h1, h2, ZCn.left_distrib, ih]

theorem zcnSum_mul_right {n k : Nat} (f : Nat → ZCn n) (x : ZCn n) :
    zcnSum n k f * x = zcnSum n k (fun i => f i * x) := by
  rw [ZCn.mul_comm, zcnSum_mul_left]
  exact zcnSum_congr (fun i _ => ZCn.mul_comm x (f i))

theorem zcnSum_single {n k j : Nat} (hj : j < k) (f : Nat → ZCn n)
    (h0 : ∀ i, i < k → i ≠ j → f i = 0) : zcnSum n k f = f j := by
  ext c
  simp only [zcnSum_coeff]
  exact natSum_single hj (fun i => (f i).coeff c)
    (fun i hi hne => by rw [h0 i hi hne]; rfl)

/-- Periodic indicator element `D_r = r * sum_{r | j} t^j` in `Z[C_n]`. -/
def D_elem (n r : Nat) : ZCn n :=
  ⟨fun k => if r ∣ k.val then (r : Int) else 0⟩

theorem D_elem_self (n : Nat) : D_elem n n = ZCn.smul (n : Int) (1 : ZCn n) := by
  ext k
  simp only [D_elem, ZCn.smul_coeff, ZCn.one_coeff]
  by_cases h0 : k.val = 0
  · simp [h0]
  · have hnd : ¬(n ∣ k.val) := by
      intro hd
      have hle : n ≤ k.val := Nat.le_of_dvd (by omega) hd
      omega
    simp [h0, hnd]

private theorem count_mod_eq {L m r : Nat} (hr : r < L) (c : Int) :
    natSum (L * m) (fun i => if i % L = r then c else 0) = (m : Int) * c := by
  induction m with
  | zero => simp [natSum_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natSum_append, ih]
    have hblk : natSum L (fun j => if (L * k + j) % L = r then c else 0) = c := by
      rw [natSum_single hr]
      · have hmod : (L * k + r) % L = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        simp [hmod]
      · intro j hj hne
        have hmod : (L * k + j) % L = j := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
        simp [hmod, hne]
    rw [hblk]
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

/-- Self-contained Extended Euclidean Algorithm (Bezout's identity) for `Nat`. -/
def bezout : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let p := bezout (b + 1) (a % (b + 1))
    (p.2, p.1 - ((a / (b + 1) : Nat) : Int) * p.2)
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

theorem bezout_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (bezout a b).1 + (b : Int) * (bezout a b).2 := by
  match b with
  | 0 => simp [bezout]
  | b + 1 =>
    have ih := bezout_spec (b + 1) (a % (b + 1))
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ih]
    simp only [bezout]
    have hdiv : (a : Int) = ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) + ((a % (b + 1) : Nat) : Int) := by
      exact_mod_cast (Nat.div_add_mod a (b + 1)).symm
    have hmod : ((a % (b + 1) : Nat) : Int) = (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) := by
      omega
    rw [hmod, Int.mul_sub, Int.sub_mul]
    have hc1 : ((b + 1 : Nat) : Int) * (((a / (b + 1) : Nat) : Int) * (bezout (b + 1) (a % (b + 1))).2) =
        ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) * (bezout (b + 1) (a % (b + 1))).2 := by
      ac_rfl
    rw [hc1]
    omega
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

private theorem nat_lcm_dvd {a b n : Nat} (ha : a ∣ n) (hb : b ∣ n) :
    (a * b / Nat.gcd a b) ∣ n := by
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  by_cases hg : Nat.gcd a b = 0
  · have ha0 : a = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg
    subst ha0; simp at hka; subst hka; exact Nat.dvd_zero _
  · have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hbez := bezout_spec a b
    let u := (bezout a b).1
    let v := (bezout a b).2
    let w : Int := (kb : Int) * u + (ka : Int) * v
    have hng : (n : Int) * (Nat.gcd a b : Int) = ((a * b : Nat) : Int) * w := by
      have h1 : (n : Int) * (Nat.gcd a b : Int) =
          (n : Int) * ((a : Int) * u + (b : Int) * v) := by rw [← hbez]
      rw [h1, Int.mul_add]
      have h2 : (n : Int) * ((a : Int) * u) = ((a * b : Nat) : Int) * ((kb : Int) * u) := by
        have hn2 : (n : Int) = (b : Int) * (kb : Int) := by exact_mod_cast hkb
        have hab : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by exact_mod_cast rfl
        rw [hn2, hab]; ac_rfl
      have h3 : (n : Int) * ((b : Int) * v) = ((a * b : Nat) : Int) * ((ka : Int) * v) := by
        have hn1 : (n : Int) = (a : Int) * (ka : Int) := by exact_mod_cast hka
        have hab : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by exact_mod_cast rfl
        rw [hn1, hab]; ac_rfl
      rw [h2, h3, ← Int.mul_add]
    have hab_mul : (a * b / Nat.gcd a b) * Nat.gcd a b = a * b :=
      Nat.div_mul_cancel (Nat.dvd_trans hga (Nat.dvd_mul_right a b))
    have hdiv_int : ((a * b / Nat.gcd a b : Nat) : Int) ∣ (n : Int) := by
      refine ⟨w, ?_⟩
      have hmul : (n : Int) * (Nat.gcd a b : Int) =
          ((a * b / Nat.gcd a b : Nat) : Int) * w * (Nat.gcd a b : Int) := by
        have hab_i : ((a * b : Nat) : Int) =
            ((a * b / Nat.gcd a b : Nat) : Int) * (Nat.gcd a b : Int) := by
          exact_mod_cast hab_mul.symm
        rw [hng, hab_i]; ac_rfl
      exact Int.eq_of_mul_eq_mul_right (by omega) hmul
    exact Int.ofNat_dvd.mp hdiv_int

/-- Lattice multiplication law: `D_{d1} * D_{d2} = n • D_{gcd(d1, d2)}` in `Z[C_n]`. -/
theorem D_elem_mul {n d1 d2 : Nat} (hn : n ≥ 1) (hd1 : d1 ≥ 1) (hd2 : d2 ≥ 1)
    (h1 : d1 ∣ n) (h2 : d2 ∣ n) :
    D_elem n d1 * D_elem n d2 = ZCn.smul (n : Int) (D_elem n (Nat.gcd d1 d2)) := by
  ext k
  simp only [ZCn.mul_coeff, ZCn.smul_coeff]
  let g := Nat.gcd d1 d2
  have hg_pos : g ≥ 1 := Nat.gcd_pos_of_pos_left d2 (by omega)
  have hg1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hg2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  have hgn : g ∣ n := Nat.dvd_trans hg1 h1
  have hterm : natSum n (fun i =>
      (D_elem n d1).getCoeff i * (D_elem n d2).getCoeff ((n + k.val - i) % n)) =
      natSum n (fun i => if d1 ∣ i ∧ d2 ∣ (n + k.val - i) % n then (d1 : Int) * (d2 : Int) else 0) := by
    apply natSum_congr
    intro i hi
    have hmod : (n + k.val - i) % n < n := Nat.mod_lt _ (by omega)
    rw [ZCn.getCoeff_lt _ hi, ZCn.getCoeff_lt _ hmod]
    simp only [D_elem]
    by_cases ha : d1 ∣ i <;> by_cases hb : d2 ∣ (n + k.val - i) % n <;> simp [ha, hb]
  rw [hterm]
  change natSum n (fun i => if d1 ∣ i ∧ d2 ∣ (n + k.val - i) % n then (d1 : Int) * (d2 : Int) else 0) =
    (n : Int) * (if g ∣ k.val then (g : Int) else 0)
  by_cases hgk : g ∣ k.val
  · simp only [hgk, ite_true]
    let L := d1 * d2 / g
    have hL_mul : L * g = d1 * d2 :=
      Nat.div_mul_cancel (Nat.dvd_trans hg1 (Nat.dvd_mul_right d1 d2))
    have hL_pos : L ≥ 1 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, Nat.zero_mul] at hL_mul
      have hpos : d1 * d2 > 0 := Nat.mul_pos (by omega) (by omega)
      omega)
    have hd1L : d1 ∣ L := by
      refine ⟨d2 / g, ?_⟩
      have hmul : (d1 * (d2 / g)) * g = L * g := by
        rw [Nat.mul_assoc, Nat.div_mul_cancel hg2, hL_mul]
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul.symm
    have hd2L : d2 ∣ L := by
      refine ⟨d1 / g, ?_⟩
      have hmul : (d2 * (d1 / g)) * g = L * g := by
        rw [Nat.mul_assoc, Nat.div_mul_cancel hg1, Nat.mul_comm, hL_mul]
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul.symm
    have hLn : L ∣ n := nat_lcm_dvd h1 h2
    rcases hgk with ⟨q, hkq⟩
    have hbez := bezout_spec d1 d2
    let u := (bezout d1 d2).1
    let v := (bezout d1 d2).2
    let raw : Int := (d1 : Int) * u * (q : Int)
    let rInt : Int := raw % (L : Int)
    have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg raw (by omega)
    have hr_lt : rInt < (L : Int) := Int.emod_lt_of_pos raw (by omega)
    let i0 : Nat := rInt.toNat
    have hi0_cast : (i0 : Int) = rInt := Int.toNat_of_nonneg hr_nonneg
    have hi0_lt : i0 < L := by omega
    have hd1_i0 : d1 ∣ i0 := by
      have hd1_raw : (d1 : Int) ∣ raw := ⟨u * (q : Int), by simp only [raw]; ac_rfl⟩
      have hd1_L : (d1 : Int) ∣ (L : Int) := Int.ofNat_dvd.mpr hd1L
      have hdiv_r : (d1 : Int) ∣ rInt := by
        have hsub : rInt = raw - (L : Int) * (raw / (L : Int)) := Int.emod_def raw (L : Int)
        rw [hsub]
        exact Int.dvd_sub hd1_raw (Int.dvd_trans hd1_L (Int.dvd_mul_right _ _))
      rw [← hi0_cast] at hdiv_r
      exact Int.ofNat_dvd.mp hdiv_r
    have hd2_k_sub_i0 : (d2 : Int) ∣ ((k.val : Int) - (i0 : Int)) := by
      have hk_eq : (k.val : Int) = raw + (d2 : Int) * v * (q : Int) := by
        have h1 : (k.val : Int) = (g : Int) * (q : Int) := by exact_mod_cast hkq
        rw [h1, hbez, Int.add_mul]
      have hL_diff : (L : Int) ∣ (raw - (i0 : Int)) := by
        rw [hi0_cast]
        refine ⟨raw / (L : Int), ?_⟩
        have hsub : rInt = raw - (L : Int) * (raw / (L : Int)) := Int.emod_def raw (L : Int)
        omega
      have hd2_diff : (d2 : Int) ∣ (raw - (i0 : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hd2L) hL_diff
      have hrew : (k.val : Int) - (i0 : Int) = (raw - (i0 : Int)) + (d2 : Int) * (v * (q : Int)) := by
        rw [hk_eq]
        have : (d2 : Int) * v * (q : Int) = (d2 : Int) * (v * (q : Int)) := by ac_rfl
        omega
      rw [hrew]
      exact Int.dvd_add hd2_diff (Int.dvd_mul_right _ _)
    have hd2_iff : ∀ i, i < n → (d2 ∣ (n + k.val - i) % n ↔ (d2 : Int) ∣ ((k.val : Int) - (i : Int))) := by
      intro i hi
      have hmod_dvd : d2 ∣ (n + k.val - i) % n ↔ d2 ∣ (n + k.val - i) := by
        have hdiv_n : d2 ∣ n * ((n + k.val - i) / n) := Nat.dvd_trans h2 (Nat.dvd_mul_right _ _)
        have hdecomp : n * ((n + k.val - i) / n) + (n + k.val - i) % n = n + k.val - i :=
          Nat.div_add_mod (n + k.val - i) n
        constructor
        · intro h; rw [← hdecomp]; exact Nat.dvd_add hdiv_n h
        · intro h
          have : d2 ∣ n * ((n + k.val - i) / n) + (n + k.val - i) % n := by rw [hdecomp]; exact h
          exact (Nat.dvd_add_right hdiv_n).mp this
      rw [hmod_dvd]
      have hcast : ((n + k.val - i : Nat) : Int) = (n : Int) + ((k.val : Int) - (i : Int)) := by omega
      constructor
      · intro h
        have hi' : (d2 : Int) ∣ (n : Int) + ((k.val : Int) - (i : Int)) := by
          rw [← hcast]; exact Int.ofNat_dvd.mpr h
        have hn2 : (d2 : Int) ∣ (n : Int) := Int.ofNat_dvd.mpr h2
        have : ((k.val : Int) - (i : Int)) = ((n : Int) + ((k.val : Int) - (i : Int))) - (n : Int) := by omega
        rw [this]; exact Int.dvd_sub hi' hn2
      · intro h
        have hi' : (d2 : Int) ∣ ((n + k.val - i : Nat) : Int) := by
          rw [hcast]; exact Int.dvd_add (Int.ofNat_dvd.mpr h2) h
        exact Int.ofNat_dvd.mp hi'
    have hcond : ∀ i, i < n → ((d1 ∣ i ∧ d2 ∣ (n + k.val - i) % n) ↔ i % L = i0) := by
      intro i hi
      rw [hd2_iff i hi]
      constructor
      · rintro ⟨hd1i, hd2i⟩
        have h1_diff : (d1 : Int) ∣ ((i : Int) - (i0 : Int)) :=
          Int.dvd_sub (Int.ofNat_dvd.mpr hd1i) (Int.ofNat_dvd.mpr hd1_i0)
        have h2_diff : (d2 : Int) ∣ ((i : Int) - (i0 : Int)) := by
          have : (i : Int) - (i0 : Int) = ((k.val : Int) - (i0 : Int)) - ((k.val : Int) - (i : Int)) := by omega
          rw [this]; exact Int.dvd_sub hd2_k_sub_i0 hd2i
        rcases h1_diff with ⟨c1, hc1⟩
        rcases h2_diff with ⟨c2, hc2⟩
        have hL_diff : (L : Int) ∣ ((i : Int) - (i0 : Int)) := by
          let w : Int := c2 * u + c1 * v
          refine ⟨w, ?_⟩
          have hmul : ((i : Int) - (i0 : Int)) * (g : Int) = ((L : Int) * w) * (g : Int) := by
            have hlhs : ((i : Int) - (i0 : Int)) * (g : Int) =
                ((i : Int) - (i0 : Int)) * (d1 : Int) * u +
                ((i : Int) - (i0 : Int)) * (d2 : Int) * v := by
              rw [hbez, Int.mul_add]; simp only [Int.mul_assoc]; rfl
            rw [hlhs]
            have ha1 : ((i : Int) - (i0 : Int)) * (d1 : Int) * u =
                (d1 : Int) * (d2 : Int) * (c2 * u) := by rw [hc2]; ac_rfl
            have ha2 : ((i : Int) - (i0 : Int)) * (d2 : Int) * v =
                (d1 : Int) * (d2 : Int) * (c1 * v) := by rw [hc1]; ac_rfl
            have hLg : (L : Int) * (g : Int) = (d1 : Int) * (d2 : Int) := by exact_mod_cast hL_mul
            rw [ha1, ha2, ← Int.mul_add]
            have : (L : Int) * w * (g : Int) = ((L : Int) * (g : Int)) * w := by ac_rfl
            rw [this, hLg]
          exact Int.eq_of_mul_eq_mul_right (by omega) hmul
        rcases hL_diff with ⟨t, ht⟩
        have hmod_i : ((i % L : Nat) : Int) = (i0 : Int) := by
          have hi_mod : (i : Int) % (L : Int) = (i0 : Int) % (L : Int) := by
            have : (i : Int) = (i0 : Int) + (L : Int) * t := by omega
            rw [this, Int.add_mul_emod_self_left]
          have h1' : ((i % L : Nat) : Int) = (i : Int) % (L : Int) := rfl
          have h2' : (i0 : Int) % (L : Int) = (i0 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
          rw [h1', hi_mod, h2']
        omega
      · intro hmod
        have hi_eq : i = L * (i / L) + i0 := by
          rw [← hmod]; exact (Nat.div_add_mod i L).symm
        constructor
        · rw [hi_eq]; exact Nat.dvd_add (Nat.dvd_trans hd1L (Nat.dvd_mul_right _ _)) hd1_i0
        · have hdiff : (k.val : Int) - (i : Int) =
              ((k.val : Int) - (i0 : Int)) - (L : Int) * ((i / L : Nat) : Int) := by
            have : (i : Int) = (L : Int) * ((i / L : Nat) : Int) + (i0 : Int) := by
              exact_mod_cast hi_eq
            omega
          rw [hdiff]
          exact Int.dvd_sub hd2_k_sub_i0 (Int.dvd_trans (Int.ofNat_dvd.mpr hd2L) (Int.dvd_mul_right _ _))
    have hrew : natSum n (fun i => if d1 ∣ i ∧ d2 ∣ (n + k.val - i) % n then (d1 : Int) * (d2 : Int) else 0) =
        natSum n (fun i => if i % L = i0 then (d1 : Int) * (d2 : Int) else 0) := by
      apply natSum_congr
      intro i hi
      by_cases h : i % L = i0
      · simp [h, (hcond i hi).mpr h]
      · have hnc : ¬(d1 ∣ i ∧ d2 ∣ (n + k.val - i) % n) := fun hc => h ((hcond i hi).mp hc)
        simp only [h, hnc, ite_false]
    rw [hrew]
    rcases hLn with ⟨m, hm⟩
    rw [hm, count_mod_eq hi0_lt]
    have hLg : (L : Int) * (g : Int) = (d1 : Int) * (d2 : Int) := by exact_mod_cast hL_mul
    have hmL : ((L * m : Nat) : Int) = (L : Int) * (m : Int) := by exact_mod_cast rfl
    rw [hmL, ← hLg]
    ac_rfl
  · simp only [hgk, ite_false, Int.mul_zero]
    rw [natSum_congr (g := fun _ => 0)]
    · exact natSum_const_zero n
    · intro i hi
      have hnot : ¬(d1 ∣ i ∧ d2 ∣ (n + k.val - i) % n) := by
        rintro ⟨hd1i, hd2i⟩
        apply hgk
        have hgi : g ∣ i := Nat.dvd_trans hg1 hd1i
        have hgm : g ∣ (n + k.val - i) % n := Nat.dvd_trans hg2 hd2i
        have hgn_mul : g ∣ n * ((n + k.val - i) / n) := Nat.dvd_trans hgn (Nat.dvd_mul_right _ _)
        have hdecomp : n * ((n + k.val - i) / n) + (n + k.val - i) % n = n + k.val - i :=
          Nat.div_add_mod (n + k.val - i) n
        have hg_sub : g ∣ (n + k.val - i) := by rw [← hdecomp]; exact Nat.dvd_add hgn_mul hgm
        have hg_nk : g ∣ (n + k.val) := by
          have : n + k.val = (n + k.val - i) + i := by omega
          rw [this]; exact Nat.dvd_add hg_sub hgi
        exact (Nat.dvd_add_right hgn).mp hg_nk
      simp [hnot]

/-- The m-th Ramanujan scaled idempotent `E_m^(n) = sum_{d | m} mobius(m/d) • D_d` in `Z[C_n]`. -/
def E_elem (n m : Nat) : ZCn n :=
  zcnSum n (m + 1) (fun d => if d ≥ 1 ∧ d ∣ m then ZCn.smul (mobius (m / d)) (D_elem n d) else 0)

/-- Mobius inversion for Ramanujan elements: `sum_{e | r} E_e^(n) = D_r`. -/
theorem ramanujan_sum_divisors {n r : Nat} (hr : r ≥ 1) :
    zcnSum n (r + 1) (fun e => if e ≥ 1 ∧ e ∣ r then E_elem n e else 0) = D_elem n r := by
  have h1 : zcnSum n (r + 1) (fun e => if e ≥ 1 ∧ e ∣ r then E_elem n e else 0) =
      zcnSum n (r + 1) (fun e => zcnSum n (r + 1) (fun d =>
        if e ≥ 1 ∧ e ∣ r ∧ d ≥ 1 ∧ d ∣ e then ZCn.smul (mobius (e / d)) (D_elem n d) else 0)) := by
    apply zcnSum_congr
    intro e he
    by_cases hre : e ≥ 1 ∧ e ∣ r
    · simp only [hre, and_self, ite_true, E_elem]
      -- Extend sum from e + 1 to r + 1 (terms with d > e have ¬(d | e))
      have he_le : e ≤ r := Nat.le_of_dvd (by omega) hre.2
      ext j
      simp only [zcnSum_coeff]
      have hsplit : r + 1 = (e + 1) + (r - e) := by omega
      symm
      conv => lhs; arg 1; rw [hsplit]
      rw [natSum_append]
      have htail : natSum (r - e) (fun t =>
          (if e ≥ 1 ∧ e ∣ r ∧ e + 1 + t ≥ 1 ∧ (e + 1 + t) ∣ e then
            ZCn.smul (mobius (e / (e + 1 + t))) (D_elem n (e + 1 + t)) else 0).coeff j) = 0 := by
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_const_zero (r - e)
        · intro t _
          have hnd : ¬((e + 1 + t) ∣ e) := by
            intro hd
            have := Nat.le_of_dvd (by omega) hd
            omega
          simp [hnd, ZCn.zero_coeff]
      have htail2 : natSum (r - e) (fun t =>
          (if True ∧ True ∧ e + 1 + t ≥ 1 ∧ (e + 1 + t) ∣ e then
            ZCn.smul (mobius (e / (e + 1 + t))) (D_elem n (e + 1 + t)) else 0).coeff j) = 0 := by
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_const_zero (r - e)
        · intro t _
          have hnd : ¬((e + 1 + t) ∣ e) := by
            intro hd
            have := Nat.le_of_dvd (by omega) hd
            omega
          simp [hnd, ZCn.zero_coeff]
      rw [htail2, Int.add_zero]
      apply natSum_congr
      intro d _
      simp
    · simp only [hre, ite_false]
      ext j; simp only [zcnSum_coeff, ZCn.zero_coeff]
      symm
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero (r + 1)
      · intro d _
        have hnot : ¬(e ≥ 1 ∧ e ∣ r ∧ d ≥ 1 ∧ d ∣ e) := fun h => hre ⟨h.1, h.2.1⟩
        simp [hnot, ZCn.zero_coeff]
  rw [h1, zcnSum_comm]
  have h2 : zcnSum n (r + 1) (fun d => zcnSum n (r + 1) (fun e =>
        if e ≥ 1 ∧ e ∣ r ∧ d ≥ 1 ∧ d ∣ e then ZCn.smul (mobius (e / d)) (D_elem n d) else 0)) =
      zcnSum n (r + 1) (fun d => if d ≥ 1 ∧ d ∣ r then
        ZCn.smul (natSum (r + 1) (fun e => if e ≥ 1 ∧ d ∣ e ∧ e ∣ r then mobius (e / d) else 0)) (D_elem n d)
        else 0) := by
    apply zcnSum_congr
    intro d _
    by_cases hdr : d ≥ 1 ∧ d ∣ r
    · simp only [hdr, and_self, ite_true]
      rw [← zcnSum_smul_right]
      apply zcnSum_congr
      intro e _
      by_cases he : e ≥ 1 ∧ d ∣ e ∧ e ∣ r
      · simp [he.1, he.2.1, he.2.2]
      · simp only [he, ite_false, ZCn.zero_smul]
        split
        · rename_i h; exact False.elim (he ⟨h.1, h.2.2.2, h.2.1⟩)
        · rfl
    · simp only [hdr, ite_false]
      ext j; simp only [zcnSum_coeff, ZCn.zero_coeff]
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero (r + 1)
      · intro e _
        have hnot : ¬(e ≥ 1 ∧ e ∣ r ∧ d ≥ 1 ∧ d ∣ e) :=
          fun h => hdr ⟨h.2.2.1, Nat.dvd_trans h.2.2.2 h.2.1⟩
        simp [hnot, ZCn.zero_coeff]
  rw [h2]
  -- Wait: here we have mobius (e / d), which is mobius(r / e) after reindexing?
  -- Wait: sum_{d | e | r} mobius(e / d) = sum_{t | (r / d)} mobius(t) = [d = r]!
  have h3 : ∀ d, d < r + 1 → d ≥ 1 → d ∣ r →
      natSum (r + 1) (fun e => if e ≥ 1 ∧ d ∣ e ∧ e ∣ r then mobius (e / d) else 0) =
      if d = r then 1 else 0 := by
    intro d _ hd1 hdr
    have hq_pos : r / d ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hdr) (by omega)
    have hrd : d * (r / d) = r := Nat.mul_div_cancel' hdr
    have hbij : natSum (r + 1) (fun e => if e ≥ 1 ∧ d ∣ e ∧ e ∣ r then mobius (e / d) else 0) =
        natSum (r / d + 1) (fun t => if t ≥ 1 ∧ t ∣ (r / d) then mobius t else 0) := by
      have hL : natSum (r + 1) (fun e => if e ≥ 1 ∧ d ∣ e ∧ e ∣ r then mobius (e / d) else 0) =
          natSum (r + 1) (fun e => natSum (r / d + 1) (fun t =>
            if t ≥ 1 ∧ t ∣ (r / d) ∧ e = d * t then mobius t else 0)) := by
        apply natSum_congr
        intro e _
        by_cases he : e ≥ 1 ∧ d ∣ e ∧ e ∣ r
        · rcases he with ⟨he1, hde, her⟩
          let t0 := e / d
          have hdt0 : d * t0 = e := Nat.mul_div_cancel' hde
          have ht0_pos : t0 ≥ 1 := Nat.div_pos (Nat.le_of_dvd (by omega) hde) (by omega)
          have ht0_dvd : t0 ∣ (r / d) := by
            rcases her with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have : d * (r / d) = d * (t0 * c) := by rw [hrd, hc, ← hdt0, Nat.mul_assoc]
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have ht0_lt : t0 < r / d + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) ht0_dvd)
          have hdt0_sym : e = d * t0 := hdt0.symm
          rw [natSum_single ht0_lt]
          · split
            · split
              · rfl
              · rename_i h; exact False.elim (h ⟨ht0_pos, ht0_dvd, hdt0_sym⟩)
            · rename_i h; exact False.elim (h ⟨he1, hde, her⟩)
          · intro t _ hne
            have hnot : ¬(e = d * t) := by
              intro h
              apply hne
              exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) (by rw [← h, hdt0])
            simp [hnot]
        · simp only [he, ite_false]
          symm
          rw [natSum_congr (g := fun _ => 0)]
          · exact natSum_const_zero (r / d + 1)
          · intro t _
            have hnot : ¬(t ≥ 1 ∧ t ∣ (r / d) ∧ e = d * t) := by
              rintro ⟨ht1, htr, h⟩
              apply he
              refine ⟨by rw [h]; exact Nat.mul_pos (by omega) (by omega), ⟨t, h⟩, ?_⟩
              rcases htr with ⟨c, hc⟩
              exact ⟨c, by rw [← hrd, hc, h, Nat.mul_assoc]⟩
            simp [hnot]
      have hR : natSum (r / d + 1) (fun t => if t ≥ 1 ∧ t ∣ (r / d) then mobius t else 0) =
          natSum (r / d + 1) (fun t => natSum (r + 1) (fun e =>
            if t ≥ 1 ∧ t ∣ (r / d) ∧ e = d * t then mobius t else 0)) := by
        apply natSum_congr
        intro t _
        by_cases ht : t ≥ 1 ∧ t ∣ (r / d)
        · have hdt_lt : d * t < r + 1 := by
            have : t ≤ r / d := Nat.le_of_dvd (by omega) ht.2
            have : d * t ≤ d * (r / d) := Nat.mul_le_mul_left d this
            omega
          rw [natSum_single hdt_lt]
          · simp [ht.1, ht.2]
          · intro e _ hne
            simp [hne]
        · simp only [ht, ite_false]
          symm
          rw [natSum_congr (g := fun _ => 0)]
          · exact natSum_const_zero (r + 1)
          · intro e _
            have hnot : ¬(t ≥ 1 ∧ t ∣ (r / d) ∧ e = d * t) := fun h => ht ⟨h.1, h.2.1⟩
            simp [hnot]
      rw [hL, hR, natSum_comm]
    rw [hbij, sum_mobius_divisors (r / d) hq_pos]
    have hiff : r / d = 1 ↔ d = r := by
      constructor
      · intro h1; rw [← hrd, h1, Nat.mul_one]
      · intro hdr'; subst hdr'; exact Nat.div_self (by omega)
    by_cases h : d = r
    · have hq1 : r / d = 1 := hiff.mpr h
      rw [hq1]; simp [h]
    · have hq1 : r / d ≠ 1 := fun h1 => h (hiff.mp h1)
      simp [h, hq1]
  rw [zcnSum_single (Nat.lt_succ_self r)]
  · have hself : r ≥ 1 ∧ r ∣ r := ⟨hr, Nat.dvd_refl r⟩
    simp only [hself, and_self, ite_true]
    rw [h3 r (Nat.lt_succ_self r) hr (Nat.dvd_refl r)]
    simp [ZCn.one_smul]
  · intro d hd hne
    by_cases hdr : d ≥ 1 ∧ d ∣ r
    · simp only [hdr, and_self, ite_true]
      rw [h3 d hd hdr.1 hdr.2]
      simp [hne, ZCn.zero_smul]
    · simp [hdr]

/-- Theorem 2a (Completeness of Ramanujan Idempotents): `sum_{m | n} E_m^(n) = n • 1`. -/
theorem ramanujan_sum_all {n : Nat} (hn : n ≥ 1) :
    zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then E_elem n m else 0) =
      ZCn.smul (n : Int) (1 : ZCn n) := by
  rw [ramanujan_sum_divisors hn, D_elem_self]

/-- Theorem 2b (Orthogonality of Ramanujan Idempotents):
    `E_{m1}^(n) * E_{m2}^(n) = n • E_{m1}^(n)` if `m1 = m2`, else `0`. -/
theorem ramanujan_mul_orth {n m1 m2 : Nat} (hn : n ≥ 1)
    (hm1 : m1 ≥ 1) (hm2 : m2 ≥ 1) (h1 : m1 ∣ n) (h2 : m2 ∣ n) :
    E_elem n m1 * E_elem n m2 = if m1 = m2 then ZCn.smul (n : Int) (E_elem n m1) else 0 := by
  -- Expand E_{m1} * E_{m2} using D_{d1} * D_{d2} = n • D_{gcd(d1, d2)} = n • sum_{e | gcd(d1,d2)} E_e
  have hexp : E_elem n m1 * E_elem n m2 =
      zcnSum n (m1 + 1) (fun d1 => zcnSum n (m2 + 1) (fun d2 =>
        if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 then
          ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (D_elem n (Nat.gcd d1 d2))
        else 0)) := by
    conv => lhs; unfold E_elem
    rw [zcnSum_mul_right]
    apply zcnSum_congr
    intro d1 _
    by_cases hd1 : d1 ≥ 1 ∧ d1 ∣ m1
    · simp only [hd1, and_self, ite_true]
      rw [zcnSum_mul_left]
      apply zcnSum_congr
      intro d2 _
      by_cases hd2 : d2 ≥ 1 ∧ d2 ∣ m2
      · simp only [hd2, and_self, ite_true]
        rw [ZCn.smul_mul_left, ZCn.smul_mul_right, ZCn.smul_smul]
        rw [D_elem_mul hn hd1.1 hd2.1 (Nat.dvd_trans hd1.2 h1) (Nat.dvd_trans hd2.2 h2)]
        rw [ZCn.smul_smul]
        congr 1; ac_rfl
      · simp only [hd2, ite_false, ZCn.mul_zero]
        simp
    · simp only [hd1, ite_false, ZCn.zero_mul]
      ext j; simp only [zcnSum_coeff, ZCn.zero_coeff]
      symm
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero (m2 + 1)
      · intro d2 _
        have hnot : ¬(d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2) := fun h => hd1 ⟨h.1, h.2.1⟩
        simp [hnot, ZCn.zero_coeff]
  rw [hexp]
  -- Replace D_{gcd(d1, d2)} with sum_{e <= m1, e | d1, e | d2} E_e
  have hrep : ∀ d1 d2, d1 ≥ 1 → d1 ∣ m1 → d2 ≥ 1 → d2 ∣ m2 →
      D_elem n (Nat.gcd d1 d2) =
      zcnSum n (m1 + 1) (fun e => if e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2 then E_elem n e else 0) := by
    intro d1 d2 hd1 _ hd2 _
    have hg_pos : Nat.gcd d1 d2 ≥ 1 := Nat.gcd_pos_of_pos_left d2 (by omega)
    rw [← ramanujan_sum_divisors (n := n) hg_pos]
    have hg_le : Nat.gcd d1 d2 ≤ m1 :=
      Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d1 d2)) (Nat.le_of_dvd (by omega) ‹d1 ∣ m1›)
    ext j
    simp only [zcnSum_coeff]
    have hsplit : m1 + 1 = (Nat.gcd d1 d2 + 1) + (m1 - Nat.gcd d1 d2) := by omega
    symm
    conv => lhs; arg 1; rw [hsplit]
    rw [natSum_append]
    have htail : natSum (m1 - Nat.gcd d1 d2) (fun t =>
        (if Nat.gcd d1 d2 + 1 + t ≥ 1 ∧ (Nat.gcd d1 d2 + 1 + t) ∣ d1 ∧
            (Nat.gcd d1 d2 + 1 + t) ∣ d2 then E_elem n (Nat.gcd d1 d2 + 1 + t) else 0).coeff j) = 0 := by
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero _
      · intro t _
        have hnd : ¬((Nat.gcd d1 d2 + 1 + t) ∣ d1 ∧ (Nat.gcd d1 d2 + 1 + t) ∣ d2) := by
          rintro ⟨ha, hb⟩
          have hg := Nat.dvd_gcd ha hb
          have hle := Nat.le_of_dvd (by omega) hg
          omega
        simp [hnd, ZCn.zero_coeff]
    rw [htail, Int.add_zero]
    apply natSum_congr
    intro e _
    have hiff : e ∣ Nat.gcd d1 d2 ↔ e ∣ d1 ∧ e ∣ d2 := Nat.dvd_gcd_iff
    by_cases h : e ≥ 1 ∧ e ∣ Nat.gcd d1 d2
    · simp [h.1, h.2, hiff.mp h.2]
    · have hnot : ¬(e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2) := fun hc => h ⟨hc.1, hiff.mpr hc.2⟩
      simp [h, hnot]
  have htriple :
      zcnSum n (m1 + 1) (fun d1 => zcnSum n (m2 + 1) (fun d2 =>
        if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 then
          ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (D_elem n (Nat.gcd d1 d2))
        else 0)) =
      zcnSum n (m1 + 1) (fun e =>
        ZCn.smul ((n : Int) *
          (natSum (m1 + 1) (fun d1 => if d1 ≥ 1 ∧ e ∣ d1 ∧ d1 ∣ m1 then mobius (m1 / d1) else 0)) *
          (natSum (m2 + 1) (fun d2 => if d2 ≥ 1 ∧ e ∣ d2 ∧ d2 ∣ m2 then mobius (m2 / d2) else 0)))
          (if e ≥ 1 ∧ e ∣ m1 ∧ e ∣ m2 then E_elem n e else 0)) := by
    have hstep1 :
        zcnSum n (m1 + 1) (fun d1 => zcnSum n (m2 + 1) (fun d2 =>
          if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 then
            ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (D_elem n (Nat.gcd d1 d2))
          else 0)) =
        zcnSum n (m1 + 1) (fun d1 => zcnSum n (m2 + 1) (fun d2 => zcnSum n (m1 + 1) (fun e =>
          if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2 then
            ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (E_elem n e)
          else 0))) := by
      apply zcnSum_congr; intro d1 _
      apply zcnSum_congr; intro d2 _
      by_cases hd : d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2
      · simp only [hd, and_self, ite_true]
        rw [hrep d1 d2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2, ← zcnSum_smul_left]
        apply zcnSum_congr; intro e _
        by_cases he : e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2
        · simp [he.1, he.2.1, he.2.2]
        · simp [he, ZCn.smul_zero]
      · simp only [hd, ite_false]
        ext j; simp only [zcnSum_coeff, ZCn.zero_coeff]
        symm
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_const_zero (m1 + 1)
        · intro e _
          have hnot : ¬(d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2) :=
            fun h => hd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          simp [hnot, ZCn.zero_coeff]
    rw [hstep1]
    -- Commute sums: d1, d2, e -> e, d1, d2
    have hcomm1 :
        zcnSum n (m1 + 1) (fun d1 => zcnSum n (m2 + 1) (fun d2 => zcnSum n (m1 + 1) (fun e =>
          if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2 then
            ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (E_elem n e)
          else 0))) =
        zcnSum n (m1 + 1) (fun e => zcnSum n (m1 + 1) (fun d1 => zcnSum n (m2 + 1) (fun d2 =>
          if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2 then
            ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (E_elem n e)
          else 0))) := by
      have ha : ∀ d1,
          zcnSum n (m2 + 1) (fun d2 => zcnSum n (m1 + 1) (fun e =>
            if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2 then
              ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (E_elem n e)
            else 0)) =
          zcnSum n (m1 + 1) (fun e => zcnSum n (m2 + 1) (fun d2 =>
            if d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2 then
              ZCn.smul ((n : Int) * mobius (m1 / d1) * mobius (m2 / d2)) (E_elem n e)
            else 0)) := fun d1 => zcnSum_comm _
      rw [zcnSum_congr (fun d1 _ => ha d1), zcnSum_comm]
    rw [hcomm1]
    apply zcnSum_congr
    intro e _
    by_cases he : e ≥ 1 ∧ e ∣ m1 ∧ e ∣ m2
    · simp only [he, and_self, ite_true]
      ext j
      simp only [zcnSum_coeff, ZCn.smul_coeff]
      let f1 : Nat → Int := fun d1 => if d1 ≥ 1 ∧ e ∣ d1 ∧ d1 ∣ m1 then mobius (m1 / d1) else 0
      let f2 : Nat → Int := fun d2 => if d2 ≥ 1 ∧ e ∣ d2 ∧ d2 ∣ m2 then mobius (m2 / d2) else 0
      have hfactor : ((n : Int) * natSum (m1 + 1) f1 * natSum (m2 + 1) f2) * (E_elem n e).coeff j =
          natSum (m1 + 1) (fun d1 => natSum (m2 + 1) (fun d2 =>
            (n : Int) * f1 d1 * f2 d2 * (E_elem n e).coeff j)) := by
        rw [← natSum_mul_left (m1 + 1) (n : Int) f1]
        rw [← natSum_mul_right (m1 + 1) _ (natSum (m2 + 1) f2)]
        rw [← natSum_mul_right (m1 + 1) _ ((E_elem n e).coeff j)]
        apply natSum_congr; intro d1 _
        rw [← natSum_mul_left (m2 + 1) ((n : Int) * f1 d1) f2]
        rw [← natSum_mul_right (m2 + 1) _ ((E_elem n e).coeff j)]
      rw [hfactor]
      apply natSum_congr; intro d1 _
      apply natSum_congr; intro d2 _
      simp only [f1, f2]
      by_cases hd1 : d1 ≥ 1 ∧ e ∣ d1 ∧ d1 ∣ m1
      · by_cases hd2 : d2 ≥ 1 ∧ e ∣ d2 ∧ d2 ∣ m2
        · simp [hd1.1, hd1.2.1, hd1.2.2, hd2.1, hd2.2.1, hd2.2.2, ZCn.smul_coeff]
        · simp only [hd1, hd2, ite_false, Int.mul_zero, Int.zero_mul]
          split
          · rename_i h; exact False.elim (hd2 ⟨h.2.2.1, h.2.2.2.2.2.2, h.2.2.2.1⟩)
          · rfl
      · simp only [hd1, ite_false, Int.mul_zero, Int.zero_mul]
        split
        · rename_i h; exact False.elim (hd1 ⟨h.1, h.2.2.2.2.2.1, h.2.1⟩)
        · rfl
    · simp only [he, ite_false, ZCn.smul_zero]
      ext j; simp only [zcnSum_coeff, ZCn.zero_coeff]
      rw [natSum_congr (g := fun _ => 0)]
      · exact natSum_const_zero (m1 + 1)
      · intro d1 _
        rw [natSum_congr (g := fun _ => 0)]
        · exact natSum_const_zero (m2 + 1)
        · intro d2 _
          have hnot : ¬(d1 ≥ 1 ∧ d1 ∣ m1 ∧ d2 ≥ 1 ∧ d2 ∣ m2 ∧ e ≥ 1 ∧ e ∣ d1 ∧ e ∣ d2) :=
            fun h => he ⟨h.2.2.2.2.1, Nat.dvd_trans h.2.2.2.2.2.1 h.2.1, Nat.dvd_trans h.2.2.2.2.2.2 h.2.2.2.1⟩
          simp [hnot, ZCn.zero_coeff]
  rw [htriple]
  -- Evaluate the two interval Mobius sums: nonzero iff e = m1 AND e = m2
  by_cases heq : m1 = m2
  · subst heq
    simp only [ite_true]
    rw [zcnSum_single (Nat.lt_succ_self m1)]
    · have hself : m1 ≥ 1 ∧ m1 ∣ m1 ∧ m1 ∣ m1 := ⟨hm1, Nat.dvd_refl m1, Nat.dvd_refl m1⟩
      simp only [hself, and_self, ite_true]
      rw [sum_mobius_interval hm1 hm1 (Nat.dvd_refl m1)]
      simp
    · intro e _ hne
      by_cases he : e ≥ 1 ∧ e ∣ m1 ∧ e ∣ m1
      · rw [sum_mobius_interval he.1 hm1 he.2.1]
        simp [hne, ZCn.zero_smul]
      · have he' : ¬(e ≥ 1 ∧ e ∣ m1) := fun h => he ⟨h.1, h.2, h.2⟩
        simp [he', ZCn.smul_zero]
  · simp only [heq, ite_false]
    ext j; simp only [zcnSum_coeff, ZCn.zero_coeff]
    rw [natSum_congr (g := fun _ => 0)]
    · exact natSum_const_zero (m1 + 1)
    · intro e _
      by_cases he : e ≥ 1 ∧ e ∣ m1 ∧ e ∣ m2
      · rw [sum_mobius_interval he.1 hm1 he.2.1, sum_mobius_interval he.1 hm2 he.2.2]
        by_cases h1e : e = m1
        · subst h1e; simp [heq, ZCn.zero_smul, ZCn.zero_coeff]
        · simp [h1e, ZCn.zero_smul, ZCn.zero_coeff]
      · simp [he, ZCn.smul_zero, ZCn.zero_coeff]

/-! ## Section 6: Exact Fiber-Product Reduction and Reconstruction (Theorem 3) -/

/-- Exact divisibility of a `Z[C_n]` element by an integer `d`. -/
def ZCn.Dvd {n : Nat} (d : Int) (x : ZCn n) : Prop :=
  ∀ k : Fin n, d ∣ x.coeff k

/-- Exact coefficientwise division of a `Z[C_n]` element by an integer `d`. -/
def ZCn.divExact {n : Nat} (d : Int) (x : ZCn n) : ZCn n :=
  ⟨fun k => x.coeff k / d⟩

theorem ZCn.smul_divExact {n : Nat} {d : Int} {x : ZCn n} (hd : ZCn.Dvd d x) :
    ZCn.smul d (ZCn.divExact d x) = x := by
  ext k
  simp only [ZCn.smul_coeff, ZCn.divExact]
  exact Int.mul_ediv_cancel' (hd k)

/-- The m-th cyclotomic component equation in `Z[C_n]`. -/
def IsGenPellComp (n m : Nat) (D C X Y : ZCn n) : Prop :=
  (X * X - D * (Y * Y)) * E_elem n m = C * E_elem n m

def IsPellComp (n m : Nat) (D X Y : ZCn n) : Prop :=
  IsGenPellComp n m D 1 X Y

/-- Theorem 3a (Exact Cyclotomic Decomposition in `Z[C_n]`):
    `X^2 - D Y^2 = C` holds in `Z[C_n]` iff it holds in every cyclotomic component `E_m^(n)` (`m | n`). -/
theorem genPell_ZCn_iff_components {n : Nat} (hn : n ≥ 1) (D C X Y : ZCn n) :
    IsGenPellZCn D C X Y ↔ ∀ m, m ≥ 1 → m ∣ n → IsGenPellComp n m D C X Y := by
  unfold IsGenPellZCn IsGenPellComp
  constructor
  · intro h m _ _
    rw [h]
  · intro hcomp
    have hsum : zcnSum n (n + 1) (fun m =>
          if m ≥ 1 ∧ m ∣ n then (X * X - D * (Y * Y)) * E_elem n m else 0) =
        zcnSum n (n + 1) (fun m =>
          if m ≥ 1 ∧ m ∣ n then C * E_elem n m else 0) := by
      apply zcnSum_congr
      intro m _
      by_cases hm : m ≥ 1 ∧ m ∣ n
      · simp only [hm, and_self, ite_true]
        exact hcomp m hm.1 hm.2
      · simp [hm]
    have hL : (X * X - D * (Y * Y)) *
        zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then E_elem n m else 0) =
        zcnSum n (n + 1) (fun m =>
          if m ≥ 1 ∧ m ∣ n then (X * X - D * (Y * Y)) * E_elem n m else 0) := by
      rw [zcnSum_mul_left]
      apply zcnSum_congr; intro m _
      by_cases hm : m ≥ 1 ∧ m ∣ n <;> simp [hm, ZCn.mul_zero]
    have hR : C *
        zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then E_elem n m else 0) =
        zcnSum n (n + 1) (fun m =>
          if m ≥ 1 ∧ m ∣ n then C * E_elem n m else 0) := by
      rw [zcnSum_mul_left]
      apply zcnSum_congr; intro m _
      by_cases hm : m ≥ 1 ∧ m ∣ n <;> simp [hm, ZCn.mul_zero]
    rw [← hL, ← hR, ramanujan_sum_all hn, ZCn.smul_mul_right, ZCn.smul_mul_right,
        ZCn.mul_one, ZCn.mul_one] at hsum
    exact ZCn.smul_cancel (by omega) hsum

/-- Ramanujan-weighted sum `sum_{m | n} f(m) * E_m^(n)` in `Z[C_n]`. -/
def ramanujanSum (n : Nat) (f : Nat → ZCn n) : ZCn n :=
  zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then f m * E_elem n m else 0)

theorem ramanujanSum_mul_E {n m0 : Nat} (hn : n ≥ 1) (hm0 : m0 ≥ 1) (hdvd : m0 ∣ n)
    (f : Nat → ZCn n) :
    ramanujanSum n f * E_elem n m0 = ZCn.smul (n : Int) (f m0 * E_elem n m0) := by
  unfold ramanujanSum
  rw [zcnSum_mul_right]
  have hm0_lt : m0 < n + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hdvd)
  rw [zcnSum_single hm0_lt]
  · simp only [hm0, hdvd, and_self, ite_true]
    rw [ZCn.mul_assoc, ramanujan_mul_orth hn hm0 hm0 hdvd hdvd]
    simp [ZCn.smul_mul_right]
  · intro m _ hne
    by_cases hm : m ≥ 1 ∧ m ∣ n
    · simp only [hm, and_self, ite_true]
      rw [ZCn.mul_assoc, ramanujan_mul_orth hn hm.1 hm0 hm.2 hdvd]
      simp [hne, ZCn.mul_zero]
    · simp [hm, ZCn.zero_mul]

/-- Theorem 3b (Exact Mod-n Congruence-Lifting Criterion):
    A family of component elements `f(m)` lifts to a global element `X ∈ Z[C_n]`
    matching `f(m)` on every cyclotomic component iff `n | ramanujanSum n f`. -/
theorem ramanujan_lift_iff {n : Nat} (hn : n ≥ 1) (f : Nat → ZCn n) :
    (∃ X : ZCn n, ∀ m, m ≥ 1 → m ∣ n → X * E_elem n m = f m * E_elem n m) ↔
      ZCn.Dvd (n : Int) (ramanujanSum n f) := by
  constructor
  · rintro ⟨X, hX⟩
    have hsum : ramanujanSum n f = ZCn.smul (n : Int) X := by
      unfold ramanujanSum
      have h1 : zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then f m * E_elem n m else 0) =
          zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then X * E_elem n m else 0) := by
        apply zcnSum_congr; intro m _
        by_cases hm : m ≥ 1 ∧ m ∣ n
        · simp only [hm, and_self, ite_true]; exact (hX m hm.1 hm.2).symm
        · simp [hm]
      rw [h1]
      have h2 : X * zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then E_elem n m else 0) =
          zcnSum n (n + 1) (fun m => if m ≥ 1 ∧ m ∣ n then X * E_elem n m else 0) := by
        rw [zcnSum_mul_left]
        apply zcnSum_congr; intro m _
        by_cases hm : m ≥ 1 ∧ m ∣ n <;> simp [hm, ZCn.mul_zero]
      rw [← h2, ramanujan_sum_all hn, ZCn.smul_mul_right, ZCn.mul_one]
    rw [hsum]
    intro k
    simp only [ZCn.smul_coeff]
    exact Int.dvd_mul_right (n : Int) (X.coeff k)
  · intro hdvd
    refine ⟨ZCn.divExact (n : Int) (ramanujanSum n f), ?_⟩
    intro m hm hmn
    apply ZCn.smul_cancel (c := (n : Int)) (by omega)
    rw [← ZCn.smul_mul_left, ZCn.smul_divExact hdvd]
    exact ramanujanSum_mul_E hn hm hmn f

/-- Theorem 3c (Constructive Pell Reconstruction in `Z[C_n]`):
    Given component Pell solutions `fx, fy` satisfying the mod-n Ramanujan congruences,
    their exact quotient lifts `(SX / n, SY / n)` solve `X^2 - D Y^2 = C` in `Z[C_n]`. -/
theorem genPell_ZCn_reconstruct {n : Nat} (hn : n ≥ 1) (D C : ZCn n)
    (fx fy : Nat → ZCn n)
    (hcomp : ∀ m, m ≥ 1 → m ∣ n → IsGenPellComp n m D C (fx m) (fy m))
    (hdx : ZCn.Dvd (n : Int) (ramanujanSum n fx))
    (hdy : ZCn.Dvd (n : Int) (ramanujanSum n fy)) :
    IsGenPellZCn D C (ZCn.divExact (n : Int) (ramanujanSum n fx))
                     (ZCn.divExact (n : Int) (ramanujanSum n fy)) := by
  let X := ZCn.divExact (n : Int) (ramanujanSum n fx)
  let Y := ZCn.divExact (n : Int) (ramanujanSum n fy)
  have hX : ∀ m, m ≥ 1 → m ∣ n → X * E_elem n m = fx m * E_elem n m := by
    intro m hm hmn
    apply ZCn.smul_cancel (c := (n : Int)) (by omega)
    rw [← ZCn.smul_mul_left, ZCn.smul_divExact hdx]
    exact ramanujanSum_mul_E hn hm hmn fx
  have hY : ∀ m, m ≥ 1 → m ∣ n → Y * E_elem n m = fy m * E_elem n m := by
    intro m hm hmn
    apply ZCn.smul_cancel (c := (n : Int)) (by omega)
    rw [← ZCn.smul_mul_left, ZCn.smul_divExact hdy]
    exact ramanujanSum_mul_E hn hm hmn fy
  rw [genPell_ZCn_iff_components hn]
  intro m hm hmn
  unfold IsGenPellComp
  have hE2 : E_elem n m * E_elem n m = ZCn.smul (n : Int) (E_elem n m) := by
    rw [ramanujan_mul_orth hn hm hm hmn hmn]; simp
  apply ZCn.smul_cancel (c := (n : Int)) (by omega)
  have h1 : ZCn.smul (n : Int) ((X * X - D * (Y * Y)) * E_elem n m) =
      (X * E_elem n m) * (X * E_elem n m) - D * ((Y * E_elem n m) * (Y * E_elem n m)) := by
    rw [ZCn.sub_mul, ZCn.smul_sub]
    congr 1
    · have ha : (X * E_elem n m) * (X * E_elem n m) = (X * X) * (E_elem n m * E_elem n m) := by ac_rfl
      rw [ha, hE2, ZCn.smul_mul_right]
    · have hb : D * ((Y * E_elem n m) * (Y * E_elem n m)) = (D * (Y * Y)) * (E_elem n m * E_elem n m) := by ac_rfl
      rw [hb, hE2, ZCn.smul_mul_right]
  have h2 : ZCn.smul (n : Int) ((fx m * fx m - D * (fy m * fy m)) * E_elem n m) =
      (fx m * E_elem n m) * (fx m * E_elem n m) - D * ((fy m * E_elem n m) * (fy m * E_elem n m)) := by
    rw [ZCn.sub_mul, ZCn.smul_sub]
    congr 1
    · have ha : (fx m * E_elem n m) * (fx m * E_elem n m) = (fx m * fx m) * (E_elem n m * E_elem n m) := by ac_rfl
      rw [ha, hE2, ZCn.smul_mul_right]
    · have hb : D * ((fy m * E_elem n m) * (fy m * E_elem n m)) =
          (D * (fy m * fy m)) * (E_elem n m * E_elem n m) := by ac_rfl
      rw [hb, hE2, ZCn.smul_mul_right]
  rw [h1, hX m hm hmn, hY m hm hmn, ← h2]
  exact congrArg (ZCn.smul (n : Int)) (hcomp m hm hmn)

/-! ## Section 7: Finite-Index Congruence-Lifting Theorem for All `n >= 1` (Theorem 5) -/

/-- Self-contained Pigeonhole Principle: any function `Fin (M + 1) -> Fin M` has a collision. -/
theorem pigeonhole_fin : ∀ (M : Nat) (f : Fin (M + 1) → Fin M),
    ∃ i j : Fin (M + 1), i.val < j.val ∧ f i = f j
  | 0, f => False.elim (Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_one⟩).isLt)
  | M + 1, f => by
    -- Check if any i < M + 1 has f i = f (M + 1)
    by_cases hhit : ∃ i : Fin (M + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨M + 1, Nat.lt_succ_self _⟩
    · rcases hhit with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨M + 1, Nat.lt_succ_self _⟩, i.isLt, hi⟩
    · -- Otherwise, compress codomain from Fin (M + 1) \ {f(M+1)} into Fin M
      let last := f ⟨M + 1, Nat.lt_succ_self _⟩
      let g : Fin (M + 1) → Fin M := fun i =>
        let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hv : v.val < last.val then ⟨v.val, Nat.lt_of_lt_of_le hv (Nat.lt_succ_iff.mp last.isLt)⟩
        else ⟨v.val - 1, by
          have hne : v ≠ last := fun heq => hhit ⟨i, heq⟩
          have hne_val : v.val ≠ last.val := fun h => hne (Fin.ext h)
          have hgt : last.val < v.val := by omega
          have hlt : v.val < M + 1 := v.isLt
          omega⟩
      rcases pigeonhole_fin M g with ⟨i, j, hij, hge⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hne_i : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := fun heq => hhit ⟨i, heq⟩
      have hne_j : f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ last := fun heq => hhit ⟨j, heq⟩
      have hne_iv : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ last.val := fun h => hne_i (Fin.ext h)
      have hne_jv : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ last.val := fun h => hne_j (Fin.ext h)
      have hval := congrArg Fin.val hge
      simp only [g] at hval
      apply Fin.ext
      by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < last.val <;>
        by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < last.val
      · simp [hi, hj] at hval; exact hval
      · simp [hi, hj] at hval; omega
      · simp [hi, hj] at hval; omega
      · simp [hi, hj] at hval; omega

/-- Base-B encoding of a vector of `k` digits `< B` into `Nat`. -/
def encodeVec (B : Nat) : (k : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, v => encodeVec B k v + v k * B ^ k

theorem encodeVec_lt {B : Nat} (hB : B ≥ 1) : ∀ (k : Nat) (v : Nat → Nat),
    (∀ i, i < k → v i < B) → encodeVec B k v < B ^ k
  | 0, _, _ => by simp [encodeVec]
  | k + 1, v, hv => by
    simp only [encodeVec, Nat.pow_succ]
    have h1 := encodeVec_lt hB k v (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    have h2 : v k ≤ B - 1 := Nat.le_sub_one_of_lt (hv k (Nat.lt_succ_self k))
    have h3 : v k * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ h2
    have h4 : (B - 1) * B ^ k + B ^ k = B * B ^ k := by
      have : B = (B - 1) + 1 := by omega
      conv => rhs; arg 1; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    have h5 : B ^ k * B = B * B ^ k := Nat.mul_comm _ _
    omega

theorem encodeVec_inj {B : Nat} (hB : B ≥ 1) : ∀ (k : Nat) (v w : Nat → Nat),
    (∀ i, i < k → v i < B) → (∀ i, i < k → w i < B) →
    encodeVec B k v = encodeVec B k w → ∀ i, i < k → v i = w i
  | 0, _, _, _, _, _, i, hi => False.elim (Nat.not_lt_zero i hi)
  | k + 1, v, w, hv, hw, heq, i, hi => by
    simp only [encodeVec] at heq
    have hlt_v := encodeVec_lt hB k v (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    have hlt_w := encodeVec_lt hB k w (fun j hj => hw j (Nat.lt_succ_of_lt hj))
    have hpow_pos : B ^ k > 0 := Nat.pow_pos (by omega)
    have hvk : v k = w k := by
      have h1 : (encodeVec B k v + v k * B ^ k) / B ^ k = v k := by
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt_v, Nat.zero_add]
      have h2 : (encodeVec B k w + w k * B ^ k) / B ^ k = w k := by
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlt_w, Nat.zero_add]
      rw [← h1, heq, h2]
    have hrest : encodeVec B k v = encodeVec B k w := by
      rw [hvk] at heq; omega
    by_cases hik : i = k
    · subst hik; exact hvk
    · exact encodeVec_inj hB k v w
        (fun j hj => hv j (Nat.lt_succ_of_lt hj))
        (fun j hj => hw j (Nat.lt_succ_of_lt hj))
        hrest i (by omega)

/-- Congruence modulo `d` in `Z[C_n]`. -/
def ZCn.Cong {n : Nat} (d : Int) (x y : ZCn n) : Prop :=
  ZCn.Dvd d (x - y)

theorem ZCn.Cong_refl {n : Nat} (d : Int) (x : ZCn n) : ZCn.Cong d x x := by
  intro k; simp [ZCn.sub_coeff]

theorem ZCn.Cong_symm {n : Nat} {d : Int} {x y : ZCn n} (h : ZCn.Cong d x y) :
    ZCn.Cong d y x := by
  intro k
  have hk := h k
  simp only [ZCn.sub_coeff] at hk ⊢
  have : y.coeff k - x.coeff k = -(x.coeff k - y.coeff k) := by omega
  rw [this]; exact Int.dvd_neg.mpr hk

theorem ZCn.Cong_trans {n : Nat} {d : Int} {x y z : ZCn n}
    (h1 : ZCn.Cong d x y) (h2 : ZCn.Cong d y z) : ZCn.Cong d x z := by
  intro k
  have hk1 := h1 k; have hk2 := h2 k
  simp only [ZCn.sub_coeff] at hk1 hk2 ⊢
  have : x.coeff k - z.coeff k = (x.coeff k - y.coeff k) + (y.coeff k - z.coeff k) := by omega
  rw [this]; exact Int.dvd_add hk1 hk2

theorem ZCn.Cong_add {n : Nat} {d : Int} {x1 y1 x2 y2 : ZCn n}
    (h1 : ZCn.Cong d x1 y1) (h2 : ZCn.Cong d x2 y2) : ZCn.Cong d (x1 + x2) (y1 + y2) := by
  intro k
  have hk1 := h1 k; have hk2 := h2 k
  simp only [ZCn.sub_coeff, ZCn.add_coeff] at hk1 hk2 ⊢
  have : x1.coeff k + x2.coeff k - (y1.coeff k + y2.coeff k) =
      (x1.coeff k - y1.coeff k) + (x2.coeff k - y2.coeff k) := by omega
  rw [this]; exact Int.dvd_add hk1 hk2

theorem ZCn.Cong_sub {n : Nat} {d : Int} {x1 y1 x2 y2 : ZCn n}
    (h1 : ZCn.Cong d x1 y1) (h2 : ZCn.Cong d x2 y2) : ZCn.Cong d (x1 - x2) (y1 - y2) := by
  intro k
  have hk1 := h1 k; have hk2 := h2 k
  simp only [ZCn.sub_coeff] at hk1 hk2 ⊢
  have : x1.coeff k - x2.coeff k - (y1.coeff k - y2.coeff k) =
      (x1.coeff k - y1.coeff k) - (x2.coeff k - y2.coeff k) := by omega
  rw [this]; exact Int.dvd_sub hk1 hk2

theorem ZCn.Cong_mul_right {n : Nat} {d : Int} {x y : ZCn n} (z : ZCn n)
    (h : ZCn.Cong d x y) : ZCn.Cong d (x * z) (y * z) := by
  intro k
  have hsub : (x * z - y * z).coeff k = ((x - y) * z).coeff k := by rw [ZCn.sub_mul]
  rw [hsub, ZCn.mul_coeff]
  apply natSum_dvd
  intro i hi
  rw [ZCn.getCoeff_lt _ hi]
  exact Int.dvd_mul_of_dvd_left (h ⟨i, hi⟩)

theorem ZCn.Cong_mul {n : Nat} {d : Int} {x1 y1 x2 y2 : ZCn n}
    (h1 : ZCn.Cong d x1 y1) (h2 : ZCn.Cong d x2 y2) : ZCn.Cong d (x1 * x2) (y1 * y2) := by
  have ha := ZCn.Cong_mul_right x2 h1
  have hb := ZCn.Cong_mul_right y1 h2
  rw [ZCn.mul_comm x2 y1, ZCn.mul_comm y2 y1] at hb
  exact ZCn.Cong_trans ha hb

theorem ZCn.Cong_zcnSum {n k : Nat} {d : Int} {f g : Nat → ZCn n}
    (h : ∀ i, i < k → ZCn.Cong d (f i) (g i)) : ZCn.Cong d (zcnSum n k f) (zcnSum n k g) := by
  intro j
  simp only [ZCn.sub_coeff, zcnSum_coeff, ← natSum_sub]
  exact natSum_dvd (fun i hi => h i hi j)

/-- Component Pell invariant is preserved under Brahmagupta powers. -/
theorem pellPowZCn_isPellComp {n m : Nat} (hn : n ≥ 1) (hm : m ≥ 1) (hmn : m ∣ n)
    (D x y : ZCn n) (h : IsPellComp n m D x y) (r : Nat) :
    IsPellComp n m D (pellPowZCn D (x, y) r).1 (pellPowZCn D (x, y) r).2 := by
  have hE2 : E_elem n m * E_elem n m = ZCn.smul (n : Int) (E_elem n m) := by
    rw [ramanujan_mul_orth hn hm hm hmn hmn]; simp
  induction r with
  | zero =>
    unfold IsPellComp IsGenPellComp pellPowZCn
    rw [ZCn.one_mul, ZCn.zero_mul, ZCn.mul_zero]
    have : (1 : ZCn n) - 0 = 1 := by ext k; simp [ZCn.sub_coeff, ZCn.zero_coeff]
    rw [this]
  | succ k ih =>
    unfold IsPellComp IsGenPellComp at ih h ⊢
    simp only [pellPowZCn]
    rw [brahmagupta_ZCn]
    apply ZCn.smul_cancel (c := (n : Int)) (by omega)
    let A := (pellPowZCn D (x, y) k).1 * (pellPowZCn D (x, y) k).1 -
             D * ((pellPowZCn D (x, y) k).2 * (pellPowZCn D (x, y) k).2)
    let B := x * x - D * (y * y)
    have h1 : ZCn.smul (n : Int) ((A * B) * E_elem n m) = (A * E_elem n m) * (B * E_elem n m) := by
      have ha : (A * E_elem n m) * (B * E_elem n m) = (A * B) * (E_elem n m * E_elem n m) := by ac_rfl
      rw [ha, hE2, ZCn.smul_mul_right]
    change ZCn.smul (n : Int) ((A * B) * E_elem n m) = ZCn.smul (n : Int) (1 * E_elem n m)
    rw [h1, ih, h, ZCn.one_mul, hE2]

/-- Cancellation identity for Brahmagupta powers on a cyclotomic component `E_m^(n)`. -/
private theorem pellPow_diff_comp {n m : Nat} (hn : n ≥ 1) (hm : m ≥ 1) (hmn : m ∣ n)
    (D x y : ZCn n) (h : IsPellComp n m D x y) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    let p1 := pellPowZCn D (x, y) r1
    let p2 := pellPowZCn D (x, y) r2
    let pk := pellPowZCn D (x, y) (r2 - r1)
    (p2.1 * p1.1 - D * (p2.2 * p1.2)) * E_elem n m = pk.1 * E_elem n m ∧
    (p2.2 * p1.1 - p2.1 * p1.2) * E_elem n m = pk.2 * E_elem n m := by
  intro p1 p2 pk
  have hadd : p2 = pellMulZCn D p1 pk := by
    have heq : r2 = r1 + (r2 - r1) := by omega
    show pellPowZCn D (x, y) r2 = pellMulZCn D (pellPowZCn D (x, y) r1) (pellPowZCn D (x, y) (r2 - r1))
    conv => lhs; rw [heq]
    exact pellPowZCn_add D (x, y) r1 (r2 - r1)
  have hcomp1 : (p1.1 * p1.1 - D * (p1.2 * p1.2)) * E_elem n m = 1 * E_elem n m :=
    pellPowZCn_isPellComp hn hm hmn D x y h r1
  have hp2_1 : p2.1 = p1.1 * pk.1 + D * (p1.2 * pk.2) := congrArg Prod.fst hadd
  have hp2_2 : p2.2 = p1.1 * pk.2 + p1.2 * pk.1 := congrArg Prod.snd hadd
  constructor
  · have halg : p2.1 * p1.1 - D * (p2.2 * p1.2) = (p1.1 * p1.1 - D * (p1.2 * p1.2)) * pk.1 := by
      rw [hp2_1, hp2_2]
      rw [ZCn.right_distrib, ZCn.right_distrib, ZCn.left_distrib, ZCn.sub_mul]
      have t1 : p1.1 * pk.1 * p1.1 = p1.1 * p1.1 * pk.1 := by ac_rfl
      have t2 : D * (p1.2 * pk.2) * p1.1 = D * (p1.1 * pk.2 * p1.2) := by ac_rfl
      have t3 : D * (p1.2 * pk.1 * p1.2) = D * (p1.2 * p1.2) * pk.1 := by ac_rfl
      rw [t1, t2, t3]
      ext j; simp only [ZCn.add_coeff, ZCn.sub_coeff]; omega
    rw [halg]
    have ha : (p1.1 * p1.1 - D * (p1.2 * p1.2)) * pk.1 * E_elem n m =
        ((p1.1 * p1.1 - D * (p1.2 * p1.2)) * E_elem n m) * pk.1 := by ac_rfl
    rw [ha, hcomp1, ZCn.one_mul, ZCn.mul_comm]
  · have halg : p2.2 * p1.1 - p2.1 * p1.2 = (p1.1 * p1.1 - D * (p1.2 * p1.2)) * pk.2 := by
      rw [hp2_1, hp2_2]
      rw [ZCn.right_distrib, ZCn.right_distrib, ZCn.sub_mul]
      have t1 : p1.1 * pk.2 * p1.1 = p1.1 * p1.1 * pk.2 := by ac_rfl
      have t2 : p1.2 * pk.1 * p1.1 = p1.1 * pk.1 * p1.2 := by ac_rfl
      have t3 : D * (p1.2 * pk.2) * p1.2 = D * (p1.2 * p1.2) * pk.2 := by ac_rfl
      rw [t1, t2, t3]
      ext j; simp only [ZCn.add_coeff, ZCn.sub_coeff]; omega
    rw [halg]
    have ha : (p1.1 * p1.1 - D * (p1.2 * p1.2)) * pk.2 * E_elem n m =
        ((p1.1 * p1.1 - D * (p1.2 * p1.2)) * E_elem n m) * pk.2 := by ac_rfl
    rw [ha, hcomp1, ZCn.one_mul, ZCn.mul_comm]

/-- Theorem 5 (Finite-Index Congruence-Lifting Theorem for All `n >= 1`):
    Given ANY family of cyclotomic component Pell solutions `(fx m, fy m)` for `m | n`,
    there exists a positive exponent `k >= 1` such that their `k`-th Brahmagupta powers
    satisfy the mod-n Ramanujan integrality congruences and lift to an EXACT global
    solution `(X, Y)` of `X^2 - D Y^2 = 1` in `Z[C_n]`. -/
theorem exists_congruence_lift_pow {n : Nat} (hn : n ≥ 1) (D : ZCn n)
    (fx fy : Nat → ZCn n)
    (hcomp : ∀ m, m ≥ 1 → m ∣ n → IsPellComp n m D (fx m) (fy m)) :
    ∃ k : Nat, k ≥ 1 ∧
      let fxk := fun m => (pellPowZCn D (fx m, fy m) k).1
      let fyk := fun m => (pellPowZCn D (fx m, fy m) k).2
      ZCn.Dvd (n : Int) (ramanujanSum n fxk) ∧
      ZCn.Dvd (n : Int) (ramanujanSum n fyk) ∧
      IsPellZCn D (ZCn.divExact (n : Int) (ramanujanSum n fxk))
                  (ZCn.divExact (n : Int) (ramanujanSum n fyk)) := by
  -- Encode all `(fx_r m mod n, fy_r m mod n)` for `0 ≤ m ≤ n`, `0 ≤ j < n` into `Fin M`
  let L := 2 * n * (n + 1)
  let M := n ^ L
  have hM_pos : M > 0 := Nat.pow_pos (by omega)
  let digit : Nat → Nat → Nat := fun r idx =>
    let m := idx / (2 * n)
    let rem := idx % (2 * n)
    let j := rem % n
    let p := pellPowZCn D (fx m, fy m) r
    let v : Int := if rem < n then p.1.getCoeff j else p.2.getCoeff j
    (v % (n : Int)).toNat
  have hdigit_lt : ∀ r idx, digit r idx < n := by
    intro r idx
    simp only [digit]
    have hnonneg : 0 ≤ (if idx % (2 * n) < n
        then (pellPowZCn D (fx (idx / (2 * n)), fy (idx / (2 * n))) r).1.getCoeff (idx % (2 * n) % n)
        else (pellPowZCn D (fx (idx / (2 * n)), fy (idx / (2 * n))) r).2.getCoeff (idx % (2 * n) % n)) % (n : Int) :=
      Int.emod_nonneg _ (by omega)
    have hlt := Int.emod_lt_of_pos
      (if idx % (2 * n) < n
        then (pellPowZCn D (fx (idx / (2 * n)), fy (idx / (2 * n))) r).1.getCoeff (idx % (2 * n) % n)
        else (pellPowZCn D (fx (idx / (2 * n)), fy (idx / (2 * n))) r).2.getCoeff (idx % (2 * n) % n))
      (by omega : (n : Int) > 0)
    omega
  let enc : Fin (M + 1) → Fin M := fun r =>
    ⟨encodeVec n L (digit r.val), encodeVec_lt hn L (digit r.val) (fun i _ => hdigit_lt r.val i)⟩
  rcases pigeonhole_fin M enc with ⟨r1, r2, hr12, heq⟩
  have hdig_eq : ∀ idx, idx < L → digit r1.val idx = digit r2.val idx :=
    encodeVec_inj hn L (digit r1.val) (digit r2.val)
      (fun i _ => hdigit_lt r1.val i) (fun i _ => hdigit_lt r2.val i)
      (congrArg Fin.val heq)
  -- Deduce componentwise congruence mod n between r2 and r1 for every m <= n
  have hcong : ∀ m, m ≤ n →
      ZCn.Cong (n : Int) (pellPowZCn D (fx m, fy m) r2.val).1 (pellPowZCn D (fx m, fy m) r1.val).1 ∧
      ZCn.Cong (n : Int) (pellPowZCn D (fx m, fy m) r2.val).2 (pellPowZCn D (fx m, fy m) r1.val).2 := by
    intro m hm
    have hmod_dvd : ∀ (a b : Int), (a % (n : Int)).toNat = (b % (n : Int)).toNat → (n : Int) ∣ (b - a) := by
      intro a b htonat
      have ha_nn : 0 ≤ a % (n : Int) := Int.emod_nonneg a (by omega)
      have hb_nn : 0 ≤ b % (n : Int) := Int.emod_nonneg b (by omega)
      have hmeq : a % (n : Int) = b % (n : Int) := by
        have h1 : ((a % (n : Int)).toNat : Int) = a % (n : Int) := Int.toNat_of_nonneg ha_nn
        have h2 : ((b % (n : Int)).toNat : Int) = b % (n : Int) := Int.toNat_of_nonneg hb_nn
        omega
      have hda : a % (n : Int) = a - (n : Int) * (a / (n : Int)) := Int.emod_def a (n : Int)
      have hdb : b % (n : Int) = b - (n : Int) * (b / (n : Int)) := Int.emod_def b (n : Int)
      refine ⟨b / (n : Int) - a / (n : Int), ?_⟩
      rw [Int.mul_sub]
      omega
    constructor
    · intro j
      let idx := m * (2 * n) + j.val
      have hidx_lt : idx < L := by
        have : m * (2 * n) + 2 * n ≤ (n + 1) * (2 * n) := by
          have : m + 1 ≤ n + 1 := by omega
          have := Nat.mul_le_mul_right (2 * n) this
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        have hL_eq : L = (n + 1) * (2 * n) := Nat.mul_comm _ _
        have hjlt : j.val < n := j.isLt
        omega
      have hd := hdig_eq idx hidx_lt
      have hdiv_idx : idx / (2 * n) = m := by
        have hjlt : j.val < 2 * n := by omega
        simp only [idx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hjlt, Nat.zero_add]
      have hrem_idx : idx % (2 * n) = j.val := by
        have hjlt : j.val < 2 * n := by omega
        simp only [idx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjlt]
      simp only [digit, hdiv_idx, hrem_idx, j.isLt, ite_true, Nat.mod_eq_of_lt j.isLt,
                 ZCn.getCoeff_lt _ j.isLt] at hd
      exact hmod_dvd _ _ hd
    · intro j
      let idx := m * (2 * n) + (n + j.val)
      have hidx_lt : idx < L := by
        have : m * (2 * n) + 2 * n ≤ (n + 1) * (2 * n) := by
          have : m + 1 ≤ n + 1 := by omega
          have := Nat.mul_le_mul_right (2 * n) this
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        have hL_eq : L = (n + 1) * (2 * n) := Nat.mul_comm _ _
        have hjlt : j.val < n := j.isLt
        omega
      have hd := hdig_eq idx hidx_lt
      have hdiv_idx : idx / (2 * n) = m := by
        have hjlt : n + j.val < 2 * n := by omega
        simp only [idx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hjlt, Nat.zero_add]
      have hrem_idx : idx % (2 * n) = n + j.val := by
        have hjlt : n + j.val < 2 * n := by omega
        simp only [idx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjlt]
      have hnotlt : ¬(n + j.val < n) := by omega
      have hmodj : (n + j.val) % n = j.val := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      simp only [digit, hdiv_idx, hrem_idx, hnotlt, ite_false, hmodj,
                 ZCn.getCoeff_lt _ j.isLt] at hd
      exact hmod_dvd _ _ hd
  -- Set k = r2 - r1 >= 1
  let k := r2.val - r1.val
  have hk_pos : k ≥ 1 := by omega
  let fxk := fun m => (pellPowZCn D (fx m, fy m) k).1
  let fyk := fun m => (pellPowZCn D (fx m, fy m) k).2
  have hcong_x : ZCn.Cong (n : Int) (ramanujanSum n fxk) (ZCn.smul (n : Int) (1 : ZCn n)) := by
    rw [← ramanujan_sum_all hn]
    unfold ramanujanSum
    apply ZCn.Cong_zcnSum
    intro m _
    by_cases hm : m ≥ 1 ∧ m ∣ n
    · simp only [hm, and_self, ite_true]
      have hmle : m ≤ n := Nat.le_of_dvd (by omega) hm.2
      rcases hcong m hmle with ⟨hcx, hcy⟩
      have hdiff := pellPow_diff_comp hn hm.1 hm.2 D (fx m) (fy m) (hcomp m hm.1 hm.2) (Nat.le_of_lt hr12)
      have hcomp1 := pellPowZCn_isPellComp hn hm.1 hm.2 D (fx m) (fy m) (hcomp m hm.1 hm.2) r1.val
      unfold IsPellComp IsGenPellComp at hcomp1
      rw [ZCn.one_mul] at hcomp1
      change ZCn.Cong (n : Int) ((pellPowZCn D (fx m, fy m) (r2.val - r1.val)).1 * E_elem n m) (E_elem n m)
      rw [← hdiff.1]
      conv => arg 3; rw [← hcomp1]
      apply ZCn.Cong_mul_right
      apply ZCn.Cong_sub
      · exact ZCn.Cong_mul_right _ hcx
      · exact ZCn.Cong_mul (ZCn.Cong_refl _ D) (ZCn.Cong_mul_right _ hcy)
    · simp [hm, ZCn.Cong_refl]
  have hcong_y : ZCn.Cong (n : Int) (ramanujanSum n fyk) (0 : ZCn n) := by
    have hzero : (0 : ZCn n) = zcnSum n (n + 1) (fun _ => 0) := by
      ext j; simp [zcnSum_coeff, natSum_const_zero, ZCn.zero_coeff]
    rw [hzero]
    unfold ramanujanSum
    apply ZCn.Cong_zcnSum
    intro m _
    by_cases hm : m ≥ 1 ∧ m ∣ n
    · simp only [hm, and_self, ite_true]
      have hmle : m ≤ n := Nat.le_of_dvd (by omega) hm.2
      rcases hcong m hmle with ⟨hcx, hcy⟩
      have hdiff := pellPow_diff_comp hn hm.1 hm.2 D (fx m) (fy m) (hcomp m hm.1 hm.2) (Nat.le_of_lt hr12)
      change ZCn.Cong (n : Int) ((pellPowZCn D (fx m, fy m) (r2.val - r1.val)).2 * E_elem n m) 0
      rw [← hdiff.2]
      have hself0 : ((pellPowZCn D (fx m, fy m) r1.val).2 * (pellPowZCn D (fx m, fy m) r1.val).1 -
          (pellPowZCn D (fx m, fy m) r1.val).1 * (pellPowZCn D (fx m, fy m) r1.val).2) * E_elem n m = 0 := by
        rw [ZCn.mul_comm (pellPowZCn D (fx m, fy m) r1.val).1 (pellPowZCn D (fx m, fy m) r1.val).2]
        have : ∀ a : ZCn n, a - a = 0 := fun a => by ext j; simp [ZCn.sub_coeff, ZCn.zero_coeff]
        rw [this, ZCn.zero_mul]
      rw [← hself0]
      apply ZCn.Cong_mul_right
      apply ZCn.Cong_sub
      · exact ZCn.Cong_mul_right _ hcy
      · exact ZCn.Cong_mul_right _ hcx
    · simp [hm, ZCn.Cong_refl]
  have hdx : ZCn.Dvd (n : Int) (ramanujanSum n fxk) := by
    intro j
    have hj := hcong_x j
    simp only [ZCn.sub_coeff, ZCn.smul_coeff] at hj
    have hadd := Int.dvd_add hj (Int.dvd_mul_right (n : Int) ((1 : ZCn n).coeff j))
    have : (ramanujanSum n fxk).coeff j - (n : Int) * (1 : ZCn n).coeff j +
        (n : Int) * (1 : ZCn n).coeff j = (ramanujanSum n fxk).coeff j := by omega
    rw [this] at hadd
    exact hadd
  have hdy : ZCn.Dvd (n : Int) (ramanujanSum n fyk) := by
    intro j
    have hj := hcong_y j
    simp only [ZCn.sub_coeff, ZCn.zero_coeff, Int.sub_zero] at hj
    exact hj
  have hpell : IsPellZCn D (ZCn.divExact (n : Int) (ramanujanSum n fxk))
                           (ZCn.divExact (n : Int) (ramanujanSum n fyk)) := by
    exact genPell_ZCn_reconstruct hn D 1 fxk fyk
      (fun m hm hmn => pellPowZCn_isPellComp hn hm hmn D (fx m) (fy m) (hcomp m hm hmn) k)
      hdx hdy
  exact ⟨k, hk_pos, hdx, hdy, hpell⟩

/-! ## Section 8: Explicit `n = 1, 2` Resolutions, Classical Obstructions, and Examples -/

/-- Exact complete resolution of Pell's equation in `Z_1(I)`:
    equivalent to 2 independent classical Pell equations over `Z`. -/
theorem genPell_ZN1_iff (D C X Y : ZNInt 1) :
    IsGenPellZN D C X Y ↔
      IsGenPellInt D.a0 C.a0 X.a0 Y.a0 ∧
      IsGenPellInt (D.a0 + D.indet ⟨0, Nat.zero_lt_one⟩)
                   (C.a0 + C.indet ⟨0, Nat.zero_lt_one⟩)
                   (X.a0 + X.indet ⟨0, Nat.zero_lt_one⟩)
                   (Y.a0 + Y.indet ⟨0, Nat.zero_lt_one⟩) := by
  rw [genPell_ZN_iff]
  apply and_congr Iff.rfl
  unfold IsGenPellZCn IsGenPellInt
  constructor
  · intro h
    have h0 := congrArg (fun z : ZCn 1 => z.coeff ⟨0, Nat.zero_lt_one⟩) h
    simp only [ZCn.sub_coeff, ZCn.mul_coeff, natSum_succ, natSum_zero, Int.zero_add,
               ZCn.getCoeff_lt _ Nat.zero_lt_one, ZNInt.Phi] at h0
    exact h0
  · intro h
    ext k
    have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hk
    simp only [ZCn.sub_coeff, ZCn.mul_coeff, natSum_succ, natSum_zero, Int.zero_add,
               ZCn.getCoeff_lt _ Nat.zero_lt_one, ZNInt.Phi]
    exact h

/-- Exact complete resolution of Pell's equation in `Z_2(I)`:
    equivalent to 3 classical Pell equations over `Z` plus parity congruences mod 2. -/
theorem genPell_ZN2_iff (D C X Y : ZNInt 2) :
    let d1 := D.a0 + D.indet ⟨0, by decide⟩ + D.indet ⟨1, by decide⟩
    let d2 := D.a0 + D.indet ⟨0, by decide⟩ - D.indet ⟨1, by decide⟩
    let c1 := C.a0 + C.indet ⟨0, by decide⟩ + C.indet ⟨1, by decide⟩
    let c2 := C.a0 + C.indet ⟨0, by decide⟩ - C.indet ⟨1, by decide⟩
    let x1 := X.a0 + X.indet ⟨0, by decide⟩ + X.indet ⟨1, by decide⟩
    let x2 := X.a0 + X.indet ⟨0, by decide⟩ - X.indet ⟨1, by decide⟩
    let y1 := Y.a0 + Y.indet ⟨0, by decide⟩ + Y.indet ⟨1, by decide⟩
    let y2 := Y.a0 + Y.indet ⟨0, by decide⟩ - Y.indet ⟨1, by decide⟩
    IsGenPellZN D C X Y ↔
      IsGenPellInt D.a0 C.a0 X.a0 Y.a0 ∧
      IsGenPellInt d1 c1 x1 y1 ∧
      IsGenPellInt d2 c2 x2 y2 := by
  intro d1 d2 c1 c2 x1 x2 y1 y2
  rw [genPell_ZN_iff]
  apply and_congr Iff.rfl
  unfold IsGenPellZCn IsGenPellInt
  let D0 := (ZNInt.Phi D).2.coeff ⟨0, by decide⟩
  let D1 := (ZNInt.Phi D).2.coeff ⟨1, by decide⟩
  let C0 := (ZNInt.Phi C).2.coeff ⟨0, by decide⟩
  let C1 := (ZNInt.Phi C).2.coeff ⟨1, by decide⟩
  let X0 := (ZNInt.Phi X).2.coeff ⟨0, by decide⟩
  let X1 := (ZNInt.Phi X).2.coeff ⟨1, by decide⟩
  let Y0 := (ZNInt.Phi Y).2.coeff ⟨0, by decide⟩
  let Y1 := (ZNInt.Phi Y).2.coeff ⟨1, by decide⟩
  have hmul_c0 : ∀ (A B : ZCn 2),
      (A * B).coeff ⟨0, by decide⟩ =
      A.coeff ⟨0, by decide⟩ * B.coeff ⟨0, by decide⟩ +
      A.coeff ⟨1, by decide⟩ * B.coeff ⟨1, by decide⟩ := by
    intro A B
    simp [ZCn.mul_coeff, natSum_succ, natSum_zero, ZCn.getCoeff]
  have hmul_c1 : ∀ (A B : ZCn 2),
      (A * B).coeff ⟨1, by decide⟩ =
      A.coeff ⟨0, by decide⟩ * B.coeff ⟨1, by decide⟩ +
      A.coeff ⟨1, by decide⟩ * B.coeff ⟨0, by decide⟩ := by
    intro A B
    simp [ZCn.mul_coeff, natSum_succ, natSum_zero, ZCn.getCoeff]
  have hE0 : ((ZNInt.Phi X).2 * (ZNInt.Phi X).2 - (ZNInt.Phi D).2 * ((ZNInt.Phi Y).2 * (ZNInt.Phi Y).2)).coeff ⟨0, by decide⟩ =
      (X0 * X0 + X1 * X1) - (D0 * (Y0 * Y0 + Y1 * Y1) + D1 * (Y0 * Y1 + Y1 * Y0)) := by
    simp only [ZCn.sub_coeff, hmul_c0, hmul_c1]; rfl
  have hE1 : ((ZNInt.Phi X).2 * (ZNInt.Phi X).2 - (ZNInt.Phi D).2 * ((ZNInt.Phi Y).2 * (ZNInt.Phi Y).2)).coeff ⟨1, by decide⟩ =
      (X0 * X1 + X1 * X0) - (D0 * (Y0 * Y1 + Y1 * Y0) + D1 * (Y0 * Y0 + Y1 * Y1)) := by
    simp only [ZCn.sub_coeff, hmul_c0, hmul_c1]; rfl
  have hplus : (X0 + X1) * (X0 + X1) - (D0 + D1) * ((Y0 + Y1) * (Y0 + Y1)) =
      ((X0 * X0 + X1 * X1) - (D0 * (Y0 * Y0 + Y1 * Y1) + D1 * (Y0 * Y1 + Y1 * Y0))) +
      ((X0 * X1 + X1 * X0) - (D0 * (Y0 * Y1 + Y1 * Y0) + D1 * (Y0 * Y0 + Y1 * Y1))) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have hminus : (X0 - X1) * (X0 - X1) - (D0 - D1) * ((Y0 - Y1) * (Y0 - Y1)) =
      ((X0 * X0 + X1 * X1) - (D0 * (Y0 * Y0 + Y1 * Y1) + D1 * (Y0 * Y1 + Y1 * Y0))) -
      ((X0 * X1 + X1 * X0) - (D0 * (Y0 * Y1 + Y1 * Y0) + D1 * (Y0 * Y0 + Y1 * Y1))) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]; omega
  have hd1_eq : d1 = D0 + D1 := rfl
  have hd2_eq : d2 = D0 - D1 := rfl
  have hc1_eq : c1 = C0 + C1 := rfl
  have hc2_eq : c2 = C0 - C1 := rfl
  have hx1_eq : x1 = X0 + X1 := rfl
  have hx2_eq : x2 = X0 - X1 := rfl
  have hy1_eq : y1 = Y0 + Y1 := rfl
  have hy2_eq : y2 = Y0 - Y1 := rfl
  rw [hd1_eq, hd2_eq, hc1_eq, hc2_eq, hx1_eq, hx2_eq, hy1_eq, hy2_eq, hplus, hminus]
  constructor
  · intro h
    have h0 := congrArg (fun z : ZCn 2 => z.coeff ⟨0, by decide⟩) h
    have h1 := congrArg (fun z : ZCn 2 => z.coeff ⟨1, by decide⟩) h
    rw [hE0] at h0; rw [hE1] at h1
    exact ⟨by omega, by omega⟩
  · rintro ⟨hp, hm⟩
    ext k
    match k with
    | ⟨0, _⟩ => rw [hE0]; omega
    | ⟨1, _⟩ => rw [hE1]; omega

/-- Classical obstruction 1: if `d = s^2` with `s != 0`, the only solutions to `x^2 - d y^2 = 1`
    in `Z` are `(+-1, 0)`. -/
theorem pellInt_of_square {s x y : Int} (hs : s ≠ 0) (h : IsPellInt (s * s) x y) :
    y = 0 ∧ (x = 1 ∨ x = -1) := by
  unfold IsPellInt IsGenPellInt at h
  have hfac : (x - s * y) * (x + s * y) = 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have h1 : x * (s * y) = s * y * x := by ac_rfl
    have h2 : s * y * (s * y) = s * s * (y * y) := by ac_rfl
    rw [h1, h2]; omega
  have hcases : (x - s * y = 1 ∧ x + s * y = 1) ∨ (x - s * y = -1 ∧ x + s * y = -1) := by
    have h1 : (x - s * y) ∣ 1 := ⟨x + s * y, hfac.symm⟩
    have h2 : x - s * y = 1 ∨ x - s * y = -1 := by
      have habs : (x - s * y).natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr h1
      have hna : (x - s * y).natAbs = 1 := Nat.eq_one_of_dvd_one habs
      omega
    rcases h2 with hpos | hneg
    · left; rw [hpos, Int.one_mul] at hfac; exact ⟨hpos, hfac⟩
    · right; rw [hneg] at hfac; exact ⟨hneg, by omega⟩
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hsy : s * y = 0 := by omega
    have hy : y = 0 := (Int.mul_eq_zero.mp hsy).resolve_left hs
    exact ⟨hy, Or.inl (by omega)⟩
  · have hsy : s * y = 0 := by omega
    have hy : y = 0 := (Int.mul_eq_zero.mp hsy).resolve_left hs
    exact ⟨hy, Or.inr (by omega)⟩

/-- Classical obstruction 2: if `d <= -2`, the only solutions to `x^2 - d y^2 = 1`
    in `Z` are `(+-1, 0)`. -/
theorem pellInt_of_neg_le_neg_two {d x y : Int} (hd : d ≤ -2) (h : IsPellInt d x y) :
    y = 0 ∧ (x = 1 ∨ x = -1) := by
  unfold IsPellInt IsGenPellInt at h
  have hx2 : 0 ≤ x * x := by
    have hsq : x * x = (x.natAbs * x.natAbs : Nat) := by rw [← Int.natAbs_mul_self]
    omega
  have hy0 : y = 0 := by
    by_cases hne : y = 0
    · exact hne
    · exfalso
      have hy1 : 1 ≤ y * y := by
        have hsq : y * y = (y.natAbs * y.natAbs : Nat) := by rw [← Int.natAbs_mul_self]
        have : y.natAbs ≥ 1 := by omega
        have : y.natAbs * y.natAbs ≥ 1 := Nat.mul_pos (by omega) (by omega)
        omega
      have hdy : -d * (y * y) ≥ 2 := by
        have hnd : -d ≥ 2 := by omega
        have := Int.mul_le_mul hnd hy1 (by omega) (by omega)
        omega
      have : d * (y * y) ≤ -2 := by
        have : -d * (y * y) = -(d * (y * y)) := Int.neg_mul d (y * y)
        omega
      omega
  subst hy0
  simp only [Int.mul_zero, Int.sub_zero] at h
  have hx : x = 1 ∨ x = -1 := by
    have hna : x.natAbs * x.natAbs = 1 := by
      have hsq : x * x = (x.natAbs * x.natAbs : Nat) := by rw [← Int.natAbs_mul_self]
      omega
    have h1 : x.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hna
    omega
  exact ⟨rfl, hx⟩

/-- Classical degeneracy: `x^2 - 0 * y^2 = 1` iff `x = +-1` (for arbitrary `y ∈ Z`). -/
theorem pellInt_of_zero (x y : Int) : IsPellInt 0 x y ↔ (x = 1 ∨ x = -1) := by
  unfold IsPellInt IsGenPellInt
  simp only [Int.zero_mul, Int.sub_zero]
  constructor
  · intro h
    have hna : x.natAbs * x.natAbs = 1 := by
      have hsq : x * x = (x.natAbs * x.natAbs : Nat) := by rw [← Int.natAbs_mul_self]
      omega
    have h1 : x.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hna
    omega
  · rintro (rfl | rfl) <;> rfl

/-- Strict monotonicity of Brahmagupta powers for `d > 0`, `x > 1`, `y > 0`,
    proving infinitude of distinct solutions in `Z` and hence in `Z_n(I)` for all `n >= 1`. -/
theorem pellPowInt_pos_and_strict {d x y : Int} (hd : d > 0) (hx : x > 1) (hy : y > 0) :
    ∀ k : Nat, (pellPowInt d (x, y) k).1 ≥ 1 ∧ (pellPowInt d (x, y) k).2 ≥ 0 ∧
      (pellPowInt d (x, y) k).1 < (pellPowInt d (x, y) (k + 1)).1
  | 0 => by
    simp only [pellPowInt, pellMulInt, Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
    omega
  | k + 1 => by
    have ih := pellPowInt_pos_and_strict hd hx hy k
    let a := (pellPowInt d (x, y) k).1
    let b := (pellPowInt d (x, y) k).2
    let a1 := (pellPowInt d (x, y) (k + 1)).1
    let b1 := (pellPowInt d (x, y) (k + 1)).2
    have ha1 : a1 ≥ 1 := by omega
    have hb1 : b1 ≥ 0 := by
      change a * y + b * x ≥ 0
      have h1 : a * y ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have h2 : b * x ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega
    have hlt : a1 < (pellPowInt d (x, y) (k + 2)).1 := by
      change a1 < a1 * x + d * b1 * y
      have h1 : a1 * x ≥ a1 * 2 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : d * b1 * y ≥ 0 := Int.mul_nonneg (Int.mul_nonneg (by omega) hb1) (by omega)
      omega
    exact ⟨ha1, hb1, hlt⟩

/-- Concrete verified nontrivial solution for `n = 3`, `D = 2`,
    constructed via Theorem 5 (Congruence Lifting at `k = 4`):
    `X = 3 + 192 I_1 + 192 I_2 + 190 I_3`, `Y = 2 + 136 I_1 + 136 I_2 + 134 I_3`. -/
def exampleN3_D : ZNInt 3 := ⟨2, fun _ => 0⟩
def exampleN3_X : ZNInt 3 := ⟨3, fun k => if k.val = 0 then 190 else 192⟩
def exampleN3_Y : ZNInt 3 := ⟨2, fun k => if k.val = 0 then 134 else 136⟩

theorem exampleN3_valid : IsPellZN exampleN3_D exampleN3_X exampleN3_Y := by
  unfold IsPellZN
  rw [genPell_ZN_iff, ZNInt.Phi_one]
  constructor
  · rfl
  · ext k
    match k with
    | ⟨0, _⟩ => simp [exampleN3_D, exampleN3_X, exampleN3_Y, ZNInt.Phi, ZCn.sub_coeff, ZCn.mul_coeff, natSum, ZCn.getCoeff, ZCn.one_coeff]
    | ⟨1, _⟩ => simp [exampleN3_D, exampleN3_X, exampleN3_Y, ZNInt.Phi, ZCn.sub_coeff, ZCn.mul_coeff, natSum, ZCn.getCoeff, ZCn.one_coeff]
    | ⟨2, _⟩ => simp [exampleN3_D, exampleN3_X, exampleN3_Y, ZNInt.Phi, ZCn.sub_coeff, ZCn.mul_coeff, natSum, ZCn.getCoeff, ZCn.one_coeff]

/-- Concrete verified nontrivial solution for `n = 2`, non-scalar `D = 2 + I_1 + I_2`
    (splitting to `(d0, d1, d2) = (2, 4, 2)`). -/
def exampleN2_D : ZNInt 2 := ⟨2, fun _ => 1⟩
def exampleN2_X : ZNInt 2 := ⟨3, fun _ => -1⟩
def exampleN2_Y : ZNInt 2 := ⟨2, fun _ => -1⟩

theorem exampleN2_valid : IsPellZN exampleN2_D exampleN2_X exampleN2_Y := by
  unfold IsPellZN
  exact (genPell_ZN2_iff exampleN2_D 1 exampleN2_X exampleN2_Y).mpr ⟨rfl, rfl, rfl⟩

end PellNCyclicNeutrosophic

#print axioms PellNCyclicNeutrosophic.genPell_ZN_iff
#print axioms PellNCyclicNeutrosophic.ramanujan_sum_all
#print axioms PellNCyclicNeutrosophic.ramanujan_mul_orth
#print axioms PellNCyclicNeutrosophic.genPell_ZCn_iff_components
#print axioms PellNCyclicNeutrosophic.ramanujan_lift_iff
#print axioms PellNCyclicNeutrosophic.genPell_ZCn_reconstruct
#print axioms PellNCyclicNeutrosophic.exists_congruence_lift_pow
#print axioms PellNCyclicNeutrosophic.genPell_ZN1_iff
#print axioms PellNCyclicNeutrosophic.genPell_ZN2_iff
#print axioms PellNCyclicNeutrosophic.pellInt_of_square
#print axioms PellNCyclicNeutrosophic.pellInt_of_neg_le_neg_two
#print axioms PellNCyclicNeutrosophic.pellPowInt_pos_and_strict
#print axioms PellNCyclicNeutrosophic.exampleN3_valid
#print axioms PellNCyclicNeutrosophic.exampleN2_valid
