/-!
# Affirmative Resolution of Problem 9 of Perälä–Taskinen–Virtanen (2011)

This file provides a completely self-contained, `Init`-only Lean 4 formalization
resolving **Problem 9** from:

  A. Perälä, J. Taskinen, and J. A. Virtanen (2011),
  "New results and open problems on Toeplitz operators in Bergman spaces",
  New York J. Math. 17a, pp. 147–164.

**Problem 9.** If `a ∈ W_ν^{-m,∞}` is of the form
  `a = ∑_{|α| ≤ m} (-1)^{|α|} D^α b_α`
with `b_α ν^{-|α|} ∈ C(cl(𝔻))`, does it follow that `ã ∈ C(cl(𝔻))`?

We prove the answer is **YES** for every order `m ∈ ℕ` and every family of continuous
functions `c_α = b_α ν^{-|α|} ∈ C(cl(𝔻))`, and establish the exact boundary formula:
  `lim_{z → z₀} ã(z) = ∑_{|α| ≤ m} |α|! · (2 Re z₀)^{α₁} · (2 Im z₀)^{α₂} · c_α(z₀)`
for all `z₀ ∈ ∂𝔻 = 𝕋`.

Zero external imports, zero custom axioms, complete kernel-checked proof.
-/

namespace ToeplitzBergmanProblem9

/-! ## Section 1: Complete Ordered Field `Real` via Cauchy Sequences of `Rat` -/

def ratAbs (q : Rat) : Rat := if q < 0 then -q else q

theorem ratAbs_nonneg (q : Rat) : 0 ≤ ratAbs q := by
  unfold ratAbs; split <;> grind

theorem ratAbs_eq_zero {q : Rat} : ratAbs q = 0 ↔ q = 0 := by
  unfold ratAbs; split <;> grind

theorem ratAbs_neg (q : Rat) : ratAbs (-q) = ratAbs q := by
  unfold ratAbs; split <;> split <;> grind

theorem ratAbs_sub_comm (a b : Rat) : ratAbs (a - b) = ratAbs (b - a) := by
  have : a - b = -(b - a) := by grind
  rw [this, ratAbs_neg]

theorem ratAbs_le_iff {q r : Rat} : ratAbs q ≤ r ↔ -r ≤ q ∧ q ≤ r := by
  unfold ratAbs; split <;> grind

theorem ratAbs_lt_iff {q r : Rat} : ratAbs q < r ↔ -r < q ∧ q < r := by
  unfold ratAbs; split <;> grind

theorem ratAbs_add_le (a b : Rat) : ratAbs (a + b) ≤ ratAbs a + ratAbs b := by
  unfold ratAbs; split <;> split <;> split <;> grind

theorem ratAbs_sub_le (a b c : Rat) : ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  have : a - c = (a - b) + (b - c) := by grind
  rw [this]; exact ratAbs_add_le (a - b) (b - c)

theorem ratAbs_mul (a b : Rat) : ratAbs (a * b) = ratAbs a * ratAbs b := by
  unfold ratAbs
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hpos : ¬ (a * b < 0) := by
      have h1 : 0 < -a := by grind
      have h2 : 0 < -b := by grind
      have h3 : 0 < (-a) * (-b) := Rat.mul_pos h1 h2
      have h4 : (-a) * (-b) = a * b := by grind
      grind
    simp [ha, hb, hpos]; grind
  · by_cases hb0 : b = 0
    · subst hb0; simp [ha]
    · have hbpos : 0 < b := by grind
      have hneg : a * b < 0 := by
        have h1 : 0 < (-a) * b := Rat.mul_pos (by grind) hbpos
        have h2 : (-a) * b = -(a * b) := by grind
        grind
      simp [ha, hb, hneg]; grind
  · by_cases ha0 : a = 0
    · subst ha0; simp [hb]
    · have hapos : 0 < a := by grind
      have hneg : a * b < 0 := by
        have h1 : 0 < a * (-b) := Rat.mul_pos hapos (by grind)
        have h2 : a * (-b) = -(a * b) := by grind
        grind
      simp [ha, hb, hneg]; grind
  · have hnonneg : ¬ (a * b < 0) := by
      have ha' : 0 ≤ a := by grind
      have hb' : 0 ≤ b := by grind
      have h1 : 0 ≤ a * b := Rat.mul_nonneg ha' hb'
      grind
    simp [ha, hb, hnonneg]

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_half_pos {ε : Rat} (h : 0 < ε) : 0 < ε / 2 := rat_div_pos h (by decide)

theorem rat_inv_pos_of_pos {q : Rat} (h : 0 < q) : 0 < q⁻¹ := Rat.inv_pos.mpr h

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  have : c * (b - a) = c * b - c * a := by grind
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h1 := rat_mul_le_mul_of_nonneg_left h hc
  grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have : 0 < c * (b - a) := Rat.mul_pos hc (by grind)
  have : c * (b - a) = c * b - c * a := by grind
  grind

theorem rat_mul_lt_mul_of_pos_right {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 := rat_mul_lt_mul_of_pos_left h hc
  grind

theorem rat_div_lt_iff {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := rat_mul_lt_mul_of_pos_right h hc
    have h2 : a / c * c = a := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
    rw [h2] at h1; exact h1
  · intro h
    have h1 := rat_mul_lt_mul_of_pos_right h (rat_inv_pos_of_pos hc)
    have h2 : b * c * c⁻¹ = b := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rw [h2, ← Rat.div_def] at h1; exact h1

theorem rat_lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := rat_mul_lt_mul_of_pos_right h hc
    have h2 : b / c * c = b := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
    rw [h2] at h1; exact h1
  · intro h
    have h1 := rat_mul_lt_mul_of_pos_right h (rat_inv_pos_of_pos hc)
    have h2 : a * c * c⁻¹ = a := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rw [h2, ← Rat.div_def] at h1; exact h1

/-- A Cauchy sequence of rational numbers. -/
structure RCauchy where
  seq : Nat → Rat
  isCauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → ratAbs (seq m - seq n) < ε

def RCauchy.equiv (a b : RCauchy) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ratAbs (a.seq n - b.seq n) < ε

theorem ratAbs_zero : ratAbs 0 = 0 := by decide

theorem rat_div_two_mul_cancel {ε B : Rat} (hB : B ≠ 0) : (ε / (2 * B)) * B = ε / 2 := by
  have h1 : (ε / (2 * B)) * (2 * B) = ε := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by
      intro h; have := congrArg (fun x => x * B⁻¹) h
      simp only [Rat.mul_assoc, Rat.mul_inv_cancel _ hB, Rat.mul_one, Rat.zero_mul] at this
      exact absurd this (by decide)), Rat.mul_one]
  have h2 : ((ε / (2 * B)) * B) * 2 = (ε / 2) * 2 := by
    calc ((ε / (2 * B)) * B) * 2 = (ε / (2 * B)) * (2 * B) := by grind
      _ = ε := h1
      _ = (ε / 2) * 2 := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
  have h3 := congrArg (fun x => x * (2 : Rat)⁻¹) h2
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have hl : (ε / (2 * B) * B * 2) * (2 : Rat)⁻¹ = ε / (2 * B) * B := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) h2ne, Rat.mul_one]
  have hr : (ε / 2 * 2) * (2 : Rat)⁻¹ = ε / 2 := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) h2ne, Rat.mul_one]
  rw [hl, hr] at h3
  exact h3

theorem rat_mul_div_two_cancel {ε B : Rat} (hB : B ≠ 0) : B * (ε / (2 * B)) = ε / 2 := by
  rw [Rat.mul_comm]; exact rat_div_two_mul_cancel hB

theorem RCauchy.equiv_refl (a : RCauchy) : a.equiv a := by
  intro ε hε; exact ⟨0, fun n _ => by rw [Rat.sub_self, ratAbs_zero]; exact hε⟩

theorem RCauchy.equiv_symm {a b : RCauchy} (h : a.equiv b) : b.equiv a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [ratAbs_sub_comm]; exact hN n hn⟩

theorem RCauchy.equiv_trans {a b c : RCauchy} (hab : a.equiv b) (hbc : b.equiv c) : a.equiv c := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hab (ε / 2) (rat_half_pos hε)
  obtain ⟨N2, h2⟩ := hbc (ε / 2) (rat_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hle := ratAbs_sub_le (a.seq n) (b.seq n) (c.seq n)
  have e1 := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

instance rcauchySetoid : Setoid RCauchy where
  r := RCauchy.equiv
  iseqv := ⟨RCauchy.equiv_refl, RCauchy.equiv_symm, RCauchy.equiv_trans⟩

/-- The real numbers, constructed as the quotient of rational Cauchy sequences. -/
def Real : Type := Quotient rcauchySetoid

/-- Every Cauchy sequence is bounded. -/
theorem RCauchy.bounded (a : RCauchy) : ∃ B : Rat, 0 < B ∧ ∀ n, ratAbs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 (by decide)
  have hfin : ∀ k, ∃ M : Rat, 0 ≤ M ∧ ∀ n, n ≤ k → ratAbs (a.seq n) ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨ratAbs (a.seq 0), ratAbs_nonneg _, fun n hn => by
        have : n = 0 := Nat.le_zero.mp hn; subst this; exact Rat.le_refl⟩
    | succ k ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      refine ⟨if M ≤ ratAbs (a.seq (k + 1)) then ratAbs (a.seq (k + 1)) else M, ?_, ?_⟩
      · split
        · exact ratAbs_nonneg _
        · exact hM0
      · intro n hn
        by_cases hnk : n ≤ k
        · have := hM n hnk; split <;> grind
        · have : n = k + 1 := by omega
          subst this; split <;> grind
  obtain ⟨M, hM0, hM⟩ := hfin N
  refine ⟨M + 1, by grind, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := hM n hn; grind
  · have hNn : N ≤ n := by omega
    have hdiff := hN n N hNn (Nat.le_refl N)
    have hNle := hM N (Nat.le_refl N)
    have htri : ratAbs (a.seq n) ≤ ratAbs (a.seq n - a.seq N) + ratAbs (a.seq N) := by
      have h := ratAbs_add_le (a.seq n - a.seq N) (a.seq N)
      have heq : (a.seq n - a.seq N) + a.seq N = a.seq n := by grind
      rw [heq] at h; exact h
    grind

def RCauchy.const (q : Rat) : RCauchy where
  seq := fun _ => q
  isCauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Rat.sub_self, ratAbs_zero]; exact hε⟩

def RCauchy.add (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n + b.seq n
  isCauchy := by
    intro ε hε
    obtain ⟨N1, h1⟩ := a.isCauchy (ε / 2) (rat_half_pos hε)
    obtain ⟨N2, h2⟩ := b.isCauchy (ε / 2) (rat_half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1' := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := ratAbs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    grind

def RCauchy.neg (a : RCauchy) : RCauchy where
  seq := fun n => -(a.seq n)
  isCauchy := by
    intro ε hε
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [this, ratAbs_neg]; exact hN m n hm hn

def RCauchy.mul (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n * b.seq n
  isCauchy := by
    intro ε hε
    obtain ⟨Ba, hBa0, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb0, hBb⟩ := b.bounded
    obtain ⟨N1, h1⟩ := a.isCauchy (ε / (2 * Bb)) (rat_div_pos hε (by grind))
    obtain ⟨N2, h2⟩ := b.isCauchy (ε / (2 * Ba)) (rat_div_pos hε (by grind))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1' := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := ratAbs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [ratAbs_mul, ratAbs_mul] at htri
    have t1 : ratAbs (a.seq m - a.seq n) * ratAbs (b.seq m) < ε / 2 := by
      have p1 : ratAbs (a.seq m - a.seq n) * ratAbs (b.seq m) ≤ ratAbs (a.seq m - a.seq n) * Bb :=
        rat_mul_le_mul_of_nonneg_left (hBb m) (ratAbs_nonneg _)
      have p2 : ratAbs (a.seq m - a.seq n) * Bb < (ε / (2 * Bb)) * Bb :=
        rat_mul_lt_mul_of_pos_right h1' hBb0
      have p3 : (ε / (2 * Bb)) * Bb = ε / 2 := rat_div_two_mul_cancel (by grind)
      grind
    have t2 : ratAbs (a.seq n) * ratAbs (b.seq m - b.seq n) < ε / 2 := by
      have p1 : ratAbs (a.seq n) * ratAbs (b.seq m - b.seq n) ≤ Ba * ratAbs (b.seq m - b.seq n) :=
        rat_mul_le_mul_of_nonneg_right (hBa n) (ratAbs_nonneg _)
      have p2 : Ba * ratAbs (b.seq m - b.seq n) < Ba * (ε / (2 * Ba)) :=
        rat_mul_lt_mul_of_pos_left h2' hBa0
      have p3 : Ba * (ε / (2 * Ba)) = ε / 2 := rat_mul_div_two_cancel (by grind)
      grind
    grind

def RCauchy.abs (a : RCauchy) : RCauchy where
  seq := fun n => ratAbs (a.seq n)
  isCauchy := by
    intro ε hε
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 : ratAbs (a.seq m) - ratAbs (a.seq n) ≤ ratAbs (a.seq m - a.seq n) := by
      have : a.seq m = (a.seq m - a.seq n) + a.seq n := by grind
      have h := ratAbs_add_le (a.seq m - a.seq n) (a.seq n)
      rw [← this] at h; grind
    have h2 : ratAbs (a.seq n) - ratAbs (a.seq m) ≤ ratAbs (a.seq m - a.seq n) := by
      have : a.seq n = (a.seq n - a.seq m) + a.seq m := by grind
      have h := ratAbs_add_le (a.seq n - a.seq m) (a.seq m)
      rw [← this, ratAbs_sub_comm] at h; grind
    have h3 : ratAbs (ratAbs (a.seq m) - ratAbs (a.seq n)) ≤ ratAbs (a.seq m - a.seq n) := by
      rw [ratAbs_le_iff]; grind
    have := hN m n hm hn
    grind

theorem RCauchy.add_equiv {a a' b b' : RCauchy} (ha : a.equiv a') (hb : b.equiv b') :
    (a.add b).equiv (a'.add b') := by
  intro ε hε
  obtain ⟨N1, h1⟩ := ha (ε / 2) (rat_half_pos hε)
  obtain ⟨N2, h2⟩ := hb (ε / 2) (rat_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change ratAbs ((a.seq n + b.seq n) - (a'.seq n + b'.seq n)) < ε
  have heq : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) = (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by grind
  rw [heq]
  have htri := ratAbs_add_le (a.seq n - a'.seq n) (b.seq n - b'.seq n)
  grind

theorem RCauchy.neg_equiv {a a' : RCauchy} (ha : a.equiv a') : a.neg.equiv a'.neg := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (-a.seq n - -a'.seq n) < ε
  have : -a.seq n - -a'.seq n = -(a.seq n - a'.seq n) := by grind
  rw [this, ratAbs_neg]; exact hN n hn

theorem RCauchy.mul_equiv {a a' b b' : RCauchy} (ha : a.equiv a') (hb : b.equiv b') :
    (a.mul b).equiv (a'.mul b') := by
  intro ε hε
  obtain ⟨Ba', hBa'0, hBa'⟩ := a'.bounded
  obtain ⟨Bb, hBb0, hBb⟩ := b.bounded
  obtain ⟨N1, h1⟩ := ha (ε / (2 * Bb)) (rat_div_pos hε (by grind))
  obtain ⟨N2, h2⟩ := hb (ε / (2 * Ba')) (rat_div_pos hε (by grind))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change ratAbs (a.seq n * b.seq n - a'.seq n * b'.seq n) < ε
  have heq : a.seq n * b.seq n - a'.seq n * b'.seq n =
      (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by grind
  rw [heq]
  have htri := ratAbs_add_le ((a.seq n - a'.seq n) * b.seq n) (a'.seq n * (b.seq n - b'.seq n))
  rw [ratAbs_mul, ratAbs_mul] at htri
  have t1 : ratAbs (a.seq n - a'.seq n) * ratAbs (b.seq n) < ε / 2 := by
    have p1 := rat_mul_le_mul_of_nonneg_left (hBb n) (ratAbs_nonneg (a.seq n - a'.seq n))
    have p2 := rat_mul_lt_mul_of_pos_right h1' hBb0
    have p3 : (ε / (2 * Bb)) * Bb = ε / 2 := rat_div_two_mul_cancel (by grind)
    grind
  have t2 : ratAbs (a'.seq n) * ratAbs (b.seq n - b'.seq n) < ε / 2 := by
    have p1 := rat_mul_le_mul_of_nonneg_right (hBa' n) (ratAbs_nonneg (b.seq n - b'.seq n))
    have p2 := rat_mul_lt_mul_of_pos_left h2' hBa'0
    have p3 : Ba' * (ε / (2 * Ba')) = ε / 2 := rat_mul_div_two_cancel (by grind)
    grind
  grind

theorem RCauchy.abs_equiv {a a' : RCauchy} (ha : a.equiv a') : a.abs.equiv a'.abs := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (ratAbs (a.seq n) - ratAbs (a'.seq n)) < ε
  have h1 : ratAbs (a.seq n) - ratAbs (a'.seq n) ≤ ratAbs (a.seq n - a'.seq n) := by
    have : a.seq n = (a.seq n - a'.seq n) + a'.seq n := by grind
    have h := ratAbs_add_le (a.seq n - a'.seq n) (a'.seq n)
    rw [← this] at h; grind
  have h2 : ratAbs (a'.seq n) - ratAbs (a.seq n) ≤ ratAbs (a.seq n - a'.seq n) := by
    have : a'.seq n = (a'.seq n - a.seq n) + a.seq n := by grind
    have h := ratAbs_add_le (a'.seq n - a.seq n) (a.seq n)
    rw [← this, ratAbs_sub_comm] at h; grind
  have h3 : ratAbs (ratAbs (a.seq n) - ratAbs (a'.seq n)) ≤ ratAbs (a.seq n - a'.seq n) := by
    rw [ratAbs_le_iff]; grind
  have := hN n hn
  grind

/-- Positive predicate on Cauchy sequences. -/
def RCauchy.Pos (a : RCauchy) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → δ ≤ a.seq n

theorem RCauchy.pos_of_equiv {a b : RCauchy} (hab : a.equiv b) (ha : a.Pos) : b.Pos := by
  obtain ⟨δ, hδ, N1, h1⟩ := ha
  obtain ⟨N2, h2⟩ := hab (δ / 2) (rat_half_pos hδ)
  refine ⟨δ / 2, rat_half_pos hδ, max N1 N2, fun n hn => ?_⟩
  have e1 := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [ratAbs_lt_iff] at e2
  grind

/-- If a Cauchy sequence is not equivalent to 0, it is bounded away from 0. -/
theorem RCauchy.bounded_away_from_zero {a : RCauchy} (h : ¬ a.equiv (RCauchy.const 0)) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → δ ≤ ratAbs (a.seq n) := by
  have hnot : ∃ ε : Rat, 0 < ε ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ ¬ ratAbs (a.seq n - 0) < ε := by
    apply Classical.byContradiction
    intro hne
    apply h
    intro ε hε
    apply Classical.byContradiction
    intro hne2
    apply hne
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hne3
    apply hne2
    exact ⟨N, fun n hn => Classical.byContradiction fun hlt => hne3 ⟨n, hn, hlt⟩⟩
  obtain ⟨ε, hε, hinf⟩ := hnot
  obtain ⟨N1, hC⟩ := a.isCauchy (ε / 2) (rat_half_pos hε)
  obtain ⟨m, hm1, hm2⟩ := hinf N1
  refine ⟨ε / 2, rat_half_pos hε, N1, fun n hn => ?_⟩
  have hd := hC m n hm1 hn
  have htri : ratAbs (a.seq m) ≤ ratAbs (a.seq m - a.seq n) + ratAbs (a.seq n) := by
    have h := ratAbs_add_le (a.seq m - a.seq n) (a.seq n)
    have heq : (a.seq m - a.seq n) + a.seq n = a.seq m := by grind
    rw [heq] at h; exact h
  have hm3 : ε ≤ ratAbs (a.seq m) := by
    have : a.seq m - 0 = a.seq m := by grind
    rw [this] at hm2; grind
  grind

open Classical in
/-- Multiplicative inverse on Cauchy sequences (0 maps to 0). -/
noncomputable def RCauchy.inv (a : RCauchy) : RCauchy :=
  if h : a.equiv (RCauchy.const 0) then RCauchy.const 0
  else
    let hbd := a.bounded_away_from_zero h
    let δ := Classical.choose hbd
    let hδ := (Classical.choose_spec hbd).1
    let N0 := Classical.choose (Classical.choose_spec hbd).2
    let hN0 := Classical.choose_spec (Classical.choose_spec hbd).2
    { seq := fun n => if N0 ≤ n then (a.seq n)⁻¹ else 0
      isCauchy := by
        intro ε hε
        obtain ⟨N1, h1⟩ := a.isCauchy (ε * δ * δ) (Rat.mul_pos (Rat.mul_pos hε hδ) hδ)
        refine ⟨max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
        have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        simp only [hm0, hn0, ↓reduceIte]
        have hma : δ ≤ ratAbs (a.seq m) := hN0 m hm0
        have hna : δ ≤ ratAbs (a.seq n) := hN0 n hn0
        have hmz : a.seq m ≠ 0 := by intro hz; rw [hz] at hma; unfold ratAbs at hma; grind
        have hnz : a.seq n ≠ 0 := by intro hz; rw [hz] at hna; unfold ratAbs at hna; grind
        have heq : (a.seq m)⁻¹ - (a.seq n)⁻¹ = (a.seq n - a.seq m) * ((a.seq m)⁻¹ * (a.seq n)⁻¹) := by
          have hsub : (a.seq n - a.seq m) * ((a.seq m)⁻¹ * (a.seq n)⁻¹) =
              a.seq n * ((a.seq m)⁻¹ * (a.seq n)⁻¹) - a.seq m * ((a.seq m)⁻¹ * (a.seq n)⁻¹) := by grind
          rw [hsub]
          have t1 : a.seq n * ((a.seq m)⁻¹ * (a.seq n)⁻¹) = (a.seq m)⁻¹ := by
            calc a.seq n * ((a.seq m)⁻¹ * (a.seq n)⁻¹)
                = (a.seq n * (a.seq n)⁻¹) * (a.seq m)⁻¹ := by grind
              _ = 1 * (a.seq m)⁻¹ := by rw [Rat.mul_inv_cancel _ hnz]
              _ = (a.seq m)⁻¹ := by grind
          have t2 : a.seq m * ((a.seq m)⁻¹ * (a.seq n)⁻¹) = (a.seq n)⁻¹ := by
            rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hmz, Rat.one_mul]
          rw [t1, t2]
        rw [heq, ratAbs_mul, ratAbs_mul, ratAbs_sub_comm]
        have hinv_le : ∀ q : Rat, q ≠ 0 → δ ≤ ratAbs q → ratAbs q⁻¹ ≤ δ⁻¹ := by
          intro q hqz hq
          have hqabs_pos : 0 < ratAbs q := by grind
          have hinv_abs : ratAbs q⁻¹ = (ratAbs q)⁻¹ := by
            unfold ratAbs
            by_cases hql : q < 0
            · have hnq_ne : -q ≠ 0 := by grind
              have hneg_inv : (-q)⁻¹ = -q⁻¹ := by
                have h1 : (-q) * (-q⁻¹) = 1 := by
                  have : (-q) * (-q⁻¹) = q * q⁻¹ := by grind
                  rw [this, Rat.mul_inv_cancel _ hqz]
                have h2 := congrArg (fun x => (-q)⁻¹ * x) h1
                rw [← Rat.mul_assoc, Rat.inv_mul_cancel (-q) hnq_ne, Rat.one_mul, Rat.mul_one] at h2
                exact h2.symm
              have hql' : q⁻¹ < 0 := by
                have hpos : 0 < (-q)⁻¹ := rat_inv_pos_of_pos (by grind)
                rw [hneg_inv] at hpos; grind
              simp only [hql, hql', ↓reduceIte]
              exact hneg_inv.symm
            · have hqpos : 0 < q := by grind
              have hqi : ¬ (q⁻¹ < 0) := by have := rat_inv_pos_of_pos hqpos; grind
              simp [hql, hqi]
          rw [hinv_abs]
          have h1 : δ * (ratAbs q)⁻¹ ≤ ratAbs q * (ratAbs q)⁻¹ :=
            rat_mul_le_mul_of_nonneg_right hq (by have := rat_inv_pos_of_pos hqabs_pos; grind)
          rw [Rat.mul_inv_cancel (ratAbs q) (by grind)] at h1
          have hδinv0 : 0 ≤ δ⁻¹ := by have := rat_inv_pos_of_pos hδ; grind
          have h2 := rat_mul_le_mul_of_nonneg_left (c := δ⁻¹) h1 hδinv0
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel δ (by grind), Rat.one_mul, Rat.mul_one] at h2
          exact h2
        have hm_inv := hinv_le (a.seq m) hmz hma
        have hn_inv := hinv_le (a.seq n) hnz hna
        have hprod_le : ratAbs (a.seq m)⁻¹ * ratAbs (a.seq n)⁻¹ ≤ δ⁻¹ * δ⁻¹ := by
          have p1 := rat_mul_le_mul_of_nonneg_right hm_inv (ratAbs_nonneg (a.seq n)⁻¹)
          have hδinv0 : 0 ≤ δ⁻¹ := by have := rat_inv_pos_of_pos hδ; grind
          have p2 := rat_mul_le_mul_of_nonneg_left (c := δ⁻¹) hn_inv hδinv0
          grind
        have hdiff := h1 m n hm1 hn1
        have hstep1 := rat_mul_le_mul_of_nonneg_left hprod_le (ratAbs_nonneg (a.seq m - a.seq n))
        have hstep2 := rat_mul_lt_mul_of_pos_right hdiff (Rat.mul_pos (rat_inv_pos_of_pos hδ) (rat_inv_pos_of_pos hδ))
        have hsimp : ε * δ * δ * (δ⁻¹ * δ⁻¹) = ε := by
          have hδz : δ ≠ 0 := by grind
          calc ε * δ * δ * (δ⁻¹ * δ⁻¹)
              = ε * δ * (δ * δ⁻¹) * δ⁻¹ := by grind
            _ = ε * δ * 1 * δ⁻¹ := by rw [Rat.mul_inv_cancel _ hδz]
            _ = ε * (δ * δ⁻¹) := by grind
            _ = ε * 1 := by rw [Rat.mul_inv_cancel _ hδz]
            _ = ε := by grind
        rw [hsimp] at hstep2
        grind }

open Classical in
theorem RCauchy.mul_inv_equiv {a : RCauchy} (h : ¬ a.equiv (RCauchy.const 0)) :
    (a.mul a.inv).equiv (RCauchy.const 1) := by
  intro ε hε
  unfold RCauchy.inv
  simp only [h, ↓reduceDIte]
  let hbd := a.bounded_away_from_zero h
  let δ := Classical.choose hbd
  let N0 := Classical.choose (Classical.choose_spec hbd).2
  let hN0 := Classical.choose_spec (Classical.choose_spec hbd).2
  refine ⟨N0, fun n hn => ?_⟩
  change ratAbs (a.seq n * (if N0 ≤ n then (a.seq n)⁻¹ else 0) - 1) < ε
  simp only [hn, ↓reduceIte]
  have hna : δ ≤ ratAbs (a.seq n) := hN0 n hn
  have hnz : a.seq n ≠ 0 := by intro hz; rw [hz, ratAbs_zero] at hna; have := (Classical.choose_spec hbd).1; grind
  rw [Rat.mul_inv_cancel _ hnz, Rat.sub_self, ratAbs_zero]
  exact hε

theorem RCauchy.inv_equiv {a b : RCauchy} (hab : a.equiv b) : a.inv.equiv b.inv := by
  by_cases ha : a.equiv (RCauchy.const 0)
  · have hb : b.equiv (RCauchy.const 0) := RCauchy.equiv_trans (RCauchy.equiv_symm hab) ha
    unfold RCauchy.inv; simp only [ha, hb, ↓reduceDIte]; exact RCauchy.equiv_refl _
  · have hb : ¬ b.equiv (RCauchy.const 0) := fun hb => ha (RCauchy.equiv_trans hab hb)
    have h1 : (a.inv.mul (b.mul b.inv)).equiv (a.inv.mul (RCauchy.const 1)) :=
      RCauchy.mul_equiv (RCauchy.equiv_refl _) (RCauchy.mul_inv_equiv hb)
    have h2 : ((a.inv.mul a).mul b.inv).equiv ((RCauchy.const 1).mul b.inv) := by
      have : (a.inv.mul a).equiv (RCauchy.const 1) := by
        have hm := RCauchy.mul_inv_equiv ha
        intro ε hε; obtain ⟨N, hN⟩ := hm ε hε
        exact ⟨N, fun n hn => by
          have := hN n hn
          change ratAbs (a.inv.seq n * a.seq n - 1) < ε
          rw [Rat.mul_comm]; exact this⟩
      exact RCauchy.mul_equiv this (RCauchy.equiv_refl _)
    have h3 : (a.inv.mul (b.mul b.inv)).equiv ((a.inv.mul a).mul b.inv) := by
      have hba : (a.inv.mul b).equiv (a.inv.mul a) :=
        RCauchy.mul_equiv (RCauchy.equiv_refl _) (RCauchy.equiv_symm hab)
      have h4 := RCauchy.mul_equiv hba (RCauchy.equiv_refl b.inv)
      refine RCauchy.equiv_trans ?_ h4
      intro ε hε; exact ⟨0, fun n _ => by
        change ratAbs (a.inv.seq n * (b.seq n * b.inv.seq n) - (a.inv.seq n * b.seq n) * b.inv.seq n) < ε
        have : a.inv.seq n * (b.seq n * b.inv.seq n) - (a.inv.seq n * b.seq n) * b.inv.seq n = 0 := by grind
        rw [this, ratAbs_zero]; exact hε⟩
    have h1l : a.inv.equiv (a.inv.mul (RCauchy.const 1)) := by
      intro ε hε; exact ⟨0, fun n _ => by
        change ratAbs (a.inv.seq n - a.inv.seq n * 1) < ε
        have : a.inv.seq n - a.inv.seq n * 1 = 0 := by grind
        rw [this, ratAbs_zero]; exact hε⟩
    have h2r : ((RCauchy.const 1).mul b.inv).equiv b.inv := by
      intro ε hε; exact ⟨0, fun n _ => by
        change ratAbs (1 * b.inv.seq n - b.inv.seq n) < ε
        have : 1 * b.inv.seq n - b.inv.seq n = 0 := by grind
        rw [this, ratAbs_zero]; exact hε⟩
    exact RCauchy.equiv_trans h1l (RCauchy.equiv_trans (RCauchy.equiv_symm h1)
      (RCauchy.equiv_trans h3 (RCauchy.equiv_trans h2 h2r)))

/-! Lifting operations to `Real` -/

def Real.ofRat (q : Rat) : Real := Quotient.mk rcauchySetoid (RCauchy.const q)
def Real.ofNat (n : Nat) : Real := Real.ofRat (n : Rat)

instance : OfNat Real n where ofNat := Real.ofNat n
instance : Zero Real where zero := Real.ofRat 0
instance : One Real where one := Real.ofRat 1

def Real.add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk rcauchySetoid (a.add b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.add_equiv ha hb))

def Real.neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk rcauchySetoid a.neg)
    (fun _ _ ha => Quotient.sound (RCauchy.neg_equiv ha))

def Real.sub (x y : Real) : Real := Real.add x (Real.neg y)

def Real.mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk rcauchySetoid (a.mul b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.mul_equiv ha hb))

noncomputable def Real.inv : Real → Real :=
  Quotient.lift (fun a => Quotient.mk rcauchySetoid a.inv)
    (fun _ _ ha => Quotient.sound (RCauchy.inv_equiv ha))

noncomputable def Real.div (x y : Real) : Real := Real.mul x (Real.inv y)

def Real.abs : Real → Real :=
  Quotient.lift (fun a => Quotient.mk rcauchySetoid a.abs)
    (fun _ _ ha => Quotient.sound (RCauchy.abs_equiv ha))

instance : Add Real where add := Real.add
instance : Neg Real where neg := Real.neg
instance : Sub Real where sub := Real.sub
instance : Mul Real where mul := Real.mul
noncomputable instance : Div Real where div := Real.div

def Real.pow (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => x * Real.pow x n

instance : HPow Real Nat Real where hPow := Real.pow

def Real.Pos : Real → Prop :=
  Quotient.lift RCauchy.Pos (fun _ _ hab => propext ⟨RCauchy.pos_of_equiv hab, RCauchy.pos_of_equiv (RCauchy.equiv_symm hab)⟩)

def Real.lt (x y : Real) : Prop := Real.Pos (y - x)
def Real.le (x y : Real) : Prop := Real.lt x y ∨ x = y

instance : LT Real where lt := Real.lt
instance : LE Real where le := Real.le

/-! ### Field, Order, and Completeness Properties of `Real` -/

theorem Real.ofRat_add (p q : Rat) : Real.ofRat (p + q) = Real.ofRat p + Real.ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs ((p + q) - (p + q)) < ε; rw [Rat.sub_self, ratAbs_zero]; exact hε⟩

theorem Real.ofRat_neg (p : Rat) : Real.ofRat (-p) = -Real.ofRat p :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs (-p - -p) < ε; rw [Rat.sub_self, ratAbs_zero]; exact hε⟩

theorem Real.ofRat_sub (p q : Rat) : Real.ofRat (p - q) = Real.ofRat p - Real.ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs ((p - q) - (p + -q)) < ε
    have : (p - q) - (p + -q) = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.ofRat_mul (p q : Rat) : Real.ofRat (p * q) = Real.ofRat p * Real.ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs (p * q - p * q) < ε; rw [Rat.sub_self, ratAbs_zero]; exact hε⟩

theorem Real.ofRat_lt_ofRat {p q : Rat} : Real.ofRat p < Real.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨δ, hδ, N, hN⟩
    have h := hN N (Nat.le_refl N)
    change δ ≤ q + -p at h; grind
  · intro hpq
    refine ⟨q - p, by grind, 0, fun _ _ => ?_⟩
    change q - p ≤ q + -p; grind

theorem Real.ofRat_le_ofRat {p q : Rat} : Real.ofRat p ≤ Real.ofRat q ↔ p ≤ q := by
  constructor
  · rintro (hlt | heq)
    · have := Real.ofRat_lt_ofRat.mp hlt; grind
    · have hev := Quotient.exact heq
      by_cases hpq : p ≤ q
      · exact hpq
      · exfalso
        obtain ⟨N, hN⟩ := hev (p - q) (by grind)
        have h := hN N (Nat.le_refl N)
        change ratAbs (p - q) < p - q at h
        unfold ratAbs at h; split at h <;> grind
  · intro hpq
    by_cases hlt : p < q
    · exact Or.inl (Real.ofRat_lt_ofRat.mpr hlt)
    · have : p = q := by grind
      subst this; exact Or.inr rfl

theorem Real.ofRat_inj {p q : Rat} (h : Real.ofRat p = Real.ofRat q) : p = q := by
  have h1 := Real.ofRat_le_ofRat.mp (Or.inr h)
  have h2 := Real.ofRat_le_ofRat.mp (Or.inr h.symm)
  grind

theorem Real.zero_ne_one : (0 : Real) ≠ 1 := fun h => by
  have := Real.ofRat_inj h; exact absurd this (by decide)

theorem Real.add_comm (x y : Real) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) < ε
    have : (a.seq n + b.seq n) - (b.seq n + a.seq n) = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.add_assoc (x y z : Real) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) < ε
    have : ((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n)) = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.zero_add (x : Real) : 0 + x = x :=
  Quotient.inductionOn x fun a => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((0 + a.seq n) - a.seq n) < ε
    have : (0 + a.seq n) - a.seq n = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.add_zero (x : Real) : x + 0 = x := by rw [Real.add_comm, Real.zero_add]

theorem Real.add_neg_cancel (x : Real) : x + (-x) = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((a.seq n + -a.seq n) - 0) < ε
    have : (a.seq n + -a.seq n) - 0 = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.neg_add_cancel (x : Real) : (-x) + x = 0 := by rw [Real.add_comm, Real.add_neg_cancel]

theorem Real.sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl
theorem Real.sub_self (x : Real) : x - x = 0 := Real.add_neg_cancel x
theorem Real.sub_zero (x : Real) : x - 0 = x := by
  rw [Real.sub_eq_add_neg]
  have : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
  rw [this, Real.add_zero]
theorem Real.zero_sub (x : Real) : 0 - x = -x := Real.zero_add (-x)
theorem Real.neg_neg (x : Real) : -(-x) = x := by
  calc -(-x) = -(-x) + (x + (-x)) := by rw [Real.add_neg_cancel, Real.add_zero]
    _ = ((-x) + -(-x)) + x := by rw [Real.add_comm x (-x), ← Real.add_assoc, Real.add_comm (-(-x))]
    _ = 0 + x := by rw [Real.add_neg_cancel]
    _ = x := Real.zero_add x

theorem Real.mul_comm (x y : Real) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (a.seq n * b.seq n - b.seq n * a.seq n) < ε
    have : a.seq n * b.seq n - b.seq n * a.seq n = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.mul_assoc (x y z : Real) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((a.seq n * b.seq n) * c.seq n - a.seq n * (b.seq n * c.seq n)) < ε
    have : (a.seq n * b.seq n) * c.seq n - a.seq n * (b.seq n * c.seq n) = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.one_mul (x : Real) : 1 * x = x :=
  Quotient.inductionOn x fun a => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (1 * a.seq n - a.seq n) < ε
    have : 1 * a.seq n - a.seq n = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.mul_one (x : Real) : x * 1 = x := by rw [Real.mul_comm, Real.one_mul]

theorem Real.left_distrib (x y z : Real) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) < ε
    have : a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n) = 0 := by grind
    rw [this, ratAbs_zero]; exact hε⟩

theorem Real.right_distrib (x y z : Real) : (x + y) * z = x * z + y * z := by
  rw [Real.mul_comm, Real.left_distrib, Real.mul_comm z x, Real.mul_comm z y]

theorem Real.mul_zero (x : Real) : x * 0 = 0 := by
  have h : x * 0 + x * 0 = x * 0 + 0 := by rw [← Real.left_distrib, Real.add_zero, Real.add_zero]
  have h2 := congrArg (fun t => -(x * 0) + t) h
  simp only [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add] at h2
  exact h2

theorem Real.zero_mul (x : Real) : 0 * x = 0 := by rw [Real.mul_comm, Real.mul_zero]

theorem Real.neg_mul (x y : Real) : (-x) * y = -(x * y) := by
  have h : (-x) * y + x * y = 0 := by rw [← Real.right_distrib, Real.neg_add_cancel, Real.zero_mul]
  calc (-x) * y = (-x) * y + (x * y + -(x * y)) := by rw [Real.add_neg_cancel, Real.add_zero]
    _ = ((-x) * y + x * y) + -(x * y) := by rw [Real.add_assoc]
    _ = 0 + -(x * y) := by rw [h]
    _ = -(x * y) := Real.zero_add _

theorem Real.mul_neg (x y : Real) : x * (-y) = -(x * y) := by
  rw [Real.mul_comm, Real.neg_mul, Real.mul_comm]

theorem Real.neg_add (x y : Real) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
          rw [Real.add_assoc, ← Real.add_assoc y (-x), Real.add_comm y (-x),
              Real.add_assoc (-x) y, ← Real.add_assoc]
      _ = 0 + 0 := by rw [Real.add_neg_cancel, Real.add_neg_cancel]
      _ = 0 := Real.add_zero 0
  calc -(x + y) = -(x + y) + ((x + y) + (-x + -y)) := by rw [h, Real.add_zero]
    _ = (-(x + y) + (x + y)) + (-x + -y) := by rw [← Real.add_assoc]
    _ = 0 + (-x + -y) := by rw [Real.neg_add_cancel]
    _ = -x + -y := Real.zero_add _

theorem Real.mul_sub (x y z : Real) : x * (y - z) = x * y - x * z := by
  rw [Real.sub_eq_add_neg, Real.left_distrib, Real.mul_neg, ← Real.sub_eq_add_neg]

theorem Real.sub_mul (x y z : Real) : (x - y) * z = x * z - y * z := by
  rw [Real.mul_comm, Real.mul_sub, Real.mul_comm z x, Real.mul_comm z y]

theorem Real.mul_inv_cancel {x : Real} (hx : x ≠ 0) : x * Real.inv x = 1 := by
  induction x using Quotient.inductionOn with
  | h a =>
    have hna : ¬ a.equiv (RCauchy.const 0) := fun h => hx (Quotient.sound h)
    exact Quotient.sound (RCauchy.mul_inv_equiv hna)

theorem Real.inv_mul_cancel {x : Real} (hx : x ≠ 0) : Real.inv x * x = 1 := by
  rw [Real.mul_comm]; exact Real.mul_inv_cancel hx

theorem Real.div_eq_mul_inv (x y : Real) : x / y = x * Real.inv y := rfl

theorem Real.div_mul_cancel {x y : Real} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [Real.div_eq_mul_inv, Real.mul_assoc, Real.inv_mul_cancel hy, Real.mul_one]

theorem Real.mul_div_cancel {x y : Real} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [Real.div_eq_mul_inv, Real.mul_assoc, Real.mul_inv_cancel hy, Real.mul_one]

/-! ### Order axioms on `Real` -/

theorem Real.pos_add {x y : Real} (hx : Real.Pos x) (hy : Real.Pos y) : Real.Pos (x + y) := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      obtain ⟨δ1, hδ1, N1, h1⟩ := hx
      obtain ⟨δ2, hδ2, N2, h2⟩ := hy
      refine ⟨δ1 + δ2, by grind, max N1 N2, fun n hn => ?_⟩
      have e1 := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have e2 := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      change δ1 + δ2 ≤ a.seq n + b.seq n; grind

theorem Real.pos_mul {x y : Real} (hx : Real.Pos x) (hy : Real.Pos y) : Real.Pos (x * y) := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      obtain ⟨δ1, hδ1, N1, h1⟩ := hx
      obtain ⟨δ2, hδ2, N2, h2⟩ := hy
      refine ⟨δ1 * δ2, Rat.mul_pos hδ1 hδ2, max N1 N2, fun n hn => ?_⟩
      have e1 := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have e2 := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      change δ1 * δ2 ≤ a.seq n * b.seq n
      have p1 := rat_mul_le_mul_of_nonneg_right e1 (by grind : (0 : Rat) ≤ δ2)
      have p2 := rat_mul_le_mul_of_nonneg_left e2 (by grind : (0 : Rat) ≤ a.seq n)
      grind

theorem Real.not_pos_zero : ¬ Real.Pos 0 := by
  rintro ⟨δ, hδ, N, hN⟩
  have := hN N (Nat.le_refl N)
  change δ ≤ 0 at this; grind

theorem Real.pos_trichotomy (x : Real) : Real.Pos x ∨ x = 0 ∨ Real.Pos (-x) := by
  induction x using Quotient.inductionOn with
  | h a =>
    by_cases h0 : a.equiv (RCauchy.const 0)
    · exact Or.inr (Or.inl (Quotient.sound h0))
    · obtain ⟨δ, hδ, N1, h1⟩ := a.bounded_away_from_zero h0
      obtain ⟨N2, h2⟩ := a.isCauchy (δ / 2) (rat_half_pos hδ)
      let N := max N1 N2
      have hN1 : N1 ≤ N := Nat.le_max_left _ _
      have hN2 : N2 ≤ N := Nat.le_max_right _ _
      have hN := h1 N hN1
      by_cases hsign : 0 ≤ a.seq N
      · left
        have hposN : δ ≤ a.seq N := by unfold ratAbs at hN; split at hN <;> grind
        refine ⟨δ / 2, rat_half_pos hδ, N, fun n hn => ?_⟩
        have hd := h2 n N (Nat.le_trans hN2 hn) hN2
        rw [ratAbs_lt_iff] at hd; grind
      · right; right
        have hnegN : δ ≤ -(a.seq N) := by unfold ratAbs at hN; split at hN <;> grind
        refine ⟨δ / 2, rat_half_pos hδ, N, fun n hn => ?_⟩
        have hd := h2 n N (Nat.le_trans hN2 hn) hN2
        rw [ratAbs_lt_iff] at hd
        change δ / 2 ≤ -(a.seq n); grind

theorem Real.lt_irrefl (x : Real) : ¬ (x < x) := by
  change ¬ Real.Pos (x - x)
  rw [Real.sub_self]; exact Real.not_pos_zero

theorem Real.lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z := by
  change Real.Pos (z - x)
  have heq : z - x = (y - x) + (z - y) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
    calc z + -x = z + (0 + -x) := by rw [Real.zero_add]
      _ = z + ((-y + y) + -x) := by rw [Real.neg_add_cancel]
      _ = (z + -y) + (y + -x) := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-y)]
      _ = (y + -x) + (z + -y) := Real.add_comm _ _
  rw [heq]; exact Real.pos_add h1 h2

theorem Real.lt_asymm {x y : Real} (h : x < y) : ¬ (y < x) :=
  fun h2 => Real.lt_irrefl x (Real.lt_trans h h2)

theorem Real.lt_trichotomy (x y : Real) : x < y ∨ x = y ∨ y < x := by
  rcases Real.pos_trichotomy (y - x) with h | h | h
  · exact Or.inl h
  · right; left
    have h1 := congrArg (fun t => t + x) h
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at h1
    exact h1.symm
  · right; right
    change Real.Pos (x - y)
    have : -(y - x) = x - y := by
      rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
    rw [← this]; exact h

theorem Real.le_refl (x : Real) : x ≤ x := Or.inr rfl

theorem Real.le_of_lt {x y : Real} (h : x < y) : x ≤ y := Or.inl h

theorem Real.le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (Real.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem Real.lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h1 with h1 | rfl
  · exact Real.lt_trans h1 h2
  · exact h2

theorem Real.lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h2 with h2 | rfl
  · exact Real.lt_trans h1 h2
  · exact h1

theorem Real.le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact absurd h2 (Real.lt_asymm h1)
    · rfl
  · rfl

theorem Real.le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  rcases Real.lt_trichotomy x y with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem Real.not_lt {x y : Real} : ¬ (x < y) ↔ y ≤ x := by
  constructor
  · intro h; rcases Real.lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h1 h
    · exact Or.inr h1.symm
    · exact Or.inl h1
  · intro h hlt; exact Real.lt_irrefl x (Real.lt_of_lt_of_le hlt h)

theorem Real.not_le {x y : Real} : ¬ (x ≤ y) ↔ y < x := by
  constructor
  · intro h; rcases Real.lt_trichotomy x y with h1 | h1 | h1
    · exact absurd (Or.inl h1) h
    · exact absurd (Or.inr h1) h
    · exact h1
  · intro h hle; exact Real.lt_irrefl x (Real.lt_of_le_of_lt hle h)

theorem Real.add_lt_add_left {x y : Real} (h : x < y) (c : Real) : c + x < c + y := by
  change Real.Pos ((c + y) - (c + x))
  have : (c + y) - (c + x) = y - x := by
    rw [Real.sub_eq_add_neg, Real.neg_add, Real.sub_eq_add_neg]
    calc (c + y) + (-c + -x) = (c + -c) + (y + -x) := by
          rw [Real.add_assoc, ← Real.add_assoc y (-c), Real.add_comm y (-c),
              Real.add_assoc (-c) y, ← Real.add_assoc]
      _ = 0 + (y + -x) := by rw [Real.add_neg_cancel]
      _ = y + -x := Real.zero_add _
  rw [this]; exact h

theorem Real.add_lt_add_right {x y : Real} (h : x < y) (c : Real) : x + c < y + c := by
  rw [Real.add_comm x c, Real.add_comm y c]; exact Real.add_lt_add_left h c

theorem Real.add_le_add_left {x y : Real} (h : x ≤ y) (c : Real) : c + x ≤ c + y := by
  rcases h with h | rfl
  · exact Or.inl (Real.add_lt_add_left h c)
  · exact Or.inr rfl

theorem Real.add_le_add_right {x y : Real} (h : x ≤ y) (c : Real) : x + c ≤ y + c := by
  rw [Real.add_comm x c, Real.add_comm y c]; exact Real.add_le_add_left h c

theorem Real.add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Real.le_trans (Real.add_le_add_right h1 c) (Real.add_le_add_left h2 b)

theorem Real.add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Real.lt_trans (Real.add_lt_add_right h1 c) (Real.add_lt_add_left h2 b)

theorem Real.mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  change Real.Pos (x * y - 0); rw [Real.sub_zero]
  have hx' : Real.Pos x := by rwa [← Real.sub_zero x]
  have hy' : Real.Pos y := by rwa [← Real.sub_zero y]
  exact Real.pos_mul hx' hy'

theorem Real.mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases hx with hx | rfl
  · rcases hy with hy | rfl
    · exact Or.inl (Real.mul_pos hx hy)
    · rw [Real.mul_zero]; exact Real.le_refl 0
  · rw [Real.zero_mul]; exact Real.le_refl 0

theorem Real.mul_lt_mul_of_pos_left {x y c : Real} (h : x < y) (hc : 0 < c) : c * x < c * y := by
  change Real.Pos (c * y - c * x)
  rw [← Real.mul_sub]
  have hc' : Real.Pos c := by rwa [← Real.sub_zero c]
  exact Real.pos_mul hc' h

theorem Real.mul_lt_mul_of_pos_right {x y c : Real} (h : x < y) (hc : 0 < c) : x * c < y * c := by
  rw [Real.mul_comm x c, Real.mul_comm y c]; exact Real.mul_lt_mul_of_pos_left h hc

theorem Real.mul_le_mul_of_nonneg_left {x y c : Real} (h : x ≤ y) (hc : 0 ≤ c) : c * x ≤ c * y := by
  rcases h with h | rfl
  · rcases hc with hc | rfl
    · exact Or.inl (Real.mul_lt_mul_of_pos_left h hc)
    · rw [Real.zero_mul, Real.zero_mul]; exact Real.le_refl 0
  · exact Real.le_refl _

theorem Real.mul_le_mul_of_nonneg_right {x y c : Real} (h : x ≤ y) (hc : 0 ≤ c) : x * c ≤ y * c := by
  rw [Real.mul_comm x c, Real.mul_comm y c]; exact Real.mul_le_mul_of_nonneg_left h hc

theorem Real.inv_pos {x : Real} (hx : 0 < x) : 0 < Real.inv x := by
  have hne : x ≠ 0 := fun h => by rw [h] at hx; exact Real.lt_irrefl 0 hx
  rcases Real.lt_trichotomy 0 (Real.inv x) with h | h | h
  · exact h
  · exfalso
    have := Real.mul_inv_cancel hne
    rw [← h, Real.mul_zero] at this
    exact Real.zero_ne_one this
  · exfalso
    have hneg : 0 < -Real.inv x := by
      change Real.Pos (-Real.inv x - 0); rw [Real.sub_zero]
      have : Real.Pos (0 - Real.inv x) := h
      rwa [Real.zero_sub] at this
    have hp := Real.mul_pos hx hneg
    rw [Real.mul_neg, Real.mul_inv_cancel hne] at hp
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2 : (0 : Real) < -1 + 1 := by
      have := Real.add_lt_add hp h1; rwa [Real.zero_add] at this
    rw [Real.neg_add_cancel] at h2
    exact Real.lt_irrefl 0 h2

theorem Real.div_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  Real.mul_pos hx (Real.inv_pos hy)

theorem Real.neg_lt_neg {x y : Real} (h : x < y) : -y < -x := by
  change Real.Pos (-x - -y)
  have : -x - -y = y - x := by
    rw [Real.sub_eq_add_neg, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
  rw [this]; exact h

theorem Real.neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  rcases h with h | rfl
  · exact Or.inl (Real.neg_lt_neg h)
  · exact Real.le_refl _

theorem Real.sub_pos {x y : Real} : 0 < y - x ↔ x < y := by
  change Real.Pos ((y - x) - 0) ↔ Real.Pos (y - x)
  rw [Real.sub_zero]

theorem Real.sub_nonneg {x y : Real} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Real.sub_pos.mp h)
    · right
      have h1 := congrArg (fun t => t + x) h.symm
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at h1
      exact h1.symm
  · rintro (h | rfl)
    · exact Or.inl (Real.sub_pos.mpr h)
    · rw [Real.sub_self]; exact Real.le_refl 0

theorem Real.abs_of_neg {x : Real} (hx : x < 0) : Real.abs x = -x := by
  induction x using Quotient.inductionOn with
  | h a =>
    obtain ⟨δ, hδ, N, hN⟩ := hx
    exact Quotient.sound fun ε hε => ⟨N, fun n hn => by
      have h := hN n hn
      change δ ≤ 0 + -a.seq n at h
      change ratAbs (ratAbs (a.seq n) - -a.seq n) < ε
      have hlt : a.seq n < 0 := by grind
      have h1 : ratAbs (a.seq n) = -a.seq n := by unfold ratAbs; simp [hlt]
      rw [h1, Rat.sub_self, ratAbs_zero]; exact hε⟩

theorem Real.abs_of_nonneg {x : Real} (hx : 0 ≤ x) : Real.abs x = x := by
  induction x using Quotient.inductionOn with
  | h a =>
    rcases hx with hpos | hzero
    · obtain ⟨δ, hδ, N, hN⟩ := hpos
      exact Quotient.sound fun ε hε => ⟨N, fun n hn => by
        have h := hN n hn
        change δ ≤ a.seq n + -0 at h
        change ratAbs (ratAbs (a.seq n) - a.seq n) < ε
        have hge : ¬ (a.seq n < 0) := by grind
        have h1 : ratAbs (a.seq n) = a.seq n := by unfold ratAbs; simp [hge]
        rw [h1, Rat.sub_self, ratAbs_zero]; exact hε⟩
    · have hev : a.equiv (RCauchy.const 0) := Quotient.exact hzero.symm
      have habs0 : a.abs.equiv (RCauchy.const 0) := by
        intro ε hε; obtain ⟨N, hN⟩ := hev ε hε
        refine ⟨N, fun n hn => ?_⟩
        have h := hN n hn
        change ratAbs (a.seq n - 0) < ε at h
        change ratAbs (ratAbs (a.seq n) - 0) < ε
        have h1 : a.seq n - 0 = a.seq n := by grind
        have h2 : ratAbs (a.seq n) - 0 = ratAbs (a.seq n) := by grind
        rw [h1] at h; rw [h2]
        have hnn : ¬ (ratAbs (a.seq n) < 0) := by have := ratAbs_nonneg (a.seq n); grind
        have h3 : ratAbs (ratAbs (a.seq n)) = ratAbs (a.seq n) := by
          change (if ratAbs (a.seq n) < 0 then -ratAbs (a.seq n) else ratAbs (a.seq n)) = ratAbs (a.seq n)
          simp [hnn]
        rw [h3]; exact h
      exact Quotient.sound (RCauchy.equiv_trans habs0 (RCauchy.equiv_symm hev))

theorem Real.abs_nonneg (x : Real) : 0 ≤ Real.abs x := by
  rcases Real.lt_trichotomy x 0 with h | rfl | h
  · rw [Real.abs_of_neg h]
    have := Real.neg_lt_neg h
    have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    rw [h0] at this; exact Real.le_of_lt this
  · rw [Real.abs_of_nonneg (Real.le_refl 0)]; exact Real.le_refl 0
  · rw [Real.abs_of_nonneg (Real.le_of_lt h)]; exact Real.le_of_lt h

theorem Real.abs_neg (x : Real) : Real.abs (-x) = Real.abs x := by
  rcases Real.lt_trichotomy x 0 with h | rfl | h
  · have hpos : 0 < -x := by
      have := Real.neg_lt_neg h
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rwa [h0] at this
    rw [Real.abs_of_neg h, Real.abs_of_nonneg (Real.le_of_lt hpos)]
  · have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    rw [h0]
  · have hneg : -x < 0 := by
      have := Real.neg_lt_neg h
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rwa [h0] at this
    rw [Real.abs_of_nonneg (Real.le_of_lt h), Real.abs_of_neg hneg, Real.neg_neg]

theorem Real.le_abs_self (x : Real) : x ≤ Real.abs x := by
  rcases Real.lt_trichotomy x 0 with h | rfl | h
  · rw [Real.abs_of_neg h]
    have hpos : 0 < -x := by
      have := Real.neg_lt_neg h
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rwa [h0] at this
    exact Real.le_of_lt (Real.lt_trans h hpos)
  · rw [Real.abs_of_nonneg (Real.le_refl 0)]; exact Real.le_refl 0
  · rw [Real.abs_of_nonneg (Real.le_of_lt h)]; exact Real.le_refl x

theorem Real.neg_le_abs_self (x : Real) : -x ≤ Real.abs x := by
  rw [← Real.abs_neg]; exact Real.le_abs_self (-x)

theorem Real.abs_le {x y : Real} : Real.abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    constructor
    · have := Real.neg_le_neg (Real.le_trans (Real.neg_le_abs_self x) h)
      rwa [Real.neg_neg] at this
    · exact Real.le_trans (Real.le_abs_self x) h
  · rintro ⟨h1, h2⟩
    rcases Real.lt_trichotomy x 0 with h | rfl | h
    · rw [Real.abs_of_neg h]
      have := Real.neg_le_neg h1; rwa [Real.neg_neg] at this
    · rw [Real.abs_of_nonneg (Real.le_refl 0)]; exact h2
    · rw [Real.abs_of_nonneg (Real.le_of_lt h)]; exact h2

theorem Real.abs_add_le (x y : Real) : Real.abs (x + y) ≤ Real.abs x + Real.abs y := by
  rw [Real.abs_le]
  constructor
  · rw [Real.neg_add]
    have hx : -Real.abs x ≤ x := by
      have := Real.neg_le_neg (Real.neg_le_abs_self x); rwa [Real.neg_neg] at this
    have hy : -Real.abs y ≤ y := by
      have := Real.neg_le_neg (Real.neg_le_abs_self y); rwa [Real.neg_neg] at this
    exact Real.add_le_add hx hy
  · exact Real.add_le_add (Real.le_abs_self x) (Real.le_abs_self y)

theorem Real.abs_mul (x y : Real) : Real.abs (x * y) = Real.abs x * Real.abs y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (ratAbs (a.seq n * b.seq n) - ratAbs (a.seq n) * ratAbs (b.seq n)) < ε
    rw [ratAbs_mul, Rat.sub_self, ratAbs_zero]; exact hε⟩

/-- Every real number is strictly less than some natural number. -/
theorem Real.archimedean (x : Real) : ∃ N : Nat, x < Real.ofNat N := by
  induction x using Quotient.inductionOn with
  | h a =>
    obtain ⟨B, hB0, hB⟩ := a.bounded
    let M : Nat := B.num.natAbs + 2
    refine ⟨M, ?_⟩
    have hBM : B < (B.num.natAbs + 1 : Rat) := by
      have hcast : (B.num.natAbs + 1 : Rat) = ((B.num.natAbs + 1 : Nat) : Rat) := by grind
      rw [hcast]
      show Rat.blt B ((B.num.natAbs + 1 : Nat) : Rat) = true
      unfold Rat.blt
      have hden_pos : 0 < B.den := Nat.pos_of_ne_zero B.den_nz
      have hq_num : ((B.num.natAbs + 1 : Nat) : Rat).num = (B.num.natAbs + 1 : Int) := rfl
      have hq_den : ((B.num.natAbs + 1 : Nat) : Rat).den = 1 := rfl
      rw [hq_num, hq_den]
      by_cases h1 : B.num < 0
      · simp [h1]; omega
      · by_cases h2 : B.num = 0
        · simp [h2]
        · have h3 : 0 < B.num := by omega
          have h4 : ¬ ((B.num.natAbs + 1 : Int) ≤ 0) := by omega
          simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_and, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          have h5 : B.num ≤ (B.num.natAbs : Int) := Int.le_natAbs
          have h6 : (B.num.natAbs + 1 : Int) ≤ (B.num.natAbs + 1 : Int) * (B.den : Int) := by
            have : (1 : Int) ≤ (B.den : Int) := by omega
            have hnn : (0 : Int) ≤ (B.num.natAbs + 1 : Int) := by omega
            calc (B.num.natAbs + 1 : Int) = (B.num.natAbs + 1 : Int) * 1 := by omega
              _ ≤ (B.num.natAbs + 1 : Int) * (B.den : Int) := Int.mul_le_mul_of_nonneg_left this hnn
          omega
    have hM : (M : Rat) = (B.num.natAbs + 1 : Rat) + 1 := by
      change ((B.num.natAbs + 2 : Nat) : Rat) = _
      grind
    refine ⟨1, by decide, 0, fun n _ => ?_⟩
    have hn := hB n
    have hle : a.seq n ≤ B := (ratAbs_le_iff.mp hn).2
    change (1 : Rat) ≤ (M : Rat) + -a.seq n
    grind

theorem Real.ofNat_add (m n : Nat) : Real.ofNat (m + n) = Real.ofNat m + Real.ofNat n := by
  unfold Real.ofNat
  have : ((m + n : Nat) : Rat) = (m : Rat) + (n : Rat) := by grind
  rw [this, Real.ofRat_add]

theorem Real.ofNat_mul (m n : Nat) : Real.ofNat (m * n) = Real.ofNat m * Real.ofNat n := by
  unfold Real.ofNat
  have : ((m * n : Nat) : Rat) = (m : Rat) * (n : Rat) := by grind
  rw [this, Real.ofRat_mul]

theorem Real.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < Real.ofNat n := by
  unfold Real.ofNat
  exact Real.ofRat_lt_ofRat.mpr (by
    have : (0 : Rat) < (n : Rat) := by
      show Rat.blt 0 (n : Rat) = true
      unfold Rat.blt; simp; omega
    exact this)

theorem Real.ofNat_nonneg (n : Nat) : (0 : Real) ≤ Real.ofNat n := by
  cases n with
  | zero => exact Real.le_refl 0
  | succ k => exact Real.le_of_lt (Real.ofNat_pos (Nat.succ_pos k))

theorem Real.exists_nat_inv_lt {ε : Real} (hε : 0 < ε) :
    ∃ N : Nat, 0 < N ∧ (1 : Real) / Real.ofNat N < ε := by
  obtain ⟨M, hM⟩ := Real.archimedean (1 / ε)
  refine ⟨M + 1, Nat.succ_pos M, ?_⟩
  have hM1 : (1 : Real) / ε < Real.ofNat (M + 1) := by
    have hlt : Real.ofNat M < Real.ofNat (M + 1) := by
      rw [Real.ofNat_add]
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.add_lt_add_left h1 (Real.ofNat M)
      rwa [Real.add_zero] at this
    exact Real.lt_trans hM hlt
  have hposN : (0 : Real) < Real.ofNat (M + 1) := Real.ofNat_pos (Nat.succ_pos M)
  have hneN : Real.ofNat (M + 1) ≠ 0 := fun h => by rw [h] at hposN; exact Real.lt_irrefl 0 hposN
  have hneε : ε ≠ 0 := fun h => by rw [h] at hε; exact Real.lt_irrefl 0 hε
  have h1 := Real.mul_lt_mul_of_pos_right hM1 hε
  rw [Real.div_mul_cancel hneε] at h1
  have h2 := Real.mul_lt_mul_of_pos_left h1 (Real.inv_pos hposN)
  rw [Real.mul_one, ← Real.mul_assoc, Real.inv_mul_cancel hneN, Real.one_mul] at h2
  rwa [Real.div_eq_mul_inv, Real.one_mul]

theorem Real.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Real.ofNat m ≤ Real.ofNat n := by
  have h1 : Real.ofNat n = Real.ofNat m + Real.ofNat (n - m) := by
    rw [← Real.ofNat_add, Nat.add_sub_cancel' h]
  rw [h1]
  have hnn := Real.ofNat_nonneg (n - m)
  have h2 := Real.add_le_add_left hnn (Real.ofNat m)
  rwa [Real.add_zero] at h2

theorem rat_inv_half (N : Nat) (hN : 0 < N) :
    (1 : Rat) / (N : Rat) = (1 : Rat) / (2 * (N : Rat)) + (1 : Rat) / (2 * (N : Rat)) := by
  have hNpos : (0 : Rat) < (N : Rat) := by
    show Rat.blt 0 (N : Rat) = true; unfold Rat.blt; simp; omega
  have hN' : (N : Rat) ≠ 0 := by grind
  have h2N : (2 : Rat) * (N : Rat) ≠ 0 := by
    intro h; have := congrArg (fun t => t * ((N : Rat))⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (N : Rat) hN', Rat.mul_one, Rat.zero_mul] at this
    exact absurd this (by decide)
  have hl : ((1 : Rat) / (2 * (N : Rat)) + (1 : Rat) / (2 * (N : Rat))) * (2 * (N : Rat)) = 2 := by
    have : ((1 : Rat) / (2 * (N : Rat)) + (1 : Rat) / (2 * (N : Rat))) * (2 * (N : Rat)) =
        (1 / (2 * (N : Rat))) * (2 * (N : Rat)) + (1 / (2 * (N : Rat))) * (2 * (N : Rat)) := by grind
    rw [this, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ h2N]; grind
  have hr : ((1 : Rat) / (N : Rat)) * (2 * (N : Rat)) = 2 := by
    calc ((1 : Rat) / (N : Rat)) * (2 * (N : Rat))
        = 2 * (((N : Rat))⁻¹ * (N : Rat)) := by rw [Rat.div_def]; grind
      _ = 2 * 1 := by rw [Rat.inv_mul_cancel _ hN']
      _ = 2 := by grind
  have heq := congrArg (fun t => t * (2 * (N : Rat))⁻¹) (hr.trans hl.symm)
  have heq1 : ((1 : Rat) / (N : Rat) * (2 * (N : Rat))) * (2 * (N : Rat))⁻¹ = (1 : Rat) / (N : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 * (N : Rat)) h2N, Rat.mul_one]
  have heq2 : (((1 : Rat) / (2 * (N : Rat)) + (1 : Rat) / (2 * (N : Rat))) * (2 * (N : Rat))) * (2 * (N : Rat))⁻¹ =
      (1 : Rat) / (2 * (N : Rat)) + (1 : Rat) / (2 * (N : Rat)) := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 * (N : Rat)) h2N, Rat.mul_one]
  rw [heq1, heq2] at heq
  exact heq

/-- Every real number can be approximated arbitrarily closely by a rational number. -/
theorem Real.exists_rat_approx (x : Real) {ε : Real} (hε : 0 < ε) :
    ∃ q : Rat, Real.abs (x - Real.ofRat q) < ε := by
  obtain ⟨N, hNpos, hN⟩ := Real.exists_nat_inv_lt hε
  induction x using Quotient.inductionOn with
  | h a =>
    let x0 : Real := Quotient.mk rcauchySetoid a
    obtain ⟨M, hM⟩ := a.isCauchy ((1 : Rat) / (2 * (N : Rat))) (by
      apply rat_div_pos (by decide)
      have hN' : (0 : Rat) < (N : Rat) := by
        show Rat.blt 0 (N : Rat) = true; unfold Rat.blt; simp; omega
      grind)
    refine ⟨a.seq M, ?_⟩
    have hlt_rat : Real.abs (x0 - Real.ofRat (a.seq M)) < Real.ofRat ((1 : Rat) / (N : Rat)) := by
      refine ⟨(1 : Rat) / (2 * (N : Rat)), ?_, M, fun n hn => ?_⟩
      · apply rat_div_pos (by decide)
        have hN' : (0 : Rat) < (N : Rat) := by
          show Rat.blt 0 (N : Rat) = true; unfold Rat.blt; simp; omega
        grind
      · have hd := hM n M hn (Nat.le_refl M)
        change (1 : Rat) / (2 * (N : Rat)) ≤ (1 : Rat) / (N : Rat) + -ratAbs (a.seq n + -a.seq M)
        have hsub : a.seq n + -a.seq M = a.seq n - a.seq M := by grind
        rw [hsub]
        have hhalf := rat_inv_half N hNpos
        grind
    have hrat_eq : Real.ofRat ((1 : Rat) / (N : Rat)) = (1 : Real) / Real.ofNat N := by
      have hneN : Real.ofNat N ≠ 0 := fun h => by
        have := Real.ofNat_pos hNpos; rw [h] at this; exact Real.lt_irrefl 0 this
      have h1 : Real.ofRat ((1 : Rat) / (N : Rat)) * Real.ofNat N = 1 := by
        unfold Real.ofNat
        rw [← Real.ofRat_mul, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel (N : Rat) (by
          intro h; have : (0 : Rat) < (N : Rat) := by show Rat.blt 0 (N : Rat) = true; unfold Rat.blt; simp; omega
          grind)]
        rfl
      have h2 := congrArg (fun t => t * Real.inv (Real.ofNat N)) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel hneN, Real.mul_one, Real.one_mul] at h2
      rw [Real.div_eq_mul_inv, Real.one_mul]
      exact h2
    rw [hrat_eq] at hlt_rat
    exact Real.lt_trans hlt_rat hN

/-- Convergence of a sequence of real numbers. -/
def Real.Tendsto (f : Nat → Real) (L : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Real.abs (f n - L) < ε

/-- Cauchy property for a sequence of real numbers. -/
def Real.IsCauchy (f : Nat → Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Real.abs (f m - f n) < ε

theorem Real.abs_sub_comm (x y : Real) : Real.abs (x - y) = Real.abs (y - x) := by
  have : x - y = -(y - x) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
  rw [this, Real.abs_neg]

theorem Real.abs_sub_le (x y z : Real) : Real.abs (x - z) ≤ Real.abs (x - y) + Real.abs (y - z) := by
  have : x - z = (x - y) + (y - z) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
    calc x + -z = x + (0 + -z) := by rw [Real.zero_add]
      _ = x + ((-y + y) + -z) := by rw [Real.neg_add_cancel]
      _ = (x + -y) + (y + -z) := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-y)]
  rw [this]; exact Real.abs_add_le _ _

theorem Real.half_pos {ε : Real} (hε : 0 < ε) : 0 < ε / 2 :=
  Real.div_pos hε (Real.ofRat_lt_ofRat.mpr (by decide))

theorem Real.add_halves (x : Real) : x / 2 + x / 2 = x := by
  have h2ne : (2 : Real) ≠ 0 := fun h => by
    have : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
    rw [h] at this; exact Real.lt_irrefl 0 this
  have h1 : (x / 2 + x / 2) * 2 = x * 2 := by
    rw [Real.right_distrib, Real.div_mul_cancel h2ne]
    have h2 : (2 : Real) = 1 + 1 := by
      show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
      rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
    rw [h2, Real.left_distrib, Real.mul_one]
  have h2 := congrArg (fun t => t * Real.inv 2) h1
  rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one, Real.mul_one] at h2
  exact h2

/-- Cauchy completeness of `Real`. -/
theorem Real.cauchy_complete {f : Nat → Real} (hf : Real.IsCauchy f) :
    ∃ L : Real, Real.Tendsto f L := by
  have happrox : ∀ n : Nat, ∃ q : Rat, Real.abs (f n - Real.ofRat q) < (1 : Real) / Real.ofNat (n + 1) :=
    fun n => Real.exists_rat_approx (f n) (Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos (Nat.succ_pos n)))
  let qseq : Nat → Rat := fun n => Classical.choose (happrox n)
  have hq : ∀ n : Nat, Real.abs (f n - Real.ofRat (qseq n)) < (1 : Real) / Real.ofNat (n + 1) :=
    fun n => Classical.choose_spec (happrox n)
  have hqCauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → ratAbs (qseq m - qseq n) < ε := by
    intro ε hε
    have hεR : (0 : Real) < Real.ofRat ε := Real.ofRat_lt_ofRat.mpr hε
    have hε3 : (0 : Real) < Real.ofRat ε / 3 := Real.div_pos hεR (Real.ofRat_lt_ofRat.mpr (by decide))
    obtain ⟨N1, hN1⟩ := hf (Real.ofRat ε / 3) hε3
    obtain ⟨N2, _, hN2⟩ := Real.exists_nat_inv_lt hε3
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv_mono : ∀ k, N2 ≤ k → (1 : Real) / Real.ofNat (k + 1) < Real.ofRat ε / 3 := by
      intro k hk
      have hposk : (0 : Real) < Real.ofNat (k + 1) := Real.ofNat_pos (Nat.succ_pos k)
      have hpos2 : (0 : Real) < Real.ofNat N2 := by
        cases N2 with
        | zero =>
          -- impossible since hN2 : 1 / 0 < ε/3? Wait, we got 0 < N2 from exists_nat_inv_lt!
          exfalso; exact Nat.not_lt_zero 0 (by omega)
        | succ _ => exact Real.ofNat_pos (Nat.succ_pos _)
      have hle : Real.ofNat N2 ≤ Real.ofNat (k + 1) := Real.ofNat_le_ofNat (by omega)
      have hdiv_le : (1 : Real) / Real.ofNat (k + 1) ≤ (1 : Real) / Real.ofNat N2 := by
        rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul, Real.one_mul]
        have hne1 : Real.ofNat (k + 1) ≠ 0 := fun h => by rw [h] at hposk; exact Real.lt_irrefl 0 hposk
        have hne2 : Real.ofNat N2 ≠ 0 := fun h => by rw [h] at hpos2; exact Real.lt_irrefl 0 hpos2
        have s1 := Real.mul_le_mul_of_nonneg_right hle (Real.le_of_lt (Real.inv_pos hposk))
        rw [Real.mul_inv_cancel hne1] at s1
        have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hpos2))
        rw [← Real.mul_assoc, Real.inv_mul_cancel hne2, Real.one_mul, Real.mul_one] at s2
        exact s2
      exact Real.lt_of_le_of_lt hdiv_le hN2
    have e1 : Real.abs (Real.ofRat (qseq m) - f m) < Real.ofRat ε / 3 := by
      rw [Real.abs_sub_comm]; exact Real.lt_trans (hq m) (hinv_mono m hm2)
    have e2 : Real.abs (f m - f n) < Real.ofRat ε / 3 := hN1 m n hm1 hn1
    have e3 : Real.abs (f n - Real.ofRat (qseq n)) < Real.ofRat ε / 3 :=
      Real.lt_trans (hq n) (hinv_mono n hn2)
    have htri1 := Real.abs_sub_le (Real.ofRat (qseq m)) (f m) (Real.ofRat (qseq n))
    have htri2 := Real.abs_sub_le (f m) (f n) (Real.ofRat (qseq n))
    have hsum : Real.ofRat ε / 3 + (Real.ofRat ε / 3 + Real.ofRat ε / 3) = Real.ofRat ε := by
      have h3ne : (3 : Real) ≠ 0 := fun h => by
        have : (0 : Real) < 3 := Real.ofRat_lt_ofRat.mpr (by decide)
        rw [h] at this; exact Real.lt_irrefl 0 this
      have h3eq : (3 : Real) = 1 + (1 + 1) := by
        show Real.ofRat 3 = Real.ofRat 1 + (Real.ofRat 1 + Real.ofRat 1)
        rw [← Real.ofRat_add, ← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
      have hl : (Real.ofRat ε / 3 + (Real.ofRat ε / 3 + Real.ofRat ε / 3)) * 3 = Real.ofRat ε * 3 := by
        rw [Real.right_distrib, Real.right_distrib, Real.div_mul_cancel h3ne, h3eq,
            Real.left_distrib, Real.left_distrib, Real.mul_one]
      have h2 := congrArg (fun t => t * Real.inv 3) hl
      rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h3ne, Real.mul_one, Real.mul_one] at h2
      exact h2
    have hltR : Real.abs (Real.ofRat (qseq m) - Real.ofRat (qseq n)) < Real.ofRat ε := by
      have hstep := Real.le_trans htri1 (Real.add_le_add_left htri2 _)
      have hlt' := Real.add_lt_add e1 (Real.add_lt_add e2 e3)
      rw [hsum] at hlt'
      exact Real.lt_of_le_of_lt hstep hlt'
    rw [← Real.ofRat_sub] at hltR
    have habs_rat : Real.abs (Real.ofRat (qseq m - qseq n)) = Real.ofRat (ratAbs (qseq m - qseq n)) :=
      Quotient.sound fun δ hδ => ⟨0, fun _ _ => by
        change ratAbs (ratAbs (qseq m - qseq n) - ratAbs (qseq m - qseq n)) < δ
        rw [Rat.sub_self, ratAbs_zero]; exact hδ⟩
    rw [habs_rat] at hltR
    exact Real.ofRat_lt_ofRat.mp hltR
  let c : RCauchy := ⟨qseq, hqCauchy⟩
  let L : Real := Quotient.mk rcauchySetoid c
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N1, hN1pos, hN1⟩ := Real.exists_nat_inv_lt (Real.half_pos hε)
  have hεr : (0 : Rat) < (1 : Rat) / (2 * (N1 : Rat)) := by
    apply rat_div_pos (by decide)
    have : (0 : Rat) < (N1 : Rat) := by show Rat.blt 0 (N1 : Rat) = true; unfold Rat.blt; simp; omega
    grind
  obtain ⟨N2, hN2⟩ := hqCauchy ((1 : Rat) / (2 * (N1 : Rat))) hεr
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : Real.abs (f n - Real.ofRat (qseq n)) < ε / 2 := by
    have hposk : (0 : Real) < Real.ofNat (n + 1) := Real.ofNat_pos (Nat.succ_pos n)
    have hpos1 : (0 : Real) < Real.ofNat N1 := Real.ofNat_pos hN1pos
    have hle : Real.ofNat N1 ≤ Real.ofNat (n + 1) := Real.ofNat_le_ofNat (by omega)
    have hdiv_le : (1 : Real) / Real.ofNat (n + 1) ≤ (1 : Real) / Real.ofNat N1 := by
      rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul, Real.one_mul]
      have hne1 : Real.ofNat (n + 1) ≠ 0 := fun h => by rw [h] at hposk; exact Real.lt_irrefl 0 hposk
      have hne2 : Real.ofNat N1 ≠ 0 := fun h => by rw [h] at hpos1; exact Real.lt_irrefl 0 hpos1
      have s1 := Real.mul_le_mul_of_nonneg_right hle (Real.le_of_lt (Real.inv_pos hposk))
      rw [Real.mul_inv_cancel hne1] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hpos1))
      rw [← Real.mul_assoc, Real.inv_mul_cancel hne2, Real.one_mul, Real.mul_one] at s2
      exact s2
    exact Real.lt_trans (hq n) (Real.lt_of_le_of_lt hdiv_le hN1)
  have h2 : Real.abs (Real.ofRat (qseq n) - L) < ε / 2 := by
    have hlt_rat : Real.abs (Real.ofRat (qseq n) - L) < Real.ofRat ((1 : Rat) / (N1 : Rat)) := by
      refine ⟨(1 : Rat) / (2 * (N1 : Rat)), hεr, N2, fun m hm => ?_⟩
      have hd := hN2 n m hn2 hm
      change (1 : Rat) / (2 * (N1 : Rat)) ≤ (1 : Rat) / (N1 : Rat) + -ratAbs (qseq n + -qseq m)
      have hsub : qseq n + -qseq m = qseq n - qseq m := by grind
      rw [hsub]
      have hhalf := rat_inv_half N1 hN1pos
      grind
    have hrat_eq : Real.ofRat ((1 : Rat) / (N1 : Rat)) = (1 : Real) / Real.ofNat N1 := by
      have hneN : Real.ofNat N1 ≠ 0 := fun h => by
        have := Real.ofNat_pos hN1pos; rw [h] at this; exact Real.lt_irrefl 0 this
      have h1' : Real.ofRat ((1 : Rat) / (N1 : Rat)) * Real.ofNat N1 = 1 := by
        unfold Real.ofNat
        rw [← Real.ofRat_mul, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel (N1 : Rat) (by
          intro h; have : (0 : Rat) < (N1 : Rat) := by show Rat.blt 0 (N1 : Rat) = true; unfold Rat.blt; simp; omega
          grind)]
        rfl
      have h2' := congrArg (fun t => t * Real.inv (Real.ofNat N1)) h1'
      rw [Real.mul_assoc, Real.mul_inv_cancel hneN, Real.mul_one, Real.one_mul] at h2'
      rw [Real.div_eq_mul_inv, Real.one_mul]
      exact h2'
    rw [hrat_eq] at hlt_rat
    exact Real.lt_trans hlt_rat hN1
  have htri := Real.abs_sub_le (f n) (Real.ofRat (qseq n)) L
  have hsum := Real.add_lt_add h1 h2
  rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt htri hsum

/-! ### Basic Limit Lemmas, Bisection, and `Real.sqrt` -/

theorem Real.tendsto_unique {f : Nat → Real} {L₁ L₂ : Real}
    (h1 : Real.Tendsto f L₁) (h2 : Real.Tendsto f L₂) : L₁ = L₂ := by
  by_cases h : L₁ = L₂
  · exact h
  · exfalso
    have hpos : 0 < Real.abs (L₁ - L₂) := by
      have hne : L₁ - L₂ ≠ 0 := fun hz => h (by
        have h1' := congrArg (fun t => t + L₂) hz
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at h1'
        exact h1')
      rcases Real.lt_trichotomy (L₁ - L₂) 0 with hlt | heq | hgt
      · rw [Real.abs_of_neg hlt]
        have := Real.neg_lt_neg hlt
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h0] at this
      · exact absurd heq hne
      · rw [Real.abs_of_nonneg (Real.le_of_lt hgt)]; exact hgt
    obtain ⟨N1, hN1⟩ := h1 (Real.abs (L₁ - L₂) / 2) (Real.half_pos hpos)
    obtain ⟨N2, hN2⟩ := h2 (Real.abs (L₁ - L₂) / 2) (Real.half_pos hpos)
    let N := max N1 N2
    have e1 := hN1 N (Nat.le_max_left _ _)
    have e2 := hN2 N (Nat.le_max_right _ _)
    have htri := Real.abs_sub_le L₁ (f N) L₂
    rw [Real.abs_sub_comm L₁ (f N)] at htri
    have hsum := Real.add_lt_add e1 e2
    rw [Real.add_halves] at hsum
    exact Real.lt_irrefl _ (Real.lt_of_le_of_lt htri hsum)

theorem Real.tendsto_le {f g : Nat → Real} {L₁ L₂ : Real}
    (hf : Real.Tendsto f L₁) (hg : Real.Tendsto g L₂) (hle : ∀ n, f n ≤ g n) : L₁ ≤ L₂ := by
  apply Classical.byContradiction
  intro hnot
  have hlt : L₂ < L₁ := Real.not_le.mp hnot
  have hpos : 0 < L₁ - L₂ := Real.sub_pos.mpr hlt
  obtain ⟨N1, hN1⟩ := hf ((L₁ - L₂) / 2) (Real.half_pos hpos)
  obtain ⟨N2, hN2⟩ := hg ((L₁ - L₂) / 2) (Real.half_pos hpos)
  let N := max N1 N2
  have e1 := Real.abs_le.mp (Real.le_of_lt (hN1 N (Nat.le_max_left _ _)))
  have e2 := Real.abs_le.mp (Real.le_of_lt (hN2 N (Nat.le_max_right _ _)))
  -- f N - L1 ≥ -(L1-L2)/2 and g N - L2 ≤ (L1-L2)/2, contradiction with strictness
  have s1 : Real.abs (f N - L₁) < (L₁ - L₂) / 2 := hN1 N (Nat.le_max_left _ _)
  have s2 : Real.abs (g N - L₂) < (L₁ - L₂) / 2 := hN2 N (Nat.le_max_right _ _)
  have hdiff : L₁ - L₂ ≤ (L₁ - f N) + (g N - L₂) := by
    have hfg : 0 ≤ g N - f N := Real.sub_nonneg.mpr (hle N)
    have heq : (L₁ - f N) + (g N - L₂) = (L₁ - L₂) + (g N - f N) := by
      simp only [Real.sub_eq_add_neg]
      rw [Real.add_assoc, Real.add_comm (-f N), Real.add_assoc (g N) (-L₂),
          Real.add_comm (-L₂) (-f N), ← Real.add_assoc (g N) (-f N),
          Real.add_comm (g N + -f N) (-L₂), ← Real.add_assoc]
    rw [heq]
    have := Real.add_le_add_left hfg (L₁ - L₂)
    rwa [Real.add_zero] at this
  have h1 : L₁ - f N ≤ Real.abs (f N - L₁) := by
    rw [Real.abs_sub_comm]; exact Real.le_abs_self _
  have h2 : g N - L₂ ≤ Real.abs (g N - L₂) := Real.le_abs_self _
  have hsum : (L₁ - f N) + (g N - L₂) < L₁ - L₂ := by
    have := Real.add_lt_add (Real.lt_of_le_of_lt h1 s1) (Real.lt_of_le_of_lt h2 s2)
    rwa [Real.add_halves] at this
  exact Real.lt_irrefl _ (Real.lt_of_le_of_lt hdiff hsum)

theorem Real.pow_two_inv_tendsto_zero :
    Real.Tendsto (fun n => (1 : Real) / Real.ofNat (2 ^ n)) 0 := by
  intro ε hε
  obtain ⟨N, hNpos, hN⟩ := Real.exists_nat_inv_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.sub_zero]
  have h2n_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hpos : (0 : Real) < (1 : Real) / Real.ofNat (2 ^ n) :=
    Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos h2n_pos)
  rw [Real.abs_of_nonneg (Real.le_of_lt hpos)]
  have hle_nat : N ≤ 2 ^ n := by
    have hpow : ∀ k : Nat, k < 2 ^ k := by
      intro k; induction k with
      | zero => decide
      | succ k ih =>
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
    exact Nat.le_trans hn (Nat.le_of_lt (hpow n))
  have hle : Real.ofNat N ≤ Real.ofNat (2 ^ n) := Real.ofNat_le_ofNat hle_nat
  have hpos1 : (0 : Real) < Real.ofNat N := Real.ofNat_pos hNpos
  have hpos2 : (0 : Real) < Real.ofNat (2 ^ n) := Real.ofNat_pos h2n_pos
  have hne1 : Real.ofNat N ≠ 0 := fun h => by rw [h] at hpos1; exact Real.lt_irrefl 0 hpos1
  have hne2 : Real.ofNat (2 ^ n) ≠ 0 := fun h => by rw [h] at hpos2; exact Real.lt_irrefl 0 hpos2
  have hdiv_le : (1 : Real) / Real.ofNat (2 ^ n) ≤ (1 : Real) / Real.ofNat N := by
    rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul, Real.one_mul]
    have s1 := Real.mul_le_mul_of_nonneg_right hle (Real.le_of_lt (Real.inv_pos hpos2))
    rw [Real.mul_inv_cancel hne2] at s1
    have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hpos1))
    rw [← Real.mul_assoc, Real.inv_mul_cancel hne1, Real.one_mul, Real.mul_one] at s2
    exact s2
  exact Real.lt_of_le_of_lt hdiv_le hN

open Classical in
/-- Bisection: given `a ≤ b` and a predicate `P` with `P a` and `¬ P b`,
there is a nested sequence of intervals `[lo n, hi n]` of width `(b - a) / 2^n`
converging to a common limit `c ∈ [a, b]` with `P (lo n)` and `¬ P (hi n)` for all `n`. -/
theorem Real.bisect (P : Real → Prop) {a b : Real} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ lo hi : Nat → Real, ∃ c : Real,
      (∀ n, a ≤ lo n ∧ lo n ≤ hi n ∧ hi n ≤ b) ∧
      (∀ n, P (lo n) ∧ ¬ P (hi n)) ∧
      (∀ n, hi n - lo n = (b - a) / Real.ofNat (2 ^ n)) ∧
      Real.Tendsto lo c ∧ Real.Tendsto hi c ∧ a ≤ c ∧ c ≤ b := by
  let step : Real × Real → Real × Real := fun p =>
    let mid := (p.1 + p.2) / 2
    if P mid then (mid, p.2) else (p.1, mid)
  let seq : Nat → Real × Real := fun n => Nat.rec (a, b) (fun _ p => step p) n
  let lo : Nat → Real := fun n => (seq n).1
  let hi : Nat → Real := fun n => (seq n).2
  have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
  have hmid_le : ∀ x y : Real, x ≤ y → x ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ y := by
    intro x y hxy
    have hx : (x + x) / 2 = x := by
      have : x + x = x * 2 := by
        have h2 : (2 : Real) = 1 + 1 := by
          show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
          rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
        rw [h2, Real.left_distrib, Real.mul_one]
      rw [this, Real.mul_div_cancel h2ne]
    have hy : (y + y) / 2 = y := by
      have : y + y = y * 2 := by
        have h2 : (2 : Real) = 1 + 1 := by
          show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
          rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
        rw [h2, Real.left_distrib, Real.mul_one]
      rw [this, Real.mul_div_cancel h2ne]
    constructor
    · have h1 := Real.mul_le_mul_of_nonneg_right (Real.add_le_add_left hxy x) (Real.le_of_lt (Real.inv_pos h2pos))
      rw [← Real.div_eq_mul_inv, ← Real.div_eq_mul_inv, hx] at h1; exact h1
    · have h1 := Real.mul_le_mul_of_nonneg_right (Real.add_le_add_right hxy y) (Real.le_of_lt (Real.inv_pos h2pos))
      rw [← Real.div_eq_mul_inv, ← Real.div_eq_mul_inv, hy] at h1; exact h1
  have hinv : ∀ n, (a ≤ lo n ∧ lo n ≤ hi n ∧ hi n ≤ b) ∧ (P (lo n) ∧ ¬ P (hi n)) ∧
      hi n - lo n = (b - a) / Real.ofNat (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨Real.le_refl a, hab, Real.le_refl b⟩, ⟨ha, hb⟩, ?_⟩
      change b - a = (b - a) / (1 : Real)
      rw [Real.div_eq_mul_inv]
      have h1inv : Real.inv 1 = 1 := by
        have := Real.mul_inv_cancel (Real.zero_ne_one.symm)
        rwa [Real.one_mul] at this
      rw [h1inv, Real.mul_one]
    | succ n ih =>
      obtain ⟨⟨hal, hlh, hhb⟩, ⟨hPl, hPh⟩, hdiff⟩ := ih
      have hm := hmid_le (lo n) (hi n) hlh
      have hhalf_sub1 : hi n - (lo n + hi n) / 2 = (hi n - lo n) / 2 := by
        have h1 : (hi n - (lo n + hi n) / 2) * 2 = hi n - lo n := by
          rw [Real.sub_mul, Real.div_mul_cancel h2ne]
          have h2 : (2 : Real) = 1 + 1 := by
            show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
            rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
          rw [h2, Real.left_distrib, Real.mul_one, Real.sub_eq_add_neg, Real.neg_add]
          calc (hi n + hi n) + (-lo n + -hi n)
              = (hi n + hi n) + (-hi n + -lo n) := by rw [Real.add_comm (-lo n) (-hi n)]
            _ = hi n + (hi n + (-hi n + -lo n)) := Real.add_assoc _ _ _
            _ = hi n + ((hi n + -hi n) + -lo n) := by rw [Real.add_assoc (hi n) (-hi n) (-lo n)]
            _ = hi n + (0 + -lo n) := by rw [Real.add_neg_cancel]
            _ = hi n - lo n := by rw [Real.zero_add, ← Real.sub_eq_add_neg]
        have h2 := congrArg (fun t => t * Real.inv 2) h1
        rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at h2
        exact h2
      have hhalf_sub2 : (lo n + hi n) / 2 - lo n = (hi n - lo n) / 2 := by
        have h1 : ((lo n + hi n) / 2 - lo n) * 2 = hi n - lo n := by
          rw [Real.sub_mul, Real.div_mul_cancel h2ne]
          have h2 : (2 : Real) = 1 + 1 := by
            show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
            rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
          rw [h2, Real.left_distrib, Real.mul_one, Real.sub_eq_add_neg, Real.neg_add,
              Real.add_comm (lo n) (hi n), Real.add_assoc, ← Real.add_assoc (lo n),
              Real.add_neg_cancel, Real.zero_add, ← Real.sub_eq_add_neg]
        have h2 := congrArg (fun t => t * Real.inv 2) h1
        rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at h2
        exact h2
      have hdiv2 : ((b - a) / Real.ofNat (2 ^ n)) / 2 = (b - a) / Real.ofNat (2 ^ (n + 1)) := by
        have hpow : Real.ofNat (2 ^ (n + 1)) = Real.ofNat (2 ^ n) * 2 := by
          rw [Nat.pow_succ, Real.ofNat_mul]; rfl
        have hne1 : Real.ofNat (2 ^ n) ≠ 0 := fun h => by
          have := Real.ofNat_pos (Nat.pow_pos (a := 2) (n := n) (by decide))
          rw [h] at this; exact Real.lt_irrefl 0 this
        have hne3 : Real.ofNat (2 ^ (n + 1)) ≠ 0 := fun h => by
          have := Real.ofNat_pos (Nat.pow_pos (a := 2) (n := n + 1) (by decide))
          rw [h] at this; exact Real.lt_irrefl 0 this
        have h1 : (((b - a) / Real.ofNat (2 ^ n)) / 2) * Real.ofNat (2 ^ (n + 1)) = b - a := by
          rw [hpow, Real.mul_comm (Real.ofNat (2 ^ n)) 2, ← Real.mul_assoc,
              Real.div_mul_cancel h2ne, Real.div_mul_cancel hne1]
        have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (2 ^ (n + 1)))) h1
        rw [Real.mul_assoc, Real.mul_inv_cancel hne3, Real.mul_one] at h2
        exact h2
      change (a ≤ (step (seq n)).1 ∧ (step (seq n)).1 ≤ (step (seq n)).2 ∧ (step (seq n)).2 ≤ b) ∧
        (P (step (seq n)).1 ∧ ¬ P (step (seq n)).2) ∧
        (step (seq n)).2 - (step (seq n)).1 = (b - a) / Real.ofNat (2 ^ (n + 1))
      dsimp only [step]
      by_cases hPm : P ((lo n + hi n) / 2)
      · change (a ≤ (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 ∧
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 ≤
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2 ∧
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2 ≤ b) ∧
          (P (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 ∧
          ¬ P (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2) ∧
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2 -
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 =
          (b - a) / Real.ofNat (2 ^ (n + 1))
        have hite : (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)) =
            ((lo n + hi n) / 2, hi n) := by split; rfl; contradiction
        rw [hite]
        exact ⟨⟨Real.le_trans hal hm.1, hm.2, hhb⟩, ⟨hPm, hPh⟩, by rw [hhalf_sub1, hdiff, hdiv2]⟩
      · change (a ≤ (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 ∧
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 ≤
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2 ∧
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2 ≤ b) ∧
          (P (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 ∧
          ¬ P (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2) ∧
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).2 -
          (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)).1 =
          (b - a) / Real.ofNat (2 ^ (n + 1))
        have hite : (if P ((lo n + hi n) / 2) then ((lo n + hi n) / 2, hi n) else (lo n, (lo n + hi n) / 2)) =
            (lo n, (lo n + hi n) / 2) := by split; contradiction; rfl
        rw [hite]
        exact ⟨⟨hal, hm.1, Real.le_trans hm.2 hhb⟩, ⟨hPl, hPm⟩, by rw [hhalf_sub2, hdiff, hdiv2]⟩
  have hmono_lo : ∀ m n, m ≤ n → lo m ≤ lo n := by
    intro m n hmn
    induction hmn with
    | refl => exact Real.le_refl _
    | step _ ih =>
      rename_i k _
      have hlh := (hinv k).1.2.1
      have hm := hmid_le (lo k) (hi k) hlh
      have hstep : lo k ≤ lo (k + 1) := by
        change lo k ≤ (step (seq k)).1
        dsimp only [step]
        split
        · exact hm.1
        · exact Real.le_refl _
      exact Real.le_trans ih hstep
  have hmono_hi : ∀ m n, m ≤ n → hi n ≤ hi m := by
    intro m n hmn
    induction hmn with
    | refl => exact Real.le_refl _
    | step _ ih =>
      rename_i k _
      have hlh := (hinv k).1.2.1
      have hm := hmid_le (lo k) (hi k) hlh
      have hstep : hi (k + 1) ≤ hi k := by
        change (step (seq k)).2 ≤ hi k
        dsimp only [step]
        split
        · exact Real.le_refl _
        · exact hm.2
      exact Real.le_trans hstep ih
  -- `lo` is Cauchy because for `N ≤ m, n`, `lo m, lo n ∈ [lo N, hi N]`
  have hlo_cauchy : Real.IsCauchy lo := by
    intro ε hε
    have hba_nn : 0 ≤ b - a := Real.sub_nonneg.mpr hab
    have hba1 : 0 < (b - a) + 1 := by
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.add_lt_add_left h1 (b - a)
      rw [Real.add_zero] at this
      exact Real.lt_of_le_of_lt hba_nn this
    obtain ⟨N, hN⟩ := Real.pow_two_inv_tendsto_zero (ε / ((b - a) + 1)) (Real.div_pos hε hba1)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hlm : lo N ≤ lo m ∧ lo m ≤ hi N :=
      ⟨hmono_lo N m hm, Real.le_trans (hinv m).1.2.1 (hmono_hi N m hm)⟩
    have hln : lo N ≤ lo n ∧ lo n ≤ hi N :=
      ⟨hmono_lo N n hn, Real.le_trans (hinv n).1.2.1 (hmono_hi N n hn)⟩
    have hdiff_le : Real.abs (lo m - lo n) ≤ hi N - lo N := by
      rw [Real.abs_le]
      constructor
      · have h1 : lo n - hi N ≤ 0 := by
          have := Real.sub_nonneg.mpr hln.2
          have := Real.neg_le_neg this
          have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h0] at this
          have heq : -(hi N - lo n) = lo n - hi N := by
            rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
          rwa [heq] at this
        have h2 : lo N ≤ lo m := hlm.1
        have h3 := Real.add_le_add h2 h1
        rw [Real.add_zero] at h3
        have heq1 : -(hi N - lo N) = lo N - hi N := by
          rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
        rw [heq1]
        have h4 : lo N - hi N = lo N + (lo n - hi N) - lo n := by
          simp only [Real.sub_eq_add_neg]
          calc lo N + -hi N = lo N + ((lo n + -lo n) + -hi N) := by rw [Real.add_neg_cancel, Real.zero_add]
            _ = (lo N + (lo n + -hi N)) + -lo n := by
              rw [Real.add_assoc, Real.add_assoc, Real.add_assoc, Real.add_comm (-lo n) (-hi N)]
        rw [h4]
        exact Real.add_le_add_right h3 (-lo n)
      · have h1 := hlm.2
        have h2 := Real.neg_le_neg hln.1
        exact Real.add_le_add h1 h2
    have hN' := hN N (Nat.le_refl N)
    rw [Real.sub_zero] at hN'
    have hpos_inv : (0 : Real) < (1 : Real) / Real.ofNat (2 ^ N) :=
      Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos (Nat.pow_pos (by decide)))
    rw [Real.abs_of_nonneg (Real.le_of_lt hpos_inv)] at hN'
    have hwidth_lt : hi N - lo N < ε := by
      rw [(hinv N).2.2]
      have hba_le : b - a ≤ (b - a) + 1 := by
        have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
        have := Real.add_le_add_left h1 (b - a); rwa [Real.add_zero] at this
      have h1 : (b - a) / Real.ofNat (2 ^ N) = (b - a) * ((1 : Real) / Real.ofNat (2 ^ N)) := by
        rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul]
      rw [h1]
      have s1 := Real.mul_le_mul_of_nonneg_right hba_le (Real.le_of_lt hpos_inv)
      have s2 := Real.mul_lt_mul_of_pos_left hN' hba1
      have hne_ba : (b - a) + 1 ≠ 0 := fun h => by rw [h] at hba1; exact Real.lt_irrefl 0 hba1
      have hsimp : ((b - a) + 1) * (ε / ((b - a) + 1)) = ε := by
        rw [Real.mul_comm, Real.div_mul_cancel hne_ba]
      rw [hsimp] at s2
      exact Real.lt_of_le_of_lt s1 s2
    exact Real.lt_of_le_of_lt hdiff_le hwidth_lt
  obtain ⟨c, hc_lo⟩ := Real.cauchy_complete hlo_cauchy
  have hc_hi : Real.Tendsto hi c := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hc_lo (ε / 2) (Real.half_pos hε)
    have hba_nn : 0 ≤ b - a := Real.sub_nonneg.mpr hab
    have hba1 : 0 < (b - a) + 1 := by
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.add_lt_add_left h1 (b - a)
      rw [Real.add_zero] at this
      exact Real.lt_of_le_of_lt hba_nn this
    obtain ⟨N2, hN2⟩ := Real.pow_two_inv_tendsto_zero ((ε / 2) / ((b - a) + 1))
      (Real.div_pos (Real.half_pos hε) hba1)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have e1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have htri := Real.abs_sub_le (hi n) (lo n) c
    have hpos_inv : (0 : Real) < (1 : Real) / Real.ofNat (2 ^ n) :=
      Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos (Nat.pow_pos (by decide)))
    have hN2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [Real.sub_zero, Real.abs_of_nonneg (Real.le_of_lt hpos_inv)] at hN2'
    have e2 : Real.abs (hi n - lo n) < ε / 2 := by
      rw [Real.abs_of_nonneg (Real.sub_nonneg.mpr (hinv n).1.2.1), (hinv n).2.2]
      have hba_le : b - a ≤ (b - a) + 1 := by
        have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
        have := Real.add_le_add_left h1 (b - a); rwa [Real.add_zero] at this
      have h1 : (b - a) / Real.ofNat (2 ^ n) = (b - a) * ((1 : Real) / Real.ofNat (2 ^ n)) := by
        rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul]
      rw [h1]
      have s1 := Real.mul_le_mul_of_nonneg_right hba_le (Real.le_of_lt hpos_inv)
      have s2 := Real.mul_lt_mul_of_pos_left hN2' hba1
      have hne_ba : (b - a) + 1 ≠ 0 := fun h => by rw [h] at hba1; exact Real.lt_irrefl 0 hba1
      have hsimp : ((b - a) + 1) * ((ε / 2) / ((b - a) + 1)) = ε / 2 := by
        rw [Real.mul_comm, Real.div_mul_cancel hne_ba]
      rw [hsimp] at s2
      exact Real.lt_of_le_of_lt s1 s2
    have hsum := Real.add_lt_add e2 e1
    rw [Real.add_halves] at hsum
    exact Real.lt_of_le_of_lt htri hsum
  have hconst_tendsto : ∀ x : Real, Real.Tendsto (fun _ => x) x := fun x ε hε =>
    ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩
  have hac : a ≤ c := Real.tendsto_le (hconst_tendsto a) hc_lo (fun n => (hinv n).1.1)
  have hcb : c ≤ b := Real.tendsto_le hc_hi (hconst_tendsto b) (fun n => (hinv n).1.2.2)
  exact ⟨lo, hi, c, fun n => (hinv n).1, fun n => (hinv n).2.1, fun n => (hinv n).2.2, hc_lo, hc_hi, hac, hcb⟩

/-- Existence of a nonnegative square root for every `x ≥ 0`. -/
theorem Real.exists_sqrt {x : Real} (hx : 0 ≤ x) :
    ∃ r : Real, 0 ≤ r ∧ r * r = x := by
  have h01 : (0 : Real) ≤ x + 1 := by
    have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
    have := Real.add_le_add hx h1; rwa [Real.add_zero] at this
  have hP0 : (0 : Real) * 0 ≤ x := by rw [Real.mul_zero]; exact hx
  have hPb : ¬ ((x + 1) * (x + 1) ≤ x) := by
    rw [Real.not_le]
    have hsq : (x + 1) * (x + 1) = (x * x + x) + (x + 1) := by
      rw [Real.left_distrib, Real.right_distrib, Real.right_distrib, Real.mul_one, Real.one_mul, Real.mul_one, Real.add_assoc]
    rw [hsq]
    have hxx : 0 ≤ x * x := Real.mul_nonneg hx hx
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2 : x < x + 1 := by have := Real.add_lt_add_left h1 x; rwa [Real.add_zero] at this
    have h3 : 0 ≤ x * x + x := by have := Real.add_le_add hxx hx; rwa [Real.add_zero] at this
    have h5 : 0 + x < (x * x + x) + (x + 1) := by
      have s1 := Real.add_le_add_right h3 x
      have s2 := Real.add_lt_add_left h2 (x * x + x)
      exact Real.lt_of_le_of_lt s1 s2
    rwa [Real.zero_add] at h5
  obtain ⟨lo, hi, r, hbounds, hP, _, hlo, hhi, h0r, _⟩ :=
    Real.bisect (fun t => t * t ≤ x) h01 hP0 hPb
  refine ⟨r, h0r, ?_⟩
  -- Prove `r * r = x` by showing `lo n * lo n → r * r` and `hi n * hi n → r * r`
  have hsq_tendsto : ∀ (f : Nat → Real), (∀ n, 0 ≤ f n ∧ f n ≤ x + 1) →
      Real.Tendsto f r → Real.Tendsto (fun n => f n * f n) (r * r) := by
    intro f hfb hf ε hε
    have hB : 0 < (x + 1) + r + 1 := by
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have s1 := Real.add_le_add h01 h0r
      rw [Real.add_zero] at s1
      have s2 := Real.add_lt_add_left h1 ((x + 1) + r)
      rw [Real.add_zero] at s2
      exact Real.lt_of_le_of_lt s1 s2
    obtain ⟨N, hN⟩ := hf (ε / ((x + 1) + r + 1)) (Real.div_pos hε hB)
    refine ⟨N, fun n hn => ?_⟩
    have heq : f n * f n - r * r = (f n - r) * (f n + r) := by
      rw [Real.sub_mul, Real.left_distrib, Real.left_distrib, Real.mul_comm r (f n),
          Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add]
      calc f n * f n + -(r * r)
          = f n * f n + ((f n * r + -(f n * r)) + -(r * r)) := by rw [Real.add_neg_cancel, Real.zero_add]
        _ = (f n * f n + f n * r) + (-(f n * r) + -(r * r)) := by
          rw [Real.add_assoc, Real.add_assoc]
    rw [heq, Real.abs_mul]
    have hfnr_nn : 0 ≤ f n + r := by
      have := Real.add_le_add (hfb n).1 h0r; rwa [Real.add_zero] at this
    rw [Real.abs_of_nonneg hfnr_nn]
    have hfnr_le : f n + r ≤ (x + 1) + r + 1 := by
      have s1 := Real.add_le_add_right (hfb n).2 r
      have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have s2 := Real.add_le_add_left h1 ((x + 1) + r); rw [Real.add_zero] at s2
      exact Real.le_trans s1 s2
    have h1 := Real.mul_le_mul_of_nonneg_left hfnr_le (Real.abs_nonneg (f n - r))
    have h2 := Real.mul_lt_mul_of_pos_right (hN n hn) hB
    have hneB : (x + 1) + r + 1 ≠ 0 := fun h => by rw [h] at hB; exact Real.lt_irrefl 0 hB
    rw [Real.div_mul_cancel hneB] at h2
    exact Real.lt_of_le_of_lt h1 h2
  have hconst_x : Real.Tendsto (fun _ => x) x := fun ε hε =>
    ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩
  have hle1 : r * r ≤ x :=
    Real.tendsto_le (hsq_tendsto lo (fun n => ⟨(hbounds n).1, Real.le_trans (hbounds n).2.1 (hbounds n).2.2⟩) hlo)
      hconst_x (fun n => (hP n).1)
  have hle2 : x ≤ r * r :=
    Real.tendsto_le hconst_x
      (hsq_tendsto hi (fun n => ⟨Real.le_trans (hbounds n).1 (hbounds n).2.1, (hbounds n).2.2⟩) hhi)
      (fun n => Real.le_of_lt (Real.not_le.mp (hP n).2))
  exact Real.le_antisymm hle1 hle2

open Classical in
noncomputable def Real.sqrt (x : Real) : Real :=
  if h : 0 ≤ x then Classical.choose (Real.exists_sqrt h) else 0

theorem Real.sqrt_nonneg (x : Real) : 0 ≤ Real.sqrt x := by
  unfold Real.sqrt; split
  · rename_i h; exact (Classical.choose_spec (Real.exists_sqrt h)).1
  · exact Real.le_refl 0

theorem Real.sqrt_sq {x : Real} (hx : 0 ≤ x) : Real.sqrt x * Real.sqrt x = x := by
  unfold Real.sqrt; simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec (Real.exists_sqrt hx)).2

theorem Real.sqrt_eq_of_sq {x r : Real} (hr : 0 ≤ r) (hsq : r * r = x) : Real.sqrt x = r := by
  have hx : 0 ≤ x := by rw [← hsq]; exact Real.mul_nonneg hr hr
  have hs := Real.sqrt_sq hx
  have hs0 := Real.sqrt_nonneg x
  rcases Real.lt_trichotomy (Real.sqrt x) r with hlt | heq | hgt
  · exfalso
    have s1 := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hlt) hs0
    have s2 := Real.mul_lt_mul_of_pos_left hlt (Real.lt_of_le_of_lt hs0 hlt)
    have s3 := Real.lt_of_le_of_lt s1 s2
    rw [hs, hsq] at s3; exact Real.lt_irrefl x s3
  · exact heq
  · exfalso
    have s1 := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hgt) hr
    have s2 := Real.mul_lt_mul_of_pos_left hgt (Real.lt_of_le_of_lt hr hgt)
    have s3 := Real.lt_of_le_of_lt s1 s2
    rw [hs, hsq] at s3; exact Real.lt_irrefl x s3

theorem Real.sqrt_mul {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := by
  apply Real.sqrt_eq_of_sq (Real.mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
  calc (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y)
      = (Real.sqrt x * Real.sqrt x) * (Real.sqrt y * Real.sqrt y) := by
        rw [Real.mul_assoc, ← Real.mul_assoc (Real.sqrt y), Real.mul_comm (Real.sqrt y) (Real.sqrt x),
            Real.mul_assoc (Real.sqrt x), ← Real.mul_assoc]
    _ = x * y := by rw [Real.sqrt_sq hx, Real.sqrt_sq hy]

theorem Real.sqrt_le_sqrt {x y : Real} (h : x ≤ y) (hx : 0 ≤ x) : Real.sqrt x ≤ Real.sqrt y := by
  apply Classical.byContradiction
  intro hnot
  have hgt : Real.sqrt y < Real.sqrt x := Real.not_le.mp hnot
  have hy : 0 ≤ y := Real.le_trans hx h
  have s1 := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hgt) (Real.sqrt_nonneg y)
  have s2 := Real.mul_lt_mul_of_pos_left hgt (Real.lt_of_le_of_lt (Real.sqrt_nonneg y) hgt)
  have s3 := Real.lt_of_le_of_lt s1 s2
  rw [Real.sqrt_sq hx, Real.sqrt_sq hy] at s3
  exact Real.lt_irrefl _ (Real.lt_of_le_of_lt h s3)

/-! ## Section 2: Complex Numbers and the Unit Disk -/

structure Complex where
  re : Real
  im : Real

@[ext]
theorem Complex.ext {z w : Complex} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [mk.injEq]; exact ⟨hre, him⟩

def Complex.ofReal (r : Real) : Complex := ⟨r, 0⟩
def Complex.ofNat (n : Nat) : Complex := Complex.ofReal (Real.ofNat n)
def Complex.I : Complex := ⟨0, 1⟩

instance : OfNat Complex n where ofNat := Complex.ofNat n
instance : Zero Complex where zero := ⟨0, 0⟩
instance : One Complex where one := ⟨1, 0⟩

def Complex.add (z w : Complex) : Complex := ⟨z.re + w.re, z.im + w.im⟩
def Complex.neg (z : Complex) : Complex := ⟨-z.re, -z.im⟩
def Complex.sub (z w : Complex) : Complex := ⟨z.re - w.re, z.im - w.im⟩
def Complex.mul (z w : Complex) : Complex := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def Complex.conj (z : Complex) : Complex := ⟨z.re, -z.im⟩
def Complex.normSq (z : Complex) : Real := z.re * z.re + z.im * z.im
noncomputable def Complex.inv (z : Complex) : Complex :=
  ⟨z.re / z.normSq, -z.im / z.normSq⟩
noncomputable def Complex.div (z w : Complex) : Complex := Complex.mul z (Complex.inv w)
noncomputable def Complex.abs (z : Complex) : Real := Real.sqrt z.normSq

instance : Add Complex where add := Complex.add
instance : Neg Complex where neg := Complex.neg
instance : Sub Complex where sub := Complex.sub
instance : Mul Complex where mul := Complex.mul
noncomputable instance : Div Complex where div := Complex.div

def Complex.pow (z : Complex) : Nat → Complex
  | 0 => 1
  | n + 1 => z * Complex.pow z n

instance : HPow Complex Nat Complex where hPow := Complex.pow

theorem Complex.normSq_nonneg (z : Complex) : 0 ≤ z.normSq := by
  unfold Complex.normSq
  have h1 : 0 ≤ z.re * z.re := by
    rcases Real.lt_trichotomy z.re 0 with h | h | h
    · have hp : 0 < -z.re := by
        have := Real.neg_lt_neg h
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h0] at this
      have := Real.mul_pos hp hp
      rw [Real.neg_mul, Real.mul_neg, Real.neg_neg] at this
      exact Real.le_of_lt this
    · rw [h, Real.mul_zero]; exact Real.le_refl 0
    · exact Real.le_of_lt (Real.mul_pos h h)
  have h2 : 0 ≤ z.im * z.im := by
    rcases Real.lt_trichotomy z.im 0 with h | h | h
    · have hp : 0 < -z.im := by
        have := Real.neg_lt_neg h
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h0] at this
      have := Real.mul_pos hp hp
      rw [Real.neg_mul, Real.mul_neg, Real.neg_neg] at this
      exact Real.le_of_lt this
    · rw [h, Real.mul_zero]; exact Real.le_refl 0
    · exact Real.le_of_lt (Real.mul_pos h h)
  have := Real.add_le_add h1 h2; rwa [Real.add_zero] at this

theorem Real.sq_nonneg (x : Real) : 0 ≤ x * x := by
  have := Complex.normSq_nonneg ⟨x, 0⟩
  unfold Complex.normSq at this
  rwa [Real.mul_zero, Real.add_zero] at this

theorem Real.sq_eq_zero_iff {x : Real} : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Real.lt_trichotomy x 0 with hlt | heq | hgt
    · exfalso
      have hp : 0 < -x := by
        have := Real.neg_lt_neg hlt
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h0] at this
      have hpos := Real.mul_pos hp hp
      rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, h] at hpos
      exact Real.lt_irrefl 0 hpos
    · exact heq
    · exfalso
      have hpos := Real.mul_pos hgt hgt
      rw [h] at hpos; exact Real.lt_irrefl 0 hpos
  · intro h; rw [h, Real.mul_zero]

theorem Complex.normSq_eq_zero_iff {z : Complex} : z.normSq = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre0 : z.re * z.re = 0 := by
      have h1 := Real.sq_nonneg z.re
      have h2 := Real.sq_nonneg z.im
      have hle : z.re * z.re ≤ 0 := by
        have := Real.add_le_add_left h2 (z.re * z.re)
        rw [Real.add_zero] at this
        exact Real.le_trans this (Or.inr h)
      exact Real.le_antisymm hle h1
    have him0 : z.im * z.im = 0 := by
      have h1 := Real.sq_nonneg z.re
      have h2 := Real.sq_nonneg z.im
      have hle : z.im * z.im ≤ 0 := by
        have := Real.add_le_add_right h1 (z.im * z.im)
        rw [Real.zero_add] at this
        exact Real.le_trans this (Or.inr h)
      exact Real.le_antisymm hle h2
    exact Complex.ext (Real.sq_eq_zero_iff.mp hre0) (Real.sq_eq_zero_iff.mp him0)
  · intro h; rw [h]; unfold Complex.normSq; change 0 * 0 + 0 * 0 = 0
    rw [Real.mul_zero, Real.add_zero]

theorem Complex.add_comm (z w : Complex) : z + w = w + z :=
  Complex.ext (Real.add_comm z.re w.re) (Real.add_comm z.im w.im)

theorem Complex.add_assoc (a b c : Complex) : (a + b) + c = a + (b + c) :=
  Complex.ext (Real.add_assoc a.re b.re c.re) (Real.add_assoc a.im b.im c.im)

theorem Complex.zero_add (z : Complex) : 0 + z = z :=
  Complex.ext (Real.zero_add z.re) (Real.zero_add z.im)

theorem Complex.add_zero (z : Complex) : z + 0 = z :=
  Complex.ext (Real.add_zero z.re) (Real.add_zero z.im)

theorem Complex.add_neg_cancel (z : Complex) : z + (-z) = 0 :=
  Complex.ext (Real.add_neg_cancel z.re) (Real.add_neg_cancel z.im)

theorem Complex.sub_eq_add_neg (z w : Complex) : z - w = z + (-w) :=
  Complex.ext rfl rfl

theorem Complex.sub_self (z : Complex) : z - z = 0 :=
  Complex.ext (Real.sub_self z.re) (Real.sub_self z.im)

theorem Complex.mul_comm (z w : Complex) : z * w = w * z := by
  apply Complex.ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [Real.mul_comm z.re w.re, Real.mul_comm z.im w.im]
  · change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [Real.mul_comm z.re w.im, Real.mul_comm z.im w.re, Real.add_comm]

theorem Complex.one_mul (z : Complex) : 1 * z = z := by
  apply Complex.ext
  · change 1 * z.re - 0 * z.im = z.re
    rw [Real.one_mul, Real.zero_mul, Real.sub_zero]
  · change 1 * z.im + 0 * z.re = z.im
    rw [Real.one_mul, Real.zero_mul, Real.add_zero]

theorem Complex.mul_one (z : Complex) : z * 1 = z := by
  rw [Complex.mul_comm, Complex.one_mul]

theorem Complex.zero_mul (z : Complex) : 0 * z = 0 := by
  apply Complex.ext
  · change 0 * z.re - 0 * z.im = 0
    rw [Real.zero_mul, Real.zero_mul, Real.sub_zero]
  · change 0 * z.im + 0 * z.re = 0
    rw [Real.zero_mul, Real.zero_mul, Real.add_zero]

theorem Complex.mul_zero (z : Complex) : z * 0 = 0 := by
  rw [Complex.mul_comm, Complex.zero_mul]

theorem Complex.left_distrib (a b c : Complex) : a * (b + c) = a * b + a * c := by
  apply Complex.ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [Real.left_distrib, Real.left_distrib, Real.sub_eq_add_neg, Real.neg_add,
        Real.sub_eq_add_neg, Real.sub_eq_add_neg]
    calc (a.re * b.re + a.re * c.re) + (-(a.im * b.im) + -(a.im * c.im))
        = a.re * b.re + (a.re * c.re + (-(a.im * b.im) + -(a.im * c.im))) := Real.add_assoc _ _ _
      _ = a.re * b.re + ((-(a.im * b.im) + a.re * c.re) + -(a.im * c.im)) := by
          rw [← Real.add_assoc (a.re * c.re), Real.add_comm (a.re * c.re) (-(a.im * b.im))]
      _ = a.re * b.re + (-(a.im * b.im) + (a.re * c.re + -(a.im * c.im))) := by
          rw [Real.add_assoc (-(a.im * b.im))]
      _ = (a.re * b.re + -(a.im * b.im)) + (a.re * c.re + -(a.im * c.im)) := (Real.add_assoc _ _ _).symm
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Real.left_distrib, Real.left_distrib]
    calc (a.re * b.im + a.re * c.im) + (a.im * b.re + a.im * c.re)
        = a.re * b.im + (a.re * c.im + (a.im * b.re + a.im * c.re)) := Real.add_assoc _ _ _
      _ = a.re * b.im + ((a.im * b.re + a.re * c.im) + a.im * c.re) := by
          rw [← Real.add_assoc (a.re * c.im), Real.add_comm (a.re * c.im) (a.im * b.re)]
      _ = a.re * b.im + (a.im * b.re + (a.re * c.im + a.im * c.re)) := by
          rw [Real.add_assoc (a.im * b.re)]
      _ = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) := (Real.add_assoc _ _ _).symm

theorem Complex.right_distrib (a b c : Complex) : (a + b) * c = a * c + b * c := by
  rw [Complex.mul_comm, Complex.left_distrib, Complex.mul_comm c a, Complex.mul_comm c b]

theorem Complex.mul_assoc (a b c : Complex) : (a * b) * c = a * (b * c) := by
  apply Complex.ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [Real.sub_mul, Real.right_distrib, Real.mul_sub, Real.left_distrib]
    simp only [Real.mul_assoc, Real.sub_eq_add_neg, Real.neg_add]
    calc (a.re * (b.re * c.re) + -(a.im * (b.im * c.re))) + (-(a.re * (b.im * c.im)) + -(a.im * (b.re * c.im)))
        = a.re * (b.re * c.re) + (-(a.im * (b.im * c.re)) + (-(a.re * (b.im * c.im)) + -(a.im * (b.re * c.im)))) := Real.add_assoc _ _ _
      _ = a.re * (b.re * c.re) + ((-(a.re * (b.im * c.im)) + -(a.im * (b.im * c.re))) + -(a.im * (b.re * c.im))) := by
          rw [← Real.add_assoc (-(a.im * (b.im * c.re))), Real.add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im)))]
      _ = a.re * (b.re * c.re) + (-(a.re * (b.im * c.im)) + (-(a.im * (b.im * c.re)) + -(a.im * (b.re * c.im)))) := by
          rw [Real.add_assoc (-(a.re * (b.im * c.im)))]
      _ = (a.re * (b.re * c.re) + -(a.re * (b.im * c.im))) + (-(a.im * (b.re * c.im)) + -(a.im * (b.im * c.re))) := by
          rw [← Real.add_assoc, Real.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [Real.sub_mul, Real.right_distrib, Real.left_distrib, Real.mul_sub]
    simp only [Real.mul_assoc, Real.sub_eq_add_neg]
    calc (a.re * (b.re * c.im) + -(a.im * (b.im * c.im))) + (a.re * (b.im * c.re) + a.im * (b.re * c.re))
        = a.re * (b.re * c.im) + (-(a.im * (b.im * c.im)) + (a.re * (b.im * c.re) + a.im * (b.re * c.re))) := Real.add_assoc _ _ _
      _ = a.re * (b.re * c.im) + ((a.re * (b.im * c.re) + -(a.im * (b.im * c.im))) + a.im * (b.re * c.re)) := by
          rw [← Real.add_assoc (-(a.im * (b.im * c.im))), Real.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re))]
      _ = a.re * (b.re * c.im) + (a.re * (b.im * c.re) + (-(a.im * (b.im * c.im)) + a.im * (b.re * c.re))) := by
          rw [Real.add_assoc (a.re * (b.im * c.re))]
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) + (a.im * (b.re * c.re) + -(a.im * (b.im * c.im))) := by
          rw [← Real.add_assoc, Real.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

theorem Complex.mul_inv_cancel {z : Complex} (hz : z ≠ 0) : z * z.inv = 1 := by
  have hns : z.normSq ≠ 0 := fun h => hz (Complex.normSq_eq_zero_iff.mp h)
  apply Complex.ext
  · change z.re * (z.re / z.normSq) - z.im * (-z.im / z.normSq) = 1
    simp only [Real.div_eq_mul_inv, Real.sub_eq_add_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg]
    rw [← Real.mul_assoc, ← Real.mul_assoc, ← Real.right_distrib]
    exact Real.mul_inv_cancel hns
  · change z.re * (-z.im / z.normSq) + z.im * (z.re / z.normSq) = 0
    simp only [Real.div_eq_mul_inv, Real.neg_mul, Real.mul_neg]
    rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm z.im z.re, Real.neg_add_cancel]

theorem Complex.inv_mul_cancel {z : Complex} (hz : z ≠ 0) : z.inv * z = 1 := by
  rw [Complex.mul_comm]; exact Complex.mul_inv_cancel hz

theorem Complex.div_mul_cancel {z w : Complex} (hw : w ≠ 0) : (z / w) * w = z := by
  change (z * w.inv) * w = z
  rw [Complex.mul_assoc, Complex.inv_mul_cancel hw, Complex.mul_one]

theorem Complex.normSq_conj (z : Complex) : z.conj.normSq = z.normSq := by
  unfold Complex.normSq Complex.conj
  rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]

theorem Real.add_add_add_comm (a b c d : Real) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := Real.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← Real.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [Real.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Real.add_assoc c b d]
    _ = (a + c) + (b + d) := (Real.add_assoc _ _ _).symm

theorem Real.mul_mul_mul_comm (a b c d : Real) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d) = a * (b * (c * d)) := Real.mul_assoc _ _ _
    _ = a * ((b * c) * d) := by rw [← Real.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Real.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Real.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Real.mul_assoc _ _ _).symm

theorem Complex.normSq_mul (z w : Complex) : (z * w).normSq = z.normSq * w.normSq := by
  unfold Complex.normSq
  let a := z.re; let b := z.im; let c := w.re; let d := w.im
  have h1 : (a * c - b * d) * (a * c - b * d) =
      (a * c) * (a * c) + (b * d) * (b * d) - ((a * c) * (b * d) + (a * c) * (b * d)) := by
    rw [Real.sub_mul, Real.mul_sub, Real.mul_sub, Real.mul_comm (b * d) (a * c)]
    simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
    rw [Real.add_comm (-((a * c) * (b * d))) ((b * d) * (b * d))]
    exact Real.add_add_add_comm _ _ _ _
  have h2 : (a * d + b * c) * (a * d + b * c) =
      (a * d) * (a * d) + (b * c) * (b * c) + ((a * c) * (b * d) + (a * c) * (b * d)) := by
    have hcross : (a * d) * (b * c) = (a * c) * (b * d) := by
      rw [Real.mul_comm b c, Real.mul_mul_mul_comm, Real.mul_comm d b]
    rw [Real.right_distrib, Real.left_distrib, Real.left_distrib, Real.mul_comm (b * c) (a * d), hcross]
    rw [Real.add_comm ((a * c) * (b * d)) ((b * c) * (b * c))]
    exact Real.add_add_add_comm _ _ _ _
  change (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
    (a * a + b * b) * (c * c + d * d)
  rw [h1, h2]
  let X := (a * c) * (a * c) + (b * d) * (b * d)
  let Y := (a * d) * (a * d) + (b * c) * (b * c)
  let T := (a * c) * (b * d) + (a * c) * (b * d)
  have hcancel : (X - T) + (Y + T) = X + Y := by
    rw [Real.sub_eq_add_neg, Real.add_add_add_comm, Real.neg_add_cancel, Real.add_zero]
  change (X - T) + (Y + T) = (a * a + b * b) * (c * c + d * d)
  rw [hcancel]
  have hsq : ∀ u v : Real, (u * v) * (u * v) = (u * u) * (v * v) := fun u v =>
    Real.mul_mul_mul_comm u v u v
  dsimp only [X, Y]
  rw [hsq a c, hsq b d, hsq a d, hsq b c, Real.right_distrib, Real.left_distrib, Real.left_distrib]
  rw [Real.add_add_add_comm, Real.add_comm ((b * b) * (d * d)) ((b * b) * (c * c))]

theorem Complex.abs_nonneg (z : Complex) : 0 ≤ z.abs := Real.sqrt_nonneg z.normSq

theorem Complex.abs_sq (z : Complex) : z.abs * z.abs = z.normSq :=
  Real.sqrt_sq (Complex.normSq_nonneg z)

theorem Complex.abs_mul (z w : Complex) : (z * w).abs = z.abs * w.abs := by
  unfold Complex.abs
  rw [Complex.normSq_mul, Real.sqrt_mul (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)]

theorem Complex.abs_conj (z : Complex) : z.conj.abs = z.abs := by
  unfold Complex.abs; rw [Complex.normSq_conj]

theorem Complex.abs_neg (z : Complex) : (-z).abs = z.abs := by
  unfold Complex.abs Complex.normSq
  change Real.sqrt ((-z.re) * (-z.re) + (-z.im) * (-z.im)) = Real.sqrt (z.re * z.re + z.im * z.im)
  rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg]

theorem Complex.abs_ofReal (r : Real) : (Complex.ofReal r).abs = Real.abs r := by
  unfold Complex.abs Complex.ofReal Complex.normSq
  rw [Real.mul_zero, Real.add_zero]
  apply Real.sqrt_eq_of_sq (Real.abs_nonneg r)
  rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg r)]

theorem Complex.abs_zero : (0 : Complex).abs = 0 := by
  have := Complex.abs_ofReal 0
  rwa [Real.abs_of_nonneg (Real.le_refl 0)] at this

theorem Complex.abs_one : (1 : Complex).abs = 1 := by
  have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  have := Complex.abs_ofReal 1
  rwa [Real.abs_of_nonneg (Real.le_of_lt h1)] at this

theorem Complex.abs_add_le (z w : Complex) : (z + w).abs ≤ z.abs + w.abs := by
  -- Prove `(z + w).normSq ≤ (z.abs + w.abs)^2` using `(z.re * w.im - z.im * w.re)^2 ≥ 0`
  have hcs : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ z.normSq * w.normSq := by
    have hdiff : z.normSq * w.normSq - (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) =
        (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := by
      have hm := Complex.normSq_mul z w.conj
      unfold Complex.normSq at hm ⊢
      change (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) -
          (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) =
          (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re)
      have hre : (z * w.conj).re = z.re * w.re + z.im * w.im := by
        change z.re * w.re - z.im * (-w.im) = z.re * w.re + z.im * w.im
        rw [Real.mul_neg, Real.sub_eq_add_neg, Real.neg_neg]
      have him : (z * w.conj).im = -(z.re * w.im - z.im * w.re) := by
        change z.re * (-w.im) + z.im * w.re = -(z.re * w.im - z.im * w.re)
        rw [Real.mul_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
      have hwc : w.conj.re * w.conj.re + w.conj.im * w.conj.im = w.re * w.re + w.im * w.im := by
        change w.re * w.re + (-w.im) * (-w.im) = w.re * w.re + w.im * w.im
        rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
      rw [hre, him, hwc] at hm
      rw [Real.neg_mul, Real.mul_neg, Real.neg_neg] at hm
      rw [← hm, Real.add_comm ((z.re * w.re + z.im * w.im) * _), Real.sub_eq_add_neg,
          Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
    have hnn := Real.sq_nonneg (z.re * w.im - z.im * w.re)
    rw [← hdiff] at hnn
    exact Real.sub_nonneg.mp hnn
  have hdot : z.re * w.re + z.im * w.im ≤ z.abs * w.abs := by
    have h1 := Real.sqrt_le_sqrt hcs (Real.sq_nonneg _)
    rw [Real.sqrt_mul (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)] at h1
    have h2 : Real.sqrt ((z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im)) =
        Real.abs (z.re * w.re + z.im * w.im) := by
      apply Real.sqrt_eq_of_sq (Real.abs_nonneg _)
      rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg _)]
    rw [h2] at h1
    exact Real.le_trans (Real.le_abs_self _) h1
  have hns_le : (z + w).normSq ≤ (z.abs + w.abs) * (z.abs + w.abs) := by
    have h1 : (z + w).normSq = z.normSq + w.normSq + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
      unfold Complex.normSq
      change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) = _
      rw [Real.right_distrib, Real.left_distrib, Real.left_distrib,
          Real.right_distrib, Real.left_distrib, Real.left_distrib,
          Real.mul_comm w.re z.re, Real.mul_comm w.im z.im]
      let a := z.re * z.re; let b := w.re * w.re; let c := z.im * z.im; let d := w.im * w.im
      let p := z.re * w.re; let q := z.im * w.im
      change ((a + p) + (p + b)) + ((c + q) + (q + d)) = ((a + c) + (b + d)) + ((p + q) + (p + q))
      -- Purely associative-commutative rearrangement
      have r1 : (a + p) + (p + b) = (a + b) + (p + p) := by
        rw [Real.add_comm p b]; exact Real.add_add_add_comm a p b p
      have r2 : (c + q) + (q + d) = (c + d) + (q + q) := by
        rw [Real.add_comm q d]; exact Real.add_add_add_comm c q d q
      rw [r1, r2, Real.add_add_add_comm, Real.add_add_add_comm a b c d, Real.add_add_add_comm p p q q]
    have h2 : (z.abs + w.abs) * (z.abs + w.abs) =
        z.normSq + w.normSq + (z.abs * w.abs + z.abs * w.abs) := by
      rw [Real.right_distrib, Real.left_distrib, Real.left_distrib,
          Complex.abs_sq z, Complex.abs_sq w, Real.mul_comm w.abs z.abs,
          Real.add_comm (z.abs * w.abs) w.normSq]
      exact Real.add_add_add_comm _ _ _ _
    rw [h1, h2]
    exact Real.add_le_add_left (Real.add_le_add hdot hdot) (z.normSq + w.normSq)
  have hsum_nn : 0 ≤ z.abs + w.abs := by
    have := Real.add_le_add (Complex.abs_nonneg z) (Complex.abs_nonneg w)
    rwa [Real.add_zero] at this
  have hsqrt := Real.sqrt_le_sqrt hns_le (Complex.normSq_nonneg (z + w))
  rwa [Real.sqrt_eq_of_sq hsum_nn rfl] at hsqrt

theorem Complex.abs_sub_comm (z w : Complex) : (z - w).abs = (w - z).abs := by
  have : z - w = -(w - z) := by
    apply Complex.ext
    · change z.re - w.re = -(w.re - z.re)
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
    · change z.im - w.im = -(w.im - z.im)
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
  rw [this, Complex.abs_neg]

theorem Complex.abs_sub_le (a b c : Complex) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have : a - c = (a - b) + (b - c) := by
    apply Complex.ext
    · change a.re - c.re = (a.re - b.re) + (b.re - c.re)
      simp only [Real.sub_eq_add_neg]
      calc a.re + -c.re = a.re + (0 + -c.re) := by rw [Real.zero_add]
        _ = a.re + ((-b.re + b.re) + -c.re) := by rw [Real.neg_add_cancel]
        _ = (a.re + -b.re) + (b.re + -c.re) := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-b.re)]
    · change a.im - c.im = (a.im - b.im) + (b.im - c.im)
      simp only [Real.sub_eq_add_neg]
      calc a.im + -c.im = a.im + (0 + -c.im) := by rw [Real.zero_add]
        _ = a.im + ((-b.im + b.im) + -c.im) := by rw [Real.neg_add_cancel]
        _ = (a.im + -b.im) + (b.im + -c.im) := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-b.im)]
  rw [this]; exact Complex.abs_add_le _ _

theorem Complex.abs_div {z w : Complex} (hw : w ≠ 0) : (z / w).abs = z.abs / w.abs := by
  have hwabs : w.abs ≠ 0 := fun h => hw (by
    have hns := Complex.abs_sq w; rw [h, Real.mul_zero] at hns
    exact Complex.normSq_eq_zero_iff.mp hns.symm)
  have h1 : (z / w).abs * w.abs = z.abs := by
    rw [← Complex.abs_mul, Complex.div_mul_cancel hw]
  have h2 := congrArg (fun t => t * Real.inv w.abs) h1
  rw [Real.mul_assoc, Real.mul_inv_cancel hwabs, Real.mul_one] at h2
  exact h2

/-- Unit disk `𝔻`, closed unit disk `cl(𝔻)`, unit circle `𝕋`, and weight `ν(w) = 1 - |w|²`. -/
def openDisk (z : Complex) : Prop := z.normSq < 1
def closedDisk (z : Complex) : Prop := z.normSq ≤ 1
def unitCircle (z : Complex) : Prop := z.normSq = 1
def ν (w : Complex) : Real := 1 - w.normSq

theorem openDisk_subset_closedDisk {z : Complex} (hz : openDisk z) : closedDisk z :=
  Real.le_of_lt hz

theorem unitCircle_subset_closedDisk {z : Complex} (hz : unitCircle z) : closedDisk z :=
  Or.inr hz

theorem closedDisk_abs_le_one {z : Complex} (hz : closedDisk z) : z.abs ≤ 1 := by
  have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h := Real.sqrt_le_sqrt hz (Complex.normSq_nonneg z)
  rwa [Real.sqrt_eq_of_sq (Real.le_of_lt h1) (Real.mul_one 1)] at h

theorem openDisk_abs_lt_one {z : Complex} (hz : openDisk z) : z.abs < 1 := by
  apply Classical.byContradiction
  intro hnot
  have hge : 1 ≤ z.abs := Real.not_lt.mp hnot
  have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h1 : (1 : Real) * 1 ≤ z.abs * z.abs := by
    have s1 := Real.mul_le_mul_of_nonneg_right hge (Real.le_of_lt h1pos)
    have s2 := Real.mul_le_mul_of_nonneg_left hge (Complex.abs_nonneg z)
    exact Real.le_trans s1 s2
  rw [Real.mul_one, Complex.abs_sq] at h1
  exact Real.lt_irrefl 1 (Real.lt_of_le_of_lt h1 hz)

/-- Pointwise continuity of `f : Complex → Complex` on a subset `S ⊆ ℂ` at `z₀`. -/
def ContinuousAtOn (S : Complex → Prop) (f : Complex → Complex) (z₀ : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ z : Complex, S z → (z - z₀).abs < δ → (f z - f z₀).abs < ε

/-- The space `C(cl(𝔻))` of continuous complex-valued functions on the closed unit disk `cl(𝔻)`. -/
def ContinuousOnClosedDisk (f : Complex → Complex) : Prop :=
  ∀ z₀ : Complex, closedDisk z₀ → ContinuousAtOn closedDisk f z₀

/-! ## Section 3: Real Partial Derivatives `D^α` and Wirtinger Expansion of `|k_z(w)|²` -/

/-- Finite sum `∑_{k=0}^{n-1} f k` in `Complex`. -/
def csum (n : Nat) (f : Nat → Complex) : Complex :=
  match n with
  | 0 => 0
  | k + 1 => csum k f + f k

/-- Finite sum `∑_{k=0}^{n-1} f k` in `Real`. -/
def rsum (n : Nat) (f : Nat → Real) : Real :=
  match n with
  | 0 => 0
  | k + 1 => rsum k f + f k

theorem csum_add (n : Nat) (f g : Nat → Complex) :
    csum n (fun k => f k + g k) = csum n f + csum n g := by
  induction n with
  | zero => simp [csum, Complex.add_zero]
  | succ k ih =>
    simp only [csum, ih]
    apply Complex.ext
    · exact Real.add_add_add_comm _ _ _ _
    · exact Real.add_add_add_comm _ _ _ _

theorem csum_mul_left (n : Nat) (c : Complex) (f : Nat → Complex) :
    c * csum n f = csum n (fun k => c * f k) := by
  induction n with
  | zero => simp [csum, Complex.mul_zero]
  | succ k ih => simp only [csum, Complex.left_distrib, ih]

theorem csum_zero (n : Nat) : csum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [csum, ih, Complex.add_zero]

theorem csum_abs_le (n : Nat) (f : Nat → Complex) :
    (csum n f).abs ≤ rsum n (fun k => (f k).abs) := by
  induction n with
  | zero => simp [csum, rsum, Complex.abs_zero, Real.le_refl]
  | succ k ih =>
    simp only [csum, rsum]
    exact Real.le_trans (Complex.abs_add_le _ _) (Real.add_le_add_right ih _)

theorem rsum_add (n : Nat) (f g : Nat → Real) :
    rsum n (fun k => f k + g k) = rsum n f + rsum n g := by
  induction n with
  | zero => simp [rsum, Real.add_zero]
  | succ k ih => simp only [rsum, ih]; exact Real.add_add_add_comm _ _ _ _

theorem rsum_le (n : Nat) (f g : Nat → Real) (h : ∀ k, k < n → f k ≤ g k) :
    rsum n f ≤ rsum n g := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ k ih =>
    simp only [rsum]
    exact Real.add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem rsum_mul_left (n : Nat) (c : Real) (f : Nat → Real) :
    c * rsum n f = rsum n (fun k => c * f k) := by
  induction n with
  | zero => simp [rsum, Real.mul_zero]
  | succ k ih => simp only [rsum, Real.left_distrib, ih]

theorem rsum_const (n : Nat) (c : Real) : rsum n (fun _ => c) = Real.ofNat n * c := by
  induction n with
  | zero => simp [rsum]; exact (Real.zero_mul c).symm
  | succ k ih =>
    simp only [rsum, ih, Real.ofNat_add, Real.right_distrib]
    change Real.ofNat k * c + c = Real.ofNat k * c + 1 * c
    rw [Real.one_mul]

/-- Factorial as a `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos k) ih

theorem Complex.ofReal_add (a b : Real) : Complex.ofReal (a + b) = Complex.ofReal a + Complex.ofReal b :=
  Complex.ext rfl (Real.add_zero 0).symm

theorem Complex.ofReal_mul (a b : Real) : Complex.ofReal (a * b) = Complex.ofReal a * Complex.ofReal b := by
  apply Complex.ext
  · change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero]
  · change 0 = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]

theorem Complex.ofReal_sub (a b : Real) : Complex.ofReal (a - b) = Complex.ofReal a - Complex.ofReal b :=
  Complex.ext rfl (Real.sub_self 0).symm

theorem Complex.ofReal_neg (a : Real) : Complex.ofReal (-a) = -Complex.ofReal a := by
  apply Complex.ext
  · rfl
  · change 0 = -(0 : Real)
    have : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    exact this.symm

theorem Complex.neg_mul (z w : Complex) : (-z) * w = -(z * w) := by
  apply Complex.ext
  · change (-z.re) * w.re - (-z.im) * w.im = -(z.re * w.re - z.im * w.im)
    rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add]
  · change (-z.re) * w.im + (-z.im) * w.re = -(z.re * w.im + z.im * w.re)
    rw [Real.neg_mul, Real.neg_mul, Real.neg_add]

theorem Complex.mul_neg (z w : Complex) : z * (-w) = -(z * w) := by
  rw [Complex.mul_comm, Complex.neg_mul, Complex.mul_comm]

theorem Complex.mul_sub (a b c : Complex) : a * (b - c) = a * b - a * c := by
  rw [Complex.sub_eq_add_neg, Complex.left_distrib, Complex.mul_neg, ← Complex.sub_eq_add_neg]

theorem Complex.sub_mul (a b c : Complex) : (a - b) * c = a * c - b * c := by
  rw [Complex.mul_comm, Complex.mul_sub, Complex.mul_comm c a, Complex.mul_comm c b]

theorem Complex.pow_succ (z : Complex) (n : Nat) : z ^ (n + 1) = z * z ^ n := rfl

theorem Complex.abs_pow (z : Complex) (n : Nat) : (z ^ n).abs = z.abs ^ n := by
  induction n with
  | zero => exact Complex.abs_one
  | succ k ih => rw [Complex.pow_succ, Complex.abs_mul, ih]; rfl

/-- Standard ε-δ partial derivative in the `x = Re w` direction. -/
def HasPartialX (f : Complex → Complex) (w d : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ h : Real, h ≠ 0 → Real.abs h < δ →
    ((f (w + Complex.ofReal h) - f w) / Complex.ofReal h - d).abs < ε

/-- Standard ε-δ partial derivative in the `y = Im w` direction. -/
def HasPartialY (f : Complex → Complex) (w d : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ h : Real, h ≠ 0 → Real.abs h < δ →
    ((f (w + Complex.ofReal h * Complex.I) - f w) / Complex.ofReal h - d).abs < ε

/-- Generalized directional derivative along `v ∈ ℂ` (unifies `∂_x` for `v = 1` and `∂_y` for `v = i`). -/
def HasDirDeriv (v : Complex) (f : Complex → Complex) (w d : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ h : Real, h ≠ 0 → Real.abs h < δ →
    ((f (w + Complex.ofReal h * v) - f w) / Complex.ofReal h - d).abs < ε

theorem hasPartialX_iff_dirDeriv (f : Complex → Complex) (w d : Complex) :
    HasPartialX f w d ↔ HasDirDeriv 1 f w d := by
  unfold HasPartialX HasDirDeriv
  simp only [Complex.mul_one]

theorem hasPartialY_iff_dirDeriv (f : Complex → Complex) (w d : Complex) :
    HasPartialY f w d ↔ HasDirDeriv Complex.I f w d := Iff.rfl

theorem hasDirDeriv_const (v c w : Complex) : HasDirDeriv v (fun _ => c) w 0 := by
  intro ε hε
  refine ⟨1, Real.ofRat_lt_ofRat.mpr (by decide), fun h _ _ => ?_⟩
  rw [Complex.sub_self]
  have h0 : (0 : Complex) / Complex.ofReal h - 0 = 0 := by
    change 0 * (Complex.ofReal h).inv - 0 = 0
    rw [Complex.zero_mul, Complex.sub_self]
  rw [h0, Complex.abs_zero]; exact hε

open Classical in
noncomputable def Real.min (x y : Real) : Real := if x ≤ y then x else y

theorem Real.min_le_left (x y : Real) : Real.min x y ≤ x := by
  unfold Real.min; split
  · exact Real.le_refl x
  · rename_i h; exact Real.le_of_lt (Real.not_le.mp h)

theorem Real.min_le_right (x y : Real) : Real.min x y ≤ y := by
  unfold Real.min; split
  · assumption
  · exact Real.le_refl y

theorem Real.min_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < Real.min x y := by
  unfold Real.min; split <;> assumption

theorem hasDirDeriv_add {v : Complex} {f g : Complex → Complex} {w df dg : Complex}
    (hf : HasDirDeriv v f w df) (hg : HasDirDeriv v g w dg) :
    HasDirDeriv v (fun z => f z + g z) w (df + dg) := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε / 2) (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε / 2) (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun h hne habs => ?_⟩
  have e1 := h1 h hne (Real.lt_of_lt_of_le habs (Real.min_le_left δ1 δ2))
  have e2 := h2 h hne (Real.lt_of_lt_of_le habs (Real.min_le_right δ1 δ2))
  have heq : ((f (w + Complex.ofReal h * v) + g (w + Complex.ofReal h * v)) - (f w + g w)) / Complex.ofReal h - (df + dg) =
      ((f (w + Complex.ofReal h * v) - f w) / Complex.ofReal h - df) +
      ((g (w + Complex.ofReal h * v) - g w) / Complex.ofReal h - dg) := by
    have hsub : (f (w + Complex.ofReal h * v) + g (w + Complex.ofReal h * v)) - (f w + g w) =
        (f (w + Complex.ofReal h * v) - f w) + (g (w + Complex.ofReal h * v) - g w) := by
      apply Complex.ext
      · change (f _).re + (g _).re - ((f w).re + (g w).re) = ((f _).re - (f w).re) + ((g _).re - (g w).re)
        simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
      · change (f _).im + (g _).im - ((f w).im + (g w).im) = ((f _).im - (f w).im) + ((g _).im - (g w).im)
        simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
    rw [hsub]
    change ((f _ - f w) + (g _ - g w)) * (Complex.ofReal h).inv - (df + dg) = _
    rw [Complex.right_distrib]
    apply Complex.ext
    · change _ - (df.re + dg.re) = _
      simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
    · change _ - (df.im + dg.im) = _
      simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
  rw [heq]
  have hsum := Real.add_lt_add e1 e2
  rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum

theorem hasDirDeriv_mul_const {v c : Complex} {f : Complex → Complex} {w df : Complex}
    (hf : HasDirDeriv v f w df) : HasDirDeriv v (fun z => c * f z) w (c * df) := by
  intro ε hε
  have hc1 : 0 < c.abs + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have := Real.add_lt_add_left h1 c.abs; rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt (Complex.abs_nonneg c) this
  obtain ⟨δ, hδ, h1⟩ := hf (ε / (c.abs + 1)) (Real.div_pos hε hc1)
  refine ⟨δ, hδ, fun h hne habs => ?_⟩
  have heq : (c * f (w + Complex.ofReal h * v) - c * f w) / Complex.ofReal h - c * df =
      c * ((f (w + Complex.ofReal h * v) - f w) / Complex.ofReal h - df) := by
    rw [← Complex.mul_sub]
    change (c * (f _ - f w)) * (Complex.ofReal h).inv - c * df = c * ((f _ - f w) * (Complex.ofReal h).inv - df)
    rw [Complex.mul_assoc, Complex.mul_sub]
  rw [heq, Complex.abs_mul]
  have hcle : c.abs ≤ c.abs + 1 := by
    have h1' : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
    have := Real.add_le_add_left h1' c.abs; rwa [Real.add_zero] at this
  have s1 := Real.mul_le_mul_of_nonneg_right hcle (Complex.abs_nonneg ((f (w + Complex.ofReal h * v) - f w) / Complex.ofReal h - df))
  have s2 := Real.mul_lt_mul_of_pos_left (h1 h hne habs) hc1
  have hne_c : c.abs + 1 ≠ 0 := fun h => by rw [h] at hc1; exact Real.lt_irrefl 0 hc1
  rw [Real.mul_comm (c.abs + 1) (ε / (c.abs + 1)), Real.div_mul_cancel hne_c] at s2
  exact Real.lt_of_le_of_lt s1 s2

theorem hasDirDeriv_csum {v : Complex} {n : Nat} {f d : Nat → Complex → Complex} {w : Complex}
    (h : ∀ k, k < n → HasDirDeriv v (f k) w (d k w)) :
    HasDirDeriv v (fun z => csum n (fun k => f k z)) w (csum n (fun k => d k w)) := by
  induction n with
  | zero => exact hasDirDeriv_const v 0 w
  | succ k ih =>
    simp only [csum]
    exact hasDirDeriv_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem hasDirDeriv_mul {v : Complex} {f g : Complex → Complex} {w df dg : Complex}
    (hf : HasDirDeriv v f w df) (hg : HasDirDeriv v g w dg) :
    HasDirDeriv v (fun z => f z * g z) w (df * g w + f w * dg) := by
  intro ε hε
  -- First get continuity of g at w from hg
  have hg_cont : ∀ η : Real, 0 < η → ∃ δ : Real, 0 < δ ∧ ∀ h : Real, Real.abs h < δ →
      (g (w + Complex.ofReal h * v) - g w).abs < η := by
    intro η hη
    obtain ⟨δ0, hδ0, h0⟩ := hg 1 (Real.ofRat_lt_ofRat.mpr (by decide))
    have hB : 0 < dg.abs + 1 := by
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.add_lt_add_left h1 dg.abs; rw [Real.add_zero] at this
      exact Real.lt_of_le_of_lt (Complex.abs_nonneg dg) this
    refine ⟨Real.min δ0 (η / (dg.abs + 1)), Real.min_pos hδ0 (Real.div_pos hη hB), fun h habs => ?_⟩
    by_cases hh : h = 0
    · rw [hh]
      have h0' : Complex.ofReal 0 * v = 0 := Complex.zero_mul v
      rw [h0', Complex.add_zero, Complex.sub_self, Complex.abs_zero]; exact hη
    · have hlt0 : Real.abs h < δ0 := Real.lt_of_lt_of_le habs (Real.min_le_left _ _)
      have hlt1 : Real.abs h < η / (dg.abs + 1) := Real.lt_of_lt_of_le habs (Real.min_le_right _ _)
      have hq := h0 h hh hlt0
      have hq_le : ((g (w + Complex.ofReal h * v) - g w) / Complex.ofReal h).abs ≤ dg.abs + 1 := by
        have htri := Complex.abs_add_le ((g (w + Complex.ofReal h * v) - g w) / Complex.ofReal h - dg) dg
        have heq : ((g (w + Complex.ofReal h * v) - g w) / Complex.ofReal h - dg) + dg =
            (g (w + Complex.ofReal h * v) - g w) / Complex.ofReal h := by
          rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-dg) dg,
              Complex.add_neg_cancel, Complex.add_zero]
        rw [heq] at htri
        have := Real.add_le_add_right (Real.le_of_lt hq) dg.abs
        rw [Real.add_comm 1 dg.abs] at this
        exact Real.le_trans htri this
      have hne_c : Complex.ofReal h ≠ 0 := fun hz => hh (congrArg Complex.re hz)
      rw [Complex.abs_div hne_c, Complex.abs_ofReal] at hq_le
      have hmul := Real.mul_le_mul_of_nonneg_right hq_le (Real.abs_nonneg h)
      have habs_ne : Real.abs h ≠ 0 := fun hz => hh (by
        rcases Real.lt_trichotomy h 0 with hlt | heq | hgt
        · exfalso; rw [Real.abs_of_neg hlt] at hz
          have := Real.neg_lt_neg hlt
          have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h00, hz] at this; exact Real.lt_irrefl 0 this
        · exact heq
        · exfalso; rw [Real.abs_of_nonneg (Real.le_of_lt hgt)] at hz
          rw [hz] at hgt; exact Real.lt_irrefl 0 hgt)
      rw [Real.div_mul_cancel habs_ne] at hmul
      have hmul2 := Real.mul_lt_mul_of_pos_left hlt1 hB
      have hBne : dg.abs + 1 ≠ 0 := fun hz => by rw [hz] at hB; exact Real.lt_irrefl 0 hB
      rw [Real.mul_comm (dg.abs + 1) (η / (dg.abs + 1)), Real.div_mul_cancel hBne] at hmul2
      exact Real.lt_of_le_of_lt hmul hmul2
  -- Now prove the product rule using:
  -- (f(w+hv)g(w+hv) - f(w)g(w))/h - (df*g(w) + f(w)*dg)
  -- = ((f(w+hv)-f(w))/h - df) * g(w+hv) + df * (g(w+hv) - g(w)) + f(w) * ((g(w+hv)-g(w))/h - dg)
  have h3pos : (0 : Real) < 3 := Real.ofRat_lt_ofRat.mpr (by decide)
  have hε3 : 0 < ε / 3 := Real.div_pos hε h3pos
  have hB1 : 0 < (g w).abs + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have := Real.add_lt_add_left h1 (g w).abs; rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt (Complex.abs_nonneg _) this
  have hB2 : 0 < df.abs + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have := Real.add_lt_add_left h1 df.abs; rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt (Complex.abs_nonneg _) this
  have hB3 : 0 < (f w).abs + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have := Real.add_lt_add_left h1 (f w).abs; rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt (Complex.abs_nonneg _) this
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε / 3 / ((g w).abs + 1)) (Real.div_pos hε3 hB1)
  obtain ⟨δ2, hδ2, h2⟩ := hg_cont 1 (Real.ofRat_lt_ofRat.mpr (by decide))
  obtain ⟨δ3, hδ3, h3⟩ := hg_cont (ε / 3 / (df.abs + 1)) (Real.div_pos hε3 hB2)
  obtain ⟨δ4, hδ4, h4⟩ := hg (ε / 3 / ((f w).abs + 1)) (Real.div_pos hε3 hB3)
  let m1 := Real.min δ1 δ2
  let m2 := Real.min δ3 δ4
  let δ := Real.min m1 m2
  have hm1 : 0 < m1 := Real.min_pos hδ1 hδ2
  have hm2 : 0 < m2 := Real.min_pos hδ3 hδ4
  have hδ : 0 < δ := Real.min_pos hm1 hm2
  refine ⟨δ, hδ, fun h hne habs => ?_⟩
  have hlt_m1 : Real.abs h < m1 := Real.lt_of_lt_of_le habs (Real.min_le_left _ _)
  have hlt_m2 : Real.abs h < m2 := Real.lt_of_lt_of_le habs (Real.min_le_right _ _)
  have hlt1 : Real.abs h < δ1 := Real.lt_of_lt_of_le hlt_m1 (Real.min_le_left _ _)
  have hlt2 : Real.abs h < δ2 := Real.lt_of_lt_of_le hlt_m1 (Real.min_le_right _ _)
  have hlt3 : Real.abs h < δ3 := Real.lt_of_lt_of_le hlt_m2 (Real.min_le_left _ _)
  have hlt4 : Real.abs h < δ4 := Real.lt_of_lt_of_le hlt_m2 (Real.min_le_right _ _)
  -- Algebraic decomposition
  let fh := f (w + Complex.ofReal h * v)
  let gh := g (w + Complex.ofReal h * v)
  let H := Complex.ofReal h
  have hdecomp : (fh * gh - f w * g w) / H - (df * g w + f w * dg) =
      (((fh - f w) / H - df) * gh + df * (gh - g w)) + f w * ((gh - g w) / H - dg) := by
    have hsplit : fh * gh - f w * g w = (fh - f w) * gh + f w * (gh - g w) := by
      rw [Complex.sub_mul, Complex.mul_sub]
      apply Complex.ext
      · change (fh * gh).re - (f w * g w).re = ((fh * gh).re - (f w * gh).re) + ((f w * gh).re - (f w * g w).re)
        simp only [Real.sub_eq_add_neg]
        calc (fh * gh).re + -(f w * g w).re
            = (fh * gh).re + ((-(f w * gh).re + (f w * gh).re) + -(f w * g w).re) := by
              rw [Real.neg_add_cancel, Real.zero_add]
          _ = ((fh * gh).re + -(f w * gh).re) + ((f w * gh).re + -(f w * g w).re) := by
              rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(f w * gh).re)]
      · change (fh * gh).im - (f w * g w).im = ((fh * gh).im - (f w * gh).im) + ((f w * gh).im - (f w * g w).im)
        simp only [Real.sub_eq_add_neg]
        calc (fh * gh).im + -(f w * g w).im
            = (fh * gh).im + ((-(f w * gh).im + (f w * gh).im) + -(f w * g w).im) := by
              rw [Real.neg_add_cancel, Real.zero_add]
          _ = ((fh * gh).im + -(f w * gh).im) + ((f w * gh).im + -(f w * g w).im) := by
              rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(f w * gh).im)]
    rw [hsplit]
    change ((fh - f w) * gh + f w * (gh - g w)) * H.inv - (df * g w + f w * dg) =
      (((fh - f w) * H.inv - df) * gh + df * (gh - g w)) + f w * ((gh - g w) * H.inv - dg)
    rw [Complex.right_distrib]
    have ht1 : (fh - f w) * gh * H.inv = (fh - f w) * H.inv * gh := by
      rw [Complex.mul_assoc, Complex.mul_comm gh H.inv, ← Complex.mul_assoc]
    have ht2 : f w * (gh - g w) * H.inv = f w * ((gh - g w) * H.inv) := Complex.mul_assoc _ _ _
    rw [ht1, ht2, Complex.sub_mul, Complex.mul_sub, Complex.mul_sub]
    have hsub2 : ((fh - f w) * H.inv - df) * gh = (fh - f w) * H.inv * gh - df * gh := Complex.sub_mul _ _ _
    have hre : ∀ A B C D E : Real, (A + B) - (C + D) = ((A - E) + (E - C)) + (B - D) := by
      intro A B C D E
      simp only [Real.sub_eq_add_neg, Real.neg_add]
      calc (A + B) + (-C + -D)
          = (A + -C) + (B + -D) := Real.add_add_add_comm _ _ _ _
        _ = ((A + -E) + (E + -C)) + (B + -D) := by
            congr 1
            calc A + -C = A + ((-E + E) + -C) := by rw [Real.neg_add_cancel, Real.zero_add]
              _ = (A + -E) + (E + -C) := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-E)]
    have hleft : (fh * H.inv - f w * H.inv) * gh = (fh - f w) * H.inv * gh := by rw [← Complex.sub_mul]
    have hright : (fh * H.inv - f w * H.inv - df) * gh = (fh - f w) * H.inv * gh - df * gh := by
      rw [← hsub2, ← Complex.sub_mul]
    rw [hleft, hright]
    apply Complex.ext
    · exact hre ((fh - f w) * H.inv * gh).re (f w * ((gh - g w) * H.inv)).re (df * g w).re (f w * dg).re (df * gh).re
    · exact hre ((fh - f w) * H.inv * gh).im (f w * ((gh - g w) * H.inv)).im (df * g w).im (f w * dg).im (df * gh).im
  change ((fh * gh - f w * g w) / H - (df * g w + f w * dg)).abs < ε
  rw [hdecomp]
  have hgh_le : gh.abs ≤ (g w).abs + 1 := by
    have htri := Complex.abs_add_le (gh - g w) (g w)
    have heq : (gh - g w) + g w = gh := by
      rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-g w) (g w),
          Complex.add_neg_cancel, Complex.add_zero]
    rw [heq] at htri
    have := Real.add_le_add_right (Real.le_of_lt (h2 h hlt2)) (g w).abs
    rw [Real.add_comm 1 (g w).abs] at this
    exact Real.le_trans htri this
  have t1 : (((fh - f w) / H - df) * gh).abs < ε / 3 := by
    rw [Complex.abs_mul]
    have s1 := Real.mul_le_mul_of_nonneg_left hgh_le (Complex.abs_nonneg ((fh - f w) / H - df))
    have s2 := Real.mul_lt_mul_of_pos_right (h1 h hne hlt1) hB1
    have hne1 : (g w).abs + 1 ≠ 0 := fun hz => by rw [hz] at hB1; exact Real.lt_irrefl 0 hB1
    rw [Real.div_mul_cancel hne1] at s2
    exact Real.lt_of_le_of_lt s1 s2
  have t2 : (df * (gh - g w)).abs < ε / 3 := by
    rw [Complex.abs_mul]
    have hle : df.abs ≤ df.abs + 1 := by
      have h1' : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have := Real.add_le_add_left h1' df.abs; rwa [Real.add_zero] at this
    have s1 := Real.mul_le_mul_of_nonneg_right hle (Complex.abs_nonneg (gh - g w))
    have s2 := Real.mul_lt_mul_of_pos_left (h3 h hlt3) hB2
    have hne2 : df.abs + 1 ≠ 0 := fun hz => by rw [hz] at hB2; exact Real.lt_irrefl 0 hB2
    rw [Real.mul_comm (df.abs + 1) (ε / 3 / (df.abs + 1)), Real.div_mul_cancel hne2] at s2
    exact Real.lt_of_le_of_lt s1 s2
  have t3 : (f w * ((gh - g w) / H - dg)).abs < ε / 3 := by
    rw [Complex.abs_mul]
    have hle : (f w).abs ≤ (f w).abs + 1 := by
      have h1' : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have := Real.add_le_add_left h1' (f w).abs; rwa [Real.add_zero] at this
    have s1 := Real.mul_le_mul_of_nonneg_right hle (Complex.abs_nonneg ((gh - g w) / H - dg))
    have s2 := Real.mul_lt_mul_of_pos_left (h4 h hne hlt4) hB3
    have hne3 : (f w).abs + 1 ≠ 0 := fun hz => by rw [hz] at hB3; exact Real.lt_irrefl 0 hB3
    rw [Real.mul_comm ((f w).abs + 1) (ε / 3 / ((f w).abs + 1)), Real.div_mul_cancel hne3] at s2
    exact Real.lt_of_le_of_lt s1 s2
  have hsum3 : (ε / 3 + ε / 3) + ε / 3 = ε := by
    have h3ne : (3 : Real) ≠ 0 := fun hz => by rw [hz] at h3pos; exact Real.lt_irrefl 0 h3pos
    have h3eq : (3 : Real) = (1 + 1) + 1 := by
      show Real.ofRat 3 = (Real.ofRat 1 + Real.ofRat 1) + Real.ofRat 1
      rw [← Real.ofRat_add, ← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
    have hl : ((ε / 3 + ε / 3) + ε / 3) * 3 = ε * 3 := by
      rw [Real.right_distrib, Real.right_distrib, Real.div_mul_cancel h3ne, h3eq,
          Real.left_distrib, Real.left_distrib, Real.mul_one]
    have h2' := congrArg (fun t => t * Real.inv 3) hl
    rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h3ne, Real.mul_one, Real.mul_one] at h2'
    exact h2'
  have htri1 := Complex.abs_add_le (((fh - f w) / H - df) * gh + df * (gh - g w)) (f w * ((gh - g w) / H - dg))
  have htri2 := Complex.abs_add_le (((fh - f w) / H - df) * gh) (df * (gh - g w))
  have hsum := Real.add_lt_add (Real.add_lt_add t1 t2) t3
  rw [hsum3] at hsum
  exact Real.lt_of_le_of_lt (Real.le_trans htri1 (Real.add_le_add_right htri2 _)) hsum

/-! ### Exact Derivatives of `|k_z(w)|²` and Wirtinger Expansion -/

theorem Complex.conj_add (z w : Complex) : (z + w).conj = z.conj + w.conj :=
  Complex.ext rfl (Real.neg_add z.im w.im)

theorem Complex.conj_mul (z w : Complex) : (z * w).conj = z.conj * w.conj := by
  apply Complex.ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [Real.mul_neg, Real.neg_mul, Real.neg_add]

theorem Complex.conj_ofReal (r : Real) : (Complex.ofReal r).conj = Complex.ofReal r := by
  apply Complex.ext
  · rfl
  · change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]

theorem Complex.one_sub_mul_ne_zero {z w : Complex} (hz : closedDisk z) (hw : openDisk w) :
    1 - z.conj * w ≠ 0 := by
  intro h
  have h1 : (1 : Complex) = z.conj * w := by
    have h2 := congrArg (fun t => t + z.conj * w) h
    rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-(z.conj * w)),
        Complex.add_neg_cancel, Complex.add_zero, Complex.zero_add] at h2
    exact h2
  have habs := congrArg Complex.abs h1
  rw [Complex.abs_one, Complex.abs_mul, Complex.abs_conj] at habs
  have hz1 : z.abs ≤ 1 := closedDisk_abs_le_one hz
  have hw1 : w.abs < 1 := openDisk_abs_lt_one hw
  have hlt : z.abs * w.abs < 1 := by
    have s1 := Real.mul_le_mul_of_nonneg_right hz1 (Complex.abs_nonneg w)
    rw [Real.one_mul] at s1
    exact Real.lt_of_le_of_lt s1 hw1
  rw [← habs] at hlt
  exact Real.lt_irrefl 1 hlt

theorem Complex.one_sub_conj_mul_ne_zero {z w : Complex} (hz : openDisk z) (hw : closedDisk w) :
    1 - z.conj * w ≠ 0 := by
  intro h
  have h1 : (1 : Complex) = z.conj * w := by
    have h2 := congrArg (fun t => t + z.conj * w) h
    rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-(z.conj * w)),
        Complex.add_neg_cancel, Complex.add_zero, Complex.zero_add] at h2
    exact h2
  have habs := congrArg Complex.abs h1
  rw [Complex.abs_one, Complex.abs_mul, Complex.abs_conj] at habs
  have hz1 : z.abs < 1 := openDisk_abs_lt_one hz
  have hw1 : w.abs ≤ 1 := closedDisk_abs_le_one hw
  have hlt : z.abs * w.abs < 1 := by
    have s1 := Real.mul_le_mul_of_nonneg_left hw1 (Complex.abs_nonneg z)
    rw [Real.mul_one] at s1
    exact Real.lt_of_le_of_lt s1 hz1
  rw [← habs] at hlt
  exact Real.lt_irrefl 1 hlt

theorem Complex.abs_one_sub_ge {u : Complex} : 1 - u.abs ≤ (1 - u).abs := by
  have htri := Complex.abs_add_le (1 - u) u
  have heq : (1 - u) + u = 1 := by
    rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-u) u,
        Complex.add_neg_cancel, Complex.add_zero]
  rw [heq, Complex.abs_one] at htri
  have := Real.add_le_add_right htri (-u.abs)
  rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg] at this
  exact this

theorem Complex.inv_mul_inv {a b : Complex} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).inv = a.inv * b.inv := by
  have hab : a * b ≠ 0 := fun h => by
    have := congrArg Complex.abs h
    rw [Complex.abs_mul, Complex.abs_zero] at this
    have ha' : a.abs ≠ 0 := fun h0 => ha (by
      have hsq := Complex.abs_sq a; rw [h0, Real.mul_zero] at hsq
      exact Complex.normSq_eq_zero_iff.mp hsq.symm)
    have hb' : b.abs ≠ 0 := fun h0 => hb (by
      have hsq := Complex.abs_sq b; rw [h0, Real.mul_zero] at hsq
      exact Complex.normSq_eq_zero_iff.mp hsq.symm)
    have h1 := congrArg (fun t => t * Real.inv b.abs) this
    rw [Real.mul_assoc, Real.mul_inv_cancel hb', Real.mul_one, Real.zero_mul] at h1
    exact ha' h1
  have h1 : (a * b) * (a.inv * b.inv) = 1 := by
    calc (a * b) * (a.inv * b.inv)
        = (a * a.inv) * (b * b.inv) := by
          rw [Complex.mul_assoc, ← Complex.mul_assoc b a.inv, Complex.mul_comm b a.inv,
              Complex.mul_assoc a.inv b, ← Complex.mul_assoc]
      _ = 1 * 1 := by rw [Complex.mul_inv_cancel ha, Complex.mul_inv_cancel hb]
      _ = 1 := Complex.mul_one 1
  have h2 := congrArg (fun t => (a * b).inv * t) h1
  rw [← Complex.mul_assoc, Complex.inv_mul_cancel hab, Complex.one_mul, Complex.mul_one] at h2
  exact h2.symm

/-- Directional derivative of `w ↦ (1 - a * w)⁻¹` when `1 - a * w ≠ 0`. -/
theorem hasDirDeriv_inv_linear {a v w : Complex} (hne : 1 - a * w ≠ 0) :
    HasDirDeriv v (fun u => (1 - a * u).inv) w (a * v * (1 - a * w).inv ^ 2) := by
  intro ε hε
  let d0 := 1 - a * w
  have hd0_pos : 0 < d0.abs := by
    rcases Real.lt_trichotomy 0 d0.abs with h | h | h
    · exact h
    · exfalso; apply hne
      have hsq := Complex.abs_sq d0; rw [← h, Real.mul_zero] at hsq
      exact Complex.normSq_eq_zero_iff.mp hsq.symm
    · exfalso; exact Real.lt_irrefl 0 (Real.lt_of_le_of_lt (Complex.abs_nonneg d0) h)
  have hM : 0 < (a * v).abs + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have := Real.add_lt_add_left h1 (a * v).abs; rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt (Complex.abs_nonneg _) this
  have hδ1_pos : 0 < d0.abs / (2 * ((a * v).abs + 1)) :=
    Real.div_pos hd0_pos (Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide)) hM)
  have hdenom_pos : 0 < 2 * ((a * v).abs + 1) * ((a * v).abs + 1) :=
    Real.mul_pos (Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide)) hM) hM
  have hδ2_pos : 0 < (ε * (d0.abs * d0.abs * d0.abs)) / (2 * ((a * v).abs + 1) * ((a * v).abs + 1)) :=
    Real.div_pos (Real.mul_pos hε (Real.mul_pos (Real.mul_pos hd0_pos hd0_pos) hd0_pos)) hdenom_pos
  refine ⟨Real.min (d0.abs / (2 * ((a * v).abs + 1)))
    ((ε * (d0.abs * d0.abs * d0.abs)) / (2 * ((a * v).abs + 1) * ((a * v).abs + 1))),
    Real.min_pos hδ1_pos hδ2_pos, fun h hh habs => ?_⟩
  have hlt1 := Real.lt_of_lt_of_le habs (Real.min_le_left _ _)
  have hlt2 := Real.lt_of_lt_of_le habs (Real.min_le_right _ _)
  let dh := 1 - a * (w + Complex.ofReal h * v)
  have hdh_eq : dh = d0 - Complex.ofReal h * (a * v) := by
    dsimp only [dh, d0]
    rw [Complex.left_distrib, Complex.mul_comm (Complex.ofReal h) v, ← Complex.mul_assoc,
        Complex.mul_comm (a * v) (Complex.ofReal h)]
    apply Complex.ext
    · change 1 - ((a * w).re + (Complex.ofReal h * (a * v)).re) = (1 - (a * w).re) - (Complex.ofReal h * (a * v)).re
      simp only [Real.sub_eq_add_neg, Real.neg_add, Real.add_assoc]
    · change 0 - ((a * w).im + (Complex.ofReal h * (a * v)).im) = (0 - (a * w).im) - (Complex.ofReal h * (a * v)).im
      simp only [Real.sub_eq_add_neg, Real.neg_add, Real.add_assoc]
  have hsmall : (Complex.ofReal h * (a * v)).abs < d0.abs / 2 := by
    rw [Complex.abs_mul, Complex.abs_ofReal]
    have hle : (a * v).abs ≤ (a * v).abs + 1 := by
      have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have := Real.add_le_add_left h1 (a * v).abs; rwa [Real.add_zero] at this
    have s1 := Real.mul_le_mul_of_nonneg_left hle (Real.abs_nonneg h)
    have s2 := Real.mul_lt_mul_of_pos_right hlt1 hM
    have hsimp : d0.abs / (2 * ((a * v).abs + 1)) * ((a * v).abs + 1) = d0.abs / 2 := by
      have h2ne : (2 : Real) ≠ 0 := fun hz => by
        have : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
        rw [hz] at this; exact Real.lt_irrefl 0 this
      have hMne : (a * v).abs + 1 ≠ 0 := fun hz => by rw [hz] at hM; exact Real.lt_irrefl 0 hM
      have h2Mne : 2 * ((a * v).abs + 1) ≠ 0 := fun hz => by
        have := congrArg (fun t => t * Real.inv ((a * v).abs + 1)) hz
        rw [Real.mul_assoc, Real.mul_inv_cancel hMne, Real.mul_one, Real.zero_mul] at this
        exact h2ne this
      have h1 : (d0.abs / (2 * ((a * v).abs + 1)) * ((a * v).abs + 1)) * 2 = (d0.abs / 2) * 2 := by
        rw [Real.div_mul_cancel h2ne, Real.mul_assoc, Real.mul_comm ((a * v).abs + 1) 2,
            Real.div_mul_cancel h2Mne]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      have hl : (d0.abs / (2 * ((a * v).abs + 1)) * ((a * v).abs + 1) * 2) * Real.inv 2 =
          d0.abs / (2 * ((a * v).abs + 1)) * ((a * v).abs + 1) := by
        rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one]
      have hr : (d0.abs / 2 * 2) * Real.inv 2 = d0.abs / 2 := by
        rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one]
      rw [hl, hr] at h2
      exact h2
    rw [hsimp] at s2
    exact Real.lt_of_le_of_lt s1 s2
  have hdh_ge : d0.abs / 2 < dh.abs := by
    have htri := Complex.abs_add_le dh (Complex.ofReal h * (a * v))
    have hsum : dh + Complex.ofReal h * (a * v) = d0 := by
      rw [hdh_eq, Complex.sub_eq_add_neg, Complex.add_assoc,
          Complex.add_comm (-(Complex.ofReal h * (a * v))), Complex.add_neg_cancel, Complex.add_zero]
    rw [hsum] at htri
    have h1 := Real.add_lt_add_left hsmall dh.abs
    have h2 := Real.lt_of_le_of_lt htri h1
    have h3 := Real.add_lt_add_right h2 (-(d0.abs / 2))
    rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h3
    have h4 : d0.abs + -(d0.abs / 2) = d0.abs / 2 := by
      calc d0.abs + -(d0.abs / 2) = (d0.abs / 2 + d0.abs / 2) + -(d0.abs / 2) := by rw [Real.add_halves]
        _ = d0.abs / 2 + (d0.abs / 2 + -(d0.abs / 2)) := Real.add_assoc _ _ _
        _ = d0.abs / 2 := by rw [Real.add_neg_cancel, Real.add_zero]
    rwa [h4] at h3
  have hdh_ne : dh ≠ 0 := fun hz => by
    rw [hz, Complex.abs_zero] at hdh_ge
    exact Real.lt_irrefl 0 (Real.lt_trans (Real.half_pos hd0_pos) hdh_ge)
  -- Exact algebraic identity:
  -- (dh⁻¹ - d0⁻¹) / h - a*v*d0⁻² = h * (a*v)² * dh⁻¹ * d0⁻²
  have hident : (dh.inv - d0.inv) / Complex.ofReal h - a * v * d0.inv ^ 2 =
      Complex.ofReal h * ((a * v) * (a * v)) * (dh.inv * (d0.inv * d0.inv)) := by
    have hHne : Complex.ofReal h ≠ 0 := fun hz => hh (congrArg Complex.re hz)
    have hdiff1 : dh.inv - d0.inv = Complex.ofReal h * (a * v) * (dh.inv * d0.inv) := by
      have h1 : (dh.inv - d0.inv) * (dh * d0) = Complex.ofReal h * (a * v) := by
        rw [Complex.sub_mul]
        have s1 : dh.inv * (dh * d0) = d0 := by
          rw [← Complex.mul_assoc, Complex.inv_mul_cancel hdh_ne, Complex.one_mul]
        have s2 : d0.inv * (dh * d0) = dh := by
          rw [Complex.mul_comm dh d0, ← Complex.mul_assoc, Complex.inv_mul_cancel hne, Complex.one_mul]
        rw [s1, s2, hdh_eq]
        apply Complex.ext
        · change d0.re - (d0.re - (Complex.ofReal h * (a * v)).re) = (Complex.ofReal h * (a * v)).re
          simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
          rw [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
        · change d0.im - (d0.im - (Complex.ofReal h * (a * v)).im) = (Complex.ofReal h * (a * v)).im
          simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
          rw [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
      have h2 := congrArg (fun t => t * (dh.inv * d0.inv)) h1
      have hcancel : (dh * d0) * (dh.inv * d0.inv) = 1 := by
        rw [← Complex.inv_mul_inv hdh_ne hne]
        have hmul_ne : dh * d0 ≠ 0 := fun hz => by
          have := congrArg (fun t => dh.inv * t) hz
          rw [← Complex.mul_assoc, Complex.inv_mul_cancel hdh_ne, Complex.one_mul, Complex.mul_zero] at this
          exact hne this
        exact Complex.mul_inv_cancel hmul_ne
      rw [Complex.mul_assoc, hcancel, Complex.mul_one] at h2
      exact h2
    have hquot : (dh.inv - d0.inv) / Complex.ofReal h = (a * v) * (dh.inv * d0.inv) := by
      rw [hdiff1]
      change (Complex.ofReal h * (a * v) * (dh.inv * d0.inv)) * (Complex.ofReal h).inv = _
      rw [Complex.mul_comm (Complex.ofReal h * (a * v)) (dh.inv * d0.inv), Complex.mul_assoc,
          Complex.mul_comm (Complex.ofReal h) (a * v), Complex.mul_assoc (a * v),
          Complex.mul_inv_cancel hHne, Complex.mul_one, Complex.mul_comm]
    have hpow2 : d0.inv ^ 2 = d0.inv * d0.inv := by
      change d0.inv * (d0.inv * 1) = _; rw [Complex.mul_one]
    rw [hquot, hpow2, ← Complex.mul_sub]
    have hsub2 : dh.inv * d0.inv - d0.inv * d0.inv = (dh.inv - d0.inv) * d0.inv :=
      (Complex.sub_mul _ _ _).symm
    rw [hsub2, hdiff1]
    calc (a * v) * (Complex.ofReal h * (a * v) * (dh.inv * d0.inv) * d0.inv)
        = (a * v) * (Complex.ofReal h * (a * v) * (dh.inv * (d0.inv * d0.inv))) := by
          congr 1; rw [Complex.mul_assoc (Complex.ofReal h * (a * v)), Complex.mul_assoc dh.inv d0.inv d0.inv]
      _ = Complex.ofReal h * ((a * v) * (a * v)) * (dh.inv * (d0.inv * d0.inv)) := by
          rw [← Complex.mul_assoc (a * v) (Complex.ofReal h * (a * v)),
              ← Complex.mul_assoc (a * v) (Complex.ofReal h) (a * v),
              Complex.mul_comm (a * v) (Complex.ofReal h), Complex.mul_assoc (Complex.ofReal h)]
  change ((dh.inv - d0.inv) / Complex.ofReal h - a * v * d0.inv ^ 2).abs < ε
  rw [hident, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul,
      Complex.abs_mul, Complex.abs_ofReal]
  have hinv_abs : ∀ u : Complex, u ≠ 0 → u.inv.abs = Real.inv u.abs := fun u hu => by
    have h := Complex.abs_div (z := 1) hu
    have hl : (1 : Complex) / u = u.inv := Complex.one_mul u.inv
    rw [hl, Complex.abs_one, Real.div_eq_mul_inv, Real.one_mul] at h
    exact h
  rw [Complex.abs_mul d0.inv d0.inv, ← Complex.abs_mul a v, hinv_abs dh hdh_ne, hinv_abs d0 hne]
  have hdh_inv_le : Real.inv dh.abs ≤ 2 * Real.inv d0.abs := by
    have hdh_pos : 0 < dh.abs := Real.lt_trans (Real.half_pos hd0_pos) hdh_ge
    have hdh_abs_ne : dh.abs ≠ 0 := fun hz => by rw [hz] at hdh_pos; exact Real.lt_irrefl 0 hdh_pos
    have hd0_abs_ne : d0.abs ≠ 0 := fun hz => by rw [hz] at hd0_pos; exact Real.lt_irrefl 0 hd0_pos
    have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h1 := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hdh_ge) (Real.le_of_lt (Real.inv_pos hdh_pos))
    rw [Real.mul_inv_cancel hdh_abs_ne] at h1
    have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_of_lt (Real.mul_pos h2pos (Real.inv_pos hd0_pos)))
    rw [Real.mul_one] at h2
    have hl : (2 * Real.inv d0.abs) * (d0.abs / 2 * Real.inv dh.abs) = Real.inv dh.abs := by
      have h2ne : (2 : Real) ≠ 0 := fun hz => by
        have : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
        rw [hz] at this; exact Real.lt_irrefl 0 this
      calc (2 * Real.inv d0.abs) * (d0.abs / 2 * Real.inv dh.abs)
          = (2 * Real.inv 2) * (Real.inv d0.abs * d0.abs) * Real.inv dh.abs := by
            rw [Real.div_eq_mul_inv, ← Real.mul_assoc, ← Real.mul_assoc,
                Real.mul_assoc 2 (Real.inv d0.abs) d0.abs,
                Real.mul_assoc 2 (Real.inv d0.abs * d0.abs) (Real.inv 2),
                Real.mul_comm (Real.inv d0.abs * d0.abs) (Real.inv 2),
                ← Real.mul_assoc 2 (Real.inv 2)]
        _ = 1 * 1 * Real.inv dh.abs := by rw [Real.mul_inv_cancel h2ne, Real.inv_mul_cancel hd0_abs_ne]
        _ = Real.inv dh.abs := by rw [Real.one_mul, Real.one_mul]
    rwa [hl] at h2
  have hav_le : (a * v).abs ≤ (a * v).abs + 1 := by
    have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
    have := Real.add_le_add_left h1 (a * v).abs; rwa [Real.add_zero] at this
  have hprod_le : (a * v).abs * (a * v).abs ≤ ((a * v).abs + 1) * ((a * v).abs + 1) := by
    have s1 := Real.mul_le_mul_of_nonneg_right hav_le (Complex.abs_nonneg (a * v))
    have s2 := Real.mul_le_mul_of_nonneg_left hav_le (Real.le_of_lt hM)
    exact Real.le_trans s1 s2
  have hinv3_le : Real.inv dh.abs * (Real.inv d0.abs * Real.inv d0.abs) ≤
      2 * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs)) := by
    have hnn := Real.mul_nonneg (Real.le_of_lt (Real.inv_pos hd0_pos)) (Real.le_of_lt (Real.inv_pos hd0_pos))
    have s1 := Real.mul_le_mul_of_nonneg_right hdh_inv_le hnn
    rwa [Real.mul_assoc] at s1
  have hstep1 : Real.abs h * ((a * v).abs * (a * v).abs) * (Real.inv dh.abs * (Real.inv d0.abs * Real.inv d0.abs)) ≤
      Real.abs h * (((a * v).abs + 1) * ((a * v).abs + 1)) * (2 * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))) := by
    have p1 := Real.mul_le_mul_of_nonneg_left hprod_le (Real.abs_nonneg h)
    have p2 := Real.mul_le_mul_of_nonneg_right p1 (Real.mul_nonneg (Real.le_of_lt (Real.inv_pos (Real.lt_trans (Real.half_pos hd0_pos) hdh_ge)))
      (Real.mul_nonneg (Real.le_of_lt (Real.inv_pos hd0_pos)) (Real.le_of_lt (Real.inv_pos hd0_pos))))
    have p3 := Real.mul_le_mul_of_nonneg_left hinv3_le (Real.mul_nonneg (Real.abs_nonneg h) (Real.mul_nonneg (Real.le_of_lt hM) (Real.le_of_lt hM)))
    exact Real.le_trans p2 p3
  have hpos_coeff : 0 < (2 * ((a * v).abs + 1) * ((a * v).abs + 1)) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs)) :=
    Real.mul_pos hdenom_pos (Real.mul_pos (Real.inv_pos hd0_pos) (Real.mul_pos (Real.inv_pos hd0_pos) (Real.inv_pos hd0_pos)))
  have hstep2 := Real.mul_lt_mul_of_pos_right hlt2 hpos_coeff
  have hrearr : Real.abs h * (((a * v).abs + 1) * ((a * v).abs + 1)) * (2 * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))) =
      Real.abs h * ((2 * ((a * v).abs + 1) * ((a * v).abs + 1)) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))) := by
    calc Real.abs h * (((a * v).abs + 1) * ((a * v).abs + 1)) * (2 * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs)))
        = Real.abs h * ((((a * v).abs + 1) * ((a * v).abs + 1)) * (2 * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs)))) := Real.mul_assoc _ _ _
      _ = Real.abs h * ((2 * ((a * v).abs + 1) * ((a * v).abs + 1)) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))) := by
          congr 1
          rw [← Real.mul_assoc, Real.mul_comm (((a * v).abs + 1) * ((a * v).abs + 1)) 2, ← Real.mul_assoc 2]
  have hcancel_rhs : (ε * (d0.abs * d0.abs * d0.abs)) / (2 * ((a * v).abs + 1) * ((a * v).abs + 1)) *
      ((2 * ((a * v).abs + 1) * ((a * v).abs + 1)) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))) = ε := by
    have hden_ne : 2 * ((a * v).abs + 1) * ((a * v).abs + 1) ≠ 0 := fun hz => by
      rw [hz] at hdenom_pos; exact Real.lt_irrefl 0 hdenom_pos
    have hd0_abs_ne : d0.abs ≠ 0 := fun hz => by rw [hz] at hd0_pos; exact Real.lt_irrefl 0 hd0_pos
    rw [← Real.mul_assoc, Real.div_mul_cancel hden_ne]
    calc ε * (d0.abs * d0.abs * d0.abs) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))
        = ε * ((d0.abs * d0.abs * d0.abs) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))) := Real.mul_assoc _ _ _
      _ = ε * 1 := by
          congr 1
          calc (d0.abs * d0.abs * d0.abs) * (Real.inv d0.abs * (Real.inv d0.abs * Real.inv d0.abs))
              = (d0.abs * d0.abs) * ((d0.abs * Real.inv d0.abs) * (Real.inv d0.abs * Real.inv d0.abs)) := by
                rw [Real.mul_assoc (d0.abs * d0.abs), ← Real.mul_assoc d0.abs (Real.inv d0.abs)]
            _ = (d0.abs * d0.abs) * (Real.inv d0.abs * Real.inv d0.abs) := by
                rw [Real.mul_inv_cancel hd0_abs_ne, Real.one_mul]
            _ = (d0.abs * Real.inv d0.abs) * (d0.abs * Real.inv d0.abs) := Real.mul_mul_mul_comm _ _ _ _
            _ = 1 := by rw [Real.mul_inv_cancel hd0_abs_ne, Real.mul_one]
      _ = ε := Real.mul_one ε
  rw [hrearr] at hstep1
  rw [hcancel_rhs] at hstep2
  exact Real.lt_of_le_of_lt hstep1 hstep2

/-- Directional derivative of `w ↦ (1 - a * w.conj)⁻¹` when `1 - a * w.conj ≠ 0`. -/
theorem hasDirDeriv_inv_linear_conj {a v w : Complex} (hne : 1 - a * w.conj ≠ 0) :
    HasDirDeriv v (fun u => (1 - a * u.conj).inv) w (a * v.conj * (1 - a * w.conj).inv ^ 2) := by
  have h := hasDirDeriv_inv_linear (a := a) (v := v.conj) (w := w.conj) hne
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  refine ⟨δ, hδ, fun t ht habs => ?_⟩
  have hconj : (w + Complex.ofReal t * v).conj = w.conj + Complex.ofReal t * v.conj := by
    rw [Complex.conj_add, Complex.conj_mul, Complex.conj_ofReal]
  dsimp only []
  rw [hconj]
  exact h1 t ht habs

/-- Power rule for `w ↦ (1 - a * w)⁻ⁿ`. -/
theorem hasDirDeriv_inv_linear_pow {a v w : Complex} (hne : 1 - a * w ≠ 0) (n : Nat) :
    HasDirDeriv v (fun u => (1 - a * u).inv ^ n) w
      (Complex.ofNat n * a * v * (1 - a * w).inv ^ (n + 1)) := by
  induction n with
  | zero =>
    have h0 : Complex.ofNat 0 * a * v * (1 - a * w).inv ^ 1 = 0 := by
      change 0 * a * v * _ = 0
      rw [Complex.zero_mul, Complex.zero_mul, Complex.zero_mul]
    rw [h0]; exact hasDirDeriv_const v 1 w
  | succ k ih =>
    have h1 := hasDirDeriv_mul (hasDirDeriv_inv_linear (v := v) hne) ih
    have heq : a * v * (1 - a * w).inv ^ 2 * (1 - a * w).inv ^ k +
        (1 - a * w).inv * (Complex.ofNat k * a * v * (1 - a * w).inv ^ (k + 1)) =
        Complex.ofNat (k + 1) * a * v * (1 - a * w).inv ^ (k + 2) := by
      have hpow : ∀ m : Nat, (1 - a * w).inv ^ 2 * (1 - a * w).inv ^ m = (1 - a * w).inv ^ (m + 2) := fun m => by
        change ((1 - a * w).inv * ((1 - a * w).inv * 1)) * (1 - a * w).inv ^ m = _
        rw [Complex.mul_one, Complex.mul_assoc]; rfl
      have hpow1 : (1 - a * w).inv * (1 - a * w).inv ^ (k + 1) = (1 - a * w).inv ^ (k + 2) := rfl
      rw [Complex.mul_assoc (a * v), hpow k]
      have h2 : (1 - a * w).inv * (Complex.ofNat k * a * v * (1 - a * w).inv ^ (k + 1)) =
          Complex.ofNat k * a * v * (1 - a * w).inv ^ (k + 2) := by
        rw [← Complex.mul_assoc, Complex.mul_comm (1 - a * w).inv (Complex.ofNat k * a * v),
            Complex.mul_assoc, hpow1]
      rw [h2]
      have hof : Complex.ofNat (k + 1) = 1 + Complex.ofNat k := by
        unfold Complex.ofNat
        rw [Real.ofNat_add, Real.add_comm, Complex.ofReal_add]; rfl
      rw [hof, Complex.right_distrib, Complex.right_distrib, Complex.right_distrib, Complex.one_mul]
    rw [heq] at h1
    exact h1

/-- Power rule for `w ↦ (1 - a * w.conj)⁻ⁿ`. -/
theorem hasDirDeriv_inv_linear_conj_pow {a v w : Complex} (hne : 1 - a * w.conj ≠ 0) (n : Nat) :
    HasDirDeriv v (fun u => (1 - a * u.conj).inv ^ n) w
      (Complex.ofNat n * a * v.conj * (1 - a * w.conj).inv ^ (n + 1)) := by
  have h := hasDirDeriv_inv_linear_pow (a := a) (v := v.conj) (w := w.conj) hne n
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  refine ⟨δ, hδ, fun t ht habs => ?_⟩
  have hconj : (w + Complex.ofReal t * v).conj = w.conj + Complex.ofReal t * v.conj := by
    rw [Complex.conj_add, Complex.conj_mul, Complex.conj_ofReal]
  dsimp only []
  rw [hconj]
  exact h1 t ht habs

/-- Squared modulus of the normalized Bergman kernel: `|k_z(w)|² = (1 - |z|²)² / |1 - z̄ w|⁴`. -/
noncomputable def kzSq (z w : Complex) : Complex :=
  Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) *
    (1 - z.conj * w).inv ^ 2 * (1 - z * w.conj).inv ^ 2

/-- Elementary `(p, q)` Bergman derivative term:
`(p+1)!(q+1)! z̄^p z^q (1 - |z|²)² (1 - z̄ w)^{-(p+2)} (1 - z w̄)^{-(q+2)}`. -/
noncomputable def kzTerm (z : Complex) (p q : Nat) (w : Complex) : Complex :=
  Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
    Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) *
    (1 - z.conj * w).inv ^ (p + 2) * (1 - z * w.conj).inv ^ (q + 2)

theorem kzTerm_zero (z w : Complex) : kzTerm z 0 0 w = kzSq z w := by
  unfold kzTerm kzSq
  have h1 : Complex.ofNat (fact 1 * fact 1) = 1 := rfl
  have h2 : z.conj ^ 0 = 1 := rfl
  have h3 : z ^ 0 = 1 := rfl
  rw [h1, h2, h3, Complex.one_mul, Complex.mul_one, Complex.one_mul]

/-- Exact directional derivative of `kzTerm z p q`:
`D_v (kzTerm z p q) = v * kzTerm z (p + 1) q + v̄ * kzTerm z p (q + 1)`. -/
theorem hasDirDeriv_kzTerm {z w : Complex} (hz : openDisk z) (hw : openDisk w)
    (v : Complex) (p q : Nat) :
    HasDirDeriv v (kzTerm z p q) w (v * kzTerm z (p + 1) q w + v.conj * kzTerm z p (q + 1) w) := by
  have hne1 : 1 - z.conj * w ≠ 0 := Complex.one_sub_mul_ne_zero (openDisk_subset_closedDisk hz) hw
  have hne2 : 1 - z * w.conj ≠ 0 := by
    have : z = z.conj.conj := by
      apply Complex.ext
      · rfl
      · change z.im = -(-z.im); exact (Real.neg_neg z.im).symm
    have hzc : closedDisk z.conj := by unfold closedDisk; rw [Complex.normSq_conj]; exact openDisk_subset_closedDisk hz
    have hwc : openDisk w.conj := by unfold openDisk; rw [Complex.normSq_conj]; exact hw
    rw [this]; exact Complex.one_sub_mul_ne_zero hzc hwc
  let C := Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
    Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
  have hprod := hasDirDeriv_mul
    (hasDirDeriv_inv_linear_pow (a := z.conj) (v := v) hne1 (p + 2))
    (hasDirDeriv_inv_linear_conj_pow (a := z) (v := v) hne2 (q + 2))
  have hscaled := hasDirDeriv_mul_const (c := C) hprod
  have hfun : (fun u => C * ((1 - z.conj * u).inv ^ (p + 2) * (1 - z * u.conj).inv ^ (q + 2))) = kzTerm z p q := by
    funext u; unfold kzTerm; dsimp only [C]; rw [← Complex.mul_assoc]
  rw [hfun] at hscaled
  have hrhs : C * (Complex.ofNat (p + 2) * z.conj * v * (1 - z.conj * w).inv ^ (p + 3) * (1 - z * w.conj).inv ^ (q + 2) +
      (1 - z.conj * w).inv ^ (p + 2) * (Complex.ofNat (q + 2) * z * v.conj * (1 - z * w.conj).inv ^ (q + 3))) =
      v * kzTerm z (p + 1) q w + v.conj * kzTerm z p (q + 1) w := by
    rw [Complex.left_distrib]
    congr 1
    · unfold kzTerm; dsimp only [C]
      have hf : Complex.ofNat (fact (p + 2) * fact (q + 1)) =
          Complex.ofNat (fact (p + 1) * fact (q + 1)) * Complex.ofNat (p + 2) := by
        unfold Complex.ofNat
        rw [← Complex.ofReal_mul, ← Real.ofNat_mul]
        have : fact (p + 2) * fact (q + 1) = fact (p + 1) * fact (q + 1) * (p + 2) := by
          change (p + 2) * fact (p + 1) * fact (q + 1) = _
          rw [Nat.mul_comm (p + 2) (fact (p + 1)), Nat.mul_assoc, Nat.mul_comm (p + 2) (fact (q + 1)), ← Nat.mul_assoc]
        rw [this]
      rw [hf]
      -- Both sides are products of the exact same 7 factors in `Complex`
      let A1 := Complex.ofNat (fact (p + 1) * fact (q + 1))
      let A2 := z.conj ^ p
      let A3 := z ^ q
      let A4 := Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
      let A5 := Complex.ofNat (p + 2)
      let A6 := z.conj
      let A7 := (1 - z.conj * w).inv ^ (p + 3)
      let A8 := (1 - z * w.conj).inv ^ (q + 2)
      change A1 * A2 * A3 * A4 * (A5 * A6 * v * A7 * A8) =
        v * (A1 * A5 * (A6 * A2) * A3 * A4 * A7 * A8)
      -- Move `v`, `A5`, `A6` to the right places using comm & assoc
      have r1 : A1 * A5 * (A6 * A2) = (A1 * A2) * (A5 * A6) := by
        calc A1 * A5 * (A6 * A2) = A1 * (A5 * (A6 * A2)) := Complex.mul_assoc _ _ _
          _ = A1 * (A2 * (A5 * A6)) := by
              rw [Complex.mul_comm A6 A2, ← Complex.mul_assoc A5 A2 A6, Complex.mul_comm A5 A2, Complex.mul_assoc]
          _ = (A1 * A2) * (A5 * A6) := (Complex.mul_assoc _ _ _).symm
      rw [r1]
      calc A1 * A2 * A3 * A4 * (A5 * A6 * v * A7 * A8)
          = (A1 * A2 * A3 * A4) * (v * (A5 * A6)) * (A7 * A8) := by
            rw [Complex.mul_assoc (A5 * A6 * v) A7 A8, ← Complex.mul_assoc, Complex.mul_comm (A5 * A6) v]
        _ = v * ((A1 * A2 * (A5 * A6)) * A3 * A4) * (A7 * A8) := by
            congr 1
            calc A1 * A2 * A3 * A4 * (v * (A5 * A6))
                = v * (A1 * A2 * A3 * A4 * (A5 * A6)) := by
                  rw [← Complex.mul_assoc, Complex.mul_comm (A1 * A2 * A3 * A4) v, Complex.mul_assoc]
              _ = v * (A1 * A2 * (A5 * A6) * A3 * A4) := by
                  congr 1
                  rw [Complex.mul_assoc (A1 * A2) A3 A4, Complex.mul_assoc (A1 * A2),
                      Complex.mul_comm (A3 * A4) (A5 * A6), ← Complex.mul_assoc, ← Complex.mul_assoc]
        _ = v * (A1 * A2 * (A5 * A6) * A3 * A4 * A7 * A8) := by
            rw [Complex.mul_assoc v, Complex.mul_assoc (A1 * A2 * (A5 * A6) * A3 * A4) A7 A8]
    · unfold kzTerm; dsimp only [C]
      have hf : Complex.ofNat (fact (p + 1) * fact (q + 2)) =
          Complex.ofNat (fact (p + 1) * fact (q + 1)) * Complex.ofNat (q + 2) := by
        unfold Complex.ofNat
        rw [← Complex.ofReal_mul, ← Real.ofNat_mul]
        have : fact (p + 1) * fact (q + 2) = fact (p + 1) * fact (q + 1) * (q + 2) := by
          change fact (p + 1) * ((q + 2) * fact (q + 1)) = _
          rw [Nat.mul_comm (q + 2) (fact (q + 1)), ← Nat.mul_assoc]
        rw [this]
      rw [hf]
      let A1 := Complex.ofNat (fact (p + 1) * fact (q + 1))
      let A2 := z.conj ^ p
      let A3 := z ^ q
      let A4 := Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
      let A5 := Complex.ofNat (q + 2)
      let A6 := z
      let A7 := (1 - z.conj * w).inv ^ (p + 2)
      let A8 := (1 - z * w.conj).inv ^ (q + 3)
      change A1 * A2 * A3 * A4 * (A7 * (A5 * A6 * v.conj * A8)) =
        v.conj * (A1 * A5 * A2 * (A6 * A3) * A4 * A7 * A8)
      have r1 : A1 * A5 * A2 * (A6 * A3) = (A1 * A2 * A3) * (A5 * A6) := by
        calc A1 * A5 * A2 * (A6 * A3)
            = (A1 * A2) * (A5 * (A6 * A3)) := by
              rw [Complex.mul_assoc A1 A5 A2, Complex.mul_comm A5 A2, ← Complex.mul_assoc A1 A2 A5, Complex.mul_assoc]
          _ = (A1 * A2) * (A3 * (A5 * A6)) := by
              congr 1; rw [Complex.mul_comm A6 A3, ← Complex.mul_assoc A5 A3 A6, Complex.mul_comm A5 A3, Complex.mul_assoc]
          _ = (A1 * A2 * A3) * (A5 * A6) := (Complex.mul_assoc _ _ _).symm
      rw [r1]
      calc A1 * A2 * A3 * A4 * (A7 * (A5 * A6 * v.conj * A8))
          = (A1 * A2 * A3 * A4) * (v.conj * (A5 * A6)) * (A7 * A8) := by
            rw [Complex.mul_assoc (A1 * A2 * A3 * A4)]
            congr 1
            calc A7 * (A5 * A6 * v.conj * A8)
                = (A5 * A6 * v.conj) * (A7 * A8) := by
                  rw [Complex.mul_comm A7, Complex.mul_assoc (A5 * A6 * v.conj), Complex.mul_comm A8 A7]
              _ = v.conj * (A5 * A6) * (A7 * A8) := by rw [Complex.mul_comm (A5 * A6) v.conj]
        _ = v.conj * ((A1 * A2 * A3 * (A5 * A6)) * A4) * (A7 * A8) := by
            congr 1
            calc A1 * A2 * A3 * A4 * (v.conj * (A5 * A6))
                = v.conj * (A1 * A2 * A3 * A4 * (A5 * A6)) := by
                  rw [← Complex.mul_assoc, Complex.mul_comm (A1 * A2 * A3 * A4) v.conj, Complex.mul_assoc]
              _ = v.conj * (A1 * A2 * A3 * (A5 * A6) * A4) := by
                  congr 1
                  rw [Complex.mul_assoc (A1 * A2 * A3) A4 (A5 * A6), Complex.mul_comm A4 (A5 * A6), ← Complex.mul_assoc]
        _ = v.conj * (A1 * A2 * A3 * (A5 * A6) * A4 * A7 * A8) := by
            rw [Complex.mul_assoc v.conj, Complex.mul_assoc (A1 * A2 * A3 * (A5 * A6) * A4) A7 A8]
  rw [hrhs] at hscaled
  exact hscaled

/-- Wirtinger expansion coefficients `γ_{α, p}` for `D^α = ∂_x^{α₁} ∂_y^{α₂} = ∑_{p=0}^{|α|} γ_{α,p} ∂_w^p ∂_{w̄}^{|α|-p}`. -/
def wirtingerCoeff : Nat → Nat → Nat → Complex
  | 0, 0, p => if p = 0 then 1 else 0
  | α₁ + 1, α₂, p =>
      (if p = 0 then 0 else wirtingerCoeff α₁ α₂ (p - 1)) + wirtingerCoeff α₁ α₂ p
  | 0, α₂ + 1, p =>
      Complex.I * ((if p = 0 then 0 else wirtingerCoeff 0 α₂ (p - 1)) - wirtingerCoeff 0 α₂ p)

theorem wirtingerCoeff_succ_left (α₁ α₂ p : Nat) :
    wirtingerCoeff (α₁ + 1) α₂ p =
      (if p = 0 then 0 else wirtingerCoeff α₁ α₂ (p - 1)) + wirtingerCoeff α₁ α₂ p := by
  simp [wirtingerCoeff]

theorem wirtingerCoeff_zero_succ (α₂ p : Nat) :
    wirtingerCoeff 0 (α₂ + 1) p =
      Complex.I * ((if p = 0 then 0 else wirtingerCoeff 0 α₂ (p - 1)) - wirtingerCoeff 0 α₂ p) := by
  simp [wirtingerCoeff]

theorem wirtingerCoeff_gt (α₁ α₂ p : Nat) (hp : α₁ + α₂ < p) :
    wirtingerCoeff α₁ α₂ p = 0 := by
  induction α₁ generalizing p with
  | zero =>
    induction α₂ generalizing p with
    | zero =>
      unfold wirtingerCoeff; have hne : p ≠ 0 := by omega
      simp [hne]
    | succ k ih =>
      unfold wirtingerCoeff
      have hne : p ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [ih (p - 1) (by omega), ih p (by omega), Complex.sub_self, Complex.mul_zero]
  | succ k ih =>
    unfold wirtingerCoeff
    have hne : p ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [ih (p - 1) (by omega), ih p (by omega), Complex.add_zero]

/-- Algebraic identity: `∑_{p=0}^{|α|} γ_{α,p} u^p v^{|α|-p} = (u + v)^{α₁} (i(u - v))^{α₂}`. -/
theorem wirtinger_eval (α₁ α₂ : Nat) (u v : Complex) :
    csum (α₁ + α₂ + 1) (fun p => wirtingerCoeff α₁ α₂ p * u ^ p * v ^ (α₁ + α₂ - p)) =
    (u + v) ^ α₁ * (Complex.I * (u - v)) ^ α₂ := by
  have hshift : ∀ (n : Nat) (c : Nat → Complex), c (n + 1) = 0 →
      csum (n + 2) (fun p => (if p = 0 then 0 else c (p - 1)) * u ^ p * v ^ (n + 1 - p)) =
      u * csum (n + 1) (fun p => c p * u ^ p * v ^ (n - p)) := by
    intro n c _
    rw [csum_mul_left]
    -- Split off p = 0 from LHS
    have hsplit0 : ∀ (m : Nat) (g : Nat → Complex),
        csum (m + 1) g = g 0 + csum m (fun k => g (k + 1)) := by
      intro m g
      induction m with
      | zero => simp [csum, Complex.zero_add, Complex.add_zero]
      | succ k ih =>
        change csum (k + 1) g + g (k + 1) = g 0 + (csum k (fun j => g (j + 1)) + g (k + 1))
        rw [ih, Complex.add_assoc]
    rw [hsplit0]
    simp only [↓reduceIte, Complex.zero_mul, Complex.zero_add]
    congr 1; funext p
    have hne : p + 1 ≠ 0 := Nat.succ_ne_zero p
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have hsubp : n + 1 - (p + 1) = n - p := Nat.succ_sub_succ n p
    rw [hsubp, Complex.pow_succ]
    calc c p * (u * u ^ p) * v ^ (n - p)
        = (u * (c p * u ^ p)) * v ^ (n - p) := by
          congr 1; rw [← Complex.mul_assoc, Complex.mul_comm (c p) u, Complex.mul_assoc]
      _ = u * (c p * u ^ p * v ^ (n - p)) := Complex.mul_assoc _ _ _
  have hstay : ∀ (n : Nat) (c : Nat → Complex), c (n + 1) = 0 →
      csum (n + 2) (fun p => c p * u ^ p * v ^ (n + 1 - p)) =
      v * csum (n + 1) (fun p => c p * u ^ p * v ^ (n - p)) := by
    intro n c hzero
    change csum (n + 1) (fun p => c p * u ^ p * v ^ (n + 1 - p)) +
        c (n + 1) * u ^ (n + 1) * v ^ (n + 1 - (n + 1)) =
      v * csum (n + 1) (fun p => c p * u ^ p * v ^ (n - p))
    rw [hzero, Complex.zero_mul, Complex.zero_mul, Complex.add_zero, csum_mul_left]
    have hcongr : ∀ (m : Nat) (f g : Nat → Complex), (∀ k, k < m → f k = g k) → csum m f = csum m g := by
      intro m f g hfg
      induction m with
      | zero => rfl
      | succ k ih => simp only [csum, ih (fun j hj => hfg j (Nat.lt_succ_of_lt hj)), hfg k (Nat.lt_succ_self k)]
    apply hcongr
    intro p hp
    have hsub : n + 1 - p = (n - p) + 1 := by omega
    rw [hsub, Complex.pow_succ, Complex.mul_comm v (v ^ (n - p)), ← Complex.mul_assoc, Complex.mul_comm _ v]
  induction α₁ with
  | zero =>
    induction α₂ with
    | zero =>
      simp only [Nat.zero_add, csum, wirtingerCoeff, ↓reduceIte, Complex.zero_add, Complex.one_mul]
      change 1 * 1 = 1 * 1; rfl
    | succ k ih =>
      have hzero : wirtingerCoeff 0 k (k + 1) = 0 := wirtingerCoeff_gt 0 k (k + 1) (by omega)
      have h1 : csum (0 + (k + 1) + 1) (fun p => wirtingerCoeff 0 (k + 1) p * u ^ p * v ^ (0 + (k + 1) - p)) =
          Complex.I * (csum (k + 2) (fun p => (if p = 0 then 0 else wirtingerCoeff 0 k (p - 1)) * u ^ p * v ^ (k + 1 - p)) -
            csum (k + 2) (fun p => wirtingerCoeff 0 k p * u ^ p * v ^ (k + 1 - p))) := by
        simp only [Nat.zero_add]
        rw [Complex.mul_sub, csum_mul_left, csum_mul_left]
        have hsub : ∀ (m : Nat) (f g : Nat → Complex), csum m (fun p => f p - g p) = csum m f - csum m g := by
          intro m f g
          induction m with
          | zero => simp [csum, Complex.sub_self]
          | succ j ihj =>
            simp only [csum, ihj]
            apply Complex.ext
            · change ((csum j f).re - (csum j g).re) + ((f j).re - (g j).re) = ((csum j f).re + (f j).re) - ((csum j g).re + (g j).re)
              simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
            · change ((csum j f).im - (csum j g).im) + ((f j).im - (g j).im) = ((csum j f).im + (f j).im) - ((csum j g).im + (g j).im)
              simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
        rw [← hsub]
        congr 1; funext p
        rw [wirtingerCoeff_zero_succ]
        rw [Complex.mul_sub, Complex.sub_mul, Complex.sub_mul]
        congr 1
        · rw [Complex.mul_assoc Complex.I, Complex.mul_assoc Complex.I]
        · rw [Complex.mul_assoc Complex.I, Complex.mul_assoc Complex.I]
      rw [h1, hshift k (wirtingerCoeff 0 k) hzero, hstay k (wirtingerCoeff 0 k) hzero, ← Complex.sub_mul]
      simp only [Nat.zero_add] at ih ⊢
      rw [ih]
      change Complex.I * ((u - v) * (1 * (Complex.I * (u - v)) ^ k)) = 1 * (Complex.I * (u - v)) ^ (k + 1)
      rw [Complex.one_mul, Complex.one_mul, Complex.pow_succ, Complex.mul_assoc]
  | succ k ih =>
    have hzero : wirtingerCoeff k α₂ (k + α₂ + 1) = 0 := wirtingerCoeff_gt k α₂ (k + α₂ + 1) (by omega)
    have hidx : k + 1 + α₂ + 1 = (k + α₂) + 2 := by omega
    have hidx2 : ∀ p, k + 1 + α₂ - p = (k + α₂) + 1 - p := fun p => by omega
    have h1 : csum (k + 1 + α₂ + 1) (fun p => wirtingerCoeff (k + 1) α₂ p * u ^ p * v ^ (k + 1 + α₂ - p)) =
        csum ((k + α₂) + 2) (fun p => (if p = 0 then 0 else wirtingerCoeff k α₂ (p - 1)) * u ^ p * v ^ ((k + α₂) + 1 - p)) +
        csum ((k + α₂) + 2) (fun p => wirtingerCoeff k α₂ p * u ^ p * v ^ ((k + α₂) + 1 - p)) := by
      rw [hidx, ← csum_add]
      congr 1; funext p
      rw [hidx2 p, wirtingerCoeff_succ_left]
      rw [Complex.right_distrib, Complex.right_distrib]
    rw [h1, hshift (k + α₂) (wirtingerCoeff k α₂) hzero, hstay (k + α₂) (wirtingerCoeff k α₂) hzero,
        ← Complex.right_distrib, ih, Complex.pow_succ, Complex.mul_assoc]

/-- Evaluation at `(u, v) = (z₀.conj, z₀)` yields `(2 Re z₀)^{α₁} (2 Im z₀)^{α₂}`. -/
theorem wirtinger_eval_boundary (α₁ α₂ : Nat) (z₀ : Complex) :
    csum (α₁ + α₂ + 1) (fun p => wirtingerCoeff α₁ α₂ p * z₀.conj ^ p * z₀ ^ (α₁ + α₂ - p)) =
    Complex.ofReal (2 * z₀.re) ^ α₁ * Complex.ofReal (2 * z₀.im) ^ α₂ := by
  rw [wirtinger_eval]
  have h1 : z₀.conj + z₀ = Complex.ofReal (2 * z₀.re) := by
    apply Complex.ext
    · change z₀.re + z₀.re = 2 * z₀.re
      have h2 : (2 : Real) = 1 + 1 := by
        show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
        rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
      rw [h2, Real.right_distrib, Real.one_mul]
    · change -z₀.im + z₀.im = 0; exact Real.neg_add_cancel z₀.im
  have h2 : Complex.I * (z₀.conj - z₀) = Complex.ofReal (2 * z₀.im) := by
    apply Complex.ext
    · change 0 * (z₀.re - z₀.re) - 1 * (-z₀.im - z₀.im) = 2 * z₀.im
      rw [Real.zero_mul, Real.one_mul, Real.zero_sub, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
      have h2' : (2 : Real) = 1 + 1 := by
        show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
        rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
      rw [h2', Real.right_distrib, Real.one_mul]
    · change 0 * (-z₀.im - z₀.im) + 1 * (z₀.re - z₀.re) = 0
      rw [Real.zero_mul, Real.sub_self, Real.mul_zero, Real.add_zero]
  rw [h1, h2]

/-- Inductive specification of iterated real partial derivatives `D^α f = ∂_x^{α₁} ∂_y^{α₂} f` on `𝔻`. -/
def HasIteratedPartial (f : Complex → Complex) : Nat → Nat → (Complex → Complex) → Prop
  | 0, 0, g => ∀ w, openDisk w → g w = f w
  | α₁ + 1, α₂, g => ∃ f', HasIteratedPartial f α₁ α₂ f' ∧ ∀ w, openDisk w → HasPartialX f' w (g w)
  | 0, α₂ + 1, g => ∃ f', HasIteratedPartial f 0 α₂ f' ∧ ∀ w, openDisk w → HasPartialY f' w (g w)

/-- Explicit formula for `D_w^α (|k_z(w)|²)`. -/
noncomputable def kzSqDeriv (z : Complex) (α₁ α₂ : Nat) (w : Complex) : Complex :=
  csum (α₁ + α₂ + 1) (fun p => wirtingerCoeff α₁ α₂ p * kzTerm z p (α₁ + α₂ - p) w)

/-- **Exact Differentiation Theorem**: For every `z ∈ 𝔻` and every multi-index `α = (α₁, α₂) ∈ ℕ²`,
the iterated real partial derivative `D_w^α (|k_z(w)|²)` equals `kzSqDeriv z α₁ α₂ w` on `𝔻`. -/
theorem hasIteratedPartial_kzSq {z : Complex} (hz : openDisk z) (α₁ α₂ : Nat) :
    HasIteratedPartial (kzSq z) α₁ α₂ (kzSqDeriv z α₁ α₂) := by
  -- Helper: applying `HasDirDeriv v` to `kzSqDeriv` shifts the Wirtinger sum
  have hstep : ∀ (n : Nat) (c : Nat → Complex) (v : Complex) (w : Complex),
      openDisk w → c (n + 1) = 0 →
      HasDirDeriv v (fun u => csum (n + 1) (fun p => c p * kzTerm z p (n - p) u)) w
        (csum (n + 2) (fun p =>
          (v * (if p = 0 then 0 else c (p - 1)) + v.conj * c p) * kzTerm z p (n + 1 - p) w)) := by
    intro n c v w hw hzero
    have hderiv := hasDirDeriv_csum (v := v) (n := n + 1)
      (f := fun p u => c p * kzTerm z p (n - p) u)
      (d := fun p u => c p * (v * kzTerm z (p + 1) (n - p) u + v.conj * kzTerm z p (n - p + 1) u))
      (w := w)
      (fun p _ => hasDirDeriv_mul_const (hasDirDeriv_kzTerm hz hw v p (n - p)))
    -- Show the two finite sums are equal
    have hsum_eq : csum (n + 1) (fun p => c p * (v * kzTerm z (p + 1) (n - p) w + v.conj * kzTerm z p (n - p + 1) w)) =
        csum (n + 2) (fun p => (v * (if p = 0 then 0 else c (p - 1)) + v.conj * c p) * kzTerm z p (n + 1 - p) w) := by
      have hsplit0 : ∀ (m : Nat) (g : Nat → Complex), csum (m + 1) g = g 0 + csum m (fun k => g (k + 1)) := by
        intro m g; induction m with
        | zero => simp [csum, Complex.zero_add, Complex.add_zero]
        | succ k ih =>
          change csum (k + 1) g + g (k + 1) = g 0 + (csum k (fun j => g (j + 1)) + g (k + 1))
          rw [ih, Complex.add_assoc]
      have hcongr : ∀ (m : Nat) (f g : Nat → Complex), (∀ k, k < m → f k = g k) → csum m f = csum m g := by
        intro m f g hfg; induction m with
        | zero => rfl
        | succ k ih => simp only [csum, ih (fun j hj => hfg j (Nat.lt_succ_of_lt hj)), hfg k (Nat.lt_succ_self k)]
      have hl : csum (n + 1) (fun p => c p * (v * kzTerm z (p + 1) (n - p) w + v.conj * kzTerm z p (n - p + 1) w)) =
          csum (n + 1) (fun p => v * c p * kzTerm z (p + 1) (n - p) w) +
          csum (n + 1) (fun p => v.conj * c p * kzTerm z p (n - p + 1) w) := by
        rw [← csum_add]; apply hcongr; intro p _
        rw [Complex.left_distrib, ← Complex.mul_assoc, ← Complex.mul_assoc,
            Complex.mul_comm (c p) v, Complex.mul_comm (c p) v.conj]
      have hr : csum (n + 2) (fun p => (v * (if p = 0 then 0 else c (p - 1)) + v.conj * c p) * kzTerm z p (n + 1 - p) w) =
          csum (n + 2) (fun p => v * (if p = 0 then 0 else c (p - 1)) * kzTerm z p (n + 1 - p) w) +
          csum (n + 2) (fun p => v.conj * c p * kzTerm z p (n + 1 - p) w) := by
        rw [← csum_add]; apply hcongr; intro p _; rw [Complex.right_distrib]
      rw [hl, hr]
      congr 1
      · symm
        rw [hsplit0]
        have h0 : (if (0 : Nat) = 0 then (0 : Complex) else c (0 - 1)) = 0 := rfl
        rw [h0, Complex.mul_zero, Complex.zero_mul, Complex.zero_add]
        apply hcongr; intro p _
        have hsubp : n + 1 - (p + 1) = n - p := Nat.succ_sub_succ n p
        have hsub1 : p + 1 - 1 = p := Nat.add_sub_cancel p 1
        have hite : (if p + 1 = 0 then (0 : Complex) else c (p + 1 - 1)) = c p := by
          split
          · omega
          · rw [hsub1]
        rw [hite, hsubp]
      · change csum (n + 1) (fun p => v.conj * c p * kzTerm z p (n - p + 1) w) =
          csum (n + 1) (fun p => v.conj * c p * kzTerm z p (n + 1 - p) w) +
          v.conj * c (n + 1) * kzTerm z (n + 1) (n + 1 - (n + 1)) w
        rw [hzero, Complex.mul_zero, Complex.zero_mul, Complex.add_zero]
        apply hcongr; intro p hp
        have hsub : n + 1 - p = n - p + 1 := by omega
        rw [hsub]
    rw [hsum_eq] at hderiv
    exact hderiv
  induction α₁ with
  | zero =>
    induction α₂ with
    | zero =>
      unfold HasIteratedPartial
      intro w _
      unfold kzSqDeriv
      simp only [Nat.zero_add, csum, wirtingerCoeff, ↓reduceIte, Complex.zero_add, Complex.one_mul]
      exact kzTerm_zero z w
    | succ k ih =>
      unfold HasIteratedPartial
      refine ⟨kzSqDeriv z 0 k, ih, fun w hw => ?_⟩
      rw [hasPartialY_iff_dirDeriv]
      have hzero : wirtingerCoeff 0 k (k + 1) = 0 := wirtingerCoeff_gt 0 k (k + 1) (by omega)
      have hd := hstep k (wirtingerCoeff 0 k) Complex.I w hw hzero
      have hIconj : Complex.I.conj = -Complex.I := by
        apply Complex.ext
        · change (0 : Real) = -(0 : Real)
          have : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          exact this.symm
        · rfl
      have hfun : (fun u => csum (k + 1) (fun p => wirtingerCoeff 0 k p * kzTerm z p (k - p) u)) = kzSqDeriv z 0 k := by
        funext u; unfold kzSqDeriv; simp only [Nat.zero_add]
      have hrhs : csum (k + 2) (fun p => (Complex.I * (if p = 0 then 0 else wirtingerCoeff 0 k (p - 1)) +
          Complex.I.conj * wirtingerCoeff 0 k p) * kzTerm z p (k + 1 - p) w) = kzSqDeriv z 0 (k + 1) w := by
        unfold kzSqDeriv; simp only [Nat.zero_add]
        congr 1; funext p
        rw [wirtingerCoeff_zero_succ, hIconj, Complex.neg_mul, ← Complex.sub_eq_add_neg, Complex.mul_sub]
      rw [hfun, hrhs] at hd
      exact hd
  | succ k ih =>
    unfold HasIteratedPartial
    refine ⟨kzSqDeriv z k α₂, ih, fun w hw => ?_⟩
    rw [hasPartialX_iff_dirDeriv]
    have hzero : wirtingerCoeff k α₂ (k + α₂ + 1) = 0 := wirtingerCoeff_gt k α₂ (k + α₂ + 1) (by omega)
    have hd := hstep (k + α₂) (wirtingerCoeff k α₂) 1 w hw hzero
    have h1conj : (1 : Complex).conj = 1 := Complex.conj_ofReal 1
    have hfun : (fun u => csum (k + α₂ + 1) (fun p => wirtingerCoeff k α₂ p * kzTerm z p (k + α₂ - p) u)) =
        kzSqDeriv z k α₂ := rfl
    have hrhs : csum (k + α₂ + 2) (fun p => (1 * (if p = 0 then 0 else wirtingerCoeff k α₂ (p - 1)) +
        (1 : Complex).conj * wirtingerCoeff k α₂ p) * kzTerm z p (k + α₂ + 1 - p) w) =
        kzSqDeriv z (k + 1) α₂ w := by
      unfold kzSqDeriv
      have hidx : k + 1 + α₂ + 1 = k + α₂ + 2 := by omega
      have hidx2 : ∀ p, k + 1 + α₂ - p = k + α₂ + 1 - p := fun p => by omega
      rw [hidx]
      congr 1; funext p
      rw [h1conj, Complex.one_mul, Complex.one_mul, hidx2 p, wirtingerCoeff_succ_left]
    rw [hfun, hrhs] at hd
    exact hd

/-! ## Section 4: Complex Exponential `exp(2π i θ)`, Compactness of `cl(𝔻)`, and Disk Integral -/

/-- Convergence of a sequence in `Complex`. -/
def Complex.Tendsto (f : Nat → Complex) (L : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L).abs < ε

/-- Cauchy property for a sequence in `Complex`. -/
def Complex.IsCauchy (f : Nat → Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → (f m - f n).abs < ε

theorem Complex.abs_re_le (z : Complex) : Real.abs z.re ≤ z.abs := by
  have h1 : z.re * z.re ≤ z.normSq := by
    unfold Complex.normSq
    have := Real.add_le_add_left (Real.sq_nonneg z.im) (z.re * z.re)
    rwa [Real.add_zero] at this
  have h2 := Real.sqrt_le_sqrt h1 (Real.sq_nonneg z.re)
  have h3 : Real.sqrt (z.re * z.re) = Real.abs z.re := by
    apply Real.sqrt_eq_of_sq (Real.abs_nonneg z.re)
    rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg z.re)]
  rwa [h3] at h2

theorem Complex.abs_im_le (z : Complex) : Real.abs z.im ≤ z.abs := by
  have h1 : z.im * z.im ≤ z.normSq := by
    unfold Complex.normSq
    have := Real.add_le_add_right (Real.sq_nonneg z.re) (z.im * z.im)
    rwa [Real.zero_add] at this
  have h2 := Real.sqrt_le_sqrt h1 (Real.sq_nonneg z.im)
  have h3 : Real.sqrt (z.im * z.im) = Real.abs z.im := by
    apply Real.sqrt_eq_of_sq (Real.abs_nonneg z.im)
    rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg z.im)]
  rwa [h3] at h2

theorem Complex.abs_le_re_add_im (z : Complex) : z.abs ≤ Real.abs z.re + Real.abs z.im := by
  have h1 : z = Complex.ofReal z.re + Complex.ofReal z.im * Complex.I := by
    apply Complex.ext
    · change z.re = z.re + (z.im * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero]
    · change z.im = 0 + (z.im * 1 + 0 * 0); rw [Real.mul_one, Real.mul_zero, Real.add_zero, Real.zero_add]
  have hI : Complex.I.abs = 1 := by
    unfold Complex.abs Complex.I Complex.normSq
    rw [Real.mul_zero, Real.zero_add, Real.mul_one]
    exact Real.sqrt_eq_of_sq (Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))) (Real.mul_one 1)
  have h2 := Complex.abs_add_le (Complex.ofReal z.re) (Complex.ofReal z.im * Complex.I)
  rw [← h1, Complex.abs_mul, Complex.abs_ofReal, Complex.abs_ofReal, hI, Real.mul_one] at h2
  exact h2

/-- Cauchy completeness of `Complex`. -/
theorem Complex.cauchy_complete {f : Nat → Complex} (hf : Complex.IsCauchy f) :
    ∃ L : Complex, Complex.Tendsto f L := by
  have hre : Real.IsCauchy (fun n => (f n).re) := fun ε hε => by
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun m n hm hn => by
      have h1 : Real.abs ((f m - f n).re) ≤ (f m - f n).abs := Complex.abs_re_le (f m - f n)
      exact Real.lt_of_le_of_lt h1 (hN m n hm hn)⟩
  have him : Real.IsCauchy (fun n => (f n).im) := fun ε hε => by
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun m n hm hn => by
      have h1 : Real.abs ((f m - f n).im) ≤ (f m - f n).abs := Complex.abs_im_le (f m - f n)
      exact Real.lt_of_le_of_lt h1 (hN m n hm hn)⟩
  obtain ⟨Lr, hLr⟩ := Real.cauchy_complete hre
  obtain ⟨Li, hLi⟩ := Real.cauchy_complete him
  let L : Complex := ⟨Lr, Li⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N1, h1⟩ := hLr (ε / 2) (Real.half_pos hε)
  obtain ⟨N2, h2⟩ := hLi (ε / 2) (Real.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 : Real.abs ((f n - L).re) < ε / 2 := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 : Real.abs ((f n - L).im) < ε / 2 := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := Real.add_lt_add e1 e2
  rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_le_re_add_im (f n - L)) hsum

theorem Complex.tendsto_unique {f : Nat → Complex} {L₁ L₂ : Complex}
    (h1 : Complex.Tendsto f L₁) (h2 : Complex.Tendsto f L₂) : L₁ = L₂ := by
  apply Complex.ext
  · exact Real.tendsto_unique
      (fun ε hε => by obtain ⟨N, hN⟩ := h1 ε hε; exact ⟨N, fun n hn => Real.lt_of_le_of_lt (Complex.abs_re_le _) (hN n hn)⟩)
      (fun ε hε => by obtain ⟨N, hN⟩ := h2 ε hε; exact ⟨N, fun n hn => Real.lt_of_le_of_lt (Complex.abs_re_le _) (hN n hn)⟩)
  · exact Real.tendsto_unique
      (fun ε hε => by obtain ⟨N, hN⟩ := h1 ε hε; exact ⟨N, fun n hn => Real.lt_of_le_of_lt (Complex.abs_im_le _) (hN n hn)⟩)
      (fun ε hε => by obtain ⟨N, hN⟩ := h2 ε hε; exact ⟨N, fun n hn => Real.lt_of_le_of_lt (Complex.abs_im_le _) (hN n hn)⟩)

theorem Complex.tendsto_add {f g : Nat → Complex} {L₁ L₂ : Complex}
    (hf : Complex.Tendsto f L₁) (hg : Complex.Tendsto g L₂) :
    Complex.Tendsto (fun n => f n + g n) (L₁ + L₂) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hf (ε / 2) (Real.half_pos hε)
  obtain ⟨N2, h2⟩ := hg (ε / 2) (Real.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f n + g n) - (L₁ + L₂) = (f n - L₁) + (g n - L₂) := by
    apply Complex.ext
    · change (f n).re + (g n).re - (L₁.re + L₂.re) = ((f n).re - L₁.re) + ((g n).re - L₂.re)
      simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
    · change (f n).im + (g n).im - (L₁.im + L₂.im) = ((f n).im - L₁.im) + ((g n).im - L₂.im)
      simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
  rw [heq]
  have hsum := Real.add_lt_add e1 e2
  rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum

theorem Complex.tendsto_mul_const {f : Nat → Complex} {L : Complex} (c : Complex)
    (hf : Complex.Tendsto f L) : Complex.Tendsto (fun n => c * f n) (c * L) := by
  intro ε hε
  have hc1 : 0 < c.abs + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have := Real.add_lt_add_left h1 c.abs; rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt (Complex.abs_nonneg c) this
  obtain ⟨N, hN⟩ := hf (ε / (c.abs + 1)) (Real.div_pos hε hc1)
  refine ⟨N, fun n hn => ?_⟩
  rw [← Complex.mul_sub, Complex.abs_mul]
  have hle : c.abs ≤ c.abs + 1 := by
    have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
    have := Real.add_le_add_left h1 c.abs; rwa [Real.add_zero] at this
  have s1 := Real.mul_le_mul_of_nonneg_right hle (Complex.abs_nonneg (f n - L))
  have s2 := Real.mul_lt_mul_of_pos_left (hN n hn) hc1
  have hne : c.abs + 1 ≠ 0 := fun h => by rw [h] at hc1; exact Real.lt_irrefl 0 hc1
  rw [Real.mul_comm (c.abs + 1) (ε / (c.abs + 1)), Real.div_mul_cancel hne] at s2
  exact Real.lt_of_le_of_lt s1 s2

theorem Complex.tendsto_const (c : Complex) : Complex.Tendsto (fun _ => c) c :=
  fun ε hε => ⟨0, fun _ _ => by rw [Complex.sub_self, Complex.abs_zero]; exact hε⟩

theorem Complex.tendsto_abs_le {f : Nat → Complex} {L : Complex} {B : Real}
    (hf : Complex.Tendsto f L) (hB : ∀ n, (f n).abs ≤ B) : L.abs ≤ B := by
  have htri : ∀ n, Real.abs ((f n).abs - L.abs) ≤ (f n - L).abs := fun n => by
    rw [Real.abs_le]
    constructor
    · have h1 := Complex.abs_add_le (L - f n) (f n)
      have heq : (L - f n) + f n = L := by
        rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-f n), Complex.add_neg_cancel, Complex.add_zero]
      rw [heq, Complex.abs_sub_comm] at h1
      have h2 := Real.add_le_add_right h1 (-((f n - L).abs + L.abs))
      have h3 : (f n).abs - L.abs + (f n - L).abs ≥ 0 := by
        have h4 := Real.sub_nonneg.mpr h1
        have h5 : (f n - L).abs + (f n).abs - L.abs = (f n).abs - L.abs + (f n - L).abs := by
          simp only [Real.sub_eq_add_neg]
          rw [Real.add_comm (f n - L).abs (f n).abs, Real.add_assoc, Real.add_comm (f n - L).abs (-L.abs), ← Real.add_assoc]
        rwa [h5] at h4
      have h5 := Real.add_le_add_right h3 (-(f n - L).abs)
      rw [Real.zero_add, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h5
      exact h5
    · have h1 := Complex.abs_add_le (f n - L) L
      have heq : (f n - L) + L = f n := by
        rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-L), Complex.add_neg_cancel, Complex.add_zero]
      rw [heq] at h1
      have h2 := Real.add_le_add_right h1 (-L.abs)
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg] at h2
      exact h2
  have hta : Real.Tendsto (fun n => (f n).abs) L.abs := fun ε hε => by
    obtain ⟨N, hN⟩ := hf ε hε
    exact ⟨N, fun n hn => Real.lt_of_le_of_lt (htri n) (hN n hn)⟩
  exact Real.tendsto_le hta (fun ε hε => ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩) hB

/-- Partial sum of `exp(z) = ∑_{k=0}^{N-1} z^k / k!`. -/
noncomputable def expPartial (z : Complex) (N : Nat) : Complex :=
  csum N (fun k => z ^ k / Complex.ofNat (fact k))

/-- Bound `z^n / n!`: for `n ≥ 2 * M` (with `|z| ≤ M`), `|z|^n / n! ≤ C / 2^n`. -/
theorem Real.pow_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
  | succ k ih => exact Real.mul_nonneg hx ih

theorem Real.pow_le_pow_of_le_left {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ k ih =>
    change x * x ^ k ≤ y * y ^ k
    have s1 := Real.mul_le_mul_of_nonneg_left ih hx
    have s2 := Real.mul_le_mul_of_nonneg_right hxy (Real.pow_nonneg (Real.le_trans hx hxy) k)
    exact Real.le_trans s1 s2

theorem Real.geom_sum_bound (r : Real) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : Nat) :
    rsum n (fun k => r ^ k) ≤ (1 : Real) / (1 - r) := by
  have h1r_pos : 0 < 1 - r := Real.sub_pos.mpr hr1
  have h1r_ne : 1 - r ≠ 0 := fun h => by rw [h] at h1r_pos; exact Real.lt_irrefl 0 h1r_pos
  have hmul : (1 - r) * rsum n (fun k => r ^ k) = 1 - r ^ n := by
    induction n with
    | zero => change (1 - r) * 0 = 1 - 1; rw [Real.mul_zero, Real.sub_self]
    | succ k ih =>
      simp only [rsum, Real.left_distrib, ih]
      rw [Real.sub_mul, Real.one_mul]
      change (1 - r ^ k) + (r ^ k - r ^ (k + 1)) = 1 - r ^ (k + 1)
      simp only [Real.sub_eq_add_neg]
      calc (1 + -(r ^ k)) + (r ^ k + -(r ^ (k + 1)))
          = 1 + ((-(r ^ k) + r ^ k) + -(r ^ (k + 1))) := by
            rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(r ^ k))]
        _ = 1 + -(r ^ (k + 1)) := by rw [Real.neg_add_cancel, Real.zero_add]
  have hle1 : 1 - r ^ n ≤ 1 := by
    have hnn := Real.pow_nonneg hr0 n
    have := Real.add_le_add_left (Real.neg_le_neg hnn) 1
    have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    rwa [h0, Real.add_zero] at this
  rw [← hmul] at hle1
  have h2 := Real.mul_le_mul_of_nonneg_left hle1 (Real.le_of_lt (Real.inv_pos h1r_pos))
  rw [← Real.mul_assoc, Real.inv_mul_cancel h1r_ne, Real.one_mul, Real.mul_one] at h2
  rwa [Real.div_eq_mul_inv, Real.one_mul]

theorem expPartial_cauchy (z : Complex) : Complex.IsCauchy (expPartial z) := by
  obtain ⟨M, hM⟩ := Real.archimedean z.abs
  let K := 2 * M + 1
  -- For all k ≥ K, |z|^{k+1}/(k+1)! ≤ (1/2) * |z|^k / k!
  have hterm_step : ∀ k, K ≤ k →
      (z ^ (k + 1) / Complex.ofNat (fact (k + 1))).abs ≤
      ((1 : Real) / 2) * (z ^ k / Complex.ofNat (fact k)).abs := by
    intro k hk
    have hne_fk : Complex.ofNat (fact k) ≠ 0 := fun h => by
      have hpos := Real.ofNat_pos (fact_pos k)
      have hre : Real.ofNat (fact k) = 0 := congrArg Complex.re h
      rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
    have hne_fk1 : Complex.ofNat (fact (k + 1)) ≠ 0 := fun h => by
      have hpos := Real.ofNat_pos (fact_pos (k + 1))
      have hre : Real.ofNat (fact (k + 1)) = 0 := congrArg Complex.re h
      rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
    rw [Complex.abs_div hne_fk1, Complex.abs_div hne_fk, Complex.abs_pow, Complex.abs_pow]
    have habs_nat : ∀ n : Nat, (Complex.ofNat n).abs = Real.ofNat n := fun n => by
      unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg n)]
    rw [habs_nat, habs_nat]
    have hfk1 : Real.ofNat (fact (k + 1)) = Real.ofNat (k + 1) * Real.ofNat (fact k) := by
      have : fact (k + 1) = (k + 1) * fact k := rfl
      rw [this, Real.ofNat_mul]
    rw [hfk1]
    have hpos_k1 : (0 : Real) < Real.ofNat (k + 1) := Real.ofNat_pos (Nat.succ_pos k)
    have hne_k1 : Real.ofNat (k + 1) ≠ 0 := fun h => by rw [h] at hpos_k1; exact Real.lt_irrefl 0 hpos_k1
    have hpos_fk : (0 : Real) < Real.ofNat (fact k) := Real.ofNat_pos (fact_pos k)
    have hne_fkR : Real.ofNat (fact k) ≠ 0 := fun h => by rw [h] at hpos_fk; exact Real.lt_irrefl 0 hpos_fk
    have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
    have hz_le : 2 * z.abs ≤ Real.ofNat (k + 1) := by
      have h2M : 2 * z.abs ≤ 2 * Real.ofNat M := Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hM) (Real.le_of_lt h2pos)
      have h2M_eq : 2 * Real.ofNat M = Real.ofNat (2 * M) := (Real.ofNat_mul 2 M).symm
      rw [h2M_eq] at h2M
      exact Real.le_trans h2M (Real.ofNat_le_ofNat (by omega))
    have hratio : z.abs / Real.ofNat (k + 1) ≤ (1 : Real) / 2 := by
      have s1 := Real.mul_le_mul_of_nonneg_right hz_le (Real.le_of_lt (Real.inv_pos hpos_k1))
      rw [Real.mul_inv_cancel hne_k1] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos h2pos))
      rw [Real.mul_one, ← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel h2ne, Real.one_mul] at s2
      rwa [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul]
    have hsplit : z.abs ^ (k + 1) / (Real.ofNat (k + 1) * Real.ofNat (fact k)) =
        (z.abs / Real.ofNat (k + 1)) * (z.abs ^ k / Real.ofNat (fact k)) := by
      change (z.abs * z.abs ^ k) * Real.inv (Real.ofNat (k + 1) * Real.ofNat (fact k)) =
        (z.abs * Real.inv (Real.ofNat (k + 1))) * (z.abs ^ k * Real.inv (Real.ofNat (fact k)))
      have hinv_prod : Real.inv (Real.ofNat (k + 1) * Real.ofNat (fact k)) =
          Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (fact k)) := by
        have h1 : (Real.ofNat (k + 1) * Real.ofNat (fact k)) *
            (Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (fact k))) = 1 := by
          rw [Real.mul_mul_mul_comm, Real.mul_inv_cancel hne_k1, Real.mul_inv_cancel hne_fkR, Real.mul_one]
        have hne_p : Real.ofNat (k + 1) * Real.ofNat (fact k) ≠ 0 := fun h => by
          have := Real.mul_pos hpos_k1 hpos_fk; rw [h] at this; exact Real.lt_irrefl 0 this
        have h2 := congrArg (fun t => Real.inv (Real.ofNat (k + 1) * Real.ofNat (fact k)) * t) h1
        rw [← Real.mul_assoc, Real.inv_mul_cancel hne_p, Real.one_mul, Real.mul_one] at h2
        exact h2.symm
      rw [hinv_prod]; exact Real.mul_mul_mul_comm _ _ _ _
    rw [hsplit]
    have hnn : 0 ≤ z.abs ^ k / Real.ofNat (fact k) :=
      Real.mul_nonneg (Real.pow_nonneg (Complex.abs_nonneg z) k) (Real.le_of_lt (Real.inv_pos hpos_fk))
    exact Real.mul_le_mul_of_nonneg_right hratio hnn
  have hterm_pow : ∀ d : Nat,
      (z ^ (K + d) / Complex.ofNat (fact (K + d))).abs ≤
      ((1 : Real) / 2) ^ d * (z ^ K / Complex.ofNat (fact K)).abs := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; change _ ≤ 1 * _; rw [Real.one_mul]; exact Real.le_refl _
    | succ d ih =>
      have h1 := hterm_step (K + d) (Nat.le_add_right K d)
      have hhalf_nn : (0 : Real) ≤ (1 : Real) / 2 := Real.le_of_lt (Real.half_pos (Real.ofRat_lt_ofRat.mpr (by decide)))
      have h2 := Real.mul_le_mul_of_nonneg_left ih hhalf_nn
      rw [← Real.mul_assoc] at h2
      exact Real.le_trans h1 h2
  -- Tail sum bound for m ≤ n with K ≤ m
  let C := (z ^ K / Complex.ofNat (fact K)).abs
  have hC_nn : 0 ≤ C := Complex.abs_nonneg _
  have htail : ∀ m n : Nat, K ≤ m → m ≤ n →
      (expPartial z n - expPartial z m).abs ≤ ((1 : Real) / Real.ofNat (2 ^ (m - K))) * (2 * C) := by
    intro m n hKm hmn
    have hdiff_eq : expPartial z n - expPartial z m =
        csum (n - m) (fun j => z ^ (m + j) / Complex.ofNat (fact (m + j))) := by
      have hsplit : ∀ d : Nat, expPartial z (m + d) - expPartial z m =
          csum d (fun j => z ^ (m + j) / Complex.ofNat (fact (m + j))) := by
        intro d; induction d with
        | zero => simp [Nat.add_zero, csum, Complex.sub_self]
        | succ d ih =>
          change (expPartial z (m + d) + z ^ (m + d) / Complex.ofNat (fact (m + d))) - expPartial z m =
            csum d (fun j => z ^ (m + j) / Complex.ofNat (fact (m + j))) + z ^ (m + d) / Complex.ofNat (fact (m + d))
          rw [← ih]
          apply Complex.ext
          · change ((expPartial z (m + d)).re + _) - (expPartial z m).re = ((expPartial z (m + d)).re - (expPartial z m).re) + _
            simp only [Real.sub_eq_add_neg]; rw [Real.add_assoc, Real.add_comm _ (-(expPartial z m).re), ← Real.add_assoc]
          · change ((expPartial z (m + d)).im + _) - (expPartial z m).im = ((expPartial z (m + d)).im - (expPartial z m).im) + _
            simp only [Real.sub_eq_add_neg]; rw [Real.add_assoc, Real.add_comm _ (-(expPartial z m).im), ← Real.add_assoc]
      have := hsplit (n - m)
      rwa [Nat.add_sub_cancel' hmn] at this
    rw [hdiff_eq]
    have h1 := csum_abs_le (n - m) (fun j => z ^ (m + j) / Complex.ofNat (fact (m + j)))
    have h2 : rsum (n - m) (fun j => (z ^ (m + j) / Complex.ofNat (fact (m + j))).abs) ≤
        rsum (n - m) (fun j => (((1 : Real) / 2) ^ (m - K) * C) * ((1 : Real) / 2) ^ j) := by
      apply rsum_le
      intro j _
      have hm_eq : m + j = K + ((m - K) + j) := by omega
      rw [hm_eq]
      have hp := hterm_pow ((m - K) + j)
      have hpow_add : ∀ a b : Nat, ((1 : Real) / 2) ^ (a + b) = ((1 : Real) / 2) ^ a * ((1 : Real) / 2) ^ b := by
        intro a b; induction a with
        | zero => rw [Nat.zero_add]; change _ = 1 * _; rw [Real.one_mul]
        | succ a iha =>
          rw [Nat.succ_add]; change ((1 : Real) / 2) * ((1 : Real) / 2) ^ (a + b) = (((1 : Real) / 2) * ((1 : Real) / 2) ^ a) * ((1 : Real) / 2) ^ b
          rw [iha, Real.mul_assoc]
      rw [hpow_add] at hp
      have hrearr : ((1 : Real) / 2) ^ (m - K) * ((1 : Real) / 2) ^ j * C =
          (((1 : Real) / 2) ^ (m - K) * C) * ((1 : Real) / 2) ^ j := by
        rw [Real.mul_assoc, Real.mul_comm (((1 : Real) / 2) ^ j) C, ← Real.mul_assoc]
      rwa [hrearr] at hp
    rw [← rsum_mul_left] at h2
    have hhalf_nn : (0 : Real) ≤ (1 : Real) / 2 := Real.le_of_lt (Real.half_pos (Real.ofRat_lt_ofRat.mpr (by decide)))
    have hhalf_lt1 : (1 : Real) / 2 < 1 := by
      have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
      have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
      have h12 : (1 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.mul_lt_mul_of_pos_right h12 (Real.inv_pos h2pos)
      rwa [Real.mul_inv_cancel h2ne, ← Real.div_eq_mul_inv] at this
    have hgeom := Real.geom_sum_bound ((1 : Real) / 2) hhalf_nn hhalf_lt1 (n - m)
    have h1sub : (1 : Real) / (1 - (1 : Real) / 2) = 2 := by
      have h2ne : (2 : Real) ≠ 0 := fun h => by
        have : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
        rw [h] at this; exact Real.lt_irrefl 0 this
      have hsub : 1 - (1 : Real) / 2 = (1 : Real) / 2 := by
        calc 1 - (1 : Real) / 2 = ((1 : Real) / 2 + (1 : Real) / 2) - (1 : Real) / 2 := by rw [Real.add_halves]
          _ = (1 : Real) / 2 := by rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
      rw [hsub]
      have hne_half : (1 : Real) / 2 ≠ 0 := fun h => by
        have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
        have hpos := Real.half_pos h1pos
        rw [h] at hpos; exact Real.lt_irrefl 0 hpos
      have h1' : (1 : Real) / ((1 : Real) / 2) * ((1 : Real) / 2) = 2 * ((1 : Real) / 2) := by
        rw [Real.div_mul_cancel hne_half, Real.mul_comm, Real.div_mul_cancel h2ne]
      have h2' := congrArg (fun t => t * Real.inv ((1 : Real) / 2)) h1'
      rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel hne_half, Real.mul_one, Real.mul_one] at h2'
      exact h2'
    rw [h1sub] at hgeom
    have hcoeff_nn : 0 ≤ ((1 : Real) / 2) ^ (m - K) * C :=
      Real.mul_nonneg (Real.pow_nonneg hhalf_nn (m - K)) hC_nn
    have h3 := Real.mul_le_mul_of_nonneg_left hgeom hcoeff_nn
    have hpow_eq : ∀ d : Nat, ((1 : Real) / 2) ^ d = (1 : Real) / Real.ofNat (2 ^ d) := by
      intro d; induction d with
      | zero =>
        change (1 : Real) = (1 : Real) / (1 : Real)
        have h1inv : Real.inv 1 = 1 := by
          have := Real.mul_inv_cancel (Real.zero_ne_one.symm); rwa [Real.one_mul] at this
        rw [Real.div_eq_mul_inv, h1inv, Real.mul_one]
      | succ d ihd =>
        change ((1 : Real) / 2) * ((1 : Real) / 2) ^ d = (1 : Real) / Real.ofNat (2 ^ (d + 1))
        rw [ihd, Nat.pow_succ, Real.ofNat_mul]
        have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
        have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
        have hd_pos : (0 : Real) < Real.ofNat (2 ^ d) := Real.ofNat_pos (Nat.pow_pos (by decide))
        have hd_ne : Real.ofNat (2 ^ d) ≠ 0 := fun h => by rw [h] at hd_pos; exact Real.lt_irrefl 0 hd_pos
        have hp_ne : Real.ofNat (2 ^ d) * Real.ofNat 2 ≠ 0 := fun h => by
          have := Real.mul_pos hd_pos h2pos; change 0 < Real.ofNat (2 ^ d) * Real.ofNat 2 at this
          rw [h] at this; exact Real.lt_irrefl 0 this
        have h1' : (((1 : Real) / 2) * ((1 : Real) / Real.ofNat (2 ^ d))) * (Real.ofNat (2 ^ d) * 2) = 1 := by
          rw [Real.mul_comm (Real.ofNat (2 ^ d)) 2, Real.mul_mul_mul_comm,
              Real.div_mul_cancel h2ne, Real.div_mul_cancel hd_ne, Real.mul_one]
        have h2' := congrArg (fun t => t * Real.inv (Real.ofNat (2 ^ d) * Real.ofNat 2)) h1'
        change (((1 : Real) / 2) * ((1 : Real) / Real.ofNat (2 ^ d))) * (Real.ofNat (2 ^ d) * Real.ofNat 2) *
            Real.inv (Real.ofNat (2 ^ d) * Real.ofNat 2) = 1 * Real.inv (Real.ofNat (2 ^ d) * Real.ofNat 2) at h2'
        rw [Real.mul_assoc, Real.mul_inv_cancel hp_ne, Real.mul_one, ← Real.div_eq_mul_inv] at h2'
        exact h2'
    rw [hpow_eq (m - K)] at h3
    have hrhs : (1 : Real) / Real.ofNat (2 ^ (m - K)) * C * 2 = (1 : Real) / Real.ofNat (2 ^ (m - K)) * (2 * C) := by
      rw [Real.mul_assoc, Real.mul_comm C 2]
    rw [hrhs] at h3
    rw [hpow_eq (m - K)] at h2
    exact Real.le_trans h1 (Real.le_trans h2 h3)
  -- Now finish Cauchyness using `Real.pow_two_inv_tendsto_zero`
  intro ε hε
  have hB : 0 < 2 * C + 1 := by
    have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2C : 0 ≤ 2 * C := Real.mul_nonneg (Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))) hC_nn
    have := Real.add_lt_add_left h1 (2 * C); rw [Real.add_zero] at this
    exact Real.lt_of_le_of_lt h2C this
  obtain ⟨N0, hN0⟩ := Real.pow_two_inv_tendsto_zero (ε / (2 * C + 1)) (Real.div_pos hε hB)
  refine ⟨K + N0, fun m n hm hn => ?_⟩
  have hbound : ∀ a b, K + N0 ≤ a → a ≤ b → (expPartial z b - expPartial z a).abs < ε := by
    intro a b ha hab
    have h1 := htail a b (by omega) hab
    have ha' : N0 ≤ a - K := by omega
    have h2 := hN0 (a - K) ha'
    rw [Real.sub_zero] at h2
    have hpos_inv : (0 : Real) < (1 : Real) / Real.ofNat (2 ^ (a - K)) :=
      Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos (Nat.pow_pos (by decide)))
    rw [Real.abs_of_nonneg (Real.le_of_lt hpos_inv)] at h2
    have h2C_le : 2 * C ≤ 2 * C + 1 := by
      have h1' : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have := Real.add_le_add_left h1' (2 * C); rwa [Real.add_zero] at this
    have s1 := Real.mul_le_mul_of_nonneg_left h2C_le (Real.le_of_lt hpos_inv)
    have s2 := Real.mul_lt_mul_of_pos_right h2 hB
    have hBne : 2 * C + 1 ≠ 0 := fun h => by rw [h] at hB; exact Real.lt_irrefl 0 hB
    rw [Real.div_mul_cancel hBne] at s2
    exact Real.lt_of_le_of_lt h1 (Real.lt_of_le_of_lt s1 s2)
  by_cases hmn : m ≤ n
  · rw [Complex.abs_sub_comm]; exact hbound m n hm hmn
  · exact hbound n m hn (by omega)

/-- Complex exponential `exp(z) = ∑_{k=0}^∞ z^k / k!`. -/
noncomputable def Complex.exp (z : Complex) : Complex :=
  Classical.choose (Complex.cauchy_complete (expPartial_cauchy z))

theorem Complex.exp_tendsto (z : Complex) : Complex.Tendsto (expPartial z) (Complex.exp z) :=
  Classical.choose_spec (Complex.cauchy_complete (expPartial_cauchy z))

/-- Real `cos` and `sin` defined as real and imaginary parts of `exp(i x)`. -/
noncomputable def Real.cos (x : Real) : Real := (Complex.exp (Complex.ofReal x * Complex.I)).re
noncomputable def Real.sin (x : Real) : Real := (Complex.exp (Complex.ofReal x * Complex.I)).im

theorem Complex.exp_zero : Complex.exp 0 = 1 := by
  apply Complex.tendsto_unique (Complex.exp_tendsto 0)
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  have heq : expPartial 0 n = 1 := by
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero =>
        change (0 : Complex) + (1 : Complex) / (1 : Complex) = 1
        rw [Complex.zero_add]
        have h1 : (1 : Complex) / (1 : Complex) = 1 := by
          change 1 * (1 : Complex).inv = 1
          exact Complex.mul_inv_cancel (fun h => Real.zero_ne_one (congrArg Complex.re h).symm)
        exact h1
      | succ k ih =>
        unfold expPartial csum
        have hprev : csum (k + 1) (fun j => (0 : Complex) ^ j / Complex.ofNat (fact j)) = 1 := ih (Nat.succ_pos k)
        rw [hprev]
        have hpow : (0 : Complex) ^ (k + 1) = 0 := Complex.zero_mul _
        have hdiv : (0 : Complex) / Complex.ofNat (fact (k + 1)) = 0 := Complex.zero_mul _
        rw [hpow, hdiv, Complex.add_zero]
  rw [heq, Complex.sub_self, Complex.abs_zero]; exact hε

theorem Complex.exp_conj (z : Complex) : (Complex.exp z).conj = Complex.exp z.conj := by
  have hpart : ∀ n, (expPartial z n).conj = expPartial z.conj n := fun n => by
    induction n with
    | zero =>
      unfold expPartial csum; apply Complex.ext <;> simp [Complex.conj]
      change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    | succ k ih =>
      change (expPartial z k + z ^ k / Complex.ofNat (fact k)).conj =
        expPartial z.conj k + z.conj ^ k / Complex.ofNat (fact k)
      rw [Complex.conj_add, ih]
      congr 1
      have hpow : ∀ m : Nat, (z ^ m).conj = z.conj ^ m := fun m => by
        induction m with
        | zero => exact Complex.conj_ofReal 1
        | succ j ihj => rw [Complex.pow_succ, Complex.conj_mul, ihj]; rfl
      have hreal_inv : ∀ r : Real, ((Complex.ofReal r).inv).conj = (Complex.ofReal r).inv := fun r => by
        apply Complex.ext
        · rfl
        · unfold Complex.inv Complex.conj Complex.ofReal
          have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          have hdiv0 : (0 : Real) / (r * r + 0 * 0) = 0 := Real.zero_mul _
          change -(-0 / (r * r + 0 * 0)) = -0 / (r * r + 0 * 0)
          rw [h0, hdiv0, h0]
      change (z ^ k * (Complex.ofReal (Real.ofNat (fact k))).inv).conj =
        z.conj ^ k * (Complex.ofReal (Real.ofNat (fact k))).inv
      rw [Complex.conj_mul, hpow k, hreal_inv]
  have ht : Complex.Tendsto (fun n => (expPartial z n).conj) (Complex.exp z).conj := fun ε hε => by
    obtain ⟨N, hN⟩ := Complex.exp_tendsto z ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hsub : (expPartial z n).conj - (Complex.exp z).conj = (expPartial z n - Complex.exp z).conj := by
      apply Complex.ext
      · rfl
      · change -(expPartial z n).im - -(Complex.exp z).im = -((expPartial z n).im - (Complex.exp z).im)
        simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
    rw [hsub, Complex.abs_conj]; exact hN n hn
  have ht' : Complex.Tendsto (expPartial z.conj) (Complex.exp z).conj := by
    have : expPartial z.conj = fun n => (expPartial z n).conj := funext (fun n => (hpart n).symm)
    rw [this]; exact ht
  exact (Complex.tendsto_unique (Complex.exp_tendsto z.conj) ht').symm

/-- Binomial coefficient `Nat.choose` helper. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_fact (n k : Nat) (hk : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hk
    subst this; decide
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose, fact, Nat.sub_zero, Nat.one_mul]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · unfold choose
        rw [Nat.right_distrib]
        have h1 : choose n k * (fact (k + 1) * fact (n + 1 - (k + 1))) = (k + 1) * fact n := by
          have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
          rw [hsub]
          have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hf1, Nat.mul_assoc (k + 1), ← Nat.mul_assoc (choose n k) (k + 1),
              Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc (k + 1), ih k (by omega)]
        have h2 : choose n (k + 1) * (fact (k + 1) * fact (n + 1 - (k + 1))) = (n - k) * fact n := by
          have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
          rw [hsub]
          have hf2 : fact (n - (k + 1) + 1) = (n - k) * fact (n - (k + 1)) := by
            have : n - (k + 1) + 1 = n - k := by omega
            change (n - (k + 1) + 1) * fact (n - (k + 1)) = _; rw [this]
          rw [hf2, Nat.mul_comm (n - k), ← Nat.mul_assoc (fact (k + 1)), ← Nat.mul_assoc,
              ih (k + 1) hkn, Nat.mul_comm]
        rw [h1, h2, ← Nat.right_distrib]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl
      · have hkeq : k = n := by omega
        subst hkeq
        have hch : ∀ m, choose m m = 1 := by
          intro m; induction m with
          | zero => decide
          | succ m ihm =>
            have hgt : ∀ a b, a < b → choose a b = 0 := by
              intro a; induction a with
              | zero => intro b hb; cases b with | zero => omega | succ b => rfl
              | succ a iha =>
                intro b hb; cases b with
                | zero => omega
                | succ b => unfold choose; rw [iha b (by omega), iha (b + 1) (by omega)]
            unfold choose; rw [ihm, hgt m (m + 1) (by omega)]
        rw [hch (k + 1), Nat.sub_self]; simp [fact]

/-- Binomial theorem in `Complex` divided by `n!`:
`(z + w)^n / n! = ∑_{k=0}^n (z^k / k!) * (w^{n-k} / (n-k)!)`. -/
theorem Complex.add_pow_div_fact (z w : Complex) (n : Nat) :
    (z + w) ^ n / Complex.ofNat (fact n) =
    csum (n + 1) (fun k => (z ^ k / Complex.ofNat (fact k)) * (w ^ (n - k) / Complex.ofNat (fact (n - k)))) := by
  have hne_f : ∀ m, Complex.ofNat (fact m) ≠ 0 := fun m h => by
    have hpos := Real.ofNat_pos (fact_pos m)
    have hre : Real.ofNat (fact m) = 0 := congrArg Complex.re h
    rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
  have hsplit0 : ∀ (m : Nat) (g : Nat → Complex), csum (m + 1) g = g 0 + csum m (fun k => g (k + 1)) := by
    intro m g; induction m with
    | zero => simp [csum, Complex.zero_add, Complex.add_zero]
    | succ k ih =>
      change csum (k + 1) g + g (k + 1) = g 0 + (csum k (fun j => g (j + 1)) + g (k + 1))
      rw [ih, Complex.add_assoc]
  have hcongr : ∀ (m : Nat) (f g : Nat → Complex), (∀ k, k < m → f k = g k) → csum m f = csum m g := by
    intro m f g hfg; induction m with
    | zero => rfl
    | succ k ih => simp only [csum, ih (fun j hj => hfg j (Nat.lt_succ_of_lt hj)), hfg k (Nat.lt_succ_self k)]
  -- Prove by induction on n: `(z + w)^n = ∑_{k=0}^n choose n k * z^k * w^{n-k}`
  have hbinom : ∀ m, (z + w) ^ m = csum (m + 1) (fun k => Complex.ofNat (choose m k) * z ^ k * w ^ (m - k)) := by
    intro m; induction m with
    | zero =>
      simp only [csum, Complex.zero_add]; change 1 = 1 * 1 * 1
      rw [Complex.one_mul, Complex.mul_one]
    | succ m ihm =>
      rw [Complex.pow_succ, ihm, Complex.right_distrib, csum_mul_left, csum_mul_left]
      have hgt : ∀ a b, a < b → choose a b = 0 := by
        intro a; induction a with
        | zero => intro b hb; cases b with | zero => omega | succ b => rfl
        | succ a iha =>
          intro b hb; cases b with
          | zero => omega
          | succ b => unfold choose; rw [iha b (by omega), iha (b + 1) (by omega)]
      have hl : csum (m + 1) (fun k => z * (Complex.ofNat (choose m k) * z ^ k * w ^ (m - k))) =
          csum (m + 2) (fun k => (if k = 0 then 0 else Complex.ofNat (choose m (k - 1))) * z ^ k * w ^ (m + 1 - k)) := by
        symm; rw [hsplit0]
        have h0 : (if (0 : Nat) = 0 then (0 : Complex) else Complex.ofNat (choose m (0 - 1))) = 0 := rfl
        rw [h0, Complex.zero_mul, Complex.zero_mul, Complex.zero_add]
        apply hcongr; intro k _
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hite : (if k + 1 = 0 then (0 : Complex) else Complex.ofNat (choose m (k + 1 - 1))) = Complex.ofNat (choose m k) := by
          split; omega; rw [Nat.add_sub_cancel]
        rw [hite, Nat.succ_sub_succ, Complex.pow_succ]
        calc Complex.ofNat (choose m k) * (z * z ^ k) * w ^ (m - k)
            = z * (Complex.ofNat (choose m k) * z ^ k) * w ^ (m - k) := by
              congr 1; rw [← Complex.mul_assoc, Complex.mul_comm _ z, Complex.mul_assoc]
          _ = z * (Complex.ofNat (choose m k) * z ^ k * w ^ (m - k)) := Complex.mul_assoc _ _ _
      have hr : csum (m + 1) (fun k => w * (Complex.ofNat (choose m k) * z ^ k * w ^ (m - k))) =
          csum (m + 2) (fun k => Complex.ofNat (choose m k) * z ^ k * w ^ (m + 1 - k)) := by
        symm
        change csum (m + 1) (fun k => Complex.ofNat (choose m k) * z ^ k * w ^ (m + 1 - k)) +
            Complex.ofNat (choose m (m + 1)) * z ^ (m + 1) * w ^ (m + 1 - (m + 1)) = _
        rw [hgt m (m + 1) (by omega)]
        have h0 : Complex.ofNat 0 = 0 := rfl
        rw [h0, Complex.zero_mul, Complex.zero_mul, Complex.add_zero]
        apply hcongr; intro k hk
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, Complex.pow_succ, Complex.mul_comm w (w ^ (m - k)), ← Complex.mul_assoc, Complex.mul_comm _ w]
      rw [hl, hr, ← csum_add]
      symm; apply hcongr; intro k _
      cases k with
      | zero =>
        have h0 : (if (0 : Nat) = 0 then (0 : Complex) else Complex.ofNat (choose m (0 - 1))) = 0 := rfl
        rw [h0, Complex.zero_mul, Complex.zero_mul, Complex.zero_add]
        have hc1 : choose (m + 1) 0 = 1 := rfl
        have hc2 : choose m 0 = 1 := by cases m <;> rfl
        rw [hc1, hc2]
      | succ k =>
        have hite : (if k + 1 = 0 then (0 : Complex) else Complex.ofNat (choose m (k + 1 - 1))) = Complex.ofNat (choose m k) := by
          split; omega; rw [Nat.add_sub_cancel]
        rw [hite]
        have hch : Complex.ofNat (choose (m + 1) (k + 1)) =
            Complex.ofNat (choose m k) + Complex.ofNat (choose m (k + 1)) := by
          have hc : choose (m + 1) (k + 1) = choose m k + choose m (k + 1) := rfl
          rw [hc]; unfold Complex.ofNat; rw [Real.ofNat_add, Complex.ofReal_add]
        rw [hch, Complex.right_distrib, Complex.right_distrib]
  rw [hbinom n]
  change csum (n + 1) (fun k => Complex.ofNat (choose n k) * z ^ k * w ^ (n - k)) * (Complex.ofNat (fact n)).inv = _
  rw [Complex.mul_comm, csum_mul_left]
  apply hcongr; intro k hk
  have hle : k ≤ n := by omega
  have hcf := choose_fact n k hle
  have hcfC : Complex.ofNat (choose n k) * (Complex.ofNat (fact k) * Complex.ofNat (fact (n - k))) =
      Complex.ofNat (fact n) := by
    unfold Complex.ofNat
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.ofNat_mul, ← Real.ofNat_mul, hcf]
  have hterm : (Complex.ofNat (fact n)).inv * Complex.ofNat (choose n k) =
      (Complex.ofNat (fact k)).inv * (Complex.ofNat (fact (n - k))).inv := by
    have h1 : Complex.ofNat (fact n) * ((Complex.ofNat (fact k)).inv * (Complex.ofNat (fact (n - k))).inv) =
        Complex.ofNat (choose n k) := by
      rw [← hcfC, Complex.mul_assoc, ← Complex.inv_mul_inv (hne_f k) (hne_f (n - k))]
      have hprod_ne : Complex.ofNat (fact k) * Complex.ofNat (fact (n - k)) ≠ 0 := fun h => by
        have := congrArg (fun t => (Complex.ofNat (fact k)).inv * t) h
        rw [← Complex.mul_assoc, Complex.inv_mul_cancel (hne_f k), Complex.one_mul, Complex.mul_zero] at this
        exact hne_f (n - k) this
      rw [Complex.mul_inv_cancel hprod_ne, Complex.mul_one]
    have h2 := congrArg (fun t => (Complex.ofNat (fact n)).inv * t) h1
    rw [← Complex.mul_assoc, Complex.inv_mul_cancel (hne_f n), Complex.one_mul] at h2
    exact h2.symm
  change (Complex.ofNat (fact n)).inv * (Complex.ofNat (choose n k) * z ^ k * w ^ (n - k)) =
    (z ^ k * (Complex.ofNat (fact k)).inv) * (w ^ (n - k) * (Complex.ofNat (fact (n - k))).inv)
  calc (Complex.ofNat (fact n)).inv * (Complex.ofNat (choose n k) * z ^ k * w ^ (n - k))
      = ((Complex.ofNat (fact n)).inv * Complex.ofNat (choose n k)) * (z ^ k * w ^ (n - k)) := by
        rw [Complex.mul_assoc (Complex.ofNat (choose n k)), ← Complex.mul_assoc]
    _ = ((Complex.ofNat (fact k)).inv * (Complex.ofNat (fact (n - k))).inv) * (z ^ k * w ^ (n - k)) := by rw [hterm]
    _ = (z ^ k * (Complex.ofNat (fact k)).inv) * (w ^ (n - k) * (Complex.ofNat (fact (n - k))).inv) := by
        calc ((Complex.ofNat (fact k)).inv * (Complex.ofNat (fact (n - k))).inv) * (z ^ k * w ^ (n - k))
            = ((Complex.ofNat (fact k)).inv * z ^ k) * ((Complex.ofNat (fact (n - k))).inv * w ^ (n - k)) := by
              rw [Complex.mul_assoc, ← Complex.mul_assoc (Complex.ofNat (fact (n - k))).inv (z ^ k),
                  Complex.mul_comm (Complex.ofNat (fact (n - k))).inv (z ^ k),
                  Complex.mul_assoc (z ^ k), ← Complex.mul_assoc]
          _ = (z ^ k * (Complex.ofNat (fact k)).inv) * (w ^ (n - k) * (Complex.ofNat (fact (n - k))).inv) := by
              rw [Complex.mul_comm (Complex.ofNat (fact k)).inv (z ^ k),
                  Complex.mul_comm (Complex.ofNat (fact (n - k))).inv (w ^ (n - k))]

/-- Addition law for the complex exponential: `exp(z + w) = exp(z) * exp(w)`. -/
theorem Complex.exp_add (z w : Complex) : Complex.exp (z + w) = Complex.exp z * Complex.exp w := by
  -- Use Cauchy product: `expPartial z N * expPartial w N - expPartial (z + w) N` vanishes as `N → ∞`
  have hprod_tendsto : Complex.Tendsto (fun N => expPartial z N * expPartial w N) (Complex.exp z * Complex.exp w) := by
    intro ε hε
    -- Get uniform bound on expPartial w
    obtain ⟨N0, hN0⟩ := Complex.exp_tendsto w 1 (Real.ofRat_lt_ofRat.mpr (by decide))
    have hB : 0 < (Complex.exp w).abs + 1 := by
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.add_lt_add_left h1 (Complex.exp w).abs; rw [Real.add_zero] at this
      exact Real.lt_of_le_of_lt (Complex.abs_nonneg _) this
    have hA : 0 < (Complex.exp z).abs + 1 := by
      have h1 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have := Real.add_lt_add_left h1 (Complex.exp z).abs; rw [Real.add_zero] at this
      exact Real.lt_of_le_of_lt (Complex.abs_nonneg _) this
    obtain ⟨N1, hN1⟩ := Complex.exp_tendsto z (ε / 2 / ((Complex.exp w).abs + 1)) (Real.div_pos (Real.half_pos hε) hB)
    obtain ⟨N2, hN2⟩ := Complex.exp_tendsto w (ε / 2 / ((Complex.exp z).abs + 1)) (Real.div_pos (Real.half_pos hε) hA)
    refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
    have hn0 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hdecomp : expPartial z n * expPartial w n - Complex.exp z * Complex.exp w =
        (expPartial z n - Complex.exp z) * expPartial w n + Complex.exp z * (expPartial w n - Complex.exp w) := by
      rw [Complex.sub_mul, Complex.mul_sub]
      apply Complex.ext
      · change (expPartial z n * expPartial w n).re - (Complex.exp z * Complex.exp w).re =
          ((expPartial z n * expPartial w n).re - (Complex.exp z * expPartial w n).re) +
          ((Complex.exp z * expPartial w n).re - (Complex.exp z * Complex.exp w).re)
        simp only [Real.sub_eq_add_neg]
        calc _ = (expPartial z n * expPartial w n).re + ((-(Complex.exp z * expPartial w n).re + (Complex.exp z * expPartial w n).re) + -(Complex.exp z * Complex.exp w).re) := by
              rw [Real.neg_add_cancel, Real.zero_add]
          _ = _ := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(Complex.exp z * expPartial w n).re)]
      · change (expPartial z n * expPartial w n).im - (Complex.exp z * Complex.exp w).im =
          ((expPartial z n * expPartial w n).im - (Complex.exp z * expPartial w n).im) +
          ((Complex.exp z * expPartial w n).im - (Complex.exp z * Complex.exp w).im)
        simp only [Real.sub_eq_add_neg]
        calc _ = (expPartial z n * expPartial w n).im + ((-(Complex.exp z * expPartial w n).im + (Complex.exp z * expPartial w n).im) + -(Complex.exp z * Complex.exp w).im) := by
              rw [Real.neg_add_cancel, Real.zero_add]
          _ = _ := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(Complex.exp z * expPartial w n).im)]
    rw [hdecomp]
    have hw_le : (expPartial w n).abs ≤ (Complex.exp w).abs + 1 := by
      have htri := Complex.abs_add_le (expPartial w n - Complex.exp w) (Complex.exp w)
      have heq : (expPartial w n - Complex.exp w) + Complex.exp w = expPartial w n := by
        rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-Complex.exp w), Complex.add_neg_cancel, Complex.add_zero]
      rw [heq] at htri
      have := Real.add_le_add_right (Real.le_of_lt (hN0 n hn0)) (Complex.exp w).abs
      rw [Real.add_comm 1] at this; exact Real.le_trans htri this
    have t1 : ((expPartial z n - Complex.exp z) * expPartial w n).abs < ε / 2 := by
      rw [Complex.abs_mul]
      have s1 := Real.mul_le_mul_of_nonneg_left hw_le (Complex.abs_nonneg (expPartial z n - Complex.exp z))
      have s2 := Real.mul_lt_mul_of_pos_right (hN1 n hn1) hB
      have hBne : (Complex.exp w).abs + 1 ≠ 0 := fun h => by rw [h] at hB; exact Real.lt_irrefl 0 hB
      rw [Real.div_mul_cancel hBne] at s2
      exact Real.lt_of_le_of_lt s1 s2
    have t2 : (Complex.exp z * (expPartial w n - Complex.exp w)).abs < ε / 2 := by
      rw [Complex.abs_mul]
      have hz_le : (Complex.exp z).abs ≤ (Complex.exp z).abs + 1 := by
        have h1 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
        have := Real.add_le_add_left h1 (Complex.exp z).abs; rwa [Real.add_zero] at this
      have s1 := Real.mul_le_mul_of_nonneg_right hz_le (Complex.abs_nonneg (expPartial w n - Complex.exp w))
      have s2 := Real.mul_lt_mul_of_pos_left (hN2 n hn2) hA
      have hAne : (Complex.exp z).abs + 1 ≠ 0 := fun h => by rw [h] at hA; exact Real.lt_irrefl 0 hA
      rw [Real.mul_comm ((Complex.exp z).abs + 1) (ε / 2 / ((Complex.exp z).abs + 1)), Real.div_mul_cancel hAne] at s2
      exact Real.lt_of_le_of_lt s1 s2
    have hsum := Real.add_lt_add t1 t2
    rw [Real.add_halves] at hsum
    exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum
  -- Now show `expPartial z N * expPartial w N - expPartial (z + w) N → 0`
  have hdiff_zero : Complex.Tendsto (fun N => expPartial z N * expPartial w N - expPartial (z + w) N) 0 := by
    -- The difference is a sum over pairs `(j, k)` with `j < N, k < N, j + k ≥ N`,
    -- bounded in modulus by `expPartial (|z| + |w|) (2N) - expPartial (|z| + |w|) N`!
    let R := Complex.ofReal (z.abs + w.abs)
    have hR_cauchy := expPartial_cauchy R
    intro ε hε
    obtain ⟨N0, hN0⟩ := hR_cauchy ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [Complex.sub_eq_add_neg]
    have h0neg : -(0 : Complex) = 0 := by
      apply Complex.ext <;> (change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
    rw [h0neg, Complex.add_zero]
    -- Show `|expPartial z N * expPartial w N - expPartial (z + w) N| ≤ (expPartial R (2*N) - expPartial R N).re`
    -- Using `expPartial (z+w) N = ∑_{j=0}^{N-1} ∑_{k=0}^{N-1-j} (z^j/j!)(w^k/k!)`
    have htriangle : ∀ (M : Nat) (a b : Nat → Complex),
        csum M (fun j => a j * csum M b) - csum M (fun n => csum (n + 1) (fun j => a j * b (n - j))) =
        csum M (fun j => a j * csum j (fun r => b (M - j + r))) := by
      intro M a b
      -- Prove the triangular-sum identity:
      -- ∑_{n=0}^{M-1} ∑_{j=0}^{n} a j * b (n - j) = ∑_{j=0}^{M-1} a j * ∑_{k=0}^{M-1-j} b k
      have hswap : ∀ K, csum K (fun n => csum (n + 1) (fun j => a j * b (n - j))) =
          csum K (fun j => a j * csum (K - j) b) := by
        intro K; induction K with
        | zero => rfl
        | succ K ih =>
          change csum K (fun n => csum (n + 1) (fun j => a j * b (n - j))) + csum (K + 1) (fun j => a j * b (K - j)) =
            csum K (fun j => a j * csum (K + 1 - j) b) + a K * csum (K + 1 - K) b
          rw [ih]
          have hcongr : ∀ (m : Nat) (f g : Nat → Complex), (∀ k, k < m → f k = g k) → csum m f = csum m g := by
            intro m f g hfg; induction m with
            | zero => rfl
            | succ k ihk => simp only [csum, ihk (fun j hj => hfg j (Nat.lt_succ_of_lt hj)), hfg k (Nat.lt_succ_self k)]
          have hstep : csum K (fun j => a j * csum (K + 1 - j) b) =
              csum K (fun j => a j * csum (K - j) b) + csum K (fun j => a j * b (K - j)) := by
            rw [← csum_add]; apply hcongr; intro j hj
            have hsub : K + 1 - j = (K - j) + 1 := by omega
            rw [hsub]; simp only [csum, Complex.left_distrib]
          rw [hstep, Complex.add_assoc]
          congr 1
          have hsub0 : K + 1 - K = 1 := by omega
          have hsubK : K - K = 0 := Nat.sub_self K
          change csum K (fun j => a j * b (K - j)) + a K * b (K - K) =
            csum K (fun j => a j * b (K - j)) + a K * csum (K + 1 - K) b
          rw [hsub0, hsubK]; simp only [csum, Complex.zero_add]
      rw [hswap M]
      have hsub_sum : ∀ (m : Nat) (f g : Nat → Complex), csum m f - csum m g = csum m (fun j => f j - g j) := by
        intro m f g; induction m with
        | zero => simp [csum, Complex.sub_self]
        | succ k ih =>
          simp only [csum, ← ih]
          apply Complex.ext
          · change ((csum k f).re + (f k).re) - ((csum k g).re + (g k).re) = ((csum k f).re - (csum k g).re) + ((f k).re - (g k).re)
            simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
          · change ((csum k f).im + (f k).im) - ((csum k g).im + (g k).im) = ((csum k f).im - (csum k g).im) + ((f k).im - (g k).im)
            simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
      rw [hsub_sum]
      have hcongr : ∀ (m : Nat) (f g : Nat → Complex), (∀ k, k < m → f k = g k) → csum m f = csum m g := by
        intro m f g hfg; induction m with
        | zero => rfl
        | succ k ihk => simp only [csum, ihk (fun j hj => hfg j (Nat.lt_succ_of_lt hj)), hfg k (Nat.lt_succ_self k)]
      apply hcongr; intro j hj
      rw [← Complex.mul_sub]
      congr 1
      have hsplit : ∀ p q : Nat, csum (p + q) b - csum p b = csum q (fun r => b (p + r)) := by
        intro p q; induction q with
        | zero => rw [Nat.add_zero, Complex.sub_self]; rfl
        | succ q ihq =>
          have : p + (q + 1) = (p + q) + 1 := by omega
          rw [this]; simp only [csum, ← ihq]
          apply Complex.ext
          · change ((csum (p + q) b).re + (b (p + q)).re) - (csum p b).re = ((csum (p + q) b).re - (csum p b).re) + (b (p + q)).re
            simp only [Real.sub_eq_add_neg]; rw [Real.add_assoc, Real.add_comm _ (-(csum p b).re), ← Real.add_assoc]
          · change ((csum (p + q) b).im + (b (p + q)).im) - (csum p b).im = ((csum (p + q) b).im - (csum p b).im) + (b (p + q)).im
            simp only [Real.sub_eq_add_neg]; rw [Real.add_assoc, Real.add_comm _ (-(csum p b).im), ← Real.add_assoc]
      have hM_eq : (M - j) + j = M := by omega
      have hsp := hsplit (M - j) j
      rwa [hM_eq] at hsp
    let a : Nat → Complex := fun j => z ^ j / Complex.ofNat (fact j)
    let b : Nat → Complex := fun k => w ^ k / Complex.ofNat (fact k)
    have hprod_eq : expPartial z N * expPartial w N = csum N (fun j => a j * csum N b) := by
      unfold expPartial
      have hmul_r : ∀ (m : Nat) (f : Nat → Complex) (c : Complex), csum m f * c = csum m (fun j => f j * c) := by
        intro m f c; rw [Complex.mul_comm, csum_mul_left]
        congr 1; funext j; exact Complex.mul_comm c (f j)
      exact hmul_r N a (csum N b)
    have hsum_eq : expPartial (z + w) N = csum N (fun n => csum (n + 1) (fun j => a j * b (n - j))) := by
      unfold expPartial
      congr 1; funext n
      exact Complex.add_pow_div_fact z w n
    dsimp only []
    rw [hprod_eq, hsum_eq, htriangle N a b]
    -- Bound the modulus by `rsum N (fun j => (a j).abs * rsum j (fun r => (b (N - j + r)).abs))`
    have hle1 : (csum N (fun j => a j * csum j (fun r => b (N - j + r)))).abs ≤
        rsum N (fun j => (a j).abs * rsum j (fun r => (b (N - j + r)).abs)) := by
      refine Real.le_trans (csum_abs_le _ _) (rsum_le _ _ _ fun j _ => ?_)
      rw [Complex.abs_mul]
      exact Real.mul_le_mul_of_nonneg_left (csum_abs_le _ _) (Complex.abs_nonneg (a j))
    -- Note that every term `(a j).abs * (b (N - j + r)).abs` has index sum `j + (N - j + r) = N + r ∈ [N, 2N - 1]`,
    -- and is ≤ the corresponding term in `expPartial R (2*N) - expPartial R N`!
    -- Even simpler: `rsum N (fun j => (a j).abs * rsum j (fun r => (b (N - j + r)).abs))`
    -- `= rsum N (fun j => (a j).abs * rsum N (fun k => (b k).abs)) - rsum N (fun n => rsum (n+1) (fun j => (a j).abs * (b (n-j)).abs))`
    -- `≤ rsum (2*N) (fun n => rsum (n+1) (fun j => (a j).abs * (b (n-j)).abs)) - rsum N (fun n => ...)`
    -- `= (expPartial R (2*N) - expPartial R N).re`!
    let ra : Nat → Real := fun j => (a j).abs
    let rb : Nat → Real := fun k => (b k).abs
    have hreal_prod : rsum N (fun j => ra j * rsum j (fun r => rb (N - j + r))) ≤
        (expPartial R (2 * N) - expPartial R N).abs := by
      have hra_eq : ∀ j, ra j = z.abs ^ j / Real.ofNat (fact j) := fun j => by
        dsimp only [ra, a]
        have hne : Complex.ofNat (fact j) ≠ 0 := fun h => by
          have hpos := Real.ofNat_pos (fact_pos j)
          have hre : Real.ofNat (fact j) = 0 := congrArg Complex.re h
          rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
        rw [Complex.abs_div hne, Complex.abs_pow]
        unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
      have hrb_eq : ∀ k, rb k = w.abs ^ k / Real.ofNat (fact k) := fun k => by
        dsimp only [rb, b]
        have hne : Complex.ofNat (fact k) ≠ 0 := fun h => by
          have hpos := Real.ofNat_pos (fact_pos k)
          have hre : Real.ofNat (fact k) = 0 := congrArg Complex.re h
          rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
        rw [Complex.abs_div hne, Complex.abs_pow]
        unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
      have hR_eq : ∀ m, expPartial R m = Complex.ofReal (rsum m (fun n => (z.abs + w.abs) ^ n / Real.ofNat (fact n))) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          unfold expPartial csum rsum
          have hprev : csum m (fun k => R ^ k / Complex.ofNat (fact k)) =
              Complex.ofReal (rsum m (fun n => (z.abs + w.abs) ^ n / Real.ofNat (fact n))) := ihm
          rw [hprev, Complex.ofReal_add]
          congr 1
          have hpowR : ∀ d : Nat, R ^ d = Complex.ofReal ((z.abs + w.abs) ^ d) := fun d => by
            induction d with
            | zero => rfl
            | succ d ihd => rw [Complex.pow_succ, ihd, ← Complex.ofReal_mul]; rfl
          rw [hpowR m]
          -- `ofReal x / ofReal y = ofReal (x / y)`
          have hdivR : ∀ x y : Real, y ≠ 0 → Complex.ofReal x / Complex.ofReal y = Complex.ofReal (x / y) := fun x y hy => by
            have hyc : Complex.ofReal y ≠ 0 := fun h => hy (congrArg Complex.re h)
            have h1 : Complex.ofReal (x / y) * Complex.ofReal y = Complex.ofReal x := by
              rw [← Complex.ofReal_mul, Real.div_mul_cancel hy]
            have h2 := congrArg (fun t => t * (Complex.ofReal y).inv) h1
            rw [Complex.mul_assoc, Complex.mul_inv_cancel hyc, Complex.mul_one] at h2
            exact h2.symm
          have hne_fm : Real.ofNat (fact m) ≠ 0 := fun h => by
            have := Real.ofNat_pos (fact_pos m); rw [h] at this; exact Real.lt_irrefl 0 this
          exact hdivR _ _ hne_fm
      -- Compare via `Complex.ofReal` binomial identity on `z.abs` and `w.abs`
      have hterm_R : ∀ n, (z.abs + w.abs) ^ n / Real.ofNat (fact n) =
          rsum (n + 1) (fun j => ra j * rb (n - j)) := fun n => by
        have h := Complex.add_pow_div_fact (Complex.ofReal z.abs) (Complex.ofReal w.abs) n
        have hl : (Complex.ofReal z.abs + Complex.ofReal w.abs) ^ n / Complex.ofNat (fact n) =
            Complex.ofReal ((z.abs + w.abs) ^ n / Real.ofNat (fact n)) := by
          rw [← Complex.ofReal_add]
          have hpowR : ∀ d : Nat, (Complex.ofReal (z.abs + w.abs)) ^ d = Complex.ofReal ((z.abs + w.abs) ^ d) := fun d => by
            induction d with
            | zero => rfl
            | succ d ihd => rw [Complex.pow_succ, ihd, ← Complex.ofReal_mul]; rfl
          rw [hpowR n]
          have hne_fn : Real.ofNat (fact n) ≠ 0 := fun h => by
            have := Real.ofNat_pos (fact_pos n); rw [h] at this; exact Real.lt_irrefl 0 this
          have hyc : Complex.ofReal (Real.ofNat (fact n)) ≠ 0 := fun h => hne_fn (congrArg Complex.re h)
          have h1 : Complex.ofReal ((z.abs + w.abs) ^ n / Real.ofNat (fact n)) * Complex.ofReal (Real.ofNat (fact n)) =
              Complex.ofReal ((z.abs + w.abs) ^ n) := by
            rw [← Complex.ofReal_mul, Real.div_mul_cancel hne_fn]
          have h2 := congrArg (fun t => t * (Complex.ofReal (Real.ofNat (fact n))).inv) h1
          rw [Complex.mul_assoc, Complex.mul_inv_cancel hyc, Complex.mul_one] at h2
          exact h2.symm
        have hr : csum (n + 1) (fun k => (Complex.ofReal z.abs ^ k / Complex.ofNat (fact k)) *
            (Complex.ofReal w.abs ^ (n - k) / Complex.ofNat (fact (n - k)))) =
            Complex.ofReal (rsum (n + 1) (fun k => ra k * rb (n - k))) := by
          have hcs : ∀ (m : Nat) (f : Nat → Real), csum m (fun k => Complex.ofReal (f k)) = Complex.ofReal (rsum m f) := by
            intro m f; induction m with
            | zero => rfl
            | succ k ihk => simp only [csum, rsum, ihk, ← Complex.ofReal_add]
          rw [← hcs]
          congr 1; funext k
          rw [hra_eq k, hrb_eq (n - k), Complex.ofReal_mul]
          have hdivR : ∀ (x : Real) (m : Nat), Complex.ofReal x ^ m / Complex.ofNat (fact m) =
              Complex.ofReal (x ^ m / Real.ofNat (fact m)) := fun x m => by
            have hpowx : ∀ d : Nat, Complex.ofReal x ^ d = Complex.ofReal (x ^ d) := fun d => by
              induction d with | zero => rfl | succ d ihd => rw [Complex.pow_succ, ihd, ← Complex.ofReal_mul]; rfl
            rw [hpowx m]
            have hne_fm : Real.ofNat (fact m) ≠ 0 := fun h => by
              have := Real.ofNat_pos (fact_pos m); rw [h] at this; exact Real.lt_irrefl 0 this
            have hyc : Complex.ofReal (Real.ofNat (fact m)) ≠ 0 := fun h => hne_fm (congrArg Complex.re h)
            have h1 : Complex.ofReal (x ^ m / Real.ofNat (fact m)) * Complex.ofReal (Real.ofNat (fact m)) =
                Complex.ofReal (x ^ m) := by rw [← Complex.ofReal_mul, Real.div_mul_cancel hne_fm]
            have h2 := congrArg (fun t => t * (Complex.ofReal (Real.ofNat (fact m))).inv) h1
            rw [Complex.mul_assoc, Complex.mul_inv_cancel hyc, Complex.mul_one] at h2
            exact h2.symm
          rw [hdivR z.abs k, hdivR w.abs (n - k)]
        rw [hl, hr] at h
        exact congrArg Complex.re h
      -- Now `expPartial R (2*N) - expPartial R N = ofReal (∑_{n=N}^{2N-1} ∑_{j=0}^n ra j * rb (n-j))`
      -- and we bound `rsum N (fun j => ra j * rsum j (fun r => rb (N - j + r)))` by `rsum (2*N) ... - rsum N ...`
      have hreal_diff : expPartial R (2 * N) - expPartial R N =
          Complex.ofReal (rsum (2 * N) (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) -
            rsum N (fun n => rsum (n + 1) (fun j => ra j * rb (n - j)))) := by
        rw [hR_eq (2 * N), hR_eq N, ← Complex.ofReal_sub]
        congr 1; congr 1
        · congr 1; funext n; exact hterm_R n
        · congr 1; funext n; exact hterm_R n
      -- Note: `∑_{j=0}^{N-1} ra j * ∑_{r=0}^{j-1} rb (N-j+r) = (∑_{j=0}^{N-1} ra j) * (∑_{k=0}^{N-1} rb k) - ∑_{n=0}^{N-1} ∑_{j=0}^n ra j * rb (n-j)`
      -- And `(∑_{j=0}^{N-1} ra j) * (∑_{k=0}^{N-1} rb k) ≤ ∑_{n=0}^{2N-1} ∑_{j=0}^n ra j * rb (n-j)`!
      have hprod_le_2N : rsum N (fun j => ra j * rsum N rb) ≤
          rsum (2 * N) (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) := by
        -- Swap on RHS: `rsum (2*N) (fun n => rsum (n+1) (fun j => ra j * rb (n-j))) = rsum (2*N) (fun j => ra j * rsum (2*N - j) rb)`
        have hrswap : ∀ K, rsum K (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) =
            rsum K (fun j => ra j * rsum (K - j) rb) := by
          intro K; induction K with
          | zero => rfl
          | succ K ih =>
            change rsum K (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) + rsum (K + 1) (fun j => ra j * rb (K - j)) =
              rsum K (fun j => ra j * rsum (K + 1 - j) rb) + ra K * rsum (K + 1 - K) rb
            rw [ih]
            have hcongr : ∀ (m : Nat) (f g : Nat → Real), (∀ k, k < m → f k = g k) → rsum m f = rsum m g := by
              intro m f g hfg; induction m with
              | zero => rfl
              | succ k ihk => simp only [rsum, ihk (fun j hj => hfg j (Nat.lt_succ_of_lt hj)), hfg k (Nat.lt_succ_self k)]
            have hstep : rsum K (fun j => ra j * rsum (K + 1 - j) rb) =
                rsum K (fun j => ra j * rsum (K - j) rb) + rsum K (fun j => ra j * rb (K - j)) := by
              rw [← rsum_add]; apply hcongr; intro j hj
              have hsub : K + 1 - j = (K - j) + 1 := by omega
              rw [hsub]; simp only [rsum, Real.left_distrib]
            rw [hstep, Real.add_assoc]
            congr 1
            have hsub0 : K + 1 - K = 1 := by omega
            have hsubK : K - K = 0 := Nat.sub_self K
            change rsum K (fun j => ra j * rb (K - j)) + ra K * rb (K - K) =
              rsum K (fun j => ra j * rb (K - j)) + ra K * rsum (K + 1 - K) rb
            rw [hsub0, hsubK]; simp only [rsum, Real.zero_add]
        rw [hrswap (2 * N)]
        have hrmono : ∀ (f : Nat → Real) (a b : Nat), (∀ k, 0 ≤ f k) → a ≤ b → rsum a f ≤ rsum b f := by
          intro f a b hnn hab
          induction hab with
          | refl => exact Real.le_refl _
          | step _ ih =>
            rename_i k _
            simp only [rsum]
            have := Real.add_le_add_left (hnn k) (rsum k f)
            rw [Real.add_zero] at this
            exact Real.le_trans ih this
        have hrb_nn : ∀ k, 0 ≤ rb k := fun k => Complex.abs_nonneg _
        have hra_nn : ∀ j, 0 ≤ ra j := fun j => Complex.abs_nonneg _
        have h1 : rsum N (fun j => ra j * rsum N rb) ≤ rsum N (fun j => ra j * rsum (2 * N - j) rb) := by
          apply rsum_le; intro j hj
          exact Real.mul_le_mul_of_nonneg_left (hrmono rb N (2 * N - j) hrb_nn (by omega)) (hra_nn j)
        have h2 : rsum N (fun j => ra j * rsum (2 * N - j) rb) ≤
            rsum (2 * N) (fun j => ra j * rsum (2 * N - j) rb) := by
          apply hrmono _ N (2 * N) (fun j => Real.mul_nonneg (hra_nn j) (by
            have : rsum 0 rb ≤ rsum (2 * N - j) rb := hrmono rb 0 (2 * N - j) hrb_nn (Nat.zero_le _)
            exact this)) (by omega)
        exact Real.le_trans h1 h2
      have hrtriangle : rsum N (fun j => ra j * rsum N rb) - rsum N (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) =
          rsum N (fun j => ra j * rsum j (fun r => rb (N - j + r))) := by
        have h := htriangle N (fun j => Complex.ofReal (ra j)) (fun k => Complex.ofReal (rb k))
        have hcs : ∀ (m : Nat) (f : Nat → Real), csum m (fun k => Complex.ofReal (f k)) = Complex.ofReal (rsum m f) := by
          intro m f; induction m with
          | zero => rfl
          | succ k ihk => simp only [csum, rsum, ihk, ← Complex.ofReal_add]
        have hl1 : csum N (fun j => Complex.ofReal (ra j) * csum N (fun k => Complex.ofReal (rb k))) =
            Complex.ofReal (rsum N (fun j => ra j * rsum N rb)) := by
          rw [← hcs]; congr 1; funext j; rw [hcs, Complex.ofReal_mul]
        have hl2 : csum N (fun n => csum (n + 1) (fun j => Complex.ofReal (ra j) * Complex.ofReal (rb (n - j)))) =
            Complex.ofReal (rsum N (fun n => rsum (n + 1) (fun j => ra j * rb (n - j)))) := by
          rw [← hcs]; congr 1; funext n; rw [← hcs]; congr 1; funext j; exact (Complex.ofReal_mul _ _).symm
        have hr1 : csum N (fun j => Complex.ofReal (ra j) * csum j (fun r => Complex.ofReal (rb (N - j + r)))) =
            Complex.ofReal (rsum N (fun j => ra j * rsum j (fun r => rb (N - j + r)))) := by
          rw [← hcs]; congr 1; funext j; rw [hcs, Complex.ofReal_mul]
        rw [hl1, hl2, hr1, ← Complex.ofReal_sub] at h
        exact congrArg Complex.re h
      rw [hreal_diff, Complex.abs_ofReal]
      have hsub_le : rsum N (fun j => ra j * rsum j (fun r => rb (N - j + r))) ≤
          rsum (2 * N) (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) -
          rsum N (fun n => rsum (n + 1) (fun j => ra j * rb (n - j))) := by
        rw [← hrtriangle]
        exact Real.add_le_add_right hprod_le_2N _
      exact Real.le_trans hsub_le (Real.le_abs_self _)
    have hlt := hN0 (2 * N) N (by omega) hN
    exact Real.lt_of_le_of_lt (Real.le_trans hle1 hreal_prod) hlt
  -- Combine `expPartial (z+w) → exp(z+w)` and `expPartial z * expPartial w → exp z * exp w`
  have ht_add : Complex.Tendsto (fun N => expPartial z N * expPartial w N) (Complex.exp (z + w)) := by
    have h1 := Complex.tendsto_add hdiff_zero (Complex.exp_tendsto (z + w))
    rw [Complex.zero_add] at h1
    have hfun : (fun N => (expPartial z N * expPartial w N - expPartial (z + w) N) + expPartial (z + w) N) =
        fun N => expPartial z N * expPartial w N := by
      funext N
      rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-expPartial (z + w) N),
          Complex.add_neg_cancel, Complex.add_zero]
    rwa [hfun] at h1
  exact Complex.tendsto_unique ht_add hprod_tendsto

/-- For every real `x`, `|exp(i x)|² = 1` (i.e., `cos²(x) + sin²(x) = 1`). -/
theorem Complex.exp_imag_normSq (x : Real) : (Complex.exp (Complex.ofReal x * Complex.I)).normSq = 1 := by
  have h1 : Complex.exp (Complex.ofReal x * Complex.I) * (Complex.exp (Complex.ofReal x * Complex.I)).conj = 1 := by
    rw [Complex.exp_conj, ← Complex.exp_add]
    have hconj : (Complex.ofReal x * Complex.I).conj = -(Complex.ofReal x * Complex.I) := by
      rw [Complex.conj_mul, Complex.conj_ofReal]
      apply Complex.ext
      · change x * 0 - 0 * (-1) = -(x * 0 - 0 * 1)
        rw [Real.mul_zero, Real.zero_mul, Real.zero_mul, Real.sub_zero]
        have : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        exact this.symm
      · change x * (-1) + 0 * 0 = -(x * 1 + 0 * 0)
        rw [Real.mul_zero, Real.add_zero, Real.add_zero, Real.mul_neg, Real.mul_one]
    rw [hconj, Complex.add_neg_cancel, Complex.exp_zero]
  have hns : (Complex.exp (Complex.ofReal x * Complex.I) * (Complex.exp (Complex.ofReal x * Complex.I)).conj).re =
      (Complex.exp (Complex.ofReal x * Complex.I)).normSq := by
    let z := Complex.exp (Complex.ofReal x * Complex.I)
    change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [Real.mul_neg, Real.sub_eq_add_neg, Real.neg_neg]
  rw [← hns, h1]; rfl

/-! ### Continuity of `exp(i x)`, Construction of `π/2` and `exp(2π i θ)`, and Roots-of-Unity Orthogonality -/

theorem fact_ge_two_pow (k : Nat) : 2 ^ k ≤ fact (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) ih

theorem Complex.conj_one : (1 : Complex).conj = 1 := Complex.conj_ofReal 1

theorem Complex.exp_sub_one_le {z : Complex} (hz : z.abs ≤ 1) :
    (Complex.exp z - 1).abs ≤ 2 * z.abs := by
  have hpart : ∀ n, 1 ≤ n → (expPartial z n - 1).abs ≤ 2 * z.abs := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have hsplit : ∀ m : Nat, expPartial z (m + 1) - 1 =
          z * csum m (fun k => z ^ k / Complex.ofNat (fact (k + 1))) := by
        intro m; induction m with
        | zero =>
          change ((0 : Complex) + (1 : Complex) / (1 : Complex)) - 1 = z * 0
          rw [Complex.zero_add, Complex.mul_zero]
          have h1 : (1 : Complex) / (1 : Complex) = 1 := by
            change 1 * (1 : Complex).inv = 1
            exact Complex.mul_inv_cancel (fun h => Real.zero_ne_one (congrArg Complex.re h).symm)
          rw [h1, Complex.sub_self]
        | succ k ih =>
          change (expPartial z (k + 1) + z ^ (k + 1) / Complex.ofNat (fact (k + 1))) - 1 =
            z * (csum k (fun j => z ^ j / Complex.ofNat (fact (j + 1))) + z ^ k / Complex.ofNat (fact (k + 1)))
          rw [Complex.left_distrib, ← ih]
          have heq1 : z * (z ^ k / Complex.ofNat (fact (k + 1))) = z ^ (k + 1) / Complex.ofNat (fact (k + 1)) := by
            change z * (z ^ k * (Complex.ofNat (fact (k + 1))).inv) = (z * z ^ k) * (Complex.ofNat (fact (k + 1))).inv
            rw [Complex.mul_assoc]
          rw [heq1]
          apply Complex.ext
          · change ((expPartial z (k + 1)).re + _) - 1 = ((expPartial z (k + 1)).re - 1) + _
            simp only [Real.sub_eq_add_neg]; rw [Real.add_assoc, Real.add_comm _ (-1), ← Real.add_assoc]
          · change ((expPartial z (k + 1)).im + _) - 0 = ((expPartial z (k + 1)).im - 0) + _
            rw [Real.sub_zero, Real.sub_zero]
      rw [hsplit m, Complex.abs_mul, Real.mul_comm 2 z.abs]
      apply Real.mul_le_mul_of_nonneg_left _ (Complex.abs_nonneg z)
      have h1 := csum_abs_le m (fun k => z ^ k / Complex.ofNat (fact (k + 1)))
      have hpow2 : ∀ k : Nat, ((1 : Real) / 2) ^ k = Real.inv (Real.ofNat (2 ^ k)) := fun k => by
        induction k with
        | zero =>
          change (1 : Real) = Real.inv 1
          have := Real.mul_inv_cancel (Real.zero_ne_one.symm); rw [Real.one_mul] at this; exact this.symm
        | succ j ihj =>
          change ((1 : Real) / 2) * ((1 : Real) / 2) ^ j = Real.inv (Real.ofNat (2 ^ (j + 1)))
          rw [ihj, Nat.pow_succ, Real.ofNat_mul]
          have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
          have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
          have hj_pos : (0 : Real) < Real.ofNat (2 ^ j) := Real.ofNat_pos (Nat.pow_pos (by decide))
          have hj_ne : Real.ofNat (2 ^ j) ≠ 0 := fun h => by rw [h] at hj_pos; exact Real.lt_irrefl 0 hj_pos
          have hp_ne : Real.ofNat (2 ^ j) * Real.ofNat 2 ≠ 0 := fun h => by
            have := Real.mul_pos hj_pos h2pos; change 0 < Real.ofNat (2 ^ j) * Real.ofNat 2 at this
            rw [h] at this; exact Real.lt_irrefl 0 this
          have eq1 : (((1 : Real) / 2) * Real.inv (Real.ofNat (2 ^ j))) * (Real.ofNat (2 ^ j) * 2) = 1 := by
            rw [Real.mul_comm (Real.ofNat (2 ^ j)) 2, Real.mul_mul_mul_comm,
                Real.div_mul_cancel h2ne, Real.inv_mul_cancel hj_ne, Real.mul_one]
          have eq2 := congrArg (fun t => t * Real.inv (Real.ofNat (2 ^ j) * Real.ofNat 2)) eq1
          change (((1 : Real) / 2) * Real.inv (Real.ofNat (2 ^ j))) * (Real.ofNat (2 ^ j) * Real.ofNat 2) *
              Real.inv (Real.ofNat (2 ^ j) * Real.ofNat 2) = 1 * Real.inv (Real.ofNat (2 ^ j) * Real.ofNat 2) at eq2
          rw [Real.mul_assoc, Real.mul_inv_cancel hp_ne, Real.mul_one, Real.one_mul] at eq2
          exact eq2
      have h2 : rsum m (fun k => (z ^ k / Complex.ofNat (fact (k + 1))).abs) ≤
          rsum m (fun k => ((1 : Real) / 2) ^ k) := by
        apply rsum_le; intro k _
        have hne : Complex.ofNat (fact (k + 1)) ≠ 0 := fun h => by
          have hpos := Real.ofNat_pos (fact_pos (k + 1))
          have hre : Real.ofNat (fact (k + 1)) = 0 := congrArg Complex.re h
          rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
        rw [Complex.abs_div hne, Complex.abs_pow]
        have habs_n : (Complex.ofNat (fact (k + 1))).abs = Real.ofNat (fact (k + 1)) := by
          unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
        rw [habs_n]
        have hpow_le : z.abs ^ k ≤ 1 := by
          have h := Real.pow_le_pow_of_le_left (Complex.abs_nonneg z) hz k
          have h1p : ∀ d : Nat, (1 : Real) ^ d = 1 := fun d => by
            induction d with | zero => rfl | succ d ihd => exact (Real.one_mul ((1 : Real) ^ d)).trans ihd
          rwa [h1p k] at h
        have hpos_f : (0 : Real) < Real.ofNat (fact (k + 1)) := Real.ofNat_pos (fact_pos (k + 1))
        have h1' := Real.mul_le_mul_of_nonneg_right hpow_le (Real.le_of_lt (Real.inv_pos hpos_f))
        rw [Real.one_mul, ← Real.div_eq_mul_inv] at h1'
        rw [hpow2 k]
        have hle_nat : Real.ofNat (2 ^ k) ≤ Real.ofNat (fact (k + 1)) := Real.ofNat_le_ofNat (fact_ge_two_pow k)
        have hpos_2k : (0 : Real) < Real.ofNat (2 ^ k) := Real.ofNat_pos (Nat.pow_pos (by decide))
        have hne_2k : Real.ofNat (2 ^ k) ≠ 0 := fun h => by rw [h] at hpos_2k; exact Real.lt_irrefl 0 hpos_2k
        have hne_f : Real.ofNat (fact (k + 1)) ≠ 0 := fun h => by rw [h] at hpos_f; exact Real.lt_irrefl 0 hpos_f
        have hinv_le : Real.inv (Real.ofNat (fact (k + 1))) ≤ Real.inv (Real.ofNat (2 ^ k)) := by
          have s1 := Real.mul_le_mul_of_nonneg_right hle_nat (Real.le_of_lt (Real.inv_pos hpos_f))
          rw [Real.mul_inv_cancel hne_f] at s1
          have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hpos_2k))
          rw [← Real.mul_assoc, Real.inv_mul_cancel hne_2k, Real.one_mul, Real.mul_one] at s2
          exact s2
        exact Real.le_trans h1' hinv_le
      have hhalf_nn : (0 : Real) ≤ (1 : Real) / 2 := Real.le_of_lt (Real.half_pos (Real.ofRat_lt_ofRat.mpr (by decide)))
      have hhalf_lt1 : (1 : Real) / 2 < 1 := by
        have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
        have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
        have h12 : (1 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
        have := Real.mul_lt_mul_of_pos_right h12 (Real.inv_pos h2pos)
        rwa [Real.mul_inv_cancel h2ne, ← Real.div_eq_mul_inv] at this
      have hgeom := Real.geom_sum_bound ((1 : Real) / 2) hhalf_nn hhalf_lt1 m
      have h1sub : (1 : Real) / (1 - (1 : Real) / 2) = 2 := by
        have h2ne : (2 : Real) ≠ 0 := fun h => by
          have : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
          rw [h] at this; exact Real.lt_irrefl 0 this
        have hsub : 1 - (1 : Real) / 2 = (1 : Real) / 2 := by
          calc 1 - (1 : Real) / 2 = ((1 : Real) / 2 + (1 : Real) / 2) - (1 : Real) / 2 := by rw [Real.add_halves]
            _ = (1 : Real) / 2 := by rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
        rw [hsub]
        have hne_half : (1 : Real) / 2 ≠ 0 := fun h => by
          have h1p : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
          have hpos := Real.half_pos h1p
          rw [h] at hpos; exact Real.lt_irrefl 0 hpos
        have h1' : (1 : Real) / ((1 : Real) / 2) * ((1 : Real) / 2) = 2 * ((1 : Real) / 2) := by
          rw [Real.div_mul_cancel hne_half, Real.mul_comm, Real.div_mul_cancel h2ne]
        have h2' := congrArg (fun t => t * Real.inv ((1 : Real) / 2)) h1'
        rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel hne_half, Real.mul_one, Real.mul_one] at h2'
        exact h2'
      rw [h1sub] at hgeom
      exact Real.le_trans h1 (Real.le_trans h2 hgeom)
  -- Take limit n → ∞ (shifted by 1)
  have ht : Complex.Tendsto (fun n => expPartial z (n + 1) - 1) (Complex.exp z - 1) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Complex.exp_tendsto z ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hsub : (expPartial z (n + 1) - 1) - (Complex.exp z - 1) = expPartial z (n + 1) - Complex.exp z := by
      apply Complex.ext
      · change ((expPartial z (n + 1)).re - 1) - ((Complex.exp z).re - 1) = (expPartial z (n + 1)).re - (Complex.exp z).re
        simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
        rw [Real.add_add_add_comm, Real.neg_add_cancel, Real.add_zero]
      · change ((expPartial z (n + 1)).im - 0) - ((Complex.exp z).im - 0) = (expPartial z (n + 1)).im - (Complex.exp z).im
        rw [Real.sub_zero, Real.sub_zero]
    rw [hsub]; exact hN (n + 1) (by omega)
  exact Complex.tendsto_abs_le ht (fun n => hpart (n + 1) (Nat.succ_pos n))

theorem Complex.exp_imag_lipschitz {x y : Real} (hxy : Real.abs (x - y) ≤ 1) :
    (Complex.exp (Complex.ofReal x * Complex.I) - Complex.exp (Complex.ofReal y * Complex.I)).abs ≤
    2 * Real.abs (x - y) := by
  have hdecomp : Complex.exp (Complex.ofReal x * Complex.I) - Complex.exp (Complex.ofReal y * Complex.I) =
      Complex.exp (Complex.ofReal y * Complex.I) * (Complex.exp (Complex.ofReal (x - y) * Complex.I) - 1) := by
    rw [Complex.mul_sub, Complex.mul_one, ← Complex.exp_add]
    congr 1; congr 1
    rw [← Complex.right_distrib, ← Complex.ofReal_add]
    congr 1
    rw [Real.sub_eq_add_neg, Real.add_comm x (-y), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  rw [hdecomp, Complex.abs_mul]
  have habs1 : (Complex.exp (Complex.ofReal y * Complex.I)).abs = 1 := by
    unfold Complex.abs; rw [Complex.exp_imag_normSq]
    have h1p : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    exact Real.sqrt_eq_of_sq (Real.le_of_lt h1p) (Real.mul_one 1)
  rw [habs1, Real.one_mul]
  have hI : Complex.I.abs = 1 := by
    unfold Complex.abs Complex.I Complex.normSq
    rw [Real.mul_zero, Real.zero_add, Real.mul_one]
    have h1p : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    exact Real.sqrt_eq_of_sq (Real.le_of_lt h1p) (Real.mul_one 1)
  have harg : (Complex.ofReal (x - y) * Complex.I).abs = Real.abs (x - y) := by
    rw [Complex.abs_mul, Complex.abs_ofReal, hI, Real.mul_one]
  have h := Complex.exp_sub_one_le (z := Complex.ofReal (x - y) * Complex.I) (by rwa [harg])
  rwa [harg] at h

/-- Powers of `I`: `I^2 = -1`, `I^3 = -I`, `I^4 = 1`. -/
theorem Complex.I_sq : Complex.I * Complex.I = -1 := by
  apply Complex.ext
  · change 0 * 0 - 1 * 1 = -1; rw [Real.mul_zero, Real.mul_one, Real.zero_sub]
  · change 0 * 1 + 1 * 0 = -(0 : Real)
    rw [Real.zero_mul, Real.mul_zero, Real.add_zero]
    have : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    exact this.symm

/-- Alternating partial sums of `cos x` and `sin x` for `x ∈ [0, 2]`:
`cos 2 ≤ -1/3 < 0`, and `sin x ≥ x / 3 > 0` for `0 < x ≤ 2`. -/
theorem Real.cos_zero : Real.cos 0 = 1 := by
  unfold Real.cos
  have h0 : Complex.ofReal 0 * Complex.I = 0 := Complex.zero_mul Complex.I
  rw [h0, Complex.exp_zero]; rfl

theorem Real.exp_imag_re_im_step (x : Real) (k : Nat) :
    ((Complex.ofReal x * Complex.I) ^ (2 * k) / Complex.ofNat (fact (2 * k))).re =
      (if k % 2 = 0 then (1 : Real) else -1) * (x ^ (2 * k) / Real.ofNat (fact (2 * k))) ∧
    ((Complex.ofReal x * Complex.I) ^ (2 * k) / Complex.ofNat (fact (2 * k))).im = 0 ∧
    ((Complex.ofReal x * Complex.I) ^ (2 * k + 1) / Complex.ofNat (fact (2 * k + 1))).re = 0 ∧
    ((Complex.ofReal x * Complex.I) ^ (2 * k + 1) / Complex.ofNat (fact (2 * k + 1))).im =
      (if k % 2 = 0 then (1 : Real) else -1) * (x ^ (2 * k + 1) / Real.ofNat (fact (2 * k + 1))) := by
  -- Helper: `(ofReal x * I)^(2k) = ofReal ((if k%2=0 then 1 else -1) * x^(2k))`
  have hpow_even : ∀ m : Nat, (Complex.ofReal x * Complex.I) ^ (2 * m) =
      Complex.ofReal ((if m % 2 = 0 then (1 : Real) else -1) * x ^ (2 * m)) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_mod, ↓reduceIte]; change 1 = Complex.ofReal (1 * 1)
      rw [Real.mul_one]; rfl
    | succ m ihm =>
      have h2m : 2 * (m + 1) = (2 * m) + 2 := by omega
      rw [h2m]
      have hstep : ∀ z : Complex, ∀ d : Nat, z ^ (d + 2) = (z * z) * z ^ d := fun z d => by
        change z * (z * z ^ d) = _; rw [Complex.mul_assoc]
      have hstepR : ∀ r : Real, ∀ d : Nat, r ^ (d + 2) = (r * r) * r ^ d := fun r d => by
        change r * (r * r ^ d) = _; rw [Real.mul_assoc]
      rw [hstep, ihm, hstepR]
      have hsq : (Complex.ofReal x * Complex.I) * (Complex.ofReal x * Complex.I) = Complex.ofReal (-(x * x)) := by
        calc (Complex.ofReal x * Complex.I) * (Complex.ofReal x * Complex.I)
            = (Complex.ofReal x * Complex.ofReal x) * (Complex.I * Complex.I) := by
              rw [Complex.mul_assoc, ← Complex.mul_assoc Complex.I, Complex.mul_comm Complex.I (Complex.ofReal x),
                  Complex.mul_assoc (Complex.ofReal x), ← Complex.mul_assoc]
          _ = Complex.ofReal (x * x) * (-1) := by rw [← Complex.ofReal_mul, Complex.I_sq]
          _ = Complex.ofReal (-(x * x)) := by rw [Complex.mul_neg, Complex.mul_one, Complex.ofReal_neg]
      rw [hsq, ← Complex.ofReal_mul]
      congr 1
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm1, ↓reduceIte, Real.one_mul, Real.neg_mul]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte, Real.one_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg]
  have hdiv_ofReal : ∀ (r : Real) (m : Nat),
      Complex.ofReal r / Complex.ofNat (fact m) = Complex.ofReal (r / Real.ofNat (fact m)) := fun r m => by
    have hne : Real.ofNat (fact m) ≠ 0 := fun h => by
      have := Real.ofNat_pos (fact_pos m); rw [h] at this; exact Real.lt_irrefl 0 this
    have hyc : Complex.ofReal (Real.ofNat (fact m)) ≠ 0 := fun h => hne (congrArg Complex.re h)
    have h1 : Complex.ofReal (r / Real.ofNat (fact m)) * Complex.ofReal (Real.ofNat (fact m)) = Complex.ofReal r := by
      rw [← Complex.ofReal_mul, Real.div_mul_cancel hne]
    have h2 := congrArg (fun t => t * (Complex.ofReal (Real.ofNat (fact m))).inv) h1
    rw [Complex.mul_assoc, Complex.mul_inv_cancel hyc, Complex.mul_one] at h2
    exact h2.symm
  have heven := hpow_even k
  have hdiv_even : (Complex.ofReal x * Complex.I) ^ (2 * k) / Complex.ofNat (fact (2 * k)) =
      Complex.ofReal ((if k % 2 = 0 then (1 : Real) else -1) * (x ^ (2 * k) / Real.ofNat (fact (2 * k)))) := by
    rw [heven, hdiv_ofReal]
    congr 1; rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.mul_assoc]
  have hodd : (Complex.ofReal x * Complex.I) ^ (2 * k + 1) / Complex.ofNat (fact (2 * k + 1)) =
      Complex.ofReal ((if k % 2 = 0 then (1 : Real) else -1) * (x ^ (2 * k + 1) / Real.ofNat (fact (2 * k + 1)))) * Complex.I := by
    rw [Complex.pow_succ, heven]
    have hmul : (Complex.ofReal x * Complex.I) * Complex.ofReal ((if k % 2 = 0 then (1 : Real) else -1) * x ^ (2 * k)) =
        Complex.ofReal ((if k % 2 = 0 then (1 : Real) else -1) * x ^ (2 * k + 1)) * Complex.I := by
      rw [Complex.mul_assoc, Complex.mul_comm Complex.I, ← Complex.mul_assoc, ← Complex.ofReal_mul]
      congr 1; congr 1
      rw [Real.mul_comm x, Real.mul_assoc, Real.mul_comm (x ^ (2 * k)) x]; rfl
    rw [hmul]
    change (Complex.ofReal _ * Complex.I) * (Complex.ofNat (fact (2 * k + 1))).inv = _
    rw [Complex.mul_comm (Complex.ofReal _) Complex.I, Complex.mul_assoc, Complex.mul_comm Complex.I]
    change Complex.ofReal _ / Complex.ofNat (fact (2 * k + 1)) * Complex.I = _
    rw [hdiv_ofReal]
    congr 1; congr 1; rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.mul_assoc]
  rw [hdiv_even, hodd]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change _ * 0 - 0 * 1 = 0; rw [Real.mul_zero, Real.zero_mul, Real.sub_zero]
  · change _ * 1 + 0 * 0 = _; rw [Real.mul_one, Real.mul_zero, Real.add_zero]; rfl

/-- Helper: for `0 ≤ x ≤ 2` and `m ≥ 2`, `x^(m+2)/(m+2)! ≤ x^m/m!`. -/
theorem Real.term_decreasing {x : Real} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) {m : Nat} (hm : 2 ≤ m) :
    x ^ (m + 2) / Real.ofNat (fact (m + 2)) ≤ x ^ m / Real.ofNat (fact m) := by
  have hsq : x * x ≤ 4 := by
    have h2pos : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
    have s1 := Real.mul_le_mul_of_nonneg_right hx2 hx0
    have s2 := Real.mul_le_mul_of_nonneg_left hx2 h2pos
    have h4 : (2 : Real) * 2 = 4 := by
      show Real.ofRat 2 * Real.ofRat 2 = Real.ofRat 4
      rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
    rw [h4] at s2; exact Real.le_trans s1 s2
  have hprod_ge : (4 : Real) ≤ Real.ofNat ((m + 2) * (m + 1)) := by
    have hnat : 4 ≤ (m + 2) * (m + 1) := by
      have : 4 * 3 ≤ (m + 2) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact Real.ofNat_le_ofNat hnat
  have hle : x * x ≤ Real.ofNat ((m + 2) * (m + 1)) := Real.le_trans hsq hprod_ge
  have hpos_m : (0 : Real) < Real.ofNat (fact m) := Real.ofNat_pos (fact_pos m)
  have hpos_m2 : (0 : Real) < Real.ofNat (fact (m + 2)) := Real.ofNat_pos (fact_pos (m + 2))
  have hne_m : Real.ofNat (fact m) ≠ 0 := fun h => by rw [h] at hpos_m; exact Real.lt_irrefl 0 hpos_m
  have hne_m2 : Real.ofNat (fact (m + 2)) ≠ 0 := fun h => by rw [h] at hpos_m2; exact Real.lt_irrefl 0 hpos_m2
  have hf2 : Real.ofNat (fact (m + 2)) = Real.ofNat ((m + 2) * (m + 1)) * Real.ofNat (fact m) := by
    have hnat : fact (m + 2) = (m + 2) * (m + 1) * fact m := by
      change (m + 2) * ((m + 1) * fact m) = _; rw [Nat.mul_assoc]
    rw [hnat, Real.ofNat_mul]
  have hxp : x ^ (m + 2) = (x * x) * x ^ m := by
    change x * (x * x ^ m) = _; rw [Real.mul_assoc]
  have h1 := Real.mul_le_mul_of_nonneg_right hle (Real.pow_nonneg hx0 m)
  rw [← hxp] at h1
  have h2 := Real.mul_le_mul_of_nonneg_right h1 (Real.le_of_lt (Real.inv_pos hpos_m2))
  rw [← Real.div_eq_mul_inv] at h2
  have hrhs : Real.ofNat ((m + 2) * (m + 1)) * x ^ m * Real.inv (Real.ofNat (fact (m + 2))) =
      x ^ m / Real.ofNat (fact m) := by
    have hmul : (Real.ofNat ((m + 2) * (m + 1)) * x ^ m * Real.inv (Real.ofNat (fact (m + 2)))) * Real.ofNat (fact (m + 2)) =
        (x ^ m / Real.ofNat (fact m)) * Real.ofNat (fact (m + 2)) := by
      rw [Real.mul_assoc, Real.inv_mul_cancel hne_m2, Real.mul_one, hf2,
          Real.mul_comm (Real.ofNat ((m + 2) * (m + 1))) (Real.ofNat (fact m)),
          ← Real.mul_assoc, Real.div_mul_cancel hne_m, Real.mul_comm]
    have h3 := congrArg (fun t => t * Real.inv (Real.ofNat (fact (m + 2)))) hmul
    have hl : (Real.ofNat ((m + 2) * (m + 1)) * x ^ m * Real.inv (Real.ofNat (fact (m + 2))) * Real.ofNat (fact (m + 2))) *
        Real.inv (Real.ofNat (fact (m + 2))) = Real.ofNat ((m + 2) * (m + 1)) * x ^ m * Real.inv (Real.ofNat (fact (m + 2))) := by
      rw [Real.mul_assoc _ (Real.ofNat (fact (m + 2))), Real.mul_inv_cancel hne_m2, Real.mul_one]
    have hr : (x ^ m / Real.ofNat (fact m) * Real.ofNat (fact (m + 2))) * Real.inv (Real.ofNat (fact (m + 2))) =
        x ^ m / Real.ofNat (fact m) := by
      rw [Real.mul_assoc, Real.mul_inv_cancel hne_m2, Real.mul_one]
    rw [hl, hr] at h3
    exact h3
  rwa [hrhs] at h2

/-- `cos 2 ≤ -1/3 < 0`. -/
theorem Real.cos_two_neg : Real.cos 2 < 0 := by
  let f : Nat → Complex := fun k => (Complex.ofReal 2 * Complex.I) ^ k / Complex.ofNat (fact k)
  -- For all M : Nat, `(expPartial (2*I) (4*M + 6)).re ≤ -1/3`
  have hbound : ∀ M : Nat, (expPartial (Complex.ofReal 2 * Complex.I) (4 * M + 6)).re ≤ -((1 : Real) / 3) := by
    intro M; induction M with
    | zero =>
      -- 6 terms: k = 0,1,2,3,4,5; real parts are 1, 0, -2, 0, 2/3, 0; sum = -1/3
      have h0 := Real.exp_imag_re_im_step 2 0
      have h1 := Real.exp_imag_re_im_step 2 1
      have h2 := Real.exp_imag_re_im_step 2 2
      have hsum : (expPartial (Complex.ofReal 2 * Complex.I) 6).re =
          (f 0).re + (f 1).re + (f 2).re + (f 3).re + (f 4).re + (f 5).re := by
        change ((((((0 : Real) + (f 0).re) + (f 1).re) + (f 2).re) + (f 3).re) + (f 4).re) + (f 5).re = _
        rw [Real.zero_add]
      have hf0 : (f 0).re = Real.ofRat 1 := by
        have := h0.1; simp only [Nat.mul_zero, Nat.zero_mod, ↓reduceIte, Real.one_mul] at this
        rw [this]; change (1 : Real) / (1 : Real) = 1
        have h1ne : (1 : Real) ≠ 0 := Real.zero_ne_one.symm
        rw [Real.div_eq_mul_inv]; exact Real.mul_inv_cancel h1ne
      have hf1 : (f 1).re = 0 := h0.2.2.1
      have hf2 : (f 2).re = Real.ofRat (-2) := by
        have := h1.1
        have hne : (1 : Nat) % 2 ≠ 0 := by decide
        simp only [Nat.mul_one, hne, ↓reduceIte, Real.neg_mul, Real.one_mul] at this
        rw [this]
        have hval : (2 : Real) ^ 2 / Real.ofNat (fact 2) = Real.ofRat 2 := by
          have h2ne : (2 : Real) ≠ 0 := fun h => by
            have : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide); rw [h] at this; exact Real.lt_irrefl 0 this
          have hsq : (2 : Real) ^ 2 = (2 : Real) * 2 := by
            show (2 : Real) * ((2 : Real) * (1 : Real)) = (2 : Real) * 2; rw [Real.mul_one]
          have hf : Real.ofNat (fact 2) = 2 := rfl
          rw [hsq, hf, Real.mul_div_cancel h2ne]; rfl
        rw [hval, ← Real.ofRat_neg]
      have hf3 : (f 3).re = 0 := h1.2.2.1
      have hf4 : (f 4).re = Real.ofRat (2 / 3) := by
        have := h2.1
        have hm2 : (2 : Nat) % 2 = 0 := rfl
        simp only [hm2, ↓reduceIte, Real.one_mul] at this
        rw [this]
        have hpow4 : (2 : Real) ^ 4 = Real.ofRat 16 := by
          change Real.ofRat 2 * (Real.ofRat 2 * (Real.ofRat 2 * (Real.ofRat 2 * Real.ofRat 1))) = Real.ofRat 16
          simp only [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
        have hfact4 : Real.ofNat (fact 4) = Real.ofRat 24 := rfl
        rw [hpow4, hfact4]
        have h24ne : Real.ofRat 24 ≠ 0 := fun h => absurd (Real.ofRat_inj h) (by decide)
        have hmul : Real.ofRat (2 / 3) * Real.ofRat 24 = Real.ofRat 16 := by
          rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
        have h2' := congrArg (fun t => t * Real.inv (Real.ofRat 24)) hmul
        rw [Real.mul_assoc, Real.mul_inv_cancel h24ne, Real.mul_one] at h2'
        exact h2'.symm
      have hf5 : (f 5).re = 0 := h2.2.2.1
      rw [hsum, hf0, hf1, hf2, hf3, hf4, hf5, Real.add_zero, Real.add_zero, Real.add_zero]
      rw [← Real.ofRat_add, ← Real.ofRat_add]
      have hrat : Real.ofRat (1 + -2 + 2 / 3) = -((1 : Real) / 3) := by
        have h3ne : (3 : Real) ≠ 0 := fun h => by
          have : (0 : Real) < 3 := Real.ofRat_lt_ofRat.mpr (by decide); rw [h] at this; exact Real.lt_irrefl 0 this
        have hmul : Real.ofRat (1 + -2 + 2 / 3) * 3 = -((1 : Real) / 3) * 3 := by
          rw [Real.neg_mul, Real.div_mul_cancel h3ne]
          change Real.ofRat (1 + -2 + 2 / 3) * Real.ofRat 3 = -Real.ofRat 1
          rw [← Real.ofRat_mul, ← Real.ofRat_neg]; exact congrArg Real.ofRat (by grind)
        have h2' := congrArg (fun t => t * Real.inv 3) hmul
        rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h3ne, Real.mul_one, Real.mul_one] at h2'
        exact h2'
      rw [hrat]; exact Real.le_refl _
    | succ M ih =>
      -- Next 4 terms: 4M+6, 4M+7, 4M+8, 4M+9
      -- Real parts: -2^(4M+6)/(4M+6)!, 0, +2^(4M+8)/(4M+8)!, 0; sum ≤ 0!
      have h4 : 4 * (M + 1) + 6 = (4 * M + 6) + 4 := by omega
      rw [h4]
      have hstep : (expPartial (Complex.ofReal 2 * Complex.I) ((4 * M + 6) + 4)).re =
          (expPartial (Complex.ofReal 2 * Complex.I) (4 * M + 6)).re +
          ((f (4 * M + 6)).re + (f (4 * M + 7)).re + (f (4 * M + 8)).re + (f (4 * M + 9)).re) := by
        change (((((expPartial (Complex.ofReal 2 * Complex.I) (4 * M + 6)).re + (f (4 * M + 6)).re) +
          (f (4 * M + 7)).re) + (f (4 * M + 8)).re) + (f (4 * M + 9)).re) = _
        simp only [Real.add_assoc]
      rw [hstep]
      have s1 := Real.exp_imag_re_im_step 2 (2 * M + 3)
      have s2 := Real.exp_imag_re_im_step 2 (2 * M + 4)
      have hm1 : (2 * M + 3) % 2 ≠ 0 := by omega
      have hm2 : (2 * M + 4) % 2 = 0 := by omega
      have hf6 : (f (4 * M + 6)).re = -((2 : Real) ^ (4 * M + 6) / Real.ofNat (fact (4 * M + 6))) := by
        have := s1.1; have he : 2 * (2 * M + 3) = 4 * M + 6 := by omega
        rw [he] at this; simp only [hm1, ↓reduceIte, Real.neg_mul, Real.one_mul] at this; exact this
      have hf7 : (f (4 * M + 7)).re = 0 := by
        have := s1.2.2.1; have he : 2 * (2 * M + 3) + 1 = 4 * M + 7 := by omega
        rw [he] at this; exact this
      have hf8 : (f (4 * M + 8)).re = (2 : Real) ^ (4 * M + 8) / Real.ofNat (fact (4 * M + 8)) := by
        have := s2.1; have he : 2 * (2 * M + 4) = 4 * M + 8 := by omega
        rw [he] at this; simp only [hm2, ↓reduceIte, Real.one_mul] at this; exact this
      have hf9 : (f (4 * M + 9)).re = 0 := by
        have := s2.2.2.1; have he : 2 * (2 * M + 4) + 1 = 4 * M + 9 := by omega
        rw [he] at this; exact this
      rw [hf6, hf7, hf8, hf9, Real.add_zero, Real.add_zero]
      have hdec := Real.term_decreasing (x := 2) (Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide)))
        (Real.le_refl 2) (m := 4 * M + 6) (by omega)
      have hnonpos : -((2 : Real) ^ (4 * M + 6) / Real.ofNat (fact (4 * M + 6))) +
          (2 : Real) ^ (4 * M + 8) / Real.ofNat (fact (4 * M + 8)) ≤ 0 := by
        have := Real.add_le_add_left hdec (-((2 : Real) ^ (4 * M + 6) / Real.ofNat (fact (4 * M + 6))))
        rwa [Real.neg_add_cancel] at this
      have := Real.add_le_add ih hnonpos
      rwa [Real.add_zero] at this
  have ht : Real.Tendsto (fun M => (expPartial (Complex.ofReal 2 * Complex.I) (4 * M + 6)).re) (Real.cos 2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Complex.exp_tendsto (Complex.ofReal 2 * Complex.I) ε hε
    refine ⟨N, fun M hM => ?_⟩
    exact Real.lt_of_le_of_lt (Complex.abs_re_le (expPartial (Complex.ofReal 2 * Complex.I) (4 * M + 6) -
      Complex.exp (Complex.ofReal 2 * Complex.I))) (hN (4 * M + 6) (by omega))
  have hle : Real.cos 2 ≤ -((1 : Real) / 3) :=
    Real.tendsto_le ht (fun ε hε => ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩) hbound
  have hneg : -((1 : Real) / 3) < 0 := by
    have hpos : (0 : Real) < (1 : Real) / 3 :=
      Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofRat_lt_ofRat.mpr (by decide))
    have := Real.neg_lt_neg hpos
    have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    rwa [h0] at this
  exact Real.lt_of_le_of_lt hle hneg

/-- For `0 < x ≤ 2`, `sin x ≥ x / 3 > 0`. -/
theorem Real.sin_pos_on_zero_two {x : Real} (hx0 : 0 < x) (hx2 : x ≤ 2) : 0 < Real.sin x := by
  let f : Nat → Complex := fun k => (Complex.ofReal x * Complex.I) ^ k / Complex.ofNat (fact k)
  have hbound : ∀ M : Nat, x / 3 ≤ (expPartial (Complex.ofReal x * Complex.I) (4 * M + 4)).im := by
    intro M; induction M with
    | zero =>
      have h0 := Real.exp_imag_re_im_step x 0
      have h1 := Real.exp_imag_re_im_step x 1
      have hsum : (expPartial (Complex.ofReal x * Complex.I) 4).im =
          (f 0).im + (f 1).im + (f 2).im + (f 3).im := by
        change ((((0 : Real) + (f 0).im) + (f 1).im) + (f 2).im) + (f 3).im = _
        rw [Real.zero_add]
      have hf0 : (f 0).im = 0 := h0.2.1
      have hf1 : (f 1).im = x := by
        have := h0.2.2.2; simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mod, ↓reduceIte, Real.one_mul] at this
        rw [this]; change (x * 1) / (1 : Real) = x
        have h1ne : (1 : Real) ≠ 0 := Real.zero_ne_one.symm
        rw [Real.mul_one, Real.div_eq_mul_inv]
        have h1inv : Real.inv 1 = 1 := by have := Real.mul_inv_cancel h1ne; rwa [Real.one_mul] at this
        rw [h1inv, Real.mul_one]
      have hf2 : (f 2).im = 0 := h1.2.1
      have hf3 : (f 3).im = -(x ^ 3 / 6) := by
        have := h1.2.2.2
        have hne : (1 : Nat) % 2 ≠ 0 := by decide
        simp only [hne, ↓reduceIte, Real.neg_mul, Real.one_mul] at this
        exact this
      rw [hsum, hf0, hf1, hf2, hf3, Real.zero_add, Real.add_zero, ← Real.sub_eq_add_neg]
      -- `x - x^3 / 6 ≥ x / 3`, i.e., `x^3 / 6 ≤ 2x / 3`, i.e., `x^2 ≤ 4`!
      have hsq : x * x ≤ 4 := by
        have h2pos : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
        have s1 := Real.mul_le_mul_of_nonneg_right hx2 (Real.le_of_lt hx0)
        have s2 := Real.mul_le_mul_of_nonneg_left hx2 h2pos
        have h4 : (2 : Real) * 2 = 4 := by
          show Real.ofRat 2 * Real.ofRat 2 = Real.ofRat 4
          rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
        rw [h4] at s2; exact Real.le_trans s1 s2
      have h6pos : (0 : Real) < 6 := Real.ofRat_lt_ofRat.mpr (by decide)
      have h6ne : (6 : Real) ≠ 0 := fun h => by rw [h] at h6pos; exact Real.lt_irrefl 0 h6pos
      have h3pos : (0 : Real) < 3 := Real.ofRat_lt_ofRat.mpr (by decide)
      have h3ne : (3 : Real) ≠ 0 := fun h => by rw [h] at h3pos; exact Real.lt_irrefl 0 h3pos
      have h1' : x * (x * x) ≤ x * 4 := Real.mul_le_mul_of_nonneg_left hsq (Real.le_of_lt hx0)
      have hx3 : x ^ 3 = x * (x * x) := by change x * (x * (x * 1)) = _; rw [Real.mul_one]
      rw [← hx3] at h1'
      have h2' := Real.mul_le_mul_of_nonneg_right h1' (Real.le_of_lt (Real.inv_pos h6pos))
      rw [← Real.div_eq_mul_inv] at h2'
      -- Show `x / 3 + x * 4 / 6 = x`
      have hsum_x : x / 3 + x * 4 * Real.inv 6 = x := by
        have hl : (x / 3 + x * 4 * Real.inv 6) * 6 = x * 6 := by
          rw [Real.right_distrib, Real.mul_assoc, Real.inv_mul_cancel h6ne, Real.mul_one]
          have h6_eq : (6 : Real) = 3 * 2 := by
            show Real.ofRat 6 = Real.ofRat 3 * Real.ofRat 2
            rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
          have h6_sum : (6 : Real) = 2 + 4 := by
            show Real.ofRat 6 = Real.ofRat 2 + Real.ofRat 4
            rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
          have ht1 : x / 3 * 6 = x * 2 := by
            rw [h6_eq, ← Real.mul_assoc, Real.div_mul_cancel h3ne]
          rw [ht1, h6_sum, Real.left_distrib]
        have hr := congrArg (fun t => t * Real.inv 6) hl
        have hrl : (x / 3 + x * 4 * Real.inv 6) * 6 * Real.inv 6 = x / 3 + x * 4 * Real.inv 6 := by
          rw [Real.mul_assoc _ 6, Real.mul_inv_cancel h6ne, Real.mul_one]
        have hrr : x * 6 * Real.inv 6 = x := by
          rw [Real.mul_assoc, Real.mul_inv_cancel h6ne, Real.mul_one]
        rw [hrl, hrr] at hr
        exact hr
      have h3' := Real.add_le_add_left (Real.neg_le_neg h2') x
      have h4' : x + -(x * 4 * Real.inv 6) = x / 3 := by
        calc x + -(x * 4 * Real.inv 6)
            = (x / 3 + x * 4 * Real.inv 6) + -(x * 4 * Real.inv 6) := by rw [hsum_x]
          _ = x / 3 + (x * 4 * Real.inv 6 + -(x * 4 * Real.inv 6)) := Real.add_assoc _ _ _
          _ = x / 3 := by rw [Real.add_neg_cancel, Real.add_zero]
      rw [h4'] at h3'
      exact h3'
    | succ M ih =>
      have h4 : 4 * (M + 1) + 4 = (4 * M + 4) + 4 := by omega
      rw [h4]
      have hstep : (expPartial (Complex.ofReal x * Complex.I) ((4 * M + 4) + 4)).im =
          (expPartial (Complex.ofReal x * Complex.I) (4 * M + 4)).im +
          ((f (4 * M + 4)).im + (f (4 * M + 5)).im + (f (4 * M + 6)).im + (f (4 * M + 7)).im) := by
        change (((((expPartial (Complex.ofReal x * Complex.I) (4 * M + 4)).im + (f (4 * M + 4)).im) +
          (f (4 * M + 5)).im) + (f (4 * M + 6)).im) + (f (4 * M + 7)).im) = _
        simp only [Real.add_assoc]
      rw [hstep]
      have s1 := Real.exp_imag_re_im_step x (2 * M + 2)
      have s2 := Real.exp_imag_re_im_step x (2 * M + 3)
      have hm1 : (2 * M + 2) % 2 = 0 := by omega
      have hm2 : (2 * M + 3) % 2 ≠ 0 := by omega
      have hf4 : (f (4 * M + 4)).im = 0 := by
        have := s1.2.1; have he : 2 * (2 * M + 2) = 4 * M + 4 := by omega
        rw [he] at this; exact this
      have hf5 : (f (4 * M + 5)).im = x ^ (4 * M + 5) / Real.ofNat (fact (4 * M + 5)) := by
        have := s1.2.2.2; have he : 2 * (2 * M + 2) + 1 = 4 * M + 5 := by omega
        rw [he] at this; simp only [hm1, ↓reduceIte, Real.one_mul] at this; exact this
      have hf6 : (f (4 * M + 6)).im = 0 := by
        have := s2.2.1; have he : 2 * (2 * M + 3) = 4 * M + 6 := by omega
        rw [he] at this; exact this
      have hf7 : (f (4 * M + 7)).im = -(x ^ (4 * M + 7) / Real.ofNat (fact (4 * M + 7))) := by
        have := s2.2.2.2; have he : 2 * (2 * M + 3) + 1 = 4 * M + 7 := by omega
        rw [he] at this; simp only [hm2, ↓reduceIte, Real.neg_mul, Real.one_mul] at this; exact this
      rw [hf4, hf5, hf6, hf7, Real.zero_add, Real.add_zero]
      have hdec := Real.term_decreasing (Real.le_of_lt hx0) hx2 (m := 4 * M + 5) (by omega)
      have hnonneg : 0 ≤ x ^ (4 * M + 5) / Real.ofNat (fact (4 * M + 5)) +
          -(x ^ (4 * M + 7) / Real.ofNat (fact (4 * M + 7))) := Real.sub_nonneg.mpr hdec
      have := Real.add_le_add ih hnonneg
      rwa [Real.add_zero] at this
  have ht : Real.Tendsto (fun M => (expPartial (Complex.ofReal x * Complex.I) (4 * M + 4)).im) (Real.sin x) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Complex.exp_tendsto (Complex.ofReal x * Complex.I) ε hε
    refine ⟨N, fun M hM => ?_⟩
    exact Real.lt_of_le_of_lt (Complex.abs_im_le (expPartial (Complex.ofReal x * Complex.I) (4 * M + 4) -
      Complex.exp (Complex.ofReal x * Complex.I))) (hN (4 * M + 4) (by omega))
  have hle : x / 3 ≤ Real.sin x :=
    Real.tendsto_le (fun ε hε => ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩) ht hbound
  exact Real.lt_of_lt_of_le (Real.div_pos hx0 (Real.ofRat_lt_ofRat.mpr (by decide))) hle

/-- Existence of `π/2 ∈ (0, 2)` with `exp(i * π/2) = i`. -/
theorem Real.exists_pi_half :
    ∃ p : Real, 0 < p ∧ p < 2 ∧ Complex.exp (Complex.ofReal p * Complex.I) = Complex.I := by
  have h02 : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
  have hP0 : 0 ≤ Real.cos 0 := by rw [Real.cos_zero]; exact Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
  have hP2 : ¬ (0 ≤ Real.cos 2) := Real.not_le.mpr Real.cos_two_neg
  obtain ⟨lo, hi, p, _, hP, _, hlo, hhi, h0p, hp2⟩ := Real.bisect (fun x => 0 ≤ Real.cos x) h02 hP0 hP2
  have hcos_tendsto : ∀ (f : Nat → Real), Real.Tendsto f p → Real.Tendsto (fun n => Real.cos (f n)) (Real.cos p) := by
    intro f hf ε hε
    obtain ⟨N, hN⟩ := hf (Real.min 1 (ε / 2)) (Real.min_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have hlt1 := Real.lt_of_lt_of_le (hN n hn) (Real.min_le_left _ _)
    have hlt2 := Real.lt_of_lt_of_le (hN n hn) (Real.min_le_right _ _)
    have hlip := Complex.exp_imag_lipschitz (x := f n) (y := p) (Real.le_of_lt hlt1)
    have hre := Real.le_trans (Complex.abs_re_le _) hlip
    have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
    have h2 := Real.mul_lt_mul_of_pos_left hlt2 h2pos
    rw [Real.mul_comm 2 (ε / 2), Real.div_mul_cancel h2ne] at h2
    exact Real.lt_of_le_of_lt hre h2
  have hconst0 : Real.Tendsto (fun _ => (0 : Real)) 0 := fun ε hε =>
    ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩
  have hge0 : 0 ≤ Real.cos p := Real.tendsto_le hconst0 (hcos_tendsto lo hlo) (fun n => (hP n).1)
  have hle0 : Real.cos p ≤ 0 := Real.tendsto_le (hcos_tendsto hi hhi) hconst0 (fun n => Real.le_of_lt (Real.not_le.mp (hP n).2))
  have hcosp : Real.cos p = 0 := Real.le_antisymm hle0 hge0
  have hp_pos : 0 < p := by
    rcases h0p with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, Real.cos_zero] at hcosp; exact Real.zero_ne_one hcosp.symm
  have hp_lt2 : p < 2 := by
    rcases hp2 with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hcosp; have := Real.cos_two_neg; rw [hcosp] at this; exact Real.lt_irrefl 0 this
  have hsin_pos : 0 < Real.sin p := Real.sin_pos_on_zero_two hp_pos (Real.le_of_lt hp_lt2)
  have hns : Real.cos p * Real.cos p + Real.sin p * Real.sin p = 1 := Complex.exp_imag_normSq p
  rw [hcosp, Real.mul_zero, Real.zero_add] at hns
  have hsinp : Real.sin p = 1 := by
    have h1 := Real.sqrt_eq_of_sq (Real.le_of_lt hsin_pos) hns
    have h1p : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2 := Real.sqrt_eq_of_sq (Real.le_of_lt h1p) (Real.mul_one 1)
    rw [← h1, h2]
  refine ⟨p, hp_pos, hp_lt2, Complex.ext hcosp hsinp⟩

/-- `piHalf = π/2` and `tau = 2π = 4 * piHalf`. -/
noncomputable def piHalf : Real := Classical.choose Real.exists_pi_half
noncomputable def tau : Real := 4 * piHalf

theorem piHalf_pos : 0 < piHalf := (Classical.choose_spec Real.exists_pi_half).1
theorem piHalf_lt_two : piHalf < 2 := (Classical.choose_spec Real.exists_pi_half).2.1
theorem exp_piHalf : Complex.exp (Complex.ofReal piHalf * Complex.I) = Complex.I :=
  (Classical.choose_spec Real.exists_pi_half).2.2

/-- The circle map `exp2piI θ = exp(2π i θ)`. -/
noncomputable def exp2piI (θ : Real) : Complex :=
  Complex.exp (Complex.ofReal (tau * θ) * Complex.I)

theorem exp2piI_zero : exp2piI 0 = 1 := by
  unfold exp2piI
  rw [Real.mul_zero]; change Complex.exp (0 * Complex.I) = 1
  rw [Complex.zero_mul, Complex.exp_zero]

theorem exp2piI_add (θ₁ θ₂ : Real) : exp2piI (θ₁ + θ₂) = exp2piI θ₁ * exp2piI θ₂ := by
  unfold exp2piI
  rw [Real.left_distrib, Complex.ofReal_add, Complex.right_distrib, Complex.exp_add]

theorem exp2piI_normSq (θ : Real) : (exp2piI θ).normSq = 1 :=
  Complex.exp_imag_normSq (tau * θ)

theorem exp2piI_conj (θ : Real) : (exp2piI θ).conj = exp2piI (-θ) := by
  unfold exp2piI
  rw [Complex.exp_conj, Complex.conj_mul, Complex.conj_ofReal]
  congr 1
  apply Complex.ext
  · change tau * θ * 0 - 0 * (-1) = tau * (-θ) * 0 - 0 * 1
    simp only [Real.mul_zero, Real.zero_mul, Real.sub_zero]
  · change tau * θ * (-1) + 0 * 0 = tau * (-θ) * 1 + 0 * 0
    rw [Real.mul_neg, Real.mul_neg, Real.mul_one, Real.mul_one]

theorem exp2piI_quarter : exp2piI ((1 : Real) / 4) = Complex.I := by
  unfold exp2piI tau
  have h4pos : (0 : Real) < 4 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h4ne : (4 : Real) ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
  have h : 4 * piHalf * ((1 : Real) / 4) = piHalf := by
    rw [Real.mul_comm 4 piHalf, Real.mul_assoc, Real.mul_comm 4 _, Real.div_mul_cancel h4ne, Real.mul_one]
  rw [h]; exact exp_piHalf

theorem exp2piI_one : exp2piI 1 = 1 := by
  have h1 : (1 : Real) = ((1 : Real) / 4 + (1 : Real) / 4) + ((1 : Real) / 4 + (1 : Real) / 4) := by
    have h4pos : (0 : Real) < 4 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h4ne : (4 : Real) ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
    have h4eq : (4 : Real) = (1 + 1) + (1 + 1) := by
      show Real.ofRat 4 = (Real.ofRat 1 + Real.ofRat 1) + (Real.ofRat 1 + Real.ofRat 1)
      rw [← Real.ofRat_add, ← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
    have hl : (((1 : Real) / 4 + (1 : Real) / 4) + ((1 : Real) / 4 + (1 : Real) / 4)) * 4 = 1 * 4 := by
      rw [Real.right_distrib, Real.right_distrib, Real.div_mul_cancel h4ne, Real.one_mul, h4eq]
    have hr := congrArg (fun t => t * Real.inv 4) hl
    rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_one] at hr
    exact hr.symm
  rw [h1, exp2piI_add, exp2piI_add, exp2piI_quarter, Complex.I_sq, Complex.neg_mul, Complex.mul_neg]
  have hneg1 : -(-(1 : Complex) * 1) = 1 := by
    rw [Complex.mul_one]; apply Complex.ext
    · change -(-(1 : Real)) = 1; exact Real.neg_neg 1
    · change -(-(0 : Real)) = 0; exact Real.neg_neg 0
  have : -((-(1 : Complex)) * 1) = 1 := hneg1
  have h11 : -(-((1 : Complex) * 1)) = 1 := by
    rw [Complex.mul_one]; apply Complex.ext
    · change -(-(1 : Real)) = 1; exact Real.neg_neg 1
    · change -(-(0 : Real)) = 0; exact Real.neg_neg 0
  exact h11

theorem exp2piI_pow_nat (θ : Real) (k : Nat) : (exp2piI θ) ^ k = exp2piI (Real.ofNat k * θ) := by
  induction k with
  | zero =>
    change 1 = exp2piI (0 * θ); rw [Real.zero_mul, exp2piI_zero]
  | succ k ih =>
    rw [Complex.pow_succ, ih, ← exp2piI_add]
    congr 1
    rw [Real.ofNat_add, Real.right_distrib]
    change θ + Real.ofNat k * θ = Real.ofNat k * θ + 1 * θ
    rw [Real.one_mul, Real.add_comm]

/-- For `0 < θ < 1`, `exp2piI θ ≠ 1`. -/
theorem exp2piI_ne_one {θ : Real} (h0 : 0 < θ) (h1 : θ < 1) : exp2piI θ ≠ 1 := by
  have h4pos : (0 : Real) < 4 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h4ne : (4 : Real) ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
  have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
  have hsin_q : ∀ t : Real, 0 < t → t ≤ (1 : Real) / 4 → 0 < (exp2piI t).im := by
    intro t ht0 ht4
    have hpos : 0 < tau * t := Real.mul_pos (Real.mul_pos h4pos piHalf_pos) ht0
    have hle : tau * t ≤ 2 := by
      have s1 : tau * t ≤ tau * ((1 : Real) / 4) := Real.mul_le_mul_of_nonneg_left ht4 (Real.le_of_lt (Real.mul_pos h4pos piHalf_pos))
      have heq : tau * ((1 : Real) / 4) = piHalf := by
        unfold tau; rw [Real.mul_comm 4 piHalf, Real.mul_assoc, Real.mul_comm 4 _, Real.div_mul_cancel h4ne, Real.mul_one]
      rw [heq] at s1
      exact Real.le_trans s1 (Real.le_of_lt piHalf_lt_two)
    exact Real.sin_pos_on_zero_two hpos hle
  -- Split into 4 quadrants: `(0, 1/4]`, `(1/4, 1/2]`, `(1/2, 3/4]`, `(3/4, 1)`
  by_cases hq1 : θ ≤ (1 : Real) / 4
  · intro heq
    have him := hsin_q θ h0 hq1
    rw [heq] at him; exact Real.lt_irrefl 0 him
  · by_cases hq2 : θ ≤ (1 : Real) / 2
    · intro heq
      have ht0 : 0 < θ - (1 : Real) / 4 := Real.sub_pos.mpr (Real.not_le.mp hq1)
      have ht4 : θ - (1 : Real) / 4 ≤ (1 : Real) / 4 := by
        have hhalf : (1 : Real) / 4 + (1 : Real) / 4 = (1 : Real) / 2 := by
          have hl : ((1 : Real) / 4 + (1 : Real) / 4) * 4 = ((1 : Real) / 2) * 4 := by
            rw [Real.right_distrib, Real.div_mul_cancel h4ne]
            have h42 : (4 : Real) = 2 * 2 := by
              show Real.ofRat 4 = Real.ofRat 2 * Real.ofRat 2
              rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
            have h21 : (2 : Real) = 1 + 1 := by
              show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
              rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
            rw [h42, ← Real.mul_assoc, Real.div_mul_cancel h2ne, Real.one_mul, h21]
          have hr := congrArg (fun t => t * Real.inv 4) hl
          rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_one] at hr
          exact hr
        have := Real.add_le_add_right hq2 (-((1 : Real) / 4))
        rw [← hhalf, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
        exact this
      have hdecomp : exp2piI θ = Complex.I * exp2piI (θ - (1 : Real) / 4) := by
        rw [← exp2piI_quarter, ← exp2piI_add]; congr 1
        rw [Real.sub_eq_add_neg, Real.add_comm θ _, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
      have hre : (exp2piI θ).re = -(exp2piI (θ - (1 : Real) / 4)).im := by
        rw [hdecomp]; change 0 * _ - 1 * _ = _; rw [Real.zero_mul, Real.one_mul, Real.zero_sub]
      have hpos := hsin_q (θ - (1 : Real) / 4) ht0 ht4
      rw [heq] at hre
      have hneg : (1 : Real) < 0 := by
        have := Real.neg_lt_neg hpos
        have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [h00, ← hre] at this; exact this
      exact Real.lt_irrefl 0 (Real.lt_trans (Real.ofRat_lt_ofRat.mpr (by decide)) hneg)
    · by_cases hq3 : θ ≤ (3 : Real) / 4
      · intro heq
        have ht0 : 0 < θ - (1 : Real) / 2 := Real.sub_pos.mpr (Real.not_le.mp hq2)
        have ht4 : θ - (1 : Real) / 2 ≤ (1 : Real) / 4 := by
          have h34 : (1 : Real) / 2 + (1 : Real) / 4 = (3 : Real) / 4 := by
            have hl : ((1 : Real) / 2 + (1 : Real) / 4) * 4 = ((3 : Real) / 4) * 4 := by
              rw [Real.right_distrib, Real.div_mul_cancel h4ne, Real.div_mul_cancel h4ne]
              have h42 : (4 : Real) = 2 * 2 := by
                show Real.ofRat 4 = Real.ofRat 2 * Real.ofRat 2
                rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
              have h3eq : (3 : Real) = 2 + 1 := by
                show Real.ofRat 3 = Real.ofRat 2 + Real.ofRat 1
                rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
              rw [h42, ← Real.mul_assoc, Real.div_mul_cancel h2ne, Real.one_mul, h3eq]
            have hr := congrArg (fun t => t * Real.inv 4) hl
            rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_one] at hr
            exact hr
          have := Real.add_le_add_right hq3 (-((1 : Real) / 2))
          rw [← h34, Real.add_comm ((1 : Real) / 2), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
          exact this
        have hhalf_exp : exp2piI ((1 : Real) / 2) = -1 := by
          have hhalf : (1 : Real) / 2 = (1 : Real) / 4 + (1 : Real) / 4 := by
            have hl : ((1 : Real) / 2) * 4 = ((1 : Real) / 4 + (1 : Real) / 4) * 4 := by
              rw [Real.right_distrib, Real.div_mul_cancel h4ne]
              have h42 : (4 : Real) = 2 * 2 := by
                show Real.ofRat 4 = Real.ofRat 2 * Real.ofRat 2
                rw [← Real.ofRat_mul]; exact congrArg Real.ofRat (by grind)
              have h21 : (2 : Real) = 1 + 1 := by
                show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
                rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
              rw [h42, ← Real.mul_assoc, Real.div_mul_cancel h2ne, Real.one_mul, h21]
            have hr := congrArg (fun t => t * Real.inv 4) hl
            rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_one] at hr
            exact hr
          rw [hhalf, exp2piI_add, exp2piI_quarter, Complex.I_sq]
        have hdecomp : exp2piI θ = -(exp2piI (θ - (1 : Real) / 2)) := by
          have h : exp2piI θ = exp2piI ((1 : Real) / 2) * exp2piI (θ - (1 : Real) / 2) := by
            rw [← exp2piI_add]; congr 1
            rw [Real.sub_eq_add_neg, Real.add_comm θ _, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
          rw [h, hhalf_exp, Complex.neg_mul, Complex.one_mul]
        have him : (exp2piI θ).im = -(exp2piI (θ - (1 : Real) / 2)).im := by rw [hdecomp]; rfl
        have hpos := hsin_q (θ - (1 : Real) / 2) ht0 ht4
        rw [heq] at him
        have hneg : (0 : Real) < -(exp2piI (θ - (1 : Real) / 2)).im := by
          rw [← him]; exfalso
          have h1' : (exp2piI (θ - (1 : Real) / 2)).im = 0 := by
            have := congrArg Neg.neg him
            change -(0 : Real) = -(-(exp2piI (θ - (1 : Real) / 2)).im) at this
            have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
            rw [h00, Real.neg_neg] at this; exact this.symm
          rw [h1'] at hpos; exact Real.lt_irrefl 0 hpos
        exact Real.lt_irrefl 0 (by rw [← him] at hneg; exact hneg)
      · -- `3/4 < θ < 1`, so `0 < 1 - θ < 1/4`, and `exp2piI θ = (exp2piI (1 - θ)).conj`
        intro heq
        have ht0 : 0 < 1 - θ := Real.sub_pos.mpr h1
        have ht4 : 1 - θ ≤ (1 : Real) / 4 := by
          have h1eq : (1 : Real) = (3 : Real) / 4 + (1 : Real) / 4 := by
            have hl : (1 : Real) * 4 = ((3 : Real) / 4 + (1 : Real) / 4) * 4 := by
              rw [Real.right_distrib, Real.div_mul_cancel h4ne, Real.div_mul_cancel h4ne, Real.one_mul]
              show Real.ofRat 4 = Real.ofRat 3 + Real.ofRat 1
              rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
            have hr := congrArg (fun t => t * Real.inv 4) hl
            rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_one] at hr
            exact hr
          have hlt := Real.not_le.mp hq3
          have := Real.add_le_add_left (Real.neg_le_neg (Real.le_of_lt hlt)) 1
          rw [h1eq] at this
          have hr : (3 : Real) / 4 + (1 : Real) / 4 + -((3 : Real) / 4) = (1 : Real) / 4 := by
            rw [Real.add_comm ((3 : Real) / 4), Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          rwa [hr, ← h1eq] at this
        have hconj : exp2piI θ = (exp2piI (1 - θ)).conj := by
          rw [exp2piI_conj]
          have h : -(1 - θ) = θ + (-1) := by
            rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
          rw [h, exp2piI_add, ← exp2piI_conj, exp2piI_one, Complex.conj_one, Complex.mul_one]
        have him : (exp2piI θ).im = -(exp2piI (1 - θ)).im := by rw [hconj]; rfl
        have hpos := hsin_q (1 - θ) ht0 ht4
        rw [heq] at him
        have h0' : (exp2piI (1 - θ)).im = 0 := by
          have := congrArg Neg.neg him
          change -(0 : Real) = -(-(exp2piI (1 - θ)).im) at this
          have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h00, Real.neg_neg] at this; exact this.symm
        rw [h0'] at hpos; exact Real.lt_irrefl 0 hpos

/-- **Discrete Roots-of-Unity Orthogonality**:
For `0 < N` and `j, k < N`,
`∑_{b=0}^{N-1} exp2piI(b/N)^j * (exp2piI(b/N).conj)^k = if j = k then N else 0`. -/
theorem exp2piI_orthogonality {N : Nat} (hN : 0 < N) {j k : Nat} (hj : j < N) (hk : k < N) :
    csum N (fun b => exp2piI (Real.ofNat b / Real.ofNat N) ^ j *
      (exp2piI (Real.ofNat b / Real.ofNat N)).conj ^ k) =
    if j = k then Complex.ofNat N else 0 := by
  have hNpos : (0 : Real) < Real.ofNat N := Real.ofNat_pos hN
  have hNne : Real.ofNat N ≠ 0 := fun h => by rw [h] at hNpos; exact Real.lt_irrefl 0 hNpos
  -- Rewrite each summand as `ζ^b` where `ζ = exp2piI ((j - k) / N)`
  have hconj_pow : ∀ (z : Complex) (m : Nat), z.conj ^ m = (z ^ m).conj := fun z m => by
    induction m with
    | zero => exact (Complex.conj_ofReal 1).symm
    | succ m ihm => rw [Complex.pow_succ, Complex.pow_succ, Complex.conj_mul, ihm]
  have hgeom : ∀ (ζ : Complex), ζ ≠ 1 → ζ ^ N = 1 → csum N (fun b => ζ ^ b) = 0 := by
    intro ζ hne hpowN
    have hmul : ∀ m : Nat, (1 - ζ) * csum m (fun b => ζ ^ b) = 1 - ζ ^ m := by
      intro m; induction m with
      | zero => change (1 - ζ) * 0 = 1 - 1; rw [Complex.mul_zero, Complex.sub_self]
      | succ m ihm =>
        change (1 - ζ) * (csum m (fun b => ζ ^ b) + ζ ^ m) = 1 - ζ ^ (m + 1)
        rw [Complex.left_distrib, ihm, Complex.sub_mul, Complex.one_mul]
        change (1 - ζ ^ m) + (ζ ^ m - ζ ^ (m + 1)) = 1 - ζ ^ (m + 1)
        apply Complex.ext
        · change (1 - (ζ ^ m).re) + ((ζ ^ m).re - (ζ ^ (m + 1)).re) = 1 - (ζ ^ (m + 1)).re
          simp only [Real.sub_eq_add_neg]
          calc (1 + -(ζ ^ m).re) + ((ζ ^ m).re + -(ζ ^ (m + 1)).re)
              = 1 + ((-(ζ ^ m).re + (ζ ^ m).re) + -(ζ ^ (m + 1)).re) := by
                rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(ζ ^ m).re)]
            _ = 1 + -(ζ ^ (m + 1)).re := by rw [Real.neg_add_cancel, Real.zero_add]
        · change (0 - (ζ ^ m).im) + ((ζ ^ m).im - (ζ ^ (m + 1)).im) = 0 - (ζ ^ (m + 1)).im
          simp only [Real.sub_eq_add_neg]
          calc (0 + -(ζ ^ m).im) + ((ζ ^ m).im + -(ζ ^ (m + 1)).im)
              = 0 + ((-(ζ ^ m).im + (ζ ^ m).im) + -(ζ ^ (m + 1)).im) := by
                rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(ζ ^ m).im)]
            _ = 0 + -(ζ ^ (m + 1)).im := by rw [Real.neg_add_cancel, Real.zero_add]
    have hmulN := hmul N
    rw [hpowN, Complex.sub_self] at hmulN
    have h1z_ne : 1 - ζ ≠ 0 := fun h => hne (by
      have h1 := congrArg (fun t => t + ζ) h
      rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-ζ) ζ,
          Complex.add_neg_cancel, Complex.add_zero, Complex.zero_add] at h1
      exact h1.symm)
    have h2 := congrArg (fun t => (1 - ζ).inv * t) hmulN
    rw [← Complex.mul_assoc, Complex.inv_mul_cancel h1z_ne, Complex.one_mul, Complex.mul_zero] at h2
    exact h2
  have hterm_eq : ∀ b : Nat,
      exp2piI (Real.ofNat b / Real.ofNat N) ^ j * (exp2piI (Real.ofNat b / Real.ofNat N)).conj ^ k =
      exp2piI ((Real.ofNat j - Real.ofNat k) / Real.ofNat N) ^ b := fun b => by
    rw [exp2piI_pow_nat, exp2piI_conj, exp2piI_pow_nat, ← exp2piI_add, exp2piI_pow_nat]
    congr 1
    rw [Real.mul_neg, ← Real.sub_eq_add_neg, ← Real.sub_mul]
    simp only [Real.div_eq_mul_inv]
    rw [← Real.mul_assoc (Real.ofNat j - Real.ofNat k) (Real.ofNat b),
        Real.mul_comm (Real.ofNat j - Real.ofNat k) (Real.ofNat b), Real.mul_assoc]
  have hfun : (fun b => exp2piI (Real.ofNat b / Real.ofNat N) ^ j * (exp2piI (Real.ofNat b / Real.ofNat N)).conj ^ k) =
      fun b => exp2piI ((Real.ofNat j - Real.ofNat k) / Real.ofNat N) ^ b := funext hterm_eq
  rw [hfun]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Real.sub_self]
    have h0 : (0 : Real) / Real.ofNat N = 0 := Real.zero_mul _
    rw [h0, exp2piI_zero]
    have h1p : ∀ b : Nat, (1 : Complex) ^ b = 1 := fun b => by
      induction b with | zero => rfl | succ b ihb => rw [Complex.pow_succ, ihb, Complex.mul_one]
    have hsum1 : ∀ m : Nat, csum m (fun _ => (1 : Complex)) = Complex.ofNat m := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => simp only [csum, ihm]; unfold Complex.ofNat; rw [Real.ofNat_add, Complex.ofReal_add]; rfl
    have : (fun b => (1 : Complex) ^ b) = fun _ => 1 := funext h1p
    rw [this]; exact hsum1 N
  · simp only [hjk, ↓reduceIte]
    apply hgeom
    · by_cases hlt : k < j
      · have hpos : 0 < (Real.ofNat j - Real.ofNat k) / Real.ofNat N := by
          have hsub : Real.ofNat j - Real.ofNat k = Real.ofNat (j - k) := by
            have h1 : Real.ofNat j = Real.ofNat (j - k) + Real.ofNat k := by
              rw [← Real.ofNat_add, Nat.sub_add_cancel (by omega)]
            rw [h1, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          rw [hsub]; exact Real.div_pos (Real.ofNat_pos (by omega)) hNpos
        have hlt1 : (Real.ofNat j - Real.ofNat k) / Real.ofNat N < 1 := by
          have hsub : Real.ofNat j - Real.ofNat k = Real.ofNat (j - k) := by
            have h1 : Real.ofNat j = Real.ofNat (j - k) + Real.ofNat k := by
              rw [← Real.ofNat_add, Nat.sub_add_cancel (by omega)]
            rw [h1, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          rw [hsub]
          have hle : Real.ofNat (j - k) < Real.ofNat N := by
            have h1 : Real.ofNat N = Real.ofNat (j - k) + Real.ofNat (N - (j - k)) := by
              rw [← Real.ofNat_add]; congr 1; omega
            rw [h1]
            have := Real.add_lt_add_left (Real.ofNat_pos (n := N - (j - k)) (by omega)) (Real.ofNat (j - k))
            rwa [Real.add_zero] at this
          have := Real.mul_lt_mul_of_pos_right hle (Real.inv_pos hNpos)
          rwa [Real.mul_inv_cancel hNne, ← Real.div_eq_mul_inv] at this
        exact exp2piI_ne_one hpos hlt1
      · have hlt' : j < k := by omega
        intro heq
        have hconj := congrArg Complex.conj heq
        rw [exp2piI_conj, Complex.conj_one] at hconj
        have hneg : -((Real.ofNat j - Real.ofNat k) / Real.ofNat N) = (Real.ofNat k - Real.ofNat j) / Real.ofNat N := by
          rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, ← Real.neg_mul]
          congr 1; rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
        rw [hneg] at hconj
        have hsub : Real.ofNat k - Real.ofNat j = Real.ofNat (k - j) := by
          have h1 : Real.ofNat k = Real.ofNat (k - j) + Real.ofNat j := by
            rw [← Real.ofNat_add, Nat.sub_add_cancel (by omega)]
          rw [h1, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
        rw [hsub] at hconj
        have hpos : 0 < Real.ofNat (k - j) / Real.ofNat N := Real.div_pos (Real.ofNat_pos (by omega)) hNpos
        have hlt1 : Real.ofNat (k - j) / Real.ofNat N < 1 := by
          have hle : Real.ofNat (k - j) < Real.ofNat N := by
            have h1 : Real.ofNat N = Real.ofNat (k - j) + Real.ofNat (N - (k - j)) := by
              rw [← Real.ofNat_add]; congr 1; omega
            rw [h1]
            have := Real.add_lt_add_left (Real.ofNat_pos (n := N - (k - j)) (by omega)) (Real.ofNat (k - j))
            rwa [Real.add_zero] at this
          have := Real.mul_lt_mul_of_pos_right hle (Real.inv_pos hNpos)
          rwa [Real.mul_inv_cancel hNne, ← Real.div_eq_mul_inv] at this
        exact exp2piI_ne_one hpos hlt1 hconj
    · -- `exp2piI ((j - k) / N) ^ N = exp2piI (j - k) = 1`
      rw [exp2piI_pow_nat, Real.mul_comm, Real.div_mul_cancel hNne]
      have hexp_nat : ∀ m : Nat, exp2piI (Real.ofNat m) = 1 := fun m => by
        have := exp2piI_pow_nat 1 m
        rw [Real.mul_one, exp2piI_one] at this
        have h1p : ∀ d : Nat, (1 : Complex) ^ d = 1 := fun d => by
          induction d with | zero => rfl | succ d ihd => rw [Complex.pow_succ, ihd, Complex.mul_one]
        rw [h1p m] at this; exact this.symm
      rw [Real.sub_eq_add_neg, exp2piI_add, ← exp2piI_conj, hexp_nat j, hexp_nat k, Complex.conj_one, Complex.mul_one]

/-! ### 2D Compactness of `cl(𝔻)` and Normalized Disk Area Integral `∫_𝔻 f dA` -/

open Classical in
/-- Single quadtree step selecting a quadrant satisfying `P`. -/
noncomputable def quadStep (P : Real → Real → Real → Real → Prop)
    (q : Real × Real × Real × Real) : Real × Real × Real × Real :=
  let x0 := q.1; let x1 := q.2.1; let y0 := q.2.2.1; let y1 := q.2.2.2
  let xm := (x0 + x1) / 2
  let ym := (y0 + y1) / 2
  if P x0 xm y0 ym then (x0, xm, y0, ym)
  else if P x0 xm ym y1 then (x0, xm, ym, y1)
  else if P xm x1 y0 ym then (xm, x1, y0, ym)
  else (xm, x1, ym, y1)

theorem quadStep_spec (P : Real → Real → Real → Real → Prop)
    (q : Real × Real × Real × Real)
    (hx : q.1 ≤ q.2.1) (hy : q.2.2.1 ≤ q.2.2.2)
    (hsplit : let xm := (q.1 + q.2.1) / 2; let ym := (q.2.2.1 + q.2.2.2) / 2
      P q.1 xm q.2.2.1 ym ∨ P q.1 xm ym q.2.2.2 ∨ P xm q.2.1 q.2.2.1 ym ∨ P xm q.2.1 ym q.2.2.2) :
    let q' := quadStep P q
    q.1 ≤ q'.1 ∧ q'.1 ≤ q'.2.1 ∧ q'.2.1 ≤ q.2.1 ∧
    q.2.2.1 ≤ q'.2.2.1 ∧ q'.2.2.1 ≤ q'.2.2.2 ∧ q'.2.2.2 ≤ q.2.2.2 ∧
    P q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 ∧
    q'.2.1 - q'.1 = (q.2.1 - q.1) / 2 ∧
    q'.2.2.2 - q'.2.2.1 = (q.2.2.2 - q.2.2.1) / 2 := by
  have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
  have hmid : ∀ a b : Real, a ≤ b →
      a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b ∧
      b - (a + b) / 2 = (b - a) / 2 ∧ (a + b) / 2 - a = (b - a) / 2 := by
    intro a b hab
    have h2eq : (2 : Real) = 1 + 1 := by
      show Real.ofRat 2 = Real.ofRat 1 + Real.ofRat 1
      rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
    have ha : (a + a) / 2 = a := by
      have : a + a = a * 2 := by rw [h2eq, Real.left_distrib, Real.mul_one]
      rw [this, Real.mul_div_cancel h2ne]
    have hb : (b + b) / 2 = b := by
      have : b + b = b * 2 := by rw [h2eq, Real.left_distrib, Real.mul_one]
      rw [this, Real.mul_div_cancel h2ne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := Real.mul_le_mul_of_nonneg_right (Real.add_le_add_left hab a) (Real.le_of_lt (Real.inv_pos h2pos))
      rw [← Real.div_eq_mul_inv, ← Real.div_eq_mul_inv, ha] at h1; exact h1
    · have h1 := Real.mul_le_mul_of_nonneg_right (Real.add_le_add_right hab b) (Real.le_of_lt (Real.inv_pos h2pos))
      rw [← Real.div_eq_mul_inv, ← Real.div_eq_mul_inv, hb] at h1; exact h1
    · have h1 : (b - (a + b) / 2) * 2 = b - a := by
        rw [Real.sub_mul, Real.div_mul_cancel h2ne, h2eq, Real.left_distrib, Real.mul_one,
            Real.sub_eq_add_neg, Real.neg_add, Real.add_comm (-a) (-b), Real.add_assoc b b,
            ← Real.add_assoc b (-b), Real.add_neg_cancel, Real.zero_add, ← Real.sub_eq_add_neg]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at h2; exact h2
    · have h1 : ((a + b) / 2 - a) * 2 = b - a := by
        rw [Real.sub_mul, Real.div_mul_cancel h2ne, h2eq, Real.left_distrib, Real.mul_one,
            Real.sub_eq_add_neg, Real.neg_add, Real.add_comm a b, Real.add_assoc b a,
            ← Real.add_assoc a (-a), Real.add_neg_cancel, Real.zero_add, ← Real.sub_eq_add_neg]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at h2; exact h2
  have hmx := hmid q.1 q.2.1 hx
  have hmy := hmid q.2.2.1 q.2.2.2 hy
  dsimp only [quadStep]
  split
  · rename_i c1
    exact ⟨Real.le_refl _, hmx.1, hmx.2.1, Real.le_refl _, hmy.1, hmy.2.1, c1, hmx.2.2.2, hmy.2.2.2⟩
  · rename_i c1; split
    · rename_i c2
      exact ⟨Real.le_refl _, hmx.1, hmx.2.1, hmy.1, hmy.2.1, Real.le_refl _, c2, hmx.2.2.2, hmy.2.2.1⟩
    · rename_i c2; split
      · rename_i c3
        exact ⟨hmx.1, hmx.2.1, Real.le_refl _, Real.le_refl _, hmy.1, hmy.2.1, c3, hmx.2.2.1, hmy.2.2.2⟩
      · rename_i c3
        have c4 : P ((q.1 + q.2.1) / 2) q.2.1 ((q.2.2.1 + q.2.2.2) / 2) q.2.2.2 := by
          rcases hsplit with h | h | h | h
          · exact absurd h c1
          · exact absurd h c2
          · exact absurd h c3
          · exact h
        exact ⟨hmx.1, hmx.2.1, Real.le_refl _, hmy.1, hmy.2.1, Real.le_refl _, c4, hmx.2.2.1, hmy.2.2.1⟩

noncomputable def quadSeq (P : Real → Real → Real → Real → Prop) : Nat → Real × Real × Real × Real
  | 0 => (-1, 1, -1, 1)
  | n + 1 => quadStep P (quadSeq P n)

theorem nested_intervals_cauchy (lo hi : Nat → Real)
    (hlh : ∀ n, lo n ≤ hi n)
    (hmo : ∀ m n, m ≤ n → lo m ≤ lo n ∧ hi n ≤ hi m)
    (hw : ∀ n, hi n - lo n = 2 / Real.ofNat (2 ^ n)) :
    Real.IsCauchy lo := by
  have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
  intro ε hε
  obtain ⟨N, hN⟩ := Real.pow_two_inv_tendsto_zero (ε / 2) (Real.half_pos hε)
  refine ⟨N, fun m n hm hn => ?_⟩
  have hlm : lo N ≤ lo m ∧ lo m ≤ hi N := ⟨(hmo N m hm).1, Real.le_trans (hlh m) (hmo N m hm).2⟩
  have hln : lo N ≤ lo n ∧ lo n ≤ hi N := ⟨(hmo N n hn).1, Real.le_trans (hlh n) (hmo N n hn).2⟩
  have hdiff_le : Real.abs (lo m - lo n) ≤ hi N - lo N := by
    rw [Real.abs_le]
    constructor
    · have h1 : lo n - hi N ≤ 0 := by
        have := Real.neg_le_neg (Real.sub_nonneg.mpr hln.2)
        have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [h00] at this
        have heq : -(hi N - lo n) = lo n - hi N := by
          rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
        rwa [heq] at this
      have h3 := Real.add_le_add hlm.1 h1; rw [Real.add_zero] at h3
      have heq1 : -(hi N - lo N) = lo N - hi N := by
        rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]
      rw [heq1]
      have h4 : lo N - hi N = lo N + (lo n - hi N) - lo n := by
        simp only [Real.sub_eq_add_neg]
        calc lo N + -hi N = lo N + ((lo n + -lo n) + -hi N) := by rw [Real.add_neg_cancel, Real.zero_add]
          _ = (lo N + (lo n + -hi N)) + -lo n := by
            rw [Real.add_assoc, Real.add_assoc, Real.add_assoc, Real.add_comm (-lo n) (-hi N)]
      rw [h4]; exact Real.add_le_add_right h3 (-lo n)
    · exact Real.add_le_add hlm.2 (Real.neg_le_neg hln.1)
  have hN' := hN N (Nat.le_refl N)
  rw [Real.sub_zero] at hN'
  have hpos_inv : (0 : Real) < (1 : Real) / Real.ofNat (2 ^ N) :=
    Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos (Nat.pow_pos (by decide)))
  rw [Real.abs_of_nonneg (Real.le_of_lt hpos_inv)] at hN'
  have hw_lt : hi N - lo N < ε := by
    rw [hw N]
    have h1 : (2 : Real) / Real.ofNat (2 ^ N) = 2 * ((1 : Real) / Real.ofNat (2 ^ N)) := by
      rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul]
    rw [h1]
    have s := Real.mul_lt_mul_of_pos_left hN' h2pos
    rwa [Real.mul_comm 2 (ε / 2), Real.div_mul_cancel h2ne] at s
  exact Real.lt_of_le_of_lt hdiff_le hw_lt

private theorem quadSeq_inv
    (P : Real → Real → Real → Real → Prop)
    (h0 : P (-1) 1 (-1) 1)
    (hsplit : ∀ x0 x1 y0 y1, P x0 x1 y0 y1 →
      let xm := (x0 + x1) / 2
      let ym := (y0 + y1) / 2
      P x0 xm y0 ym ∨ P x0 xm ym y1 ∨ P xm x1 y0 ym ∨ P xm x1 ym y1) :
    ∀ n : Nat,
      (-1 ≤ (quadSeq P n).1 ∧ (quadSeq P n).1 ≤ (quadSeq P n).2.1 ∧ (quadSeq P n).2.1 ≤ 1) ∧
      (-1 ≤ (quadSeq P n).2.2.1 ∧ (quadSeq P n).2.2.1 ≤ (quadSeq P n).2.2.2 ∧ (quadSeq P n).2.2.2 ≤ 1) ∧
      P (quadSeq P n).1 (quadSeq P n).2.1 (quadSeq P n).2.2.1 (quadSeq P n).2.2.2 ∧
      (quadSeq P n).2.1 - (quadSeq P n).1 = 2 / Real.ofNat (2 ^ n) ∧
      (quadSeq P n).2.2.2 - (quadSeq P n).2.2.1 = 2 / Real.ofNat (2 ^ n) := by
  have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
  have hdiv2 : ∀ n : Nat, (2 / Real.ofNat (2 ^ n)) / 2 = 2 / Real.ofNat (2 ^ (n + 1)) := fun n => by
    have hpow : Real.ofNat (2 ^ (n + 1)) = Real.ofNat (2 ^ n) * 2 := by rw [Nat.pow_succ, Real.ofNat_mul]; rfl
    have hne1 : Real.ofNat (2 ^ n) ≠ 0 := fun h => by
      have := Real.ofNat_pos (Nat.pow_pos (a := 2) (n := n) (by decide))
      rw [h] at this; exact Real.lt_irrefl 0 this
    have hne3 : Real.ofNat (2 ^ (n + 1)) ≠ 0 := fun h => by
      have := Real.ofNat_pos (Nat.pow_pos (a := 2) (n := n + 1) (by decide))
      rw [h] at this; exact Real.lt_irrefl 0 this
    have h1 : ((2 / Real.ofNat (2 ^ n)) / 2) * Real.ofNat (2 ^ (n + 1)) = 2 := by
      rw [hpow, Real.mul_comm (Real.ofNat (2 ^ n)) 2, ← Real.mul_assoc,
          Real.div_mul_cancel h2ne, Real.div_mul_cancel hne1]
    have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (2 ^ (n + 1)))) h1
    rw [Real.mul_assoc, Real.mul_inv_cancel hne3, Real.mul_one] at h2; exact h2
  intro n; induction n with
  | zero =>
    have h1m1 : (1 : Real) - (-1) = 2 := by
      rw [Real.sub_eq_add_neg, Real.neg_neg]
      show Real.ofRat 1 + Real.ofRat 1 = Real.ofRat 2
      rw [← Real.ofRat_add]; exact congrArg Real.ofRat (by grind)
    have hdiv1 : (2 : Real) / Real.ofNat (2 ^ 0) = 2 := by
      change (2 : Real) / (1 : Real) = 2
      rw [Real.div_eq_mul_inv]
      have h1inv : Real.inv 1 = 1 := by have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
      rw [h1inv, Real.mul_one]
    have hle11 : (-1 : Real) ≤ 1 := by
      have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have hm1 : (-1 : Real) < 0 := by
        have := Real.neg_lt_neg h1pos
        have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h00] at this
      exact Real.le_of_lt (Real.lt_trans hm1 h1pos)
    refine ⟨⟨Real.le_refl _, hle11, Real.le_refl _⟩, ⟨Real.le_refl _, hle11, Real.le_refl _⟩,
      h0, by change 1 - (-1) = _; rw [h1m1, hdiv1], by change 1 - (-1) = _; rw [h1m1, hdiv1]⟩
  | succ n ih =>
    obtain ⟨⟨hx0, hxh, hx1⟩, ⟨hy0, hyh, hy1⟩, hPn, hxw, hyw⟩ := ih
    have hs := quadStep_spec P (quadSeq P n) hxh hyh (hsplit _ _ _ _ hPn)
    exact ⟨⟨Real.le_trans hx0 hs.1, hs.2.1, Real.le_trans hs.2.2.1 hx1⟩,
      ⟨Real.le_trans hy0 hs.2.2.2.1, hs.2.2.2.2.1, Real.le_trans hs.2.2.2.2.2.1 hy1⟩,
      hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1.trans (by rw [hxw, hdiv2]),
      hs.2.2.2.2.2.2.2.2.trans (by rw [hyw, hdiv2])⟩

private theorem quadSeq_mono
    (P : Real → Real → Real → Real → Prop)
    (h0 : P (-1) 1 (-1) 1)
    (hsplit : ∀ x0 x1 y0 y1, P x0 x1 y0 y1 →
      let xm := (x0 + x1) / 2
      let ym := (y0 + y1) / 2
      P x0 xm y0 ym ∨ P x0 xm ym y1 ∨ P xm x1 y0 ym ∨ P xm x1 ym y1) :
    ∀ m n, m ≤ n →
      (quadSeq P m).1 ≤ (quadSeq P n).1 ∧ (quadSeq P n).2.1 ≤ (quadSeq P m).2.1 ∧
      (quadSeq P m).2.2.1 ≤ (quadSeq P n).2.2.1 ∧ (quadSeq P n).2.2.2 ≤ (quadSeq P m).2.2.2 := by
  have hinv := quadSeq_inv P h0 hsplit
  intro m n hmn; induction hmn with
  | refl => exact ⟨Real.le_refl _, Real.le_refl _, Real.le_refl _, Real.le_refl _⟩
  | step _ ih =>
    rename_i k _
    have hs := quadStep_spec P (quadSeq P k) (hinv k).1.2.1 (hinv k).2.1.2.1 (hsplit _ _ _ _ (hinv k).2.2.1)
    exact ⟨Real.le_trans ih.1 hs.1, Real.le_trans hs.2.2.1 ih.2.1,
      Real.le_trans ih.2.2.1 hs.2.2.2.1, Real.le_trans hs.2.2.2.2.2.1 ih.2.2.2⟩

/-- 2D quadtree compactness on `[-1, 1] × [-1, 1]`:
if `P` holds on `[-1, 1]²` and whenever `P` holds on a square it holds on at least one of its 4 quadrants,
then there is a point `z₀ ∈ [-1, 1]²` such that for every `δ > 0`, there is a square `Q` with `P Q`
contained in the `δ`-ball around `z₀`. -/
theorem square_quadtree_cluster
    (P : Real → Real → Real → Real → Prop)
    (h0 : P (-1) 1 (-1) 1)
    (hsplit : ∀ x0 x1 y0 y1, P x0 x1 y0 y1 →
      let xm := (x0 + x1) / 2
      let ym := (y0 + y1) / 2
      P x0 xm y0 ym ∨ P x0 xm ym y1 ∨ P xm x1 y0 ym ∨ P xm x1 ym y1) :
    ∃ z₀ : Complex, (-1 ≤ z₀.re ∧ z₀.re ≤ 1 ∧ -1 ≤ z₀.im ∧ z₀.im ≤ 1) ∧
      ∀ δ : Real, 0 < δ → ∃ x0 x1 y0 y1 : Real,
        P x0 x1 y0 y1 ∧
        (∀ z : Complex, x0 ≤ z.re → z.re ≤ x1 → y0 ≤ z.im → z.im ≤ y1 → (z - z₀).abs < δ) := by
  have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
  have hinv := quadSeq_inv P h0 hsplit
  have hmono := quadSeq_mono P h0 hsplit
  obtain ⟨cx, hcx⟩ := Real.cauchy_complete (nested_intervals_cauchy
    (fun n => (quadSeq P n).1) (fun n => (quadSeq P n).2.1)
    (fun n => (hinv n).1.2.1) (fun m n h => ⟨(hmono m n h).1, (hmono m n h).2.1⟩) (fun n => (hinv n).2.2.2.1))
  obtain ⟨cy, hcy⟩ := Real.cauchy_complete (nested_intervals_cauchy
    (fun n => (quadSeq P n).2.2.1) (fun n => (quadSeq P n).2.2.2)
    (fun n => (hinv n).2.1.2.1) (fun m n h => ⟨(hmono m n h).2.2.1, (hmono m n h).2.2.2⟩) (fun n => (hinv n).2.2.2.2))
  have hconst_t : ∀ r : Real, Real.Tendsto (fun _ => r) r := fun r ε hε =>
    ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩
  have hcx_ge : ∀ n, (quadSeq P n).1 ≤ cx := fun n =>
    Real.tendsto_le (hconst_t (quadSeq P n).1)
      (fun ε hε => by obtain ⟨N, hN⟩ := hcx ε hε; exact ⟨N, fun k hk => hN (n + k) (Nat.le_trans hk (Nat.le_add_left k n))⟩)
      (fun k => (hmono n (n + k) (Nat.le_add_right n k)).1)
  have hcx_le : ∀ n, cx ≤ (quadSeq P n).2.1 := fun n =>
    Real.tendsto_le
      (fun ε hε => by obtain ⟨N, hN⟩ := hcx ε hε; exact ⟨N, fun k hk => hN (n + k) (Nat.le_trans hk (Nat.le_add_left k n))⟩)
      (hconst_t (quadSeq P n).2.1)
      (fun k => Real.le_trans (hinv (n + k)).1.2.1 (hmono n (n + k) (Nat.le_add_right n k)).2.1)
  have hcy_ge : ∀ n, (quadSeq P n).2.2.1 ≤ cy := fun n =>
    Real.tendsto_le (hconst_t (quadSeq P n).2.2.1)
      (fun ε hε => by obtain ⟨N, hN⟩ := hcy ε hε; exact ⟨N, fun k hk => hN (n + k) (Nat.le_trans hk (Nat.le_add_left k n))⟩)
      (fun k => (hmono n (n + k) (Nat.le_add_right n k)).2.2.1)
  have hcy_le : ∀ n, cy ≤ (quadSeq P n).2.2.2 := fun n =>
    Real.tendsto_le
      (fun ε hε => by obtain ⟨N, hN⟩ := hcy ε hε; exact ⟨N, fun k hk => hN (n + k) (Nat.le_trans hk (Nat.le_add_left k n))⟩)
      (hconst_t (quadSeq P n).2.2.2)
      (fun k => Real.le_trans (hinv (n + k)).2.1.2.1 (hmono n (n + k) (Nat.le_add_right n k)).2.2.2)
  refine ⟨⟨cx, cy⟩, ⟨Real.le_trans (hinv 0).1.1 (hcx_ge 0), Real.le_trans (hcx_le 0) (hinv 0).1.2.2,
    Real.le_trans (hinv 0).2.1.1 (hcy_ge 0), Real.le_trans (hcy_le 0) (hinv 0).2.1.2.2⟩, ?_⟩
  intro δ hδ
  have h4pos : (0 : Real) < 4 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h4ne : (4 : Real) ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
  obtain ⟨N, hN⟩ := Real.pow_two_inv_tendsto_zero (δ / 4) (Real.div_pos hδ h4pos)
  refine ⟨(quadSeq P N).1, (quadSeq P N).2.1, (quadSeq P N).2.2.1, (quadSeq P N).2.2.2, (hinv N).2.2.1, fun z hzx0 hzx1 hzy0 hzy1 => ?_⟩
  have hpos_inv : (0 : Real) < (1 : Real) / Real.ofNat (2 ^ N) :=
    Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.ofNat_pos (Nat.pow_pos (by decide)))
  have hN' := hN N (Nat.le_refl N)
  rw [Real.sub_zero, Real.abs_of_nonneg (Real.le_of_lt hpos_inv)] at hN'
  have hwidth : 2 / Real.ofNat (2 ^ N) < δ / 2 := by
    have h1 : (2 : Real) / Real.ofNat (2 ^ N) = 2 * ((1 : Real) / Real.ofNat (2 ^ N)) := by
      rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul]
    rw [h1]
    have s := Real.mul_lt_mul_of_pos_left hN' h2pos
    have hsimp : 2 * (δ / 4) = δ / 2 := by
      have hl : (2 * (δ / 4)) * 2 = (δ / 2) * 2 := by
        rw [Real.div_mul_cancel h2ne, Real.mul_assoc, Real.mul_comm (δ / 4) 2, ← Real.mul_assoc]
        have h4eq : (2 : Real) * 2 = 4 := by
          change Real.ofNat 2 * Real.ofNat 2 = Real.ofNat 4
          rw [← Real.ofNat_mul]
        rw [h4eq, Real.mul_comm 4 _, Real.div_mul_cancel h4ne]
      have hr := congrArg (fun t => t * Real.inv 2) hl
      have hrl : (2 * (δ / 4) * 2) * Real.inv 2 = 2 * (δ / 4) := by
        rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one]
      have hrr : (δ / 2 * 2) * Real.inv 2 = δ / 2 := by
        rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one]
      rw [hrl, hrr] at hr
      exact hr
    rwa [hsimp] at s
  have hdx : Real.abs (z.re - cx) ≤ (quadSeq P N).2.1 - (quadSeq P N).1 := by
    rw [Real.abs_le]; constructor
    · have h1 := Real.add_le_add hzx0 (Real.neg_le_neg (hcx_le N))
      have heq : -((quadSeq P N).2.1 - (quadSeq P N).1) = (quadSeq P N).1 + -(quadSeq P N).2.1 := by
        rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
      rw [heq, Real.sub_eq_add_neg]; exact h1
    · rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add hzx1 (Real.neg_le_neg (hcx_ge N))
  have hdy : Real.abs (z.im - cy) ≤ (quadSeq P N).2.2.2 - (quadSeq P N).2.2.1 := by
    rw [Real.abs_le]; constructor
    · have h1 := Real.add_le_add hzy0 (Real.neg_le_neg (hcy_le N))
      have heq : -((quadSeq P N).2.2.2 - (quadSeq P N).2.2.1) = (quadSeq P N).2.2.1 + -(quadSeq P N).2.2.2 := by
        rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
      rw [heq, Real.sub_eq_add_neg]; exact h1
    · rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add hzy1 (Real.neg_le_neg (hcy_ge N))
  rw [(hinv N).2.2.2.1] at hdx
  rw [(hinv N).2.2.2.2] at hdy
  have hsum := Real.add_lt_add (Real.lt_of_le_of_lt hdx hwidth) (Real.lt_of_le_of_lt hdy hwidth)
  rw [Real.add_halves] at hsum
  have htri := Complex.abs_le_re_add_im (z - ⟨cx, cy⟩)
  have hre_eq : (z - ⟨cx, cy⟩).re = z.re - cx := rfl
  have him_eq : (z - ⟨cx, cy⟩).im = z.im - cy := rfl
  rw [hre_eq, him_eq] at htri
  exact Real.lt_of_le_of_lt htri hsum

theorem closedDisk_re_im_bounds {z : Complex} (hz : closedDisk z) :
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1 := by
  have habs := closedDisk_abs_le_one hz
  have hre := Real.abs_le.mp (Real.le_trans (Complex.abs_re_le z) habs)
  have him := Real.abs_le.mp (Real.le_trans (Complex.abs_im_le z) habs)
  exact ⟨hre.1, hre.2, him.1, him.2⟩

/-- Every continuous function on `cl(𝔻)` is bounded on `cl(𝔻)`. -/
theorem ContinuousOnClosedDisk.bounded {f : Complex → Complex} (hf : ContinuousOnClosedDisk f) :
    ∃ M : Real, 0 ≤ M ∧ ∀ z : Complex, closedDisk z → (f z).abs ≤ M := by
  apply Classical.byContradiction
  intro hunb
  let P : Real → Real → Real → Real → Prop := fun x0 x1 y0 y1 =>
    ∀ M : Real, ∃ z : Complex, closedDisk z ∧ x0 ≤ z.re ∧ z.re ≤ x1 ∧ y0 ≤ z.im ∧ z.im ≤ y1 ∧ M < (f z).abs
  have hP0 : P (-1) 1 (-1) 1 := fun M => by
    apply Classical.byContradiction; intro hnot
    apply hunb
    let B := Real.abs M
    have hB0 : 0 ≤ B := Real.abs_nonneg M
    have hMB : M ≤ B := Real.le_abs_self M
    refine ⟨B, hB0, fun z hz => ?_⟩
    have hrb := closedDisk_re_im_bounds hz
    have hle : (f z).abs ≤ M := Real.not_lt.mp (fun hlt => hnot ⟨z, hz, hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2, hlt⟩)
    exact Real.le_trans hle hMB
  have hPsplit : ∀ x0 x1 y0 y1, P x0 x1 y0 y1 →
      let xm := (x0 + x1) / 2; let ym := (y0 + y1) / 2
      P x0 xm y0 ym ∨ P x0 xm ym y1 ∨ P xm x1 y0 ym ∨ P xm x1 ym y1 := by
    intro x0 x1 y0 y1 hP xm ym
    apply Classical.byContradiction; intro hnot
    have hn1 : ∃ M1, ∀ z, closedDisk z → x0 ≤ z.re → z.re ≤ xm → y0 ≤ z.im → z.im ≤ ym → (f z).abs ≤ M1 := by
      apply Classical.byContradiction; intro h; apply hnot; left; intro M
      exact Classical.byContradiction (fun h2 => h ⟨M, fun z hz hx0 hx1 hy0 hy1 => Real.not_lt.mp (fun hlt => h2 ⟨z, hz, hx0, hx1, hy0, hy1, hlt⟩)⟩)
    have hn2 : ∃ M2, ∀ z, closedDisk z → x0 ≤ z.re → z.re ≤ xm → ym ≤ z.im → z.im ≤ y1 → (f z).abs ≤ M2 := by
      apply Classical.byContradiction; intro h; apply hnot; right; left; intro M
      exact Classical.byContradiction (fun h2 => h ⟨M, fun z hz hx0 hx1 hy0 hy1 => Real.not_lt.mp (fun hlt => h2 ⟨z, hz, hx0, hx1, hy0, hy1, hlt⟩)⟩)
    have hn3 : ∃ M3, ∀ z, closedDisk z → xm ≤ z.re → z.re ≤ x1 → y0 ≤ z.im → z.im ≤ ym → (f z).abs ≤ M3 := by
      apply Classical.byContradiction; intro h; apply hnot; right; right; left; intro M
      exact Classical.byContradiction (fun h2 => h ⟨M, fun z hz hx0 hx1 hy0 hy1 => Real.not_lt.mp (fun hlt => h2 ⟨z, hz, hx0, hx1, hy0, hy1, hlt⟩)⟩)
    have hn4 : ∃ M4, ∀ z, closedDisk z → xm ≤ z.re → z.re ≤ x1 → ym ≤ z.im → z.im ≤ y1 → (f z).abs ≤ M4 := by
      apply Classical.byContradiction; intro h; apply hnot; right; right; right; intro M
      exact Classical.byContradiction (fun h2 => h ⟨M, fun z hz hx0 hx1 hy0 hy1 => Real.not_lt.mp (fun hlt => h2 ⟨z, hz, hx0, hx1, hy0, hy1, hlt⟩)⟩)
    obtain ⟨M1, h1⟩ := hn1; obtain ⟨M2, h2⟩ := hn2; obtain ⟨M3, h3⟩ := hn3; obtain ⟨M4, h4⟩ := hn4
    let M := Real.abs M1 + Real.abs M2 + Real.abs M3 + Real.abs M4
    have hle1 : M1 ≤ M := by
      have s1 := Real.le_abs_self M1
      have s2 := Real.add_le_add_left (Real.abs_nonneg M2) (Real.abs M1); rw [Real.add_zero] at s2
      have s3 := Real.add_le_add_left (Real.abs_nonneg M3) (Real.abs M1 + Real.abs M2); rw [Real.add_zero] at s3
      have s4 := Real.add_le_add_left (Real.abs_nonneg M4) (Real.abs M1 + Real.abs M2 + Real.abs M3); rw [Real.add_zero] at s4
      exact Real.le_trans s1 (Real.le_trans s2 (Real.le_trans s3 s4))
    have hle2 : M2 ≤ M := by
      have s1 := Real.le_abs_self M2
      have s2 := Real.add_le_add_right (Real.abs_nonneg M1) (Real.abs M2); rw [Real.zero_add] at s2
      have s3 := Real.add_le_add_left (Real.abs_nonneg M3) (Real.abs M1 + Real.abs M2); rw [Real.add_zero] at s3
      have s4 := Real.add_le_add_left (Real.abs_nonneg M4) (Real.abs M1 + Real.abs M2 + Real.abs M3); rw [Real.add_zero] at s4
      exact Real.le_trans s1 (Real.le_trans s2 (Real.le_trans s3 s4))
    have hle3 : M3 ≤ M := by
      have s1 := Real.le_abs_self M3
      have s2 := Real.add_le_add_right (Real.add_le_add (Real.abs_nonneg M1) (Real.abs_nonneg M2)) (Real.abs M3)
      rw [Real.add_zero, Real.zero_add] at s2
      have s4 := Real.add_le_add_left (Real.abs_nonneg M4) (Real.abs M1 + Real.abs M2 + Real.abs M3); rw [Real.add_zero] at s4
      exact Real.le_trans s1 (Real.le_trans s2 s4)
    have hle4 : M4 ≤ M := by
      have s1 := Real.le_abs_self M4
      have s12 := Real.add_le_add (Real.abs_nonneg M1) (Real.abs_nonneg M2); rw [Real.add_zero] at s12
      have s123 := Real.add_le_add s12 (Real.abs_nonneg M3); rw [Real.add_zero] at s123
      have s4 := Real.add_le_add_right s123 (Real.abs M4); rw [Real.zero_add] at s4
      exact Real.le_trans s1 s4
    obtain ⟨z, hz, hx0, hx1, hy0, hy1, hgt⟩ := hP M
    rcases Real.le_total z.re xm with hrx | hrx <;> rcases Real.le_total z.im ym with hry | hry
    · exact Real.lt_irrefl M (Real.lt_of_lt_of_le hgt (Real.le_trans (h1 z hz hx0 hrx hy0 hry) hle1))
    · exact Real.lt_irrefl M (Real.lt_of_lt_of_le hgt (Real.le_trans (h2 z hz hx0 hrx hry hy1) hle2))
    · exact Real.lt_irrefl M (Real.lt_of_lt_of_le hgt (Real.le_trans (h3 z hz hrx hx1 hy0 hry) hle3))
    · exact Real.lt_irrefl M (Real.lt_of_lt_of_le hgt (Real.le_trans (h4 z hz hrx hx1 hry hy1) hle4))
  obtain ⟨z₀, _, hcluster⟩ := square_quadtree_cluster P hP0 hPsplit
  -- First show `z₀ ∈ cl(𝔻)` (since every `δ`-ball around `z₀` contains a point of `cl(𝔻)`)
  have hz₀_disk : closedDisk z₀ := by
    apply Classical.byContradiction; intro hnot
    have hgt1 : 1 < z₀.abs := by
      have hgt_ns : 1 < z₀.normSq := Real.not_le.mp hnot
      apply Classical.byContradiction; intro hle1
      have h1 := Real.not_lt.mp hle1
      have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have s1 := Real.mul_le_mul_of_nonneg_right h1 (Complex.abs_nonneg z₀)
      have s2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_of_lt h1pos)
      rw [Real.one_mul, Complex.abs_sq] at s1; rw [Real.one_mul, Real.mul_one] at s2
      exact Real.lt_irrefl 1 (Real.lt_of_lt_of_le hgt_ns (Real.le_trans s1 s2))
    obtain ⟨x0, x1, y0, y1, hPQ, hball⟩ := hcluster (z₀.abs - 1) (Real.sub_pos.mpr hgt1)
    obtain ⟨z, hz, hx0, hx1, hy0, hy1, _⟩ := hPQ 0
    have hlt := hball z hx0 hx1 hy0 hy1
    have htri := Complex.abs_add_le (z₀ - z) z
    have heq : (z₀ - z) + z = z₀ := by
      rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-z), Complex.add_neg_cancel, Complex.add_zero]
    rw [heq, Complex.abs_sub_comm] at htri
    have h1 := Real.add_lt_add_right hlt z.abs
    have h2 := Real.add_le_add_left (closedDisk_abs_le_one hz) (z₀.abs - 1)
    have h2' : (z₀.abs - 1) + 1 = z₀.abs := by
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
    rw [h2'] at h2
    exact Real.lt_irrefl z₀.abs (Real.lt_of_le_of_lt htri (Real.lt_of_lt_of_le h1 h2))
  -- Now contradict continuity of `f` at `z₀`
  obtain ⟨δ, hδ, hcont⟩ := hf z₀ hz₀_disk 1 (Real.ofRat_lt_ofRat.mpr (by decide))
  obtain ⟨x0, x1, y0, y1, hPQ, hball⟩ := hcluster δ hδ
  obtain ⟨z, hz, hx0, hx1, hy0, hy1, hgt⟩ := hPQ ((f z₀).abs + 1)
  have hlt := hcont z hz (hball z hx0 hx1 hy0 hy1)
  have htri := Complex.abs_add_le (f z - f z₀) (f z₀)
  have heq : (f z - f z₀) + f z₀ = f z := by
    rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-f z₀), Complex.add_neg_cancel, Complex.add_zero]
  rw [heq] at htri
  have h1 := Real.add_lt_add_right hlt (f z₀).abs
  rw [Real.add_comm 1 (f z₀).abs] at h1
  exact Real.lt_irrefl ((f z₀).abs + 1) (Real.lt_trans hgt (Real.lt_of_le_of_lt htri h1))

/-- Every continuous function on `cl(𝔻)` is uniformly continuous on `cl(𝔻)`. -/
theorem ContinuousOnClosedDisk.uniformContinuous {f : Complex → Complex} (hf : ContinuousOnClosedDisk f) :
    ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ z w : Complex, closedDisk z → closedDisk w →
      (z - w).abs < δ → (f z - f w).abs < ε := by
  intro ε hε
  apply Classical.byContradiction
  intro hnot
  let P : Real → Real → Real → Real → Prop := fun x0 x1 y0 y1 =>
    ∀ δ : Real, 0 < δ → ∃ z w : Complex, closedDisk z ∧ closedDisk w ∧
      x0 ≤ z.re ∧ z.re ≤ x1 ∧ y0 ≤ z.im ∧ z.im ≤ y1 ∧ (z - w).abs < δ ∧ ε ≤ (f z - f w).abs
  have hP0 : P (-1) 1 (-1) 1 := fun δ hδ => by
    apply Classical.byContradiction; intro h2
    apply hnot
    refine ⟨δ, hδ, fun z w hz hw hdist => ?_⟩
    have hrb := closedDisk_re_im_bounds hz
    exact Real.not_le.mp (fun hge => h2 ⟨z, w, hz, hw, hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2, hdist, hge⟩)
  have hPsplit : ∀ x0 x1 y0 y1, P x0 x1 y0 y1 →
      let xm := (x0 + x1) / 2; let ym := (y0 + y1) / 2
      P x0 xm y0 ym ∨ P x0 xm ym y1 ∨ P xm x1 y0 ym ∨ P xm x1 ym y1 := by
    intro x0 x1 y0 y1 hP xm ym
    apply Classical.byContradiction; intro h2
    have hn : ∀ a0 a1 b0 b1, ¬ P a0 a1 b0 b1 → ∃ δ, 0 < δ ∧ ∀ z w, closedDisk z → closedDisk w →
        a0 ≤ z.re → z.re ≤ a1 → b0 ≤ z.im → z.im ≤ b1 → (z - w).abs < δ → (f z - f w).abs < ε := by
      intro a0 a1 b0 b1 hnp
      apply Classical.byContradiction; intro h3; apply hnp; intro δ hδ
      exact Classical.byContradiction (fun h4 => h3 ⟨δ, hδ, fun z w hz hw ha0 ha1 hb0 hb1 hd =>
        Real.not_le.mp (fun hge => h4 ⟨z, w, hz, hw, ha0, ha1, hb0, hb1, hd, hge⟩)⟩)
    obtain ⟨δ1, hδ1, h1⟩ := hn x0 xm y0 ym (fun h => h2 (Or.inl h))
    obtain ⟨δ2, hδ2, h2'⟩ := hn x0 xm ym y1 (fun h => h2 (Or.inr (Or.inl h)))
    obtain ⟨δ3, hδ3, h3⟩ := hn xm x1 y0 ym (fun h => h2 (Or.inr (Or.inr (Or.inl h))))
    obtain ⟨δ4, hδ4, h4⟩ := hn xm x1 ym y1 (fun h => h2 (Or.inr (Or.inr (Or.inr h))))
    let δ := Real.min (Real.min δ1 δ2) (Real.min δ3 δ4)
    have hδ : 0 < δ := Real.min_pos (Real.min_pos hδ1 hδ2) (Real.min_pos hδ3 hδ4)
    obtain ⟨z, w, hz, hw, hx0, hx1, hy0, hy1, hdist, hge⟩ := hP δ hδ
    have hd1 : (z - w).abs < δ1 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_left _ _) (Real.min_le_left _ _))
    have hd2 : (z - w).abs < δ2 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_left _ _) (Real.min_le_right _ _))
    have hd3 : (z - w).abs < δ3 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))
    have hd4 : (z - w).abs < δ4 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))
    rcases Real.le_total z.re xm with hrx | hrx <;> rcases Real.le_total z.im ym with hry | hry
    · exact Real.lt_irrefl ε (Real.lt_of_le_of_lt hge (h1 z w hz hw hx0 hrx hy0 hry hd1))
    · exact Real.lt_irrefl ε (Real.lt_of_le_of_lt hge (h2' z w hz hw hx0 hrx hry hy1 hd2))
    · exact Real.lt_irrefl ε (Real.lt_of_le_of_lt hge (h3 z w hz hw hrx hx1 hy0 hry hd3))
    · exact Real.lt_irrefl ε (Real.lt_of_le_of_lt hge (h4 z w hz hw hrx hx1 hry hy1 hd4))
  obtain ⟨z₀, _, hcluster⟩ := square_quadtree_cluster P hP0 hPsplit
  have hz₀_disk : closedDisk z₀ := by
    apply Classical.byContradiction; intro hnot2
    have hgt1 : 1 < z₀.abs := by
      have hgt_ns : 1 < z₀.normSq := Real.not_le.mp hnot2
      apply Classical.byContradiction; intro hle1
      have h1 := Real.not_lt.mp hle1
      have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have s1 := Real.mul_le_mul_of_nonneg_right h1 (Complex.abs_nonneg z₀)
      have s2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_of_lt h1pos)
      rw [Real.one_mul, Complex.abs_sq] at s1; rw [Real.one_mul, Real.mul_one] at s2
      exact Real.lt_irrefl 1 (Real.lt_of_lt_of_le hgt_ns (Real.le_trans s1 s2))
    obtain ⟨x0, x1, y0, y1, hPQ, hball⟩ := hcluster (z₀.abs - 1) (Real.sub_pos.mpr hgt1)
    obtain ⟨z, _, hz, _, hx0, hx1, hy0, hy1, _, _⟩ := hPQ 1 (Real.ofRat_lt_ofRat.mpr (by decide))
    have hlt := hball z hx0 hx1 hy0 hy1
    have htri := Complex.abs_add_le (z₀ - z) z
    have heq : (z₀ - z) + z = z₀ := by
      rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.add_comm (-z), Complex.add_neg_cancel, Complex.add_zero]
    rw [heq, Complex.abs_sub_comm] at htri
    have h1 := Real.add_lt_add_right hlt z.abs
    have h2 := Real.add_le_add_left (closedDisk_abs_le_one hz) (z₀.abs - 1)
    have h2' : (z₀.abs - 1) + 1 = z₀.abs := by
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
    rw [h2'] at h2
    exact Real.lt_irrefl z₀.abs (Real.lt_of_le_of_lt htri (Real.lt_of_lt_of_le h1 h2))
  obtain ⟨δ, hδ, hcont⟩ := hf z₀ hz₀_disk (ε / 2) (Real.half_pos hε)
  obtain ⟨x0, x1, y0, y1, hPQ, hball⟩ := hcluster (δ / 2) (Real.half_pos hδ)
  obtain ⟨z, w, hz, hw, hx0, hx1, hy0, hy1, hdist, hge⟩ := hPQ (δ / 2) (Real.half_pos hδ)
  have hz_near : (z - z₀).abs < δ / 2 := hball z hx0 hx1 hy0 hy1
  have hw_near : (w - z₀).abs < δ := by
    have htri := Complex.abs_sub_le w z z₀
    rw [Complex.abs_sub_comm w z] at htri
    have hsum := Real.add_lt_add hdist hz_near
    rw [Real.add_halves] at hsum
    exact Real.lt_of_le_of_lt htri hsum
  have hz_near' : (z - z₀).abs < δ := by
    have hhalf_lt : δ / 2 < δ := by
      have h1 : (0 : Real) < δ / 2 := Real.half_pos hδ
      have := Real.add_lt_add_left h1 (δ / 2)
      rwa [Real.add_zero, Real.add_halves] at this
    exact Real.lt_trans hz_near hhalf_lt
  have efz := hcont z hz hz_near'
  have efw := hcont w hw hw_near
  have htri := Complex.abs_sub_le (f z) (f z₀) (f w)
  rw [Complex.abs_sub_comm (f z₀) (f w)] at htri
  have hsum := Real.add_lt_add efz efw
  rw [Real.add_halves] at hsum
  exact Real.lt_irrefl ε (Real.lt_of_le_of_lt hge (Real.lt_of_le_of_lt htri hsum))

/-- Area-preserving polar coordinate map `(t, θ) ↦ √t · exp(2π i θ)` from `[0, 1]²` onto `cl(𝔻)`. -/
noncomputable def polarMap (t θ : Real) : Complex :=
  Complex.ofReal (Real.sqrt t) * exp2piI θ

theorem polarMap_closedDisk {t θ : Real} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : closedDisk (polarMap t θ) := by
  unfold closedDisk polarMap
  rw [Complex.normSq_mul, exp2piI_normSq, Real.mul_one]
  unfold Complex.normSq Complex.ofReal
  rw [Real.mul_zero, Real.add_zero, Real.sqrt_sq ht0]
  exact ht1

/-- Uniform `N × N` polar Riemann sum for the normalized disk area integral `∫_𝔻 f dA`. -/
noncomputable def diskSum (f : Complex → Complex) (N : Nat) : Complex :=
  csum N (fun a => csum N (fun b => f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) /
  Complex.ofNat (N * N)

/-- `HasDiskIntegral f I` asserts that the normalized area integral `∫_𝔻 f(w) dA(w)` equals `I`. -/
def HasDiskIntegral (f : Complex → Complex) (I : Complex) : Prop :=
  Complex.Tendsto (diskSum f) I

open Classical in
/-- The normalized disk area integral `∫_𝔻 f(w) dA(w)`. -/
noncomputable def diskIntegral (f : Complex → Complex) : Complex :=
  if h : ∃ I : Complex, HasDiskIntegral f I then Classical.choose h else 0

theorem hasDiskIntegral_unique {f : Complex → Complex} {I₁ I₂ : Complex}
    (h1 : HasDiskIntegral f I₁) (h2 : HasDiskIntegral f I₂) : I₁ = I₂ :=
  Complex.tendsto_unique h1 h2

theorem diskIntegral_eq {f : Complex → Complex} {I : Complex} (h : HasDiskIntegral f I) :
    diskIntegral f = I := by
  unfold diskIntegral
  have hex : ∃ J : Complex, HasDiskIntegral f J := ⟨I, h⟩
  simp only [hex, ↓reduceDIte]
  exact hasDiskIntegral_unique (Classical.choose_spec hex) h

theorem Real.sqrt_diff_le {s t : Real} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.abs (Real.sqrt s - Real.sqrt t) ≤ Real.sqrt (Real.abs (s - t)) := by
  -- Prove `|√s - √t|² ≤ |s - t|` since `|√s - √t| ≤ √s + √t`
  have h1 : Real.abs (Real.sqrt s - Real.sqrt t) ≤ Real.sqrt s + Real.sqrt t := by
    rw [Real.abs_le]; constructor
    · rw [Real.neg_add]
      have s1 := Real.add_le_add_right (Real.neg_le_neg (Real.sqrt_nonneg s)) (-Real.sqrt t)
      have s2 : Real.sqrt s + (-Real.sqrt t) ≥ 0 + (-Real.sqrt t) := Real.add_le_add_right (Real.sqrt_nonneg s) _
      have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h00] at s1
      exact Real.le_trans s1 s2
    · have s1 := Real.add_le_add_left (Real.neg_le_neg (Real.sqrt_nonneg t)) (Real.sqrt s)
      have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h00, Real.add_zero] at s1
      have s2 := Real.add_le_add_left (Real.sqrt_nonneg t) (Real.sqrt s); rw [Real.add_zero] at s2
      exact Real.le_trans s1 s2
  have hsq : Real.abs (Real.sqrt s - Real.sqrt t) * Real.abs (Real.sqrt s - Real.sqrt t) ≤ Real.abs (s - t) := by
    have hmul := Real.mul_le_mul_of_nonneg_left h1 (Real.abs_nonneg (Real.sqrt s - Real.sqrt t))
    have hsum_nn : 0 ≤ Real.sqrt s + Real.sqrt t := by
      have := Real.add_le_add (Real.sqrt_nonneg s) (Real.sqrt_nonneg t); rwa [Real.add_zero] at this
    have heq : Real.abs (Real.sqrt s - Real.sqrt t) * (Real.sqrt s + Real.sqrt t) = Real.abs (s - t) := by
      rw [← Real.abs_of_nonneg hsum_nn, ← Real.abs_mul]
      congr 1
      rw [Real.sub_mul, Real.left_distrib, Real.left_distrib, Real.sqrt_sq hs, Real.sqrt_sq ht,
          Real.mul_comm (Real.sqrt t) (Real.sqrt s)]
      simp only [Real.sub_eq_add_neg, Real.neg_add]
      calc (s + Real.sqrt s * Real.sqrt t) + (-(Real.sqrt s * Real.sqrt t) + -t)
          = s + ((Real.sqrt s * Real.sqrt t + -(Real.sqrt s * Real.sqrt t)) + -t) := by
            rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (Real.sqrt s * Real.sqrt t)]
        _ = s + -t := by rw [Real.add_neg_cancel, Real.zero_add]
    rwa [heq] at hmul
  have h2 := Real.sqrt_le_sqrt hsq (Real.sq_nonneg _)
  rwa [Real.sqrt_eq_of_sq (Real.abs_nonneg _) rfl] at h2

/-- Every `f ∈ C(cl(𝔻))` is disk-integrable (`HasDiskIntegral f (diskIntegral f)`). -/
theorem hasDiskIntegral_of_continuous {f : Complex → Complex} (hf : ContinuousOnClosedDisk f) :
    HasDiskIntegral f (diskIntegral f) := by
  suffices h : ∃ I : Complex, HasDiskIntegral f I by
    obtain ⟨I, hI⟩ := h
    rw [diskIntegral_eq hI]; exact hI
  apply Complex.cauchy_complete
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := hf.uniformContinuous (ε / 2) (Real.half_pos hε)
  -- Choose `N₀ ≥ 1` such that `√(1 / N₀) + 2 * tau / N₀ < δ` and `tau / N₀ ≤ 1`
  have hδ2 : 0 < δ / 2 := Real.half_pos hδ
  have htau_pos : 0 < tau := Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide)) piHalf_pos
  have h1_pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  obtain ⟨N1, hN1pos, hN1⟩ := Real.exists_nat_inv_lt (Real.mul_pos hδ2 hδ2)
  obtain ⟨N2, hN2pos, hN2⟩ := Real.exists_nat_inv_lt (ε := Real.min (Real.inv tau) ((δ / 2) / (2 * tau)))
    (Real.min_pos (Real.inv_pos htau_pos) (Real.div_pos hδ2 (Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide)) htau_pos)))
  let N₀ := max N1 N2
  have hN₀_pos : 0 < N₀ := Nat.lt_of_lt_of_le hN1pos (Nat.le_max_left _ _)
  -- Common refinement estimate: for `N₀ ≤ M` and `1 ≤ N`, `|diskSum f (M * N) - diskSum f M| < ε / 2`
  have hrefine : ∀ M N : Nat, N₀ ≤ M → 0 < N → (diskSum f (M * N) - diskSum f M).abs < ε / 2 := by
    intro M N hM hNpos
    have hMpos : 0 < M := Nat.lt_of_lt_of_le hN₀_pos hM
    -- Rewrite `diskSum f (M * N) - diskSum f M` as a 4-fold sum of `M^2 * N^2` differences
    have hblock : ∀ (A B : Nat) (g : Nat → Complex),
        csum (A * B) g = csum A (fun i => csum B (fun j => g (i * B + j))) := by
      intro A B g; induction A with
      | zero => simp [csum]
      | succ A ihA =>
        have hmul : (A + 1) * B = A * B + B := Nat.succ_mul A B
        rw [hmul]; simp only [csum, ← ihA]
        -- `csum (P + B) g = csum P g + csum B (fun j => g (P + j))`
        have hadd : ∀ P Q : Nat, csum (P + Q) g = csum P g + csum Q (fun j => g (P + j)) := by
          intro P Q; induction Q with
          | zero => simp [csum, Complex.add_zero]
          | succ Q ihQ =>
            have : P + (Q + 1) = (P + Q) + 1 := by omega
            rw [this]; simp only [csum, ihQ, Complex.add_assoc]
        exact hadd (A * B) B
    have hconst_sum : ∀ (K : Nat) (c : Complex), csum K (fun _ => c) = Complex.ofNat K * c := by
      intro K c; induction K with
      | zero => simp [csum]; exact (Complex.zero_mul c).symm
      | succ K ihK =>
        simp only [csum, ihK]; unfold Complex.ofNat; rw [Real.ofNat_add, Complex.ofReal_add, Complex.right_distrib]
        change Complex.ofReal (Real.ofNat K) * c + c = Complex.ofReal (Real.ofNat K) * c + 1 * c
        rw [Complex.one_mul]
    have hMN_ne : Complex.ofNat ((M * N) * (M * N)) ≠ 0 := fun h => by
      have hpos := Real.ofNat_pos (Nat.mul_pos (Nat.mul_pos hMpos hNpos) (Nat.mul_pos hMpos hNpos))
      have hre : Real.ofNat ((M * N) * (M * N)) = 0 := congrArg Complex.re h
      rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
    have hM2_ne : Complex.ofNat (M * M) ≠ 0 := fun h => by
      have hpos := Real.ofNat_pos (Nat.mul_pos hMpos hMpos)
      have hre : Real.ofNat (M * M) = 0 := congrArg Complex.re h
      rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
    have hN2_ne : Complex.ofNat (N * N) ≠ 0 := fun h => by
      have hpos := Real.ofNat_pos (Nat.mul_pos hNpos hNpos)
      have hre : Real.ofNat (N * N) = 0 := congrArg Complex.re h
      rw [hre] at hpos; exact Real.lt_irrefl 0 hpos
    -- Express `diskSum f M` with denominator `(M * N) * (M * N)`
    have hM_expand : diskSum f M =
        csum M (fun a => csum N (fun u => csum M (fun b => csum N (fun v =>
          f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))))) /
        Complex.ofNat ((M * N) * (M * N)) := by
      unfold diskSum
      have hinner : csum M (fun a => csum N (fun u => csum M (fun b => csum N (fun v =>
            f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))))) =
          Complex.ofNat (N * N) * csum M (fun a => csum M (fun b =>
            f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))) := by
        have hN_sq : Complex.ofNat (N * N) = Complex.ofNat N * Complex.ofNat N := by
          unfold Complex.ofNat; rw [Real.ofNat_mul, Complex.ofReal_mul]
        rw [hN_sq, csum_mul_left]
        congr 1; funext a
        rw [hconst_sum N, Complex.mul_assoc]
        congr 1
        rw [csum_mul_left]
        congr 1; funext b
        exact hconst_sum N _
      rw [hinner]
      have hden : Complex.ofNat ((M * N) * (M * N)) = Complex.ofNat (N * N) * Complex.ofNat (M * M) := by
        unfold Complex.ofNat; rw [← Complex.ofReal_mul, ← Real.ofNat_mul]
        congr 1; congr 1
        calc (M * N) * (M * N) = (M * M) * (N * N) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc N M N, Nat.mul_comm N M, Nat.mul_assoc M N N, ← Nat.mul_assoc]
          _ = (N * N) * (M * M) := Nat.mul_comm _ _
      rw [hden]
      change _ * (Complex.ofNat (M * M)).inv =
        (Complex.ofNat (N * N) * _) * (Complex.ofNat (N * N) * Complex.ofNat (M * M)).inv
      rw [Complex.inv_mul_inv hN2_ne hM2_ne, ← Complex.mul_assoc (Complex.ofNat (N * N) * _),
          Complex.mul_assoc (Complex.ofNat (N * N)),
          Complex.mul_comm _ (Complex.ofNat (N * N)).inv,
          ← Complex.mul_assoc (Complex.ofNat (N * N)) (Complex.ofNat (N * N)).inv,
          Complex.mul_inv_cancel hN2_ne, Complex.one_mul]
    have hMN_expand : diskSum f (M * N) =
        csum M (fun a => csum N (fun u => csum M (fun b => csum N (fun v =>
          f (polarMap (Real.ofNat (a * N + u) / Real.ofNat (M * N)) (Real.ofNat (b * N + v) / Real.ofNat (M * N))))))) /
        Complex.ofNat ((M * N) * (M * N)) := by
      unfold diskSum; congr 1
      rw [hblock M N]
      congr 1; funext a; congr 1; funext u
      exact hblock M N _
    have hsub_sum : ∀ (K : Nat) (g h : Nat → Complex), csum K g - csum K h = csum K (fun i => g i - h i) := by
      intro K g h; induction K with
      | zero => simp [csum, Complex.sub_self]
      | succ K ihK =>
        simp only [csum, ← ihK]
        apply Complex.ext
        · change ((csum K g).re + (g K).re) - ((csum K h).re + (h K).re) = ((csum K g).re - (csum K h).re) + ((g K).re - (h K).re)
          simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
        · change ((csum K g).im + (g K).im) - ((csum K h).im + (h K).im) = ((csum K g).im - (csum K h).im) + ((g K).im - (h K).im)
          simp only [Real.sub_eq_add_neg, Real.neg_add]; exact Real.add_add_add_comm _ _ _ _
    rw [hMN_expand, hM_expand]
    change (_ * (Complex.ofNat ((M * N) * (M * N))).inv - _ * (Complex.ofNat ((M * N) * (M * N))).inv).abs < ε / 2
    rw [← Complex.sub_mul, hsub_sum]
    have h4sub : csum M (fun a =>
          csum N (fun u => csum M (fun b => csum N (fun v =>
            f (polarMap (Real.ofNat (a * N + u) / Real.ofNat (M * N)) (Real.ofNat (b * N + v) / Real.ofNat (M * N)))))) -
          csum N (fun u => csum M (fun b => csum N (fun v =>
            f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))))) =
        csum M (fun a => csum N (fun u => csum M (fun b => csum N (fun v =>
          f (polarMap (Real.ofNat (a * N + u) / Real.ofNat (M * N)) (Real.ofNat (b * N + v) / Real.ofNat (M * N))) -
          f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))))) := by
      congr 1; funext a; rw [hsub_sum]; congr 1; funext u; rw [hsub_sum]; congr 1; funext b; rw [hsub_sum]
    rw [h4sub]
    -- Each difference term has modulus `< ε / 2`!
    have hterm_lt : ∀ a u b v : Nat, a < M → u < N → b < M → v < N →
        (f (polarMap (Real.ofNat (a * N + u) / Real.ofNat (M * N)) (Real.ofNat (b * N + v) / Real.ofNat (M * N))) -
         f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M))).abs < ε / 2 := by
      intro a u b v ha hu hb hv
      have hMposR : (0 : Real) < Real.ofNat M := Real.ofNat_pos hMpos
      have hMNposR : (0 : Real) < Real.ofNat (M * N) := Real.ofNat_pos (Nat.mul_pos hMpos hNpos)
      have hMneR : Real.ofNat M ≠ 0 := fun h => by rw [h] at hMposR; exact Real.lt_irrefl 0 hMposR
      have hNposR : (0 : Real) < Real.ofNat N := Real.ofNat_pos hNpos
      have hNneR : Real.ofNat N ≠ 0 := fun h => by rw [h] at hNposR; exact Real.lt_irrefl 0 hNposR
      have hMNneR : Real.ofNat (M * N) ≠ 0 := fun h => by rw [h] at hMNposR; exact Real.lt_irrefl 0 hMNposR
      have hfrac_le1 : ∀ p q : Nat, p < q → 0 ≤ Real.ofNat p / Real.ofNat q ∧ Real.ofNat p / Real.ofNat q ≤ 1 := by
        intro p q hpq
        have hqpos : (0 : Real) < Real.ofNat q := Real.ofNat_pos (by omega)
        have hqne : Real.ofNat q ≠ 0 := fun h => by rw [h] at hqpos; exact Real.lt_irrefl 0 hqpos
        refine ⟨Real.mul_nonneg (Real.ofNat_nonneg p) (Real.le_of_lt (Real.inv_pos hqpos)), ?_⟩
        have hle := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (Nat.le_of_lt hpq)) (Real.le_of_lt (Real.inv_pos hqpos))
        rwa [Real.mul_inv_cancel hqne, ← Real.div_eq_mul_inv] at hle
      have hau_lt : a * N + u < M * N := by
        have h1 : (a + 1) * N ≤ M * N := Nat.mul_le_mul_right N ha
        rw [Nat.succ_mul] at h1; omega
      have hbv_lt : b * N + v < M * N := by
        have h1 : (b + 1) * N ≤ M * N := Nat.mul_le_mul_right N hb
        rw [Nat.succ_mul] at h1; omega
      have hz1 := polarMap_closedDisk (θ := Real.ofNat (b * N + v) / Real.ofNat (M * N))
        (hfrac_le1 (a * N + u) (M * N) hau_lt).1 (hfrac_le1 (a * N + u) (M * N) hau_lt).2
      have hz2 := polarMap_closedDisk (θ := Real.ofNat b / Real.ofNat M)
        (hfrac_le1 a M ha).1 (hfrac_le1 a M ha).2
      apply huc _ _ hz1 hz2
      -- Bound `|polarMap t1 θ1 - polarMap t2 θ2| ≤ |√t1 - √t2| + |exp2piI θ1 - exp2piI θ2|`
      let t1 := Real.ofNat (a * N + u) / Real.ofNat (M * N)
      let t2 := Real.ofNat a / Real.ofNat M
      let θ1 := Real.ofNat (b * N + v) / Real.ofNat (M * N)
      let θ2 := Real.ofNat b / Real.ofNat M
      have hdecomp : polarMap t1 θ1 - polarMap t2 θ2 =
          Complex.ofReal (Real.sqrt t1 - Real.sqrt t2) * exp2piI θ1 +
          Complex.ofReal (Real.sqrt t2) * (exp2piI θ1 - exp2piI θ2) := by
        unfold polarMap
        rw [Complex.ofReal_sub, Complex.sub_mul, Complex.mul_sub]
        apply Complex.ext
        · change (Complex.ofReal (Real.sqrt t1) * exp2piI θ1).re - (Complex.ofReal (Real.sqrt t2) * exp2piI θ2).re =
            ((Complex.ofReal (Real.sqrt t1) * exp2piI θ1).re - (Complex.ofReal (Real.sqrt t2) * exp2piI θ1).re) +
            ((Complex.ofReal (Real.sqrt t2) * exp2piI θ1).re - (Complex.ofReal (Real.sqrt t2) * exp2piI θ2).re)
          simp only [Real.sub_eq_add_neg]
          calc _ = (Complex.ofReal (Real.sqrt t1) * exp2piI θ1).re +
                ((-(Complex.ofReal (Real.sqrt t2) * exp2piI θ1).re + (Complex.ofReal (Real.sqrt t2) * exp2piI θ1).re) +
                -(Complex.ofReal (Real.sqrt t2) * exp2piI θ2).re) := by rw [Real.neg_add_cancel, Real.zero_add]
            _ = _ := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(Complex.ofReal (Real.sqrt t2) * exp2piI θ1).re)]
        · change (Complex.ofReal (Real.sqrt t1) * exp2piI θ1).im - (Complex.ofReal (Real.sqrt t2) * exp2piI θ2).im =
            ((Complex.ofReal (Real.sqrt t1) * exp2piI θ1).im - (Complex.ofReal (Real.sqrt t2) * exp2piI θ1).im) +
            ((Complex.ofReal (Real.sqrt t2) * exp2piI θ1).im - (Complex.ofReal (Real.sqrt t2) * exp2piI θ2).im)
          simp only [Real.sub_eq_add_neg]
          calc _ = (Complex.ofReal (Real.sqrt t1) * exp2piI θ1).im +
                ((-(Complex.ofReal (Real.sqrt t2) * exp2piI θ1).im + (Complex.ofReal (Real.sqrt t2) * exp2piI θ1).im) +
                -(Complex.ofReal (Real.sqrt t2) * exp2piI θ2).im) := by rw [Real.neg_add_cancel, Real.zero_add]
            _ = _ := by rw [Real.add_assoc, Real.add_assoc, ← Real.add_assoc (-(Complex.ofReal (Real.sqrt t2) * exp2piI θ1).im)]
      have hdiff_frac : ∀ p q : Nat, q < N →
          Real.abs (Real.ofNat (p * N + q) / Real.ofNat (M * N) - Real.ofNat p / Real.ofNat M) < (1 : Real) / Real.ofNat M := by
        intro p q hq
        have heq : Real.ofNat (p * N + q) / Real.ofNat (M * N) - Real.ofNat p / Real.ofNat M =
            Real.ofNat q / Real.ofNat (M * N) := by
          have h1 : (Real.ofNat (p * N + q) / Real.ofNat (M * N) - Real.ofNat p / Real.ofNat M) * Real.ofNat (M * N) =
              Real.ofNat q := by
            rw [Real.sub_mul, Real.div_mul_cancel hMNneR, Real.ofNat_mul M N, ← Real.mul_assoc,
                Real.div_mul_cancel hMneR, Real.ofNat_add, Real.ofNat_mul, Real.add_comm (Real.ofNat p * Real.ofNat N),
                Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (M * N))) h1
          rw [Real.mul_assoc, Real.mul_inv_cancel hMNneR, Real.mul_one] at h2
          exact h2
        rw [heq]
        have hnn : 0 ≤ Real.ofNat q / Real.ofNat (M * N) :=
          Real.mul_nonneg (Real.ofNat_nonneg q) (Real.le_of_lt (Real.inv_pos hMNposR))
        rw [Real.abs_of_nonneg hnn]
        have hqlt : Real.ofNat q < Real.ofNat N := by
          have h1 : Real.ofNat N = Real.ofNat q + Real.ofNat (N - q) := by
            rw [← Real.ofNat_add]; congr 1; omega
          rw [h1]
          have := Real.add_lt_add_left (Real.ofNat_pos (n := N - q) (by omega)) (Real.ofNat q)
          rwa [Real.add_zero] at this
        have hlt := Real.mul_lt_mul_of_pos_right hqlt (Real.inv_pos hMNposR)
        rw [← Real.div_eq_mul_inv] at hlt
        have hrhs : Real.ofNat N * Real.inv (Real.ofNat (M * N)) = (1 : Real) / Real.ofNat M := by
          have h1 : (Real.ofNat N * Real.inv (Real.ofNat (M * N))) * Real.ofNat (M * N) =
              ((1 : Real) / Real.ofNat M) * Real.ofNat (M * N) := by
            rw [Real.mul_assoc, Real.inv_mul_cancel hMNneR, Real.mul_one, Real.ofNat_mul,
                ← Real.mul_assoc, Real.div_mul_cancel hMneR, Real.one_mul]
          have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (M * N))) h1
          have hl' : (Real.ofNat N * Real.inv (Real.ofNat (M * N)) * Real.ofNat (M * N)) * Real.inv (Real.ofNat (M * N)) =
              Real.ofNat N * Real.inv (Real.ofNat (M * N)) := by
            rw [Real.mul_assoc _ (Real.ofNat (M * N)), Real.mul_inv_cancel hMNneR, Real.mul_one]
          have hr' : ((1 : Real) / Real.ofNat M * Real.ofNat (M * N)) * Real.inv (Real.ofNat (M * N)) =
              (1 : Real) / Real.ofNat M := by
            rw [Real.mul_assoc, Real.mul_inv_cancel hMNneR, Real.mul_one]
          rw [hl', hr'] at h2; exact h2
        rwa [hrhs] at hlt
      have hinv_mono : ∀ K : Nat, 0 < K → K ≤ M → (1 : Real) / Real.ofNat M ≤ (1 : Real) / Real.ofNat K := by
        intro K hKpos hKM
        have hKposR : (0 : Real) < Real.ofNat K := Real.ofNat_pos hKpos
        have hKneR : Real.ofNat K ≠ 0 := fun h => by rw [h] at hKposR; exact Real.lt_irrefl 0 hKposR
        rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.one_mul, Real.one_mul]
        have s1 := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat hKM) (Real.le_of_lt (Real.inv_pos hMposR))
        rw [Real.mul_inv_cancel hMneR] at s1
        have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hKposR))
        rw [← Real.mul_assoc, Real.inv_mul_cancel hKneR, Real.one_mul, Real.mul_one] at s2
        exact s2
      -- Part 1: `|√t1 - √t2| < δ / 2`
      have hpart1 : (Complex.ofReal (Real.sqrt t1 - Real.sqrt t2) * exp2piI θ1).abs < δ / 2 := by
        rw [Complex.abs_mul, Complex.abs_ofReal]
        have hexp1 : (exp2piI θ1).abs = 1 := by
          unfold Complex.abs; rw [exp2piI_normSq]
          exact Real.sqrt_eq_of_sq (Real.le_of_lt h1_pos) (Real.mul_one 1)
        rw [hexp1, Real.mul_one]
        have h1 := Real.sqrt_diff_le (hfrac_le1 (a * N + u) (M * N) hau_lt).1 (hfrac_le1 a M ha).1
        have h2 : Real.abs (t1 - t2) < (δ / 2) * (δ / 2) :=
          Real.lt_trans (hdiff_frac a u hu) (Real.lt_of_le_of_lt (hinv_mono N1 hN1pos (Nat.le_trans (Nat.le_max_left _ _) hM)) hN1)
        have h3 : Real.sqrt (Real.abs (t1 - t2)) < δ / 2 := by
          apply Classical.byContradiction; intro hge
          have hle := Real.not_lt.mp hge
          have s1 := Real.mul_le_mul_of_nonneg_right hle (Real.le_of_lt hδ2)
          have s2 := Real.mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (Real.abs (t1 - t2)))
          have s3 := Real.le_trans s1 s2
          rw [Real.sqrt_sq (Real.abs_nonneg _)] at s3
          exact Real.lt_irrefl _ (Real.lt_of_lt_of_le h2 s3)
        exact Real.lt_of_le_of_lt h1 h3
      -- Part 2: `|√t2 * (exp2piI θ1 - exp2piI θ2)| < δ / 2`
      have hpart2 : (Complex.ofReal (Real.sqrt t2) * (exp2piI θ1 - exp2piI θ2)).abs < δ / 2 := by
        rw [Complex.abs_mul, Complex.abs_ofReal, Real.abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq_le1 : Real.sqrt t2 ≤ 1 := by
          have h := Real.sqrt_le_sqrt (hfrac_le1 a M ha).2 (hfrac_le1 a M ha).1
          rwa [Real.sqrt_eq_of_sq (Real.le_of_lt h1_pos) (Real.mul_one 1)] at h
        have hθ_lt : Real.abs (θ1 - θ2) < Real.min (Real.inv tau) ((δ / 2) / (2 * tau)) :=
          Real.lt_trans (hdiff_frac b v hv) (Real.lt_of_le_of_lt (hinv_mono N2 hN2pos (Nat.le_trans (Nat.le_max_right _ _) hM)) hN2)
        have htau_diff : Real.abs (tau * θ1 - tau * θ2) = tau * Real.abs (θ1 - θ2) := by
          rw [← Real.mul_sub, Real.abs_mul, Real.abs_of_nonneg (Real.le_of_lt htau_pos)]
        have hle1 : Real.abs (tau * θ1 - tau * θ2) ≤ 1 := by
          rw [htau_diff]
          have s := Real.mul_lt_mul_of_pos_left (Real.lt_of_lt_of_le hθ_lt (Real.min_le_left _ _)) htau_pos
          have htaune : tau ≠ 0 := fun h => by rw [h] at htau_pos; exact Real.lt_irrefl 0 htau_pos
          rw [Real.mul_inv_cancel htaune] at s; exact Real.le_of_lt s
        have hlip := Complex.exp_imag_lipschitz hle1
        have hlt_δ2 : 2 * Real.abs (tau * θ1 - tau * θ2) < δ / 2 := by
          rw [htau_diff, ← Real.mul_assoc]
          have h2tau_pos : 0 < 2 * tau := Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide)) htau_pos
          have h2tau_ne : 2 * tau ≠ 0 := fun h => by rw [h] at h2tau_pos; exact Real.lt_irrefl 0 h2tau_pos
          have s := Real.mul_lt_mul_of_pos_left (Real.lt_of_lt_of_le hθ_lt (Real.min_le_right _ _)) h2tau_pos
          rwa [Real.mul_comm (2 * tau) (δ / 2 / (2 * tau)), Real.div_mul_cancel h2tau_ne] at s
        have h1 := Real.mul_le_mul_of_nonneg_right hsq_le1 (Complex.abs_nonneg (exp2piI θ1 - exp2piI θ2))
        rw [Real.one_mul] at h1
        exact Real.lt_of_le_of_lt h1 (Real.lt_of_le_of_lt hlip hlt_δ2)
      rw [hdecomp]
      have hsum := Real.add_lt_add hpart1 hpart2
      rw [Real.add_halves] at hsum
      exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum
    -- Sum the `M^2 * N^2` bounds `< ε / 2` and divide by `M^2 * N^2`!
    have h4bound : ∀ (A B : Nat) (g : Nat → Nat → Complex) (C : Real), 0 < A → 0 < B →
        (∀ i j, i < A → j < B → (g i j).abs < C) →
        (csum A (fun i => csum B (fun j => g i j))).abs < Real.ofNat (A * B) * C := by
      intro A B g C hA hB hg
      have h1d : ∀ (K : Nat) (h : Nat → Complex) (D : Real), 0 < K →
          (∀ i, i < K → (h i).abs < D) → (csum K h).abs < Real.ofNat K * D := by
        intro K h D hK hh
        cases K with
        | zero => omega
        | succ m =>
          clear hK
          induction m with
          | zero =>
            simp only [csum, Complex.zero_add]
            change (h 0).abs < 1 * D; rw [Real.one_mul]; exact hh 0 (Nat.zero_lt_one)
          | succ m ihm =>
            simp only [csum]
            have s1 := ihm (fun i hi => hh i (Nat.lt_succ_of_lt hi))
            have s2 := hh (m + 1) (Nat.lt_succ_self (m + 1))
            have hsum := Real.add_lt_add s1 s2
            have hrhs : Real.ofNat (m + 1) * D + D = Real.ofNat (m + 2) * D := by
              rw [Real.ofNat_add (m + 1) 1, Real.right_distrib]
              change Real.ofNat (m + 1) * D + D = Real.ofNat (m + 1) * D + 1 * D
              rw [Real.one_mul]
            rw [hrhs] at hsum
            exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum
      have houter := h1d A (fun i => csum B (fun j => g i j)) (Real.ofNat B * C) hA
        (fun i hi => h1d B (fun j => g i j) C hB (fun j hj => hg i j hi hj))
      rwa [← Real.mul_assoc, ← Real.ofNat_mul] at houter
    -- Apply h4bound twice!
    have hinner_lt : ∀ a u : Nat, a < M → u < N →
        (csum M (fun b => csum N (fun v =>
          f (polarMap (Real.ofNat (a * N + u) / Real.ofNat (M * N)) (Real.ofNat (b * N + v) / Real.ofNat (M * N))) -
          f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M))))).abs <
        Real.ofNat (M * N) * (ε / 2) := fun a u ha hu =>
      h4bound M N _ (ε / 2) hMpos hNpos (fun b v hb hv => hterm_lt a u b v ha hu hb hv)
    have htotal := h4bound M N _ (Real.ofNat (M * N) * (ε / 2)) hMpos hNpos hinner_lt
    rw [← Real.mul_assoc, ← Real.ofNat_mul] at htotal
    rw [Complex.abs_mul]
    have hinv_abs : (Complex.ofNat ((M * N) * (M * N))).inv.abs = Real.inv (Real.ofNat ((M * N) * (M * N))) := by
      have h := Complex.abs_div (z := 1) hMN_ne
      have hl : (1 : Complex) / Complex.ofNat ((M * N) * (M * N)) = (Complex.ofNat ((M * N) * (M * N))).inv :=
        Complex.one_mul _
      rw [hl, Complex.abs_one, Real.div_eq_mul_inv, Real.one_mul] at h
      unfold Complex.ofNat at h; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)] at h
      exact h
    rw [hinv_abs]
    have hpos_MN2 : (0 : Real) < Real.ofNat ((M * N) * (M * N)) :=
      Real.ofNat_pos (Nat.mul_pos (Nat.mul_pos hMpos hNpos) (Nat.mul_pos hMpos hNpos))
    have hne_MN2 : Real.ofNat ((M * N) * (M * N)) ≠ 0 := fun h => by rw [h] at hpos_MN2; exact Real.lt_irrefl 0 hpos_MN2
    have hfin := Real.mul_lt_mul_of_pos_right htotal (Real.inv_pos hpos_MN2)
    rw [Real.mul_comm (Real.ofNat ((M * N) * (M * N))) (ε / 2), Real.mul_assoc,
        Real.mul_inv_cancel hne_MN2, Real.mul_one] at hfin
    exact hfin
  refine ⟨N₀, fun M N hM hN => ?_⟩
  have hMpos : 0 < M := Nat.lt_of_lt_of_le hN₀_pos hM
  have hNpos : 0 < N := Nat.lt_of_lt_of_le hN₀_pos hN
  have e1 := hrefine M N hM hNpos
  have e2 := hrefine N M hN hMpos
  rw [Nat.mul_comm N M] at e2
  have htri := Complex.abs_sub_le (diskSum f M) (diskSum f (M * N)) (diskSum f N)
  rw [Complex.abs_sub_comm (diskSum f M) (diskSum f (M * N))] at htri
  have hsum := Real.add_lt_add e1 e2
  rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt htri hsum

/-! ### Section 4E: Linearity, Bounds, Monomial Disk Integrals, and Bergman Moments -/

theorem Complex.neg_add (z w : Complex) : -(z + w) = -z + -w :=
  Complex.ext (Real.neg_add z.re w.re) (Real.neg_add z.im w.im)

theorem Complex.neg_neg (z : Complex) : -(-z) = z :=
  Complex.ext (Real.neg_neg z.re) (Real.neg_neg z.im)

theorem Complex.neg_add_cancel (z : Complex) : -z + z = 0 := by
  rw [Complex.add_comm]; exact Complex.add_neg_cancel z

theorem Complex.mul_conj_eq_normSq (z : Complex) : z * z.conj = Complex.ofReal z.normSq := by
  apply Complex.ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [Real.mul_neg, Real.sub_eq_add_neg, Real.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [Real.mul_neg, Real.mul_comm z.im z.re, Real.add_comm, Real.add_neg_cancel]

theorem Complex.normSq_ofReal (r : Real) : (Complex.ofReal r).normSq = r * r := by
  unfold Complex.normSq Complex.ofReal; rw [Real.mul_zero, Real.add_zero]

theorem Complex.pow_add (z : Complex) (m n : Nat) : z ^ (m + n) = z ^ m * z ^ n := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (Complex.one_mul (z ^ n)).symm
  | succ m ih =>
    have h : (m + 1) + n = (m + n) + 1 := by omega
    rw [h]; change z * z ^ (m + n) = (z * z ^ m) * z ^ n
    rw [ih, Complex.mul_assoc]

theorem Complex.mul_pow (z w : Complex) (n : Nat) : (z * w) ^ n = z ^ n * w ^ n := by
  induction n with
  | zero => exact (Complex.mul_one 1).symm
  | succ n ih =>
    change (z * w) * (z * w) ^ n = (z * z ^ n) * (w * w ^ n)
    rw [ih]
    calc (z * w) * (z ^ n * w ^ n)
        = z * (w * z ^ n) * w ^ n := by rw [Complex.mul_assoc, ← Complex.mul_assoc w, ← Complex.mul_assoc]
      _ = z * (z ^ n * w) * w ^ n := by rw [Complex.mul_comm w (z ^ n)]
      _ = (z * z ^ n) * (w * w ^ n) := by rw [← Complex.mul_assoc z (z ^ n), Complex.mul_assoc (z * z ^ n)]

theorem Real.pow_add (x : Real) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (Real.one_mul (x ^ n)).symm
  | succ m ih =>
    have h : (m + 1) + n = (m + n) + 1 := by omega
    rw [h]; change x * x ^ (m + n) = (x * x ^ m) * x ^ n
    rw [ih, Real.mul_assoc]

theorem Complex.conj_pow (z : Complex) (n : Nat) : z.conj ^ n = (z ^ n).conj := by
  induction n with
  | zero => exact (Complex.conj_ofReal 1).symm
  | succ n ih =>
    change z.conj * z.conj ^ n = (z * z ^ n).conj
    rw [ih, Complex.conj_mul]

theorem Complex.ofReal_pow (r : Real) (n : Nat) : (Complex.ofReal r) ^ n = Complex.ofReal (r ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Complex.ofReal r * (Complex.ofReal r) ^ n = Complex.ofReal (r * r ^ n)
    rw [ih, Complex.ofReal_mul]

theorem Real.div_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  Real.mul_nonneg hx (Real.le_of_lt (Real.inv_pos hy))

theorem Real.mul_eq_zero {x y : Real} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have h1 := congrArg (fun t => Real.inv x * t) h
    rw [← Real.mul_assoc, Real.mul_comm (Real.inv x) x, Real.mul_inv_cancel hx, Real.one_mul, Real.mul_zero] at h1
    exact h1

theorem Real.neg_sub (x y : Real) : -(x - y) = y - x := by
  rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm, ← Real.sub_eq_add_neg]

theorem Real.add_lt_add_of_le_of_lt {a b c d : Real} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  Real.lt_of_le_of_lt (Real.add_le_add_right h1 c) (Real.add_lt_add_left h2 b)

theorem Complex.tendsto_sub {f g : Nat → Complex} {I J : Complex}
    (hf : Complex.Tendsto f I) (hg : Complex.Tendsto g J) :
    Complex.Tendsto (fun n => f n - g n) (I - J) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (Real.half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (Real.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f n - g n) - (I - J) = (f n - I) - (g n - J) := by
    simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg]
    rw [Complex.add_assoc (f n) (-g n), ← Complex.add_assoc (-g n) (-I),
        Complex.add_comm (-g n) (-I), Complex.add_assoc (-I) (-g n), ← Complex.add_assoc]
  rw [heq, Complex.sub_eq_add_neg]
  have h2' : (-(g n - J)).abs < ε / 2 := by rw [Complex.abs_neg]; exact h2
  have hsum := Real.add_lt_add h1 h2'; rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum

theorem Complex.tendsto_mul_left (c : Complex) {f : Nat → Complex} {I : Complex}
    (hf : Complex.Tendsto f I) : Complex.Tendsto (fun n => c * f n) (c * I) := by
  intro ε hε
  have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  have hcp : 0 < c.abs + 1 := by
    have := Real.add_lt_add_of_le_of_lt (Complex.abs_nonneg c) h1pos; rwa [Real.zero_add] at this
  obtain ⟨N, hN⟩ := hf (ε / (c.abs + 1)) (Real.div_pos hε hcp)
  refine ⟨N, fun n hn => ?_⟩
  rw [← Complex.mul_sub, Complex.abs_mul]
  have hle : c.abs ≤ c.abs + 1 := by
    have := Real.add_le_add_left (Real.le_of_lt h1pos) c.abs; rwa [Real.add_zero] at this
  have h1 := Real.mul_le_mul_of_nonneg_right hle (Complex.abs_nonneg (f n - I))
  have h2 := Real.mul_lt_mul_of_pos_left (hN n hn) hcp
  have hne : c.abs + 1 ≠ 0 := fun h => by rw [h] at hcp; exact Real.lt_irrefl 0 hcp
  rw [Real.mul_comm (c.abs + 1) (ε / (c.abs + 1)), Real.div_mul_cancel hne] at h2
  exact Real.lt_of_le_of_lt h1 h2

theorem Complex.tendsto_mul_right {f : Nat → Complex} {I : Complex} (c : Complex)
    (hf : Complex.Tendsto f I) : Complex.Tendsto (fun n => f n * c) (I * c) := by
  have h := Complex.tendsto_mul_left c hf
  have hfun : (fun n => f n * c) = (fun n => c * f n) := funext fun n => Complex.mul_comm _ _
  rw [hfun, Complex.mul_comm I c]; exact h

theorem Complex.tendsto_ofReal {f : Nat → Real} {L : Real} (hf : Real.Tendsto f L) :
    Complex.Tendsto (fun n => Complex.ofReal (f n)) (Complex.ofReal L) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [← Complex.ofReal_sub, Complex.abs_ofReal]
  exact hN n hn

theorem polarMap_closedDisk_grid {N a b : Nat} (hN : 0 < N) (ha : a < N) :
    closedDisk (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) := by
  have hNp : (0 : Real) < Real.ofNat N := Real.ofNat_pos hN
  have ht0 : 0 ≤ Real.ofNat a / Real.ofNat N :=
    Real.div_nonneg (Real.ofNat_nonneg a) hNp
  have ht1 : Real.ofNat a / Real.ofNat N ≤ 1 := by
    have hle : Real.ofNat a ≤ Real.ofNat N := Real.ofNat_le_ofNat (Nat.le_of_lt ha)
    have h1 := Real.mul_le_mul_of_nonneg_right hle (Real.le_of_lt (Real.inv_pos hNp))
    have hne : Real.ofNat N ≠ 0 := fun h => by rw [h] at hNp; exact Real.lt_irrefl 0 hNp
    rw [Real.mul_inv_cancel hne] at h1; exact h1
  exact polarMap_closedDisk ht0 ht1

theorem diskSum_congr {f g : Complex → Complex} (hfg : ∀ w, closedDisk w → f w = g w)
    {N : Nat} (hN : 0 < N) : diskSum f N = diskSum g N := by
  unfold diskSum; congr 1
  have hcsum_congr : ∀ (K : Nat) (u v : Nat → Complex), (∀ i, i < K → u i = v i) → csum K u = csum K v := by
    intro K u v h; induction K with
    | zero => rfl
    | succ K ih =>
      simp only [csum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h K (Nat.lt_succ_self K)]
  apply hcsum_congr; intro a ha
  apply hcsum_congr; intro b _
  exact hfg _ (polarMap_closedDisk_grid hN ha)

theorem hasDiskIntegral_congr {f g : Complex → Complex} {I : Complex}
    (hfg : ∀ w, closedDisk w → f w = g w) (hf : HasDiskIntegral f I) :
    HasDiskIntegral g I := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  rw [← diskSum_congr hfg (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right _ _) hn))]
  exact hN n (Nat.le_trans (Nat.le_max_left _ _) hn)

theorem diskIntegral_congr {f g : Complex → Complex}
    (hfg : ∀ w, closedDisk w → f w = g w) (hf : ∃ I, HasDiskIntegral f I) :
    diskIntegral f = diskIntegral g := by
  obtain ⟨I, hI⟩ := hf
  rw [diskIntegral_eq hI, diskIntegral_eq (hasDiskIntegral_congr hfg hI)]

theorem diskSum_const (c : Complex) {N : Nat} (hN : 0 < N) : diskSum (fun _ => c) N = c := by
  unfold diskSum
  have hcs : ∀ (K : Nat) (x : Complex), csum K (fun _ => x) = Complex.ofNat K * x := by
    intro K x; induction K with
    | zero => simp [csum]; exact (Complex.zero_mul x).symm
    | succ K ih =>
      simp only [csum, ih]; unfold Complex.ofNat
      rw [Real.ofNat_add, Complex.ofReal_add, Complex.right_distrib]
      change Complex.ofReal (Real.ofNat K) * x + x = Complex.ofReal (Real.ofNat K) * x + 1 * x
      rw [Complex.one_mul]
  have h1 : csum N (fun _ => csum N (fun _ => c)) = Complex.ofNat (N * N) * c := by
    have hinner : (fun _ : Nat => csum N (fun _ => c)) = (fun _ : Nat => Complex.ofNat N * c) :=
      funext fun _ => hcs N c
    rw [hinner, hcs N, ← Complex.mul_assoc]
    congr 1; unfold Complex.ofNat; rw [Real.ofNat_mul, Complex.ofReal_mul]
  rw [h1]
  have hne : Complex.ofNat (N * N) ≠ 0 := fun h => by
    have hp := Real.ofNat_pos (Nat.mul_pos hN hN)
    have hre : Real.ofNat (N * N) = 0 := congrArg Complex.re h
    rw [hre] at hp; exact Real.lt_irrefl 0 hp
  change (Complex.ofNat (N * N) * c) * (Complex.ofNat (N * N)).inv = c
  rw [Complex.mul_comm (Complex.ofNat (N * N)) c, Complex.mul_assoc,
      Complex.mul_inv_cancel hne, Complex.mul_one]

theorem hasDiskIntegral_const (c : Complex) : HasDiskIntegral (fun _ => c) c := by
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  rw [diskSum_const c (Nat.lt_of_lt_of_le Nat.zero_lt_one hn), Complex.sub_self, Complex.abs_zero]
  exact hε

theorem diskIntegral_const (c : Complex) : diskIntegral (fun _ => c) = c :=
  diskIntegral_eq (hasDiskIntegral_const c)

theorem diskSum_add (f g : Complex → Complex) (N : Nat) :
    diskSum (fun w => f w + g w) N = diskSum f N + diskSum g N := by
  unfold diskSum
  have hadd : ∀ (K : Nat) (u v : Nat → Complex),
      csum K (fun i => u i + v i) = csum K u + csum K v := by
    intro K u v; induction K with
    | zero => simp [csum, Complex.add_zero]
    | succ K ih =>
      simp only [csum, ih]
      rw [Complex.add_assoc (csum K u) (csum K v), ← Complex.add_assoc (csum K v) (u K),
          Complex.add_comm (csum K v) (u K), Complex.add_assoc (u K) (csum K v), ← Complex.add_assoc]
  have h2 : csum N (fun a => csum N (fun b =>
      f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) +
      g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) =
      csum N (fun a => csum N (fun b => f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) +
      csum N (fun a => csum N (fun b => g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) := by
    have h1 : (fun a => csum N (fun b =>
        f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) +
        g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) =
        (fun a => csum N (fun b => f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) +
                  csum N (fun b => g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) :=
      funext fun a => hadd N _ _
    rw [h1]; exact hadd N _ _
  rw [h2]
  exact Complex.right_distrib _ _ _

theorem diskSum_sub (f g : Complex → Complex) (N : Nat) :
    diskSum (fun w => f w - g w) N = diskSum f N - diskSum g N := by
  unfold diskSum
  have hsub : ∀ (K : Nat) (u v : Nat → Complex),
      csum K (fun i => u i - v i) = csum K u - csum K v := by
    intro K u v; induction K with
    | zero => simp [csum, Complex.sub_self]
    | succ K ih =>
      simp only [csum]; rw [ih]
      simp only [Complex.sub_eq_add_neg, Complex.neg_add]
      rw [Complex.add_assoc (csum K u) (-csum K v), ← Complex.add_assoc (-csum K v) (u K),
          Complex.add_comm (-csum K v) (u K), Complex.add_assoc (u K) (-csum K v), ← Complex.add_assoc]
  have h2 : csum N (fun a => csum N (fun b =>
      f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) -
      g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) =
      csum N (fun a => csum N (fun b => f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) -
      csum N (fun a => csum N (fun b => g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) := by
    have h1 : (fun a => csum N (fun b =>
        f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) -
        g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) =
        (fun a => csum N (fun b => f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) -
                  csum N (fun b => g (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) :=
      funext fun a => hsub N _ _
    rw [h1]; exact hsub N _ _
  rw [h2]
  exact Complex.sub_mul _ _ _

theorem diskSum_mul_left (c : Complex) (f : Complex → Complex) (N : Nat) :
    diskSum (fun w => c * f w) N = c * diskSum f N := by
  unfold diskSum
  have h1 : (fun a => csum N (fun b => c * f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) =
      (fun a => c * csum N (fun b => f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)))) :=
    funext fun a => (csum_mul_left N c _).symm
  rw [h1, ← csum_mul_left N c]
  exact Complex.mul_assoc c _ _

theorem diskSum_mul_right (f : Complex → Complex) (c : Complex) (N : Nat) :
    diskSum (fun w => f w * c) N = diskSum f N * c := by
  have h : (fun w => f w * c) = (fun w => c * f w) := funext fun w => Complex.mul_comm _ _
  rw [h, diskSum_mul_left, Complex.mul_comm]

theorem hasDiskIntegral_add {f g : Complex → Complex} {I J : Complex}
    (hf : HasDiskIntegral f I) (hg : HasDiskIntegral g J) :
    HasDiskIntegral (fun w => f w + g w) (I + J) := by
  change Complex.Tendsto (fun N => diskSum (fun w => f w + g w) N) (I + J)
  have hfun : (fun N => diskSum (fun w => f w + g w) N) = (fun N => diskSum f N + diskSum g N) :=
    funext fun N => diskSum_add f g N
  rw [hfun]; exact Complex.tendsto_add hf hg

theorem hasDiskIntegral_sub {f g : Complex → Complex} {I J : Complex}
    (hf : HasDiskIntegral f I) (hg : HasDiskIntegral g J) :
    HasDiskIntegral (fun w => f w - g w) (I - J) := by
  change Complex.Tendsto (fun N => diskSum (fun w => f w - g w) N) (I - J)
  have hfun : (fun N => diskSum (fun w => f w - g w) N) = (fun N => diskSum f N - diskSum g N) :=
    funext fun N => diskSum_sub f g N
  rw [hfun]; exact Complex.tendsto_sub hf hg

theorem hasDiskIntegral_mul_left (c : Complex) {f : Complex → Complex} {I : Complex}
    (hf : HasDiskIntegral f I) : HasDiskIntegral (fun w => c * f w) (c * I) := by
  change Complex.Tendsto (fun N => diskSum (fun w => c * f w) N) (c * I)
  have hfun : (fun N => diskSum (fun w => c * f w) N) = (fun N => c * diskSum f N) :=
    funext fun N => diskSum_mul_left c f N
  rw [hfun]; exact Complex.tendsto_mul_left c hf

theorem hasDiskIntegral_mul_right {f : Complex → Complex} {I : Complex} (c : Complex)
    (hf : HasDiskIntegral f I) : HasDiskIntegral (fun w => f w * c) (I * c) := by
  change Complex.Tendsto (fun N => diskSum (fun w => f w * c) N) (I * c)
  have hfun : (fun N => diskSum (fun w => f w * c) N) = (fun N => diskSum f N * c) :=
    funext fun N => diskSum_mul_right f c N
  rw [hfun]; exact Complex.tendsto_mul_right c hf

theorem hasDiskIntegral_csum (n : Nat) (f : Nat → Complex → Complex) (I : Nat → Complex)
    (hf : ∀ k, k < n → HasDiskIntegral (f k) (I k)) :
    HasDiskIntegral (fun w => csum n (fun k => f k w)) (csum n I) := by
  induction n with
  | zero => exact hasDiskIntegral_const 0
  | succ n ih =>
    simp only [csum]
    exact hasDiskIntegral_add (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))) (hf n (Nat.lt_succ_self n))

theorem diskIntegral_add {f g : Complex → Complex} {I J : Complex}
    (hf : HasDiskIntegral f I) (hg : HasDiskIntegral g J) :
    diskIntegral (fun w => f w + g w) = diskIntegral f + diskIntegral g := by
  rw [diskIntegral_eq (hasDiskIntegral_add hf hg), diskIntegral_eq hf, diskIntegral_eq hg]

theorem diskIntegral_sub {f g : Complex → Complex} {I J : Complex}
    (hf : HasDiskIntegral f I) (hg : HasDiskIntegral g J) :
    diskIntegral (fun w => f w - g w) = diskIntegral f - diskIntegral g := by
  rw [diskIntegral_eq (hasDiskIntegral_sub hf hg), diskIntegral_eq hf, diskIntegral_eq hg]

theorem diskIntegral_mul_left (c : Complex) {f : Complex → Complex} {I : Complex}
    (hf : HasDiskIntegral f I) :
    diskIntegral (fun w => c * f w) = c * diskIntegral f := by
  rw [diskIntegral_eq (hasDiskIntegral_mul_left c hf), diskIntegral_eq hf]

theorem diskIntegral_mul_right {f : Complex → Complex} {I : Complex} (c : Complex)
    (hf : HasDiskIntegral f I) :
    diskIntegral (fun w => f w * c) = diskIntegral f * c := by
  rw [diskIntegral_eq (hasDiskIntegral_mul_right c hf), diskIntegral_eq hf]

theorem diskIntegral_csum (n : Nat) (f : Nat → Complex → Complex)
    (hf : ∀ k, k < n → ∃ I, HasDiskIntegral (f k) I) :
    diskIntegral (fun w => csum n (fun k => f k w)) = csum n (fun k => diskIntegral (f k)) := by
  have hI : ∀ k, k < n → HasDiskIntegral (f k) (diskIntegral (f k)) := fun k hk => by
    obtain ⟨I, hI⟩ := hf k hk; rw [diskIntegral_eq hI]; exact hI
  exact diskIntegral_eq (hasDiskIntegral_csum n f (fun k => diskIntegral (f k)) hI)

theorem Complex.ofReal_rsum (n : Nat) (f : Nat → Real) :
    Complex.ofReal (rsum n f) = csum n (fun i => Complex.ofReal (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rsum, csum, Complex.ofReal_add, ih]

theorem csum_abs_le_rsum (n : Nat) (f : Nat → Complex) (g : Nat → Real)
    (h : ∀ i, i < n → (f i).abs ≤ g i) :
    (csum n f).abs ≤ rsum n g := by
  induction n with
  | zero => simp only [csum, rsum, Complex.abs_zero]; exact Real.le_refl 0
  | succ n ih =>
    simp only [csum, rsum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    exact Real.le_trans (Complex.abs_add_le _ _) (Real.add_le_add h1 h2)

theorem rsum_le_rsum (n : Nat) (f g : Nat → Real) (h : ∀ i, i < n → f i ≤ g i) :
    rsum n f ≤ rsum n g := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ n ih =>
    simp only [rsum]
    exact Real.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem rsum_sub (n : Nat) (f g : Nat → Real) :
    rsum n (fun i => f i - g i) = rsum n f - rsum n g := by
  induction n with
  | zero => exact (Real.sub_self 0).symm
  | succ n ih =>
    simp only [rsum]; rw [ih]
    simp only [Real.sub_eq_add_neg, Real.neg_add]
    rw [Real.add_assoc (rsum n f) (-rsum n g), ← Real.add_assoc (-rsum n g) (f n),
        Real.add_comm (-rsum n g) (f n), Real.add_assoc (f n) (-rsum n g), ← Real.add_assoc]

theorem Complex.abs_sub_abs_le (z w : Complex) :
    Real.abs (z.abs - w.abs) ≤ (z - w).abs := by
  rw [Real.abs_le]; constructor
  · have htri : w.abs ≤ (w - z).abs + z.abs := by
      have h := Complex.abs_add_le (w - z) z
      have heq : (w - z) + z = w := by
        rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.neg_add_cancel, Complex.add_zero]
      rwa [heq] at h
    rw [Complex.abs_sub_comm w z] at htri
    have h1 := Real.add_le_add_right htri (-w.abs)
    rw [Real.add_neg_cancel] at h1
    have h2 := Real.add_le_add_left h1 (-(z - w).abs)
    rw [Real.add_zero, ← Real.add_assoc (-(z - w).abs), ← Real.add_assoc (-(z - w).abs),
        Real.neg_add_cancel, Real.zero_add] at h2
    rwa [← Real.sub_eq_add_neg] at h2
  · have htri : z.abs ≤ (z - w).abs + w.abs := by
      have h := Complex.abs_add_le (z - w) w
      have heq : (z - w) + w = z := by
        rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.neg_add_cancel, Complex.add_zero]
      rwa [heq] at h
    have h1 := Real.add_le_add_right htri (-w.abs)
    rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h1
    rwa [← Real.sub_eq_add_neg] at h1

/-- Monotonicity / modulus bound for `diskIntegral`:
if `|f(w)| ≤ g(w)` on `cl(𝔻)`, then `|∫_𝔻 f dA| ≤ ∫_𝔻 g dA`. -/
theorem hasDiskIntegral_abs_le {f : Complex → Complex} {I : Complex}
    (hf : HasDiskIntegral f I) {g : Complex → Real} {J : Real}
    (hg : HasDiskIntegral (fun w => Complex.ofReal (g w)) (Complex.ofReal J))
    (hbound : ∀ w, closedDisk w → (f w).abs ≤ g w) :
    I.abs ≤ J := by
  -- Show `(diskSum f N).abs → I.abs` and `(diskSum (ofReal ∘ g) N).re → J`
  have ht1 : Real.Tendsto (fun N => (diskSum f N).abs) I.abs := by
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun n hn => Real.lt_of_le_of_lt (Complex.abs_sub_abs_le _ _) (hN n hn)⟩
  have ht2 : Real.Tendsto (fun N => (diskSum (fun w => Complex.ofReal (g w)) N).re) J := by
    intro ε hε
    obtain ⟨N, hN⟩ := hg ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Complex.abs_re_le (diskSum (fun w => Complex.ofReal (g w)) N - Complex.ofReal J)
    have hre : (diskSum (fun w => Complex.ofReal (g w)) n - Complex.ofReal J).re =
        (diskSum (fun w => Complex.ofReal (g w)) n).re - J := rfl
    exact Real.lt_of_le_of_lt (by rw [← hre]; exact Complex.abs_re_le _) (hN n hn)
  have hle : ∀ N : Nat, (diskSum f (N + 1)).abs ≤ (diskSum (fun w => Complex.ofReal (g w)) (N + 1)).re := by
    intro N
    let M := N + 1
    have hMpos : 0 < M := Nat.succ_pos N
    have hM2pos : (0 : Real) < Real.ofNat (M * M) := Real.ofNat_pos (Nat.mul_pos hMpos hMpos)
    have hM2ne : Complex.ofNat (M * M) ≠ 0 := fun h => by
      have hre : Real.ofNat (M * M) = 0 := congrArg Complex.re h
      rw [hre] at hM2pos; exact Real.lt_irrefl 0 hM2pos
    have hsum_le : (csum M (fun a => csum M (fun b =>
        f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M))))).abs ≤
        rsum M (fun a => rsum M (fun b =>
          g (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))) :=
      csum_abs_le_rsum M _ _ (fun a ha =>
        csum_abs_le_rsum M _ _ (fun b _ => hbound _ (polarMap_closedDisk_grid hMpos ha)))
    have hre_g : (diskSum (fun w => Complex.ofReal (g w)) M).re =
        rsum M (fun a => rsum M (fun b =>
          g (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M)))) /
        Real.ofNat (M * M) := by
      unfold diskSum
      have h1 : csum M (fun a => csum M (fun b =>
          Complex.ofReal (g (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M))))) =
          Complex.ofReal (rsum M (fun a => rsum M (fun b =>
            g (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M))))) := by
        rw [Complex.ofReal_rsum]; congr 1; funext a; exact (Complex.ofReal_rsum M _).symm
      rw [h1]
      have hdiv : ∀ (x y : Real), y ≠ 0 →
          (Complex.ofReal x / Complex.ofReal y).re = x / y := by
        intro x y hy
        change (Complex.ofReal x * (Complex.ofReal y).inv).re = x / y
        have hinv : (Complex.ofReal y).inv = Complex.ofReal (Real.inv y) := by
          apply Complex.ext
          · change y / (y * y + 0 * 0) = Real.inv y
            rw [Real.mul_zero, Real.add_zero]
            have hyn : y * y ≠ 0 := fun h => hy (Real.sq_eq_zero_iff.mp h)
            have h1 : (y / (y * y)) * y = 1 := by
              rw [Real.div_eq_mul_inv, Real.mul_assoc, Real.mul_comm (Real.inv (y * y)) y,
                  ← Real.mul_assoc, Real.mul_inv_cancel hyn]
            have h2 := congrArg (fun t => t * Real.inv y) h1
            rw [Real.mul_assoc, Real.mul_inv_cancel hy, Real.mul_one, Real.one_mul] at h2; exact h2
          · change -(0 : Real) / (y * y + 0 * 0) = 0
            have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
            rw [h00, Real.div_eq_mul_inv, Real.zero_mul]
        rw [hinv, ← Complex.ofReal_mul]; rfl
      have hneR : Real.ofNat (M * M) ≠ 0 := fun h => by rw [h] at hM2pos; exact Real.lt_irrefl 0 hM2pos
      exact hdiv _ _ hneR
    have habs_f : (diskSum f M).abs =
        (csum M (fun a => csum M (fun b =>
          f (polarMap (Real.ofNat a / Real.ofNat M) (Real.ofNat b / Real.ofNat M))))).abs /
        Real.ofNat (M * M) := by
      unfold diskSum
      rw [Complex.abs_div hM2ne]
      congr 1; unfold Complex.ofNat
      rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
    rw [habs_f, hre_g, Real.div_eq_mul_inv, Real.div_eq_mul_inv]
    exact Real.mul_le_mul_of_nonneg_right hsum_le (Real.le_of_lt (Real.inv_pos hM2pos))
  exact Real.tendsto_le
    (fun ε hε => by obtain ⟨N, hN⟩ := ht1 ε hε; exact ⟨N, fun k hk => hN (k + 1) (Nat.le_trans hk (Nat.le_succ k))⟩)
    (fun ε hε => by obtain ⟨N, hN⟩ := ht2 ε hε; exact ⟨N, fun k hk => hN (k + 1) (Nat.le_trans hk (Nat.le_succ k))⟩)
    hle

theorem hasDiskIntegral_abs_le_const {f : Complex → Complex} {I : Complex} {M : Real}
    (hf : HasDiskIntegral f I) (hbound : ∀ w, closedDisk w → (f w).abs ≤ M) :
    I.abs ≤ M :=
  hasDiskIntegral_abs_le hf (hasDiskIntegral_const (Complex.ofReal M)) hbound

/-! #### 1D Polynomial and Beta Integrals on `[0, 1]` -/

def nsum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => nsum n f + f n

theorem Real.ofNat_nsum (n : Nat) (f : Nat → Nat) :
    Real.ofNat (nsum n f) = rsum n (fun i => Real.ofNat (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsum, rsum, Real.ofNat_add, ih]

theorem nsum_add (n : Nat) (f g : Nat → Nat) :
    nsum n (fun i => f i + g i) = nsum n f + nsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nsum, ih]; omega

theorem nsum_mul_left (c n : Nat) (f : Nat → Nat) :
    c * nsum n f = nsum n (fun i => c * f i) := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => simp only [nsum, Nat.mul_add, ih]

theorem nsum_le_nsum (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    nsum n f ≤ nsum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [nsum]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem nsum_const (n c : Nat) : nsum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => simp only [nsum, ih, Nat.succ_mul]

theorem nat_le_pow_two (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]; have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    omega

theorem nat_succ_pow_bounds (j a : Nat) :
    a ^ (j + 2) + (j + 2) * a ^ (j + 1) ≤ (a + 1) ^ (j + 2) ∧
    (a + 1) ^ (j + 2) ≤ a ^ (j + 2) + (j + 2) * a ^ (j + 1) + 2 ^ (j + 2) * (a + 1) ^ j := by
  induction j with
  | zero =>
    simp only [Nat.zero_add]
    have h : (a + 1) ^ 2 = a ^ 2 + 2 * a ^ 1 + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have h4 : 2 ^ 2 * (a + 1) ^ 0 = 4 := by simp
    rw [h, h4]; omega
  | succ j ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have he1 : j + 1 + 2 = j + 3 := by omega
    have he2 : j + 1 + 1 = j + 2 := by omega
    rw [he1, he2]
    have hexp : (a + 1) ^ (j + 3) = (a + 1) ^ (j + 2) * (a + 1) := Nat.pow_succ (a + 1) (j + 2)
    rw [hexp]
    constructor
    · have h1 := Nat.mul_le_mul_right (a + 1) hlo
      have h2 : (a ^ (j + 2) + (j + 2) * a ^ (j + 1)) * (a + 1) =
          a ^ (j + 3) + (j + 3) * a ^ (j + 2) + (j + 2) * a ^ (j + 1) := by
        have hp1 : a ^ (j + 2) * a = a ^ (j + 3) := (Nat.pow_succ a (j + 2)).symm
        have hp2 : a ^ (j + 1) * a = a ^ (j + 2) := (Nat.pow_succ a (j + 1)).symm
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, hp1,
            Nat.mul_assoc (j + 2), hp2]
        have : a ^ (j + 2) + (j + 2) * a ^ (j + 2) = (j + 3) * a ^ (j + 2) := by
          rw [Nat.succ_mul (j + 2)]; omega
        omega
      rw [h2] at h1; omega
    · have h1 := Nat.mul_le_mul_right (a + 1) hhi
      have h2 : (a ^ (j + 2) + (j + 2) * a ^ (j + 1) + 2 ^ (j + 2) * (a + 1) ^ j) * (a + 1) =
          a ^ (j + 3) + (j + 3) * a ^ (j + 2) + (j + 2) * a ^ (j + 1) + 2 ^ (j + 2) * (a + 1) ^ (j + 1) := by
        have hp1 : a ^ (j + 2) * a = a ^ (j + 3) := (Nat.pow_succ a (j + 2)).symm
        have hp2 : a ^ (j + 1) * a = a ^ (j + 2) := (Nat.pow_succ a (j + 1)).symm
        have hp3 : (a + 1) ^ j * (a + 1) = (a + 1) ^ (j + 1) := (Nat.pow_succ (a + 1) j).symm
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (2 ^ (j + 2)), hp3,
            Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, hp1, Nat.mul_assoc (j + 2), hp2]
        have : a ^ (j + 2) + (j + 2) * a ^ (j + 2) = (j + 3) * a ^ (j + 2) := by
          rw [Nat.succ_mul (j + 2)]; omega
        omega
      rw [h2] at h1
      have h3 : (j + 2) * a ^ (j + 1) ≤ 2 ^ (j + 2) * (a + 1) ^ (j + 1) :=
        Nat.mul_le_mul (nat_le_pow_two (j + 2)) (Nat.pow_le_pow_left (Nat.le_succ a) (j + 1))
      have h4 : 2 ^ (j + 2) * (a + 1) ^ (j + 1) + 2 ^ (j + 2) * (a + 1) ^ (j + 1) =
          2 ^ (j + 3) * (a + 1) ^ (j + 1) := by
        rw [Nat.pow_succ 2 (j + 2), Nat.mul_two, Nat.add_mul]
      omega

theorem nsum_telescope_pow (N k : Nat) :
    nsum N (fun a => (a + 1) ^ (k + 1)) = nsum N (fun a => a ^ (k + 1)) + N ^ (k + 1) := by
  induction N with
  | zero =>
    simp only [nsum, Nat.zero_add, Nat.pow_succ, Nat.mul_zero]
  | succ N ih =>
    simp only [nsum]; omega

theorem Real.pow_ofNat (a j : Nat) : (Real.ofNat a) ^ j = Real.ofNat (a ^ j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Real.ofNat a * (Real.ofNat a) ^ j = Real.ofNat (a ^ (j + 1))
    rw [ih, ← Real.ofNat_mul, Nat.pow_succ, Nat.mul_comm]

theorem Real.div_pow {x y : Real} (hy : y ≠ 0) (j : Nat) :
    (x / y) ^ j = x ^ j / y ^ j := by
  induction j with
  | zero =>
    change (1 : Real) = 1 / 1
    rw [Real.div_eq_mul_inv, Real.one_mul]
    have h1 : Real.inv 1 = 1 := by have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
    exact h1.symm
  | succ j ih =>
    change (x / y) * (x / y) ^ j = (x * x ^ j) / (y * y ^ j)
    rw [ih, Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.div_eq_mul_inv]
    have hyj : y ^ j ≠ 0 := by
      clear ih; induction j with
      | zero => exact Real.zero_ne_one.symm
      | succ k ihk =>
        intro h; rcases Real.mul_eq_zero h with h1 | h2
        · exact hy h1
        · exact ihk h2
    have hinv : Real.inv (y * y ^ j) = Real.inv y * Real.inv (y ^ j) := by
      have hne : y * y ^ j ≠ 0 := fun h => by
        rcases Real.mul_eq_zero h with h1 | h2
        · exact hy h1
        · exact hyj h2
      have h1 : (y * y ^ j) * (Real.inv y * Real.inv (y ^ j)) = 1 := by
        calc (y * y ^ j) * (Real.inv y * Real.inv (y ^ j))
            = (y * Real.inv y) * (y ^ j * Real.inv (y ^ j)) := by
              rw [Real.mul_assoc, ← Real.mul_assoc (y ^ j), Real.mul_comm (y ^ j) (Real.inv y),
                  Real.mul_assoc (Real.inv y), ← Real.mul_assoc]
          _ = 1 * 1 := by rw [Real.mul_inv_cancel hy, Real.mul_inv_cancel hyj]
          _ = 1 := Real.mul_one 1
      have h2 := congrArg (fun t => Real.inv (y * y ^ j) * t) h1
      rw [← Real.mul_assoc, Real.mul_comm (Real.inv (y * y ^ j)), Real.mul_inv_cancel hne,
          Real.one_mul, Real.mul_one] at h2
      exact h2.symm
    rw [hinv]
    calc x * Real.inv y * (x ^ j * Real.inv (y ^ j))
        = x * (Real.inv y * x ^ j) * Real.inv (y ^ j) := by rw [Real.mul_assoc, ← Real.mul_assoc (Real.inv y), ← Real.mul_assoc]
      _ = x * (x ^ j * Real.inv y) * Real.inv (y ^ j) := by rw [Real.mul_comm (Real.inv y) (x ^ j)]
      _ = x * x ^ j * (Real.inv y * Real.inv (y ^ j)) := by rw [← Real.mul_assoc x (x ^ j), Real.mul_assoc (x * x ^ j)]

/-- Exact 1D polynomial Riemann sum: `1/N * ∑_{a=0}^{N-1} (a/N)^j → 1/(j+1)`. -/
theorem polySum_tendsto (j : Nat) :
    Real.Tendsto
      (fun N => (1 / Real.ofNat N) * rsum N (fun a => (Real.ofNat a / Real.ofNat N) ^ j))
      (1 / Real.ofNat (j + 1)) := by
  cases j with
  | zero =>
    intro ε hε
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hNp : (0 : Real) < Real.ofNat N := Real.ofNat_pos hNpos
    have hNne : Real.ofNat N ≠ 0 := fun h => by rw [h] at hNp; exact Real.lt_irrefl 0 hNp
    have hr : rsum N (fun a => (Real.ofNat a / Real.ofNat N) ^ 0) = Real.ofNat N := by
      have h1 : (fun a : Nat => (Real.ofNat a / Real.ofNat N) ^ 0) = (fun _ => Real.ofNat 1) :=
        funext fun _ => rfl
      rw [h1, ← Real.ofNat_nsum, nsum_const, Nat.mul_one]
    have hval : (1 / Real.ofNat N) * Real.ofNat N = 1 := by
      rw [Real.div_eq_mul_inv, Real.one_mul, Real.mul_comm, Real.mul_inv_cancel hNne]
    have h11 : (1 : Real) / Real.ofNat 1 = 1 := by
      change (1 : Real) / 1 = 1
      rw [Real.div_eq_mul_inv, Real.one_mul]
      have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
    dsimp only []
    rw [hr, hval, h11, Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]
    exact hε
  | succ j =>
    intro ε hε
    have hCpos : (0 : Real) < Real.ofNat (2 ^ (j + 2)) :=
      Real.ofNat_pos (Nat.pow_pos (by decide))
    obtain ⟨N0, hN0pos, hN0⟩ := Real.exists_nat_inv_lt (Real.div_pos hε hCpos)
    refine ⟨N0, fun N hN => ?_⟩
    have hNpos : 0 < N := Nat.lt_of_lt_of_le hN0pos hN
    have hNp : (0 : Real) < Real.ofNat N := Real.ofNat_pos hNpos
    have hNne : Real.ofNat N ≠ 0 := fun h => by rw [h] at hNp; exact Real.lt_irrefl 0 hNp
    -- Rewrite the Riemann sum as `nsum N (a^(j+1)) / N^(j+2)`
    have hr : (1 / Real.ofNat N) * rsum N (fun a => (Real.ofNat a / Real.ofNat N) ^ (j + 1)) =
        Real.ofNat (nsum N (fun a => a ^ (j + 1))) / Real.ofNat (N ^ (j + 2)) := by
      have hterm : (fun a => (Real.ofNat a / Real.ofNat N) ^ (j + 1)) =
          (fun a => Real.inv (Real.ofNat (N ^ (j + 1))) * Real.ofNat (a ^ (j + 1))) := by
        funext a
        rw [Real.div_pow hNne, Real.pow_ofNat, Real.pow_ofNat, Real.div_eq_mul_inv, Real.mul_comm]
      rw [hterm, ← rsum_mul_left, ← Real.ofNat_nsum, Real.div_eq_mul_inv, Real.one_mul,
          ← Real.mul_assoc, Real.div_eq_mul_inv, Real.mul_comm (Real.ofNat (nsum N _))]
      congr 1
      have hpow : Real.ofNat (N ^ (j + 2)) = Real.ofNat N * Real.ofNat (N ^ (j + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm, Real.ofNat_mul]
      have hNjne : Real.ofNat (N ^ (j + 1)) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (Nat.pow_pos (n := j + 1) hNpos)
        rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hNj2ne : Real.ofNat (N ^ (j + 2)) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (Nat.pow_pos (n := j + 2) hNpos)
        rw [h] at hp; exact Real.lt_irrefl 0 hp
      have h1 : (Real.ofNat N * Real.ofNat (N ^ (j + 1))) * (Real.inv (Real.ofNat N) * Real.inv (Real.ofNat (N ^ (j + 1)))) = 1 := by
        calc (Real.ofNat N * Real.ofNat (N ^ (j + 1))) * (Real.inv (Real.ofNat N) * Real.inv (Real.ofNat (N ^ (j + 1))))
            = (Real.ofNat N * Real.inv (Real.ofNat N)) * (Real.ofNat (N ^ (j + 1)) * Real.inv (Real.ofNat (N ^ (j + 1)))) := by
              rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (N ^ (j + 1))),
                  Real.mul_comm (Real.ofNat (N ^ (j + 1))), Real.mul_assoc (Real.inv (Real.ofNat N)), ← Real.mul_assoc]
          _ = 1 * 1 := by rw [Real.mul_inv_cancel hNne, Real.mul_inv_cancel hNjne]
          _ = 1 := Real.mul_one 1
      rw [← hpow] at h1
      have h2 := congrArg (fun t => Real.inv (Real.ofNat (N ^ (j + 2))) * t) h1
      rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat (N ^ (j + 2)))), Real.mul_inv_cancel hNj2ne,
          Real.one_mul, Real.mul_one] at h2
      exact h2
    -- Nat bounds from `nat_succ_pow_bounds` summed over `a = 0 .. N-1`
    have hidx2 : j + 1 + 1 = j + 2 := rfl
    have hlo_nat : (j + 2) * nsum N (fun a => a ^ (j + 1)) ≤ N ^ (j + 2) := by
      have hs := nsum_le_nsum N (fun a => a ^ (j + 2) + (j + 2) * a ^ (j + 1)) (fun a => (a + 1) ^ (j + 2))
        (fun a _ => (nat_succ_pow_bounds j a).1)
      rw [nsum_add, ← nsum_mul_left, nsum_telescope_pow N (j + 1)] at hs
      change nsum N (fun a => a ^ (j + 2)) + (j + 2) * nsum N (fun a => a ^ (j + 1)) ≤
        nsum N (fun a => a ^ (j + 2)) + N ^ (j + 2) at hs
      omega
    have hhi_nat : N ^ (j + 2) ≤ (j + 2) * nsum N (fun a => a ^ (j + 1)) + 2 ^ (j + 2) * N ^ (j + 1) := by
      have hs := nsum_le_nsum N (fun a => (a + 1) ^ (j + 2))
        (fun a => a ^ (j + 2) + (j + 2) * a ^ (j + 1) + 2 ^ (j + 2) * (a + 1) ^ j)
        (fun a _ => (nat_succ_pow_bounds j a).2)
      rw [nsum_telescope_pow N (j + 1), nsum_add, nsum_add, ← nsum_mul_left, ← nsum_mul_left] at hs
      change nsum N (fun a => a ^ (j + 2)) + N ^ (j + 2) ≤
        nsum N (fun a => a ^ (j + 2)) + (j + 2) * nsum N (fun a => a ^ (j + 1)) +
        2 ^ (j + 2) * nsum N (fun a => (a + 1) ^ j) at hs
      have herr : nsum N (fun a => (a + 1) ^ j) ≤ N ^ (j + 1) := by
        have h1 := nsum_le_nsum N (fun a => (a + 1) ^ j) (fun _ => N ^ j)
          (fun a ha => Nat.pow_le_pow_left ha j)
        rw [nsum_const] at h1
        rw [Nat.pow_succ, Nat.mul_comm]; exact h1
      have herr2 := Nat.mul_le_mul_left (2 ^ (j + 2)) herr
      omega
    -- Convert to Real inequality: `0 ≤ 1/(j+2) - S ≤ 2^(j+2) / N < ε`
    dsimp only []
    rw [hr]
    have hden_pos : (0 : Real) < Real.ofNat ((j + 2) * N ^ (j + 2)) :=
      Real.ofNat_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hNpos))
    have hden_ne : Real.ofNat ((j + 2) * N ^ (j + 2)) ≠ 0 := fun h => by
      rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
    have hj2ne : Real.ofNat (j + 2) ≠ 0 := fun h => by
      have hp := Real.ofNat_pos (Nat.succ_pos (j + 1)); rw [h] at hp; exact Real.lt_irrefl 0 hp
    have hNj2ne : Real.ofNat (N ^ (j + 2)) ≠ 0 := fun h => by
      have hp := Real.ofNat_pos (Nat.pow_pos (n := j + 2) hNpos); rw [h] at hp; exact Real.lt_irrefl 0 hp
    have hdiff_eq : (1 / Real.ofNat (j + 2)) - Real.ofNat (nsum N (fun a => a ^ (j + 1))) / Real.ofNat (N ^ (j + 2)) =
        (Real.ofNat (N ^ (j + 2)) - Real.ofNat ((j + 2) * nsum N (fun a => a ^ (j + 1)))) /
        Real.ofNat ((j + 2) * N ^ (j + 2)) := by
      have hmul : ((1 / Real.ofNat (j + 2)) - Real.ofNat (nsum N (fun a => a ^ (j + 1))) / Real.ofNat (N ^ (j + 2))) *
          Real.ofNat ((j + 2) * N ^ (j + 2)) =
          Real.ofNat (N ^ (j + 2)) - Real.ofNat ((j + 2) * nsum N (fun a => a ^ (j + 1))) := by
        rw [Real.ofNat_mul, Real.sub_mul]
        congr 1
        · rw [← Real.mul_assoc, Real.div_mul_cancel hj2ne, Real.one_mul]
        · rw [Real.mul_comm (Real.ofNat (j + 2)) (Real.ofNat (N ^ (j + 2))), ← Real.mul_assoc,
              Real.div_mul_cancel hNj2ne, Real.mul_comm, ← Real.ofNat_mul]
      have h2 := congrArg (fun t => t * Real.inv (Real.ofNat ((j + 2) * N ^ (j + 2)))) hmul
      rw [Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one] at h2
      exact h2
    have hnn : 0 ≤ (1 / Real.ofNat (j + 2)) - Real.ofNat (nsum N (fun a => a ^ (j + 1))) / Real.ofNat (N ^ (j + 2)) := by
      rw [hdiff_eq]
      apply Real.div_nonneg _ hden_pos
      have h := Real.ofNat_le_ofNat hlo_nat
      have h1 := Real.add_le_add_right h (-Real.ofNat ((j + 2) * nsum N (fun a => a ^ (j + 1))))
      rw [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at h1; exact h1
    have habs_flip : Real.abs (Real.ofNat (nsum N (fun a => a ^ (j + 1))) / Real.ofNat (N ^ (j + 2)) - 1 / Real.ofNat (j + 2)) =
        (1 / Real.ofNat (j + 2)) - Real.ofNat (nsum N (fun a => a ^ (j + 1))) / Real.ofNat (N ^ (j + 2)) := by
      rw [← Real.abs_neg, Real.neg_sub, Real.abs_of_nonneg hnn]
    rw [habs_flip, hdiff_eq]
    have hnum_le : Real.ofNat (N ^ (j + 2)) - Real.ofNat ((j + 2) * nsum N (fun a => a ^ (j + 1))) ≤
        Real.ofNat (2 ^ (j + 2) * N ^ (j + 1)) := by
      have h := Real.ofNat_le_ofNat hhi_nat
      rw [Real.ofNat_add] at h
      have h1 := Real.add_le_add_right h (-Real.ofNat ((j + 2) * nsum N (fun a => a ^ (j + 1))))
      rw [Real.add_comm (Real.ofNat ((j + 2) * nsum N _)), Real.add_assoc, Real.add_neg_cancel,
          Real.add_zero, ← Real.sub_eq_add_neg] at h1; exact h1
    have hstep1 : (Real.ofNat (N ^ (j + 2)) - Real.ofNat ((j + 2) * nsum N (fun a => a ^ (j + 1)))) /
        Real.ofNat ((j + 2) * N ^ (j + 2)) ≤
        Real.ofNat (2 ^ (j + 2)) * Real.inv (Real.ofNat N) := by
      have hmul := Real.mul_le_mul_of_nonneg_right hnum_le (Real.le_of_lt (Real.inv_pos hden_pos))
      have hge1 : Real.ofNat (N ^ (j + 2)) ≤ Real.ofNat ((j + 2) * N ^ (j + 2)) :=
        Real.ofNat_le_ofNat (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hinv_le : Real.inv (Real.ofNat ((j + 2) * N ^ (j + 2))) ≤ Real.inv (Real.ofNat (N ^ (j + 2))) := by
        have hNj2p : (0 : Real) < Real.ofNat (N ^ (j + 2)) := Real.ofNat_pos (Nat.pow_pos hNpos)
        have h1 := Real.mul_le_mul_of_nonneg_right hge1 (Real.le_of_lt (Real.inv_pos hden_pos))
        rw [Real.mul_inv_cancel hden_ne] at h1
        have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_of_lt (Real.inv_pos hNj2p))
        rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat (N ^ (j + 2)))), Real.mul_inv_cancel hNj2ne,
            Real.one_mul, Real.mul_one] at h2; exact h2
      have hstep2 := Real.le_trans hmul (Real.mul_le_mul_of_nonneg_left hinv_le (Real.ofNat_nonneg _))
      have heq2 : Real.ofNat (2 ^ (j + 2) * N ^ (j + 1)) * Real.inv (Real.ofNat (N ^ (j + 2))) =
          Real.ofNat (2 ^ (j + 2)) * Real.inv (Real.ofNat N) := by
        have hmul_eq : Real.ofNat (2 ^ (j + 2) * N ^ (j + 1)) =
            (Real.ofNat (2 ^ (j + 2)) * Real.inv (Real.ofNat N)) * Real.ofNat (N ^ (j + 2)) := by
          rw [Real.ofNat_mul, Nat.pow_succ N (j + 1), Real.ofNat_mul,
              Real.mul_assoc (Real.ofNat (2 ^ (j + 2))),
              Real.mul_comm (Real.ofNat (N ^ (j + 1))) (Real.ofNat N),
              ← Real.mul_assoc (Real.inv (Real.ofNat N)),
              Real.mul_comm (Real.inv (Real.ofNat N)), Real.mul_inv_cancel hNne, Real.one_mul]
        rw [hmul_eq, Real.mul_assoc, Real.mul_inv_cancel hNj2ne, Real.mul_one]
      rw [← heq2]; exact hstep2
    have hinvN : Real.inv (Real.ofNat N) ≤ Real.inv (Real.ofNat N0) := by
      have hN0p : (0 : Real) < Real.ofNat N0 := Real.ofNat_pos hN0pos
      have hN0ne : Real.ofNat N0 ≠ 0 := fun h => by rw [h] at hN0p; exact Real.lt_irrefl 0 hN0p
      have h1 := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat hN) (Real.le_of_lt (Real.inv_pos hNp))
      rw [Real.mul_inv_cancel hNne] at h1
      have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_of_lt (Real.inv_pos hN0p))
      rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat N0)), Real.mul_inv_cancel hN0ne,
          Real.one_mul, Real.mul_one] at h2; exact h2
    have hlt : Real.ofNat (2 ^ (j + 2)) * Real.inv (Real.ofNat N) < ε := by
      have h1 := Real.mul_le_mul_of_nonneg_left hinvN (Real.le_of_lt hCpos)
      have h2 := Real.mul_lt_mul_of_pos_left hN0 hCpos
      have hCne : Real.ofNat (2 ^ (j + 2)) ≠ 0 := fun h => by rw [h] at hCpos; exact Real.lt_irrefl 0 hCpos
      rw [Real.div_eq_mul_inv, Real.one_mul, Real.mul_comm (Real.ofNat (2 ^ (j + 2))) (ε / _),
          Real.div_mul_cancel hCne] at h2
      exact Real.lt_of_le_of_lt h1 h2
    exact Real.lt_of_le_of_lt hstep1 hlt

theorem Real.tendsto_sub {f g : Nat → Real} {L M : Real}
    (hf : Real.Tendsto f L) (hg : Real.Tendsto g M) :
    Real.Tendsto (fun n => f n - g n) (L - M) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (Real.half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (Real.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f n - g n) - (L - M) = (f n - L) + -(g n - M) := by
    simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
    rw [Real.add_assoc (f n) (-g n), ← Real.add_assoc (-g n) (-L),
        Real.add_comm (-g n) (-L), Real.add_assoc (-L) (-g n), ← Real.add_assoc]
  rw [heq]
  have h2' : Real.abs (-(g n - M)) < ε / 2 := by rw [Real.abs_neg]; exact h2
  have hsum := Real.add_lt_add h1 h2'; rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Real.abs_add_le _ _) hsum

/-- Exact 1D Beta Riemann sum: `1/N * ∑_{a=0}^{N-1} (1 - a/N)^n (a/N)^j → n! j! / (n + j + 1)!`. -/
theorem betaSum_tendsto (n j : Nat) :
    Real.Tendsto
      (fun N => (1 / Real.ofNat N) * rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j))
      (Real.ofNat (fact n * fact j) / Real.ofNat (fact (n + j + 1))) := by
  induction n generalizing j with
  | zero =>
    have hfun : (fun N => (1 / Real.ofNat N) * rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ 0 * (Real.ofNat a / Real.ofNat N) ^ j)) =
        (fun N => (1 / Real.ofNat N) * rsum N (fun a => (Real.ofNat a / Real.ofNat N) ^ j)) := by
      funext N; congr 1; congr 1; funext a; exact Real.one_mul _
    have hlim : Real.ofNat (fact 0 * fact j) / Real.ofNat (fact (0 + j + 1)) = 1 / Real.ofNat (j + 1) := by
      have hf0 : fact 0 = 1 := rfl
      have hfj : fact (0 + j + 1) = (j + 1) * fact j := by simp only [Nat.zero_add, fact]
      rw [hf0, Nat.one_mul, hfj, Real.ofNat_mul]
      have hfj_ne : Real.ofNat (fact j) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (fact_pos j); rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hj1_ne : Real.ofNat (j + 1) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (Nat.succ_pos j); rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hden_ne : Real.ofNat (j + 1) * Real.ofNat (fact j) ≠ 0 := fun h => by
        rcases Real.mul_eq_zero h with h1 | h2
        · exact hj1_ne h1
        · exact hfj_ne h2
      have h1 : (1 / Real.ofNat (j + 1)) * (Real.ofNat (j + 1) * Real.ofNat (fact j)) = Real.ofNat (fact j) := by
        rw [← Real.mul_assoc, Real.div_mul_cancel hj1_ne, Real.one_mul]
      have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (j + 1) * Real.ofNat (fact j))) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one] at h2
      exact h2.symm
    rw [hfun, hlim]; exact polySum_tendsto j
  | succ n ih =>
    have hfun : (fun N => (1 / Real.ofNat N) * rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ (n + 1) * (Real.ofNat a / Real.ofNat N) ^ j)) =
        (fun N => (1 / Real.ofNat N) * rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j) -
                  (1 / Real.ofNat N) * rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ (j + 1))) := by
      funext N
      rw [← Real.mul_sub, ← rsum_sub]
      congr 1; congr 1; funext a
      have hp1 : (1 - Real.ofNat a / Real.ofNat N) ^ (n + 1) =
          (1 - Real.ofNat a / Real.ofNat N) * (1 - Real.ofNat a / Real.ofNat N) ^ n := rfl
      have hp2 : (Real.ofNat a / Real.ofNat N) ^ (j + 1) =
          (Real.ofNat a / Real.ofNat N) * (Real.ofNat a / Real.ofNat N) ^ j := rfl
      rw [hp1, hp2, Real.sub_mul, Real.one_mul, Real.sub_mul]
      congr 1
      rw [Real.mul_comm (Real.ofNat a / Real.ofNat N) ((1 - Real.ofNat a / Real.ofNat N) ^ n),
          Real.mul_assoc]
    have hlim : Real.ofNat (fact n * fact j) / Real.ofNat (fact (n + j + 1)) -
        Real.ofNat (fact n * fact (j + 1)) / Real.ofNat (fact (n + (j + 1) + 1)) =
        Real.ofNat (fact (n + 1) * fact j) / Real.ofNat (fact (n + 1 + j + 1)) := by
      have hidx : n + (j + 1) + 1 = n + 1 + j + 1 := by omega
      have hden_eq : fact (n + 1 + j + 1) = (n + j + 2) * fact (n + j + 1) := by
        have : n + 1 + j + 1 = (n + j + 1) + 1 := by omega
        rw [this]; rfl
      have hden_ne : Real.ofNat (fact (n + 1 + j + 1)) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (fact_pos (n + 1 + j + 1)); rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hden1_ne : Real.ofNat (fact (n + j + 1)) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (fact_pos (n + j + 1)); rw [h] at hp; exact Real.lt_irrefl 0 hp
      rw [hidx]
      have hmul : (Real.ofNat (fact n * fact j) / Real.ofNat (fact (n + j + 1)) -
          Real.ofNat (fact n * fact (j + 1)) / Real.ofNat (fact (n + 1 + j + 1))) *
          Real.ofNat (fact (n + 1 + j + 1)) = Real.ofNat (fact (n + 1) * fact j) := by
        rw [Real.sub_mul, Real.div_mul_cancel hden_ne, hden_eq,
            Real.ofNat_mul (n + j + 2) (fact (n + j + 1)),
            Real.mul_comm (Real.ofNat (n + j + 2)) (Real.ofNat (fact (n + j + 1))),
            ← Real.mul_assoc, Real.div_mul_cancel hden1_ne, ← Real.ofNat_mul]
        have hnat : (fact n * fact j) * (n + j + 2) = fact (n + 1) * fact j + fact n * fact (j + 1) := by
          have hf1 : fact (n + 1) = (n + 1) * fact n := rfl
          have hf2 : fact (j + 1) = (j + 1) * fact j := rfl
          rw [hf1, hf2]
          have h1 : (fact n * fact j) * (n + j + 2) = (n + 1 + (j + 1)) * (fact n * fact j) := by
            rw [Nat.mul_comm]; exact congrArg (· * (fact n * fact j)) (by omega)
          rw [h1, Nat.add_mul, Nat.mul_assoc (n + 1), ← Nat.mul_assoc (j + 1),
              Nat.mul_comm (j + 1) (fact n), Nat.mul_assoc]
        rw [hnat, Real.ofNat_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
      have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (fact (n + 1 + j + 1)))) hmul
      rw [Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one] at h2
      exact h2
    rw [hfun, ← hlim]
    exact Real.tendsto_sub (ih j) (ih (j + 1))

theorem exp2piI_pow (θ : Real) (k : Nat) : (exp2piI θ) ^ k = exp2piI (Real.ofNat k * θ) := by
  induction k with
  | zero =>
    change (1 : Complex) = exp2piI (0 * θ)
    rw [Real.zero_mul]; exact exp2piI_zero.symm
  | succ k ih =>
    change exp2piI θ * (exp2piI θ) ^ k = exp2piI (Real.ofNat (k + 1) * θ)
    rw [ih, ← exp2piI_add, Real.ofNat_add, Real.right_distrib, Real.add_comm]
    congr 1; congr 1
    change θ = 1 * θ; exact (Real.one_mul θ).symm

theorem exp2piI_mul_conj_self (θ : Real) : exp2piI θ * (exp2piI θ).conj = 1 := by
  rw [Complex.mul_conj_eq_normSq, exp2piI_normSq]; rfl

theorem exp2piI_pow_mul_conj_pow (θ : Real) (j k : Nat) :
    (exp2piI θ) ^ j * (exp2piI θ).conj ^ k =
      if k ≤ j then (exp2piI θ) ^ (j - k) else ((exp2piI θ) ^ (k - j)).conj := by
  have hcancel : ∀ m : Nat, (exp2piI θ) ^ m * (exp2piI θ).conj ^ m = 1 := by
    intro m; induction m with
    | zero => exact Complex.mul_one 1
    | succ m ih =>
      change (exp2piI θ * (exp2piI θ) ^ m) * ((exp2piI θ).conj * (exp2piI θ).conj ^ m) = 1
      calc (exp2piI θ * (exp2piI θ) ^ m) * ((exp2piI θ).conj * (exp2piI θ).conj ^ m)
          = (exp2piI θ * (exp2piI θ).conj) * ((exp2piI θ) ^ m * (exp2piI θ).conj ^ m) := by
            rw [Complex.mul_assoc, ← Complex.mul_assoc ((exp2piI θ) ^ m),
                Complex.mul_comm ((exp2piI θ) ^ m), Complex.mul_assoc (exp2piI θ).conj, ← Complex.mul_assoc]
        _ = 1 * 1 := by rw [exp2piI_mul_conj_self, ih]
        _ = 1 := Complex.mul_one 1
  split
  · rename_i hkj
    have hsplit : j = (j - k) + k := (Nat.sub_add_cancel hkj).symm
    have hl : (exp2piI θ) ^ j = (exp2piI θ) ^ (j - k) * (exp2piI θ) ^ k := by
      rw [← Complex.pow_add, ← hsplit]
    rw [hl, Complex.mul_assoc, hcancel k, Complex.mul_one]
  · rename_i hnot
    have hjk : j ≤ k := by omega
    have hsplit : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
    have hl : (exp2piI θ).conj ^ k = (exp2piI θ).conj ^ (k - j) * (exp2piI θ).conj ^ j := by
      rw [← Complex.pow_add, ← hsplit]
    rw [hl, Complex.mul_comm ((exp2piI θ).conj ^ (k - j)),
        ← Complex.mul_assoc, hcancel j, Complex.one_mul, Complex.conj_pow]

/-- Exact monomial disk integral:
`∫_𝔻 (1 - |w|²)^n w^j w̄^k dA(w) = δ_{j,k} · n! j! / (n + j + 1)!`. -/
theorem hasDiskIntegral_monomial (n j k : Nat) :
    HasDiskIntegral
      (fun w => Complex.ofReal ((ν w) ^ n) * w ^ j * w.conj ^ k)
      (if j = k then Complex.ofReal (Real.ofNat (fact n * fact j) / Real.ofNat (fact (n + j + 1))) else 0) := by
  have hpolar_val : ∀ (t θ : Real), 0 ≤ t →
      Complex.ofReal ((ν (polarMap t θ)) ^ n) * (polarMap t θ) ^ j * (polarMap t θ).conj ^ k =
      Complex.ofReal ((1 - t) ^ n * (Real.sqrt t) ^ (j + k)) * ((exp2piI θ) ^ j * (exp2piI θ).conj ^ k) := by
    intro t θ ht
    have hν : ν (polarMap t θ) = 1 - t := by
      unfold ν polarMap
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.sqrt_sq ht, exp2piI_normSq, Real.mul_one]
    have hpow1 : (polarMap t θ) ^ j = Complex.ofReal ((Real.sqrt t) ^ j) * (exp2piI θ) ^ j := by
      unfold polarMap; rw [Complex.mul_pow, Complex.ofReal_pow]
    have hpow2 : (polarMap t θ).conj ^ k = Complex.ofReal ((Real.sqrt t) ^ k) * (exp2piI θ).conj ^ k := by
      unfold polarMap
      rw [Complex.conj_mul, Complex.conj_ofReal, Complex.mul_pow, Complex.ofReal_pow]
    rw [hν, hpow1, hpow2]
    have hsq_add : (Real.sqrt t) ^ (j + k) = (Real.sqrt t) ^ j * (Real.sqrt t) ^ k :=
      Real.pow_add (Real.sqrt t) j k
    rw [hsq_add, Complex.ofReal_mul, Complex.ofReal_mul]
    calc Complex.ofReal ((1 - t) ^ n) * (Complex.ofReal ((Real.sqrt t) ^ j) * (exp2piI θ) ^ j) *
          (Complex.ofReal ((Real.sqrt t) ^ k) * (exp2piI θ).conj ^ k)
        = Complex.ofReal ((1 - t) ^ n) * Complex.ofReal ((Real.sqrt t) ^ j) *
          ((exp2piI θ) ^ j * Complex.ofReal ((Real.sqrt t) ^ k)) * (exp2piI θ).conj ^ k := by
          rw [← Complex.mul_assoc (Complex.ofReal ((1 - t) ^ n)),
              ← Complex.mul_assoc (Complex.ofReal ((1 - t) ^ n) * Complex.ofReal ((Real.sqrt t) ^ j) * (exp2piI θ) ^ j),
              Complex.mul_assoc (Complex.ofReal ((1 - t) ^ n) * Complex.ofReal ((Real.sqrt t) ^ j))]
      _ = Complex.ofReal ((1 - t) ^ n) * Complex.ofReal ((Real.sqrt t) ^ j) *
          (Complex.ofReal ((Real.sqrt t) ^ k) * (exp2piI θ) ^ j) * (exp2piI θ).conj ^ k := by
          rw [Complex.mul_comm ((exp2piI θ) ^ j) (Complex.ofReal ((Real.sqrt t) ^ k))]
      _ = Complex.ofReal ((1 - t) ^ n) * (Complex.ofReal ((Real.sqrt t) ^ j) * Complex.ofReal ((Real.sqrt t) ^ k)) *
          ((exp2piI θ) ^ j * (exp2piI θ).conj ^ k) := by
          rw [← Complex.mul_assoc (Complex.ofReal ((1 - t) ^ n) * Complex.ofReal ((Real.sqrt t) ^ j)),
              Complex.mul_assoc (Complex.ofReal ((1 - t) ^ n)) (Complex.ofReal ((Real.sqrt t) ^ j)),
              Complex.mul_assoc _ ((exp2piI θ) ^ j)]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hdisk : ∀ N : Nat, 0 < N →
        diskSum (fun w => Complex.ofReal ((ν w) ^ n) * w ^ j * w.conj ^ j) N =
        Complex.ofReal ((1 / Real.ofNat N) * rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j)) := by
      intro N hN
      unfold diskSum
      have hNp : (0 : Real) < Real.ofNat N := Real.ofNat_pos hN
      have hNne : Complex.ofNat N ≠ 0 := fun h => by
        have hre : Real.ofNat N = 0 := congrArg Complex.re h
        rw [hre] at hNp; exact Real.lt_irrefl 0 hNp
      have hinner : ∀ a : Nat, csum N (fun b =>
          Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ j) =
          Complex.ofNat N * Complex.ofReal ((1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j) := by
        intro a
        have ht0 : 0 ≤ Real.ofNat a / Real.ofNat N := Real.div_nonneg (Real.ofNat_nonneg a) hNp
        have hterm : ∀ b : Nat,
            Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ j =
            Complex.ofReal ((1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j) := fun b => by
          rw [hpolar_val _ _ ht0, exp2piI_pow_mul_conj_pow]
          simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]
          change _ * 1 = _
          rw [Complex.mul_one]
          congr 1; congr 1
          -- `(√t)^(j + j) = t^j`
          have hsq : ∀ m : Nat, (Real.sqrt (Real.ofNat a / Real.ofNat N)) ^ (m + m) = (Real.ofNat a / Real.ofNat N) ^ m := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              have hidx : (m + 1) + (m + 1) = (m + m) + 2 := by omega
              rw [hidx, Real.pow_add, ihm]
              change (Real.ofNat a / Real.ofNat N) ^ m * (Real.sqrt _ * (Real.sqrt _ * 1)) =
                (Real.ofNat a / Real.ofNat N) * (Real.ofNat a / Real.ofNat N) ^ m
              rw [Real.mul_one, Real.sqrt_sq ht0, Real.mul_comm]
          exact hsq j
        have hfun : (fun b =>
            Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ j) =
            (fun _ => Complex.ofReal ((1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j)) :=
          funext hterm
        rw [hfun]
        have hcs : ∀ (K : Nat) (x : Complex), csum K (fun _ => x) = Complex.ofNat K * x := by
          intro K x; induction K with
          | zero => simp [csum]; exact (Complex.zero_mul x).symm
          | succ K ih =>
            simp only [csum, ih]; unfold Complex.ofNat
            rw [Real.ofNat_add, Complex.ofReal_add, Complex.right_distrib]
            change Complex.ofReal (Real.ofNat K) * x + x = Complex.ofReal (Real.ofNat K) * x + 1 * x
            rw [Complex.one_mul]
        exact hcs N _
      have houter : csum N (fun a => csum N (fun b =>
          Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ j)) =
          Complex.ofNat N * Complex.ofReal (rsum N (fun a => (1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j)) := by
        have h1 : (fun a => csum N (fun b =>
            Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ j)) =
            (fun a => Complex.ofNat N * Complex.ofReal ((1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.ofNat a / Real.ofNat N) ^ j)) :=
          funext hinner
        rw [h1, ← csum_mul_left, ← Complex.ofReal_rsum]
      rw [houter]
      have hN2 : Complex.ofNat (N * N) = Complex.ofNat N * Complex.ofNat N := by
        unfold Complex.ofNat; rw [Real.ofNat_mul, Complex.ofReal_mul]
      rw [hN2]
      change (Complex.ofNat N * Complex.ofReal _) * (Complex.ofNat N * Complex.ofNat N).inv = _
      rw [Complex.inv_mul_inv hNne hNne, ← Complex.mul_assoc (Complex.ofNat N * _),
          Complex.mul_assoc (Complex.ofNat N), Complex.mul_comm _ (Complex.ofNat N).inv,
          ← Complex.mul_assoc (Complex.ofNat N).inv, Complex.mul_comm (Complex.ofNat N).inv,
          Complex.mul_inv_cancel hNne, Complex.one_mul, Complex.mul_comm]
      have hinvN : (Complex.ofNat N).inv = Complex.ofReal (1 / Real.ofNat N) := by
        have hNneR : Real.ofNat N ≠ 0 := fun h => by rw [h] at hNp; exact Real.lt_irrefl 0 hNp
        have h1 : Complex.ofNat N * Complex.ofReal (1 / Real.ofNat N) = 1 := by
          unfold Complex.ofNat; rw [← Complex.ofReal_mul, Real.div_eq_mul_inv, Real.one_mul, Real.mul_inv_cancel hNneR]; rfl
        have h2 := congrArg (fun t => (Complex.ofNat N).inv * t) h1
        rw [← Complex.mul_assoc, Complex.mul_comm (Complex.ofNat N).inv, Complex.mul_inv_cancel hNne,
            Complex.one_mul, Complex.mul_one] at h2
        exact h2.symm
      rw [hinvN, ← Complex.ofReal_mul]
    have ht := Complex.tendsto_ofReal (betaSum_tendsto n j)
    intro ε hε
    obtain ⟨N0, hN0⟩ := ht ε hε
    refine ⟨max N0 1, fun N hN => ?_⟩
    rw [hdisk N (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right _ _) hN))]
    exact hN0 N (Nat.le_trans (Nat.le_max_left _ _) hN)
  · simp only [hjk, ↓reduceIte]
    -- For `N > j + k`, every inner sum over `b` vanishes by `exp2piI_orthogonality`!
    intro ε hε
    refine ⟨j + k + 1, fun N hN => ?_⟩
    have hNpos : 0 < N := by omega
    have hNp : (0 : Real) < Real.ofNat N := Real.ofNat_pos hNpos
    have hzero : diskSum (fun w => Complex.ofReal ((ν w) ^ n) * w ^ j * w.conj ^ k) N = 0 := by
      unfold diskSum
      have hinner : ∀ a : Nat, csum N (fun b =>
          Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ k) = 0 := by
        intro a
        have ht0 : 0 ≤ Real.ofNat a / Real.ofNat N := Real.div_nonneg (Real.ofNat_nonneg a) hNp
        have h1 : (fun b =>
            Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ k) =
            (fun b => Complex.ofReal ((1 - Real.ofNat a / Real.ofNat N) ^ n * (Real.sqrt (Real.ofNat a / Real.ofNat N)) ^ (j + k)) *
              ((exp2piI (Real.ofNat b / Real.ofNat N)) ^ j * (exp2piI (Real.ofNat b / Real.ofNat N)).conj ^ k)) :=
          funext fun b => hpolar_val _ _ ht0
        rw [h1, ← csum_mul_left]
        have horth : csum N (fun b =>
            (exp2piI (Real.ofNat b / Real.ofNat N)) ^ j * (exp2piI (Real.ofNat b / Real.ofNat N)).conj ^ k) = 0 := by
          have h := exp2piI_orthogonality hNpos (j := j) (k := k) (by omega) (by omega)
          simp only [hjk, ↓reduceIte] at h; exact h
        rw [horth, Complex.mul_zero]
      have houter : csum N (fun a => csum N (fun b =>
          Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
          (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ k)) = 0 := by
        have h1 : (fun a => csum N (fun b =>
            Complex.ofReal ((ν (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))) ^ n) *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) ^ j *
            (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)).conj ^ k)) = (fun _ => 0) :=
          funext hinner
        rw [h1]
        have hcz : ∀ K : Nat, csum K (fun _ => (0 : Complex)) = 0 := by
          intro K; induction K with
          | zero => rfl
          | succ K ih => simp only [csum, ih, Complex.add_zero]
        exact hcz N
      rw [houter]; exact Complex.zero_mul _
    rw [hzero, Complex.sub_self, Complex.abs_zero]; exact hε

/-! #### Negative Binomial Expansion and Exact Bergman Moments -/

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih]
    have hgt : ∀ a b, a < b → choose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b => rfl
      | succ a iha =>
        intro b hb; cases b with
        | zero => omega
        | succ b => simp only [choose, iha b (by omega), iha (b + 1) (by omega)]
    rw [hgt n (n + 1) (Nat.lt_succ_self n)]

theorem choose_le_pow (m j : Nat) : choose (m + j) j ≤ (j + 1) ^ m := by
  induction m generalizing j with
  | zero => simp [choose_self]
  | succ m ihm =>
    induction j with
    | zero => simp [choose]
    | succ j ihj =>
      have hidx : (m + 1) + (j + 1) = (m + 1 + j) + 1 := by omega
      have hidx2 : m + 1 + j = m + (j + 1) := by omega
      rw [hidx]; simp only [choose]
      have h1 : choose (m + 1 + j) j ≤ (j + 1) ^ (m + 1) := ihj
      have h2 : choose (m + 1 + j) (j + 1) ≤ (j + 2) ^ m := by rw [hidx2]; exact ihm (j + 1)
      have h3 : (j + 1) ^ (m + 1) ≤ (j + 1) * (j + 2) ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left (j + 1) (Nat.pow_le_pow_left (Nat.le_succ (j + 1)) m)
      have h4 : (j + 1) * (j + 2) ^ m + (j + 2) ^ m = (j + 1 + 1) ^ (m + 1) := by
        have hjp : j + 1 + 1 = j + 2 := rfl
        rw [hjp, Nat.pow_succ, Nat.mul_comm ((j + 2) ^ m) (j + 2), Nat.succ_mul (j + 1)]
      omega

theorem Real.pow_le_pow_left {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := Real.le_trans hx hxy
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hxy (Real.pow_nonneg hx n))
      (Real.mul_le_mul_of_nonneg_left ih hy)

theorem Real.bernoulli_linear {c : Real} (hc : 0 ≤ c) (K : Nat) :
    1 + Real.ofNat K * c ≤ (1 + c) ^ K := by
  induction K with
  | zero =>
    change 1 + 0 * c ≤ 1; rw [Real.zero_mul, Real.add_zero]; exact Real.le_refl 1
  | succ K ih =>
    have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h1c : 0 ≤ 1 + c := by
      have := Real.add_le_add (Real.le_of_lt h01) hc
      rwa [Real.add_zero] at this
    have hmul := Real.mul_le_mul_of_nonneg_left ih h1c
    have hexp : (1 + c) * (1 + Real.ofNat K * c) = (1 + Real.ofNat (K + 1) * c) + Real.ofNat K * (c * c) := by
      rw [Real.left_distrib, Real.right_distrib, Real.right_distrib, Real.one_mul, Real.mul_one,
          Real.one_mul, Real.ofNat_add, Real.right_distrib,
          Real.mul_comm c (Real.ofNat K * c), Real.mul_assoc (Real.ofNat K) c c]
      change 1 + c + (Real.ofNat K * c + Real.ofNat K * (c * c)) =
        1 + (Real.ofNat K * c + 1 * c) + Real.ofNat K * (c * c)
      rw [Real.one_mul, Real.add_assoc 1 c, ← Real.add_assoc c (Real.ofNat K * c),
          Real.add_comm c (Real.ofNat K * c), ← Real.add_assoc 1]
    have hnn : 0 ≤ Real.ofNat K * (c * c) := Real.mul_nonneg (Real.ofNat_nonneg K) (Real.mul_nonneg hc hc)
    have hle : 1 + Real.ofNat (K + 1) * c ≤ (1 + Real.ofNat (K + 1) * c) + Real.ofNat K * (c * c) := by
      have := Real.add_le_add_left hnn (1 + Real.ofNat (K + 1) * c); rwa [Real.add_zero] at this
    rw [hexp] at hmul
    exact Real.le_trans hle hmul

theorem Real.bernoulli_quad {c : Real} (hc : 0 ≤ c) (K : Nat) :
    Real.ofNat (K * (K + 1)) * (c * c) ≤ 2 * (1 + c) ^ (K + 1) := by
  induction K with
  | zero =>
    change 0 * (c * c) ≤ 2 * (1 + c) ^ 1
    rw [Real.zero_mul]
    have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h02 : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h1c : 0 ≤ 1 + c := by
      have := Real.add_le_add (Real.le_of_lt h01) hc
      rwa [Real.add_zero] at this
    exact Real.mul_nonneg (Real.le_of_lt h02) (Real.pow_nonneg h1c 1)
  | succ K ih =>
    have h1c_pow : (1 + c) ^ (K + 2) = (1 + c) ^ (K + 1) + c * (1 + c) ^ (K + 1) := by
      change (1 + c) * (1 + c) ^ (K + 1) = _
      rw [Real.right_distrib, Real.one_mul]
    rw [h1c_pow, Real.left_distrib]
    have hlin : Real.ofNat (K + 1) * c ≤ (1 + c) ^ (K + 1) := by
      have h1 := Real.bernoulli_linear hc (K + 1)
      have h01 : (0 : Real) ≤ 1 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have h2 := Real.add_le_add_right h01 (Real.ofNat (K + 1) * c); rw [Real.zero_add] at h2
      exact Real.le_trans h2 h1
    have hterm2 : 2 * Real.ofNat (K + 1) * (c * c) ≤ 2 * (c * (1 + c) ^ (K + 1)) := by
      have h2pos : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      have h1 := Real.mul_le_mul_of_nonneg_left (Real.mul_le_mul_of_nonneg_left hlin hc) h2pos
      have heq : 2 * (c * (Real.ofNat (K + 1) * c)) = 2 * Real.ofNat (K + 1) * (c * c) := by
        rw [Real.mul_comm c (Real.ofNat (K + 1) * c), Real.mul_assoc (Real.ofNat (K + 1)) c c, ← Real.mul_assoc]
      rwa [heq] at h1
    have hsum := Real.add_le_add ih hterm2
    have hlhs : Real.ofNat (K * (K + 1)) * (c * c) + 2 * Real.ofNat (K + 1) * (c * c) =
        Real.ofNat ((K + 1) * (K + 2)) * (c * c) := by
      rw [← Real.right_distrib]
      congr 1
      have h2nat : (2 : Real) * Real.ofNat (K + 1) = Real.ofNat (2 * (K + 1)) := by
        rw [Real.ofNat_mul]; rfl
      rw [h2nat, ← Real.ofNat_add]
      congr 1
      have : K * (K + 1) + 2 * (K + 1) = (K + 2) * (K + 1) := (Nat.add_mul K 2 (K + 1)).symm
      rw [this, Nat.mul_comm]
    rwa [hlhs] at hsum

theorem Real.tendsto_mul {f g : Nat → Real} {L M : Real}
    (hf : Real.Tendsto f L) (hg : Real.Tendsto g M) :
    Real.Tendsto (fun n => f n * g n) (L * M) := by
  have h1pos : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  obtain ⟨N0, hN0⟩ := hf 1 h1pos
  have hB_pos : 0 < Real.abs L + 1 + Real.abs M + 1 := by
    have s1 := Real.add_lt_add_of_le_of_lt (Real.abs_nonneg L) h1pos; rw [Real.zero_add] at s1
    have s2 := Real.add_lt_add_of_le_of_lt (Real.abs_nonneg M) h1pos; rw [Real.zero_add] at s2
    have s3 := Real.add_lt_add s1 s2; rw [Real.add_zero] at s3
    rwa [← Real.add_assoc (Real.abs L + 1)] at s3
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf ((ε / 2) / (Real.abs L + 1 + Real.abs M + 1)) (Real.div_pos (Real.half_pos hε) hB_pos)
  obtain ⟨N2, hN2⟩ := hg ((ε / 2) / (Real.abs L + 1 + Real.abs M + 1)) (Real.div_pos (Real.half_pos hε) hB_pos)
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hfn_bound : Real.abs (f n) ≤ Real.abs L + 1 := by
    have htri := Real.abs_add_le (f n - L) L
    have heq : (f n - L) + L = f n := by
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
    rw [heq] at htri
    exact Real.le_trans htri (by rw [Real.add_comm]; exact Real.add_le_add_left (Real.le_of_lt (hN0 n hn0)) (Real.abs L))
  have hfn_leB : Real.abs (f n) ≤ Real.abs L + 1 + Real.abs M + 1 := by
    have hnn : 0 ≤ Real.abs M + 1 := Real.le_of_lt (by have := Real.add_lt_add_of_le_of_lt (Real.abs_nonneg M) h1pos; rwa [Real.zero_add] at this)
    have h1 := Real.add_le_add_left hnn (Real.abs L + 1); rw [Real.add_zero, ← Real.add_assoc] at h1
    exact Real.le_trans hfn_bound h1
  have hM_leB : Real.abs M ≤ Real.abs L + 1 + Real.abs M + 1 := by
    have h1 : 0 ≤ Real.abs L + 1 := Real.le_of_lt (by have := Real.add_lt_add_of_le_of_lt (Real.abs_nonneg L) h1pos; rwa [Real.zero_add] at this)
    have h2 := Real.add_le_add_right h1 (Real.abs M); rw [Real.zero_add] at h2
    have h3 := Real.add_le_add_left (Real.le_of_lt h1pos) (Real.abs L + 1 + Real.abs M); rw [Real.add_zero] at h3
    exact Real.le_trans h2 h3
  have hdecomp : f n * g n - L * M = f n * (g n - M) + (f n - L) * M := by
    rw [Real.mul_sub, Real.sub_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
    calc f n * g n + -(L * M)
        = f n * g n + ((-(f n * M) + f n * M) + -(L * M)) := by rw [Real.neg_add_cancel, Real.zero_add]
      _ = (f n * g n + -(f n * M)) + (f n * M + -(L * M)) := by
          rw [Real.add_assoc (f n * g n), ← Real.add_assoc (-(f n * M)), ← Real.add_assoc]
  have hBne : Real.abs L + 1 + Real.abs M + 1 ≠ 0 := fun h => by rw [h] at hB_pos; exact Real.lt_irrefl 0 hB_pos
  have hp1 : Real.abs (f n * (g n - M)) < ε / 2 := by
    rw [Real.abs_mul]
    have h1 := Real.mul_le_mul_of_nonneg_right hfn_leB (Real.abs_nonneg (g n - M))
    have h2 := Real.mul_lt_mul_of_pos_left (hN2 n hn2) hB_pos
    rw [Real.mul_comm (Real.abs L + 1 + Real.abs M + 1) (ε / 2 / _), Real.div_mul_cancel hBne] at h2
    exact Real.lt_of_le_of_lt h1 h2
  have hp2 : Real.abs ((f n - L) * M) < ε / 2 := by
    rw [Real.abs_mul, Real.mul_comm]
    have h1 := Real.mul_le_mul_of_nonneg_right hM_leB (Real.abs_nonneg (f n - L))
    have h2 := Real.mul_lt_mul_of_pos_left (hN1 n hn1) hB_pos
    rw [Real.mul_comm (Real.abs L + 1 + Real.abs M + 1) (ε / 2 / _), Real.div_mul_cancel hBne] at h2
    exact Real.lt_of_le_of_lt h1 h2
  rw [hdecomp]
  have hsum := Real.add_lt_add hp1 hp2; rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Real.abs_add_le _ _) hsum

/-- For `0 ≤ r < 1` and any `m : Nat`, `(K + 1)^m * r^K → 0` as `K → ∞`. -/
theorem Real.tendsto_poly_mul_pow {r : Real} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : Nat) :
    Real.Tendsto (fun K => Real.ofNat ((K + 1) ^ m) * r ^ K) 0 := by
  have hbase1 : ∀ s : Real, 0 ≤ s → s < 1 → Real.Tendsto (fun K => Real.ofNat (K + 1) * s ^ K) 0 := by
    intro s hs0 hs1
    rcases Real.lt_trichotomy s 0 with hlt | heq | hpos
    · exfalso; exact Real.lt_irrefl 0 (Real.lt_of_le_of_lt hs0 hlt)
    · subst heq
      intro ε hε
      refine ⟨1, fun K hK => ?_⟩
      cases K with
      | zero => omega
      | succ K =>
        have hz : (0 : Real) ^ (K + 1) = 0 := Real.zero_mul _
        dsimp only []; rw [hz, Real.mul_zero, Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε
    · -- `0 < s < 1`: let `c = (1 - s) / s > 0`, so `1 + c = 1 / s`
      have h1ms : 0 < 1 - s := by
        have := Real.add_lt_add_right hs1 (-s); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
      let c := (1 - s) / s
      have hc : 0 < c := Real.div_pos h1ms hpos
      have hsne : s ≠ 0 := fun h => by rw [h] at hpos; exact Real.lt_irrefl 0 hpos
      have h1c_eq : 1 + c = Real.inv s := by
        have hmul : (1 + c) * s = 1 := by
          rw [Real.right_distrib, Real.one_mul, Real.div_mul_cancel hsne,
              Real.sub_eq_add_neg, Real.add_comm 1 (-s), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
        have h2 := congrArg (fun t => t * Real.inv s) hmul
        rw [Real.mul_assoc, Real.mul_inv_cancel hsne, Real.mul_one, Real.one_mul] at h2; exact h2
      have hpow_inv : ∀ K : Nat, (1 + c) ^ K * s ^ K = 1 := by
        intro K; induction K with
        | zero => exact Real.mul_one 1
        | succ K ihK =>
          change ((1 + c) * (1 + c) ^ K) * (s * s ^ K) = 1
          calc ((1 + c) * (1 + c) ^ K) * (s * s ^ K)
              = ((1 + c) * s) * ((1 + c) ^ K * s ^ K) := by
                rw [Real.mul_assoc, ← Real.mul_assoc ((1 + c) ^ K), Real.mul_comm ((1 + c) ^ K) s,
                    Real.mul_assoc s, ← Real.mul_assoc]
            _ = 1 * 1 := by rw [ihK, h1c_eq, Real.mul_comm (Real.inv s) s, Real.mul_inv_cancel hsne]
            _ = 1 := Real.mul_one 1
      -- For `K ≥ 1`: `K * (K + 1) * c^2 * s^(K + 1) ≤ 2`, so `(K + 1) * s^K ≤ 2 / (K * c^2 * s)`
      intro ε hε
      have hCpos : 0 < 2 / (c * c * s) :=
        Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.mul_pos (Real.mul_pos hc hc) hpos)
      obtain ⟨N0, hN0pos, hN0⟩ := Real.exists_nat_inv_lt (Real.div_pos hε hCpos)
      refine ⟨N0, fun K hK => ?_⟩
      have hKpos : 0 < K := Nat.lt_of_lt_of_le hN0pos hK
      have hKp : (0 : Real) < Real.ofNat K := Real.ofNat_pos hKpos
      have hKne : Real.ofNat K ≠ 0 := fun h => by rw [h] at hKp; exact Real.lt_irrefl 0 hKp
      have hbq := Real.bernoulli_quad (Real.le_of_lt hc) K
      have hsK1_nn : 0 ≤ s ^ (K + 1) := Real.pow_nonneg (Real.le_of_lt hpos) (K + 1)
      have h1 := Real.mul_le_mul_of_nonneg_right hbq hsK1_nn
      rw [Real.mul_assoc 2 ((1 + c) ^ (K + 1)), hpow_inv (K + 1), Real.mul_one] at h1
      have hden_pos : 0 < Real.ofNat K * (c * c * s) := Real.mul_pos hKp (Real.mul_pos (Real.mul_pos hc hc) hpos)
      have hden_ne : Real.ofNat K * (c * c * s) ≠ 0 := fun h => by rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
      have hlhs_eq : Real.ofNat (K * (K + 1)) * (c * c) * s ^ (K + 1) =
          (Real.ofNat (K + 1) * s ^ K) * (Real.ofNat K * (c * c * s)) := by
        have hsp : s ^ (K + 1) = s * s ^ K := rfl
        rw [Real.ofNat_mul, hsp]
        rw [Real.mul_comm (Real.ofNat K) (Real.ofNat (K + 1)),
            Real.mul_assoc (Real.ofNat (K + 1)) (Real.ofNat K),
            Real.mul_assoc (Real.ofNat (K + 1)) (Real.ofNat K * (c * c)),
            Real.mul_comm s (s ^ K), ← Real.mul_assoc (Real.ofNat K * (c * c)) (s ^ K) s,
            Real.mul_comm (Real.ofNat K * (c * c)) (s ^ K),
            Real.mul_assoc (s ^ K) (Real.ofNat K * (c * c)) s,
            ← Real.mul_assoc (Real.ofNat (K + 1)) (s ^ K),
            Real.mul_assoc (Real.ofNat K) (c * c) s]
      rw [hlhs_eq] at h1
      have hbound : Real.ofNat (K + 1) * s ^ K ≤ (2 / (c * c * s)) * Real.inv (Real.ofNat K) := by
        have h2 := Real.mul_le_mul_of_nonneg_right h1 (Real.le_of_lt (Real.inv_pos hden_pos))
        rw [Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one] at h2
        have hrhs_eq : 2 * Real.inv (Real.ofNat K * (c * c * s)) = (2 / (c * c * s)) * Real.inv (Real.ofNat K) := by
          have hccs_ne : c * c * s ≠ 0 := fun h => by
            have hp := Real.mul_pos (Real.mul_pos hc hc) hpos; rw [h] at hp; exact Real.lt_irrefl 0 hp
          have hinv_split : Real.inv (Real.ofNat K * (c * c * s)) = Real.inv (c * c * s) * Real.inv (Real.ofNat K) := by
            have hprod : (Real.ofNat K * (c * c * s)) * (Real.inv (c * c * s) * Real.inv (Real.ofNat K)) = 1 := by
              rw [Real.mul_assoc (Real.ofNat K), ← Real.mul_assoc (c * c * s),
                  Real.mul_inv_cancel hccs_ne, Real.one_mul, Real.mul_inv_cancel hKne]
            have h3 := congrArg (fun t => Real.inv (Real.ofNat K * (c * c * s)) * t) hprod
            rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat K * (c * c * s))),
                Real.mul_inv_cancel hden_ne, Real.one_mul, Real.mul_one] at h3; exact h3.symm
          rw [hinv_split, Real.div_eq_mul_inv, ← Real.mul_assoc 2]
        rwa [hrhs_eq] at h2
      have hinvK : Real.inv (Real.ofNat K) ≤ Real.inv (Real.ofNat N0) := by
        have hN0p : (0 : Real) < Real.ofNat N0 := Real.ofNat_pos hN0pos
        have hN0ne : Real.ofNat N0 ≠ 0 := fun h => by rw [h] at hN0p; exact Real.lt_irrefl 0 hN0p
        have h2 := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat hK) (Real.le_of_lt (Real.inv_pos hKp))
        rw [Real.mul_inv_cancel hKne] at h2
        have h3 := Real.mul_le_mul_of_nonneg_left h2 (Real.le_of_lt (Real.inv_pos hN0p))
        rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat N0)), Real.mul_inv_cancel hN0ne,
            Real.one_mul, Real.mul_one] at h3; exact h3
      have hCne : 2 / (c * c * s) ≠ 0 := fun h => by rw [h] at hCpos; exact Real.lt_irrefl 0 hCpos
      have hlt : (2 / (c * c * s)) * Real.inv (Real.ofNat K) < ε := by
        have h2 := Real.mul_le_mul_of_nonneg_left hinvK (Real.le_of_lt hCpos)
        have h3 := Real.mul_lt_mul_of_pos_left hN0 hCpos
        rw [Real.div_eq_mul_inv 1, Real.one_mul, Real.mul_comm (2 / (c * c * s)) (ε / _),
            Real.div_mul_cancel hCne] at h3
        exact Real.lt_of_le_of_lt h2 h3
      have hnn : 0 ≤ Real.ofNat (K + 1) * s ^ K :=
        Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg (Real.le_of_lt hpos) K)
      dsimp only []
      rw [Real.sub_zero, Real.abs_of_nonneg hnn]
      exact Real.lt_of_le_of_lt hbound hlt
  induction m generalizing r with
  | zero =>
    intro ε hε
    obtain ⟨N, hN⟩ := hbase1 r hr0 hr1 ε hε
    refine ⟨N, fun K hK => ?_⟩
    have h1 := hN K hK
    have hnn0 : 0 ≤ Real.ofNat ((K + 1) ^ 0) * r ^ K :=
      Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg hr0 K)
    have hnn1 : 0 ≤ Real.ofNat (K + 1) * r ^ K :=
      Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg hr0 K)
    dsimp only [] at h1 ⊢
    rw [Real.sub_zero, Real.abs_of_nonneg hnn0]
    rw [Real.sub_zero, Real.abs_of_nonneg hnn1] at h1
    have hle : Real.ofNat ((K + 1) ^ 0) * r ^ K ≤ Real.ofNat (K + 1) * r ^ K :=
      Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (Nat.succ_pos K)) (Real.pow_nonneg hr0 K)
    exact Real.lt_of_le_of_lt hle h1
  | succ m ihm =>
    let s := Real.sqrt r
    have hs0 : 0 ≤ s := Real.sqrt_nonneg r
    have hs1 : s < 1 := by
      have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      apply Classical.byContradiction; intro hge
      have hle := Real.not_lt.mp hge
      have h1 := Real.mul_le_mul_of_nonneg_right hle (Real.le_of_lt h01)
      have h2 := Real.mul_le_mul_of_nonneg_left hle hs0
      have h3 := Real.le_trans h1 h2
      rw [Real.one_mul, Real.sqrt_sq hr0] at h3
      exact Real.lt_irrefl 1 (Real.lt_of_le_of_lt h3 hr1)
    have hmul := Real.tendsto_mul (ihm hs0 hs1) (hbase1 s hs0 hs1)
    rw [Real.mul_zero] at hmul
    have hfun : (fun K => Real.ofNat ((K + 1) ^ (m + 1)) * r ^ K) =
        (fun K => (Real.ofNat ((K + 1) ^ m) * s ^ K) * (Real.ofNat (K + 1) * s ^ K)) := by
      funext K
      have hrK : r ^ K = s ^ K * s ^ K := by
        induction K with
        | zero => exact (Real.mul_one 1).symm
        | succ K ihK =>
          change r * r ^ K = (s * s ^ K) * (s * s ^ K)
          rw [ihK, ← Real.sqrt_sq hr0]
          calc s * s * (s ^ K * s ^ K)
              = s * (s * s ^ K) * s ^ K := by rw [Real.mul_assoc, ← Real.mul_assoc s (s ^ K), ← Real.mul_assoc]
            _ = s * (s ^ K * s) * s ^ K := by rw [Real.mul_comm s (s ^ K)]
            _ = (s * s ^ K) * (s * s ^ K) := by rw [← Real.mul_assoc s (s ^ K), Real.mul_assoc (s * s ^ K)]
      rw [Nat.pow_succ, Real.ofNat_mul, hrK]
      calc Real.ofNat ((K + 1) ^ m) * Real.ofNat (K + 1) * (s ^ K * s ^ K)
          = Real.ofNat ((K + 1) ^ m) * (Real.ofNat (K + 1) * s ^ K) * s ^ K := by
            rw [Real.mul_assoc (Real.ofNat ((K + 1) ^ m)), ← Real.mul_assoc (Real.ofNat (K + 1)), ← Real.mul_assoc]
        _ = Real.ofNat ((K + 1) ^ m) * (s ^ K * Real.ofNat (K + 1)) * s ^ K := by
            rw [Real.mul_comm (Real.ofNat (K + 1)) (s ^ K)]
        _ = (Real.ofNat ((K + 1) ^ m) * s ^ K) * (Real.ofNat (K + 1) * s ^ K) := by
            rw [← Real.mul_assoc (Real.ofNat ((K + 1) ^ m)), Real.mul_assoc (Real.ofNat ((K + 1) ^ m) * s ^ K)]
    rw [hfun]; exact hmul

/-- Negative binomial partial sum `∑_{j=0}^{K-1} C(m + j, j) u^j`. -/
def nbSum (m K : Nat) (u : Complex) : Complex :=
  csum K (fun j => Complex.ofNat (choose (m + j) j) * u ^ j)

theorem nbSum_one_sub_zero (K : Nat) (u : Complex) :
    (1 - u) * nbSum 0 K u = 1 - u ^ K := by
  induction K with
  | zero =>
    unfold nbSum; simp only [csum, Complex.mul_zero]
    change 0 = 1 - 1; exact (Complex.sub_self 1).symm
  | succ K ih =>
    unfold nbSum at ih ⊢
    rw [csum, Complex.left_distrib, ih, Nat.zero_add, choose_self]
    have h1 : Complex.ofNat 1 * u ^ K = u ^ K := Complex.one_mul (u ^ K)
    rw [h1, Complex.sub_mul, Complex.one_mul]
    change (1 - u ^ K) + (u ^ K - u * u ^ K) = 1 - u * u ^ K
    simp only [Complex.sub_eq_add_neg]
    rw [Complex.add_assoc 1 (-(u ^ K)), ← Complex.add_assoc (-(u ^ K)) (u ^ K),
        Complex.neg_add_cancel, Complex.zero_add]

theorem nbSum_one_sub_succ (m K : Nat) (u : Complex) :
    (1 - u) * nbSum (m + 1) (K + 1) u =
      nbSum m (K + 1) u - Complex.ofNat (choose (m + 1 + K) K) * u ^ (K + 1) := by
  induction K with
  | zero =>
    unfold nbSum; simp only [csum, Complex.zero_add, Nat.add_zero, choose]
    have h1 : Complex.ofNat 1 * u ^ 0 = 1 := Complex.mul_one 1
    have h1u : Complex.ofNat 1 * u = u := Complex.one_mul u
    have hu1 : u ^ 1 = u := Complex.mul_one u
    rw [h1, hu1, h1u, Complex.mul_one]
  | succ K ih =>
    unfold nbSum at ih ⊢
    rw [csum, Complex.left_distrib, ih]
    -- Expand `(1 - u) * C(m + 1 + K + 1, K + 1) * u^(K+1)` and use Pascal's identity
    have hpascal : Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) =
        Complex.ofNat (choose (m + 1 + K) K) + Complex.ofNat (choose (m + (K + 1)) (K + 1)) := by
      have hidx : m + 1 + (K + 1) = (m + 1 + K) + 1 := by omega
      have hidx2 : m + 1 + K = m + (K + 1) := by omega
      rw [hidx]
      have hch : choose ((m + 1 + K) + 1) (K + 1) = choose (m + 1 + K) K + choose (m + (K + 1)) (K + 1) := by
        rw [choose, hidx2]
      rw [hch]
      unfold Complex.ofNat; rw [Real.ofNat_add, Complex.ofReal_add]
    have hterm : (1 - u) * (Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) * u ^ (K + 1)) =
        Complex.ofNat (choose (m + 1 + K) K) * u ^ (K + 1) +
        Complex.ofNat (choose (m + (K + 1)) (K + 1)) * u ^ (K + 1) -
        Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) * u ^ (K + 2) := by
      rw [Complex.sub_mul, Complex.one_mul]
      have h1 : Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) * u ^ (K + 1) =
          Complex.ofNat (choose (m + 1 + K) K) * u ^ (K + 1) +
          Complex.ofNat (choose (m + (K + 1)) (K + 1)) * u ^ (K + 1) := by
        rw [hpascal, Complex.right_distrib]
      have h2 : u * (Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) * u ^ (K + 1)) =
          Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) * u ^ (K + 2) := by
        have hup : u ^ (K + 2) = u * u ^ (K + 1) := rfl
        rw [hup, ← Complex.mul_assoc u, Complex.mul_comm u, Complex.mul_assoc]
      rw [h2, h1]
    rw [hterm]
    -- Cancel `-A` with `+A`
    let S := csum (K + 1) (fun j => Complex.ofNat (choose (m + j) j) * u ^ j)
    let A := Complex.ofNat (choose (m + 1 + K) K) * u ^ (K + 1)
    let B := Complex.ofNat (choose (m + (K + 1)) (K + 1)) * u ^ (K + 1)
    let C := Complex.ofNat (choose (m + 1 + (K + 1)) (K + 1)) * u ^ (K + 2)
    have hgoal : csum (K + 1 + 1) (fun j => Complex.ofNat (choose (m + j) j) * u ^ j) - C = (S + B) - C := rfl
    rw [hgoal]
    change (S - A) + (A + B - C) = (S + B) - C
    simp only [Complex.sub_eq_add_neg]
    calc (S + -A) + ((A + B) + -C)
        = (S + (-A + (A + B))) + -C := by rw [← Complex.add_assoc (S + -A), Complex.add_assoc S (-A)]
      _ = (S + B) + -C := by rw [← Complex.add_assoc (-A) A B, Complex.neg_add_cancel, Complex.zero_add]

theorem Complex.abs_inv_eq {z : Complex} (hz : z ≠ 0) : z.inv.abs = Real.inv z.abs := by
  have h := Complex.abs_div (z := 1) hz
  have hl : (1 : Complex) / z = z.inv := Complex.one_mul z.inv
  rw [hl, Complex.abs_one, Real.div_eq_mul_inv, Real.one_mul] at h
  exact h

/-- Uniform negative binomial approximation on `{u : |u| ≤ r}` for `0 ≤ r < 1`. -/
theorem nbSum_uniform_approx (m : Nat) {r : Real} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ ε : Real, 0 < ε → ∃ K₀ : Nat, ∀ K : Nat, K₀ ≤ K →
      ∀ u : Complex, u.abs ≤ r → ((1 - u).inv ^ (m + 1) - nbSum m K u).abs < ε := by
  have h1mr_pos : 0 < 1 - r := by
    have := Real.add_lt_add_right hr1 (-r); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  have h1mr_ne : 1 - r ≠ 0 := fun h => by rw [h] at h1mr_pos; exact Real.lt_irrefl 0 h1mr_pos
  have hinv_bound : ∀ u : Complex, u.abs ≤ r → (1 - u) ≠ 0 ∧ (1 - u).inv.abs ≤ Real.inv (1 - r) := by
    intro u hu
    have hge : 1 - r ≤ (1 - u).abs := by
      have h1 : 1 - r ≤ 1 - u.abs := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
      exact Real.le_trans h1 (@Complex.abs_one_sub_ge u)
    have hpos : 0 < (1 - u).abs := Real.lt_of_lt_of_le h1mr_pos hge
    have hne : 1 - u ≠ 0 := fun h => by rw [h, Complex.abs_zero] at hpos; exact Real.lt_irrefl 0 hpos
    refine ⟨hne, ?_⟩
    rw [Complex.abs_inv_eq hne]
    have hne_abs : (1 - u).abs ≠ 0 := fun h => by rw [h] at hpos; exact Real.lt_irrefl 0 hpos
    have h1 := Real.mul_le_mul_of_nonneg_right hge (Real.le_of_lt (Real.inv_pos hpos))
    rw [Real.mul_inv_cancel hne_abs] at h1
    have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.le_of_lt (Real.inv_pos h1mr_pos))
    rw [← Real.mul_assoc, Real.mul_comm (Real.inv (1 - r)), Real.mul_inv_cancel h1mr_ne,
        Real.one_mul, Real.mul_one] at h2
    exact h2
  induction m with
  | zero =>
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Real.tendsto_poly_mul_pow hr0 hr1 0 (ε * (1 - r)) (Real.mul_pos hε h1mr_pos)
    refine ⟨K₀, fun K hK u hu => ?_⟩
    obtain ⟨hne, hinv_le⟩ := hinv_bound u hu
    have hdecomp : (1 - u).inv ^ 1 - nbSum 0 K u = (1 - u).inv * (u ^ K) := by
      have hp1 : (1 - u).inv ^ 1 = (1 - u).inv := Complex.mul_one _
      rw [hp1]
      have h1 : (1 - u) * ((1 - u).inv - nbSum 0 K u) = u ^ K := by
        rw [Complex.mul_sub, Complex.mul_inv_cancel hne, nbSum_one_sub_zero]
        simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg]
        rw [← Complex.add_assoc, Complex.add_neg_cancel, Complex.zero_add]
      have h2 := congrArg (fun t => (1 - u).inv * t) h1
      rw [← Complex.mul_assoc, Complex.mul_comm (1 - u).inv (1 - u), Complex.mul_inv_cancel hne,
          Complex.one_mul] at h2
      exact h2
    rw [hdecomp, Complex.abs_mul, Complex.abs_pow]
    have h1 := Real.mul_le_mul_of_nonneg_right hinv_le (Real.pow_nonneg (Complex.abs_nonneg u) K)
    have h2 := Real.mul_le_mul_of_nonneg_left (Real.pow_le_pow_left (Complex.abs_nonneg u) hu K) (Real.le_of_lt (Real.inv_pos h1mr_pos))
    have h3 := Real.le_trans h1 h2
    have hK' := hK₀ K hK
    dsimp only [] at hK'
    have hrK_eq : Real.ofNat ((K + 1) ^ 0) * r ^ K = r ^ K := Real.one_mul _
    rw [hrK_eq, Real.sub_zero, Real.abs_of_nonneg (Real.pow_nonneg hr0 K)] at hK'
    have h4 := Real.mul_lt_mul_of_pos_left hK' (Real.inv_pos h1mr_pos)
    rw [Real.mul_comm (Real.inv (1 - r)) (ε * (1 - r)), Real.mul_assoc,
        Real.mul_inv_cancel h1mr_ne, Real.mul_one] at h4
    exact Real.lt_of_le_of_lt h3 h4
  | succ m ihm =>
    intro ε hε
    have hε' : 0 < (ε / 2) * (1 - r) := Real.mul_pos (Real.half_pos hε) h1mr_pos
    obtain ⟨K1, hK1⟩ := ihm ((ε / 2) * (1 - r)) hε'
    obtain ⟨K2, hK2⟩ := Real.tendsto_poly_mul_pow hr0 hr1 (m + 1) ((ε / 2) * (1 - r)) hε'
    refine ⟨max K1 K2 + 1, fun K hK u hu => ?_⟩
    cases K with
    | zero => omega
    | succ K' =>
      obtain ⟨hne, hinv_le⟩ := hinv_bound u hu
      have hdecomp : (1 - u).inv ^ (m + 2) - nbSum (m + 1) (K' + 1) u =
          (1 - u).inv * (((1 - u).inv ^ (m + 1) - nbSum m (K' + 1) u) +
            Complex.ofNat (choose (m + 1 + K') K') * u ^ (K' + 1)) := by
        have h1 : (1 - u) * ((1 - u).inv ^ (m + 2) - nbSum (m + 1) (K' + 1) u) =
            ((1 - u).inv ^ (m + 1) - nbSum m (K' + 1) u) +
            Complex.ofNat (choose (m + 1 + K') K') * u ^ (K' + 1) := by
          rw [Complex.mul_sub, nbSum_one_sub_succ]
          have hp : (1 - u) * (1 - u).inv ^ (m + 2) = (1 - u).inv ^ (m + 1) := by
            change (1 - u) * ((1 - u).inv * (1 - u).inv ^ (m + 1)) = _
            rw [← Complex.mul_assoc, Complex.mul_inv_cancel hne, Complex.one_mul]
          rw [hp]
          simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg, Complex.add_assoc]
        have h2 := congrArg (fun t => (1 - u).inv * t) h1
        rw [← Complex.mul_assoc, Complex.mul_comm (1 - u).inv (1 - u), Complex.mul_inv_cancel hne,
            Complex.one_mul] at h2
        exact h2
      rw [hdecomp, Complex.abs_mul]
      have hpart1 : ((1 - u).inv ^ (m + 1) - nbSum m (K' + 1) u).abs < (ε / 2) * (1 - r) :=
        hK1 (K' + 1) (by omega) u hu
      have hpart2 : (Complex.ofNat (choose (m + 1 + K') K') * u ^ (K' + 1)).abs < (ε / 2) * (1 - r) := by
        rw [Complex.abs_mul, Complex.abs_pow]
        have hc_abs : (Complex.ofNat (choose (m + 1 + K') K')).abs = Real.ofNat (choose (m + 1 + K') K') := by
          unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
        rw [hc_abs]
        have h1 : Real.ofNat (choose (m + 1 + K') K') ≤ Real.ofNat ((K' + 1) ^ (m + 1)) :=
          Real.ofNat_le_ofNat (choose_le_pow (m + 1) K')
        have h2 : u.abs ^ (K' + 1) ≤ r ^ K' := by
          have ha : u.abs ^ (K' + 1) ≤ r ^ (K' + 1) := Real.pow_le_pow_left (Complex.abs_nonneg u) hu (K' + 1)
          have hb : r ^ (K' + 1) ≤ r ^ K' := by
            change r * r ^ K' ≤ r ^ K'
            have := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hr1) (Real.pow_nonneg hr0 K')
            rwa [Real.one_mul] at this
          exact Real.le_trans ha hb
        have h3 := Real.le_trans
          (Real.mul_le_mul_of_nonneg_right h1 (Real.pow_nonneg (Complex.abs_nonneg u) (K' + 1)))
          (Real.mul_le_mul_of_nonneg_left h2 (Real.ofNat_nonneg _))
        have hK' := hK2 K' (by omega)
        dsimp only [] at hK'
        rw [Real.sub_zero, Real.abs_of_nonneg (Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg hr0 K'))] at hK'
        exact Real.lt_of_le_of_lt h3 hK'
      have hsum : (((1 - u).inv ^ (m + 1) - nbSum m (K' + 1) u) +
          Complex.ofNat (choose (m + 1 + K') K') * u ^ (K' + 1)).abs < ε * (1 - r) := by
        have h := Real.add_lt_add hpart1 hpart2
        rw [← Real.right_distrib, Real.add_halves] at h
        exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) h
      have hmul1 := Real.mul_le_mul_of_nonneg_right hinv_le
        (Complex.abs_nonneg (((1 - u).inv ^ (m + 1) - nbSum m (K' + 1) u) +
          Complex.ofNat (choose (m + 1 + K') K') * u ^ (K' + 1)))
      have hmul2 := Real.mul_lt_mul_of_pos_left hsum (Real.inv_pos h1mr_pos)
      rw [Real.mul_comm (Real.inv (1 - r)) (ε * (1 - r)), Real.mul_assoc,
          Real.mul_inv_cancel h1mr_ne, Real.mul_one] at hmul2
      exact Real.lt_of_le_of_lt hmul1 hmul2

/-- Exact Bergman moment coefficient `a_{p,q}(j) = (p+1+j)! (q+1+j)! / (j! (p+q+j+1)!)`. -/
noncomputable def bergmanCoeff (p q j : Nat) : Real :=
  Real.ofNat (fact (p + 1 + j) * fact (q + 1 + j)) / Real.ofNat (fact j * fact (p + q + j + 1))

theorem bergmanCoeff_nonneg (p q j : Nat) : 0 ≤ bergmanCoeff p q j :=
  Real.div_nonneg (Real.ofNat_nonneg _) (Real.ofNat_pos (Nat.mul_pos (fact_pos j) (fact_pos _)))

theorem bergmanCoeff_zero_left (q j : Nat) : bergmanCoeff 0 q j = Real.ofNat (j + 1) := by
  unfold bergmanCoeff
  have h1 : 0 + 1 + j = j + 1 := by omega
  have h2 : 0 + q + j + 1 = q + 1 + j := by omega
  rw [h1, h2]
  have hf : fact (j + 1) = (j + 1) * fact j := rfl
  have hden_ne : Real.ofNat (fact j * fact (q + 1 + j)) ≠ 0 := fun h => by
    have hp := Real.ofNat_pos (Nat.mul_pos (fact_pos j) (fact_pos (q + 1 + j)))
    rw [h] at hp; exact Real.lt_irrefl 0 hp
  have hnum : fact (j + 1) * fact (q + 1 + j) = (j + 1) * (fact j * fact (q + 1 + j)) := by
    rw [hf, Nat.mul_assoc]
  rw [hnum, Real.ofNat_mul, Real.div_eq_mul_inv, Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one]

/-- Exact 4-line Bernoulli bound: `0 ≤ (j + 1) - a_{p,q}(j) ≤ p * q`. -/
theorem bergmanCoeff_bounds (p q j : Nat) :
    bergmanCoeff p q j ≤ Real.ofNat (j + 1) ∧
    Real.ofNat (j + 1) - bergmanCoeff p q j ≤ Real.ofNat (p * q) := by
  induction p with
  | zero =>
    rw [bergmanCoeff_zero_left, Real.sub_self, Nat.zero_mul]
    exact ⟨Real.le_refl _, Real.le_refl 0⟩
  | succ p ih =>
    obtain ⟨hle, hdiff⟩ := ih
    -- Step identity: `a(p+1, q, j) = a(p, q, j) * (p + 2 + j) / (p + q + j + 2)`
    have hstep : bergmanCoeff (p + 1) q j =
        bergmanCoeff p q j * (Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2)) := by
      unfold bergmanCoeff
      have hidx1 : p + 1 + 1 + j = (p + 1 + j) + 1 := by omega
      have hidx2 : p + 1 + q + j + 1 = (p + q + j + 1) + 1 := by omega
      have hden1 : Real.ofNat (fact j * fact (p + q + j + 1)) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (Nat.mul_pos (fact_pos j) (fact_pos (p + q + j + 1))); rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hden2 : Real.ofNat (p + q + j + 2) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (Nat.succ_pos (p + q + j + 1)); rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hden3 : Real.ofNat (fact j * fact (p + 1 + q + j + 1)) ≠ 0 := fun h => by
        have hp := Real.ofNat_pos (Nat.mul_pos (fact_pos j) (fact_pos (p + 1 + q + j + 1))); rw [h] at hp; exact Real.lt_irrefl 0 hp
      have hprod : Real.ofNat (fact j * fact (p + 1 + q + j + 1)) =
          Real.ofNat (fact j * fact (p + q + j + 1)) * Real.ofNat (p + q + j + 2) := by
        rw [hidx2, ← Real.ofNat_mul]; congr 1
        have hf : fact (p + q + j + 1 + 1) = (p + q + j + 2) * fact (p + q + j + 1) := rfl
        rw [hf, ← Nat.mul_assoc, Nat.mul_comm (fact j) (p + q + j + 2), Nat.mul_assoc, Nat.mul_comm (p + q + j + 2)]
      have hnum : Real.ofNat (fact (p + 1 + 1 + j) * fact (q + 1 + j)) =
          Real.ofNat (fact (p + 1 + j) * fact (q + 1 + j)) * Real.ofNat (p + 2 + j) := by
        rw [hidx1, ← Real.ofNat_mul]; congr 1
        have heq : p + 1 + j + 1 = p + 2 + j := by omega
        have hf : fact (p + 1 + j + 1) = (p + 2 + j) * fact (p + 1 + j) := by
          change (p + 1 + j + 1) * fact (p + 1 + j) = _; rw [heq]
        rw [hf, Nat.mul_assoc, Nat.mul_comm (p + 2 + j)]
        have : p + 1 + j + 1 = p + 2 + j := heq
        rw [this]
      have hmul : (bergmanCoeff p q j * (Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2))) *
          Real.ofNat (fact j * fact (p + 1 + q + j + 1)) =
          Real.ofNat (fact (p + 1 + 1 + j) * fact (q + 1 + j)) := by
        unfold bergmanCoeff
        rw [hprod, hnum]
        calc (Real.ofNat (fact (p + 1 + j) * fact (q + 1 + j)) / Real.ofNat (fact j * fact (p + q + j + 1)) *
              (Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2))) *
              (Real.ofNat (fact j * fact (p + q + j + 1)) * Real.ofNat (p + q + j + 2))
            = (Real.ofNat (fact (p + 1 + j) * fact (q + 1 + j)) / Real.ofNat (fact j * fact (p + q + j + 1)) *
               Real.ofNat (fact j * fact (p + q + j + 1))) *
              (Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2) * Real.ofNat (p + q + j + 2)) := by
              rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (p + 2 + j) / _),
                  Real.mul_comm (Real.ofNat (p + 2 + j) / _) (Real.ofNat (fact j * fact (p + q + j + 1))),
                  Real.mul_assoc (Real.ofNat (fact j * fact (p + q + j + 1))), ← Real.mul_assoc]
          _ = Real.ofNat (fact (p + 1 + j) * fact (q + 1 + j)) * Real.ofNat (p + 2 + j) := by
              rw [Real.div_mul_cancel hden1, Real.div_mul_cancel hden2]
      have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (fact j * fact (p + 1 + q + j + 1)))) hmul
      rw [Real.mul_assoc, Real.mul_inv_cancel hden3, Real.mul_one] at h2
      exact h2.symm
    have hden_pos : (0 : Real) < Real.ofNat (p + q + j + 2) := Real.ofNat_pos (Nat.succ_pos _)
    have hden_ne : Real.ofNat (p + q + j + 2) ≠ 0 := fun h => by rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
    have hfrac_le1 : Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2) ≤ 1 := by
      have h1 := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (by omega : p + 2 + j ≤ p + q + j + 2))
        (Real.le_of_lt (Real.inv_pos hden_pos))
      rwa [Real.mul_inv_cancel hden_ne] at h1
    constructor
    · rw [hstep]
      have h1 := Real.mul_le_mul_of_nonneg_left hfrac_le1 (bergmanCoeff_nonneg p q j)
      rw [Real.mul_one] at h1
      exact Real.le_trans h1 hle
    · have h1m : 1 - Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2) =
          Real.ofNat q / Real.ofNat (p + q + j + 2) := by
        have hmul : (1 - Real.ofNat (p + 2 + j) / Real.ofNat (p + q + j + 2)) * Real.ofNat (p + q + j + 2) = Real.ofNat q := by
          rw [Real.sub_mul, Real.one_mul, Real.div_mul_cancel hden_ne]
          have hadd : p + q + j + 2 = q + (p + 2 + j) := by omega
          rw [hadd, Real.ofNat_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
        have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (p + q + j + 2))) hmul
        rw [Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one] at h2; exact h2
      have hdecomp : Real.ofNat (j + 1) - bergmanCoeff (p + 1) q j =
          (Real.ofNat (j + 1) - bergmanCoeff p q j) + bergmanCoeff p q j * (Real.ofNat q / Real.ofNat (p + q + j + 2)) := by
        rw [hstep, ← h1m, Real.mul_sub, Real.mul_one]
        simp only [Real.sub_eq_add_neg, Real.add_assoc]
        congr 1
        rw [← Real.add_assoc (-bergmanCoeff p q j), Real.neg_add_cancel, Real.zero_add]
      rw [hdecomp]
      have hterm : bergmanCoeff p q j * (Real.ofNat q / Real.ofNat (p + q + j + 2)) ≤ Real.ofNat q := by
        have h1 := Real.mul_le_mul_of_nonneg_right hle (Real.div_nonneg (Real.ofNat_nonneg q) hden_pos)
        have h2 : Real.ofNat (j + 1) * (Real.ofNat q / Real.ofNat (p + q + j + 2)) =
            (Real.ofNat (j + 1) / Real.ofNat (p + q + j + 2)) * Real.ofNat q := by
          rw [Real.div_eq_mul_inv, Real.div_eq_mul_inv, Real.mul_comm (Real.ofNat q), ← Real.mul_assoc,
              Real.mul_assoc (Real.ofNat (j + 1)), Real.mul_comm (Real.inv _) (Real.ofNat q), ← Real.mul_assoc]
        have h3 : Real.ofNat (j + 1) / Real.ofNat (p + q + j + 2) ≤ 1 := by
          have s := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (by omega : j + 1 ≤ p + q + j + 2))
            (Real.le_of_lt (Real.inv_pos hden_pos))
          rwa [Real.mul_inv_cancel hden_ne] at s
        rw [h2] at h1
        have h4 := Real.mul_le_mul_of_nonneg_right h3 (Real.ofNat_nonneg q); rw [Real.one_mul] at h4
        exact Real.le_trans h1 h4
      have hsum := Real.add_le_add hdiff hterm
      have hrhs : Real.ofNat (p * q) + Real.ofNat q = Real.ofNat ((p + 1) * q) := by
        rw [← Real.ofNat_add, Nat.succ_mul]
      rwa [hrhs] at hsum

/-- Exact finite geometric sum `(1 - x) * ∑_{j=0}^{K-1} x^j = 1 - x^K`. -/
theorem rsum_geom (x : Real) (K : Nat) :
    (1 - x) * rsum K (fun j => x ^ j) = 1 - x ^ K := by
  induction K with
  | zero =>
    simp only [rsum, Real.mul_zero]; change 0 = 1 - 1; exact (Real.sub_self 1).symm
  | succ K ih =>
    simp only [rsum, Real.left_distrib, ih, Real.sub_mul, Real.one_mul]
    change (1 - x ^ K) + (x ^ K - x * x ^ K) = 1 - x * x ^ K
    simp only [Real.sub_eq_add_neg]
    rw [Real.add_assoc 1 (-(x ^ K)), ← Real.add_assoc (-(x ^ K)) (x ^ K), Real.neg_add_cancel, Real.zero_add]

/-- Exact arithmetic-geometric sum `(1 - x)^2 * ∑_{j=0}^{K-1} (j + 1) x^j = 1 - (K + 1) x^K + K x^{K+1}`. -/
theorem rsum_arith_geom (x : Real) (K : Nat) :
    ((1 - x) * (1 - x)) * rsum K (fun j => Real.ofNat (j + 1) * x ^ j) =
      1 - Real.ofNat (K + 1) * x ^ K + Real.ofNat K * x ^ (K + 1) := by
  induction K with
  | zero =>
    simp only [rsum, Real.mul_zero]
    change 0 = 1 - 1 * 1 + 0 * (x * 1)
    rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.sub_self]
  | succ K ih =>
    simp only [rsum, Real.left_distrib, ih]
    have hsq : (1 - x) * (1 - x) = 1 - 2 * x + x * x := by
      rw [Real.sub_mul, Real.mul_sub, Real.mul_sub, Real.one_mul, Real.mul_one, Real.one_mul]
      have h2x : (2 : Real) * x = x + x := by
        have h2 : (2 : Real) = 1 + 1 := by
          change Real.ofNat 2 = Real.ofNat 1 + Real.ofNat 1; rw [← Real.ofNat_add]
        rw [h2, Real.right_distrib, Real.one_mul]
      rw [h2x]
      simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_assoc]
    have hterm : ((1 - x) * (1 - x)) * (Real.ofNat (K + 1) * x ^ K) =
        Real.ofNat (K + 1) * x ^ K - 2 * (Real.ofNat (K + 1) * x ^ (K + 1)) +
        Real.ofNat (K + 1) * x ^ (K + 2) := by
      rw [hsq, Real.right_distrib, Real.sub_mul, Real.one_mul]
      congr 1
      · congr 1
        have hp1 : x ^ (K + 1) = x * x ^ K := rfl
        rw [hp1, Real.mul_assoc 2 x, Real.mul_comm x (Real.ofNat (K + 1) * x ^ K),
            Real.mul_assoc (Real.ofNat (K + 1)) (x ^ K) x, Real.mul_comm (x ^ K) x]
      · have hp2 : x ^ (K + 2) = x * (x * x ^ K) := rfl
        rw [hp2, Real.mul_comm (x * x), Real.mul_assoc (Real.ofNat (K + 1)),
            Real.mul_comm (x ^ K) (x * x), Real.mul_assoc x x (x ^ K)]
    rw [hterm]
    -- Simplify `1 - (K+1)x^K + K x^{K+1} + (K+1)x^K - 2(K+1)x^{K+1} + (K+1)x^{K+2}`
    have hcoeff : Real.ofNat K * x ^ (K + 1) - 2 * (Real.ofNat (K + 1) * x ^ (K + 1)) =
        -(Real.ofNat (K + 2) * x ^ (K + 1)) := by
      have h2 : (2 : Real) * Real.ofNat (K + 1) = Real.ofNat K + Real.ofNat (K + 2) := by
        have h2n : (2 : Real) * Real.ofNat (K + 1) = Real.ofNat (2 * (K + 1)) := by rw [Real.ofNat_mul]; rfl
        rw [h2n, ← Real.ofNat_add]; congr 1; omega
      rw [← Real.mul_assoc 2, h2, Real.right_distrib, Real.sub_eq_add_neg, Real.neg_add,
          ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    let A := Real.ofNat (K + 1) * x ^ K
    let B := Real.ofNat K * x ^ (K + 1)
    let C := 2 * (Real.ofNat (K + 1) * x ^ (K + 1))
    let D := Real.ofNat (K + 1) * x ^ (K + 2)
    change (1 - A + B) + (A - C + D) = 1 - Real.ofNat (K + 2) * x ^ (K + 1) + D
    simp only [Real.sub_eq_add_neg] at hcoeff ⊢
    calc (1 + -A + B) + (A + -C + D)
        = (1 + (-A + A) + (B + -C)) + D := by
          rw [← Real.add_assoc (1 + -A + B), Real.add_assoc (1 + -A) B,
              ← Real.add_assoc B A (-C), Real.add_comm B A, Real.add_assoc A B (-C),
              ← Real.add_assoc (1 + -A) A, Real.add_assoc 1 (-A) A]
      _ = (1 + (B + -C)) + D := by rw [Real.neg_add_cancel, Real.add_zero]
      _ = 1 + -(Real.ofNat (K + 2) * x ^ (K + 1)) + D := by rw [hcoeff]

/-- Uniform limit of disk-integrable functions on `cl(𝔻)` is disk-integrable with the limit integral. -/
theorem hasDiskIntegral_of_uniform_limit
    {f : Complex → Complex} {g : Nat → Complex → Complex} {I : Nat → Complex} {L : Complex}
    (hg : ∀ K, HasDiskIntegral (g K) (I K))
    (hunif : ∀ ε : Real, 0 < ε → ∃ K₀ : Nat, ∀ K, K₀ ≤ K → ∀ w, closedDisk w → (f w - g K w).abs < ε)
    (hI : Complex.Tendsto I L) :
    HasDiskIntegral f L := by
  intro ε hε
  have h3pos : (0 : Real) < 3 := Real.ofRat_lt_ofRat.mpr (by decide)
  have hε3 : 0 < ε / 3 := Real.div_pos hε h3pos
  obtain ⟨K1, hK1⟩ := hunif (ε / 3) hε3
  obtain ⟨K2, hK2⟩ := hI (ε / 3) hε3
  let K := max K1 K2
  have hK_unif : ∀ w, closedDisk w → (f w - g K w).abs < ε / 3 := hK1 K (Nat.le_max_left _ _)
  have hK_lim : (I K - L).abs < ε / 3 := hK2 K (Nat.le_max_right _ _)
  obtain ⟨N0, hN0⟩ := hg K (ε / 3) hε3
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right _ _) hN)
  have hN_g : (diskSum (g K) N - I K).abs < ε / 3 := hN0 N (Nat.le_trans (Nat.le_max_left _ _) hN)
  -- Bound `|diskSum f N - diskSum (g K) N| ≤ ε / 3`
  have hfg_sum : (diskSum f N - diskSum (g K) N).abs ≤ ε / 3 := by
    rw [← diskSum_sub]
    have hM2pos : (0 : Real) < Real.ofNat (N * N) := Real.ofNat_pos (Nat.mul_pos hNpos hNpos)
    have hM2ne : Complex.ofNat (N * N) ≠ 0 := fun h => by
      have hre : Real.ofNat (N * N) = 0 := congrArg Complex.re h
      rw [hre] at hM2pos; exact Real.lt_irrefl 0 hM2pos
    have hM2neR : Real.ofNat (N * N) ≠ 0 := fun h => by rw [h] at hM2pos; exact Real.lt_irrefl 0 hM2pos
    unfold diskSum
    rw [Complex.abs_div hM2ne]
    have habs_den : (Complex.ofNat (N * N)).abs = Real.ofNat (N * N) := by
      unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
    rw [habs_den]
    have hsum_le : (csum N (fun a => csum N (fun b =>
        f (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N)) -
        g K (polarMap (Real.ofNat a / Real.ofNat N) (Real.ofNat b / Real.ofNat N))))).abs ≤
        rsum N (fun _ => rsum N (fun _ => ε / 3)) :=
      csum_abs_le_rsum N _ _ (fun a ha =>
        csum_abs_le_rsum N _ _ (fun b _ => Real.le_of_lt (hK_unif _ (polarMap_closedDisk_grid hNpos ha))))
    have hrsum_const : ∀ (M : Nat) (c : Real), rsum M (fun _ => c) = Real.ofNat M * c := by
      intro M c; induction M with
      | zero => exact (Real.zero_mul c).symm
      | succ M ih =>
        simp only [rsum, ih, Real.ofNat_add, Real.right_distrib]
        change Real.ofNat M * c + c = Real.ofNat M * c + 1 * c; rw [Real.one_mul]
    have hconst : rsum N (fun _ => rsum N (fun _ => ε / 3)) = Real.ofNat (N * N) * (ε / 3) := by
      have h1 : (fun _ : Nat => rsum N (fun _ => ε / 3)) = (fun _ => Real.ofNat N * (ε / 3)) :=
        funext fun _ => hrsum_const N (ε / 3)
      rw [h1, hrsum_const N, ← Real.mul_assoc, ← Real.ofNat_mul]
    rw [hconst] at hsum_le
    have h1 := Real.mul_le_mul_of_nonneg_right hsum_le (Real.le_of_lt (Real.inv_pos hM2pos))
    rw [Real.mul_comm (Real.ofNat (N * N)) (ε / 3), Real.mul_assoc, Real.mul_inv_cancel hM2neR, Real.mul_one] at h1
    exact h1
  -- Triangle inequality: `|diskSum f N - L| ≤ ε/3 + ε/3 + ε/3 = ε`
  have h1 := Complex.abs_sub_le (diskSum f N) (diskSum (g K) N) (I K)
  have h2 := Complex.abs_sub_le (diskSum f N) (I K) L
  have h3 : (diskSum f N - L).abs < (ε / 3 + ε / 3) + ε / 3 := by
    have s1 := Real.add_lt_add_of_le_of_lt hfg_sum hN_g
    have s2 := Real.add_lt_add (Real.lt_of_le_of_lt h1 s1) hK_lim
    exact Real.lt_of_le_of_lt h2 s2
  have h3eq : (ε / 3 + ε / 3) + ε / 3 = ε := by
    have h3ne : (3 : Real) ≠ 0 := fun h => by rw [h] at h3pos; exact Real.lt_irrefl 0 h3pos
    have h3sum : (1 : Real) + 1 + 1 = 3 := by
      change Real.ofNat 1 + Real.ofNat 1 + Real.ofNat 1 = Real.ofNat 3
      rw [← Real.ofNat_add, ← Real.ofNat_add]
    calc (ε / 3 + ε / 3) + ε / 3
        = (1 * (ε / 3) + 1 * (ε / 3)) + 1 * (ε / 3) := by rw [Real.one_mul]
      _ = (1 + 1 + 1) * (ε / 3) := by rw [← Real.right_distrib, ← Real.right_distrib]
      _ = 3 * (ε / 3) := by rw [h3sum]
      _ = ε := by rw [Real.mul_comm, Real.div_mul_cancel h3ne]
  rwa [h3eq] at h3

/-- Exact double-sum integral of the truncated negative binomial product:
`∫_𝔻 (p+1)!(q+1)! z̄^p z^q (1-|z|²)² (1-|w|²)^{p+q} nbSum(p+1,K,z̄ w) nbSum(q+1,K,z w̄) dA(w)
  = (p+q)! z̄^p z^q (1-|z|²)² ∑_{j=0}^{K-1} a_{p,q}(j) |z|^{2j}`. -/
theorem hasDiskIntegral_bergman_trunc (z : Complex) (p q K : Nat) :
    HasDiskIntegral
      (fun w => Complex.ofReal ((ν w) ^ (p + q)) *
        (Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
          Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) *
          nbSum (p + 1) K (z.conj * w) * nbSum (q + 1) K (z * w.conj)))
      (Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q *
        Complex.ofReal (((1 - z.normSq) * (1 - z.normSq)) *
          rsum K (fun j => bergmanCoeff p q j * z.normSq ^ j))) := by
  let C : Complex := Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
    Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
  -- Expand the integrand as `C * ∑_{j<K} ∑_{k<K} c_j d_k z̄^j z^k (1-|w|²)^{p+q} w^j w̄^k`
  have hfun_eq : (fun w => Complex.ofReal ((ν w) ^ (p + q)) *
        (C * nbSum (p + 1) K (z.conj * w) * nbSum (q + 1) K (z * w.conj))) =
      (fun w => C * csum K (fun j => csum K (fun k =>
        (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
        (Complex.ofReal ((ν w) ^ (p + q)) * w ^ j * w.conj ^ k)))) := by
    funext w
    unfold nbSum
    -- Factor out `C` and distribute `csum` over multiplication
    have hcsum_mul_right : ∀ (M : Nat) (u : Nat → Complex) (a : Complex),
        csum M u * a = csum M (fun i => u i * a) := by
      intro M u a; induction M with
      | zero => exact Complex.zero_mul a
      | succ M ih => simp only [csum, Complex.right_distrib, ih]
    rw [Complex.mul_comm (Complex.ofReal ((ν w) ^ (p + q))), Complex.mul_assoc C, Complex.mul_assoc C]
    congr 1
    rw [Complex.mul_comm _ (Complex.ofReal ((ν w) ^ (p + q))),
        ← Complex.mul_assoc (Complex.ofReal ((ν w) ^ (p + q))),
        csum_mul_left K (Complex.ofReal ((ν w) ^ (p + q))),
        hcsum_mul_right K]
    congr 1; funext j
    rw [csum_mul_left K]
    congr 1; funext k
    rw [Complex.mul_pow, Complex.mul_pow]
    -- Pure commutative-associative rearrangement of 7 factors
    let A1 := Complex.ofReal ((ν w) ^ (p + q))
    let A2 := Complex.ofNat (choose (p + 1 + j) j)
    let A3 := z.conj ^ j
    let A4 := w ^ j
    let A5 := Complex.ofNat (choose (q + 1 + k) k)
    let A6 := z ^ k
    let A7 := w.conj ^ k
    change (A1 * (A2 * (A3 * A4))) * (A5 * (A6 * A7)) =
      (A2 * A5 * A3 * A6) * (A1 * A4 * A7)
    calc (A1 * (A2 * (A3 * A4))) * (A5 * (A6 * A7))
        = (A2 * A3 * A1 * A4) * (A5 * A6 * A7) := by
          congr 1
          · rw [← Complex.mul_assoc A1 A2, Complex.mul_comm A1 A2, Complex.mul_assoc A2 A1,
                ← Complex.mul_assoc A1 A3 A4, Complex.mul_comm A1 A3, Complex.mul_assoc A3 A1 A4,
                ← Complex.mul_assoc A2 A3 (A1 * A4), ← Complex.mul_assoc (A2 * A3) A1 A4]
          · rw [← Complex.mul_assoc A5 A6 A7]
      _ = (A2 * A3) * ((A1 * A4) * (A5 * A6)) * A7 := by
          rw [← Complex.mul_assoc (A2 * A3 * A1 * A4) (A5 * A6) A7,
              Complex.mul_assoc (A2 * A3) A1 A4,
              Complex.mul_assoc (A2 * A3) (A1 * A4) (A5 * A6)]
      _ = (A2 * A3) * ((A5 * A6) * (A1 * A4)) * A7 := by
          rw [Complex.mul_comm (A1 * A4) (A5 * A6)]
      _ = ((A2 * A3) * (A5 * A6)) * (A1 * A4 * A7) := by
          rw [← Complex.mul_assoc (A2 * A3) (A5 * A6) (A1 * A4),
              Complex.mul_assoc ((A2 * A3) * (A5 * A6)) (A1 * A4) A7]
      _ = (A2 * A5 * A3 * A6) * (A1 * A4 * A7) := by
          congr 1
          rw [← Complex.mul_assoc (A2 * A3) A5 A6, Complex.mul_assoc A2 A3 A5,
              Complex.mul_comm A3 A5, ← Complex.mul_assoc A2 A5 A3]
  -- Apply `hasDiskIntegral_monomial` + linearity
  have hint_double : HasDiskIntegral
      (fun w => C * csum K (fun j => csum K (fun k =>
        (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
        (Complex.ofReal ((ν w) ^ (p + q)) * w ^ j * w.conj ^ k))))
      (C * csum K (fun j => csum K (fun k =>
        (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
        (if j = k then Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) else 0)))) :=
    hasDiskIntegral_mul_left C (hasDiskIntegral_csum K _ _ (fun j _ =>
      hasDiskIntegral_csum K _ _ (fun k _ =>
        hasDiskIntegral_mul_left _ (hasDiskIntegral_monomial (p + q) j k))))
  -- Collapse the `k`-sum to the diagonal `k = j`
  have hdiag : ∀ j : Nat, j < K →
      csum K (fun k =>
        (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
        (if j = k then Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) else 0)) =
      (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + j) j) * z.conj ^ j * z ^ j) *
        Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) := by
    have hdelta : ∀ (M j : Nat) (g : Nat → Complex), j < M →
        csum M (fun k => if j = k then g k else 0) = g j := by
      intro M; induction M with
      | zero => intro j _ hj; omega
      | succ M ih =>
        intro j g hj
        simp only [csum]
        by_cases hjm : j = M
        · subst hjm
          simp only [↓reduceIte]
          have hzero : csum j (fun k => if j = k then g k else 0) = 0 := by
            have h1 : ∀ (L : Nat), L ≤ j → csum L (fun k => if j = k then g k else 0) = 0 := by
              intro L hL; induction L with
              | zero => rfl
              | succ L ihL =>
                simp only [csum, ihL (by omega), Complex.zero_add]
                have hne : j ≠ L := by omega
                simp only [hne, ↓reduceIte]
            exact h1 j (Nat.le_refl j)
          rw [hzero, Complex.zero_add]
        · simp only [hjm, ↓reduceIte, Complex.add_zero]
          exact ih j g (by omega)
    intro j hj
    have h1 : (fun k =>
        (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
        (if j = k then Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) else 0)) =
        (fun k => if j = k then
          (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
          Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) else 0) := by
      funext k; split <;> simp [Complex.mul_zero]
    rw [h1]; exact hdelta K j _ hj
  have hcsum_congr : ∀ (M : Nat) (u v : Nat → Complex), (∀ i, i < M → u i = v i) → csum M u = csum M v := by
    intro M u v h; induction M with
    | zero => rfl
    | succ M ih => simp only [csum]; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h M (Nat.lt_succ_self M)]
  -- Show the simplified integral equals the target RHS
  have hrhs_eq : C * csum K (fun j => csum K (fun k =>
        (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + k) k) * z.conj ^ j * z ^ k) *
        (if j = k then Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) else 0))) =
      Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q *
        Complex.ofReal (((1 - z.normSq) * (1 - z.normSq)) *
          rsum K (fun j => bergmanCoeff p q j * z.normSq ^ j)) := by
    rw [hcsum_congr K _ _ hdiag]
    -- Factor out `z̄^p z^q (1 - |z|²)²` and simplify the factorial ratio term-by-term!
    have hcoeff_eq : ∀ j : Nat,
        Complex.ofNat (fact (p + 1) * fact (q + 1)) *
        ((Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + j) j) * z.conj ^ j * z ^ j) *
          Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1)))) =
        Complex.ofNat (fact (p + q)) * Complex.ofReal (bergmanCoeff p q j * z.normSq ^ j) := by
      intro j
      have hzj : z.conj ^ j * z ^ j = Complex.ofReal (z.normSq ^ j) := by
        rw [← Complex.mul_pow, Complex.mul_comm z.conj z, Complex.mul_conj_eq_normSq, Complex.ofReal_pow]
      -- Simplify real scalar identity:
      -- `(p+1)!(q+1)! * C(p+1+j,j) * C(q+1+j,j) * ((p+q)! j! / (p+q+j+1)!) = (p+q)! * bergmanCoeff p q j`
      have hreal : Real.ofNat (fact (p + 1) * fact (q + 1)) *
          (Real.ofNat (choose (p + 1 + j) j) * Real.ofNat (choose (q + 1 + j) j)) *
          (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))) =
          Real.ofNat (fact (p + q)) * bergmanCoeff p q j := by
        unfold bergmanCoeff
        have hden1 : Real.ofNat (fact (p + q + j + 1)) ≠ 0 := fun h => by
          have hp := Real.ofNat_pos (fact_pos (p + q + j + 1)); rw [h] at hp; exact Real.lt_irrefl 0 hp
        have hden2 : Real.ofNat (fact j * fact (p + q + j + 1)) ≠ 0 := fun h => by
          have hp := Real.ofNat_pos (Nat.mul_pos (fact_pos j) (fact_pos (p + q + j + 1))); rw [h] at hp; exact Real.lt_irrefl 0 hp
        have hfj_ne : Real.ofNat (fact j) ≠ 0 := fun h => by
          have hp := Real.ofNat_pos (fact_pos j); rw [h] at hp; exact Real.lt_irrefl 0 hp
        -- Multiply both sides by `fact j * fact (p + q + j + 1)`
        have hmul_eq : (Real.ofNat (fact (p + 1) * fact (q + 1)) *
            (Real.ofNat (choose (p + 1 + j) j) * Real.ofNat (choose (q + 1 + j) j)) *
            (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1)))) *
            Real.ofNat (fact j * fact (p + q + j + 1)) =
            (Real.ofNat (fact (p + q)) * (Real.ofNat (fact (p + 1 + j) * fact (q + 1 + j)) /
              Real.ofNat (fact j * fact (p + q + j + 1)))) *
            Real.ofNat (fact j * fact (p + q + j + 1)) := by
          rw [Real.mul_assoc (Real.ofNat (fact (p + q))), Real.div_mul_cancel hden2]
          rw [Real.ofNat_mul (fact j) (fact (p + q + j + 1)),
              Real.mul_comm (Real.ofNat (fact j)) (Real.ofNat (fact (p + q + j + 1))),
              ← Real.mul_assoc _ (Real.ofNat (fact (p + q + j + 1))),
              Real.mul_assoc (Real.ofNat (fact (p + 1) * fact (q + 1)) * _),
              Real.div_mul_cancel hden1]
          simp only [← Real.ofNat_mul]
          congr 1
          have hc1 : choose (p + 1 + j) j * (fact (p + 1) * fact j) = fact (p + 1 + j) := by
            have h := choose_fact (p + 1 + j) j (by omega)
            have hsub : p + 1 + j - j = p + 1 := by omega
            rw [hsub, Nat.mul_comm (fact j) (fact (p + 1))] at h; exact h
          have hc2 : choose (q + 1 + j) j * (fact (q + 1) * fact j) = fact (q + 1 + j) := by
            have h := choose_fact (q + 1 + j) j (by omega)
            have hsub : q + 1 + j - j = q + 1 := by omega
            rw [hsub, Nat.mul_comm (fact j) (fact (q + 1))] at h; exact h
          -- Both sides equal `fact (p + q) * fact (p + 1 + j) * fact (q + 1 + j)` in `Nat`!
          calc fact (p + 1) * fact (q + 1) * (choose (p + 1 + j) j * choose (q + 1 + j) j) *
                (fact (p + q) * fact j) * fact j
              = fact (p + q) *
                ((choose (p + 1 + j) j * (fact (p + 1) * fact j)) *
                 (choose (q + 1 + j) j * (fact (q + 1) * fact j))) := by
                have hA : fact (p + 1) * fact (q + 1) * (choose (p + 1 + j) j * choose (q + 1 + j) j) =
                    (choose (p + 1 + j) j * fact (p + 1)) * (choose (q + 1 + j) j * fact (q + 1)) := by
                  rw [Nat.mul_assoc (fact (p + 1)), ← Nat.mul_assoc (fact (q + 1)),
                      Nat.mul_comm (fact (q + 1)) (choose (p + 1 + j) j),
                      Nat.mul_assoc (choose (p + 1 + j) j), ← Nat.mul_assoc (fact (p + 1)),
                      Nat.mul_comm (fact (p + 1)) (choose (p + 1 + j) j),
                      Nat.mul_comm (fact (q + 1)) (choose (q + 1 + j) j)]
                rw [hA]
                let X := (choose (p + 1 + j) j * fact (p + 1)) * (choose (q + 1 + j) j * fact (q + 1))
                calc X * (fact (p + q) * fact j) * fact j
                    = fact (p + q) * (X * fact j * fact j) := by
                      rw [← Nat.mul_assoc X (fact (p + q)) (fact j), Nat.mul_comm X (fact (p + q)),
                          Nat.mul_assoc (fact (p + q)) X (fact j), Nat.mul_assoc (fact (p + q)) (X * fact j) (fact j)]
                  _ = fact (p + q) *
                      ((choose (p + 1 + j) j * (fact (p + 1) * fact j)) *
                       (choose (q + 1 + j) j * (fact (q + 1) * fact j))) := by
                      congr 1
                      show (choose (p + 1 + j) j * fact (p + 1)) * (choose (q + 1 + j) j * fact (q + 1)) * fact j * fact j = _
                      rw [Nat.mul_assoc (choose (p + 1 + j) j * fact (p + 1)),
                          Nat.mul_comm (choose (q + 1 + j) j * fact (q + 1)) (fact j),
                          ← Nat.mul_assoc (choose (p + 1 + j) j * fact (p + 1)),
                          Nat.mul_assoc (choose (p + 1 + j) j) (fact (p + 1)) (fact j),
                          Nat.mul_assoc ((choose (p + 1 + j) j * (fact (p + 1) * fact j))),
                          Nat.mul_assoc (choose (q + 1 + j) j) (fact (q + 1)) (fact j)]
            _ = fact (p + q) * (fact (p + 1 + j) * fact (q + 1 + j)) := by rw [hc1, hc2]
        have h2 := congrArg (fun t => t * Real.inv (Real.ofNat (fact j * fact (p + q + j + 1)))) hmul_eq
        rw [Real.mul_assoc _ (Real.ofNat (fact j * fact (p + q + j + 1))), Real.mul_inv_cancel hden2, Real.mul_one,
            Real.mul_assoc _ (Real.ofNat (fact j * fact (p + q + j + 1))), Real.mul_inv_cancel hden2, Real.mul_one] at h2
        exact h2
      have hre_c : Complex.ofNat (fact (p + 1) * fact (q + 1)) *
          ((Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + j) j) * z.conj ^ j * z ^ j) *
            Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1)))) =
          Complex.ofReal (Real.ofNat (fact (p + 1) * fact (q + 1)) *
            (Real.ofNat (choose (p + 1 + j) j) * Real.ofNat (choose (q + 1 + j) j)) *
            (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1)))) *
          Complex.ofReal (z.normSq ^ j) := by
        rw [Complex.mul_assoc (Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + j) j)) (z.conj ^ j) (z ^ j),
            hzj]
        unfold Complex.ofNat
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
        let R1 := Complex.ofReal (Real.ofNat (fact (p + 1) * fact (q + 1)))
        let R2 := Complex.ofReal (Real.ofNat (choose (p + 1 + j) j))
        let R3 := Complex.ofReal (Real.ofNat (choose (q + 1 + j) j))
        let R4 := Complex.ofReal (z.normSq ^ j)
        let R5 := Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1)))
        change R1 * (R2 * R3 * R4 * R5) = R1 * (R2 * R3) * R5 * R4
        rw [Complex.mul_assoc (R2 * R3) R4 R5, Complex.mul_comm R4 R5, ← Complex.mul_assoc (R2 * R3) R5 R4,
            ← Complex.mul_assoc R1 (R2 * R3 * R5) R4, ← Complex.mul_assoc R1 (R2 * R3) R5]
      rw [hre_c, hreal, Complex.ofReal_mul, Complex.mul_assoc, ← Complex.ofReal_mul]; rfl
    -- Pull `fact(p+1)*fact(q+1)` into the `csum K`
    have hC_split : C = (z.conj ^ p * z ^ q * Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))) *
        Complex.ofNat (fact (p + 1) * fact (q + 1)) := by
      show Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
        Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) = _
      rw [Complex.mul_assoc (Complex.ofNat _), Complex.mul_assoc (Complex.ofNat _), Complex.mul_comm (Complex.ofNat _)]
    rw [hC_split, Complex.mul_assoc, csum_mul_left K]
    have hfun2 : (fun j => Complex.ofNat (fact (p + 1) * fact (q + 1)) *
        ((Complex.ofNat (choose (p + 1 + j) j) * Complex.ofNat (choose (q + 1 + j) j) * z.conj ^ j * z ^ j) *
          Complex.ofReal (Real.ofNat (fact (p + q) * fact j) / Real.ofNat (fact (p + q + j + 1))))) =
        (fun j => Complex.ofNat (fact (p + q)) * Complex.ofReal (bergmanCoeff p q j * z.normSq ^ j)) :=
      funext hcoeff_eq
    rw [hfun2, ← csum_mul_left K, ← Complex.ofReal_rsum]
    have hV : Complex.ofReal (((1 - z.normSq) * (1 - z.normSq)) *
        rsum K (fun j => bergmanCoeff p q j * z.normSq ^ j)) =
        Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) *
        Complex.ofReal (rsum K (fun j => bergmanCoeff p q j * z.normSq ^ j)) :=
      Complex.ofReal_mul _ _
    rw [hV]
    let Z := z.conj ^ p * z ^ q
    let V := Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
    let F := Complex.ofNat (fact (p + q))
    let S := Complex.ofReal (rsum K (fun j => bergmanCoeff p q j * z.normSq ^ j))
    change Z * V * (F * S) = F * z.conj ^ p * z ^ q * (V * S)
    have hZ : F * z.conj ^ p * z ^ q = F * Z := Complex.mul_assoc F (z.conj ^ p) (z ^ q)
    rw [hZ]
    calc Z * V * (F * S)
        = Z * (V * F) * S := by rw [Complex.mul_assoc Z V, ← Complex.mul_assoc V F S, ← Complex.mul_assoc Z (V * F) S]
      _ = Z * (F * V) * S := by rw [Complex.mul_comm V F]
      _ = (Z * F) * (V * S) := by rw [← Complex.mul_assoc Z F V, Complex.mul_assoc (Z * F) V S]
      _ = (F * Z) * (V * S) := by rw [Complex.mul_comm Z F]
  rw [hfun_eq, ← hrhs_eq]
  exact hint_double

/-- Exact Bergman moment `J_{p,q}(z)` has disk integral bounded near `(p+q)! z̄^p z^q` with explicit
error `≤ (p+q)! p q (1 - |z|²)`, and for `p = q = 0` equals `1` identically. -/
theorem bergmanMoment_hasDiskIntegral_and_bound {z : Complex} (hz : openDisk z) (p q : Nat) :
    ∃ J : Complex,
      HasDiskIntegral (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w) J ∧
      (J - Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q).abs ≤
        Real.ofNat (fact (p + q) * p * q) * (1 - z.normSq) := by
  have hz_abs_lt : z.abs < 1 := by
    have h1 : z.normSq < 1 := hz
    have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2 : Real.sqrt z.normSq < Real.sqrt 1 := by
      apply Classical.byContradiction; intro hge
      have hle := Real.not_lt.mp hge
      have s1 := Real.mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg 1)
      have s2 := Real.mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg z.normSq)
      have s3 := Real.le_trans s1 s2
      rw [Real.sqrt_sq (Complex.normSq_nonneg z), Real.sqrt_sq (Real.le_of_lt h01)] at s3
      exact Real.lt_irrefl 1 (Real.lt_of_le_of_lt s3 h1)
    have hsq1 : Real.sqrt 1 = 1 := Real.sqrt_eq_of_sq (Real.le_of_lt h01) (Real.mul_one 1)
    rwa [hsq1] at h2
  have hz_abs_nn : 0 ≤ z.abs := Complex.abs_nonneg z
  have hx0 : 0 ≤ z.normSq := Complex.normSq_nonneg z
  have hx1 : z.normSq < 1 := hz
  have h1mx_pos : 0 < 1 - z.normSq := by
    have := Real.add_lt_add_right hx1 (-z.normSq); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  -- The real partial sums `S_K := (1 - x)^2 * ∑_{j=0}^{K-1} a_{p,q}(j) x^j` are Cauchy (monotone & bounded by 1)
  let x := z.normSq
  let S : Nat → Real := fun K => ((1 - x) * (1 - x)) * rsum K (fun j => bergmanCoeff p q j * x ^ j)
  have hS_cauchy : Real.IsCauchy S := by
    intro ε hε
    obtain ⟨K1, hK1⟩ := Real.tendsto_poly_mul_pow hx0 hx1 1 (ε / 2) (Real.half_pos hε)
    obtain ⟨K2, hK2⟩ := Real.tendsto_poly_mul_pow hx0 hx1 0 (ε / 2) (Real.half_pos hε)
    -- Tail bound: for `K ≤ M`, `0 ≤ S M - S K ≤ (K + 1) x^K`!
    have htail : ∀ K M : Nat, K ≤ M →
        0 ≤ S M - S K ∧ S M - S K ≤ Real.ofNat (K + 1) * x ^ K := by
      intro K M hKM
      have hdiff_le : ∀ K M : Nat, K ≤ M →
          0 ≤ rsum M (fun j => bergmanCoeff p q j * x ^ j) - rsum K (fun j => bergmanCoeff p q j * x ^ j) ∧
          rsum M (fun j => bergmanCoeff p q j * x ^ j) - rsum K (fun j => bergmanCoeff p q j * x ^ j) ≤
          rsum M (fun j => Real.ofNat (j + 1) * x ^ j) - rsum K (fun j => Real.ofNat (j + 1) * x ^ j) := by
        intro K M hKM; induction hKM with
        | refl => rw [Real.sub_self, Real.sub_self]; exact ⟨Real.le_refl 0, Real.le_refl 0⟩
        | step _ ih =>
          rename_i m _
          simp only [rsum]
          have hnn : 0 ≤ bergmanCoeff p q m * x ^ m :=
            Real.mul_nonneg (bergmanCoeff_nonneg p q m) (Real.pow_nonneg hx0 m)
          have hle : bergmanCoeff p q m * x ^ m ≤ Real.ofNat (m + 1) * x ^ m :=
            Real.mul_le_mul_of_nonneg_right (bergmanCoeff_bounds p q m).1 (Real.pow_nonneg hx0 m)
          have hsub_add : ∀ a b c : Real, (a + b) - c = (a - c) + b := fun a b c => by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm b (-c), ← Real.add_assoc]
          rw [hsub_add, hsub_add]
          constructor
          · have := Real.add_le_add ih.1 hnn; rwa [Real.add_zero] at this
          · exact Real.add_le_add ih.2 hle
      obtain ⟨hd0, hd1⟩ := hdiff_le K M hKM
      have hsq_nn : 0 ≤ (1 - x) * (1 - x) := Real.mul_nonneg (Real.le_of_lt h1mx_pos) (Real.le_of_lt h1mx_pos)
      have hS_eq : S M - S K = ((1 - x) * (1 - x)) *
          (rsum M (fun j => bergmanCoeff p q j * x ^ j) - rsum K (fun j => bergmanCoeff p q j * x ^ j)) :=
        (Real.mul_sub _ _ _).symm
      rw [hS_eq]
      refine ⟨Real.mul_nonneg hsq_nn hd0, ?_⟩
      have h1 := Real.mul_le_mul_of_nonneg_left hd1 hsq_nn
      rw [Real.mul_sub ((1 - x) * (1 - x)) (rsum M (fun j => Real.ofNat (j + 1) * x ^ j)),
          rsum_arith_geom x M, rsum_arith_geom x K] at h1
      -- `(1 - (M+1)x^M + M x^{M+1}) - (1 - (K+1)x^K + K x^{K+1}) ≤ (K + 1) x^K`
      have hM_le1 : 1 - Real.ofNat (M + 1) * x ^ M + Real.ofNat M * x ^ (M + 1) ≤ 1 := by
        have hMx : Real.ofNat M * x ^ (M + 1) ≤ Real.ofNat (M + 1) * x ^ M := by
          have h1' : Real.ofNat M ≤ Real.ofNat (M + 1) := Real.ofNat_le_ofNat (Nat.le_succ M)
          have h2' : x ^ (M + 1) ≤ x ^ M := by
            change x * x ^ M ≤ x ^ M
            have := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hx1) (Real.pow_nonneg hx0 M)
            rwa [Real.one_mul] at this
          exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h1' (Real.pow_nonneg hx0 (M + 1)))
            (Real.mul_le_mul_of_nonneg_left h2' (Real.ofNat_nonneg (M + 1)))
        have hdiff_le0 : -(Real.ofNat (M + 1) * x ^ M) + Real.ofNat M * x ^ (M + 1) ≤ 0 := by
          have := Real.add_le_add_left hMx (-(Real.ofNat (M + 1) * x ^ M))
          rwa [Real.neg_add_cancel] at this
        have h2' := Real.add_le_add_left hdiff_le0 1; rw [Real.add_zero] at h2'
        rwa [Real.sub_eq_add_neg, Real.add_assoc]
      have hK_ge : 1 - Real.ofNat (K + 1) * x ^ K ≤ 1 - Real.ofNat (K + 1) * x ^ K + Real.ofNat K * x ^ (K + 1) := by
        have hnn := Real.mul_nonneg (Real.ofNat_nonneg K) (Real.pow_nonneg hx0 (K + 1))
        have := Real.add_le_add_left hnn (1 - Real.ofNat (K + 1) * x ^ K); rwa [Real.add_zero] at this
      have hsub_le : (1 - Real.ofNat (M + 1) * x ^ M + Real.ofNat M * x ^ (M + 1)) -
          (1 - Real.ofNat (K + 1) * x ^ K + Real.ofNat K * x ^ (K + 1)) ≤ Real.ofNat (K + 1) * x ^ K := by
        have h2' := Real.add_le_add hM_le1 (Real.neg_le_neg hK_ge)
        rw [← Real.sub_eq_add_neg, ← Real.sub_eq_add_neg] at h2'
        have hrhs : 1 - (1 - Real.ofNat (K + 1) * x ^ K) = Real.ofNat (K + 1) * x ^ K := by
          simp only [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
          rw [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
        rwa [hrhs] at h2'
      exact Real.le_trans h1 hsub_le
    refine ⟨K1, fun m n hm hn => ?_⟩
    have hK_lt : ∀ K : Nat, K1 ≤ K → Real.ofNat (K + 1) * x ^ K < ε / 2 := fun K hK => by
      have h := hK1 K hK
      dsimp only [] at h
      have hpow1 : (K + 1) ^ 1 = K + 1 := Nat.pow_one (K + 1)
      rw [hpow1, Real.sub_zero, Real.abs_of_nonneg (Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg hx0 K))] at h
      exact h
    have hhalf_lt : ε / 2 < ε := by
      have h1 := Real.add_lt_add_left (Real.half_pos hε) (ε / 2)
      rw [Real.add_zero, Real.add_halves] at h1; exact h1
    by_cases hmn : m ≤ n
    · obtain ⟨h0, h1⟩ := htail m n hmn
      rw [← Real.abs_neg, Real.neg_sub, Real.abs_of_nonneg h0]
      exact Real.lt_trans (Real.lt_of_le_of_lt h1 (hK_lt m hm)) hhalf_lt
    · have hnm : n ≤ m := by omega
      obtain ⟨h0, h1⟩ := htail n m hnm
      rw [Real.abs_of_nonneg h0]
      exact Real.lt_trans (Real.lt_of_le_of_lt h1 (hK_lt n hn)) hhalf_lt
  obtain ⟨S_lim, hS_lim⟩ := Real.cauchy_complete hS_cauchy
  -- Bounds on `S_lim`: `|S_lim - 1| ≤ p * q * (1 - x)`!
  have hS_lim_bound : Real.abs (S_lim - 1) ≤ Real.ofNat (p * q) * (1 - x) := by
    -- Show `1 - p * q * (1 - x) ≤ S_lim ≤ 1` by passing to limit in `K`!
    have hS_le1 : ∀ K : Nat, S K ≤ 1 := by
      intro K
      have hsq_nn : 0 ≤ (1 - x) * (1 - x) := Real.mul_nonneg (Real.le_of_lt h1mx_pos) (Real.le_of_lt h1mx_pos)
      have h1 : S K ≤ ((1 - x) * (1 - x)) * rsum K (fun j => Real.ofNat (j + 1) * x ^ j) :=
        Real.mul_le_mul_of_nonneg_left
          (rsum_le_rsum K _ _ (fun j _ => Real.mul_le_mul_of_nonneg_right (bergmanCoeff_bounds p q j).1 (Real.pow_nonneg hx0 j)))
          hsq_nn
      rw [rsum_arith_geom x K] at h1
      have h2 : 1 - Real.ofNat (K + 1) * x ^ K + Real.ofNat K * x ^ (K + 1) ≤ 1 := by
        have hKx : Real.ofNat K * x ^ (K + 1) ≤ Real.ofNat (K + 1) * x ^ K := by
          have s1 := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (Nat.le_succ K)) (Real.pow_nonneg hx0 (K + 1))
          have s2 : x ^ (K + 1) ≤ x ^ K := by
            change x * x ^ K ≤ x ^ K
            have := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hx1) (Real.pow_nonneg hx0 K); rwa [Real.one_mul] at this
          exact Real.le_trans s1 (Real.mul_le_mul_of_nonneg_left s2 (Real.ofNat_nonneg (K + 1)))
        have hneg : -(Real.ofNat (K + 1) * x ^ K) + Real.ofNat K * x ^ (K + 1) ≤ 0 := by
          have := Real.add_le_add_left hKx (-(Real.ofNat (K + 1) * x ^ K)); rwa [Real.neg_add_cancel] at this
        have h3 := Real.add_le_add_left hneg 1; rw [Real.add_zero] at h3
        rwa [Real.sub_eq_add_neg, Real.add_assoc]
      exact Real.le_trans h1 h2
    have hS_lim_le1 : S_lim ≤ 1 := Real.tendsto_le hS_lim (fun ε hε => ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩) hS_le1
    have hS_ge : ∀ K : Nat, (1 - Real.ofNat (K + 1) * x ^ K) - Real.ofNat (p * q) * (1 - x) ≤ S K := by
      intro K
      have hsq_nn : 0 ≤ (1 - x) * (1 - x) := Real.mul_nonneg (Real.le_of_lt h1mx_pos) (Real.le_of_lt h1mx_pos)
      have hdiff_le : rsum K (fun j => Real.ofNat (j + 1) * x ^ j) - rsum K (fun j => bergmanCoeff p q j * x ^ j) ≤
          Real.ofNat (p * q) * rsum K (fun j => x ^ j) := by
        rw [← rsum_sub, rsum_mul_left]
        apply rsum_le_rsum; intro j _
        rw [← Real.sub_mul]
        exact Real.mul_le_mul_of_nonneg_right (bergmanCoeff_bounds p q j).2 (Real.pow_nonneg hx0 j)
      have h1 := Real.mul_le_mul_of_nonneg_left hdiff_le hsq_nn
      rw [Real.mul_sub, rsum_arith_geom x K] at h1
      have h2 : ((1 - x) * (1 - x)) * (Real.ofNat (p * q) * rsum K (fun j => x ^ j)) ≤ Real.ofNat (p * q) * (1 - x) := by
        have heq : ((1 - x) * (1 - x)) * (Real.ofNat (p * q) * rsum K (fun j => x ^ j)) =
            Real.ofNat (p * q) * ((1 - x) * ((1 - x) * rsum K (fun j => x ^ j))) := by
          rw [Real.mul_comm ((1 - x) * (1 - x)) (Real.ofNat (p * q) * rsum K (fun j => x ^ j)),
              Real.mul_assoc (Real.ofNat (p * q)), Real.mul_comm (rsum K (fun j => x ^ j)),
              Real.mul_assoc (1 - x) (1 - x)]
        rw [heq, rsum_geom x K]
        have h1mxK : 1 - x ^ K ≤ 1 := by
          have := Real.add_le_add_left (Real.neg_le_neg (Real.pow_nonneg hx0 K)) 1
          have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h00, Real.add_zero, ← Real.sub_eq_add_neg] at this; exact this
        have s1 := Real.mul_le_mul_of_nonneg_left h1mxK (Real.le_of_lt h1mx_pos); rw [Real.mul_one] at s1
        exact Real.mul_le_mul_of_nonneg_left s1 (Real.ofNat_nonneg (p * q))
      have h3 := Real.le_trans h1 h2
      have hK_nn : 0 ≤ Real.ofNat K * x ^ (K + 1) := Real.mul_nonneg (Real.ofNat_nonneg K) (Real.pow_nonneg hx0 (K + 1))
      have h4 : (1 - Real.ofNat (K + 1) * x ^ K) - S K ≤ Real.ofNat (p * q) * (1 - x) := by
        have s := Real.add_le_add_right hK_nn (1 - Real.ofNat (K + 1) * x ^ K); rw [Real.zero_add, Real.add_comm] at s
        have s' := Real.add_le_add_right s (-S K); rw [← Real.sub_eq_add_neg, ← Real.sub_eq_add_neg] at s'
        exact Real.le_trans s' h3
      have h5 := Real.add_le_add_right h4 (S K - Real.ofNat (p * q) * (1 - x))
      have hl : (1 - Real.ofNat (K + 1) * x ^ K - S K) + (S K - Real.ofNat (p * q) * (1 - x)) =
          (1 - Real.ofNat (K + 1) * x ^ K) - Real.ofNat (p * q) * (1 - x) := by
        rw [Real.sub_eq_add_neg (1 - Real.ofNat (K + 1) * x ^ K) (S K),
            Real.sub_eq_add_neg (S K) (Real.ofNat (p * q) * (1 - x)),
            Real.sub_eq_add_neg (1 - Real.ofNat (K + 1) * x ^ K) (Real.ofNat (p * q) * (1 - x)),
            Real.add_assoc (1 - Real.ofNat (K + 1) * x ^ K) (-S K),
            ← Real.add_assoc (-S K) (S K), Real.neg_add_cancel, Real.zero_add]
      have hr : Real.ofNat (p * q) * (1 - x) + (S K - Real.ofNat (p * q) * (1 - x)) = S K := by
        rw [Real.sub_eq_add_neg (S K), Real.add_comm (S K), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
      rwa [hl, hr] at h5
    have hlow_tendsto : Real.Tendsto (fun K => (1 - Real.ofNat (K + 1) * x ^ K) - Real.ofNat (p * q) * (1 - x))
        (1 - Real.ofNat (p * q) * (1 - x)) := by
      have hconst1 : Real.Tendsto (fun _ => (1 : Real)) 1 :=
        fun ε hε => ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩
      have h1 : Real.Tendsto (fun K => 1 - Real.ofNat (K + 1) * x ^ K) 1 := by
        have ht := Real.tendsto_sub hconst1 (Real.tendsto_poly_mul_pow hx0 hx1 1)
        rw [Real.sub_zero] at ht
        have hfun : (fun K => 1 - Real.ofNat ((K + 1) ^ 1) * x ^ K) = (fun K => 1 - Real.ofNat (K + 1) * x ^ K) :=
          funext fun K => by rw [Nat.pow_one]
        rwa [hfun] at ht
      exact Real.tendsto_sub h1 (fun ε hε => ⟨0, fun _ _ => by rw [Real.sub_self, Real.abs_of_nonneg (Real.le_refl 0)]; exact hε⟩)
    have hS_lim_ge : 1 - Real.ofNat (p * q) * (1 - x) ≤ S_lim :=
      Real.tendsto_le hlow_tendsto hS_lim hS_ge
    rw [Real.abs_le]; constructor
    · have h1 := Real.add_le_add_right hS_lim_ge (-1)
      rw [Real.sub_eq_add_neg, Real.add_comm 1, Real.add_assoc, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg] at h1
      exact h1
    · have h1 := Real.add_le_add_right hS_lim_le1 (-1)
      rw [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at h1
      exact Real.le_trans h1 (Real.mul_nonneg (Real.ofNat_nonneg (p * q)) (Real.le_of_lt h1mx_pos))
  -- Now apply `hasDiskIntegral_of_uniform_limit` to the truncated functions `g_K`!
  let J : Complex := Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * Complex.ofReal S_lim
  refine ⟨J, ?_, ?_⟩
  · apply hasDiskIntegral_of_uniform_limit
      (g := fun K w => Complex.ofReal ((ν w) ^ (p + q)) *
        (Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
          Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) *
          nbSum (p + 1) K (z.conj * w) * nbSum (q + 1) K (z * w.conj)))
      (I := fun K => Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * Complex.ofReal (S K))
    · intro K; exact hasDiskIntegral_bergman_trunc z p q K
    · -- Uniform convergence of `g_K → f` on `cl(𝔻)` from `nbSum_uniform_approx`!
      intro ε hε
      let C : Complex := Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
        Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
      have h1mr_pos : 0 < 1 - z.abs := by
        have := Real.add_lt_add_right hz_abs_lt (-z.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
      have h1mr_ne : 1 - z.abs ≠ 0 := fun h => by rw [h] at h1mr_pos; exact Real.lt_irrefl 0 h1mr_pos
      let M1 : Real := (Real.inv (1 - z.abs)) ^ (p + 2)
      let M2 : Real := (Real.inv (1 - z.abs)) ^ (q + 2)
      have hM1_nn : 0 ≤ M1 := Real.pow_nonneg (Real.le_of_lt (Real.inv_pos h1mr_pos)) (p + 2)
      have hM2_nn : 0 ≤ M2 := Real.pow_nonneg (Real.le_of_lt (Real.inv_pos h1mr_pos)) (q + 2)
      have hB_pos : 0 < (C.abs + 1) * (M1 + M2 + 1) := by
        have h1p : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
        have s1 := Real.add_lt_add_of_le_of_lt (Complex.abs_nonneg C) h1p; rw [Real.zero_add] at s1
        have s2 := Real.add_le_add hM1_nn hM2_nn; rw [Real.add_zero] at s2
        have s3 := Real.add_lt_add_of_le_of_lt s2 h1p; rw [Real.zero_add] at s3
        exact Real.mul_pos s1 s3
      let δ := Real.min 1 ((ε / 2) / ((C.abs + 1) * (M1 + M2 + 1)))
      have hδ_pos : 0 < δ := Real.min_pos (Real.ofRat_lt_ofRat.mpr (by decide)) (Real.div_pos (Real.half_pos hε) hB_pos)
      obtain ⟨K1, hK1⟩ := nbSum_uniform_approx (p + 1) hz_abs_nn hz_abs_lt δ hδ_pos
      obtain ⟨K2, hK2⟩ := nbSum_uniform_approx (q + 1) hz_abs_nn hz_abs_lt δ hδ_pos
      refine ⟨max K1 K2, fun K hK w hw => ?_⟩
      have hw_abs : w.abs ≤ 1 := closedDisk_abs_le_one hw
      have hu1 : (z.conj * w).abs ≤ z.abs := by
        rw [Complex.abs_mul, Complex.abs_conj]
        have := Real.mul_le_mul_of_nonneg_left hw_abs hz_abs_nn; rwa [Real.mul_one] at this
      have hu2 : (z * w.conj).abs ≤ z.abs := by
        rw [Complex.abs_mul, Complex.abs_conj]
        have := Real.mul_le_mul_of_nonneg_left hw_abs hz_abs_nn; rwa [Real.mul_one] at this
      have he1 : ((1 - z.conj * w).inv ^ (p + 2) - nbSum (p + 1) K (z.conj * w)).abs < δ :=
        hK1 K (Nat.le_trans (Nat.le_max_left _ _) hK) (z.conj * w) hu1
      have he2 : ((1 - z * w.conj).inv ^ (q + 2) - nbSum (q + 1) K (z * w.conj)).abs < δ :=
        hK2 K (Nat.le_trans (Nat.le_max_right _ _) hK) (z * w.conj) hu2
      have hinv_le : ∀ u : Complex, u.abs ≤ z.abs → (1 - u).inv.abs ≤ Real.inv (1 - z.abs) := fun u hu => by
        have hge : 1 - z.abs ≤ (1 - u).abs := by
          have h1 : 1 - z.abs ≤ 1 - u.abs := by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
          exact Real.le_trans h1 (@Complex.abs_one_sub_ge u)
        have hpos : 0 < (1 - u).abs := Real.lt_of_lt_of_le h1mr_pos hge
        have hne : 1 - u ≠ 0 := fun h => by rw [h, Complex.abs_zero] at hpos; exact Real.lt_irrefl 0 hpos
        have hne_a : (1 - u).abs ≠ 0 := fun h => by rw [h] at hpos; exact Real.lt_irrefl 0 hpos
        rw [Complex.abs_inv_eq hne]
        have s1 := Real.mul_le_mul_of_nonneg_right hge (Real.le_of_lt (Real.inv_pos hpos))
        rw [Real.mul_inv_cancel hne_a] at s1
        have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos h1mr_pos))
        rw [← Real.mul_assoc, Real.mul_comm (Real.inv (1 - z.abs)), Real.mul_inv_cancel h1mr_ne,
            Real.one_mul, Real.mul_one] at s2; exact s2
      have hA_le : ((1 - z.conj * w).inv ^ (p + 2)).abs ≤ M1 := by
        rw [Complex.abs_pow]; exact Real.pow_le_pow_left (Complex.abs_nonneg _) (hinv_le _ hu1) (p + 2)
      have hB_le : ((1 - z * w.conj).inv ^ (q + 2)).abs ≤ M2 := by
        rw [Complex.abs_pow]; exact Real.pow_le_pow_left (Complex.abs_nonneg _) (hinv_le _ hu2) (q + 2)
      have hnb2_le : (nbSum (q + 1) K (z * w.conj)).abs ≤ M2 + 1 := by
        have htri := Complex.abs_add_le ((1 - z * w.conj).inv ^ (q + 2))
          (-((1 - z * w.conj).inv ^ (q + 2) - nbSum (q + 1) K (z * w.conj)))
        have heq : (1 - z * w.conj).inv ^ (q + 2) + -((1 - z * w.conj).inv ^ (q + 2) - nbSum (q + 1) K (z * w.conj)) =
            nbSum (q + 1) K (z * w.conj) := by
          simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg]
          rw [← Complex.add_assoc, Complex.add_neg_cancel, Complex.zero_add]
        rw [heq, Complex.abs_neg] at htri
        exact Real.le_trans htri (Real.add_le_add hB_le (Real.le_of_lt (Real.lt_of_lt_of_le he2 (Real.min_le_left _ _))))
      have hν_le : (Complex.ofReal ((ν w) ^ (p + q))).abs ≤ 1 := by
        rw [Complex.abs_ofReal]
        have hν0 : 0 ≤ ν w := by
          unfold ν; have h1 : w.normSq ≤ 1 := hw
          have := Real.add_le_add_right h1 (-w.normSq); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
        have hν1 : ν w ≤ 1 := by
          unfold ν
          have := Real.add_le_add_left (Real.neg_le_neg (Complex.normSq_nonneg w)) 1
          have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h00, Real.add_zero, ← Real.sub_eq_add_neg] at this; exact this
        rw [Real.abs_of_nonneg (Real.pow_nonneg hν0 (p + q))]
        have h1p : (1 : Real) ^ (p + q) = 1 := by
          clear hν0 hν1; induction (p + q) with
          | zero => rfl
          | succ n ihn => change (1 : Real) * 1 ^ n = 1; rw [ihn, Real.mul_one]
        rw [← h1p]; exact Real.pow_le_pow_left hν0 hν1 (p + q)
      -- Factor `f w - g_K w = ν^{p+q} * C * ((A - A') * B' + A * (B - B'))`
      let A := (1 - z.conj * w).inv ^ (p + 2)
      let A' := nbSum (p + 1) K (z.conj * w)
      let B := (1 - z * w.conj).inv ^ (q + 2)
      let B' := nbSum (q + 1) K (z * w.conj)
      have hdiff_eq : Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w -
          Complex.ofReal ((ν w) ^ (p + q)) * (C * A' * B') =
          Complex.ofReal ((ν w) ^ (p + q)) * C * ((A - A') * B' + A * (B - B')) := by
        unfold kzTerm
        have hkz : Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
            Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) * A * B = C * A * B := rfl
        rw [hkz, ← Complex.mul_sub, Complex.mul_assoc C A B, Complex.mul_assoc C A' B',
            ← Complex.mul_sub C (A * B) (A' * B'), ← Complex.mul_assoc]
        congr 1
        rw [Complex.sub_mul, Complex.mul_sub]
        simp only [Complex.sub_eq_add_neg]
        calc A * B + -(A' * B')
            = A * B + (-(A * B') + (A * B' + -(A' * B'))) := by
              rw [← Complex.add_assoc (-(A * B')), Complex.neg_add_cancel, Complex.zero_add]
          _ = (A * B + -(A * B')) + (A * B' + -(A' * B')) := by rw [← Complex.add_assoc (A * B)]
          _ = (A * B' + -(A' * B')) + (A * B + -(A * B')) := Complex.add_comm _ _
      rw [hdiff_eq, Complex.abs_mul, Complex.abs_mul]
      have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have hprod_bound : ((A - A') * B' + A * (B - B')).abs < (M1 + M2 + 1) * δ := by
        have hp1 : ((A - A') * B').abs < (M2 + 1) * δ := by
          rw [Complex.abs_mul]
          have hM21_pos : 0 < M2 + 1 := by
            have := Real.add_lt_add_of_le_of_lt hM2_nn h01; rwa [Real.zero_add] at this
          have s1 := Real.mul_le_mul_of_nonneg_left hnb2_le (Complex.abs_nonneg (A - A'))
          have s2 := Real.mul_lt_mul_of_pos_right he1 hM21_pos
          rw [Real.mul_comm δ (M2 + 1)] at s2
          exact Real.lt_of_le_of_lt s1 s2
        have hp2 : (A * (B - B')).abs ≤ M1 * δ := by
          rw [Complex.abs_mul]
          exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hA_le (Complex.abs_nonneg (B - B')))
            (Real.mul_le_mul_of_nonneg_left (Real.le_of_lt he2) hM1_nn)
        have hsum := Real.add_lt_add_of_le_of_lt hp2 hp1
        have hrhs : M1 * δ + (M2 + 1) * δ = (M1 + M2 + 1) * δ := by
          rw [← Real.right_distrib, Real.add_assoc M1 M2 1]
        rw [hrhs, Real.add_comm] at hsum
        exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum
      have hC_le : (Complex.ofReal ((ν w) ^ (p + q))).abs * C.abs ≤ C.abs + 1 := by
        have s1 := Real.mul_le_mul_of_nonneg_right hν_le (Complex.abs_nonneg C); rw [Real.one_mul] at s1
        have s2 := Real.add_le_add_left (Real.le_of_lt h01) C.abs
        rw [Real.add_zero] at s2
        exact Real.le_trans s1 s2
      have hC1_pos : 0 < C.abs + 1 := by
        have := Real.add_lt_add_of_le_of_lt (Complex.abs_nonneg C) h01
        rwa [Real.zero_add] at this
      have hfin1 := Real.mul_le_mul_of_nonneg_right hC_le (Complex.abs_nonneg ((A - A') * B' + A * (B - B')))
      have hfin2 := Real.mul_lt_mul_of_pos_left hprod_bound hC1_pos
      rw [← Real.mul_assoc] at hfin2
      have hBne : (C.abs + 1) * (M1 + M2 + 1) ≠ 0 := fun h => by rw [h] at hB_pos; exact Real.lt_irrefl 0 hB_pos
      have hfin3 : ((C.abs + 1) * (M1 + M2 + 1)) * δ ≤ ε / 2 := by
        have s := Real.mul_le_mul_of_nonneg_left (Real.min_le_right 1 ((ε / 2) / ((C.abs + 1) * (M1 + M2 + 1)))) (Real.le_of_lt hB_pos)
        rwa [Real.mul_comm ((C.abs + 1) * (M1 + M2 + 1)) (ε / 2 / _), Real.div_mul_cancel hBne] at s
      have hhalf_lt : ε / 2 < ε := by
        have := Real.add_lt_add_left (Real.half_pos hε) (ε / 2); rwa [Real.add_zero, Real.add_halves] at this
      exact Real.lt_trans (Real.lt_of_lt_of_le (Real.lt_of_le_of_lt hfin1 hfin2) hfin3) hhalf_lt
    · exact Complex.tendsto_mul_left (Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q) (Complex.tendsto_ofReal hS_lim)
  · -- Bound `|J - (p+q)! z̄^p z^q| ≤ (p+q)! * p * q * (1 - |z|²)`
    have hfact : J - Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q =
        (Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q) * Complex.ofReal (S_lim - 1) := by
      show (Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q) * Complex.ofReal S_lim -
        Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q = _
      rw [Complex.ofReal_sub, Complex.mul_sub]
      congr 1
      change Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q =
        Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * 1
      exact (Complex.mul_one _).symm
    rw [hfact, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul, Complex.abs_ofReal,
        Complex.abs_pow, Complex.abs_pow, Complex.abs_conj]
    have hf_abs : (Complex.ofNat (fact (p + q))).abs = Real.ofNat (fact (p + q)) := by
      unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
    rw [hf_abs]
    have h1pow : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by
      induction n with | zero => rfl | succ n ihn => change (1 : Real) * 1 ^ n = 1; rw [ihn, Real.mul_one]
    have hz_pow_le1 : z.abs ^ p * z.abs ^ q ≤ 1 := by
      have hp1 : z.abs ^ p ≤ 1 := by
        rw [← h1pow p]; exact Real.pow_le_pow_left hz_abs_nn (Real.le_of_lt hz_abs_lt) p
      have hq1 : z.abs ^ q ≤ 1 := by
        rw [← h1pow q]; exact Real.pow_le_pow_left hz_abs_nn (Real.le_of_lt hz_abs_lt) q
      have s1 := Real.mul_le_mul_of_nonneg_right hp1 (Real.pow_nonneg hz_abs_nn q); rw [Real.one_mul] at s1
      exact Real.le_trans s1 hq1
    have hcoef_le : Real.ofNat (fact (p + q)) * z.abs ^ p * z.abs ^ q ≤ Real.ofNat (fact (p + q)) := by
      rw [Real.mul_assoc]
      have s := Real.mul_le_mul_of_nonneg_left hz_pow_le1 (Real.ofNat_nonneg (fact (p + q)))
      rwa [Real.mul_one] at s
    have h1 := Real.mul_le_mul_of_nonneg_right hcoef_le (Real.abs_nonneg (S_lim - 1))
    have h2 := Real.mul_le_mul_of_nonneg_left hS_lim_bound (Real.ofNat_nonneg (fact (p + q)))
    have hrhs : Real.ofNat (fact (p + q)) * (Real.ofNat (p * q) * (1 - z.normSq)) =
        Real.ofNat (fact (p + q) * p * q) * (1 - z.normSq) := by
      rw [← Real.mul_assoc, ← Real.ofNat_mul, Nat.mul_assoc]
    rw [← hrhs]
    exact Real.le_trans h1 h2

/-- Normalized Bergman kernel has unit disk integral: `∫_𝔻 |k_z(w)|² dA(w) = 1` for all `z ∈ 𝔻`. -/
theorem kzSq_hasDiskIntegral_one {z : Complex} (hz : openDisk z) :
    HasDiskIntegral (kzSq z) 1 := by
  obtain ⟨J, hJ, hbound⟩ := bergmanMoment_hasDiskIntegral_and_bound hz 0 0
  have hfun : (fun w => Complex.ofReal ((ν w) ^ (0 + 0)) * kzTerm z 0 0 w) = kzSq z := by
    funext w
    have h1 : Complex.ofReal ((ν w) ^ (0 + 0)) = 1 := rfl
    rw [h1, Complex.one_mul, kzTerm_zero]
  rw [hfun] at hJ
  have hJ1 : J = 1 := by
    have h0 : Complex.ofNat (fact (0 + 0)) * z.conj ^ 0 * z ^ 0 = 1 := by
      change 1 * 1 * 1 = 1; rw [Complex.mul_one, Complex.mul_one]
    have hrhs0 : Real.ofNat (fact (0 + 0) * 0 * 0) * (1 - z.normSq) = 0 := by
      have : fact (0 + 0) * 0 * 0 = 0 := by omega
      rw [this]; exact Real.zero_mul _
    rw [h0, hrhs0] at hbound
    have habs0 : (J - 1).abs = 0 := Real.le_antisymm hbound (Complex.abs_nonneg (J - 1))
    have hsub0 : J - 1 = 0 := by
      apply Classical.byContradiction; intro hne
      have hpos : 0 < (J - 1).abs := by
        unfold Complex.abs
        have hnsq_pos : 0 < (J - 1).normSq := by
          rcases Real.lt_trichotomy 0 (J - 1).normSq with hlt | heq | hgt
          · exact hlt
          · exfalso; exact hne (Complex.normSq_eq_zero_iff.mp heq.symm)
          · exfalso; exact Real.lt_irrefl 0 (Real.lt_of_le_of_lt (Complex.normSq_nonneg _) hgt)
        apply Classical.byContradiction; intro hle
        have h0' : Real.sqrt (J - 1).normSq = 0 := Real.le_antisymm (Real.not_lt.mp hle) (Real.sqrt_nonneg _)
        have hsq := Real.sqrt_sq (Complex.normSq_nonneg (J - 1))
        rw [h0', Real.mul_zero] at hsq
        rw [← hsq] at hnsq_pos; exact Real.lt_irrefl 0 hnsq_pos
      rw [habs0] at hpos; exact Real.lt_irrefl 0 hpos
    have h1 := congrArg (fun t => t + 1) hsub0
    rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.neg_add_cancel, Complex.add_zero, Complex.zero_add] at h1
    exact h1
  rwa [hJ1] at hJ

/-- Exact Bergman moment boundary bound:
`|∫_𝔻 (1 - |w|²)^{p+q} kzTerm z p q w dA(w) - (p+q)! z̄^p z^q| ≤ (p+q)! p q (1 - |z|²)`. -/
theorem bergmanMoment_boundary_bound {z : Complex} (hz : openDisk z) (p q : Nat) :
    (diskIntegral (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w) -
      Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q).abs ≤
      Real.ofNat (fact (p + q) * p * q) * (1 - z.normSq) := by
  obtain ⟨J, hJ, hbound⟩ := bergmanMoment_hasDiskIntegral_and_bound hz p q
  rwa [diskIntegral_eq hJ]

/-! ## Section 5: Complete Affirmative Resolution of Problem 9 -/

/-! ### Section 5A: Continuity Combinators on `cl(𝔻)` and Pointwise Kernel Bounds -/

theorem Complex.conj_sub (z w : Complex) : (z - w).conj = z.conj - w.conj := by
  apply Complex.ext
  · rfl
  · change -(z.im - w.im) = -z.im - (-w.im)
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add]

theorem Real.pow_pos {x : Real} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact Real.ofRat_lt_ofRat.mpr (by decide)
  | succ n ih => exact Real.mul_pos hx ih

theorem ContinuousOnClosedDisk.bounded_pos {f : Complex → Complex} (hf : ContinuousOnClosedDisk f) :
    ∃ M : Real, 0 < M ∧ ∀ z : Complex, closedDisk z → (f z).abs ≤ M := by
  obtain ⟨M, hM, hb⟩ := hf.bounded
  have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
  refine ⟨M + 1, ?_, fun z hz => ?_⟩
  · have := Real.add_lt_add_of_le_of_lt hM h01; rwa [Real.zero_add] at this
  · have := Real.add_le_add_left (Real.le_of_lt h01) M; rw [Real.add_zero] at this
    exact Real.le_trans (hb z hz) this

theorem ContinuousOnClosedDisk.const (a : Complex) : ContinuousOnClosedDisk (fun _ => a) :=
  fun _ _ ε hε => ⟨1, Real.ofRat_lt_ofRat.mpr (by decide), fun _ _ _ => by rw [Complex.sub_self, Complex.abs_zero]; exact hε⟩

theorem ContinuousOnClosedDisk.id : ContinuousOnClosedDisk (fun w => w) :=
  fun _ _ ε hε => ⟨ε, hε, fun _ _ h => h⟩

theorem ContinuousOnClosedDisk.conj : ContinuousOnClosedDisk (fun w => w.conj) := by
  intro w0 _ ε hε
  refine ⟨ε, hε, fun w _ hw => ?_⟩
  rw [← Complex.conj_sub, Complex.abs_conj]; exact hw

theorem ContinuousOnClosedDisk.add {f g : Complex → Complex}
    (hf : ContinuousOnClosedDisk f) (hg : ContinuousOnClosedDisk g) :
    ContinuousOnClosedDisk (fun w => f w + g w) := by
  intro w0 hw0 ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf w0 hw0 (ε / 2) (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg w0 hw0 (ε / 2) (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun w hw hdist => ?_⟩
  have s1 := h1 w hw (Real.lt_of_lt_of_le hdist (Real.min_le_left _ _))
  have s2 := h2 w hw (Real.lt_of_lt_of_le hdist (Real.min_le_right _ _))
  have heq : (f w + g w) - (f w0 + g w0) = (f w - f w0) + (g w - g w0) := by
    simp only [Complex.sub_eq_add_neg, Complex.neg_add]
    rw [Complex.add_assoc (f w) (g w), ← Complex.add_assoc (g w) (-f w0),
        Complex.add_comm (g w) (-f w0), Complex.add_assoc (-f w0) (g w), ← Complex.add_assoc]
  rw [heq]
  have hsum := Real.add_lt_add s1 s2; rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum

theorem ContinuousOnClosedDisk.sub {f g : Complex → Complex}
    (hf : ContinuousOnClosedDisk f) (hg : ContinuousOnClosedDisk g) :
    ContinuousOnClosedDisk (fun w => f w - g w) := by
  intro w0 hw0 ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf w0 hw0 (ε / 2) (Real.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg w0 hw0 (ε / 2) (Real.half_pos hε)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun w hw hdist => ?_⟩
  have s1 := h1 w hw (Real.lt_of_lt_of_le hdist (Real.min_le_left _ _))
  have s2 := h2 w hw (Real.lt_of_lt_of_le hdist (Real.min_le_right _ _))
  have heq : (f w - g w) - (f w0 - g w0) = (f w - f w0) + -(g w - g w0) := by
    simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg]
    rw [Complex.add_assoc (f w) (-g w), ← Complex.add_assoc (-g w) (-f w0),
        Complex.add_comm (-g w) (-f w0), Complex.add_assoc (-f w0) (-g w), ← Complex.add_assoc]
  rw [heq]
  have s2' : (-(g w - g w0)).abs < ε / 2 := by rw [Complex.abs_neg]; exact s2
  have hsum := Real.add_lt_add s1 s2'; rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum

theorem ContinuousOnClosedDisk.mul {f g : Complex → Complex}
    (hf : ContinuousOnClosedDisk f) (hg : ContinuousOnClosedDisk g) :
    ContinuousOnClosedDisk (fun w => f w * g w) := by
  obtain ⟨Mf, hMf, hbf⟩ := hf.bounded_pos
  obtain ⟨Mg, hMg, hbg⟩ := hg.bounded_pos
  have hBpos : 0 < Mf + Mg := by
    have := Real.add_lt_add hMf hMg; rwa [Real.add_zero] at this
  have hBne : Mf + Mg ≠ 0 := fun h => by rw [h] at hBpos; exact Real.lt_irrefl 0 hBpos
  intro w0 hw0 ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf w0 hw0 ((ε / 2) / (Mf + Mg)) (Real.div_pos (Real.half_pos hε) hBpos)
  obtain ⟨δ2, hδ2, h2⟩ := hg w0 hw0 ((ε / 2) / (Mf + Mg)) (Real.div_pos (Real.half_pos hε) hBpos)
  refine ⟨Real.min δ1 δ2, Real.min_pos hδ1 hδ2, fun w hw hdist => ?_⟩
  have s1 := h1 w hw (Real.lt_of_lt_of_le hdist (Real.min_le_left _ _))
  have s2 := h2 w hw (Real.lt_of_lt_of_le hdist (Real.min_le_right _ _))
  have hdecomp : f w * g w - f w0 * g w0 = f w * (g w - g w0) + (f w - f w0) * g w0 := by
    rw [Complex.mul_sub, Complex.sub_mul]
    simp only [Complex.sub_eq_add_neg]
    calc f w * g w + -(f w0 * g w0)
        = f w * g w + (-(f w * g w0) + (f w * g w0 + -(f w0 * g w0))) := by
          rw [← Complex.add_assoc (-(f w * g w0)), Complex.neg_add_cancel, Complex.zero_add]
      _ = (f w * g w + -(f w * g w0)) + (f w * g w0 + -(f w0 * g w0)) := by rw [← Complex.add_assoc (f w * g w)]
  rw [hdecomp]
  have hfw_le : (f w).abs ≤ Mf + Mg := by
    have := Real.add_le_add_left (Real.le_of_lt hMg) Mf; rw [Real.add_zero] at this
    exact Real.le_trans (hbf w hw) this
  have hgw0_le : (g w0).abs ≤ Mf + Mg := by
    have := Real.add_le_add_right (Real.le_of_lt hMf) Mg; rw [Real.zero_add] at this
    exact Real.le_trans (hbg w0 hw0) this
  have hp1 : (f w * (g w - g w0)).abs < ε / 2 := by
    rw [Complex.abs_mul]
    have t1 := Real.mul_le_mul_of_nonneg_right hfw_le (Complex.abs_nonneg (g w - g w0))
    have t2 := Real.mul_lt_mul_of_pos_left s2 hBpos
    rw [Real.mul_comm (Mf + Mg) (ε / 2 / _), Real.div_mul_cancel hBne] at t2
    exact Real.lt_of_le_of_lt t1 t2
  have hp2 : ((f w - f w0) * g w0).abs < ε / 2 := by
    rw [Complex.abs_mul, Real.mul_comm]
    have t1 := Real.mul_le_mul_of_nonneg_right hgw0_le (Complex.abs_nonneg (f w - f w0))
    have t2 := Real.mul_lt_mul_of_pos_left s1 hBpos
    rw [Real.mul_comm (Mf + Mg) (ε / 2 / _), Real.div_mul_cancel hBne] at t2
    exact Real.lt_of_le_of_lt t1 t2
  have hsum := Real.add_lt_add hp1 hp2; rw [Real.add_halves] at hsum
  exact Real.lt_of_le_of_lt (Complex.abs_add_le _ _) hsum

theorem ContinuousOnClosedDisk.pow {f : Complex → Complex} (hf : ContinuousOnClosedDisk f) (n : Nat) :
    ContinuousOnClosedDisk (fun w => f w ^ n) := by
  induction n with
  | zero => exact ContinuousOnClosedDisk.const 1
  | succ n ih => exact hf.mul ih

theorem ContinuousOnClosedDisk.csum_fn (n : Nat) (f : Nat → Complex → Complex)
    (hf : ∀ k, k < n → ContinuousOnClosedDisk (f k)) :
    ContinuousOnClosedDisk (fun w => csum n (fun k => f k w)) := by
  induction n with
  | zero => exact ContinuousOnClosedDisk.const 0
  | succ n ih =>
    exact (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))).add (hf n (Nat.lt_succ_self n))

theorem ContinuousOnClosedDisk.ofReal_nu :
    ContinuousOnClosedDisk (fun w => Complex.ofReal (ν w)) := by
  have hfun : (fun w => Complex.ofReal (ν w)) = (fun w => (1 : Complex) - w * w.conj) := by
    funext w; unfold ν
    rw [Complex.ofReal_sub, Complex.mul_conj_eq_normSq]; rfl
  rw [hfun]
  exact (ContinuousOnClosedDisk.const 1).sub (ContinuousOnClosedDisk.id.mul ContinuousOnClosedDisk.conj)

theorem ContinuousOnClosedDisk.inv_of_lower_bound {f : Complex → Complex}
    (hf : ContinuousOnClosedDisk f) {m : Real} (hm : 0 < m)
    (hlb : ∀ w, closedDisk w → m ≤ (f w).abs) :
    ContinuousOnClosedDisk (fun w => (f w).inv) := by
  have hm2 : 0 < m * m := Real.mul_pos hm hm
  have hmne : m ≠ 0 := fun h => by rw [h] at hm; exact Real.lt_irrefl 0 hm
  have hm2ne : m * m ≠ 0 := fun h => by rw [h] at hm2; exact Real.lt_irrefl 0 hm2
  intro w0 hw0 ε hε
  obtain ⟨δ, hδ, h1⟩ := hf w0 hw0 (ε * (m * m)) (Real.mul_pos hε hm2)
  refine ⟨δ, hδ, fun w hw hdist => ?_⟩
  have hfw_ne : f w ≠ 0 := fun h => by
    have := hlb w hw; rw [h, Complex.abs_zero] at this
    exact Real.lt_irrefl 0 (Real.lt_of_lt_of_le hm this)
  have hfw0_ne : f w0 ≠ 0 := fun h => by
    have := hlb w0 hw0; rw [h, Complex.abs_zero] at this
    exact Real.lt_irrefl 0 (Real.lt_of_lt_of_le hm this)
  have hdiff : (f w).inv - (f w0).inv = (f w0 - f w) * (f w).inv * (f w0).inv := by
    rw [Complex.sub_mul, Complex.sub_mul]
    have t1 : f w0 * (f w).inv * (f w0).inv = (f w).inv := by
      rw [Complex.mul_assoc (f w0), Complex.mul_comm (f w).inv (f w0).inv, ← Complex.mul_assoc,
          Complex.mul_inv_cancel hfw0_ne, Complex.one_mul]
    have t2 : f w * (f w).inv * (f w0).inv = (f w0).inv := by
      rw [Complex.mul_inv_cancel hfw_ne, Complex.one_mul]
    rw [t1, t2]
  have hinv_le : ∀ u : Complex, closedDisk u → (f u).inv.abs ≤ Real.inv m := fun u hu => by
    have hne : f u ≠ 0 := fun h => by
      have := hlb u hu; rw [h, Complex.abs_zero] at this
      exact Real.lt_irrefl 0 (Real.lt_of_lt_of_le hm this)
    have hpos : 0 < (f u).abs := Real.lt_of_lt_of_le hm (hlb u hu)
    have hne_a : (f u).abs ≠ 0 := fun h => by rw [h] at hpos; exact Real.lt_irrefl 0 hpos
    rw [Complex.abs_inv_eq hne]
    have s1 := Real.mul_le_mul_of_nonneg_right (hlb u hu) (Real.le_of_lt (Real.inv_pos hpos))
    rw [Real.mul_inv_cancel hne_a] at s1
    have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hm))
    rw [← Real.mul_assoc, Real.mul_comm (Real.inv m), Real.mul_inv_cancel hmne, Real.one_mul, Real.mul_one] at s2
    exact s2
  rw [hdiff, Complex.abs_mul, Complex.abs_mul, Complex.abs_sub_comm (f w0) (f w)]
  have hinv_prod : (f w).inv.abs * (f w0).inv.abs ≤ Real.inv (m * m) := by
    have hinv_m2 : Real.inv m * Real.inv m = Real.inv (m * m) := by
      have h1' : (m * m) * (Real.inv m * Real.inv m) = 1 := by
        calc (m * m) * (Real.inv m * Real.inv m)
            = (m * Real.inv m) * (m * Real.inv m) := by
              rw [Real.mul_assoc, ← Real.mul_assoc m (Real.inv m), Real.mul_comm m (Real.inv m),
                  Real.mul_assoc (Real.inv m), ← Real.mul_assoc, Real.mul_comm (Real.inv m) m]
          _ = 1 * 1 := by rw [Real.mul_inv_cancel hmne]
          _ = 1 := Real.mul_one 1
      have h2' := congrArg (fun t => Real.inv (m * m) * t) h1'
      rw [← Real.mul_assoc, Real.mul_comm (Real.inv (m * m)), Real.mul_inv_cancel hm2ne, Real.one_mul, Real.mul_one] at h2'
      exact h2'
    rw [← hinv_m2]
    exact Real.le_trans
      (Real.mul_le_mul_of_nonneg_right (hinv_le w hw) (Complex.abs_nonneg (f w0).inv))
      (Real.mul_le_mul_of_nonneg_left (hinv_le w0 hw0) (Real.le_of_lt (Real.inv_pos hm)))
  rw [Real.mul_assoc]
  have s1 := Real.mul_le_mul_of_nonneg_left hinv_prod (Complex.abs_nonneg (f w - f w0))
  have s2 := Real.mul_lt_mul_of_pos_right (h1 w hw hdist) (Real.inv_pos hm2)
  rw [Real.mul_assoc, Real.mul_inv_cancel hm2ne, Real.mul_one] at s2
  exact Real.lt_of_le_of_lt s1 s2

theorem ContinuousOnClosedDisk.kzTerm_cont {z : Complex} (hz : openDisk z) (p q : Nat) :
    ContinuousOnClosedDisk (kzTerm z p q) := by
  have hz1 : z.abs < 1 := openDisk_abs_lt_one hz
  have h1mz : 0 < 1 - z.abs := by
    have := Real.add_lt_add_right hz1 (-z.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  have hinv1 : ContinuousOnClosedDisk (fun w => (1 - z.conj * w).inv) := by
    apply ContinuousOnClosedDisk.inv_of_lower_bound
      ((ContinuousOnClosedDisk.const 1).sub ((ContinuousOnClosedDisk.const z.conj).mul ContinuousOnClosedDisk.id))
      h1mz
    intro w hw
    have hu : (z.conj * w).abs ≤ z.abs := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left (closedDisk_abs_le_one hw) (Complex.abs_nonneg z)
      rwa [Real.mul_one] at this
    have h1 : 1 - z.abs ≤ 1 - (z.conj * w).abs := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
    exact Real.le_trans h1 (@Complex.abs_one_sub_ge (z.conj * w))
  have hinv2 : ContinuousOnClosedDisk (fun w => (1 - z * w.conj).inv) := by
    apply ContinuousOnClosedDisk.inv_of_lower_bound
      ((ContinuousOnClosedDisk.const 1).sub ((ContinuousOnClosedDisk.const z).mul ContinuousOnClosedDisk.conj))
      h1mz
    intro w hw
    have hu : (z * w.conj).abs ≤ z.abs := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left (closedDisk_abs_le_one hw) (Complex.abs_nonneg z)
      rwa [Real.mul_one] at this
    have h1 : 1 - z.abs ≤ 1 - (z * w.conj).abs := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
    exact Real.le_trans h1 (@Complex.abs_one_sub_ge (z * w.conj))
  unfold ToeplitzBergmanProblem9.kzTerm
  exact ((ContinuousOnClosedDisk.const _).mul (hinv1.pow (p + 2))).mul (hinv2.pow (q + 2))

theorem ContinuousOnClosedDisk.kzTerm_weighted_mul {z : Complex} (hz : openDisk z) (p q : Nat)
    {c : Complex → Complex} (hc : ContinuousOnClosedDisk c) :
    ContinuousOnClosedDisk (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * c w) := by
  have hnu : ContinuousOnClosedDisk (fun w => Complex.ofReal ((ν w) ^ (p + q))) := by
    have hfun : (fun w => Complex.ofReal ((ν w) ^ (p + q))) = (fun w => (Complex.ofReal (ν w)) ^ (p + q)) :=
      funext fun w => (Complex.ofReal_pow (ν w) (p + q)).symm
    rw [hfun]; exact ContinuousOnClosedDisk.ofReal_nu.pow (p + q)
  exact (hnu.mul (ContinuousOnClosedDisk.kzTerm_cont hz p q)).mul hc

/-- Direct `w`-variable kernel bound (no Möbius change of variables needed):
`|(1 - |w|²) / (1 - z̄ w)| ≤ 2` for all `z ∈ 𝔻` and `w ∈ cl(𝔻)`. -/
theorem nu_mul_inv_one_sub_le_two {z w : Complex} (hz : openDisk z) (hw : closedDisk w) :
    (Complex.ofReal (ν w) * (1 - z.conj * w).inv).abs ≤ 2 := by
  have hz1 : z.abs < 1 := openDisk_abs_lt_one hz
  have hw1 : w.abs ≤ 1 := closedDisk_abs_le_one hw
  have h1mz : 0 < 1 - z.abs := by
    have := Real.add_lt_add_right hz1 (-z.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  have hne : 1 - z.conj * w ≠ 0 := by
    have hu : (z.conj * w).abs ≤ z.abs := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left hw1 (Complex.abs_nonneg z); rwa [Real.mul_one] at this
    have h1 : 1 - z.abs ≤ 1 - (z.conj * w).abs := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
    have hpos : 0 < (1 - z.conj * w).abs := Real.lt_of_lt_of_le h1mz (Real.le_trans h1 (@Complex.abs_one_sub_ge (z.conj * w)))
    intro h; rw [h, Complex.abs_zero] at hpos; exact Real.lt_irrefl 0 hpos
  have hν_nn : 0 ≤ ν w := by
    unfold ν; have h1 : w.normSq ≤ 1 := hw
    have := Real.add_le_add_right h1 (-w.normSq); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  rw [Complex.abs_mul, Complex.abs_ofReal, Real.abs_of_nonneg hν_nn, Complex.abs_inv_eq hne]
  have hpos_den : 0 < (1 - z.conj * w).abs := by
    have hu : (z.conj * w).abs ≤ z.abs := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left hw1 (Complex.abs_nonneg z); rwa [Real.mul_one] at this
    have h1 : 1 - z.abs ≤ 1 - (z.conj * w).abs := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
    exact Real.lt_of_lt_of_le h1mz (Real.le_trans h1 (@Complex.abs_one_sub_ge (z.conj * w)))
  have hne_den : (1 - z.conj * w).abs ≠ 0 := fun h => by rw [h] at hpos_den; exact Real.lt_irrefl 0 hpos_den
  -- Show `ν w ≤ 2 * |1 - z̄ w|`
  have h1mw_le : 1 - w.abs ≤ (1 - z.conj * w).abs := by
    have hu : (z.conj * w).abs ≤ w.abs := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt hz1) (Complex.abs_nonneg w); rwa [Real.one_mul] at this
    have h1 : 1 - w.abs ≤ 1 - (z.conj * w).abs := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
    exact Real.le_trans h1 (@Complex.abs_one_sub_ge (z.conj * w))
  have hν_eq : ν w = (1 - w.abs) * (1 + w.abs) := by
    unfold ν
    have hsq : w.abs * w.abs = w.normSq := Real.sqrt_sq (Complex.normSq_nonneg w)
    rw [Real.sub_mul, Real.left_distrib, Real.left_distrib, Real.one_mul, Real.one_mul, Real.mul_one, hsq]
    simp only [Real.sub_eq_add_neg, Real.neg_add]
    calc 1 + -w.normSq
        = 1 + ((w.abs + -w.abs) + -w.normSq) := by rw [Real.add_neg_cancel, Real.zero_add]
      _ = (1 + w.abs) + (-w.abs + -w.normSq) := by
          rw [← Real.add_assoc 1 (w.abs + -w.abs), ← Real.add_assoc 1 w.abs (-w.abs), Real.add_assoc (1 + w.abs)]
  have h1pw_le2 : 1 + w.abs ≤ 2 := by
    have h2 : (1 : Real) + 1 = 2 := by
      change Real.ofNat 1 + Real.ofNat 1 = Real.ofNat 2; rw [← Real.ofNat_add]
    rw [← h2]; exact Real.add_le_add_left hw1 1
  have h1mw_nn : 0 ≤ 1 - w.abs := by
    have := Real.add_le_add_right hw1 (-w.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  have h2_nn : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
  have hmain : ν w ≤ 2 * (1 - z.conj * w).abs := by
    rw [hν_eq]
    have s1 := Real.mul_le_mul_of_nonneg_left h1pw_le2 h1mw_nn
    rw [Real.mul_comm (1 - w.abs) 2] at s1
    exact Real.le_trans s1 (Real.mul_le_mul_of_nonneg_left h1mw_le h2_nn)
  have s := Real.mul_le_mul_of_nonneg_right hmain (Real.le_of_lt (Real.inv_pos hpos_den))
  rwa [Real.mul_assoc, Real.mul_inv_cancel hne_den, Real.mul_one] at s

/-- `kzSq z w` is a non-negative real number, so `kzSq z w = Complex.ofReal (kzSq z w).abs`. -/
theorem kzSq_eq_ofReal_abs {z w : Complex} (hz : openDisk z) (hw : closedDisk w) :
    kzSq z w = Complex.ofReal (kzSq z w).abs := by
  have hz1 : z.abs < 1 := openDisk_abs_lt_one hz
  have hw1 : w.abs ≤ 1 := closedDisk_abs_le_one hw
  have h1mz : 0 < 1 - z.abs := by
    have := Real.add_lt_add_right hz1 (-z.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  have hne : 1 - z.conj * w ≠ 0 := by
    have hu : (z.conj * w).abs ≤ z.abs := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left hw1 (Complex.abs_nonneg z); rwa [Real.mul_one] at this
    have h1 : 1 - z.abs ≤ 1 - (z.conj * w).abs := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
    have hpos : 0 < (1 - z.conj * w).abs := Real.lt_of_lt_of_le h1mz (Real.le_trans h1 (@Complex.abs_one_sub_ge (z.conj * w)))
    intro h; rw [h, Complex.abs_zero] at hpos; exact Real.lt_irrefl 0 hpos
  have hconj : 1 - z * w.conj = (1 - z.conj * w).conj := by
    have h1c : (1 : Complex).conj = 1 := Complex.conj_ofReal 1
    rw [Complex.conj_sub, Complex.conj_mul, h1c]
    congr 1; congr 1
    apply Complex.ext
    · rfl
    · change z.im = -(-z.im); exact (Real.neg_neg z.im).symm
  have hinv_conj : (1 - z.conj * w).inv.conj = (1 - z * w.conj).inv := by
    rw [hconj]
    have hne_c : (1 - z.conj * w).conj ≠ 0 := fun h => by
      have h1 := congrArg Complex.conj h
      have hcc : (1 - z.conj * w).conj.conj = 1 - z.conj * w := by
        apply Complex.ext
        · rfl
        · change -(-(1 - z.conj * w).im) = _; exact Real.neg_neg _
      have h0c : (0 : Complex).conj = 0 := Complex.conj_ofReal 0
      rw [hcc, h0c] at h1; exact hne h1
    have hprod : (1 - z.conj * w).conj * (1 - z.conj * w).inv.conj = 1 := by
      have h1c : (1 : Complex).conj = 1 := Complex.conj_ofReal 1
      rw [← Complex.conj_mul, Complex.mul_inv_cancel hne, h1c]
    have h2 := congrArg (fun t => (1 - z.conj * w).conj.inv * t) hprod
    rw [← Complex.mul_assoc, Complex.mul_comm (1 - z.conj * w).conj.inv, Complex.mul_inv_cancel hne_c,
        Complex.one_mul, Complex.mul_one] at h2
    exact h2
  have hreal : kzSq z w = Complex.ofReal (((1 - z.normSq) * (1 - z.normSq)) * ((1 - z.conj * w).inv.normSq * (1 - z.conj * w).inv.normSq)) := by
    unfold kzSq
    rw [← hinv_conj, Complex.mul_assoc (Complex.ofReal _), ← Complex.mul_pow, Complex.mul_conj_eq_normSq,
        Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; congr 1
    change (1 - z.conj * w).inv.normSq * ((1 - z.conj * w).inv.normSq * 1) = _
    rw [Real.mul_one]
  have hnn : 0 ≤ ((1 - z.normSq) * (1 - z.normSq)) * ((1 - z.conj * w).inv.normSq * (1 - z.conj * w).inv.normSq) :=
    Real.mul_nonneg (Real.sq_nonneg _) (Real.sq_nonneg _)
  rw [hreal, Complex.abs_ofReal, Real.abs_of_nonneg hnn]

/-- Pointwise domination of `ν(w)^{p+q} kzTerm z p q w` by a constant multiple of `|k_z(w)|²`. -/
theorem kzTerm_weighted_abs_le {z w : Complex} (hz : openDisk z) (hw : closedDisk w) (p q : Nat) :
    (Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w).abs ≤
      Real.ofNat (fact (p + 1) * fact (q + 1) * 2 ^ (p + q)) * (kzSq z w).abs := by
  have hz1 : z.abs < 1 := openDisk_abs_lt_one hz
  have hbound1 : (Complex.ofReal (ν w) * (1 - z.conj * w).inv).abs ≤ 2 := nu_mul_inv_one_sub_le_two hz hw
  have hbound2 : (Complex.ofReal (ν w) * (1 - z * w.conj).inv).abs ≤ 2 := by
    have hzc : openDisk z.conj := by unfold openDisk; rw [Complex.normSq_conj]; exact hz
    have hwc : closedDisk w.conj := by unfold closedDisk; rw [Complex.normSq_conj]; exact hw
    have h := nu_mul_inv_one_sub_le_two hzc hwc
    have hcc : z.conj.conj = z := by
      apply Complex.ext
      · rfl
      · change -(-z.im) = z.im; exact Real.neg_neg z.im
    have hνc : ν w.conj = ν w := by unfold ν; rw [Complex.normSq_conj]
    rwa [hcc, hνc] at h
  -- Rewrite `ν(w)^{p+q} * kzTerm z p q w` as `(p+1)!(q+1)! z̄^p z^q * (ν(w)/(1-z̄ w))^p * (ν(w)/(1-z w̄))^q * kzSq z w`
  have hdecomp : Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w =
      (Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q) *
      ((Complex.ofReal (ν w) * (1 - z.conj * w).inv) ^ p * (Complex.ofReal (ν w) * (1 - z * w.conj).inv) ^ q) *
      kzSq z w := by
    unfold kzTerm kzSq
    rw [Real.pow_add, Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        Complex.mul_pow, Complex.mul_pow, Complex.pow_add (1 - z.conj * w).inv p 2,
        Complex.pow_add (1 - z * w.conj).inv q 2]
    let F := Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q
    let V := Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
    let Np := Complex.ofReal (ν w) ^ p
    let Nq := Complex.ofReal (ν w) ^ q
    let U1 := (1 - z.conj * w).inv ^ p
    let U2 := (1 - z.conj * w).inv ^ 2
    let W1 := (1 - z * w.conj).inv ^ q
    let W2 := (1 - z * w.conj).inv ^ 2
    change (Np * Nq) * (F * V * (U1 * U2) * (W1 * W2)) = F * ((Np * U1) * (Nq * W1)) * (V * U2 * W2)
    -- Commutative-associative rearrangement
    have hstep1 : F * V * (U1 * U2) * (W1 * W2) = F * ((U1 * W1) * (V * U2 * W2)) := by
      calc F * V * (U1 * U2) * (W1 * W2)
          = F * (V * (U1 * U2) * (W1 * W2)) := by rw [Complex.mul_assoc F V, Complex.mul_assoc F (V * (U1 * U2))]
        _ = F * ((U1 * (V * U2)) * (W1 * W2)) := by
            congr 1; congr 1
            rw [← Complex.mul_assoc V U1 U2, Complex.mul_comm V U1, Complex.mul_assoc U1 V U2]
        _ = F * ((U1 * W1) * (V * U2 * W2)) := by
            congr 1
            rw [Complex.mul_assoc U1 (V * U2) (W1 * W2),
                ← Complex.mul_assoc (V * U2) W1 W2, Complex.mul_comm (V * U2) W1,
                Complex.mul_assoc W1 (V * U2) W2, ← Complex.mul_assoc U1 W1]
    rw [hstep1, ← Complex.mul_assoc (Np * Nq) F, Complex.mul_comm (Np * Nq) F,
        Complex.mul_assoc F (Np * Nq), ← Complex.mul_assoc (Np * Nq) (U1 * W1),
        ← Complex.mul_assoc F ((Np * Nq) * (U1 * W1))]
    congr 1; congr 1
    rw [Complex.mul_assoc Np Nq (U1 * W1), ← Complex.mul_assoc Nq U1 W1,
        Complex.mul_comm Nq U1, Complex.mul_assoc U1 Nq W1, ← Complex.mul_assoc Np U1 (Nq * W1)]
  rw [hdecomp, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul,
      Complex.abs_pow, Complex.abs_pow, Complex.abs_pow, Complex.abs_pow, Complex.abs_conj]
  have hf_abs : (Complex.ofNat (fact (p + 1) * fact (q + 1))).abs = Real.ofNat (fact (p + 1) * fact (q + 1)) := by
    unfold Complex.ofNat; rw [Complex.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_nonneg _)]
  rw [hf_abs]
  have h1pow : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by
    induction n with | zero => rfl | succ n ihn => change (1 : Real) * 1 ^ n = 1; rw [ihn, Real.mul_one]
  have hz_le1 : z.abs ^ p * z.abs ^ q ≤ 1 := by
    have hp1 : z.abs ^ p ≤ 1 := by rw [← h1pow p]; exact Real.pow_le_pow_left (Complex.abs_nonneg z) (Real.le_of_lt hz1) p
    have hq1 : z.abs ^ q ≤ 1 := by rw [← h1pow q]; exact Real.pow_le_pow_left (Complex.abs_nonneg z) (Real.le_of_lt hz1) q
    have s := Real.mul_le_mul_of_nonneg_right hp1 (Real.pow_nonneg (Complex.abs_nonneg z) q); rw [Real.one_mul] at s
    exact Real.le_trans s hq1
  have h2p : (Complex.ofReal (ν w) * (1 - z.conj * w).inv).abs ^ p ≤ (2 : Real) ^ p :=
    Real.pow_le_pow_left (Complex.abs_nonneg _) hbound1 p
  have h2q : (Complex.ofReal (ν w) * (1 - z * w.conj).inv).abs ^ q ≤ (2 : Real) ^ q :=
    Real.pow_le_pow_left (Complex.abs_nonneg _) hbound2 q
  have h2_nn : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
  have h2pq : (Complex.ofReal (ν w) * (1 - z.conj * w).inv).abs ^ p *
      (Complex.ofReal (ν w) * (1 - z * w.conj).inv).abs ^ q ≤ Real.ofNat (2 ^ (p + q)) := by
    have h1 := Real.le_trans
      (Real.mul_le_mul_of_nonneg_right h2p (Real.pow_nonneg (Complex.abs_nonneg _) q))
      (Real.mul_le_mul_of_nonneg_left h2q (Real.pow_nonneg h2_nn p))
    have h2 : (2 : Real) ^ p * (2 : Real) ^ q = Real.ofNat (2 ^ (p + q)) := by
      rw [← Real.pow_add]
      change (Real.ofNat 2) ^ (p + q) = Real.ofNat (2 ^ (p + q))
      exact Real.pow_ofNat 2 (p + q)
    rwa [h2] at h1
  have hpre : Real.ofNat (fact (p + 1) * fact (q + 1)) * z.abs ^ p * z.abs ^ q *
      ((Complex.ofReal (ν w) * (1 - z.conj * w).inv).abs ^ p *
        (Complex.ofReal (ν w) * (1 - z * w.conj).inv).abs ^ q) ≤
      Real.ofNat (fact (p + 1) * fact (q + 1) * 2 ^ (p + q)) := by
    have h1 : Real.ofNat (fact (p + 1) * fact (q + 1)) * z.abs ^ p * z.abs ^ q ≤
        Real.ofNat (fact (p + 1) * fact (q + 1)) := by
      rw [Real.mul_assoc]
      have s := Real.mul_le_mul_of_nonneg_left hz_le1 (Real.ofNat_nonneg (fact (p + 1) * fact (q + 1)))
      rwa [Real.mul_one] at s
    have h2 := Real.le_trans
      (Real.mul_le_mul_of_nonneg_right h1 (Real.mul_nonneg (Real.pow_nonneg (Complex.abs_nonneg _) p) (Real.pow_nonneg (Complex.abs_nonneg _) q)))
      (Real.mul_le_mul_of_nonneg_left h2pq (Real.ofNat_nonneg (fact (p + 1) * fact (q + 1))))
    rwa [← Real.ofNat_mul] at h2
  exact Real.mul_le_mul_of_nonneg_right hpre (Complex.abs_nonneg (kzSq z w))

/-! ### Section 5B: Elementary Operators `Tpq` and `TpqExt`, and Their Continuity on `cl(𝔻)` -/

/-- Elementary weighted Berezin-type operator `(T_{p,q} c)(z)` for `z ∈ 𝔻`. -/
noncomputable def Tpq (p q : Nat) (c : Complex → Complex) (z : Complex) : Complex :=
  diskIntegral (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * c w)

open Classical in
/-- Extension of `T_{p,q} c` to `cl(𝔻)` with explicit boundary value `(p+q)! z̄^p z^q c(z)`. -/
noncomputable def TpqExt (p q : Nat) (c : Complex → Complex) (z : Complex) : Complex :=
  if openDisk z then Tpq p q c z
  else Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * c z

/-- Power difference bound: `|a^n - b^n| ≤ n * M^{n-1} * |a - b|` for `|a|, |b| ≤ M`. -/
theorem Complex.abs_pow_sub_pow_le {a b : Complex} {M : Real}
    (ha : a.abs ≤ M) (hb : b.abs ≤ M) (n : Nat) :
    (a ^ n - b ^ n).abs ≤ Real.ofNat n * M ^ (n - 1) * (a - b).abs := by
  have hM : 0 ≤ M := Real.le_trans (Complex.abs_nonneg a) ha
  induction n with
  | zero =>
    change (1 - 1 : Complex).abs ≤ Real.ofNat 0 * M ^ (0 - 1) * (a - b).abs
    rw [Complex.sub_self, Complex.abs_zero]
    change 0 ≤ 0 * M ^ 0 * (a - b).abs
    rw [Real.zero_mul, Real.zero_mul]; exact Real.le_refl 0
  | succ n ih =>
    cases n with
    | zero =>
      have ha1 : a ^ 1 = a := Complex.mul_one a
      have hb1 : b ^ 1 = b := Complex.mul_one b
      rw [ha1, hb1]
      change (a - b).abs ≤ 1 * 1 * (a - b).abs
      rw [Real.mul_one, Real.one_mul]; exact Real.le_refl _
    | succ k =>
      have hdecomp : a ^ (k + 2) - b ^ (k + 2) = a * (a ^ (k + 1) - b ^ (k + 1)) + (a - b) * b ^ (k + 1) := by
        change a * a ^ (k + 1) - b * b ^ (k + 1) = _
        rw [Complex.mul_sub, Complex.sub_mul]
        simp only [Complex.sub_eq_add_neg]
        calc a * a ^ (k + 1) + -(b * b ^ (k + 1))
            = a * a ^ (k + 1) + (-(a * b ^ (k + 1)) + (a * b ^ (k + 1) + -(b * b ^ (k + 1)))) := by
              rw [← Complex.add_assoc (-(a * b ^ (k + 1))), Complex.neg_add_cancel, Complex.zero_add]
          _ = (a * a ^ (k + 1) + -(a * b ^ (k + 1))) + (a * b ^ (k + 1) + -(b * b ^ (k + 1))) := by
              rw [← Complex.add_assoc (a * a ^ (k + 1))]
      rw [hdecomp]
      have hp1 : (a * (a ^ (k + 1) - b ^ (k + 1))).abs ≤ Real.ofNat (k + 1) * M ^ (k + 1) * (a - b).abs := by
        rw [Complex.abs_mul]
        have s1 := Real.le_trans
          (Real.mul_le_mul_of_nonneg_right ha (Complex.abs_nonneg _))
          (Real.mul_le_mul_of_nonneg_left ih hM)
        have hsub : k + 1 - 1 = k := rfl
        rw [hsub] at s1
        have heq : M * (Real.ofNat (k + 1) * M ^ k * (a - b).abs) = Real.ofNat (k + 1) * M ^ (k + 1) * (a - b).abs := by
          change M * (Real.ofNat (k + 1) * M ^ k * (a - b).abs) = Real.ofNat (k + 1) * (M * M ^ k) * (a - b).abs
          rw [← Real.mul_assoc M (Real.ofNat (k + 1) * M ^ k), ← Real.mul_assoc M (Real.ofNat (k + 1)) (M ^ k),
              Real.mul_comm M (Real.ofNat (k + 1)), Real.mul_assoc (Real.ofNat (k + 1)) M (M ^ k)]
        rwa [heq] at s1
      have hp2 : ((a - b) * b ^ (k + 1)).abs ≤ M ^ (k + 1) * (a - b).abs := by
        rw [Complex.abs_mul, Complex.abs_pow, Real.mul_comm]
        exact Real.mul_le_mul_of_nonneg_right (Real.pow_le_pow_left (Complex.abs_nonneg b) hb (k + 1)) (Complex.abs_nonneg (a - b))
      have hsum := Real.add_le_add hp1 hp2
      have hsub2 : k + 2 - 1 = k + 1 := rfl
      rw [hsub2]
      have hrhs : Real.ofNat (k + 1) * M ^ (k + 1) * (a - b).abs + M ^ (k + 1) * (a - b).abs =
          Real.ofNat (k + 2) * M ^ (k + 1) * (a - b).abs := by
        rw [Real.ofNat_add (k + 1) 1, Real.right_distrib, Real.right_distrib]
        congr 1; change M ^ (k + 1) * (a - b).abs = 1 * M ^ (k + 1) * (a - b).abs
        rw [Real.one_mul]
      rw [hrhs] at hsum
      exact Real.le_trans (Complex.abs_add_le _ _) hsum

/-- Interior continuity of `TpqExt p q c` at every `z₀ ∈ 𝔻`. -/
theorem TpqExt_continuousAt_interior (p q : Nat) {c : Complex → Complex}
    (hc : ContinuousOnClosedDisk c) {z₀ : Complex} (hz₀ : openDisk z₀) :
    ContinuousAtOn closedDisk (TpqExt p q c) z₀ := by
  have hz₀_lt : z₀.abs < 1 := openDisk_abs_lt_one hz₀
  have h1mz₀ : 0 < 1 - z₀.abs := by
    have := Real.add_lt_add_right hz₀_lt (-z₀.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
  let r := (1 + z₀.abs) / 2
  let δ₀ := (1 - z₀.abs) / 2
  have hδ₀_pos : 0 < δ₀ := Real.half_pos h1mz₀
  have h1mr_eq : 1 - r = δ₀ := by
    have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
    have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
    have h1 : (1 - r) * 2 = δ₀ * 2 := by
      rw [Real.sub_mul, Real.one_mul, Real.div_mul_cancel h2ne, Real.div_mul_cancel h2ne]
      have h2 : (2 : Real) = 1 + 1 := by change Real.ofNat 2 = Real.ofNat 1 + Real.ofNat 1; rw [← Real.ofNat_add]
      rw [h2, Real.sub_eq_add_neg, Real.neg_add, Real.add_assoc 1 1, ← Real.add_assoc 1 (-1),
          Real.add_neg_cancel, Real.zero_add, ← Real.sub_eq_add_neg]
    have h2 := congrArg (fun t => t * Real.inv 2) h1
    rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one, Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at h2
    exact h2
  have h1mr_pos : 0 < 1 - r := by rw [h1mr_eq]; exact hδ₀_pos
  have hr_lt1 : r < 1 := by
    have := Real.add_lt_add_right h1mr_pos r
    rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
    exact this
  have hball_r : ∀ z : Complex, (z - z₀).abs < δ₀ → z.abs < r ∧ openDisk z := by
    intro z hz
    have htri : z.abs ≤ (z - z₀).abs + z₀.abs := by
      have h := Complex.abs_add_le (z - z₀) z₀
      have heq : (z - z₀) + z₀ = z := by
        rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.neg_add_cancel, Complex.add_zero]
      rwa [heq] at h
    have hsum : δ₀ + z₀.abs = r := by
      have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
      have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
      have h1 : (δ₀ + z₀.abs) * 2 = r * 2 := by
        rw [Real.right_distrib, Real.div_mul_cancel h2ne, Real.div_mul_cancel h2ne]
        have h2z : z₀.abs * 2 = z₀.abs + z₀.abs := by
          have h2 : (2 : Real) = 1 + 1 := by change Real.ofNat 2 = Real.ofNat 1 + Real.ofNat 1; rw [← Real.ofNat_add]
          rw [h2, Real.left_distrib, Real.mul_one]
        rw [h2z, Real.sub_eq_add_neg, Real.add_assoc 1 (-z₀.abs), ← Real.add_assoc (-z₀.abs) z₀.abs,
            Real.neg_add_cancel, Real.zero_add]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one, Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at h2
      exact h2
    have hzr : z.abs < r := by
      rw [← hsum]; exact Real.lt_of_le_of_lt htri (Real.add_lt_add_right hz z₀.abs)
    refine ⟨hzr, ?_⟩
    unfold openDisk
    have h1 := Real.lt_trans hzr hr_lt1
    have s1 := Real.mul_le_mul_of_nonneg_right (Real.le_of_lt h1) (Complex.abs_nonneg z)
    rw [Real.one_mul] at s1
    have s3 := Real.lt_of_le_of_lt s1 h1
    have hsq : z.abs * z.abs = z.normSq := Real.sqrt_sq (Complex.normSq_nonneg z)
    rwa [hsq] at s3
  have hz₀_le_r : z₀.abs ≤ r := by
    have h := (hball_r z₀ (by rw [Complex.sub_self, Complex.abs_zero]; exact hδ₀_pos)).1
    exact Real.le_of_lt h
  -- Factor `F(z) = (p+1)!(q+1)! z̄^p z^q (1 - |z|²)²` which is continuous at `z₀`
  let F : Complex → Complex := fun z =>
    Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
    Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))
  have hF_cont : ContinuousOnClosedDisk F := by
    have hnu2 : ContinuousOnClosedDisk (fun z => Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))) := by
      have hfun : (fun z => Complex.ofReal ((1 - z.normSq) * (1 - z.normSq))) =
          (fun z => Complex.ofReal (ν z) * Complex.ofReal (ν z)) :=
        funext fun z => by unfold ν; exact Complex.ofReal_mul _ _
      rw [hfun]; exact ContinuousOnClosedDisk.ofReal_nu.mul ContinuousOnClosedDisk.ofReal_nu
    exact (((ContinuousOnClosedDisk.const _).mul (ContinuousOnClosedDisk.conj.pow p)).mul
      (ContinuousOnClosedDisk.id.pow q)).mul hnu2
  obtain ⟨Mc, hMc, hbc⟩ := hc.bounded_pos
  obtain ⟨MF, hMF, hbF⟩ := hF_cont.bounded_pos
  let M : Real := Real.inv (1 - r)
  have hM_pos : 0 < M := Real.inv_pos h1mr_pos
  have h1mr_ne : 1 - r ≠ 0 := fun h => by rw [h] at h1mr_pos; exact Real.lt_irrefl 0 h1mr_pos
  -- Uniform inverse & power bounds on `|z| ≤ r`, `w ∈ cl(𝔻)`
  have hinv_bound : ∀ z w : Complex, z.abs ≤ r → closedDisk w →
      (1 - z.conj * w) ≠ 0 ∧ (1 - z.conj * w).inv.abs ≤ M ∧
      (1 - z * w.conj) ≠ 0 ∧ (1 - z * w.conj).inv.abs ≤ M := by
    intro z w hz hw
    have haux : ∀ u : Complex, u.abs ≤ r → (1 - u) ≠ 0 ∧ (1 - u).inv.abs ≤ M := fun u hu => by
      have h1 : 1 - r ≤ 1 - u.abs := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add_left (Real.neg_le_neg hu) 1
      have hge := Real.le_trans h1 (@Complex.abs_one_sub_ge u)
      have hpos : 0 < (1 - u).abs := Real.lt_of_lt_of_le h1mr_pos hge
      have hne : 1 - u ≠ 0 := fun h => by rw [h, Complex.abs_zero] at hpos; exact Real.lt_irrefl 0 hpos
      have hne_a : (1 - u).abs ≠ 0 := fun h => by rw [h] at hpos; exact Real.lt_irrefl 0 hpos
      refine ⟨hne, ?_⟩
      rw [Complex.abs_inv_eq hne]
      have s1 := Real.mul_le_mul_of_nonneg_right hge (Real.le_of_lt (Real.inv_pos hpos))
      rw [Real.mul_inv_cancel hne_a] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt hM_pos)
      rw [← Real.mul_assoc, Real.mul_comm M, Real.mul_inv_cancel h1mr_ne, Real.one_mul, Real.mul_one] at s2
      exact s2
    have hu1 : (z.conj * w).abs ≤ r := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left (closedDisk_abs_le_one hw) (Complex.abs_nonneg z)
      rw [Real.mul_one] at this; exact Real.le_trans this hz
    have hu2 : (z * w.conj).abs ≤ r := by
      rw [Complex.abs_mul, Complex.abs_conj]
      have := Real.mul_le_mul_of_nonneg_left (closedDisk_abs_le_one hw) (Complex.abs_nonneg z)
      rw [Real.mul_one] at this; exact Real.le_trans this hz
    obtain ⟨a1, a2⟩ := haux _ hu1
    obtain ⟨b1, b2⟩ := haux _ hu2
    exact ⟨a1, a2, b1, b2⟩
  -- Uniform Lipschitz bound for `z ↦ (1 - z̄ w)⁻¹^{p+2} * (1 - z w̄)⁻¹^{q+2}` on `|z| ≤ r`
  let L : Real := (Real.ofNat (p + 2) * M ^ (p + 1) * (M * M)) * M ^ (q + 2) +
    M ^ (p + 2) * (Real.ofNat (q + 2) * M ^ (q + 1) * (M * M))
  have hL_pos : 0 < L + 1 := by
    have hnn1 : 0 ≤ (Real.ofNat (p + 2) * M ^ (p + 1) * (M * M)) * M ^ (q + 2) :=
      Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg (Real.le_of_lt hM_pos) _))
        (Real.mul_nonneg (Real.le_of_lt hM_pos) (Real.le_of_lt hM_pos))) (Real.pow_nonneg (Real.le_of_lt hM_pos) _)
    have hnn2 : 0 ≤ M ^ (p + 2) * (Real.ofNat (q + 2) * M ^ (q + 1) * (M * M)) :=
      Real.mul_nonneg (Real.pow_nonneg (Real.le_of_lt hM_pos) _)
        (Real.mul_nonneg (Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg (Real.le_of_lt hM_pos) _))
          (Real.mul_nonneg (Real.le_of_lt hM_pos) (Real.le_of_lt hM_pos)))
    have hL_nn : 0 ≤ L := by have := Real.add_le_add hnn1 hnn2; rwa [Real.add_zero] at this
    have := Real.add_lt_add_of_le_of_lt hL_nn (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 1)
    rwa [Real.zero_add] at this
  have hK_lip : ∀ z w : Complex, z.abs ≤ r → closedDisk w →
      ((1 - z.conj * w).inv ^ (p + 2) * (1 - z * w.conj).inv ^ (q + 2) -
       (1 - z₀.conj * w).inv ^ (p + 2) * (1 - z₀ * w.conj).inv ^ (q + 2)).abs ≤
      L * (z - z₀).abs := by
    intro z w hz hw
    obtain ⟨hne1, hb1, hne2, hb2⟩ := hinv_bound z w hz hw
    obtain ⟨hne10, hb10, hne20, hb20⟩ := hinv_bound z₀ w hz₀_le_r hw
    have hw1 : w.abs ≤ 1 := closedDisk_abs_le_one hw
    have hd1 : ((1 - z.conj * w).inv - (1 - z₀.conj * w).inv).abs ≤ M * M * (z - z₀).abs := by
      have heq : (1 - z.conj * w).inv - (1 - z₀.conj * w).inv =
          ((z - z₀).conj * w) * (1 - z.conj * w).inv * (1 - z₀.conj * w).inv := by
        have hnum : (1 - z₀.conj * w) - (1 - z.conj * w) = (z - z₀).conj * w := by
          rw [Complex.conj_sub, Complex.sub_mul]
          simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg]
          calc 1 + -(z₀.conj * w) + (-1 + z.conj * w)
              = (1 + -1) + (z.conj * w + -(z₀.conj * w)) := by
                rw [Complex.add_assoc 1 (-(z₀.conj * w)), ← Complex.add_assoc (-(z₀.conj * w)) (-1),
                    Complex.add_comm (-(z₀.conj * w)) (-1), Complex.add_assoc (-1) (-(z₀.conj * w)),
                    ← Complex.add_assoc 1 (-1), Complex.add_comm (-(z₀.conj * w)) (z.conj * w)]
            _ = z.conj * w + -(z₀.conj * w) := by rw [Complex.add_neg_cancel, Complex.zero_add]
        rw [← hnum, Complex.sub_mul, Complex.sub_mul]
        have t1 : (1 - z₀.conj * w) * (1 - z.conj * w).inv * (1 - z₀.conj * w).inv = (1 - z.conj * w).inv := by
          rw [Complex.mul_assoc (1 - z₀.conj * w), Complex.mul_comm (1 - z.conj * w).inv (1 - z₀.conj * w).inv,
              ← Complex.mul_assoc, Complex.mul_inv_cancel hne10, Complex.one_mul]
        have t2 : (1 - z.conj * w) * (1 - z.conj * w).inv * (1 - z₀.conj * w).inv = (1 - z₀.conj * w).inv := by
          rw [Complex.mul_inv_cancel hne1, Complex.one_mul]
        rw [t1, t2]
      rw [heq, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul, Complex.abs_conj]
      have h1 : (z - z₀).abs * w.abs ≤ (z - z₀).abs := by
        have := Real.mul_le_mul_of_nonneg_left hw1 (Complex.abs_nonneg (z - z₀)); rwa [Real.mul_one] at this
      have h2 : (1 - z.conj * w).inv.abs * (1 - z₀.conj * w).inv.abs ≤ M * M :=
        Real.le_trans (Real.mul_le_mul_of_nonneg_right hb1 (Complex.abs_nonneg _))
          (Real.mul_le_mul_of_nonneg_left hb10 (Real.le_of_lt hM_pos))
      rw [Real.mul_assoc ((z - z₀).abs * w.abs), Real.mul_comm (M * M)]
      exact Real.le_trans
        (Real.mul_le_mul_of_nonneg_right h1 (Real.mul_nonneg (Complex.abs_nonneg _) (Complex.abs_nonneg _)))
        (Real.mul_le_mul_of_nonneg_left h2 (Complex.abs_nonneg (z - z₀)))
    have hd2 : ((1 - z * w.conj).inv - (1 - z₀ * w.conj).inv).abs ≤ M * M * (z - z₀).abs := by
      have heq : (1 - z * w.conj).inv - (1 - z₀ * w.conj).inv =
          ((z - z₀) * w.conj) * (1 - z * w.conj).inv * (1 - z₀ * w.conj).inv := by
        have hnum : (1 - z₀ * w.conj) - (1 - z * w.conj) = (z - z₀) * w.conj := by
          rw [Complex.sub_mul]
          simp only [Complex.sub_eq_add_neg, Complex.neg_add, Complex.neg_neg]
          calc 1 + -(z₀ * w.conj) + (-1 + z * w.conj)
              = (1 + -1) + (z * w.conj + -(z₀ * w.conj)) := by
                rw [Complex.add_assoc 1 (-(z₀ * w.conj)), ← Complex.add_assoc (-(z₀ * w.conj)) (-1),
                    Complex.add_comm (-(z₀ * w.conj)) (-1), Complex.add_assoc (-1) (-(z₀ * w.conj)),
                    ← Complex.add_assoc 1 (-1), Complex.add_comm (-(z₀ * w.conj)) (z * w.conj)]
            _ = z * w.conj + -(z₀ * w.conj) := by rw [Complex.add_neg_cancel, Complex.zero_add]
        rw [← hnum, Complex.sub_mul, Complex.sub_mul]
        have t1 : (1 - z₀ * w.conj) * (1 - z * w.conj).inv * (1 - z₀ * w.conj).inv = (1 - z * w.conj).inv := by
          rw [Complex.mul_assoc (1 - z₀ * w.conj), Complex.mul_comm (1 - z * w.conj).inv (1 - z₀ * w.conj).inv,
              ← Complex.mul_assoc, Complex.mul_inv_cancel hne20, Complex.one_mul]
        have t2 : (1 - z * w.conj) * (1 - z * w.conj).inv * (1 - z₀ * w.conj).inv = (1 - z₀ * w.conj).inv := by
          rw [Complex.mul_inv_cancel hne2, Complex.one_mul]
        rw [t1, t2]
      rw [heq, Complex.abs_mul, Complex.abs_mul, Complex.abs_mul, Complex.abs_conj]
      have h1 : (z - z₀).abs * w.abs ≤ (z - z₀).abs := by
        have := Real.mul_le_mul_of_nonneg_left hw1 (Complex.abs_nonneg (z - z₀)); rwa [Real.mul_one] at this
      have h2 : (1 - z * w.conj).inv.abs * (1 - z₀ * w.conj).inv.abs ≤ M * M :=
        Real.le_trans (Real.mul_le_mul_of_nonneg_right hb2 (Complex.abs_nonneg _))
          (Real.mul_le_mul_of_nonneg_left hb20 (Real.le_of_lt hM_pos))
      rw [Real.mul_assoc ((z - z₀).abs * w.abs), Real.mul_comm (M * M)]
      exact Real.le_trans
        (Real.mul_le_mul_of_nonneg_right h1 (Real.mul_nonneg (Complex.abs_nonneg _) (Complex.abs_nonneg _)))
        (Real.mul_le_mul_of_nonneg_left h2 (Complex.abs_nonneg (z - z₀)))
    have hp1_d : ((1 - z.conj * w).inv ^ (p + 2) - (1 - z₀.conj * w).inv ^ (p + 2)).abs ≤
        Real.ofNat (p + 2) * M ^ (p + 1) * (M * M) * (z - z₀).abs := by
      have h := Complex.abs_pow_sub_pow_le hb1 hb10 (p + 2)
      have hsub : p + 2 - 1 = p + 1 := rfl
      rw [hsub] at h
      have s := Real.mul_le_mul_of_nonneg_left hd1 (Real.mul_nonneg (Real.ofNat_nonneg (p + 2)) (Real.pow_nonneg (Real.le_of_lt hM_pos) (p + 1)))
      rw [← Real.mul_assoc] at s
      exact Real.le_trans h s
    have hp2_d : ((1 - z * w.conj).inv ^ (q + 2) - (1 - z₀ * w.conj).inv ^ (q + 2)).abs ≤
        Real.ofNat (q + 2) * M ^ (q + 1) * (M * M) * (z - z₀).abs := by
      have h := Complex.abs_pow_sub_pow_le hb2 hb20 (q + 2)
      have hsub : q + 2 - 1 = q + 1 := rfl
      rw [hsub] at h
      have s := Real.mul_le_mul_of_nonneg_left hd2 (Real.mul_nonneg (Real.ofNat_nonneg (q + 2)) (Real.pow_nonneg (Real.le_of_lt hM_pos) (q + 1)))
      rw [← Real.mul_assoc] at s
      exact Real.le_trans h s
    let A1 := (1 - z.conj * w).inv ^ (p + 2)
    let A0 := (1 - z₀.conj * w).inv ^ (p + 2)
    let B1 := (1 - z * w.conj).inv ^ (q + 2)
    let B0 := (1 - z₀ * w.conj).inv ^ (q + 2)
    have hdecomp : A1 * B1 - A0 * B0 = (A1 - A0) * B0 + A1 * (B1 - B0) := by
      rw [Complex.sub_mul, Complex.mul_sub]
      simp only [Complex.sub_eq_add_neg]
      calc A1 * B1 + -(A0 * B0)
          = A1 * B1 + (-(A1 * B0) + (A1 * B0 + -(A0 * B0))) := by
            rw [← Complex.add_assoc (-(A1 * B0)), Complex.neg_add_cancel, Complex.zero_add]
        _ = (A1 * B1 + -(A1 * B0)) + (A1 * B0 + -(A0 * B0)) := by rw [← Complex.add_assoc (A1 * B1)]
        _ = (A1 * B0 + -(A0 * B0)) + (A1 * B1 + -(A1 * B0)) := Complex.add_comm _ _
    change (A1 * B1 - A0 * B0).abs ≤ L * (z - z₀).abs
    rw [hdecomp]
    have hB0_le : B0.abs ≤ M ^ (q + 2) := by
      rw [Complex.abs_pow]; exact Real.pow_le_pow_left (Complex.abs_nonneg _) hb20 (q + 2)
    have hA1_le : A1.abs ≤ M ^ (p + 2) := by
      rw [Complex.abs_pow]; exact Real.pow_le_pow_left (Complex.abs_nonneg _) hb1 (p + 2)
    have ht1 : ((A1 - A0) * B0).abs ≤ ((Real.ofNat (p + 2) * M ^ (p + 1) * (M * M)) * M ^ (q + 2)) * (z - z₀).abs := by
      rw [Complex.abs_mul]
      have s := Real.le_trans
        (Real.mul_le_mul_of_nonneg_right hp1_d (Complex.abs_nonneg B0))
        (Real.mul_le_mul_of_nonneg_left hB0_le
          (Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (Real.ofNat_nonneg _) (Real.pow_nonneg (Real.le_of_lt hM_pos) _))
            (Real.mul_nonneg (Real.le_of_lt hM_pos) (Real.le_of_lt hM_pos))) (Complex.abs_nonneg (z - z₀))))
      rw [Real.mul_assoc (Real.ofNat (p + 2) * M ^ (p + 1) * (M * M)) (z - z₀).abs (M ^ (q + 2)),
          Real.mul_comm (z - z₀).abs (M ^ (q + 2)), ← Real.mul_assoc] at s
      exact s
    have ht2 : (A1 * (B1 - B0)).abs ≤ (M ^ (p + 2) * (Real.ofNat (q + 2) * M ^ (q + 1) * (M * M))) * (z - z₀).abs := by
      rw [Complex.abs_mul]
      have s := Real.le_trans
        (Real.mul_le_mul_of_nonneg_right hA1_le (Complex.abs_nonneg (B1 - B0)))
        (Real.mul_le_mul_of_nonneg_left hp2_d (Real.pow_nonneg (Real.le_of_lt hM_pos) (p + 2)))
      rwa [← Real.mul_assoc (M ^ (p + 2))] at s
    have hsum := Real.add_le_add ht1 ht2
    rw [← Real.right_distrib] at hsum
    exact Real.le_trans (Complex.abs_add_le _ _) hsum
  -- Now finish `ε-δ` continuity at `z₀`!
  intro ε hε
  have hMpq_pos : 0 < M ^ (p + 2) * M ^ (q + 2) :=
    Real.mul_pos (Real.pow_pos hM_pos (p + 2)) (Real.pow_pos hM_pos (q + 2))
  have hden1_pos : 0 < Mc * (M ^ (p + 2) * M ^ (q + 2)) := Real.mul_pos hMc hMpq_pos
  have hden2_pos : 0 < Mc * MF * (L + 1) := Real.mul_pos (Real.mul_pos hMc hMF) hL_pos
  obtain ⟨δ1, hδ1, hF1⟩ := hF_cont z₀ (openDisk_subset_closedDisk hz₀)
    ((ε / 4) / (Mc * (M ^ (p + 2) * M ^ (q + 2)))) (Real.div_pos (Real.div_pos hε (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 4)) hden1_pos)
  let δ2 := (ε / 4) / (Mc * MF * (L + 1))
  have hδ2 : 0 < δ2 := Real.div_pos (Real.div_pos hε (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 4)) hden2_pos
  refine ⟨Real.min δ₀ (Real.min δ1 δ2), Real.min_pos hδ₀_pos (Real.min_pos hδ1 hδ2), fun z hz hdist => ?_⟩
  have hdist0 : (z - z₀).abs < δ₀ := Real.lt_of_lt_of_le hdist (Real.min_le_left _ _)
  have hdist1 : (z - z₀).abs < δ1 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))
  have hdist2 : (z - z₀).abs < δ2 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))
  obtain ⟨hzr, hz_open⟩ := hball_r z hdist0
  -- Rewrite `TpqExt` as `Tpq` at both `z` and `z₀`
  unfold TpqExt
  simp only [hz_open, hz₀, ↓reduceIte]
  unfold Tpq
  have hint_z := hasDiskIntegral_of_continuous (ContinuousOnClosedDisk.kzTerm_weighted_mul hz_open p q hc)
  have hint_z0 := hasDiskIntegral_of_continuous (ContinuousOnClosedDisk.kzTerm_weighted_mul hz₀ p q hc)
  have hint_sub := hasDiskIntegral_sub hint_z hint_z0
  -- Pointwise bound on the difference of integrands: `≤ ε / 2` for all `w ∈ cl(𝔻)`!
  have hpw : ∀ w : Complex, closedDisk w →
      (Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * c w -
       Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z₀ p q w * c w).abs ≤ ε / 2 := by
    intro w hw
    have hν_le1 : (Complex.ofReal ((ν w) ^ (p + q))).abs ≤ 1 := by
      rw [Complex.abs_ofReal]
      have hν0 : 0 ≤ ν w := by
        unfold ν; have h1 : w.normSq ≤ 1 := hw
        have := Real.add_le_add_right h1 (-w.normSq); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
      have hν1 : ν w ≤ 1 := by
        unfold ν
        have := Real.add_le_add_left (Real.neg_le_neg (Complex.normSq_nonneg w)) 1
        have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [h00, Real.add_zero, ← Real.sub_eq_add_neg] at this; exact this
      rw [Real.abs_of_nonneg (Real.pow_nonneg hν0 (p + q))]
      have h1pow : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by
        induction n with | zero => rfl | succ n ihn => change (1 : Real) * 1 ^ n = 1; rw [ihn, Real.mul_one]
      rw [← h1pow (p + q)]; exact Real.pow_le_pow_left hν0 hν1 (p + q)
    let Pz := (1 - z.conj * w).inv ^ (p + 2) * (1 - z * w.conj).inv ^ (q + 2)
    let P0 := (1 - z₀.conj * w).inv ^ (p + 2) * (1 - z₀ * w.conj).inv ^ (q + 2)
    have hkz_diff : kzTerm z p q w - kzTerm z₀ p q w = (F z - F z₀) * P0 + F z * (Pz - P0) := by
      unfold kzTerm
      have hz_eq : Complex.ofNat (fact (p + 1) * fact (q + 1)) * z.conj ^ p * z ^ q *
          Complex.ofReal ((1 - z.normSq) * (1 - z.normSq)) *
          (1 - z.conj * w).inv ^ (p + 2) * (1 - z * w.conj).inv ^ (q + 2) = F z * Pz :=
        Complex.mul_assoc (F z) _ _
      have hz0_eq : Complex.ofNat (fact (p + 1) * fact (q + 1)) * z₀.conj ^ p * z₀ ^ q *
          Complex.ofReal ((1 - z₀.normSq) * (1 - z₀.normSq)) *
          (1 - z₀.conj * w).inv ^ (p + 2) * (1 - z₀ * w.conj).inv ^ (q + 2) = F z₀ * P0 :=
        Complex.mul_assoc (F z₀) _ _
      rw [hz_eq, hz0_eq, Complex.sub_mul, Complex.mul_sub]
      simp only [Complex.sub_eq_add_neg]
      calc F z * Pz + -(F z₀ * P0)
          = F z * Pz + (-(F z * P0) + (F z * P0 + -(F z₀ * P0))) := by
            rw [← Complex.add_assoc (-(F z * P0)), Complex.neg_add_cancel, Complex.zero_add]
        _ = (F z * Pz + -(F z * P0)) + (F z * P0 + -(F z₀ * P0)) := by rw [← Complex.add_assoc (F z * Pz)]
        _ = (F z * P0 + -(F z₀ * P0)) + (F z * Pz + -(F z * P0)) := Complex.add_comm _ _
    have hfact : Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * c w -
        Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z₀ p q w * c w =
        Complex.ofReal ((ν w) ^ (p + q)) * c w * (kzTerm z p q w - kzTerm z₀ p q w) := by
      rw [← Complex.sub_mul, ← Complex.mul_sub, Complex.mul_comm _ (c w), ← Complex.mul_assoc,
          Complex.mul_comm (c w) (Complex.ofReal ((ν w) ^ (p + q)))]
    rw [hfact, Complex.abs_mul, Complex.abs_mul, hkz_diff]
    have hfront : (Complex.ofReal ((ν w) ^ (p + q))).abs * (c w).abs ≤ Mc := by
      have s1 := Real.mul_le_mul_of_nonneg_right hν_le1 (Complex.abs_nonneg (c w)); rw [Real.one_mul] at s1
      exact Real.le_trans s1 (hbc w hw)
    have hP0_le : P0.abs ≤ M ^ (p + 2) * M ^ (q + 2) := by
      obtain ⟨_, hb10, _, hb20⟩ := hinv_bound z₀ w hz₀_le_r hw
      rw [Complex.abs_mul, Complex.abs_pow, Complex.abs_pow]
      exact Real.le_trans
        (Real.mul_le_mul_of_nonneg_right (Real.pow_le_pow_left (Complex.abs_nonneg _) hb10 (p + 2)) (Real.pow_nonneg (Complex.abs_nonneg _) (q + 2)))
        (Real.mul_le_mul_of_nonneg_left (Real.pow_le_pow_left (Complex.abs_nonneg _) hb20 (q + 2)) (Real.pow_nonneg (Real.le_of_lt hM_pos) (p + 2)))
    have hden1_ne : Mc * (M ^ (p + 2) * M ^ (q + 2)) ≠ 0 := fun h => by rw [h] at hden1_pos; exact Real.lt_irrefl 0 hden1_pos
    have hden2_ne : Mc * MF * (L + 1) ≠ 0 := fun h => by rw [h] at hden2_pos; exact Real.lt_irrefl 0 hden2_pos
    have ht1 : Mc * ((F z - F z₀) * P0).abs ≤ ε / 4 := by
      rw [Complex.abs_mul]
      have h1 := hF1 z hz hdist1
      have s1 := Real.mul_le_mul_of_nonneg_left hP0_le (Complex.abs_nonneg (F z - F z₀))
      have s2 := Real.mul_lt_mul_of_pos_right h1 hMpq_pos
      have s3 := Real.mul_lt_mul_of_pos_left (Real.lt_of_le_of_lt s1 s2) hMc
      have hrhs : Mc * (ε / 4 / (Mc * (M ^ (p + 2) * M ^ (q + 2))) * (M ^ (p + 2) * M ^ (q + 2))) = ε / 4 := by
        rw [← Real.mul_assoc Mc, Real.mul_comm Mc (ε / 4 / _), Real.mul_assoc (ε / 4 / _),
            Real.div_mul_cancel hden1_ne]
      rw [hrhs] at s3
      exact Real.le_of_lt s3
    have ht2 : Mc * (F z * (Pz - P0)).abs ≤ ε / 4 := by
      rw [Complex.abs_mul]
      have h1 := hK_lip z w (Real.le_of_lt hzr) hw
      have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have hL_le : L ≤ L + 1 := by
        have := Real.add_le_add_left (Real.le_of_lt h01) L
        rwa [Real.add_zero] at this
      have h2 : (Pz - P0).abs ≤ (L + 1) * (z - z₀).abs :=
        Real.le_trans h1 (Real.mul_le_mul_of_nonneg_right hL_le (Complex.abs_nonneg (z - z₀)))
      have s1 := Real.le_trans
        (Real.mul_le_mul_of_nonneg_right (hbF z hz) (Complex.abs_nonneg (Pz - P0)))
        (Real.mul_le_mul_of_nonneg_left h2 (Real.le_of_lt hMF))
      have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt hMc)
      have hrhs : Mc * (MF * ((L + 1) * (z - z₀).abs)) = Mc * MF * (L + 1) * (z - z₀).abs := by
        rw [← Real.mul_assoc MF, ← Real.mul_assoc Mc, ← Real.mul_assoc Mc MF]
      rw [hrhs] at s2
      have s3 := Real.mul_lt_mul_of_pos_left hdist2 hden2_pos
      rw [Real.mul_comm (Mc * MF * (L + 1)) (ε / 4 / _), Real.div_mul_cancel hden2_ne] at s3
      exact Real.le_of_lt (Real.lt_of_le_of_lt s2 s3)
    have h4eq : ε / 4 + ε / 4 = ε / 2 := by
      have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
      have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
      have h4pos : (0 : Real) < 4 := Real.ofRat_lt_ofRat.mpr (by decide)
      have h4ne : (4 : Real) ≠ 0 := fun h => by rw [h] at h4pos; exact Real.lt_irrefl 0 h4pos
      have h1 : (ε / 4 + ε / 4) * 4 = (ε / 2) * 4 := by
        have h4 : (4 : Real) = 2 * 2 := by change Real.ofNat 4 = Real.ofNat 2 * Real.ofNat 2; rw [← Real.ofNat_mul]
        rw [Real.right_distrib, Real.div_mul_cancel h4ne, h4, ← Real.mul_assoc, Real.div_mul_cancel h2ne]
        have h2 : (2 : Real) = 1 + 1 := by change Real.ofNat 2 = Real.ofNat 1 + Real.ofNat 1; rw [← Real.ofNat_add]
        rw [h2, Real.left_distrib, Real.mul_one]
      have h2 := congrArg (fun t => t * Real.inv 4) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_assoc, Real.mul_inv_cancel h4ne, Real.mul_one] at h2
      exact h2
    have hmid := Real.le_trans
      (Real.mul_le_mul_of_nonneg_right hfront (Complex.abs_nonneg ((F z - F z₀) * P0 + F z * (Pz - P0))))
      (Real.mul_le_mul_of_nonneg_left (Complex.abs_add_le ((F z - F z₀) * P0) (F z * (Pz - P0))) (Real.le_of_lt hMc))
    rw [Real.left_distrib] at hmid
    have hsum := Real.add_le_add ht1 ht2; rw [h4eq] at hsum
    exact Real.le_trans hmid hsum
  have hle := hasDiskIntegral_abs_le_const hint_sub hpw
  have hhalf_lt : ε / 2 < ε := by
    have := Real.add_lt_add_left (Real.half_pos hε) (ε / 2); rwa [Real.add_zero, Real.add_halves] at this
  exact Real.lt_of_le_of_lt hle hhalf_lt

/-- Boundary continuity of `TpqExt p q c` at every `z₀ ∈ 𝕋 = ∂𝔻`. -/
theorem TpqExt_continuousAt_boundary (p q : Nat) {c : Complex → Complex}
    (hc : ContinuousOnClosedDisk c) {z₀ : Complex} (hz₀ : unitCircle z₀) :
    ContinuousAtOn closedDisk (TpqExt p q c) z₀ := by
  have hz₀_closed : closedDisk z₀ := by unfold closedDisk; rw [hz₀]; exact Real.le_refl 1
  have hz₀_not_open : ¬ openDisk z₀ := by
    intro h; unfold openDisk at h; rw [hz₀] at h; exact Real.lt_irrefl 1 h
  have hz₀_abs : z₀.abs = 1 := by
    unfold Complex.abs; rw [hz₀]
    exact Real.sqrt_eq_of_sq (Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 1)) (Real.mul_one 1)
  -- The boundary formula `B(z) = (p+q)! z̄^p z^q c(z)` is continuous on `cl(𝔻)`
  let B : Complex → Complex := fun z => Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * c z
  have hB_cont : ContinuousOnClosedDisk B :=
    (((ContinuousOnClosedDisk.const _).mul (ContinuousOnClosedDisk.conj.pow p)).mul
      (ContinuousOnClosedDisk.id.pow q)).mul hc
  have hB0_cont : ContinuousOnClosedDisk (fun z => Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * c z₀) :=
    (((ContinuousOnClosedDisk.const _).mul (ContinuousOnClosedDisk.conj.pow p)).mul
      (ContinuousOnClosedDisk.id.pow q)).mul (ContinuousOnClosedDisk.const (c z₀))
  obtain ⟨Mc, hMc, hbc⟩ := hc.bounded_pos
  let K : Real := Real.ofNat (fact (p + 1) * fact (q + 1) * 2 ^ (p + q))
  have hK_nn : 0 ≤ K := Real.ofNat_nonneg _
  have hK1_pos : 0 < K + 1 := by
    have := Real.add_lt_add_of_le_of_lt hK_nn (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 1)
    rwa [Real.zero_add] at this
  intro ε hε
  have h3pos : (0 : Real) < 3 := Real.ofRat_lt_ofRat.mpr (by decide)
  have h6pos : (0 : Real) < 6 := Real.ofRat_lt_ofRat.mpr (by decide)
  have hε3 : 0 < ε / 3 := Real.div_pos hε h3pos
  have hε6 : 0 < ε / 6 := Real.div_pos hε h6pos
  -- δ₁: boundary-to-boundary continuity of `B`
  obtain ⟨δ1, hδ1, hB_lim⟩ := hB_cont z₀ hz₀_closed ε hε
  -- δ₂: continuity of `z ↦ (p+q)! z̄^p z^q c(z₀)` at `z₀` within `ε / 3`
  obtain ⟨δ2, hδ2, hB0_lim⟩ := hB0_cont z₀ hz₀_closed (ε / 3) hε3
  -- δ₃: moment error `(p+q)! p q (1 - |z|²) |c(z₀)| < ε / 3`
  let M_mom : Real := Real.ofNat (fact (p + q) * p * q) * Mc + 1
  have hM_mom_pos : 0 < M_mom := by
    have hnn := Real.mul_nonneg (Real.ofNat_nonneg (fact (p + q) * p * q)) (Real.le_of_lt hMc)
    have := Real.add_lt_add_of_le_of_lt hnn (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 1)
    rwa [Real.zero_add] at this
  let δ3 := (ε / 3) / (2 * M_mom)
  have hδ3 : 0 < δ3 := Real.div_pos hε3 (Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hM_mom_pos)
  -- δ₄: continuity of `c` at `z₀` within `ε₁ := (ε / 6) / (K + 1)`
  let ε1 := (ε / 6) / (K + 1)
  have hε1 : 0 < ε1 := Real.div_pos hε6 hK1_pos
  obtain ⟨δ4, hδ4, hc_lim⟩ := hc z₀ hz₀_closed ε1 hε1
  -- δ₅: tail term `K * (2 * Mc) * (1 - |z|²)² * (2 / δ₄)⁴ < ε / 6`
  let C_tail : Real := (K + 1) * (2 * Mc) * (2 / δ4) ^ 4
  have hC_tail_pos : 0 < C_tail :=
    Real.mul_pos (Real.mul_pos hK1_pos (Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hMc))
      (Real.pow_pos (Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hδ4) 4)
  -- Since `1 - |z|² ≤ 2 |z - z₀|` and `1 - |z|² ≤ 1`, `(1 - |z|²)² ≤ 2 |z - z₀|`, so `C_tail * (1 - |z|²)² < ε / 6` for `|z - z₀| < (ε / 6) / (2 * C_tail)`!
  let δ5 := (ε / 6) / (2 * C_tail)
  have hδ5 : 0 < δ5 := Real.div_pos hε6 (Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hC_tail_pos)
  let δ := Real.min δ1 (Real.min δ2 (Real.min δ3 (Real.min (δ4 / 2) δ5)))
  have hδ : 0 < δ := Real.min_pos hδ1 (Real.min_pos hδ2 (Real.min_pos hδ3 (Real.min_pos (Real.half_pos hδ4) hδ5)))
  refine ⟨δ, hδ, fun z hz hdist => ?_⟩
  have hdist1 : (z - z₀).abs < δ1 := Real.lt_of_lt_of_le hdist (Real.min_le_left _ _)
  have hdist2 : (z - z₀).abs < δ2 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))
  have hdist3 : (z - z₀).abs < δ3 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _)))
  have hdist4 : (z - z₀).abs < δ4 / 2 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.le_trans (Real.min_le_right _ _) (Real.le_trans (Real.min_le_right _ _) (Real.min_le_left _ _))))
  have hdist5 : (z - z₀).abs < δ5 := Real.lt_of_lt_of_le hdist (Real.le_trans (Real.min_le_right _ _) (Real.le_trans (Real.min_le_right _ _) (Real.le_trans (Real.min_le_right _ _) (Real.min_le_right _ _))))
  -- Case split on `openDisk z`
  unfold TpqExt
  simp only [hz₀_not_open, ↓reduceIte]
  by_cases hz_open : openDisk z
  · simp only [hz_open, ↓reduceIte]
    -- Estimate `1 - |z|² ≤ 2 |z - z₀|`
    have h1mz2_le : 1 - z.normSq ≤ 2 * (z - z₀).abs := by
      have hz1 : z.abs ≤ 1 := closedDisk_abs_le_one hz
      have hfactor : 1 - z.normSq = (1 + z.abs) * (1 - z.abs) := by
        have hsq : z.abs * z.abs = z.normSq := Real.sqrt_sq (Complex.normSq_nonneg z)
        rw [Real.mul_sub, Real.right_distrib, Real.right_distrib, Real.one_mul, Real.one_mul, Real.mul_one, hsq]
        simp only [Real.sub_eq_add_neg, Real.neg_add]
        calc 1 + -z.normSq
            = 1 + ((z.abs + -z.abs) + -z.normSq) := by rw [Real.add_neg_cancel, Real.zero_add]
          _ = (1 + z.abs) + (-z.abs + -z.normSq) := by
              rw [← Real.add_assoc 1 (z.abs + -z.abs), ← Real.add_assoc 1 z.abs (-z.abs), Real.add_assoc (1 + z.abs)]
      have h1pz : 1 + z.abs ≤ 2 := by
        have h2 : (1 : Real) + 1 = 2 := by change Real.ofNat 1 + Real.ofNat 1 = Real.ofNat 2; rw [← Real.ofNat_add]
        rw [← h2]; exact Real.add_le_add_left hz1 1
      have h1mz : 1 - z.abs ≤ (z - z₀).abs := by
        rw [← hz₀_abs]
        have h := (Real.abs_le.mp (Complex.abs_sub_abs_le z₀ z)).2
        rwa [Complex.abs_sub_comm z₀ z] at h
      have h1mz_nn : 0 ≤ 1 - z.abs := by
        have := Real.add_le_add_right hz1 (-z.abs); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
      have h2_nn : (0 : Real) ≤ 2 := Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide))
      rw [hfactor]
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h1pz h1mz_nn)
        (Real.mul_le_mul_of_nonneg_left h1mz h2_nn)
    -- Split `Tpq p q c z - B z₀` into three terms:
    -- `T1 = Tpq p q (fun w => c w - c z₀) z`
    -- `T2 = (bergmanMoment p q z - (p+q)! z̄^p z^q) * c z₀`
    -- `T3 = ((p+q)! z̄^p z^q - (p+q)! z₀̄^p z₀^q) * c z₀`
    let Jz : Complex := diskIntegral (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w)
    have hint_c := hasDiskIntegral_of_continuous (ContinuousOnClosedDisk.kzTerm_weighted_mul hz_open p q hc)
    have hint_c0 := hasDiskIntegral_of_continuous (ContinuousOnClosedDisk.kzTerm_weighted_mul hz_open p q (ContinuousOnClosedDisk.const (c z₀)))
    have hint_mom : HasDiskIntegral (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w) Jz := by
      obtain ⟨J, hJ, _⟩ := bergmanMoment_hasDiskIntegral_and_bound hz_open p q
      have heq : Jz = J := diskIntegral_eq hJ
      rwa [heq]
    have hTpq_split : Tpq p q c z =
        Tpq p q (fun w => c w - c z₀) z + Jz * c z₀ := by
      unfold Tpq
      have hsub_eq : (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * (c w - c z₀)) =
          (fun w => Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * c w -
                    Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * c z₀) :=
        funext fun w => Complex.mul_sub _ _ _
      rw [hsub_eq, diskIntegral_sub hint_c hint_c0, diskIntegral_mul_right (c z₀) hint_mom]
      rw [Complex.sub_eq_add_neg, Complex.add_assoc, Complex.neg_add_cancel, Complex.add_zero]
    have h3split : Tpq p q c z - (Complex.ofNat (fact (p + q)) * z₀.conj ^ p * z₀ ^ q * c z₀) =
        Tpq p q (fun w => c w - c z₀) z +
        ((Jz - Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q) * c z₀ +
         (Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * c z₀ -
          Complex.ofNat (fact (p + q)) * z₀.conj ^ p * z₀ ^ q * c z₀)) := by
      rw [hTpq_split, Complex.sub_mul]
      let U := Tpq p q (fun w => c w - c z₀) z
      let V := Jz * c z₀
      let W := Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * c z₀
      let Y := Complex.ofNat (fact (p + q)) * z₀.conj ^ p * z₀ ^ q * c z₀
      change (U + V) - Y = U + ((V - W) + (W - Y))
      simp only [Complex.sub_eq_add_neg]
      calc U + V + -Y
          = U + (V + -Y) := Complex.add_assoc U V (-Y)
        _ = U + (V + ((-W + W) + -Y)) := by rw [Complex.neg_add_cancel, Complex.zero_add]
        _ = U + ((V + -W) + (W + -Y)) := by
            congr 1; rw [Complex.add_assoc (-W) W (-Y), ← Complex.add_assoc V (-W) (W + -Y)]
    rw [h3split]
    -- Term 3: `< ε / 3`
    have hT3 : (Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q * c z₀ -
        Complex.ofNat (fact (p + q)) * z₀.conj ^ p * z₀ ^ q * c z₀).abs < ε / 3 :=
      hB0_lim z hz hdist2
    -- Term 2: `< ε / 3`
    have hT2 : ((Jz - Complex.ofNat (fact (p + q)) * z.conj ^ p * z ^ q) * c z₀).abs < ε / 3 := by
      rw [Complex.abs_mul]
      have hmb := bergmanMoment_boundary_bound hz_open p q
      have hc0_le : (c z₀).abs ≤ Mc := hbc z₀ hz₀_closed
      have h1mz2_nn : 0 ≤ 1 - z.normSq := by
        have h1 : z.normSq ≤ 1 := hz
        have := Real.add_le_add_right h1 (-z.normSq); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
      have s1 := Real.le_trans
        (Real.mul_le_mul_of_nonneg_right hmb (Complex.abs_nonneg (c z₀)))
        (Real.mul_le_mul_of_nonneg_left hc0_le (Real.mul_nonneg (Real.ofNat_nonneg _) h1mz2_nn))
      have heq : Real.ofNat (fact (p + q) * p * q) * (1 - z.normSq) * Mc =
          (Real.ofNat (fact (p + q) * p * q) * Mc) * (1 - z.normSq) := by
        rw [Real.mul_assoc, Real.mul_comm (1 - z.normSq) Mc, ← Real.mul_assoc]
      rw [heq] at s1
      have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
      have hle_M : Real.ofNat (fact (p + q) * p * q) * Mc ≤ M_mom := by
        have := Real.add_le_add_left (Real.le_of_lt h01) (Real.ofNat (fact (p + q) * p * q) * Mc)
        rwa [Real.add_zero] at this
      have s2 := Real.le_trans s1
        (Real.le_trans (Real.mul_le_mul_of_nonneg_right hle_M h1mz2_nn)
          (Real.mul_le_mul_of_nonneg_left h1mz2_le (Real.le_of_lt hM_mom_pos)))
      have h2M_pos : 0 < 2 * M_mom := Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hM_mom_pos
      have h2M_ne : 2 * M_mom ≠ 0 := fun h => by rw [h] at h2M_pos; exact Real.lt_irrefl 0 h2M_pos
      have s3 := Real.mul_lt_mul_of_pos_left hdist3 h2M_pos
      rw [Real.mul_comm (2 * M_mom) (ε / 3 / _), Real.div_mul_cancel h2M_ne] at s3
      rw [← Real.mul_assoc M_mom 2, Real.mul_comm M_mom 2] at s2
      exact Real.lt_of_le_of_lt s2 s3
    -- Term 1: `< ε / 3` via the pointwise bound trick + `kzSq_hasDiskIntegral_one`!
    have hT1 : (Tpq p q (fun w => c w - c z₀) z).abs < ε / 3 := by
      unfold Tpq
      have hint_diff := hasDiskIntegral_of_continuous
        (ContinuousOnClosedDisk.kzTerm_weighted_mul hz_open p q (hc.sub (ContinuousOnClosedDisk.const (c z₀))))
      let C2 : Real := (K + 1) * (2 * Mc) * ((1 - z.normSq) * (1 - z.normSq)) * (2 / δ4) ^ 4
      have hC2_nn : 0 ≤ C2 :=
        Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (Real.le_of_lt hK1_pos)
          (Real.mul_nonneg (Real.le_of_lt (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2)) (Real.le_of_lt hMc)))
          (Real.sq_nonneg _))
          (Real.pow_nonneg (Real.le_of_lt (Real.div_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hδ4)) 4)
      -- Pointwise bound: for ALL `w ∈ cl(𝔻)`, `|integrand w| ≤ K * ε1 * |k_z(w)|² + C2`!
      have hpw : ∀ w : Complex, closedDisk w →
          (Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w * (c w - c z₀)).abs ≤
          K * ε1 * (kzSq z w).abs + C2 := by
        intro w hw
        rw [Complex.abs_mul]
        have hdom := kzTerm_weighted_abs_le hz_open hw p q
        by_cases hnear : (w - z₀).abs < δ4
        · have hc_lt : (c w - c z₀).abs < ε1 := hc_lim w hw hnear
          have h1 := Real.le_trans
            (Real.mul_le_mul_of_nonneg_right hdom (Complex.abs_nonneg (c w - c z₀)))
            (Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hc_lt) (Real.mul_nonneg hK_nn (Complex.abs_nonneg (kzSq z w))))
          have heq : K * (kzSq z w).abs * ε1 = K * ε1 * (kzSq z w).abs := by
            rw [Real.mul_assoc, Real.mul_comm (kzSq z w).abs ε1, ← Real.mul_assoc]
          rw [heq] at h1
          have h2 := Real.add_le_add_left hC2_nn (K * ε1 * (kzSq z w).abs); rw [Real.add_zero] at h2
          exact Real.le_trans h1 h2
        · -- Far case: `δ₄ ≤ |w - z₀|`, so `|1 - z̄ w| ≥ δ₄ / 2`!
          have hfar : δ4 ≤ (w - z₀).abs := Real.not_lt.mp hnear
          have h1mz0w : (1 - z₀.conj * w).abs = (w - z₀).abs := by
            have h1 : 1 - z₀.conj * w = z₀.conj * (z₀ - w) := by
              rw [Complex.mul_sub, Complex.mul_comm z₀.conj z₀, Complex.mul_conj_eq_normSq, hz₀]; rfl
            rw [h1, Complex.abs_mul, Complex.abs_conj, hz₀_abs, Real.one_mul, Complex.abs_sub_comm z₀ w]
          have hden_ge : δ4 / 2 ≤ (1 - z.conj * w).abs := by
            have hsplit : 1 - z₀.conj * w = (1 - z.conj * w) + (z - z₀).conj * w := by
              rw [Complex.conj_sub, Complex.sub_mul]
              simp only [Complex.sub_eq_add_neg]
              calc 1 + -(z₀.conj * w)
                  = 1 + ((-(z.conj * w) + z.conj * w) + -(z₀.conj * w)) := by rw [Complex.neg_add_cancel, Complex.zero_add]
                _ = (1 + -(z.conj * w)) + (z.conj * w + -(z₀.conj * w)) := by
                    rw [Complex.add_assoc (-(z.conj * w)) (z.conj * w), ← Complex.add_assoc 1]
            have htri := Complex.abs_add_le (1 - z.conj * w) ((z - z₀).conj * w)
            rw [← hsplit, h1mz0w] at htri
            have hsm : ((z - z₀).conj * w).abs ≤ δ4 / 2 := by
              rw [Complex.abs_mul, Complex.abs_conj]
              have s1 := Real.mul_le_mul_of_nonneg_left (closedDisk_abs_le_one hw) (Complex.abs_nonneg (z - z₀))
              rw [Real.mul_one] at s1
              exact Real.le_trans s1 (Real.le_of_lt hdist4)
            have h1 := Real.le_trans hfar (Real.le_trans htri (Real.add_le_add_left hsm (1 - z.conj * w).abs))
            have h2 := Real.add_le_add_right h1 (-(δ4 / 2))
            rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
            have hhalf : δ4 + -(δ4 / 2) = δ4 / 2 := by
              have h := Real.add_halves δ4
              have h' := congrArg (fun t => t + -(δ4 / 2)) h
              rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h'
              exact h'.symm
            rwa [hhalf] at h2
          have hδ42_pos : 0 < δ4 / 2 := Real.half_pos hδ4
          have hden_pos : 0 < (1 - z.conj * w).abs := Real.lt_of_lt_of_le hδ42_pos hden_ge
          have hden_ne : 1 - z.conj * w ≠ 0 := fun h => by rw [h, Complex.abs_zero] at hden_pos; exact Real.lt_irrefl 0 hden_pos
          have hden_a_ne : (1 - z.conj * w).abs ≠ 0 := fun h => by rw [h] at hden_pos; exact Real.lt_irrefl 0 hden_pos
          have hδ42_ne : δ4 / 2 ≠ 0 := fun h => by rw [h] at hδ42_pos; exact Real.lt_irrefl 0 hδ42_pos
          have hinv_le : (1 - z.conj * w).inv.abs ≤ 2 / δ4 := by
            rw [Complex.abs_inv_eq hden_ne]
            have hinv_eq : Real.inv (δ4 / 2) = 2 / δ4 := by
              have hδ4_ne : δ4 ≠ 0 := fun h => by rw [h] at hδ4; exact Real.lt_irrefl 0 hδ4
              have h2pos : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
              have h2ne : (2 : Real) ≠ 0 := fun h => by rw [h] at h2pos; exact Real.lt_irrefl 0 h2pos
              have hprod : (δ4 / 2) * (2 / δ4) = 1 := by
                rw [Real.div_eq_mul_inv δ4 2, Real.div_eq_mul_inv 2 δ4, Real.mul_assoc δ4,
                    ← Real.mul_assoc (Real.inv 2) 2, Real.mul_comm (Real.inv 2) 2, Real.mul_inv_cancel h2ne,
                    Real.one_mul, Real.mul_inv_cancel hδ4_ne]
              have h2 := congrArg (fun t => Real.inv (δ4 / 2) * t) hprod
              rw [← Real.mul_assoc, Real.mul_comm (Real.inv (δ4 / 2)), Real.mul_inv_cancel hδ42_ne,
                  Real.one_mul, Real.mul_one] at h2
              exact h2.symm
            rw [← hinv_eq]
            have s1 := Real.mul_le_mul_of_nonneg_right hden_ge (Real.le_of_lt (Real.inv_pos hden_pos))
            rw [Real.mul_inv_cancel hden_a_ne] at s1
            have s2 := Real.mul_le_mul_of_nonneg_left s1 (Real.le_of_lt (Real.inv_pos hδ42_pos))
            rw [← Real.mul_assoc, Real.mul_comm (Real.inv (δ4 / 2)), Real.mul_inv_cancel hδ42_ne,
                Real.one_mul, Real.mul_one] at s2
            exact s2
          have hkz_le : (kzSq z w).abs ≤ ((1 - z.normSq) * (1 - z.normSq)) * (2 / δ4) ^ 4 := by
            unfold kzSq
            have hconj_abs : (1 - z * w.conj).inv.abs = (1 - z.conj * w).inv.abs := by
              have hconj : 1 - z * w.conj = (1 - z.conj * w).conj := by
                have h1c : (1 : Complex).conj = 1 := Complex.conj_ofReal 1
                rw [Complex.conj_sub, Complex.conj_mul, h1c]
                congr 1; congr 1; apply Complex.ext; rfl; change z.im = -(-z.im); exact (Real.neg_neg z.im).symm
              have hne2 : 1 - z * w.conj ≠ 0 := fun h => by
                rw [hconj] at h
                have h1 := congrArg Complex.conj h
                have hcc : (1 - z.conj * w).conj.conj = 1 - z.conj * w := by
                  apply Complex.ext; rfl; change -(-(1 - z.conj * w).im) = _; exact Real.neg_neg _
                have h0c : (0 : Complex).conj = 0 := Complex.conj_ofReal 0
                rw [hcc, h0c] at h1; exact hden_ne h1
              rw [Complex.abs_inv_eq hne2, Complex.abs_inv_eq hden_ne, hconj, Complex.abs_conj]
            rw [Complex.abs_mul, Complex.abs_mul, Complex.abs_ofReal, Real.abs_of_nonneg (Real.sq_nonneg _),
                Complex.abs_pow, Complex.abs_pow, hconj_abs, Real.mul_assoc, ← Real.pow_add]
            exact Real.mul_le_mul_of_nonneg_left (Real.pow_le_pow_left (Complex.abs_nonneg _) hinv_le 4) (Real.sq_nonneg _)
          have hc_diff : (c w - c z₀).abs ≤ 2 * Mc := by
            have h1 := Complex.abs_add_le (c w) (-c z₀)
            rw [← Complex.sub_eq_add_neg, Complex.abs_neg] at h1
            have h2 := Real.add_le_add (hbc w hw) (hbc z₀ hz₀_closed)
            have h2M : Mc + Mc = 2 * Mc := by
              have h2' : (2 : Real) = 1 + 1 := by change Real.ofNat 2 = Real.ofNat 1 + Real.ofNat 1; rw [← Real.ofNat_add]
              rw [h2', Real.right_distrib, Real.one_mul]
            rw [h2M] at h2; exact Real.le_trans h1 h2
          have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
          have hK_le : K ≤ K + 1 := by
            have := Real.add_le_add_left (Real.le_of_lt h01) K
            rwa [Real.add_zero] at this
          have hbound_far : (Complex.ofReal ((ν w) ^ (p + q)) * kzTerm z p q w).abs * (c w - c z₀).abs ≤ C2 := by
            have s1 := Real.le_trans
              (Real.mul_le_mul_of_nonneg_right hdom (Complex.abs_nonneg (c w - c z₀)))
              (Real.mul_le_mul_of_nonneg_left hc_diff (Real.mul_nonneg hK_nn (Complex.abs_nonneg (kzSq z w))))
            have h02 : (0 : Real) < 2 := Real.ofRat_lt_ofRat.mpr (by decide)
            have s2 : K * (kzSq z w).abs * (2 * Mc) ≤ (K + 1) * (2 * Mc) * (kzSq z w).abs := by
              rw [Real.mul_assoc K, Real.mul_comm (kzSq z w).abs (2 * Mc), ← Real.mul_assoc K]
              exact Real.mul_le_mul_of_nonneg_right
                (Real.mul_le_mul_of_nonneg_right hK_le (Real.mul_nonneg (Real.le_of_lt h02) (Real.le_of_lt hMc)))
                (Complex.abs_nonneg (kzSq z w))
            have s3 := Real.mul_le_mul_of_nonneg_left hkz_le
              (Real.mul_nonneg (Real.le_of_lt hK1_pos) (Real.mul_nonneg (Real.le_of_lt h02) (Real.le_of_lt hMc)))
            have hC2_def : (K + 1) * (2 * Mc) * (((1 - z.normSq) * (1 - z.normSq)) * (2 / δ4) ^ 4) = C2 :=
              (Real.mul_assoc ((K + 1) * (2 * Mc)) ((1 - z.normSq) * (1 - z.normSq)) ((2 / δ4) ^ 4)).symm
            rw [hC2_def] at s3
            exact Real.le_trans (Real.le_trans s1 s2) s3
          have hnn_first : 0 ≤ K * ε1 * (kzSq z w).abs :=
            Real.mul_nonneg (Real.mul_nonneg hK_nn (Real.le_of_lt hε1)) (Complex.abs_nonneg (kzSq z w))
          have hadd := Real.add_le_add_right hnn_first C2; rw [Real.zero_add] at hadd
          exact Real.le_trans hbound_far hadd
      -- Integrate the RHS `K * ε1 * |k_z(w)|² + C2` over `𝔻` using `kzSq_hasDiskIntegral_one`!
      have hrhs_int : HasDiskIntegral (fun w => Complex.ofReal (K * ε1 * (kzSq z w).abs + C2))
          (Complex.ofReal (K * ε1 + C2)) := by
        have hkz_abs_int : HasDiskIntegral (fun w => Complex.ofReal (kzSq z w).abs) 1 :=
          hasDiskIntegral_congr (fun w hw => kzSq_eq_ofReal_abs hz_open hw) (kzSq_hasDiskIntegral_one hz_open)
        have h1 := hasDiskIntegral_mul_left (Complex.ofReal (K * ε1)) hkz_abs_int
        rw [Complex.mul_one] at h1
        have h2 := hasDiskIntegral_add h1 (hasDiskIntegral_const (Complex.ofReal C2))
        have hfun : (fun w => Complex.ofReal (K * ε1) * Complex.ofReal (kzSq z w).abs + Complex.ofReal C2) =
            (fun w => Complex.ofReal (K * ε1 * (kzSq z w).abs + C2)) :=
          funext fun w => by rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
        rw [hfun, ← Complex.ofReal_add] at h2
        exact h2
      have hint_bound := hasDiskIntegral_abs_le hint_diff hrhs_int hpw
      -- Show `K * ε1 < ε / 6` and `C2 < ε / 6`
      have hKε1_lt : K * ε1 < ε / 6 := by
        have h01 : (0 : Real) < 1 := Real.ofRat_lt_ofRat.mpr (by decide)
        have hK1_ne : K + 1 ≠ 0 := fun h => by rw [h] at hK1_pos; exact Real.lt_irrefl 0 hK1_pos
        have h1 : K * ε1 < (K + 1) * ε1 := by
          have hlt : K < K + 1 := by
            have := Real.add_lt_add_left h01 K
            rwa [Real.add_zero] at this
          exact Real.mul_lt_mul_of_pos_right hlt hε1
        have h2 : (K + 1) * ε1 = ε / 6 := by
          rw [Real.mul_comm (K + 1) ((ε / 6) / (K + 1)), Real.div_mul_cancel hK1_ne]
        rwa [h2] at h1
      have hC2_lt : C2 < ε / 6 := by
        have h1mz2_le1 : 1 - z.normSq ≤ 1 := by
          have := Real.add_le_add_left (Real.neg_le_neg (Complex.normSq_nonneg z)) 1
          have h00 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h00, Real.add_zero, ← Real.sub_eq_add_neg] at this; exact this
        have h1mz2_nn : 0 ≤ 1 - z.normSq := by
          have h1 : z.normSq ≤ 1 := hz
          have := Real.add_le_add_right h1 (-z.normSq); rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
        have hsq_le : (1 - z.normSq) * (1 - z.normSq) ≤ 2 * (z - z₀).abs := by
          have s1 := Real.mul_le_mul_of_nonneg_right h1mz2_le1 h1mz2_nn; rw [Real.one_mul] at s1
          exact Real.le_trans s1 h1mz2_le
        have hC2_eq : C2 = C_tail * ((1 - z.normSq) * (1 - z.normSq)) := by
          show (K + 1) * (2 * Mc) * ((1 - z.normSq) * (1 - z.normSq)) * (2 / δ4) ^ 4 =
            (K + 1) * (2 * Mc) * (2 / δ4) ^ 4 * ((1 - z.normSq) * (1 - z.normSq))
          rw [Real.mul_assoc ((K + 1) * (2 * Mc)), Real.mul_comm ((1 - z.normSq) * (1 - z.normSq)) ((2 / δ4) ^ 4),
              ← Real.mul_assoc]
        rw [hC2_eq]
        have s1 := Real.mul_le_mul_of_nonneg_left hsq_le (Real.le_of_lt hC_tail_pos)
        rw [← Real.mul_assoc C_tail 2, Real.mul_comm C_tail 2] at s1
        have h2C_pos : 0 < 2 * C_tail := Real.mul_pos (Real.ofRat_lt_ofRat.mpr (by decide) : (0 : Real) < 2) hC_tail_pos
        have h2C_ne : 2 * C_tail ≠ 0 := fun h => by rw [h] at h2C_pos; exact Real.lt_irrefl 0 h2C_pos
        have s2 := Real.mul_lt_mul_of_pos_left hdist5 h2C_pos
        rw [Real.mul_comm (2 * C_tail) (ε / 6 / _), Real.div_mul_cancel h2C_ne] at s2
        exact Real.lt_of_le_of_lt s1 s2
      have h6eq : ε / 6 + ε / 6 = ε / 3 := by
        have h3ne : (3 : Real) ≠ 0 := fun h => by rw [h] at h3pos; exact Real.lt_irrefl 0 h3pos
        have h6ne : (6 : Real) ≠ 0 := fun h => by rw [h] at h6pos; exact Real.lt_irrefl 0 h6pos
        have h1 : (ε / 6 + ε / 6) * 6 = (ε / 3) * 6 := by
          have h6 : (6 : Real) = 3 * 2 := by change Real.ofNat 6 = Real.ofNat 3 * Real.ofNat 2; rw [← Real.ofNat_mul]
          rw [Real.right_distrib, Real.div_mul_cancel h6ne, h6, ← Real.mul_assoc, Real.div_mul_cancel h3ne]
          have h2 : (2 : Real) = 1 + 1 := by change Real.ofNat 2 = Real.ofNat 1 + Real.ofNat 1; rw [← Real.ofNat_add]
          rw [h2, Real.left_distrib, Real.mul_one]
        have h2 := congrArg (fun t => t * Real.inv 6) h1
        rw [Real.mul_assoc, Real.mul_inv_cancel h6ne, Real.mul_one, Real.mul_assoc, Real.mul_inv_cancel h6ne, Real.mul_one] at h2
        exact h2
      have hsum := Real.add_lt_add hKε1_lt hC2_lt; rw [h6eq] at hsum
      exact Real.lt_of_le_of_lt hint_bound hsum
    -- Combine `T1 + T2 + T3 < ε / 3 + ε / 3 + ε / 3 = ε`!
    have h3eq : ε / 3 + (ε / 3 + ε / 3) = ε := by
      have h3ne : (3 : Real) ≠ 0 := fun h => by rw [h] at h3pos; exact Real.lt_irrefl 0 h3pos
      have h3sum : (1 : Real) + (1 + 1) = 3 := by
        change Real.ofNat 1 + (Real.ofNat 1 + Real.ofNat 1) = Real.ofNat 3
        rw [← Real.ofNat_add, ← Real.ofNat_add]
      calc ε / 3 + (ε / 3 + ε / 3)
          = 1 * (ε / 3) + (1 * (ε / 3) + 1 * (ε / 3)) := by rw [Real.one_mul]
        _ = (1 + (1 + 1)) * (ε / 3) := by rw [← Real.right_distrib, ← Real.right_distrib]
        _ = 3 * (ε / 3) := by rw [h3sum]
        _ = ε := by rw [Real.mul_comm, Real.div_mul_cancel h3ne]
    have h23 := Real.lt_of_le_of_lt (Complex.abs_add_le _ _) (Real.add_lt_add hT2 hT3)
    have h123 := Real.lt_of_le_of_lt (Complex.abs_add_le _ _) (Real.add_lt_add hT1 h23)
    rwa [h3eq] at h123
  · simp only [hz_open, ↓reduceIte]
    exact hB_lim z hz hdist1

/-- Every elementary extended operator `TpqExt p q c` is continuous on the entire closed disk `cl(𝔻)`. -/
theorem TpqExt_continuous (p q : Nat) {c : Complex → Complex} (hc : ContinuousOnClosedDisk c) :
    ContinuousOnClosedDisk (TpqExt p q c) := by
  intro z₀ hz₀
  rcases Real.lt_trichotomy z₀.normSq 1 with hlt | heq | hgt
  · exact TpqExt_continuousAt_interior p q hc hlt
  · exact TpqExt_continuousAt_boundary p q hc heq
  · exfalso; exact Real.lt_irrefl 1 (Real.lt_of_lt_of_le hgt hz₀)

/-! ### Section 5C: Main Theorem — Complete Affirmative Resolution of Problem 9 -/

/-- Berezin transform `ã(z)` on `𝔻` of the distributional symbol
`a = ∑_{|α| ≤ m} (-1)^{|α|} D^α b_α` with `b_α = ν^{|α|} c_α` (`c_α ∈ C(cl(𝔻))`):
by distributional integration by parts (eq. (6.2) of Perälä–Taskinen–Virtanen 2011),
`ã(z) = ∑_{|α| ≤ m} ∫_𝔻 D_w^α(|k_z(w)|²) · (1 - |w|²)^{|α|} c_α(w) dA(w)`. -/
noncomputable def berezinTransform (m : Nat) (c : Nat → Nat → Complex → Complex) (z : Complex) : Complex :=
  csum (m + 1) (fun α₁ =>
    csum (m + 1 - α₁) (fun α₂ =>
      diskIntegral (fun w => kzSqDeriv z α₁ α₂ w * Complex.ofReal ((ν w) ^ (α₁ + α₂)) * c α₁ α₂ w)))

/-- Explicit boundary value formula on `𝕋 = ∂𝔻`:
`∑_{|α| ≤ m} |α|! (2 Re z)^{α₁} (2 Im z)^{α₂} c_α(z)`. -/
noncomputable def problem9BoundaryFormula (m : Nat) (c : Nat → Nat → Complex → Complex) (z : Complex) : Complex :=
  csum (m + 1) (fun α₁ =>
    csum (m + 1 - α₁) (fun α₂ =>
      Complex.ofNat (fact (α₁ + α₂)) *
        Complex.ofReal (2 * z.re) ^ α₁ *
        Complex.ofReal (2 * z.im) ^ α₂ *
        c α₁ α₂ z))

/-- Continuous extension of `ã` to `cl(𝔻)` built from the Wirtinger decomposition and `TpqExt`. -/
noncomputable def berezinExt (m : Nat) (c : Nat → Nat → Complex → Complex) (z : Complex) : Complex :=
  csum (m + 1) (fun α₁ =>
    csum (m + 1 - α₁) (fun α₂ =>
      csum (α₁ + α₂ + 1) (fun p =>
        wirtingerCoeff α₁ α₂ p * TpqExt p (α₁ + α₂ - p) (c α₁ α₂) z)))

/-- **Main Theorem (Affirmative Resolution of Problem 9, Perälä–Taskinen–Virtanen 2011)**:
For every `m ∈ ℕ` and every family of symbols `c_α = b_α ν^{-|α|} ∈ C(cl(𝔻))` (`|α| ≤ m`),
the Berezin transform `ã` of `a = ∑_{|α| ≤ m} (-1)^{|α|} D^α b_α ∈ W_ν^{-m,∞}` extends
continuously to `cl(𝔻)` (`ã ∈ C(cl(𝔻))`), with exact boundary values
`ã(z₀) = ∑_{|α| ≤ m} |α|! (2 Re z₀)^{α₁} (2 Im z₀)^{α₂} c_α(z₀)` for all `z₀ ∈ 𝕋`,
where `kzSqDeriv z α₁ α₂` is the exact real iterated partial derivative `D_w^α(|k_z(w)|²)`. -/
theorem problem9_resolution (m : Nat) (c : Nat → Nat → Complex → Complex)
    (hc : ∀ α₁ α₂, α₁ + α₂ ≤ m → ContinuousOnClosedDisk (c α₁ α₂)) :
    (∀ z, openDisk z → berezinExt m c z = berezinTransform m c z) ∧
    ContinuousOnClosedDisk (berezinExt m c) ∧
    (∀ z₀, unitCircle z₀ → berezinExt m c z₀ = problem9BoundaryFormula m c z₀) ∧
    (∀ z, openDisk z → ∀ α₁ α₂, HasIteratedPartial (kzSq z) α₁ α₂ (kzSqDeriv z α₁ α₂)) := by
  have hcsum_congr : ∀ (K : Nat) (u v : Nat → Complex), (∀ i, i < K → u i = v i) → csum K u = csum K v := by
    intro K u v h; induction K with
    | zero => rfl
    | succ K ih => simp only [csum]; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h K (Nat.lt_succ_self K)]
  refine ⟨?_, ?_, ?_, fun z hz α₁ α₂ => hasIteratedPartial_kzSq hz α₁ α₂⟩
  · -- (1) Agreement on `𝔻`: `berezinExt m c z = berezinTransform m c z`
    intro z hz
    unfold berezinExt berezinTransform
    apply hcsum_congr; intro α₁ hα₁
    apply hcsum_congr; intro α₂ hα₂
    have hc_α : ContinuousOnClosedDisk (c α₁ α₂) := hc α₁ α₂ (by omega)
    have hterm_eq : ∀ p : Nat, p < α₁ + α₂ + 1 →
        wirtingerCoeff α₁ α₂ p * TpqExt p (α₁ + α₂ - p) (c α₁ α₂) z =
        diskIntegral (fun w => wirtingerCoeff α₁ α₂ p *
          (Complex.ofReal ((ν w) ^ (α₁ + α₂)) * kzTerm z p (α₁ + α₂ - p) w * c α₁ α₂ w)) := by
      intro p hp
      unfold TpqExt
      simp only [hz, ↓reduceIte]
      unfold Tpq
      have hidx : p + (α₁ + α₂ - p) = α₁ + α₂ := by omega
      have hint := hasDiskIntegral_of_continuous (ContinuousOnClosedDisk.kzTerm_weighted_mul hz p (α₁ + α₂ - p) hc_α)
      rw [← diskIntegral_mul_left (wirtingerCoeff α₁ α₂ p) hint]
      congr 1; funext w; rw [hidx]
    rw [hcsum_congr (α₁ + α₂ + 1) _ _ hterm_eq]
    rw [← diskIntegral_csum (α₁ + α₂ + 1) _ (fun p hp => by
      have hidx : p + (α₁ + α₂ - p) = α₁ + α₂ := by omega
      have hcont := (ContinuousOnClosedDisk.const (wirtingerCoeff α₁ α₂ p)).mul
        (ContinuousOnClosedDisk.kzTerm_weighted_mul hz p (α₁ + α₂ - p) hc_α)
      have hfun : (fun w => wirtingerCoeff α₁ α₂ p *
          (Complex.ofReal ((ν w) ^ (p + (α₁ + α₂ - p))) * kzTerm z p (α₁ + α₂ - p) w * c α₁ α₂ w)) =
          (fun w => wirtingerCoeff α₁ α₂ p *
          (Complex.ofReal ((ν w) ^ (α₁ + α₂)) * kzTerm z p (α₁ + α₂ - p) w * c α₁ α₂ w)) :=
        funext fun w => by rw [hidx]
      rw [hfun] at hcont
      exact ⟨_, hasDiskIntegral_of_continuous hcont⟩)]
    congr 1; funext w
    unfold kzSqDeriv
    have hcsum_mul_right : ∀ (K : Nat) (u : Nat → Complex) (a : Complex),
        csum K u * a = csum K (fun i => u i * a) := by
      intro K u a; induction K with
      | zero => exact Complex.zero_mul a
      | succ K ih => simp only [csum, Complex.right_distrib, ih]
    rw [hcsum_mul_right, hcsum_mul_right]
    apply hcsum_congr; intro p _
    rw [Complex.mul_assoc (wirtingerCoeff α₁ α₂ p), Complex.mul_assoc (wirtingerCoeff α₁ α₂ p),
        Complex.mul_comm (Complex.ofReal ((ν w) ^ (α₁ + α₂))) (kzTerm z p (α₁ + α₂ - p) w)]
  · -- (2) Continuity on `cl(𝔻)`: `ContinuousOnClosedDisk (berezinExt m c)`
    unfold berezinExt
    apply ContinuousOnClosedDisk.csum_fn; intro α₁ hα₁
    apply ContinuousOnClosedDisk.csum_fn; intro α₂ hα₂
    apply ContinuousOnClosedDisk.csum_fn; intro p _
    exact (ContinuousOnClosedDisk.const (wirtingerCoeff α₁ α₂ p)).mul
      (TpqExt_continuous p (α₁ + α₂ - p) (hc α₁ α₂ (by omega)))
  · -- (3) Exact boundary formula on `𝕋`
    intro z₀ hz₀
    have hz₀_not_open : ¬ openDisk z₀ := by
      intro h; unfold openDisk at h; rw [hz₀] at h; exact Real.lt_irrefl 1 h
    unfold berezinExt problem9BoundaryFormula
    apply hcsum_congr; intro α₁ _
    apply hcsum_congr; intro α₂ _
    have hinner : csum (α₁ + α₂ + 1) (fun p =>
        wirtingerCoeff α₁ α₂ p * TpqExt p (α₁ + α₂ - p) (c α₁ α₂) z₀) =
        Complex.ofNat (fact (α₁ + α₂)) *
          (csum (α₁ + α₂ + 1) (fun p => wirtingerCoeff α₁ α₂ p * z₀.conj ^ p * z₀ ^ (α₁ + α₂ - p))) *
          c α₁ α₂ z₀ := by
      have hcsum_mul_right : ∀ (K : Nat) (u : Nat → Complex) (a : Complex),
          csum K u * a = csum K (fun i => u i * a) := by
        intro K u a; induction K with
        | zero => exact Complex.zero_mul a
        | succ K ih => simp only [csum, Complex.right_distrib, ih]
      rw [csum_mul_left, hcsum_mul_right]
      apply hcsum_congr; intro p hp
      unfold TpqExt
      simp only [hz₀_not_open, ↓reduceIte]
      have hidx : p + (α₁ + α₂ - p) = α₁ + α₂ := by omega
      rw [hidx]
      let W := wirtingerCoeff α₁ α₂ p
      let F := Complex.ofNat (fact (α₁ + α₂))
      let Z1 := z₀.conj ^ p
      let Z2 := z₀ ^ (α₁ + α₂ - p)
      let C0 := c α₁ α₂ z₀
      change W * (F * Z1 * Z2 * C0) = F * (W * Z1 * Z2) * C0
      rw [← Complex.mul_assoc W (F * Z1 * Z2) C0]
      congr 1
      rw [← Complex.mul_assoc W (F * Z1) Z2, ← Complex.mul_assoc W F Z1,
          Complex.mul_comm W F, Complex.mul_assoc F W Z1, Complex.mul_assoc F (W * Z1) Z2]
    rw [hinner, wirtinger_eval_boundary α₁ α₂ z₀, ← Complex.mul_assoc (Complex.ofNat (fact (α₁ + α₂)))]

end ToeplitzBergmanProblem9

#print axioms ToeplitzBergmanProblem9.problem9_resolution
