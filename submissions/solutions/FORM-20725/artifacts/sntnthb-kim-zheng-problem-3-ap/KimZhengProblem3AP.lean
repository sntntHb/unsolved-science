/-
  Complete Formal Resolution of Problem 3 from:
  J. M. Kim and B. Zheng, "History, Developments and Open Problems on
  Approximation Properties", Mathematics 2020, 8(7), 1117.

  Problem 3:
  Let 1 < q < ∞ and X be a Banach space. If X* has the (∑ ℓ_q)_{c_0}-AP,
  does X have the q-AP?

  Answer: YES.
  For any real q > 1 and any Banach space X, if X* has the (∑ ℓ_q)_{c_0}-AP
  (under either infinite-dimensional ℓ_q summands or finite-dimensional ℓ_q^k
  blocks), then X has the c_0-AP (classical AP) and hence the q-AP.

  Zero external imports (pure Init Lean 4.36.0), zero custom axioms.
-/

set_option autoImplicit false

namespace Form20725

open Classical

-- ============================================================================
-- SECTION 1: REAL NUMBERS R (CAUCHY COMPLETION OF Rat)
-- ============================================================================

private theorem rat_abs_nonneg (x : Rat) : (0 : Rat) ≤ x.abs := by
  unfold Rat.abs; split <;> grind

private theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs; split <;> split <;> grind

private theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  have h : x - y = -(y - x) := by grind
  rw [h, rat_abs_neg]

private theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

private theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp only [hx, hy, hxy, ↓reduceIte]
  · by_cases hx0 : x = 0
    · subst hx0; simp [Rat.zero_mul]
    · have hxy : ¬(0 ≤ x * y) := by
        have : 0 < x * (-y) := Rat.mul_pos (by grind) (by grind)
        grind
      simp only [hx, hy, hxy, ↓reduceIte]; grind
  · by_cases hy0 : y = 0
    · subst hy0; simp [Rat.mul_zero]
    · have hxy : ¬(0 ≤ x * y) := by
        have : 0 < (-x) * y := Rat.mul_pos (by grind) (by grind)
        grind
      simp only [hx, hy, hxy, ↓reduceIte]; grind
  · have hxy : 0 ≤ x * y := by
      have : 0 ≤ (-x) * (-y) := Rat.mul_nonneg (by grind) (by grind)
      grind
    simp only [hx, hy, hxy, ↓reduceIte]; grind

private theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs; split <;> grind

private theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  unfold Rat.abs; split <;> grind

private theorem rat_abs_lt_iff (x ε : Rat) : x.abs < ε ↔ -ε < x ∧ x < ε := by
  unfold Rat.abs; split <;> grind

private theorem rat_abs_le_iff (x ε : Rat) : x.abs ≤ ε ↔ -ε ≤ x ∧ x ≤ ε := by
  unfold Rat.abs; split <;> grind

private theorem rat_inv_pos {x : Rat} (h : 0 < x) : 0 < x⁻¹ := by
  by_cases hle : x⁻¹ ≤ 0
  · have hne : x ≠ 0 := by grind
    have hmul : x * x⁻¹ ≤ 0 := by
      have : 0 ≤ x * (-x⁻¹) := Rat.mul_nonneg (by grind) (by grind)
      grind
    rw [Rat.mul_inv_cancel x hne] at hmul
    grind
  · grind

private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (rat_inv_pos hb)

private theorem rat_archimedean (x : Rat) : ∃ n : Nat, x < (n : Rat) := by
  refine ⟨(x.floor + 1).toNat + 1, ?_⟩
  have h1 : x < ((x.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one x
  have h2 : (x.floor + 1 : Int) ≤ (((x.floor + 1).toNat + 1 : Nat) : Int) := by omega
  have h3 : ((x.floor + 1 : Int) : Rat) ≤ (((x.floor + 1).toNat + 1 : Nat) : Rat) := by
    rw [← Rat.intCast_natCast]
    exact Rat.intCast_le_intCast.mpr h2
  grind

private theorem rat_inv_nat_pos (n : Nat) : (0 : Rat) < 1 / ((n + 1 : Nat) : Rat) := by
  have hpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  exact rat_div_pos (by grind) hpos

private theorem rat_inv_nat_lt {ε : Rat} (hε : 0 < ε) :
    ∃ n : Nat, 1 / ((n + 1 : Nat) : Rat) < ε := by
  obtain ⟨N, hN⟩ := rat_archimedean ε⁻¹
  refine ⟨N, ?_⟩
  have h1 : ε⁻¹ < ((N + 1 : Nat) : Rat) := by
    have : (N : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self N)
    grind
  have hpos : (0 : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N)
  have hmul : 1 < ε * ((N + 1 : Nat) : Rat) := by
    have : ε * ε⁻¹ < ε * ((N + 1 : Nat) : Rat) := by
      have : 0 < ε * (((N + 1 : Nat) : Rat) - ε⁻¹) := Rat.mul_pos hε (by grind)
      grind
    rw [Rat.mul_inv_cancel ε (by grind)] at this
    exact this
  rw [Rat.div_def]
  have hinv := rat_inv_pos hpos
  have : 1 * ((N + 1 : Nat) : Rat)⁻¹ < (ε * ((N + 1 : Nat) : Rat)) * ((N + 1 : Nat) : Rat)⁻¹ := by
    have : 0 < (ε * ((N + 1 : Nat) : Rat) - 1) * ((N + 1 : Nat) : Rat)⁻¹ :=
      Rat.mul_pos (by grind) hinv
    grind
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this
  exact this

structure RCauchy where
  seq : Nat → Rat
  isCauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → (seq m - seq n).abs < ε

def REq (a b : RCauchy) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (a.seq n - b.seq n).abs < ε

theorem REq.refl (a : RCauchy) : REq a a := fun ε hε =>
  ⟨0, fun n _ => by
    have h : a.seq n - a.seq n = 0 := by grind
    rw [h]; unfold Rat.abs; grind⟩

theorem REq.symm {a b : RCauchy} (h : REq a b) : REq b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [rat_abs_sub_comm]; exact hN n hn⟩

theorem REq.trans {a b c : RCauchy} (h1 : REq a b) (h2 : REq b c) : REq a c := fun ε hε => by
  have h2pos : (0 : Rat) < ε / 2 := rat_div_pos hε (by grind)
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) h2pos
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) h2pos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := rat_abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hsub : a.seq n - b.seq n + (b.seq n - c.seq n) = a.seq n - c.seq n := by grind
  rw [hsub] at htri
  grind

private def maxPrefix (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => max (maxPrefix f k) ((f k).abs + 1)

private theorem rat_div_two_mul_cancel (ε B : Rat) (hB : B ≠ 0) :
    (ε / (2 * B)) * B = ε / 2 := by
  have h2B : (2 : Rat) * B ≠ 0 := by
    intro h
    have : (2 : Rat)⁻¹ * (2 * B) = 0 := by rw [h, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by grind), Rat.one_mul] at this
    exact hB this
  have h : (2 * B) * ((ε / (2 * B)) * B) = (2 * B) * (ε / 2) := by
    calc (2 * B) * ((ε / (2 * B)) * B)
        = ((2 * B) * (ε * (2 * B)⁻¹)) * B := by rw [Rat.div_def]; grind
      _ = (ε * ((2 * B) * (2 * B)⁻¹)) * B := by grind
      _ = (ε * 1) * B := by rw [Rat.mul_inv_cancel _ h2B]
      _ = ε * B := by grind
      _ = B * (ε * (2 * 2⁻¹)) := by rw [Rat.mul_inv_cancel 2 (by grind)]; grind
      _ = (2 * B) * (ε / 2) := by rw [Rat.div_def]; grind
  have h' : (2 * B)⁻¹ * ((2 * B) * ((ε / (2 * B)) * B)) = (2 * B)⁻¹ * ((2 * B) * (ε / 2)) := by
    rw [h]
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2B, Rat.one_mul,
      ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2B, Rat.one_mul] at h'
  exact h'

theorem RCauchy.bounded (a : RCauchy) : ∃ B : Rat, 0 < B ∧ ∀ n, (a.seq n).abs ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 (by grind)
  have hpos : ∀ k, (0 : Rat) < maxPrefix a.seq k := by
    intro k; induction k with
    | zero => unfold maxPrefix; grind
    | succ k ih => unfold maxPrefix; grind
  have hle : ∀ k j, j < k → (a.seq j).abs ≤ maxPrefix a.seq k := by
    intro k; induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      unfold maxPrefix
      by_cases hjk : j = k
      · subst hjk; grind
      · have h1 := ih j (by omega); grind
  refine ⟨maxPrefix a.seq (N + 1) + 1, by have := hpos (N + 1); grind, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := hle (N + 1) n (by omega); grind
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have hNle := hle (N + 1) N (Nat.lt_succ_self N)
    have htri := rat_abs_add (a.seq n - a.seq N) (a.seq N)
    have hsum : a.seq n - a.seq N + a.seq N = a.seq n := by grind
    rw [hsum] at htri
    grind

def RCauchy.const (q : Rat) : RCauchy :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := by grind
    rw [this]; unfold Rat.abs; grind⟩⟩

def RCauchy.add (a b : RCauchy) : RCauchy :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    have h2 : (0 : Rat) < ε / 2 := rat_div_pos hε (by grind)
    obtain ⟨Na, hNa⟩ := a.isCauchy (ε / 2) h2
    obtain ⟨Nb, hNb⟩ := b.isCauchy (ε / 2) h2
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have ha := hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htri := rat_abs_add (a.seq m - a.seq n) (b.seq m - b.seq n)
    have heq : a.seq m - a.seq n + (b.seq m - b.seq n) = a.seq m + b.seq m - (a.seq n + b.seq n) := by grind
    rw [heq] at htri
    grind⟩

def RCauchy.neg (a : RCauchy) : RCauchy :=
  ⟨fun n => -a.seq n, fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [heq, rat_abs_neg]
    exact hN m n hm hn⟩

def RCauchy.mul (a b : RCauchy) : RCauchy :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    obtain ⟨Ba, hBap, hBa⟩ := a.bounded
    obtain ⟨Bb, hBbp, hBb⟩ := b.bounded
    have hεa : (0 : Rat) < ε / (2 * Bb) := rat_div_pos hε (Rat.mul_pos (by grind) hBbp)
    have hεb : (0 : Rat) < ε / (2 * Ba) := rat_div_pos hε (Rat.mul_pos (by grind) hBap)
    obtain ⟨Na, hNa⟩ := a.isCauchy _ hεa
    obtain ⟨Nb, hNb⟩ := b.isCauchy _ hεb
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have ha := hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htri := rat_abs_add ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    have heq : (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) =
        a.seq m * b.seq m - a.seq n * b.seq n := by grind
    rw [heq, rat_abs_mul, rat_abs_mul] at htri
    have h1 : (a.seq m - a.seq n).abs * (b.seq m).abs < ε / 2 := by
      have h1a : (a.seq m - a.seq n).abs * (b.seq m).abs ≤ (a.seq m - a.seq n).abs * Bb := by
        have := rat_abs_nonneg (a.seq m - a.seq n)
        have : 0 ≤ (a.seq m - a.seq n).abs * (Bb - (b.seq m).abs) := Rat.mul_nonneg this (by grind)
        grind
      have h1b : (a.seq m - a.seq n).abs * Bb < (ε / (2 * Bb)) * Bb := by
        have : 0 < (ε / (2 * Bb) - (a.seq m - a.seq n).abs) * Bb := Rat.mul_pos (by grind) hBbp
        grind
      have h1c : (ε / (2 * Bb)) * Bb = ε / 2 := rat_div_two_mul_cancel ε Bb (by grind)
      grind
    have h2 : (a.seq n).abs * (b.seq m - b.seq n).abs < ε / 2 := by
      have h2a : (a.seq n).abs * (b.seq m - b.seq n).abs ≤ Ba * (b.seq m - b.seq n).abs := by
        have := rat_abs_nonneg (b.seq m - b.seq n)
        have : 0 ≤ (Ba - (a.seq n).abs) * (b.seq m - b.seq n).abs := Rat.mul_nonneg (by grind) this
        grind
      have h2b : Ba * (b.seq m - b.seq n).abs < Ba * (ε / (2 * Ba)) := by
        have : 0 < Ba * (ε / (2 * Ba) - (b.seq m - b.seq n).abs) := Rat.mul_pos hBap (by grind)
        grind
      have h2c : Ba * (ε / (2 * Ba)) = ε / 2 := by
        rw [Rat.mul_comm]; exact rat_div_two_mul_cancel ε Ba (by grind)
      grind
    grind⟩

def R : Type := Quot REq

def R.mk (a : RCauchy) : R := Quot.mk REq a
theorem R.sound {a b : RCauchy} (h : REq a b) : R.mk a = R.mk b := Quot.sound h
theorem R.exists_rep (x : R) : ∃ a : RCauchy, R.mk a = x := Quot.exists_rep x

def R.ofRat (q : Rat) : R := R.mk (RCauchy.const q)
def R.ofNat (n : Nat) : R := R.ofRat (n : Rat)
def R.ofInt (n : Int) : R := R.ofRat (n : Rat)
instance (n : Nat) : OfNat R n where ofNat := R.ofNat n

def R.lift₂ {α : Sort _} (f : RCauchy → RCauchy → α)
    (h : ∀ a1 a2 b1 b2, REq a1 a2 → REq b1 b2 → f a1 b1 = f a2 b2) : R → R → α :=
  Quot.lift (fun a => Quot.lift (fun b => f a b) (fun _ _ hb => h a a _ _ (REq.refl a) hb))
    (fun a1 a2 ha => funext fun q =>
      @Quot.ind RCauchy REq (fun q =>
        Quot.lift (fun b => f a1 b) (fun _ _ hb => h a1 a1 _ _ (REq.refl a1) hb) q =
        Quot.lift (fun b => f a2 b) (fun _ _ hb => h a2 a2 _ _ (REq.refl a2) hb) q)
        (fun b => h a1 a2 b b ha (REq.refl b)) q)

private theorem RCauchy.add_congr {a1 a2 b1 b2 : RCauchy} (ha : REq a1 a2) (hb : REq b1 b2) :
    REq (a1.add b1) (a2.add b2) := fun ε hε => by
  have h2 : (0 : Rat) < ε / 2 := rat_div_pos hε (by grind)
  obtain ⟨Na, hNa⟩ := ha (ε / 2) h2
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) h2
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := rat_abs_add (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  have heq : a1.seq n - a2.seq n + (b1.seq n - b2.seq n) =
      (a1.add b1).seq n - (a2.add b2).seq n := by dsimp [RCauchy.add]; grind
  rw [heq] at htri; grind

private theorem RCauchy.neg_congr {a1 a2 : RCauchy} (ha : REq a1 a2) :
    REq a1.neg a2.neg := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have heq : a1.neg.seq n - a2.neg.seq n = -(a1.seq n - a2.seq n) := by dsimp [RCauchy.neg]; grind
  rw [heq, rat_abs_neg]
  exact hN n hn

private theorem RCauchy.mul_congr {a1 a2 b1 b2 : RCauchy} (ha : REq a1 a2) (hb : REq b1 b2) :
    REq (a1.mul b1) (a2.mul b2) := fun ε hε => by
  obtain ⟨Ba, hBap, hBa⟩ := a2.bounded
  obtain ⟨Bb, hBbp, hBb⟩ := b1.bounded
  have hεa : (0 : Rat) < ε / (2 * Bb) := rat_div_pos hε (Rat.mul_pos (by grind) hBbp)
  have hεb : (0 : Rat) < ε / (2 * Ba) := rat_div_pos hε (Rat.mul_pos (by grind) hBap)
  obtain ⟨Na, hNa⟩ := ha _ hεa
  obtain ⟨Nb, hNb⟩ := hb _ hεb
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := rat_abs_add ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  have heq : (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) =
      (a1.mul b1).seq n - (a2.mul b2).seq n := by dsimp [RCauchy.mul]; grind
  rw [heq, rat_abs_mul, rat_abs_mul] at htri
  have ha' : (a1.seq n - a2.seq n).abs * (b1.seq n).abs < ε / 2 := by
    have : (a1.seq n - a2.seq n).abs * (b1.seq n).abs ≤ (a1.seq n - a2.seq n).abs * Bb := by
      have : 0 ≤ (a1.seq n - a2.seq n).abs * (Bb - (b1.seq n).abs) :=
        Rat.mul_nonneg (rat_abs_nonneg _) (by grind)
      grind
    have : (a1.seq n - a2.seq n).abs * Bb < (ε / (2 * Bb)) * Bb := by
      have : 0 < (ε / (2 * Bb) - (a1.seq n - a2.seq n).abs) * Bb := Rat.mul_pos (by grind) hBbp
      grind
    have hcancel : (ε / (2 * Bb)) * Bb = ε / 2 := rat_div_two_mul_cancel ε Bb (by grind)
    grind
  have hb' : (a2.seq n).abs * (b1.seq n - b2.seq n).abs < ε / 2 := by
    have : (a2.seq n).abs * (b1.seq n - b2.seq n).abs ≤ Ba * (b1.seq n - b2.seq n).abs := by
      have : 0 ≤ (Ba - (a2.seq n).abs) * (b1.seq n - b2.seq n).abs :=
        Rat.mul_nonneg (by grind) (rat_abs_nonneg _)
      grind
    have : Ba * (b1.seq n - b2.seq n).abs < Ba * (ε / (2 * Ba)) := by
      have : 0 < Ba * (ε / (2 * Ba) - (b1.seq n - b2.seq n).abs) := Rat.mul_pos hBap (by grind)
      grind
    have hcancel : Ba * (ε / (2 * Ba)) = ε / 2 := by
      rw [Rat.mul_comm]; exact rat_div_two_mul_cancel ε Ba (by grind)
    grind
  grind

def R.add : R → R → R :=
  R.lift₂ (fun a b => Quot.mk REq (a.add b))
    (fun _ _ _ _ ha hb => Quot.sound (RCauchy.add_congr ha hb))

def R.neg : R → R :=
  Quot.lift (fun a => Quot.mk REq a.neg) (fun _ _ ha => Quot.sound (RCauchy.neg_congr ha))

def R.sub (a b : R) : R := R.add a (R.neg b)

def R.mul : R → R → R :=
  R.lift₂ (fun a b => Quot.mk REq (a.mul b))
    (fun _ _ _ _ ha hb => Quot.sound (RCauchy.mul_congr ha hb))

private def RCauchy.le (a b : RCauchy) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → a.seq n ≤ b.seq n + ε

private theorem RCauchy.le_congr {a1 a2 b1 b2 : RCauchy} (ha : REq a1 a2) (hb : REq b1 b2) :
    RCauchy.le a1 b1 = RCauchy.le a2 b2 := by
  apply propext; constructor
  · intro h ε hε
    have h3 : (0 : Rat) < ε / 3 := rat_div_pos hε (by grind)
    obtain ⟨N1, hN1⟩ := ha (ε / 3) h3
    obtain ⟨N2, hN2⟩ := hb (ε / 3) h3
    obtain ⟨N3, hN3⟩ := h (ε / 3) h3
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have e1 := (rat_abs_lt_iff _ _).mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have e2 := (rat_abs_lt_iff _ _).mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))
    have e3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    grind
  · intro h ε hε
    have h3 : (0 : Rat) < ε / 3 := rat_div_pos hε (by grind)
    obtain ⟨N1, hN1⟩ := ha (ε / 3) h3
    obtain ⟨N2, hN2⟩ := hb (ε / 3) h3
    obtain ⟨N3, hN3⟩ := h (ε / 3) h3
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have e1 := (rat_abs_lt_iff _ _).mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have e2 := (rat_abs_lt_iff _ _).mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))
    have e3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    grind

def R.le : R → R → Prop := R.lift₂ RCauchy.le (fun _ _ _ _ ha hb => RCauchy.le_congr ha hb)
def R.lt (a b : R) : Prop := R.le a b ∧ a ≠ b

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨R.sub⟩
instance : Mul R := ⟨R.mul⟩
instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

-- Ordered ring axioms for R
theorem R.add_comm (a b : R) : a + b = b + a := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : (a.add b).seq n - (b.add a).seq n = 0 := by dsimp [RCauchy.add]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b; obtain ⟨c, rfl⟩ := R.exists_rep c
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : ((a.add b).add c).seq n - (a.add (b.add c)).seq n = 0 := by dsimp [RCauchy.add]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.zero_add (a : R) : 0 + a = a := by
  obtain ⟨a, rfl⟩ := R.exists_rep a
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : ((RCauchy.const ((0 : Nat) : Rat)).add a).seq n - a.seq n = 0 := by
      dsimp [RCauchy.add, RCauchy.const]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.add_zero (a : R) : a + 0 = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 := by
  obtain ⟨a, rfl⟩ := R.exists_rep a
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : (a.add a.neg).seq n - (RCauchy.const ((0 : Nat) : Rat)).seq n = 0 := by
      dsimp [RCauchy.add, RCauchy.neg, RCauchy.const]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.neg_add_cancel (a : R) : (-a) + a = 0 := by rw [R.add_comm, R.add_neg_cancel]

theorem R.sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem R.mul_comm (a b : R) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : (a.mul b).seq n - (b.mul a).seq n = 0 := by dsimp [RCauchy.mul]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b; obtain ⟨c, rfl⟩ := R.exists_rep c
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : ((a.mul b).mul c).seq n - (a.mul (b.mul c)).seq n = 0 := by dsimp [RCauchy.mul]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.one_mul (a : R) : 1 * a = a := by
  obtain ⟨a, rfl⟩ := R.exists_rep a
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : ((RCauchy.const ((1 : Nat) : Rat)).mul a).seq n - a.seq n = 0 := by
      dsimp [RCauchy.mul, RCauchy.const]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.mul_one (a : R) : a * 1 = a := by rw [R.mul_comm, R.one_mul]

theorem R.left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b; obtain ⟨c, rfl⟩ := R.exists_rep c
  exact R.sound fun ε hε => ⟨0, fun n _ => by
    have h : (a.mul (b.add c)).seq n - ((a.mul b).add (a.mul c)).seq n = 0 := by
      dsimp [RCauchy.mul, RCauchy.add]; grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem R.zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    rw [← R.right_distrib, R.zero_add, R.add_zero]
  have h' : (0 * a + 0 * a) + -(0 * a) = (0 * a + 0) + -(0 * a) := by rw [h]
  rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_neg_cancel] at h'
  exact h'

theorem R.mul_zero (a : R) : a * 0 = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← R.right_distrib, R.neg_add_cancel, R.zero_mul]
  have h' : ((-a) * b + a * b) + -(a * b) = 0 + -(a * b) := by rw [h]
  rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.zero_add] at h'
  exact h'

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = 0 := R.neg_add_cancel (-a)
  have h' : (-(-a) + (-a)) + a = 0 + a := by rw [h]
  rw [R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at h'
  exact h'

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [R.add_assoc, ← R.add_assoc b (-a), R.add_comm b (-a), R.add_assoc (-a) b (-b),
        R.add_neg_cancel, R.add_zero, R.add_neg_cancel]
  have h' : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := by rw [h]
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, R.add_zero] at h'
  exact h'.symm

theorem R.neg_zero : -(0 : R) = 0 := by
  have := R.add_neg_cancel (0 : R)
  rw [R.zero_add] at this
  exact this

theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a
theorem R.sub_zero (a : R) : a - 0 = a := by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
theorem R.zero_sub (a : R) : 0 - a = -a := by rw [R.sub_eq_add_neg, R.zero_add]

theorem R.eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h' : (a - b) + b = 0 + b := by rw [h]
  rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at h'
  exact h'

theorem R.zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  -- Use Quot.exact? No, use a lift to Prop!
  have hle : R.le 1 0 := by rw [← h]; exact fun ε hε => ⟨0, fun _ _ => by dsimp [RCauchy.const]; grind⟩
  obtain ⟨N, hN⟩ := hle (1 / 2) (by grind)
  have := hN N (Nat.le_refl N)
  dsimp [RCauchy.const] at this
  grind

-- Order axioms for R
theorem R.le_refl (a : R) : a ≤ a := by
  obtain ⟨a, rfl⟩ := R.exists_rep a
  exact fun ε hε => ⟨0, fun n _ => by grind⟩

theorem R.le_trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b; obtain ⟨c, rfl⟩ := R.exists_rep c
  intro hab hbc ε hε
  have h2 : (0 : Rat) < ε / 2 := rat_div_pos hε (by grind)
  obtain ⟨N1, hN1⟩ := hab (ε / 2) h2
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) h2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem R.le_antisymm {a b : R} : a ≤ b → b ≤ a → a = b := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b
  intro hab hba
  exact R.sound fun ε hε => by
    have h2 : (0 : Rat) < ε / 2 := rat_div_pos hε (by grind)
    obtain ⟨N1, hN1⟩ := hab (ε / 2) h2
    obtain ⟨N2, hN2⟩ := hba (ε / 2) h2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [rat_abs_lt_iff]; grind

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b
  by_cases hab : RCauchy.le a b
  · exact Or.inl hab
  · right
    have hnot : ∃ δ : Rat, 0 < δ ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ b.seq n + δ < a.seq n := by
      apply Classical.byContradiction; intro h
      apply hab; intro ε hε
      apply Classical.byContradiction; intro h2
      apply h; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro h3
      apply h2; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro h4
      exact h3 ⟨n, hn, by grind⟩
    obtain ⟨δ, hδ, hinf⟩ := hnot
    intro ε hε
    have h3 : (0 : Rat) < δ / 3 := rat_div_pos hδ (by grind)
    obtain ⟨Na, hNa⟩ := a.isCauchy (δ / 3) h3
    obtain ⟨Nb, hNb⟩ := b.isCauchy (δ / 3) h3
    obtain ⟨n0, hn0, hlt⟩ := hinf (max Na Nb)
    refine ⟨max Na Nb, fun n hn => ?_⟩
    have ha := (rat_abs_lt_iff _ _).mp (hNa n n0 (Nat.le_trans (Nat.le_max_left _ _) hn)
      (Nat.le_trans (Nat.le_max_left _ _) hn0))
    have hb := (rat_abs_lt_iff _ _).mp (hNb n n0 (Nat.le_trans (Nat.le_max_right _ _) hn)
      (Nat.le_trans (Nat.le_max_right _ _) hn0))
    grind

theorem R.lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) := by
  constructor
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hba => hne (R.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩
    exact ⟨hle, fun heq => hnle (heq ▸ R.le_refl a)⟩

theorem R.not_le_iff_lt {a b : R} : ¬(a ≤ b) ↔ b < a := by
  rw [R.lt_iff_le_not_le]
  constructor
  · intro h; rcases R.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact ⟨h2, h⟩
  · exact fun ⟨_, h⟩ => h

theorem R.not_lt_iff_le {a b : R} : ¬(a < b) ↔ b ≤ a := by
  constructor
  · intro h; apply Classical.byContradiction; intro h2
    exact h (R.not_le_iff_lt.mp h2)
  · intro h hlt; exact (R.lt_iff_le_not_le.mp hlt).2 h

theorem R.le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1
theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  R.lt_iff_le_not_le.mpr ⟨R.le_trans h1.1 h2, fun hca => (R.lt_iff_le_not_le.mp h1).2 (R.le_trans h2 hca)⟩
theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  R.lt_iff_le_not_le.mpr ⟨R.le_trans h1 h2.1, fun hca => (R.lt_iff_le_not_le.mp h2).2 (R.le_trans hca h1)⟩
theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  R.lt_of_lt_of_le h1 (R.le_of_lt h2)
theorem R.lt_irrefl (a : R) : ¬(a < a) := fun h => h.2 rfl
theorem R.ne_of_lt {a b : R} (h : a < b) : a ≠ b := h.2
theorem R.ne_of_gt {a b : R} (h : a < b) : b ≠ a := h.2.symm

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b; obtain ⟨c, rfl⟩ := R.exists_rep c
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by dsimp [RCauchy.add]; have := hN n hn; grind⟩

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_le_add_left h c

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem R.add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine ⟨R.add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have h' : (-c) + (c + a) = (-c) + (c + b) := by rw [heq]
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, ← R.add_assoc, R.neg_add_cancel, R.zero_add] at h'
  exact h'

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_lt_add_left h c

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  R.lt_trans (R.add_lt_add_right h1 c) (R.add_lt_add_left h2 b)

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_right h (-a + -b)
  have lhs : a + (-a + -b) = -b := by rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have rhs : b + (-a + -b) = -a := by
    rw [R.add_comm (-a) (-b), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [lhs, rhs] at h1
  exact h1

theorem R.sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := R.add_le_add_right h b
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
    exact h1
  · intro h
    have h1 := R.add_le_add_right h (-b)
    rw [R.add_neg_cancel] at h1
    exact h1

theorem R.sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  rw [R.lt_iff_le_not_le, R.lt_iff_le_not_le, R.sub_nonneg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hba => h2 ?_⟩
    have := R.sub_nonneg.mpr hba
    have hneg := R.neg_le_neg this
    rw [R.neg_zero] at hneg
    have heq : -(b - a) = a - b := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
    rw [heq] at hneg
    exact hneg
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hle => h2 ?_⟩
    have hneg := R.neg_le_neg hle
    rw [R.neg_zero] at hneg
    have heq : -(a - b) = b - a := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
    rw [heq] at hneg
    exact R.sub_nonneg.mp hneg

theorem R.mul_nonneg {a b : R} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := by
  obtain ⟨a, rfl⟩ := R.exists_rep a; obtain ⟨b, rfl⟩ := R.exists_rep b
  intro ha hb ε hε
  obtain ⟨Ba, hBap, hBa⟩ := a.bounded
  obtain ⟨Bb, hBbp, hBb⟩ := b.bounded
  have hδ1 : (0 : Rat) < ε / (2 * (Ba + Bb + 1)) :=
    rat_div_pos hε (Rat.mul_pos (by grind) (by grind))
  have hδ : (0 : Rat) < min 1 (ε / (2 * (Ba + Bb + 1))) := by grind
  obtain ⟨Na, hNa⟩ := ha _ hδ
  obtain ⟨Nb, hNb⟩ := hb _ hδ
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  dsimp [RCauchy.const, RCauchy.mul] at h1 h2 ⊢
  let δ := min (1 : Rat) (ε / (2 * (Ba + Bb + 1)))
  have hδle1 : δ ≤ 1 := by dsimp [δ]; grind
  have hδle2 : δ ≤ ε / (2 * (Ba + Bb + 1)) := by dsimp [δ]; grind
  have hprod : 0 ≤ (a.seq n + δ) * (b.seq n + δ) := Rat.mul_nonneg (by grind) (by grind)
  have hsum_le : a.seq n + b.seq n + δ ≤ Ba + Bb + 1 := by
    have ha_le := rat_le_abs (a.seq n)
    have hb_le := rat_le_abs (b.seq n)
    have := hBa n; have := hBb n; grind
  have hδ_mul : δ * (a.seq n + b.seq n + δ) ≤ δ * (Ba + Bb + 1) := by
    have : 0 ≤ δ * (Ba + Bb + 1 - (a.seq n + b.seq n + δ)) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hδ_bound : δ * (Ba + Bb + 1) ≤ (ε / (2 * (Ba + Bb + 1))) * (Ba + Bb + 1) := by
    have : 0 ≤ (ε / (2 * (Ba + Bb + 1)) - δ) * (Ba + Bb + 1) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hcancel : (ε / (2 * (Ba + Bb + 1))) * (Ba + Bb + 1) = ε / 2 :=
    rat_div_two_mul_cancel ε (Ba + Bb + 1) (by grind)
  grind

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := R.mul_nonneg hc (R.sub_nonneg.mpr h)
  rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, ← R.sub_eq_add_neg] at h1
  exact R.sub_nonneg.mp h1

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

-- Separation lemma for nonzero RCauchy
private theorem RCauchy.bounded_below_of_ne_zero {a : RCauchy} (hne : R.mk a ≠ 0) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → δ ≤ (a.seq n).abs := by
  apply Classical.byContradiction; intro h
  apply hne
  apply R.sound
  intro ε hε
  have h2 : (0 : Rat) < ε / 2 := rat_div_pos hε (by grind)
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) h2
  have hnotN : ¬(∀ n, N ≤ n → ε / 2 ≤ (a.seq n).abs) := by
    intro hall; exact h ⟨ε / 2, h2, N, hall⟩
  have hex : ∃ n0, N ≤ n0 ∧ (a.seq n0).abs < ε / 2 := by
    apply Classical.byContradiction; intro hno
    apply hnotN; intro n hn
    apply Classical.byContradiction; intro hlt
    exact hno ⟨n, hn, by grind⟩
  obtain ⟨n0, hn0, hlt0⟩ := hex
  refine ⟨N, fun n hn => ?_⟩
  dsimp [RCauchy.const]
  have hdiff := hN n n0 hn hn0
  have htri := rat_abs_add (a.seq n - a.seq n0) (a.seq n0)
  have heq : a.seq n - a.seq n0 + a.seq n0 = a.seq n - 0 := by grind
  rw [heq] at htri
  grind

-- Multiplicative inverse on R
private noncomputable def RCauchy.invOfNeZero (a : RCauchy) (hne : R.mk a ≠ 0) : RCauchy := by
  have h := RCauchy.bounded_below_of_ne_zero hne
  let δ := Classical.choose h
  have hδ := Classical.choose_spec h
  let N0 := Classical.choose hδ.2
  have hN0 := Classical.choose_spec hδ.2
  refine ⟨fun n => if N0 ≤ n then (a.seq n)⁻¹ else 0, fun ε hε => ?_⟩
  have hδpos : 0 < δ := hδ.1
  have hε' : 0 < ε * (δ * δ) := Rat.mul_pos hε (Rat.mul_pos hδpos hδpos)
  obtain ⟨N1, hN1⟩ := a.isCauchy (ε * (δ * δ)) hε'
  refine ⟨max N0 N1, fun m n hm hn => ?_⟩
  have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  simp only [hm0, hn0, ↓reduceIte]
  have hma : δ ≤ (a.seq m).abs := hN0 m hm0
  have hna : δ ≤ (a.seq n).abs := hN0 n hn0
  have hmne : a.seq m ≠ 0 := by intro hz; rw [hz] at hma; unfold Rat.abs at hma; grind
  have hnne : a.seq n ≠ 0 := by intro hz; rw [hz] at hna; unfold Rat.abs at hna; grind
  have hsub : (a.seq m)⁻¹ - (a.seq n)⁻¹ = (a.seq n - a.seq m) * (a.seq m)⁻¹ * (a.seq n)⁻¹ := by
    have h1 : (a.seq m * a.seq n) * ((a.seq m)⁻¹ - (a.seq n)⁻¹) =
        (a.seq m * a.seq n) * ((a.seq n - a.seq m) * (a.seq m)⁻¹ * (a.seq n)⁻¹) := by
      calc (a.seq m * a.seq n) * ((a.seq m)⁻¹ - (a.seq n)⁻¹)
          = a.seq n * (a.seq m * (a.seq m)⁻¹) - a.seq m * (a.seq n * (a.seq n)⁻¹) := by grind
        _ = a.seq n * 1 - a.seq m * 1 := by rw [Rat.mul_inv_cancel _ hmne, Rat.mul_inv_cancel _ hnne]
        _ = a.seq n - a.seq m := by grind
        _ = (a.seq n - a.seq m) * (a.seq m * (a.seq m)⁻¹) * (a.seq n * (a.seq n)⁻¹) := by
            rw [Rat.mul_inv_cancel _ hmne, Rat.mul_inv_cancel _ hnne]; grind
        _ = (a.seq m * a.seq n) * ((a.seq n - a.seq m) * (a.seq m)⁻¹ * (a.seq n)⁻¹) := by grind
    have hmn : a.seq m * a.seq n ≠ 0 := by
      intro h0
      have : (a.seq m)⁻¹ * (a.seq m * a.seq n) = 0 := by rw [h0, Rat.mul_zero]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hmne, Rat.one_mul] at this
      exact hnne this
    have h2 := congrArg (fun t => (a.seq m * a.seq n)⁻¹ * t) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hmn, Rat.one_mul,
        ← Rat.mul_assoc, Rat.inv_mul_cancel _ hmn, Rat.one_mul] at h2
    exact h2
  rw [hsub, rat_abs_mul, rat_abs_mul]
  have habs_inv : ∀ x : Rat, x ≠ 0 → (x⁻¹).abs = (x.abs)⁻¹ := by
    intro x hx
    have hxabs : x.abs ≠ 0 := by intro h0; unfold Rat.abs at h0; split at h0 <;> grind
    have h1 : x.abs * (x⁻¹).abs = 1 := by
      rw [← rat_abs_mul, Rat.mul_inv_cancel x hx]; unfold Rat.abs; grind
    have h2 := congrArg (fun t => (x.abs)⁻¹ * t) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hxabs, Rat.one_mul, Rat.mul_one] at h2
    exact h2
  rw [habs_inv _ hmne, habs_inv _ hnne]
  have hdiff : (a.seq n - a.seq m).abs < ε * (δ * δ) := hN1 n m hn1 hm1
  have hinv_le : ∀ x : Rat, δ ≤ x → x⁻¹ ≤ δ⁻¹ := by
    intro x hx
    have hxpos : 0 < x := by grind
    have h1 : 0 ≤ (x - δ) * (x⁻¹ * δ⁻¹) :=
      Rat.mul_nonneg (by grind) (Rat.mul_nonneg (Rat.le_of_lt (rat_inv_pos hxpos)) (Rat.le_of_lt (rat_inv_pos hδpos)))
    have h2 : (x - δ) * (x⁻¹ * δ⁻¹) = δ⁻¹ - x⁻¹ := by
      calc (x - δ) * (x⁻¹ * δ⁻¹)
          = (x * x⁻¹) * δ⁻¹ - (δ * δ⁻¹) * x⁻¹ := by grind
        _ = 1 * δ⁻¹ - 1 * x⁻¹ := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
        _ = δ⁻¹ - x⁻¹ := by grind
    grind
  have hmi : ((a.seq m).abs)⁻¹ ≤ δ⁻¹ := hinv_le _ hma
  have hni : ((a.seq n).abs)⁻¹ ≤ δ⁻¹ := hinv_le _ hna
  have hmi_nn : 0 ≤ ((a.seq m).abs)⁻¹ := Rat.le_of_lt (rat_inv_pos (by grind))
  have hni_nn : 0 ≤ ((a.seq n).abs)⁻¹ := Rat.le_of_lt (rat_inv_pos (by grind))
  have hprod_le : ((a.seq m).abs)⁻¹ * ((a.seq n).abs)⁻¹ ≤ δ⁻¹ * δ⁻¹ := by
    have h1 : ((a.seq m).abs)⁻¹ * ((a.seq n).abs)⁻¹ ≤ δ⁻¹ * ((a.seq n).abs)⁻¹ := by
      have : 0 ≤ (δ⁻¹ - ((a.seq m).abs)⁻¹) * ((a.seq n).abs)⁻¹ := Rat.mul_nonneg (by grind) hni_nn
      grind
    have h2 : δ⁻¹ * ((a.seq n).abs)⁻¹ ≤ δ⁻¹ * δ⁻¹ := by
      have : 0 ≤ δ⁻¹ * (δ⁻¹ - ((a.seq n).abs)⁻¹) :=
        Rat.mul_nonneg (Rat.le_of_lt (rat_inv_pos hδpos)) (by grind)
      grind
    grind
  have hstep1 : (a.seq n - a.seq m).abs * ((a.seq m).abs)⁻¹ * ((a.seq n).abs)⁻¹ ≤
      (a.seq n - a.seq m).abs * (δ⁻¹ * δ⁻¹) := by
    have : 0 ≤ (a.seq n - a.seq m).abs * (δ⁻¹ * δ⁻¹ - ((a.seq m).abs)⁻¹ * ((a.seq n).abs)⁻¹) :=
      Rat.mul_nonneg (rat_abs_nonneg _) (by grind)
    grind
  have hstep2 : (a.seq n - a.seq m).abs * (δ⁻¹ * δ⁻¹) < (ε * (δ * δ)) * (δ⁻¹ * δ⁻¹) := by
    have : 0 < (ε * (δ * δ) - (a.seq n - a.seq m).abs) * (δ⁻¹ * δ⁻¹) :=
      Rat.mul_pos (by grind) (Rat.mul_pos (rat_inv_pos hδpos) (rat_inv_pos hδpos))
    grind
  have hstep3 : (ε * (δ * δ)) * (δ⁻¹ * δ⁻¹) = ε := by
    calc (ε * (δ * δ)) * (δ⁻¹ * δ⁻¹)
        = ε * (δ * δ⁻¹) * (δ * δ⁻¹) := by grind
      _ = ε * 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind)]
      _ = ε := by grind
  grind

private theorem RCauchy.mul_invOfNeZero (a : RCauchy) (hne : R.mk a ≠ 0) :
    R.mk a * R.mk (RCauchy.invOfNeZero a hne) = 1 := by
  apply R.sound
  intro ε hε
  unfold RCauchy.invOfNeZero
  let hb := RCauchy.bounded_below_of_ne_zero hne
  let δ := Classical.choose hb
  have hδ := Classical.choose_spec hb
  let N0 := Classical.choose hδ.2
  have hN0 := Classical.choose_spec hδ.2
  refine ⟨N0, fun n hn => ?_⟩
  dsimp [RCauchy.mul, RCauchy.const]
  rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
  have hna : δ ≤ (a.seq n).abs := hN0 n hn
  have hδpos : 0 < δ := hδ.1
  have hne' : a.seq n ≠ 0 := by intro hz; rw [hz] at hna; unfold Rat.abs at hna; grind
  rw [Rat.mul_inv_cancel _ hne']
  have h0 : (1 : Rat) - 1 = 0 := by grind
  rw [h0]; unfold Rat.abs; grind

noncomputable def R.inv (x : R) : R :=
  if h : x = 0 then 0
  else
    let a := Classical.choose (R.exists_rep x)
    have ha : R.mk a = x := Classical.choose_spec (R.exists_rep x)
    R.mk (RCauchy.invOfNeZero a (ha.symm ▸ h))

noncomputable def R.div (x y : R) : R := x * R.inv y
noncomputable instance : Div R := ⟨R.div⟩

theorem R.mul_inv_cancel {x : R} (hx : x ≠ 0) : x * R.inv x = 1 := by
  unfold R.inv
  simp only [hx, ↓reduceDIte]
  have ha : R.mk (Classical.choose (R.exists_rep x)) = x := Classical.choose_spec (R.exists_rep x)
  conv => lhs; arg 1; rw [← ha]
  exact RCauchy.mul_invOfNeZero _ _

theorem R.inv_mul_cancel {x : R} (hx : x ≠ 0) : R.inv x * x = 1 := by
  rw [R.mul_comm]; exact R.mul_inv_cancel hx

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 : a * b * R.inv b = 0 * R.inv b := by rw [← h0]
  rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hb), R.mul_one, R.zero_mul] at h1
  exact R.ne_of_gt ha h1

theorem R.inv_pos {x : R} (hx : 0 < x) : 0 < R.inv x := by
  apply Classical.byContradiction; intro h
  have hle : R.inv x ≤ 0 := R.not_lt_iff_le.mp h
  have hnn : 0 ≤ -R.inv x := by
    have := R.neg_le_neg hle; rw [R.neg_zero] at this; exact this
  have hmul : 0 ≤ x * (-R.inv x) := R.mul_nonneg hx.1 hnn
  rw [R.mul_neg, R.mul_inv_cancel (R.ne_of_gt hx)] at hmul
  have h1 : (1 : R) ≤ 0 := by
    have := R.neg_le_neg hmul; rw [R.neg_neg, R.neg_zero] at this; exact this
  have h01 : (0 : R) ≤ 1 := fun ε hε => ⟨0, fun _ _ => by dsimp [RCauchy.const]; grind⟩
  exact R.zero_ne_one (R.le_antisymm h01 h1)

theorem R.div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  R.mul_pos ha (R.inv_pos hb)

theorem R.div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * R.inv b) * b = a
  rw [R.mul_assoc, R.inv_mul_cancel hb, R.mul_one]

theorem R.mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * R.inv b = a
  rw [R.mul_assoc, R.mul_inv_cancel hb, R.mul_one]

theorem R.zero_lt_one : (0 : R) < 1 :=
  ⟨fun ε hε => ⟨0, fun _ _ => by dsimp [RCauchy.const]; grind⟩, R.zero_ne_one⟩

-- Abs, Max, Min on R
noncomputable def R.abs (x : R) : R := if 0 ≤ x then x else -x
noncomputable def R.max (a b : R) : R := if a ≤ b then b else a
noncomputable def R.min (a b : R) : R := if a ≤ b then a else b

theorem R.abs_nonneg (x : R) : 0 ≤ R.abs x := by
  unfold R.abs; split
  · assumption
  · rename_i h
    have hlt := R.not_le_iff_lt.mp h
    have := R.neg_le_neg hlt.1; rw [R.neg_zero] at this; exact this

theorem R.abs_neg (x : R) : R.abs (-x) = R.abs x := by
  unfold R.abs
  by_cases hx : 0 ≤ x
  · by_cases hnx : 0 ≤ -x
    · have h0 : x = 0 := R.le_antisymm (by have := R.neg_le_neg hnx; rw [R.neg_neg, R.neg_zero] at this; exact this) hx
      subst h0; simp only [R.neg_zero, hx, ↓reduceIte]
    · simp only [hx, hnx, ↓reduceIte, R.neg_neg]
  · have hnx : 0 ≤ -x := by
      have := R.neg_le_neg (R.not_le_iff_lt.mp hx).1; rw [R.neg_zero] at this; exact this
    simp only [hx, hnx, ↓reduceIte]

theorem R.abs_zero : R.abs 0 = 0 := by
  unfold R.abs; simp only [R.le_refl, ↓reduceIte]

theorem R.abs_of_nonneg {x : R} (h : 0 ≤ x) : R.abs x = x := by
  unfold R.abs; simp only [h, ↓reduceIte]

theorem R.abs_of_nonpos {x : R} (h : x ≤ 0) : R.abs x = -x := by
  unfold R.abs; split
  · rename_i hge; have hx : x = 0 := R.le_antisymm h hge; rw [hx, R.neg_zero]
  · rfl

theorem R.le_abs (x : R) : x ≤ R.abs x := by
  unfold R.abs; split
  · exact R.le_refl x
  · rename_i h
    have hlt := R.not_le_iff_lt.mp h
    exact R.le_trans hlt.1 (by have := R.neg_le_neg hlt.1; rw [R.neg_zero] at this; exact this)

theorem R.neg_le_abs (x : R) : -x ≤ R.abs x := by
  rw [← R.abs_neg]; exact R.le_abs (-x)

theorem R.abs_le_iff {x b : R} : R.abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs x) h⟩
    have := R.neg_le_neg (R.le_trans (R.neg_le_abs x) h)
    rw [R.neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    unfold R.abs; split
    · exact h2
    · have := R.neg_le_neg h1; rw [R.neg_neg] at this; exact this

theorem R.abs_add (x y : R) : R.abs (x + y) ≤ R.abs x + R.abs y := by
  rw [R.abs_le_iff]
  constructor
  · rw [R.neg_add]
    have hx := R.neg_le_neg (R.neg_le_abs x); rw [R.neg_neg] at hx
    have hy := R.neg_le_neg (R.neg_le_abs y); rw [R.neg_neg] at hy
    exact R.add_le_add hx hy
  · exact R.add_le_add (R.le_abs x) (R.le_abs y)

theorem R.abs_mul (x y : R) : R.abs (x * y) = R.abs x * R.abs y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [R.abs_of_nonneg hx, R.abs_of_nonneg hy, R.abs_of_nonneg (R.mul_nonneg hx hy)]
  · have hy' : y ≤ 0 := (R.not_le_iff_lt.mp hy).1
    have hny : 0 ≤ -y := by have := R.neg_le_neg hy'; rw [R.neg_zero] at this; exact this
    have hxy : x * y ≤ 0 := by
      have := R.mul_nonneg hx hny; rw [R.mul_neg] at this
      have := R.neg_le_neg this; rw [R.neg_neg, R.neg_zero] at this; exact this
    rw [R.abs_of_nonneg hx, R.abs_of_nonpos hy', R.abs_of_nonpos hxy, R.mul_neg]
  · have hx' : x ≤ 0 := (R.not_le_iff_lt.mp hx).1
    have hnx : 0 ≤ -x := by have := R.neg_le_neg hx'; rw [R.neg_zero] at this; exact this
    have hxy : x * y ≤ 0 := by
      have := R.mul_nonneg hnx hy; rw [R.neg_mul] at this
      have := R.neg_le_neg this; rw [R.neg_neg, R.neg_zero] at this; exact this
    rw [R.abs_of_nonpos hx', R.abs_of_nonneg hy, R.abs_of_nonpos hxy, R.neg_mul]
  · have hx' : x ≤ 0 := (R.not_le_iff_lt.mp hx).1
    have hy' : y ≤ 0 := (R.not_le_iff_lt.mp hy).1
    have hnx : 0 ≤ -x := by have := R.neg_le_neg hx'; rw [R.neg_zero] at this; exact this
    have hny : 0 ≤ -y := by have := R.neg_le_neg hy'; rw [R.neg_zero] at this; exact this
    have hxy : 0 ≤ x * y := by
      have := R.mul_nonneg hnx hny; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this
    rw [R.abs_of_nonpos hx', R.abs_of_nonpos hy', R.abs_of_nonneg hxy, R.neg_mul, R.mul_neg, R.neg_neg]

theorem R.abs_eq_zero {x : R} : R.abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : -0 ≤ x ∧ x ≤ 0 := R.abs_le_iff.mp (h ▸ R.le_refl 0)
    rw [R.neg_zero] at h1
    exact R.le_antisymm h1.2 h1.1
  · intro h; rw [h, R.abs_zero]

-- Embedding of Rat into R preserves operations and order
theorem R.ofRat_add (p q : Rat) : R.ofRat (p + q) = R.ofRat p + R.ofRat q :=
  Quot.sound fun ε hε => ⟨0, fun _ _ => by
    dsimp [RCauchy.const, RCauchy.add]
    have h : p + q - (p + q) = 0 := by grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.ofRat_neg (p : Rat) : R.ofRat (-p) = -R.ofRat p :=
  Quot.sound fun ε hε => ⟨0, fun _ _ => by
    dsimp [RCauchy.const, RCauchy.neg]
    have h : -p - -p = 0 := by grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.ofRat_mul (p q : Rat) : R.ofRat (p * q) = R.ofRat p * R.ofRat q :=
  Quot.sound fun ε hε => ⟨0, fun _ _ => by
    dsimp [RCauchy.const, RCauchy.mul]
    have h : p * q - p * q = 0 := by grind
    rw [h]; unfold Rat.abs; grind⟩

theorem R.ofRat_le {p q : Rat} : R.ofRat p ≤ R.ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hlt
    have hpos : (0 : Rat) < (p - q) / 2 := rat_div_pos (by grind) (by grind)
    obtain ⟨N, hN⟩ := h ((p - q) / 2) hpos
    have := hN N (Nat.le_refl N)
    dsimp [RCauchy.const] at this; grind
  · intro h ε hε; exact ⟨0, fun _ _ => by dsimp [RCauchy.const]; grind⟩

theorem R.ofRat_lt {p q : Rat} : R.ofRat p < R.ofRat q ↔ p < q := by
  rw [R.lt_iff_le_not_le, R.ofRat_le, R.ofRat_le]; grind

-- Archimedean property and density of Rat in R
theorem R.archimedean (x : R) : ∃ n : Nat, x < R.ofNat n := by
  obtain ⟨a, rfl⟩ := R.exists_rep x
  obtain ⟨B, hBp, hB⟩ := a.bounded
  obtain ⟨N, hN⟩ := rat_archimedean (B + 1)
  refine ⟨N, ?_, ?_⟩
  · intro ε hε
    refine ⟨0, fun n _ => ?_⟩
    dsimp [RCauchy.const]
    have h1 := rat_le_abs (a.seq n)
    have h2 := hB n
    grind
  · intro heq
    have hle : R.ofRat (N : Rat) ≤ R.mk a := heq ▸ R.le_refl _
    obtain ⟨M, hM⟩ := hle (1 / 2) (by grind)
    have h1 := hM M (Nat.le_refl M)
    dsimp [RCauchy.const] at h1
    have h2 := rat_le_abs (a.seq M)
    have h3 := hB M
    grind

theorem R.exists_rat_between {x y : R} (h : x < y) :
    ∃ q : Rat, x < R.ofRat q ∧ R.ofRat q < y := by
  have hd : 0 < y - x := R.sub_pos.mpr h
  obtain ⟨N, hN⟩ := R.archimedean (R.inv (y - x))
  have hNpos : 0 < R.ofNat (N + 1) := by
    change R.ofRat 0 < R.ofRat ((N + 1 : Nat) : Rat)
    rw [R.ofRat_lt]; exact Rat.natCast_pos.mpr (Nat.succ_pos N)
  have hstep : R.ofRat (1 / ((N + 1 : Nat) : Rat)) < y - x := by
    have hlt1 : R.inv (y - x) < R.ofNat (N + 1) := by
      have : R.ofNat N < R.ofNat (N + 1) := by
        change R.ofRat (N : Rat) < R.ofRat ((N + 1 : Nat) : Rat)
        rw [R.ofRat_lt]; exact Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self N)
      exact R.lt_trans hN this
    have hmul : 1 < (y - x) * R.ofNat (N + 1) := by
      have h1 := R.mul_pos hd (R.sub_pos.mpr hlt1)
      rw [R.sub_eq_add_neg (R.ofNat (N + 1)), R.left_distrib, R.mul_neg,
          R.mul_inv_cancel (R.ne_of_gt hd), ← R.sub_eq_add_neg] at h1
      exact R.sub_pos.mp h1
    have hmul2 : R.inv (R.ofNat (N + 1)) < y - x := by
      have h1 := R.mul_pos (R.inv_pos hNpos) (R.sub_pos.mpr hmul)
      rw [R.sub_eq_add_neg ((y - x) * R.ofNat (N + 1)), R.left_distrib, R.mul_neg, R.mul_one,
          R.mul_comm (R.inv (R.ofNat (N + 1))), R.mul_assoc,
          R.mul_inv_cancel (R.ne_of_gt hNpos), R.mul_one, ← R.sub_eq_add_neg] at h1
      exact R.sub_pos.mp h1
    have hinv_eq : R.ofRat (1 / ((N + 1 : Nat) : Rat)) = R.inv (R.ofNat (N + 1)) := by
      have h1 : R.ofRat (1 / ((N + 1 : Nat) : Rat)) * R.ofNat (N + 1) = 1 := by
        change R.ofRat (1 / ((N + 1 : Nat) : Rat)) * R.ofRat ((N + 1 : Nat) : Rat) = R.ofRat 1
        rw [← R.ofRat_mul, Rat.div_def, Rat.one_mul,
            Rat.inv_mul_cancel _ (by have := Rat.natCast_pos.mpr (Nat.succ_pos N); grind)]
      have h2 := congrArg (fun t => t * R.inv (R.ofNat (N + 1))) h1
      rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hNpos), R.mul_one, R.one_mul] at h2
      exact h2
    rw [hinv_eq]; exact hmul2
  -- Now find an integer k such that x * (N+1) < k < y * (N+1)
  let M : Nat := N + 1
  have hMpos : (0 : R) < R.ofNat M := hNpos
  -- Using Archimedean property on x * M and -x * M, find smallest integer > x * M
  obtain ⟨K1, hK1⟩ := R.archimedean (x * R.ofNat M)
  obtain ⟨K2, hK2⟩ := R.archimedean (-(x * R.ofNat M))
  -- Search from -K2 to K1+1
  have hex_nat : ∃ j : Nat, x * R.ofNat M < R.ofInt ((j : Int) - (K2 : Int)) ∧
      R.ofInt ((j : Int) - (K2 : Int)) ≤ x * R.ofNat M + 1 := by
    have hbound : ∃ j : Nat, x * R.ofNat M < R.ofInt ((j : Int) - (K2 : Int)) := by
      refine ⟨K1 + K2, ?_⟩
      have heq : (((K1 + K2 : Nat) : Int) - (K2 : Int)) = (K1 : Int) := by omega
      rw [heq]; exact hK1
    -- Take the least j via strong induction / WellFounded
    let P : Nat → Prop := fun j => x * R.ofNat M < R.ofInt ((j : Int) - (K2 : Int))
    have hmin : ∀ j, P j → ∃ j0, P j0 ∧ ∀ i < j0, ¬P i := by
      intro j; induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj
        by_cases hprev : ∃ i, i < j ∧ P i
        · obtain ⟨i, hij, hi⟩ := hprev
          exact ih i hij hi
        · exact ⟨j, hj, fun i hij hi => hprev ⟨i, hij, hi⟩⟩
    obtain ⟨j, hj⟩ := hbound
    obtain ⟨j0, hj0, hleast⟩ := hmin j hj
    refine ⟨j0, hj0, ?_⟩
    cases j0 with
    | zero =>
      dsimp [P] at hj0
      have hneg : R.ofInt ((0 : Int) - (K2 : Int)) = -R.ofNat K2 := by
        change R.ofRat (((0 : Int) - (K2 : Int) : Int) : Rat) = -R.ofRat (K2 : Rat)
        rw [← R.ofRat_neg]
        congr 1
        rw [Rat.intCast_sub, Rat.intCast_natCast]; grind
      rw [hneg] at hj0
      have h1 := R.sub_pos.mpr hK2
      rw [R.sub_eq_add_neg, R.neg_neg] at h1
      have h2 := R.sub_pos.mpr hj0
      rw [R.sub_eq_add_neg, R.add_comm] at h2
      have h3 := R.add_lt_add h1 h2
      have h4 : (R.ofNat K2 + x * R.ofNat M) + (-(x * R.ofNat M) + -R.ofNat K2) = 0 := by
        rw [R.add_assoc, ← R.add_assoc (x * R.ofNat M), R.add_neg_cancel, R.zero_add, R.add_neg_cancel]
      rw [R.zero_add, h4] at h3
      exact absurd h3 (R.lt_irrefl 0)
    | succ j1 =>
      have hnot : ¬(x * R.ofNat M < R.ofInt ((j1 : Int) - (K2 : Int))) := hleast j1 (Nat.lt_succ_self j1)
      have hle : R.ofInt ((j1 : Int) - (K2 : Int)) ≤ x * R.ofNat M := R.not_lt_iff_le.mp hnot
      have hsucc : R.ofInt (((j1 + 1 : Nat) : Int) - (K2 : Int)) = R.ofInt ((j1 : Int) - (K2 : Int)) + 1 := by
        change R.ofRat ((((j1 + 1 : Nat) : Int) - (K2 : Int) : Int) : Rat) =
          R.ofRat (((j1 : Int) - (K2 : Int) : Int) : Rat) + R.ofRat 1
        rw [← R.ofRat_add]
        congr 1
        rw [Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast, Rat.intCast_natCast]
        grind
      rw [hsucc]
      exact R.add_le_add_right hle 1
  obtain ⟨j, hlow, hhigh⟩ := hex_nat
  let k : Int := (j : Int) - (K2 : Int)
  have hmul : R.ofRat ((k : Rat) / (M : Rat)) = R.ofInt k * R.inv (R.ofNat M) := by
    change R.ofRat ((k : Rat) * (M : Rat)⁻¹) = R.ofRat (k : Rat) * R.inv (R.ofRat (M : Rat))
    rw [R.ofRat_mul]
    congr 1
    have h1 : R.ofRat (M : Rat)⁻¹ * R.ofNat M = 1 := by
      change R.ofRat (M : Rat)⁻¹ * R.ofRat (M : Rat) = R.ofRat 1
      rw [← R.ofRat_mul, Rat.inv_mul_cancel _ (by have := Rat.natCast_pos.mpr (Nat.succ_pos N); grind)]
    have h2 := congrArg (fun t => t * R.inv (R.ofNat M)) h1
    rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hMpos), R.mul_one, R.one_mul] at h2
    exact h2
  refine ⟨(k : Rat) / (M : Rat), ?_, ?_⟩
  · -- x < k / M
    rw [hmul]
    have h1 := R.mul_pos (R.sub_pos.mpr hlow) (R.inv_pos hMpos)
    rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.mul_assoc,
        R.mul_inv_cancel (R.ne_of_gt hMpos), R.mul_one, ← R.sub_eq_add_neg] at h1
    exact R.sub_pos.mp h1
  · -- k / M < y
    have h1 : R.ofInt k < y * R.ofNat M := by
      have hstep' : 1 < (y - x) * R.ofNat M := by
        have hp := R.mul_pos (R.sub_pos.mpr hstep) hMpos
        rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul] at hp
        have hcancel : R.ofRat (1 / (M : Rat)) * R.ofNat M = 1 := by
          change R.ofRat (1 / (M : Rat)) * R.ofRat (M : Rat) = R.ofRat 1
          rw [← R.ofRat_mul, Rat.div_def, Rat.one_mul,
              Rat.inv_mul_cancel _ (by have := Rat.natCast_pos.mpr (Nat.succ_pos N); grind)]
        rw [hcancel, ← R.sub_eq_add_neg] at hp
        exact R.sub_pos.mp hp
      have h2 := R.add_lt_add_left hstep' (x * R.ofNat M)
      rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.add_comm (y * R.ofNat M),
          ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h2
      exact R.lt_of_le_of_lt hhigh h2
    rw [hmul]
    have h2 := R.mul_pos (R.sub_pos.mpr h1) (R.inv_pos hMpos)
    rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.mul_assoc,
        R.mul_inv_cancel (R.ne_of_gt hMpos), R.mul_one, ← R.sub_eq_add_neg] at h2
    exact R.sub_pos.mp h2

-- ============================================================================
-- SECTION 1C: COMPLETENESS, sSup, SEQUENCES, SERIES, SQRT
-- ============================================================================

theorem R.ofRat_sub (p q : Rat) : R.ofRat (p - q) = R.ofRat p - R.ofRat q := by
  have h : p - q = p + (-q) := by grind
  rw [h, R.ofRat_add, R.ofRat_neg]; rfl

theorem R.ofRat_abs (p : Rat) : R.abs (R.ofRat p) = R.ofRat p.abs := by
  unfold R.abs Rat.abs
  by_cases hp : (0 : Rat) ≤ p
  · have hR : (0 : R) ≤ R.ofRat p := R.ofRat_le.mpr hp
    simp only [hp, hR, ↓reduceIte]
  · have hR : ¬((0 : R) ≤ R.ofRat p) := fun h => hp (R.ofRat_le.mp h)
    simp only [hp, hR, ↓reduceIte, R.ofRat_neg]

theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  have h : a - b = -(b - a) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
  rw [h, R.abs_neg]

theorem R.abs_lt_iff {x b : R} : R.abs x < b ↔ -b < x ∧ x < b := by
  rw [R.lt_iff_le_not_le, R.lt_iff_le_not_le, R.lt_iff_le_not_le, R.abs_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨⟨h1, fun hle => hnot ?_⟩, ⟨h2, fun hle => hnot ?_⟩⟩
    · have := R.neg_le_neg hle; rw [R.neg_neg] at this
      exact R.le_trans this (R.neg_le_abs x)
    · exact R.le_trans hle (R.le_abs x)
  · rintro ⟨⟨h1, hn1⟩, ⟨h2, hn2⟩⟩
    refine ⟨⟨h1, h2⟩, fun hle => ?_⟩
    unfold R.abs at hle
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte] at hle; exact hn2 hle
    · simp only [hx, ↓reduceIte] at hle
      have := R.neg_le_neg hle; rw [R.neg_neg] at this; exact hn1 this

theorem R.two_pos : (0 : R) < 2 := by
  change R.ofRat 0 < R.ofRat 2; rw [R.ofRat_lt]; grind

theorem R.half_pos {ε : R} (hε : 0 < ε) : 0 < ε / 2 := R.div_pos hε R.two_pos

theorem R.half_add_half (x : R) : x / 2 + x / 2 = x := by
  change x * R.inv 2 + x * R.inv 2 = x
  rw [← R.left_distrib]
  have h2 : (R.inv 2 + R.inv 2) = 1 := by
    have : (1 + 1 : R) = 2 := by
      change R.ofRat 1 + R.ofRat 1 = R.ofRat 2
      rw [← R.ofRat_add]; congr 1; grind
    rw [← R.one_mul (R.inv 2), ← R.right_distrib, this, R.mul_inv_cancel (R.ne_of_gt R.two_pos)]
  rw [h2, R.mul_one]

theorem R.abs_tri (a b c : R) : R.abs (a - c) ≤ R.abs (a - b) + R.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc, ← R.add_assoc (-b), R.neg_add_cancel, R.zero_add]
  rw [h]; exact R.abs_add _ _

theorem R.le_of_forall_pos_le_add {a b : R} (h : ∀ ε : R, 0 < ε → a ≤ b + ε) : a ≤ b := by
  apply Classical.byContradiction; intro hnot
  have hlt : b < a := R.not_le_iff_lt.mp hnot
  have hd : 0 < (a - b) / 2 := R.half_pos (R.sub_pos.mpr hlt)
  have hle := h ((a - b) / 2) hd
  have h1 : b + (a - b) / 2 < a := by
    have hsum : b + ((a - b) / 2 + (a - b) / 2) = a := by
      rw [R.half_add_half, R.sub_eq_add_neg, R.add_comm a (-b), ← R.add_assoc,
          R.add_neg_cancel, R.zero_add]
    have hlt2 := R.add_lt_add_left hd (b + (a - b) / 2)
    rw [R.add_zero, R.add_assoc, hsum] at hlt2
    exact hlt2
  exact (R.lt_iff_le_not_le.mp h1).2 hle

-- Bisection for sSup
private noncomputable def bisectStep (S : R → Prop) (ab : Rat × Rat) : Rat × Rat :=
  let m := (ab.1 + ab.2) / 2
  if ∃ s, S s ∧ R.ofRat m ≤ s then (m, ab.2) else (ab.1, m)

private noncomputable def bisectSeq (S : R → Prop) (a0 b0 : Rat) : Nat → Rat × Rat
  | 0 => (a0, b0)
  | n + 1 => bisectStep S (bisectSeq S a0 b0 n)

private def pow2Rat : Nat → Rat
  | 0 => 1
  | n + 1 => 2 * pow2Rat n

private theorem pow2Rat_pos (n : Nat) : (0 : Rat) < pow2Rat n := by
  induction n with
  | zero => unfold pow2Rat; grind
  | succ n ih => unfold pow2Rat; exact Rat.mul_pos (by grind) ih

private theorem pow2Rat_ge_succ (n : Nat) : ((n + 1 : Nat) : Rat) ≤ pow2Rat n := by
  induction n with
  | zero => unfold pow2Rat; grind
  | succ n ih =>
    unfold pow2Rat
    have : ((n + 1 + 1 : Nat) : Rat) = ((n + 1 : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    have h1 : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos n)
    grind

private theorem bisect_inv (S : R → Prop) (a0 b0 : Rat)
    (hlo : ∃ s, S s ∧ R.ofRat a0 ≤ s) (hhi : ∀ s, S s → s ≤ R.ofRat b0) :
    ∀ n, (∃ s, S s ∧ R.ofRat (bisectSeq S a0 b0 n).1 ≤ s) ∧
         (∀ s, S s → s ≤ R.ofRat (bisectSeq S a0 b0 n).2) ∧
         (bisectSeq S a0 b0 n).2 - (bisectSeq S a0 b0 n).1 = (b0 - a0) / pow2Rat n := by
  intro n; induction n with
  | zero =>
    refine ⟨hlo, hhi, ?_⟩
    unfold bisectSeq pow2Rat; rw [Rat.div_def]; grind
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hstep_eq : bisectSeq S a0 b0 (n + 1) = bisectStep S (bisectSeq S a0 b0 n) := rfl
    rw [hstep_eq]
    unfold bisectStep
    dsimp only
    let a := (bisectSeq S a0 b0 n).1
    let b := (bisectSeq S a0 b0 n).2
    let m := (a + b) / 2
    have hp := pow2Rat_pos n
    have hhalf : (b - a) / 2 = (b0 - a0) / pow2Rat (n + 1) := by
      rw [ih3]
      have hpow : pow2Rat (n + 1) = 2 * pow2Rat n := rfl
      rw [hpow]
      have hne : 2 * pow2Rat n ≠ 0 := by
        have := Rat.mul_pos (by grind : (0 : Rat) < 2) hp; grind
      have hmul : (2 * pow2Rat n) * ((b0 - a0) / pow2Rat n / 2) =
          (2 * pow2Rat n) * ((b0 - a0) / (2 * pow2Rat n)) := by
        calc (2 * pow2Rat n) * ((b0 - a0) / pow2Rat n / 2)
            = (2 * 2⁻¹) * ((pow2Rat n * (pow2Rat n)⁻¹) * (b0 - a0)) := by
                rw [Rat.div_def, Rat.div_def]; grind
          _ = 1 * (1 * (b0 - a0)) := by
                rw [Rat.mul_inv_cancel 2 (by grind), Rat.mul_inv_cancel _ (by grind)]
          _ = (b0 - a0) * ((2 * pow2Rat n) * (2 * pow2Rat n)⁻¹) := by
                rw [Rat.mul_inv_cancel _ hne]; grind
          _ = (2 * pow2Rat n) * ((b0 - a0) / (2 * pow2Rat n)) := by
                rw [Rat.div_def]; grind
      have h2 := congrArg (fun t => (2 * pow2Rat n)⁻¹ * t) hmul
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul,
          ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul] at h2
      exact h2
    by_cases hm : ∃ s, S s ∧ R.ofRat m ≤ s
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
      refine ⟨hm, ih2, ?_⟩
      have hbm : b - m = (b - a) / 2 := by dsimp [m]; grind
      rw [hbm, hhalf]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
      refine ⟨ih1, fun s hs => ?_, ?_⟩
      · apply Classical.byContradiction; intro hnot
        exact hm ⟨s, hs, (R.not_le_iff_lt.mp hnot).1⟩
      · have hma : m - a = (b - a) / 2 := by dsimp [m]; grind
        rw [hma, hhalf]

private theorem bisect_mono (S : R → Prop) (a0 b0 : Rat)
    (hlo : ∃ s, S s ∧ R.ofRat a0 ≤ s) (hhi : ∀ s, S s → s ≤ R.ofRat b0) :
    ∀ n, (bisectSeq S a0 b0 n).1 ≤ (bisectSeq S a0 b0 (n + 1)).1 ∧
         (bisectSeq S a0 b0 (n + 1)).2 ≤ (bisectSeq S a0 b0 n).2 ∧
         (bisectSeq S a0 b0 n).1 ≤ (bisectSeq S a0 b0 n).2 := by
  intro n
  have hinv := bisect_inv S a0 b0 hlo hhi n
  have hle : (bisectSeq S a0 b0 n).1 ≤ (bisectSeq S a0 b0 n).2 := by
    obtain ⟨s, hs, hs1⟩ := hinv.1
    exact R.ofRat_le.mp (R.le_trans hs1 (hinv.2.1 s hs))
  have hstep_eq : bisectSeq S a0 b0 (n + 1) = bisectStep S (bisectSeq S a0 b0 n) := rfl
  refine ⟨?_, ?_, hle⟩
  · rw [hstep_eq]; unfold bisectStep; dsimp only; split <;> grind
  · rw [hstep_eq]; unfold bisectStep; dsimp only; split <;> grind

private theorem bisect_mono_le (S : R → Prop) (a0 b0 : Rat)
    (hlo : ∃ s, S s ∧ R.ofRat a0 ≤ s) (hhi : ∀ s, S s → s ≤ R.ofRat b0) :
    ∀ m n, m ≤ n → (bisectSeq S a0 b0 m).1 ≤ (bisectSeq S a0 b0 n).1 ∧
                   (bisectSeq S a0 b0 n).2 ≤ (bisectSeq S a0 b0 m).2 := by
  intro m n hmn
  induction hmn with
  | refl => exact ⟨by grind, by grind⟩
  | step h ih =>
    rename_i k
    have hstep := bisect_mono S a0 b0 hlo hhi k
    exact ⟨by grind, by grind⟩

private noncomputable def bisectCauchy (S : R → Prop) (a0 b0 : Rat)
    (hlo : ∃ s, S s ∧ R.ofRat a0 ≤ s) (hhi : ∀ s, S s → s ≤ R.ofRat b0) : RCauchy := by
  refine ⟨fun n => (bisectSeq S a0 b0 n).1, fun ε hε => ?_⟩
  have hba : 0 ≤ b0 - a0 := by
    obtain ⟨s, hs, hs1⟩ := hlo
    have := R.ofRat_le.mp (R.le_trans hs1 (hhi s hs)); grind
  obtain ⟨N, hN⟩ := rat_archimedean ((b0 - a0) / ε)
  refine ⟨N, fun m n hm hn => ?_⟩
  have hlen : (bisectSeq S a0 b0 N).2 - (bisectSeq S a0 b0 N).1 < ε := by
    rw [(bisect_inv S a0 b0 hlo hhi N).2.2]
    have hp := pow2Rat_pos N
    have hge : ((N + 1 : Nat) : Rat) ≤ pow2Rat N := pow2Rat_ge_succ N
    have hNlt : (b0 - a0) / ε < pow2Rat N := by
      have : (N : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self N)
      grind
    have hmul : b0 - a0 < ε * pow2Rat N := by
      have h1 : 0 < ε * (pow2Rat N - (b0 - a0) / ε) := Rat.mul_pos hε (by grind)
      have h2 : ε * ((b0 - a0) / ε) = b0 - a0 := by
        rw [Rat.div_def]; calc ε * ((b0 - a0) * ε⁻¹) = (b0 - a0) * (ε * ε⁻¹) := by grind
          _ = (b0 - a0) * 1 := by rw [Rat.mul_inv_cancel _ (by grind)]
          _ = b0 - a0 := by grind
      grind
    have h3 : 0 < (ε * pow2Rat N - (b0 - a0)) * (pow2Rat N)⁻¹ :=
      Rat.mul_pos (by grind) (rat_inv_pos hp)
    have h4 : (ε * pow2Rat N) * (pow2Rat N)⁻¹ = ε := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rw [Rat.div_def]; grind
  have hm1 := bisect_mono_le S a0 b0 hlo hhi N m hm
  have hn1 := bisect_mono_le S a0 b0 hlo hhi N n hn
  have hm2 := (bisect_mono S a0 b0 hlo hhi m).2.2
  have hn2 := (bisect_mono S a0 b0 hlo hhi n).2.2
  rw [rat_abs_lt_iff]; grind

theorem R.exists_sSup (S : R → Prop) (hne : ∃ s, S s) (hbdd : ∃ B, ∀ s, S s → s ≤ B) :
    ∃ L : R, (∀ s, S s → s ≤ L) ∧ (∀ M, (∀ s, S s → s ≤ M) → L ≤ M) := by
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a0, ha0⟩ := R.archimedean (-s0)
  obtain ⟨b0, hb0⟩ := R.archimedean B
  have hlo : ∃ s, S s ∧ R.ofRat (-(a0 : Rat)) ≤ s := by
    refine ⟨s0, hs0, ?_⟩
    rw [R.ofRat_neg]
    have := R.neg_le_neg ha0.1; rw [R.neg_neg] at this; exact this
  have hhi : ∀ s, S s → s ≤ R.ofRat (b0 : Rat) := fun s hs => R.le_trans (hB s hs) hb0.1
  let c := bisectCauchy S (-(a0 : Rat)) (b0 : Rat) hlo hhi
  refine ⟨R.mk c, ?_, ?_⟩
  · -- Upper bound: ∀ s ∈ S, s ≤ R.mk c
    intro s hs
    apply R.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := R.exists_rat_between hε
    have hqpos : (0 : Rat) < q := R.ofRat_lt.mp hq1
    -- For large n, b_n - a_n < q, and s ≤ b_n = a_n + (b_n - a_n) ≤ a_n + q
    have hba : 0 ≤ (b0 : Rat) - (-(a0 : Rat)) := by
      have := R.ofRat_le.mp (R.le_trans (Classical.choose_spec hlo).2 (hhi _ (Classical.choose_spec hlo).1))
      grind
    obtain ⟨N, hN⟩ := rat_archimedean (((b0 : Rat) - (-(a0 : Rat))) / q)
    have hlen : (bisectSeq S (-(a0 : Rat)) (b0 : Rat) N).2 - (bisectSeq S (-(a0 : Rat)) (b0 : Rat) N).1 < q := by
      rw [(bisect_inv S _ _ hlo hhi N).2.2]
      have hp := pow2Rat_pos N
      have hge := pow2Rat_ge_succ N
      have hNlt : ((b0 : Rat) - (-(a0 : Rat))) / q < pow2Rat N := by
        have : (N : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self N)
        grind
      have hmul : (b0 : Rat) - (-(a0 : Rat)) < q * pow2Rat N := by
        have h1 : 0 < q * (pow2Rat N - ((b0 : Rat) - (-(a0 : Rat))) / q) := Rat.mul_pos hqpos (by grind)
        have h2 : q * (((b0 : Rat) - (-(a0 : Rat))) / q) = (b0 : Rat) - (-(a0 : Rat)) := by
          rw [Rat.div_def]
          calc q * (((b0 : Rat) - (-(a0 : Rat))) * q⁻¹) = ((b0 : Rat) - (-(a0 : Rat))) * (q * q⁻¹) := by grind
            _ = ((b0 : Rat) - (-(a0 : Rat))) * 1 := by rw [Rat.mul_inv_cancel _ (by grind)]
            _ = (b0 : Rat) - (-(a0 : Rat)) := by grind
        grind
      have h3 : 0 < (q * pow2Rat N - ((b0 : Rat) - (-(a0 : Rat)))) * (pow2Rat N)⁻¹ :=
        Rat.mul_pos (by grind) (rat_inv_pos hp)
      have h4 : (q * pow2Rat N) * (pow2Rat N)⁻¹ = q := by
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      rw [Rat.div_def]; grind
    have hsle : s ≤ R.ofRat (bisectSeq S (-(a0 : Rat)) (b0 : Rat) N).2 :=
      (bisect_inv S _ _ hlo hhi N).2.1 s hs
    have hale : R.ofRat (bisectSeq S (-(a0 : Rat)) (b0 : Rat) N).1 ≤ R.mk c := by
      intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      dsimp [RCauchy.const, c, bisectCauchy]
      have := (bisect_mono_le S _ _ hlo hhi N n hn).1
      grind
    have hstep : R.ofRat (bisectSeq S (-(a0 : Rat)) (b0 : Rat) N).2 ≤
        R.ofRat (bisectSeq S (-(a0 : Rat)) (b0 : Rat) N).1 + R.ofRat q := by
      rw [← R.ofRat_add, R.ofRat_le]; grind
    exact R.le_trans hsle (R.le_trans hstep (R.add_le_add hale hq2.1))
  · -- Least upper bound: ∀ M, (∀ s ∈ S, s ≤ M) → R.mk c ≤ M
    intro M hM
    -- Each a_n ≤ M, so R.mk c ≤ M
    have hale : ∀ n, R.ofRat (c.seq n) ≤ M := by
      intro n
      obtain ⟨s, hs, hs1⟩ := (bisect_inv S _ _ hlo hhi n).1
      exact R.le_trans hs1 (hM s hs)
    apply R.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := R.exists_rat_between hε
    have hqpos : (0 : Rat) < q := R.ofRat_lt.mp hq1
    obtain ⟨N, hN⟩ := c.isCauchy q hqpos
    have hcle : R.mk c ≤ R.ofRat (c.seq N) + R.ofRat q := by
      rw [← R.ofRat_add]
      intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      dsimp [RCauchy.const]
      have := (rat_abs_lt_iff _ _).mp (hN n N hn (Nat.le_refl N))
      grind
    exact R.le_trans hcle (R.add_le_add (hale N) hq2.1)

noncomputable def R.sSup (S : R → Prop) : R :=
  if h : (∃ s, S s) ∧ (∃ B, ∀ s, S s → s ≤ B) then
    Classical.choose (R.exists_sSup S h.1 h.2)
  else 0

theorem R.le_sSup {S : R → Prop} (hbdd : ∃ B, ∀ s, S s → s ≤ B) {s : R} (hs : S s) :
    s ≤ R.sSup S := by
  unfold R.sSup
  have h : (∃ s, S s) ∧ (∃ B, ∀ s, S s → s ≤ B) := ⟨⟨s, hs⟩, hbdd⟩
  simp only [h]
  exact (Classical.choose_spec (R.exists_sSup S h.1 h.2)).1 s hs

theorem R.sSup_le {S : R → Prop} (hne : ∃ s, S s) {M : R} (hM : ∀ s, S s → s ≤ M) :
    R.sSup S ≤ M := by
  unfold R.sSup
  have h : (∃ s, S s) ∧ (∃ B, ∀ s, S s → s ≤ B) := ⟨hne, ⟨M, hM⟩⟩
  simp only [h]
  exact (Classical.choose_spec (R.exists_sSup S h.1 h.2)).2 M hM

-- Sequences and Series in R
def R.Tendsto (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → R.abs (f n - L) < ε

def R.IsCauchy (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → R.abs (f m - f n) < ε

def R.finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => R.finSum f n + f n

def R.HasSum (f : Nat → R) (s : R) : Prop :=
  R.Tendsto (R.finSum f) s

theorem R.tendsto_unique {f : Nat → R} {L1 L2 : R}
    (h1 : R.Tendsto f L1) (h2 : R.Tendsto f L2) : L1 = L2 := by
  apply R.eq_of_sub_eq_zero
  rw [← R.abs_eq_zero]
  apply R.le_antisymm _ (R.abs_nonneg _)
  apply R.le_of_forall_pos_le_add
  intro ε hε
  rw [R.zero_add]
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (R.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (R.half_pos hε)
  let N := Nat.max N1 N2
  have a1 := hN1 N (Nat.le_max_left _ _)
  have a2 := hN2 N (Nat.le_max_right _ _)
  have htri := R.abs_tri L1 (f N) L2
  rw [R.abs_sub_comm L1 (f N)] at htri
  have hsum := R.add_lt_add a1 a2
  rw [R.half_add_half] at hsum
  exact R.le_trans htri hsum.1

theorem R.cauchy_complete {f : Nat → R} (hf : R.IsCauchy f) : ∃ L : R, R.Tendsto f L := by
  -- For each k, choose q_k : Rat with |f k - ofRat q_k| < 1/(k+1)
  have hex : ∀ k : Nat, ∃ q : Rat, R.abs (f k - R.ofRat q) < R.ofRat (1 / ((k + 1 : Nat) : Rat)) := by
    intro k
    have hpos : (0 : R) < R.ofRat (1 / ((k + 1 : Nat) : Rat)) :=
      R.ofRat_lt.mpr (rat_inv_nat_pos k)
    have hlt : f k - R.ofRat (1 / ((k + 1 : Nat) : Rat)) < f k + R.ofRat (1 / ((k + 1 : Nat) : Rat)) := by
      have h1 := R.add_lt_add_left hpos (f k)
      have h2 := R.add_lt_add_left hpos (f k - R.ofRat (1 / ((k + 1 : Nat) : Rat)))
      rw [R.add_zero] at h1
      rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h2
      exact R.lt_trans h2 h1
    obtain ⟨q, hq1, hq2⟩ := R.exists_rat_between hlt
    refine ⟨q, R.abs_lt_iff.mpr ⟨?_, ?_⟩⟩
    · -- -d < f k - q  <==>  q < f k + d
      have h1 := R.sub_pos.mpr hq2
      have h2 : f k + R.ofRat (1 / ((k + 1 : Nat) : Rat)) - R.ofRat q =
          (f k - R.ofRat q) - (-R.ofRat (1 / ((k + 1 : Nat) : Rat))) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_neg,
            R.add_assoc, R.add_comm (R.ofRat (1 / ((k + 1 : Nat) : Rat))) (-R.ofRat q), ← R.add_assoc]
      rw [h2] at h1; exact R.sub_pos.mp h1
    · -- f k - q < d  <==>  f k - d < q
      have h1 := R.sub_pos.mpr hq1
      have h2 : R.ofRat q - (f k - R.ofRat (1 / ((k + 1 : Nat) : Rat))) =
          R.ofRat (1 / ((k + 1 : Nat) : Rat)) - (f k - R.ofRat q) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.neg_add, R.neg_add, R.neg_neg, R.neg_neg,
            R.add_comm (-f k) (R.ofRat (1 / ((k + 1 : Nat) : Rat))),
            ← R.add_assoc, R.add_comm (R.ofRat q), R.add_assoc, R.add_comm (R.ofRat q)]
      rw [h2] at h1; exact R.sub_pos.mp h1
  let q : Nat → Rat := fun k => Classical.choose (hex k)
  have hq : ∀ k, R.abs (f k - R.ofRat (q k)) < R.ofRat (1 / ((k + 1 : Nat) : Rat)) :=
    fun k => Classical.choose_spec (hex k)
  let c : RCauchy := ⟨q, fun ε hε => by
    have h3 : (0 : Rat) < ε / 3 := rat_div_pos hε (by grind)
    obtain ⟨N1, hN1⟩ := hf (R.ofRat (ε / 3)) (R.ofRat_lt.mpr h3)
    obtain ⟨N2, hN2⟩ := rat_inv_nat_lt h3
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hfm := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hqm := hq m
    have hqn := hq n
    have hle_m : 1 / ((m + 1 : Nat) : Rat) ≤ 1 / ((N2 + 1 : Nat) : Rat) := by
      have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hle : ((N2 + 1 : Nat) : Rat) ≤ ((m + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      have hp1 : (0 : Rat) < ((N2 + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N2)
      have hp2 : (0 : Rat) < ((m + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos m)
      have h1 : 0 ≤ (((m + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) *
          (((m + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹) :=
        Rat.mul_nonneg (by grind) (Rat.mul_nonneg (Rat.le_of_lt (rat_inv_pos hp2)) (Rat.le_of_lt (rat_inv_pos hp1)))
      have h2 : (((m + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) *
          (((m + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹) =
          1 / ((N2 + 1 : Nat) : Rat) - 1 / ((m + 1 : Nat) : Rat) := by
        rw [Rat.div_def, Rat.div_def]
        calc (((m + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) * (((m + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹)
            = (((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat)⁻¹) * ((N2 + 1 : Nat) : Rat)⁻¹ -
              (((N2 + 1 : Nat) : Rat) * ((N2 + 1 : Nat) : Rat)⁻¹) * ((m + 1 : Nat) : Rat)⁻¹ := by grind
          _ = 1 * ((N2 + 1 : Nat) : Rat)⁻¹ - 1 * ((m + 1 : Nat) : Rat)⁻¹ := by
              rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
      grind
    have hle_n : 1 / ((n + 1 : Nat) : Rat) ≤ 1 / ((N2 + 1 : Nat) : Rat) := by
      have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have hle : ((N2 + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      have hp1 : (0 : Rat) < ((N2 + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N2)
      have hp2 : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
      have h1 : 0 ≤ (((n + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) *
          (((n + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹) :=
        Rat.mul_nonneg (by grind) (Rat.mul_nonneg (Rat.le_of_lt (rat_inv_pos hp2)) (Rat.le_of_lt (rat_inv_pos hp1)))
      have h2 : (((n + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) *
          (((n + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹) =
          1 / ((N2 + 1 : Nat) : Rat) - 1 / ((n + 1 : Nat) : Rat) := by
        rw [Rat.div_def, Rat.div_def]
        calc (((n + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) * (((n + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹)
            = (((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat)⁻¹) * ((N2 + 1 : Nat) : Rat)⁻¹ -
              (((N2 + 1 : Nat) : Rat) * ((N2 + 1 : Nat) : Rat)⁻¹) * ((n + 1 : Nat) : Rat)⁻¹ := by grind
          _ = 1 * ((N2 + 1 : Nat) : Rat)⁻¹ - 1 * ((n + 1 : Nat) : Rat)⁻¹ := by
              rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
      grind
    have hR : R.abs (R.ofRat (q m) - R.ofRat (q n)) < R.ofRat ε := by
      have t1 := R.abs_tri (R.ofRat (q m)) (f m) (R.ofRat (q n))
      have t2 := R.abs_tri (f m) (f n) (R.ofRat (q n))
      rw [R.abs_sub_comm (R.ofRat (q m)) (f m)] at t1
      have hqm' : R.abs (f m - R.ofRat (q m)) < R.ofRat (ε / 3) :=
        R.lt_trans hqm (R.ofRat_lt.mpr (by grind))
      have hqn' : R.abs (f n - R.ofRat (q n)) < R.ofRat (ε / 3) :=
        R.lt_trans hqn (R.ofRat_lt.mpr (by grind))
      have hsum : R.ofRat (ε / 3) + (R.ofRat (ε / 3) + R.ofRat (ε / 3)) = R.ofRat ε := by
        rw [← R.ofRat_add, ← R.ofRat_add]; congr 1; grind
      rw [← hsum]
      exact R.lt_of_le_of_lt t1 (R.add_lt_add hqm' (R.lt_of_le_of_lt t2 (R.add_lt_add hfm hqn')))
    rw [← R.ofRat_sub, R.ofRat_abs, R.ofRat_lt] at hR
    exact hR⟩
  refine ⟨R.mk c, fun ε hε => ?_⟩
  obtain ⟨r, hr1, hr2⟩ := R.exists_rat_between hε
  have hrpos : (0 : Rat) < r := R.ofRat_lt.mp hr1
  have hr3 : (0 : Rat) < r / 3 := rat_div_pos hrpos (by grind)
  obtain ⟨N1, hN1⟩ := c.isCauchy (r / 3) hr3
  obtain ⟨N2, hN2⟩ := rat_inv_nat_lt hr3
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hq n
  have hle_n : 1 / ((n + 1 : Nat) : Rat) < r / 3 := by
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hle : ((N2 + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hp1 : (0 : Rat) < ((N2 + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N2)
    have hp2 : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
    have ha : 0 ≤ (((n + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) *
        (((n + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹) :=
      Rat.mul_nonneg (by grind) (Rat.mul_nonneg (Rat.le_of_lt (rat_inv_pos hp2)) (Rat.le_of_lt (rat_inv_pos hp1)))
    have hb : (((n + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) *
        (((n + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹) =
        1 / ((N2 + 1 : Nat) : Rat) - 1 / ((n + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def]
      calc (((n + 1 : Nat) : Rat) - ((N2 + 1 : Nat) : Rat)) * (((n + 1 : Nat) : Rat)⁻¹ * ((N2 + 1 : Nat) : Rat)⁻¹)
          = (((n + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat)⁻¹) * ((N2 + 1 : Nat) : Rat)⁻¹ -
            (((N2 + 1 : Nat) : Rat) * ((N2 + 1 : Nat) : Rat)⁻¹) * ((n + 1 : Nat) : Rat)⁻¹ := by grind
        _ = 1 * ((N2 + 1 : Nat) : Rat)⁻¹ - 1 * ((n + 1 : Nat) : Rat)⁻¹ := by
            rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
    grind
  have h1' : R.abs (f n - R.ofRat (q n)) < R.ofRat (r / 3) := R.lt_trans h1 (R.ofRat_lt.mpr hle_n)
  have h2 : R.abs (R.ofRat (q n) - R.mk c) ≤ R.ofRat (r / 3) := by
    rw [R.abs_le_iff]
    constructor
    · -- -(r/3) ≤ q n - c  <==>  c ≤ q n + r/3
      have hle : R.mk c ≤ R.ofRat (q n + r / 3) := by
        intro δ hδ
        refine ⟨N1, fun m hm => ?_⟩
        dsimp [RCauchy.const, c]
        have := (rat_abs_lt_iff _ _).mp (hN1 m n hm (Nat.le_trans (Nat.le_max_left _ _) hn))
        grind
      rw [R.ofRat_add] at hle
      have hsub := R.sub_nonneg.mpr hle
      have heq : R.ofRat (q n) + R.ofRat (r / 3) - R.mk c =
          (R.ofRat (q n) - R.mk c) - (-R.ofRat (r / 3)) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_neg,
            R.add_assoc, R.add_comm (R.ofRat (r / 3)), ← R.add_assoc]
      rw [heq] at hsub; exact R.sub_nonneg.mp hsub
    · -- q n - c ≤ r/3  <==>  q n - r/3 ≤ c
      have hle : R.ofRat (q n - r / 3) ≤ R.mk c := by
        intro δ hδ
        refine ⟨N1, fun m hm => ?_⟩
        dsimp [RCauchy.const, c]
        have := (rat_abs_lt_iff _ _).mp (hN1 m n hm (Nat.le_trans (Nat.le_max_left _ _) hn))
        grind
      rw [R.ofRat_sub] at hle
      have hsub := R.sub_nonneg.mpr hle
      have heq : R.mk c - (R.ofRat (q n) - R.ofRat (r / 3)) =
          R.ofRat (r / 3) - (R.ofRat (q n) - R.mk c) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.neg_add, R.neg_add, R.neg_neg, R.neg_neg,
            R.add_comm (-R.ofRat (q n)) (R.ofRat (r / 3)),
            ← R.add_assoc, R.add_comm (R.mk c), R.add_assoc, R.add_comm (R.mk c)]
      rw [heq] at hsub; exact R.sub_nonneg.mp hsub
  have htri := R.abs_tri (f n) (R.ofRat (q n)) (R.mk c)
  have hsum : R.ofRat (r / 3) + R.ofRat (r / 3) < R.ofRat r := by
    rw [← R.ofRat_add, R.ofRat_lt]; grind
  exact R.lt_trans (R.lt_of_le_of_lt htri (R.lt_of_lt_of_le (R.add_lt_add_right h1' _)
    (R.add_le_add_left h2 _))) (R.lt_trans hsum hr2)

theorem R.tendsto_of_monotone_bounded {f : Nat → R}
    (hmono : ∀ n, f n ≤ f (n + 1)) (hbdd : ∃ B, ∀ n, f n ≤ B) :
    R.Tendsto f (R.sSup (fun y => ∃ n, f n = y)) := by
  have hmono_le : ∀ m n, m ≤ n → f m ≤ f n := by
    intro m n hmn; induction hmn with
    | refl => exact R.le_refl _
    | step _ ih => exact R.le_trans ih (hmono _)
  let S : R → Prop := fun y => ∃ n, f n = y
  have hS_bdd : ∃ B, ∀ y, S y → y ≤ B := by
    obtain ⟨B, hB⟩ := hbdd; exact ⟨B, fun y ⟨n, hn⟩ => hn ▸ hB n⟩
  intro ε hε
  -- There exists N with sSup S - ε < f N
  have hex : ∃ N, R.sSup S - ε < f N := by
    apply Classical.byContradiction; intro h
    have hle : R.sSup S ≤ R.sSup S - ε := R.sSup_le ⟨f 0, 0, rfl⟩ fun y ⟨n, hn⟩ => by
      subst hn; apply Classical.byContradiction; intro hlt
      exact h ⟨n, R.not_le_iff_lt.mp hlt⟩
    have hlt : R.sSup S - ε < R.sSup S := by
      have h1 := R.add_lt_add_left hε (R.sSup S - ε)
      rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
      exact h1
    exact (R.lt_iff_le_not_le.mp hlt).2 hle
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn => ?_⟩
  have h1 : f n ≤ R.sSup S := R.le_sSup hS_bdd ⟨n, rfl⟩
  have h2 : R.sSup S - ε < f n := R.lt_of_lt_of_le hN (hmono_le N n hn)
  rw [R.abs_lt_iff]
  refine ⟨?_, ?_⟩
  · -- -ε < f n - sSup S  <==>  sSup S - ε < f n
    have hsub := R.sub_pos.mpr h2
    have heq : f n - (R.sSup S - ε) = (f n - R.sSup S) - (-ε) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
          R.neg_add, R.neg_neg, R.add_assoc]
    rw [heq] at hsub; exact R.sub_pos.mp hsub
  · -- f n - sSup S ≤ 0 < ε
    have hle0 : f n - R.sSup S ≤ 0 := by
      have := R.neg_le_neg (R.sub_nonneg.mpr h1)
      rw [R.neg_zero, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm] at this
      exact this
    exact R.lt_of_le_of_lt hle0 hε

-- Square root on R
noncomputable def R.sqrt (x : R) : R :=
  if 0 ≤ x then R.sSup (fun t => 0 ≤ t ∧ t * t ≤ x) else 0

theorem R.sqrt_nonneg (x : R) : 0 ≤ R.sqrt x := by
  unfold R.sqrt; split
  · rename_i hx
    have hbdd : ∃ B, ∀ t, (0 ≤ t ∧ t * t ≤ x) → t ≤ B := by
      refine ⟨x + 1, fun t ⟨ht0, ht2⟩ => ?_⟩
      rcases R.le_total t 1 with h1 | h1
      · exact R.le_trans h1 (by have := R.add_le_add_right hx 1; rw [R.zero_add] at this; exact this)
      · have hle : t ≤ t * t := by
          have := R.mul_le_mul_of_nonneg_left h1 ht0; rw [R.mul_one] at this; exact this
        have hx1 : x ≤ x + 1 := by
          have := R.add_le_add_left R.zero_lt_one.1 x; rw [R.add_zero] at this; exact this
        exact R.le_trans hle (R.le_trans ht2 hx1)
    exact R.le_sSup hbdd ⟨R.le_refl 0, by rw [R.zero_mul]; exact hx⟩
  · exact R.le_refl 0

theorem R.sqrt_mul_self {x : R} (hx : 0 ≤ x) : R.sqrt x * R.sqrt x = x := by
  unfold R.sqrt; simp only [hx, ↓reduceIte]
  let S : R → Prop := fun t => 0 ≤ t ∧ t * t ≤ x
  have hne : ∃ t, S t := ⟨0, R.le_refl 0, by rw [R.zero_mul]; exact hx⟩
  have hbdd : ∃ B, ∀ t, S t → t ≤ B := by
    refine ⟨x + 1, fun t ⟨ht0, ht2⟩ => ?_⟩
    rcases R.le_total t 1 with h1 | h1
    · exact R.le_trans h1 (by have := R.add_le_add_right hx 1; rw [R.zero_add] at this; exact this)
    · have hle : t ≤ t * t := by
        have := R.mul_le_mul_of_nonneg_left h1 ht0; rw [R.mul_one] at this; exact this
      have hx1 : x ≤ x + 1 := by
        have := R.add_le_add_left R.zero_lt_one.1 x; rw [R.add_zero] at this; exact this
      exact R.le_trans hle (R.le_trans ht2 hx1)
  let s := R.sSup S
  have hs0 : 0 ≤ s := R.le_sSup hbdd ⟨R.le_refl 0, by rw [R.zero_mul]; exact hx⟩
  apply R.le_antisymm
  · -- s * s ≤ x
    apply Classical.byContradiction; intro hnot
    have hlt : x < s * s := R.not_le_iff_lt.mp hnot
    have hspos : 0 < s := by
      refine ⟨hs0, fun h0 => ?_⟩
      rw [← h0, R.zero_mul] at hlt
      exact (R.lt_iff_le_not_le.mp hlt).2 hx
    let δ := R.min (s / 2) ((s * s - x) / (2 * s))
    have hδpos : 0 < δ := by
      have h1 : 0 < s / 2 := R.half_pos hspos
      have h2 : 0 < (s * s - x) / (2 * s) := R.div_pos (R.sub_pos.mpr hlt) (R.mul_pos R.two_pos hspos)
      unfold δ R.min; split <;> assumption
    have hδ1 : δ ≤ s / 2 := by unfold δ R.min; split; exact R.le_refl _; exact (R.not_le_iff_lt.mp ‹_›).1
    have hδ2 : δ ≤ (s * s - x) / (2 * s) := by unfold δ R.min; split; assumption; exact R.le_refl _
    -- s - δ is an upper bound for S!
    have hub : ∀ t, S t → t ≤ s - δ := by
      intro t ⟨ht0, ht2⟩
      apply Classical.byContradiction; intro hnot2
      have hgt : s - δ < t := R.not_le_iff_lt.mp hnot2
      have hsd0 : 0 ≤ s - δ := by
        have h1 : s / 2 ≤ s := by
          have := R.add_le_add_left (R.half_pos hspos).1 (s / 2)
          rw [R.add_zero, R.half_add_half] at this; exact this
        exact R.sub_nonneg.mpr (R.le_trans hδ1 h1)
      have hsq : (s - δ) * (s - δ) ≤ t * t :=
        R.le_trans (R.mul_le_mul_of_nonneg_left hgt.1 hsd0) (R.mul_le_mul_of_nonneg_right hgt.1 ht0)
      have hexp : s * s - 2 * s * δ ≤ (s - δ) * (s - δ) := by
        have h1 : (s - δ) * (s - δ) = s * s - 2 * s * δ + δ * δ := by
          have h2 : (2 : R) = 1 + 1 := by
            change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1; grind
          rw [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
              R.mul_neg, R.neg_mul, R.mul_neg, R.neg_mul, R.neg_neg, h2, R.right_distrib, R.one_mul,
              R.right_distrib, R.sub_eq_add_neg, R.neg_add, R.mul_comm δ s]
          rw [R.add_assoc (s * s), ← R.add_assoc (-(s * δ)) (-(s * δ)) (δ * δ),
              ← R.add_assoc (s * s)]
        rw [h1]
        have := R.add_le_add_left (R.mul_nonneg hδpos.1 hδpos.1) (s * s - 2 * s * δ)
        rw [R.add_zero] at this; exact this
      have h2s : 2 * s * δ ≤ s * s - x := by
        have h1 := R.mul_le_mul_of_nonneg_right hδ2 (R.mul_pos R.two_pos hspos).1
        rw [R.div_mul_cancel (R.ne_of_gt (R.mul_pos R.two_pos hspos)), R.mul_comm δ (2 * s)] at h1
        exact h1
      have hxle : x ≤ s * s - 2 * s * δ := by
        have h1 := R.add_le_add_left h2s x
        have h2 := R.sub_nonneg.mpr h1
        have heq : x + (s * s - x) - (x + 2 * s * δ) = (s * s - 2 * s * δ) - x := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
              R.neg_add, R.add_comm (s * s) (-x), ← R.add_assoc x (-x), R.add_neg_cancel, R.zero_add,
              R.add_assoc, R.add_comm (-x), ← R.add_assoc]
        rw [heq] at h2; exact R.sub_nonneg.mp h2
      have hstrict : x < t * t := by
        have hsq_lt : (s - δ) * (s - δ) < t * t := by
          have htpos : 0 < t := R.lt_of_le_of_lt hsd0 hgt
          have h1 := R.mul_pos (R.sub_pos.mpr hgt) (R.lt_of_lt_of_le htpos (by
            have := R.add_le_add_left hsd0 t; rw [R.add_zero] at this; exact this))
          have hdiff : (t - (s - δ)) * (t + (s - δ)) = t * t - (s - δ) * (s - δ) := by
            rw [R.sub_eq_add_neg t, R.right_distrib, R.left_distrib, R.left_distrib,
                R.neg_mul, R.neg_mul, R.mul_comm (s - δ) t, R.sub_eq_add_neg (t * t)]
            rw [R.add_assoc (t * t), ← R.add_assoc (t * (s - δ)), R.add_neg_cancel, R.zero_add]
          rw [hdiff] at h1; exact R.sub_pos.mp h1
        exact R.lt_of_le_of_lt (R.le_trans hxle hexp) hsq_lt
      exact (R.lt_iff_le_not_le.mp hstrict).2 ht2
    have hle : s ≤ s - δ := R.sSup_le hne hub
    have hlt2 : s - δ < s := by
      have h1 := R.add_lt_add_left hδpos (s - δ)
      rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
      exact h1
    exact (R.lt_iff_le_not_le.mp hlt2).2 hle
  · -- x ≤ s * s
    apply Classical.byContradiction; intro hnot
    have hlt : s * s < x := R.not_le_iff_lt.mp hnot
    let δ := R.min 1 ((x - s * s) / (2 * s + 1))
    have hdenpos : 0 < 2 * s + 1 := by
      have h1 := R.mul_nonneg R.two_pos.1 hs0
      have h2 := R.add_lt_add_left R.zero_lt_one (2 * s)
      rw [R.add_zero] at h2
      exact R.lt_of_le_of_lt h1 h2
    have hδpos : 0 < δ := by
      have h2 : 0 < (x - s * s) / (2 * s + 1) := R.div_pos (R.sub_pos.mpr hlt) hdenpos
      unfold δ R.min; split; exact R.zero_lt_one; exact h2
    have hδ1 : δ ≤ 1 := by unfold δ R.min; split; exact R.le_refl 1; exact (R.not_le_iff_lt.mp ‹_›).1
    have hδ2 : δ ≤ (x - s * s) / (2 * s + 1) := by unfold δ R.min; split; assumption; exact R.le_refl _
    have hmem : S (s + δ) := by
      refine ⟨R.add_le_add hs0 hδpos.1 |> fun hh => by rw [R.zero_add] at hh; exact hh, ?_⟩
      have hsq : (s + δ) * (s + δ) ≤ s * s + (2 * s + 1) * δ := by
        have h1 : (s + δ) * (s + δ) = s * s + 2 * s * δ + δ * δ := by
          have h2 : (2 : R) = 1 + 1 := by
            change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1; grind
          rw [R.left_distrib, R.right_distrib, R.right_distrib, h2, R.right_distrib, R.one_mul,
              R.right_distrib, R.mul_comm δ s, ← R.add_assoc (s * s + s * δ),
              R.add_assoc (s * s) (s * δ) (s * δ)]
        have h2 : δ * δ ≤ 1 * δ := R.mul_le_mul_of_nonneg_right hδ1 hδpos.1
        rw [h1, R.right_distrib, ← R.add_assoc (s * s)]
        exact R.add_le_add_left h2 _
      have hmul : (2 * s + 1) * δ ≤ x - s * s := by
        have h1 := R.mul_le_mul_of_nonneg_right hδ2 hdenpos.1
        rw [R.div_mul_cancel (R.ne_of_gt hdenpos), R.mul_comm δ (2 * s + 1)] at h1
        exact h1
      have hadd := R.add_le_add_left hmul (s * s)
      rw [R.sub_eq_add_neg, R.add_comm x (-(s * s)), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at hadd
      exact R.le_trans hsq hadd
    have hle : s + δ ≤ s := R.le_sSup hbdd hmem
    have hlt2 : s < s + δ := by
      have h1 := R.add_lt_add_left hδpos s; rw [R.add_zero] at h1; exact h1
    exact (R.lt_iff_le_not_le.mp hlt2).2 hle

-- ============================================================================
-- SECTION 1D: EXP, LOG, RPOW, YOUNG, HOLDER, MINKOWSKI
-- ============================================================================

def R.pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => R.pow x n * x

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => unfold natFact; omega
  | succ n ih => unfold natFact; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem R.ofNat_pos {n : Nat} (h : 0 < n) : (0 : R) < R.ofNat n := by
  change R.ofRat 0 < R.ofRat (n : Rat)
  rw [R.ofRat_lt]; exact Rat.natCast_pos.mpr h

theorem R.ofNat_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  change R.ofRat ((m + n : Nat) : Rat) = R.ofRat (m : Rat) + R.ofRat (n : Rat)
  rw [← R.ofRat_add, Rat.natCast_add]

theorem R.ofNat_mul (m n : Nat) : R.ofNat (m * n) = R.ofNat m * R.ofNat n := by
  change R.ofRat ((m * n : Nat) : Rat) = R.ofRat (m : Rat) * R.ofRat (n : Rat)
  rw [← R.ofRat_mul, Rat.natCast_mul]

theorem R.pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ R.pow x n := by
  induction n with
  | zero => exact R.zero_lt_one.1
  | succ n ih => exact R.mul_nonneg ih hx

theorem R.finSum_nonneg {f : Nat → R} (hf : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ R.finSum f n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    unfold R.finSum
    have := R.add_le_add ih (hf n); rw [R.zero_add] at this; exact this

theorem R.finSum_le_finSum {f g : Nat → R} (h : ∀ i, f i ≤ g i) (n : Nat) :
    R.finSum f n ≤ R.finSum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih => exact R.add_le_add ih (h n)

theorem R.finSum_add (f g : Nat → R) (n : Nat) :
    R.finSum (fun i => f i + g i) n = R.finSum f n + R.finSum g n := by
  induction n with
  | zero => unfold R.finSum; rw [R.add_zero]
  | succ n ih =>
    unfold R.finSum; rw [ih]
    rw [R.add_assoc, ← R.add_assoc (R.finSum g n), R.add_comm (R.finSum g n) (f n),
        R.add_assoc (f n), ← R.add_assoc]

theorem R.finSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    R.finSum (fun i => c * f i) n = c * R.finSum f n := by
  induction n with
  | zero => unfold R.finSum; rw [R.mul_zero]
  | succ n ih => unfold R.finSum; rw [ih, R.left_distrib]

theorem R.finSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    R.finSum (fun i => f i * c) n = R.finSum f n * c := by
  induction n with
  | zero => unfold R.finSum; rw [R.zero_mul]
  | succ n ih => unfold R.finSum; rw [ih, R.right_distrib]

theorem R.mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

theorem R.mul_right_comm (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [R.mul_assoc, R.mul_comm b c, ← R.mul_assoc]

theorem R.finSum_zero (f : Nat → R) : R.finSum f 0 = 0 := rfl
theorem R.finSum_succ (f : Nat → R) (n : Nat) : R.finSum f (n + 1) = R.finSum f n + f n := rfl

theorem R.finSum_mono {f : Nat → R} (hf : ∀ i, 0 ≤ f i) {m n : Nat} (hmn : m ≤ n) :
    R.finSum f m ≤ R.finSum f n := by
  induction hmn with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    rw [R.finSum_succ]
    have := R.add_le_add_left (hf k) (R.finSum f k)
    rw [R.add_zero] at this
    exact R.le_trans ih this

private noncomputable def expTerm (x : R) (k : Nat) : R :=
  R.pow x k / R.ofNat (natFact k)

private theorem expTerm_nonneg {x : R} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k :=
  R.mul_nonneg (R.pow_nonneg hx k) (R.inv_pos (R.ofNat_pos (natFact_pos k))).1

private theorem expTerm_succ (x : R) (k : Nat) :
    expTerm x (k + 1) = expTerm x k * (x / R.ofNat (k + 1)) := by
  unfold expTerm
  have h1 : R.ofNat (natFact (k + 1)) = R.ofNat (k + 1) * R.ofNat (natFact k) := by
    have hf : natFact (k + 1) = (k + 1) * natFact k := rfl
    rw [hf]; exact R.ofNat_mul (k + 1) (natFact k)
  have hk : R.ofNat (k + 1) ≠ 0 := R.ne_of_gt (R.ofNat_pos (Nat.succ_pos k))
  have hf : R.ofNat (natFact k) ≠ 0 := R.ne_of_gt (R.ofNat_pos (natFact_pos k))
  have hinv : R.inv (R.ofNat (k + 1) * R.ofNat (natFact k)) =
      R.inv (R.ofNat (natFact k)) * R.inv (R.ofNat (k + 1)) := by
    have hmul : (R.ofNat (k + 1) * R.ofNat (natFact k)) *
        (R.inv (R.ofNat (natFact k)) * R.inv (R.ofNat (k + 1))) = 1 := by
      rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (natFact k)), R.mul_inv_cancel hf,
          R.one_mul, R.mul_inv_cancel hk]
    have h2 := congrArg (fun t => R.inv (R.ofNat (k + 1) * R.ofNat (natFact k)) * t) hmul
    rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt (R.mul_pos (R.ofNat_pos (Nat.succ_pos k))
        (R.ofNat_pos (natFact_pos k)))), R.one_mul, R.mul_one] at h2
    exact h2.symm
  change (R.pow x k * x) * R.inv (R.ofNat (natFact (k + 1))) =
    (R.pow x k * R.inv (R.ofNat (natFact k))) * (x * R.inv (R.ofNat (k + 1)))
  rw [h1, hinv]
  rw [R.mul_assoc (R.pow x k), R.mul_assoc (R.pow x k),
      ← R.mul_assoc x, R.mul_comm x (R.inv (R.ofNat (natFact k))), R.mul_assoc]

private theorem expSum_bounded {x : R} (hx : 0 ≤ x) :
    ∃ B : R, ∀ n : Nat, R.finSum (expTerm x) n ≤ B := by
  obtain ⟨M, hM⟩ := R.archimedean (2 * x)
  have hstep : ∀ k, M ≤ k → expTerm x (k + 1) ≤ expTerm x k / 2 := by
    intro k hk
    rw [expTerm_succ]
    have h2x : 2 * x ≤ R.ofNat (k + 1) := by
      have hMk : R.ofNat M ≤ R.ofNat (k + 1) := by
        change R.ofRat (M : Rat) ≤ R.ofRat ((k + 1 : Nat) : Rat)
        rw [R.ofRat_le]; exact Rat.natCast_le_natCast.mpr (by omega)
      exact R.le_trans hM.1 hMk
    have hdiv : x / R.ofNat (k + 1) ≤ 1 / 2 := by
      have hkpos : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
      have h1 := R.mul_le_mul_of_nonneg_right h2x (R.mul_pos (R.inv_pos R.two_pos) (R.inv_pos hkpos)).1
      have lhs : (2 * x) * (R.inv 2 * R.inv (R.ofNat (k + 1))) = x / R.ofNat (k + 1) := by
        change (2 * x) * (R.inv 2 * R.inv (R.ofNat (k + 1))) = x * R.inv (R.ofNat (k + 1))
        rw [R.mul_comm 2 x, R.mul_assoc x 2, ← R.mul_assoc 2, R.mul_inv_cancel (R.ne_of_gt R.two_pos), R.one_mul]
      have rhs : R.ofNat (k + 1) * (R.inv 2 * R.inv (R.ofNat (k + 1))) = 1 / 2 := by
        change R.ofNat (k + 1) * (R.inv 2 * R.inv (R.ofNat (k + 1))) = 1 * R.inv 2
        rw [R.mul_comm (R.inv 2), ← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hkpos)]
      rw [lhs, rhs] at h1; exact h1
    have h2 := R.mul_le_mul_of_nonneg_left hdiv (expTerm_nonneg hx k)
    have hrhs : expTerm x k * (1 / 2) = expTerm x k / 2 := by
      change expTerm x k * (1 * R.inv 2) = expTerm x k * R.inv 2; rw [R.one_mul]
    rw [hrhs] at h2; exact h2
  -- By induction on j, finSum (M + j) + expTerm x (M + j) ≤ finSum M + 2 * expTerm x M
  have htail : ∀ j : Nat, R.finSum (expTerm x) (M + j) + 2 * expTerm x (M + j) ≤
      R.finSum (expTerm x) M + 2 * expTerm x M := by
    intro j; induction j with
    | zero => exact R.le_refl _
    | succ j ih =>
      have hnext : R.finSum (expTerm x) (M + (j + 1)) + 2 * expTerm x (M + (j + 1)) ≤
          R.finSum (expTerm x) (M + j) + 2 * expTerm x (M + j) := by
        have hidx : M + (j + 1) = (M + j) + 1 := Nat.add_assoc M j 1
        rw [hidx, R.finSum_succ]
        have hle := hstep (M + j) (Nat.le_add_right M j)
        have hmul := R.mul_le_mul_of_nonneg_right hle R.two_pos.1
        rw [R.div_mul_cancel (R.ne_of_gt R.two_pos), R.mul_comm _ 2] at hmul
        have h2e : 2 * expTerm x (M + j) = expTerm x (M + j) + expTerm x (M + j) := by
          have h2 : (2 : R) = 1 + 1 := by
            change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1; grind
          rw [h2, R.right_distrib, R.one_mul]
        rw [R.add_assoc, h2e]
        exact R.add_le_add_left (R.add_le_add_left hmul _) _
      exact R.le_trans hnext ih
  refine ⟨R.finSum (expTerm x) M + 2 * expTerm x M, fun n => ?_⟩
  by_cases hn : n ≤ M
  · have h1 := R.finSum_mono (expTerm_nonneg hx) hn
    have h2 : 0 ≤ 2 * expTerm x M := R.mul_nonneg R.two_pos.1 (expTerm_nonneg hx M)
    have h3 := R.add_le_add_left h2 (R.finSum (expTerm x) M)
    rw [R.add_zero] at h3
    exact R.le_trans h1 h3
  · have hge : M ≤ n := by omega
    have hsum : n = M + (n - M) := by omega
    rw [hsum]
    have h1 := htail (n - M)
    have h2 : 0 ≤ 2 * expTerm x (M + (n - M)) := R.mul_nonneg R.two_pos.1 (expTerm_nonneg hx _)
    have h3 := R.add_le_add_left h2 (R.finSum (expTerm x) (M + (n - M)))
    rw [R.add_zero] at h3
    exact R.le_trans h3 h1

private noncomputable def expPos (x : R) : R :=
  R.sSup (fun y => ∃ n : Nat, R.finSum (expTerm x) n = y)

private theorem expPos_tendsto {x : R} (hx : 0 ≤ x) :
    R.Tendsto (R.finSum (expTerm x)) (expPos x) :=
  R.tendsto_of_monotone_bounded
    (fun n => by rw [R.finSum_succ]; have := R.add_le_add_left (expTerm_nonneg hx n) (R.finSum (expTerm x) n); rw [R.add_zero] at this; exact this)
    (expSum_bounded hx)

private theorem expPos_ge_one_add {x : R} (hx : 0 ≤ x) : 1 + x ≤ expPos x := by
  have h2 : R.finSum (expTerm x) 2 = 1 + x := by
    rw [R.finSum_succ, R.finSum_succ, R.finSum_zero, R.zero_add]
    unfold expTerm R.pow natFact
    change 1 * R.inv 1 + (1 * x) * R.inv 1 = 1 + x
    have hinv1 : R.inv 1 = 1 := by
      have := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rw [R.one_mul] at this; exact this
    rw [hinv1, R.mul_one, R.one_mul, R.mul_one]
  rw [← h2]
  have hbdd : ∃ B, ∀ y, (∃ n, R.finSum (expTerm x) n = y) → y ≤ B := by
    obtain ⟨B, hB⟩ := expSum_bounded hx; exact ⟨B, fun _ ⟨n, hn⟩ => hn ▸ hB n⟩
  exact R.le_sSup hbdd ⟨2, rfl⟩

private theorem expPos_zero : expPos 0 = 1 := by
  have h1 : ∀ n, R.finSum (expTerm 0) n ≤ 1 := by
    intro n; cases n with
    | zero => unfold R.finSum; exact R.zero_lt_one.1
    | succ n =>
      induction n with
      | zero =>
        unfold R.finSum expTerm R.pow natFact
        change 0 + 1 * R.inv 1 ≤ 1
        have hinv1 : R.inv 1 = 1 := by
          have := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rw [R.one_mul] at this; exact this
        rw [R.zero_add, hinv1, R.mul_one]; exact R.le_refl 1
      | succ k ih =>
        unfold R.finSum
        have hzero : expTerm 0 (k + 1) = 0 := by
          unfold expTerm R.pow; change (R.pow 0 k * 0) * R.inv _ = 0
          rw [R.mul_zero, R.zero_mul]
        rw [hzero, R.add_zero]; exact ih
  apply R.le_antisymm
  · exact R.sSup_le ⟨0, 0, rfl⟩ fun _ ⟨n, hn⟩ => hn ▸ h1 n
  · have := expPos_ge_one_add (R.le_refl 0); rw [R.add_zero] at this; exact this

private theorem expTerm_mul_nat (x : R) (k : Nat) :
    R.ofNat (k + 1) * expTerm x (k + 1) = x * expTerm x k := by
  rw [expTerm_succ]
  change R.ofNat (k + 1) * (expTerm x k * (x * R.inv (R.ofNat (k + 1)))) = x * expTerm x k
  rw [R.mul_comm (expTerm x k), ← R.mul_assoc, R.mul_comm (R.ofNat (k + 1)),
      R.mul_assoc x, R.mul_comm (R.inv _),
      R.mul_inv_cancel (R.ne_of_gt (R.ofNat_pos (Nat.succ_pos k))), R.mul_one]

-- Binomial identity for expTerm: expTerm (x + y) n = ∑_{k=0}^n expTerm x k * expTerm y (n - k)
private theorem expTerm_add (x y : R) (n : Nat) :
    expTerm (x + y) n = R.finSum (fun k => expTerm x k * expTerm y (n - k)) (n + 1) := by
  induction n with
  | zero =>
    unfold R.finSum expTerm R.pow natFact
    change 1 * R.inv 1 = 0 + (1 * R.inv 1) * (1 * R.inv 1)
    have hinv1 : R.inv 1 = 1 := by
      have := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rw [R.one_mul] at this; exact this
    rw [hinv1, R.mul_one, R.zero_add, R.mul_one]
  | succ n ih =>
    have h1 : R.ofNat (n + 1) * expTerm (x + y) (n + 1) =
        R.ofNat (n + 1) * R.finSum (fun k => expTerm x k * expTerm y (n + 1 - k)) (n + 2) := by
      rw [expTerm_mul_nat, ih, R.right_distrib, ← R.finSum_mul_left, ← R.finSum_mul_left]
      rw [← R.finSum_mul_left]
      -- Split each term using (n+1) = k + (n + 1 - k)
      have hterm : ∀ k, k ≤ n + 1 →
          R.ofNat (n + 1) * (expTerm x k * expTerm y (n + 1 - k)) =
          (R.ofNat k * expTerm x k) * expTerm y (n + 1 - k) +
          expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k)) := by
        intro k hk
        have hadd : n + 1 = k + (n + 1 - k) := by omega
        conv => lhs; arg 1; rw [hadd, R.ofNat_add]
        rw [R.right_distrib, R.mul_assoc, R.mul_left_comm (R.ofNat (n + 1 - k))]
      have hsum_eq : ∀ m, m ≤ n + 2 →
          R.finSum (fun k => R.ofNat (n + 1) * (expTerm x k * expTerm y (n + 1 - k))) m =
          R.finSum (fun k => (R.ofNat k * expTerm x k) * expTerm y (n + 1 - k)) m +
          R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) m := by
        intro m; induction m with
        | zero => intro _; unfold R.finSum; rw [R.add_zero]
        | succ m ihm =>
          intro hm
          rw [R.finSum_succ, R.finSum_succ, R.finSum_succ, ihm (by omega), hterm m (by omega)]
          rw [R.add_assoc, ← R.add_assoc (R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) m),
              R.add_comm (R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) m),
              R.add_assoc, ← R.add_assoc]
      rw [hsum_eq (n + 2) (Nat.le_refl _)]
      -- First sum: shift by 1 (k = 0 is 0)
      have hfirst : R.finSum (fun k => (R.ofNat k * expTerm x k) * expTerm y (n + 1 - k)) (n + 2) =
          R.finSum (fun j => x * (expTerm x j * expTerm y (n - j))) (n + 1) := by
        have hshift : ∀ m, R.finSum (fun k => (R.ofNat k * expTerm x k) * expTerm y (n + 1 - k)) (m + 1) =
            R.finSum (fun j => x * (expTerm x j * expTerm y (n - j))) m := by
          intro m; induction m with
          | zero =>
            unfold R.finSum
            change 0 + (0 * expTerm x 0) * expTerm y (n + 1) = 0
            rw [R.zero_mul, R.zero_mul, R.add_zero]
          | succ m ihm =>
            unfold R.finSum
            rw [ihm, expTerm_mul_nat, R.mul_assoc]
            have hsub : n + 1 - (m + 1) = n - m := by omega
            rw [hsub]
        exact hshift (n + 1)
      -- Second sum: drop last term k = n + 1 (which is 0)
      have hsecond : R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) (n + 2) =
          R.finSum (fun j => y * (expTerm x j * expTerm y (n - j))) (n + 1) := by
        have hlast : R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) (n + 2) =
            R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) (n + 1) := by
          rw [R.finSum_succ]
          have h0 : n + 1 - (n + 1) = 0 := by omega
          rw [h0]
          change _ + expTerm x (n + 1) * (0 * expTerm y 0) = _
          rw [R.zero_mul, R.mul_zero, R.add_zero]
        rw [hlast]
        have heq_f : ∀ m, m ≤ n + 1 →
            R.finSum (fun k => expTerm x k * (R.ofNat (n + 1 - k) * expTerm y (n + 1 - k))) m =
            R.finSum (fun j => y * (expTerm x j * expTerm y (n - j))) m := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            unfold R.finSum
            rw [ihm (by omega)]
            have hsub : n + 1 - m = (n - m) + 1 := by omega
            rw [hsub, expTerm_mul_nat, R.mul_left_comm]
        exact heq_f (n + 1) (Nat.le_refl _)
      rw [hfirst, hsecond]
    have hinv := congrArg (fun t => R.inv (R.ofNat (n + 1)) * t) h1
    rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt (R.ofNat_pos (Nat.succ_pos n))), R.one_mul,
        ← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt (R.ofNat_pos (Nat.succ_pos n))), R.one_mul] at hinv
    exact hinv

-- Cauchy product sandwich for expPos (x + y) = expPos x * expPos y
private theorem expSum_mul_le {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (N : Nat) :
    R.finSum (expTerm x) N * R.finSum (expTerm y) N ≤ R.finSum (expTerm (x + y)) (2 * N) := by
  -- Every pair (i, j) with i < N, j < N has i + j < 2N, and appears in finSum (expTerm (x+y)) (2N)
  have hrow : ∀ m : Nat, m ≤ N →
      R.finSum (fun i => expTerm x i * R.finSum (expTerm y) N) m ≤
      R.finSum (fun k => R.finSum (fun i => if i < m ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) (k + 1)) (2 * N) := by
    intro m; induction m with
    | zero =>
      intro _
      rw [R.finSum_zero]
      exact R.finSum_nonneg (fun k => R.finSum_nonneg (fun i => by
        have hf : ¬(i < 0 ∧ k - i < N ∧ i ≤ k) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hf)]; exact R.le_refl 0) _) _
    | succ m ihm =>
      intro hm
      have hstep : R.finSum (fun i => expTerm x i * R.finSum (expTerm y) N) (m + 1) =
          R.finSum (fun i => expTerm x i * R.finSum (expTerm y) N) m + expTerm x m * R.finSum (expTerm y) N := rfl
      rw [hstep]
      have hdiff : ∀ k, k < 2 * N →
          R.finSum (fun i => if i < m ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) (k + 1) +
          (if m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) =
          R.finSum (fun i => if i < m + 1 ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) (k + 1) := by
        intro k hk
        -- Prove for any M ≤ k + 1
        have haux : ∀ M,
            R.finSum (fun i => if i < m ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) M +
            (if m < M ∧ m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) =
            R.finSum (fun i => if i < m + 1 ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) M := by
          intro M; induction M with
          | zero =>
            unfold R.finSum
            simp only [Nat.not_lt_zero, false_and, ↓reduceIte, R.add_zero]
          | succ M ihM =>
            unfold R.finSum
            by_cases hMm : M = m
            · subst hMm
              have h1 : ¬(M < M ∧ k - M < N ∧ M ≤ k) := by omega
              have h2 : ¬(M < M ∧ M ≤ k ∧ k - M < N) := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h h1), R.add_zero]
              rw [ite_eq_right_iff.mpr (fun h => absurd h h2), R.add_zero] at ihM
              rw [ihM]
              by_cases hcond : M ≤ k ∧ k - M < N
              · have hc1 : M < M + 1 ∧ M ≤ k ∧ k - M < N := ⟨Nat.lt_succ_self M, hcond.1, hcond.2⟩
                have hc2 : M < M + 1 ∧ k - M < N ∧ M ≤ k := ⟨Nat.lt_succ_self M, hcond.2, hcond.1⟩
                rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h),
                    ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
              · have hc1 : ¬(M < M + 1 ∧ M ≤ k ∧ k - M < N) := fun h => hcond ⟨h.2.1, h.2.2⟩
                have hc2 : ¬(M < M + 1 ∧ k - M < N ∧ M ≤ k) := fun h => hcond ⟨h.2.2, h.2.1⟩
                rw [ite_eq_right_iff.mpr (fun h => absurd h hc1),
                    ite_eq_right_iff.mpr (fun h => absurd h hc2)]
            · have heq1 : (M < m ∧ k - M < N ∧ M ≤ k) ↔ (M < m + 1 ∧ k - M < N ∧ M ≤ k) := by omega
              have heq2 : (m < M ∧ m ≤ k ∧ k - m < N) ↔ (m < M + 1 ∧ m ≤ k ∧ k - m < N) := by omega
              rw [R.add_assoc, R.add_comm (if M < m ∧ k - M < N ∧ M ≤ k then _ else 0),
                  ← R.add_assoc, show (if m < M + 1 ∧ m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) =
                    (if m < M ∧ m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) by simp only [heq2],
                  ihM, show (if M < m ∧ k - M < N ∧ M ≤ k then expTerm x M * expTerm y (k - M) else 0) =
                    (if M < m + 1 ∧ k - M < N ∧ M ≤ k then expTerm x M * expTerm y (k - M) else 0) by simp only [heq1]]
        have h := haux (k + 1)
        have heq : (m < k + 1 ∧ m ≤ k ∧ k - m < N) ↔ (m ≤ k ∧ k - m < N) := by omega
        simp only [heq] at h
        exact h
      have hsingle : expTerm x m * R.finSum (expTerm y) N =
          R.finSum (fun k => if m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) (2 * N) := by
        rw [← R.finSum_mul_left]
        -- Shift sum of j < N to k = m + j < 2N (since m < N, m + N ≤ 2N)
        have haux : ∀ L, L ≤ 2 * N →
            R.finSum (fun k => if m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) L =
            R.finSum (fun j => expTerm x m * expTerm y j) (Nat.min (L - m) N) := by
          intro L; induction L with
          | zero => intro _; unfold R.finSum; simp
          | succ L ihL =>
            intro hL
            rw [R.finSum_succ, ihL (by omega)]
            by_cases hcond : m ≤ L ∧ L - m < N
            · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
              have hmin1 : Nat.min (L - m) N = L - m := by simp [Nat.min_def]; omega
              have hmin2 : Nat.min (L + 1 - m) N = (L - m) + 1 := by
                simp only [Nat.min_def]; split <;> omega
              rw [hmin1, hmin2, R.finSum_succ]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), R.add_zero]
              have hmin : Nat.min (L + 1 - m) N = Nat.min (L - m) N := by
                simp only [Nat.min_def]; split <;> split <;> omega
              rw [hmin]
        have h := haux (2 * N) (Nat.le_refl _)
        have hmin : Nat.min (2 * N - m) N = N := by simp [Nat.min_def]; omega
        rw [hmin] at h
        exact h.symm
      rw [hsingle]
      have hsum := R.add_le_add_right (ihm (by omega))
        (R.finSum (fun k => if m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0) (2 * N))
      rw [← R.finSum_add] at hsum
      have hpoint : ∀ L, L ≤ 2 * N →
          R.finSum (fun k =>
            R.finSum (fun i => if i < m ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) (k + 1) +
            (if m ≤ k ∧ k - m < N then expTerm x m * expTerm y (k - m) else 0)) L =
          R.finSum (fun k =>
            R.finSum (fun i => if i < m + 1 ∧ k - i < N ∧ i ≤ k then expTerm x i * expTerm y (k - i) else 0) (k + 1)) L := by
        intro L; induction L with
        | zero => intro _; rfl
        | succ L ihL => intro hL; unfold R.finSum; rw [ihL (by omega), hdiff L (by omega)]
      rw [hpoint (2 * N) (Nat.le_refl _)] at hsum
      exact hsum
  have h1 := hrow N (Nat.le_refl N)
  rw [R.finSum_mul_right] at h1
  refine R.le_trans h1 ?_
  apply R.finSum_le_finSum
  intro k
  rw [expTerm_add]
  apply R.finSum_le_finSum
  intro i
  split
  · exact R.le_refl _
  · exact R.mul_nonneg (expTerm_nonneg hx i) (expTerm_nonneg hy (k - i))

private theorem expSum_le_mul {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (N : Nat) :
    R.finSum (expTerm (x + y)) N ≤ R.finSum (expTerm x) N * R.finSum (expTerm y) N := by
  have htri : ∀ M, M ≤ N →
      R.finSum (expTerm (x + y)) M =
      R.finSum (fun i => expTerm x i * R.finSum (expTerm y) (M - i)) M := by
    intro M; induction M with
    | zero => intro _; rfl
    | succ M ihM =>
      intro hM
      rw [R.finSum_succ, ihM (by omega), expTerm_add]
      have hrhs : R.finSum (fun i => expTerm x i * R.finSum (expTerm y) (M + 1 - i)) (M + 1) =
          R.finSum (fun i => expTerm x i * R.finSum (expTerm y) (M + 1 - i)) M +
          expTerm x M * expTerm y 0 := by
        rw [R.finSum_succ]
        have h1 : M + 1 - M = 1 := by omega
        rw [h1, R.finSum_succ, R.finSum_zero, R.zero_add]
      rw [hrhs]
      have hsplit : ∀ L, L ≤ M →
          R.finSum (fun i => expTerm x i * R.finSum (expTerm y) (M + 1 - i)) L =
          R.finSum (fun i => expTerm x i * R.finSum (expTerm y) (M - i)) L +
          R.finSum (fun i => expTerm x i * expTerm y (M - i)) L := by
        intro L; induction L with
        | zero => intro _; rw [R.finSum_zero, R.finSum_zero, R.finSum_zero, R.add_zero]
        | succ L ihL =>
          intro hL
          rw [R.finSum_succ, R.finSum_succ, R.finSum_succ, ihL (by omega)]
          have hsub : M + 1 - L = (M - L) + 1 := by omega
          rw [hsub, R.finSum_succ, R.left_distrib]
          rw [R.add_assoc, ← R.add_assoc (R.finSum (fun i => expTerm x i * expTerm y (M - i)) L),
              R.add_comm (R.finSum (fun i => expTerm x i * expTerm y (M - i)) L),
              R.add_assoc, ← R.add_assoc]
      rw [hsplit M (Nat.le_refl M), R.add_assoc]
      have hlast : R.finSum (fun i => expTerm x i * expTerm y (M - i)) (M + 1) =
          R.finSum (fun i => expTerm x i * expTerm y (M - i)) M + expTerm x M * expTerm y 0 := by
        rw [R.finSum_succ]
        have h0 : M - M = 0 := by omega
        rw [h0]
      rw [hlast]
  rw [htri N (Nat.le_refl N), ← R.finSum_mul_right]
  apply R.finSum_le_finSum
  intro i
  exact R.mul_le_mul_of_nonneg_left (R.finSum_mono (expTerm_nonneg hy) (Nat.sub_le N i)) (expTerm_nonneg hx i)

private theorem expPos_add {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expPos (x + y) = expPos x * expPos y := by
  have hxy : 0 ≤ x + y := by have := R.add_le_add hx hy; rw [R.zero_add] at this; exact this
  have hbx : ∃ B, ∀ z, (∃ n, R.finSum (expTerm x) n = z) → z ≤ B := by
    obtain ⟨B, hB⟩ := expSum_bounded hx; exact ⟨B, fun _ ⟨n, hn⟩ => hn ▸ hB n⟩
  have hby : ∃ B, ∀ z, (∃ n, R.finSum (expTerm y) n = z) → z ≤ B := by
    obtain ⟨B, hB⟩ := expSum_bounded hy; exact ⟨B, fun _ ⟨n, hn⟩ => hn ▸ hB n⟩
  have hbxy : ∃ B, ∀ z, (∃ n, R.finSum (expTerm (x + y)) n = z) → z ≤ B := by
    obtain ⟨B, hB⟩ := expSum_bounded hxy; exact ⟨B, fun _ ⟨n, hn⟩ => hn ▸ hB n⟩
  have hxpos : 0 ≤ expPos x := R.le_trans R.zero_lt_one.1 (by have := expPos_ge_one_add hx; have := R.add_le_add_left hx 1; rw [R.add_zero] at this; exact R.le_trans this ‹_›)
  have hypos : 0 ≤ expPos y := R.le_trans R.zero_lt_one.1 (by have := expPos_ge_one_add hy; have := R.add_le_add_left hy 1; rw [R.add_zero] at this; exact R.le_trans this ‹_›)
  apply R.le_antisymm
  · -- expPos (x + y) ≤ expPos x * expPos y
    apply R.sSup_le ⟨0, 0, rfl⟩
    rintro _ ⟨N, rfl⟩
    have h1 := expSum_le_mul hx hy N
    have h2 : R.finSum (expTerm x) N ≤ expPos x := R.le_sSup hbx ⟨N, rfl⟩
    have h3 : R.finSum (expTerm y) N ≤ expPos y := R.le_sSup hby ⟨N, rfl⟩
    have h4 := R.mul_le_mul_of_nonneg_right h2 (R.finSum_nonneg (expTerm_nonneg hy) N)
    have h5 := R.mul_le_mul_of_nonneg_left h3 hxpos
    exact R.le_trans h1 (R.le_trans h4 h5)
  · -- expPos x * expPos y ≤ expPos (x + y)
    apply R.le_of_forall_pos_le_add
    intro ε hε
    have htx := expPos_tendsto hx
    have hty := expPos_tendsto hy
    have hMpos : 0 < expPos x + expPos y + 1 := by
      have h1 := R.add_le_add hxpos hypos; rw [R.zero_add] at h1
      have h2 := R.add_lt_add_left R.zero_lt_one (expPos x + expPos y); rw [R.add_zero] at h2
      exact R.lt_of_le_of_lt h1 h2
    let δ := R.min 1 (ε / (expPos x + expPos y + 1))
    have hδpos : 0 < δ := by
      unfold δ R.min; split; exact R.zero_lt_one; exact R.div_pos hε hMpos
    have hδ1 : δ ≤ 1 := by unfold δ R.min; split; exact R.le_refl 1; exact (R.not_le_iff_lt.mp ‹_›).1
    have hδ2 : δ ≤ ε / (expPos x + expPos y + 1) := by unfold δ R.min; split; assumption; exact R.le_refl _
    obtain ⟨N1, hN1⟩ := htx δ hδpos
    obtain ⟨N2, hN2⟩ := hty δ hδpos
    let N := Nat.max N1 N2
    have hxN := (R.abs_lt_iff.mp (hN1 N (Nat.le_max_left _ _))).1
    have hyN := (R.abs_lt_iff.mp (hN2 N (Nat.le_max_right _ _))).1
    have hax : expPos x - δ ≤ R.finSum (expTerm x) N := by
      have h1 := R.sub_pos.mpr hxN
      have heq : R.finSum (expTerm x) N - expPos x - -δ = R.finSum (expTerm x) N - (expPos x - δ) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.neg_add, R.neg_neg, R.add_assoc]
      rw [heq] at h1; exact R.sub_nonneg.mp h1.1
    have hay : expPos y - δ ≤ R.finSum (expTerm y) N := by
      have h1 := R.sub_pos.mpr hyN
      have heq : R.finSum (expTerm y) N - expPos y - -δ = R.finSum (expTerm y) N - (expPos y - δ) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.neg_add, R.neg_neg, R.add_assoc]
      rw [heq] at h1; exact R.sub_nonneg.mp h1.1
    have hxN_le : R.finSum (expTerm x) N ≤ expPos x := R.le_sSup hbx ⟨N, rfl⟩
    have hyN_le : R.finSum (expTerm y) N ≤ expPos y := R.le_sSup hby ⟨N, rfl⟩
    have hmul_le : expPos x * expPos y ≤ R.finSum (expTerm x) N * R.finSum (expTerm y) N + ε := by
      have hdiff : expPos x * expPos y - R.finSum (expTerm x) N * R.finSum (expTerm y) N =
          (expPos x - R.finSum (expTerm x) N) * expPos y +
          R.finSum (expTerm x) N * (expPos y - R.finSum (expTerm y) N) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.right_distrib, R.left_distrib, R.neg_mul, R.mul_neg]
        rw [R.add_assoc (expPos x * expPos y), ← R.add_assoc (-(R.finSum (expTerm x) N * expPos y)),
            R.neg_add_cancel, R.zero_add]
      have hdx : expPos x - R.finSum (expTerm x) N ≤ δ := by
        have h1 := R.sub_nonneg.mpr hax
        have heq : R.finSum (expTerm x) N - (expPos x - δ) = δ - (expPos x - R.finSum (expTerm x) N) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
              R.neg_add, R.neg_add, R.neg_neg, R.neg_neg,
              R.add_comm (-expPos x) δ, ← R.add_assoc, R.add_comm (R.finSum (expTerm x) N) δ,
              R.add_assoc, R.add_comm (R.finSum (expTerm x) N)]
        rw [heq] at h1; exact R.sub_nonneg.mp h1
      have hdy : expPos y - R.finSum (expTerm y) N ≤ δ := by
        have h1 := R.sub_nonneg.mpr hay
        have heq : R.finSum (expTerm y) N - (expPos y - δ) = δ - (expPos y - R.finSum (expTerm y) N) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
              R.neg_add, R.neg_add, R.neg_neg, R.neg_neg,
              R.add_comm (-expPos y) δ, ← R.add_assoc, R.add_comm (R.finSum (expTerm y) N) δ,
              R.add_assoc, R.add_comm (R.finSum (expTerm y) N)]
        rw [heq] at h1; exact R.sub_nonneg.mp h1
      have hterm1 : (expPos x - R.finSum (expTerm x) N) * expPos y ≤ δ * expPos y :=
        R.mul_le_mul_of_nonneg_right hdx hypos
      have hterm2 : R.finSum (expTerm x) N * (expPos y - R.finSum (expTerm y) N) ≤ expPos x * δ :=
        R.le_trans (R.mul_le_mul_of_nonneg_left hdy (R.finSum_nonneg (expTerm_nonneg hx) N))
          (R.mul_le_mul_of_nonneg_right hxN_le hδpos.1)
      have hsum_le : expPos x * expPos y - R.finSum (expTerm x) N * R.finSum (expTerm y) N ≤
          δ * (expPos x + expPos y + 1) := by
        rw [hdiff]
        have h1 := R.add_le_add hterm1 hterm2
        rw [R.mul_comm (expPos x) δ, ← R.left_distrib, R.add_comm (expPos y)] at h1
        have h2 : δ * (expPos x + expPos y) ≤ δ * (expPos x + expPos y + 1) :=
          R.mul_le_mul_of_nonneg_left (by have := R.add_le_add_left R.zero_lt_one.1 (expPos x + expPos y); rw [R.add_zero] at this; exact this) hδpos.1
        exact R.le_trans h1 h2
      have hδM : δ * (expPos x + expPos y + 1) ≤ ε := by
        have h1 := R.mul_le_mul_of_nonneg_right hδ2 hMpos.1
        rw [R.div_mul_cancel (R.ne_of_gt hMpos)] at h1; exact h1
      have hfinal := R.add_le_add_left (R.le_trans hsum_le hδM) (R.finSum (expTerm x) N * R.finSum (expTerm y) N)
      rw [R.sub_eq_add_neg, R.add_comm (expPos x * expPos y), ← R.add_assoc,
          R.add_neg_cancel, R.zero_add] at hfinal
      exact hfinal
    have hprod : R.finSum (expTerm x) N * R.finSum (expTerm y) N ≤ expPos (x + y) :=
      R.le_trans (expSum_mul_le hx hy N) (R.le_sSup hbxy ⟨2 * N, rfl⟩)
    exact R.le_trans hmul_le (R.add_le_add_right hprod ε)

-- Telescoping bound: for 0 ≤ t < 1, (1 - t) * expPos t ≤ 1
private theorem expPos_mul_one_sub_le_one {t : R} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * expPos t ≤ 1 := by
  have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1.1
  have hfin : ∀ n : Nat, (1 - t) * R.finSum (expTerm t) n ≤ 1 := by
    intro n; cases n with
    | zero => unfold R.finSum; rw [R.mul_zero]; exact R.zero_lt_one.1
    | succ n =>
      -- Prove (1 - t) * finSum (n+1) + t * expTerm t n ≤ 1 by induction on n!
      have hind : ∀ k : Nat, (1 - t) * R.finSum (expTerm t) (k + 1) + t * expTerm t k ≤ 1 := by
        intro k; induction k with
        | zero =>
          unfold R.finSum expTerm R.pow natFact
          have hinv1 : R.inv 1 = 1 := by
            have := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rw [R.one_mul] at this; exact this
          change (1 - t) * (0 + 1 * R.inv 1) + t * (1 * R.inv 1) ≤ 1
          rw [R.zero_add, hinv1, R.mul_one, R.mul_one, R.mul_one, R.sub_eq_add_neg, R.add_assoc,
              R.neg_add_cancel, R.add_zero]
          exact R.le_refl 1
        | succ k ih =>
          have hstep : (1 - t) * R.finSum (expTerm t) (k + 2) + t * expTerm t (k + 1) =
              (1 - t) * R.finSum (expTerm t) (k + 1) + expTerm t (k + 1) := by
            unfold R.finSum
            rw [R.left_distrib, R.add_assoc]
            congr 1
            rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul,
                R.add_assoc, R.neg_add_cancel, R.add_zero]
          rw [hstep]
          have hle : expTerm t (k + 1) ≤ t * expTerm t k := by
            rw [expTerm_succ]
            have hk1 : (1 : R) ≤ R.ofNat (k + 1) := by
              change R.ofRat 1 ≤ R.ofRat ((k + 1 : Nat) : Rat)
              rw [R.ofRat_le]; exact Rat.natCast_le_natCast.mpr (Nat.succ_pos k)
            have hinv_le : R.inv (R.ofNat (k + 1)) ≤ 1 := by
              have hpos := R.ofNat_pos (Nat.succ_pos k)
              have h1 := R.mul_le_mul_of_nonneg_left hk1 (R.inv_pos hpos).1
              rw [R.mul_one, R.inv_mul_cancel (R.ne_of_gt hpos)] at h1; exact h1
            have hdiv_le : t / R.ofNat (k + 1) ≤ t := by
              change t * R.inv (R.ofNat (k + 1)) ≤ t
              have := R.mul_le_mul_of_nonneg_left hinv_le ht0; rw [R.mul_one] at this; exact this
            rw [R.mul_comm t]
            exact R.mul_le_mul_of_nonneg_left hdiv_le (expTerm_nonneg ht0 k)
          exact R.le_trans (R.add_le_add_left hle _) ih
      have h1 := hind n
      have hnn : 0 ≤ t * expTerm t n := R.mul_nonneg ht0 (expTerm_nonneg ht0 n)
      have h2 := R.add_le_add_left hnn ((1 - t) * R.finSum (expTerm t) (n + 1))
      rw [R.add_zero] at h2
      exact R.le_trans h2 h1
  -- Since (1 - t) > 0, finSum n ≤ 1 / (1 - t) for all n, so expPos t ≤ 1 / (1 - t)
  have h1t_pos : 0 < 1 - t := R.sub_pos.mpr ht1
  have hsup : expPos t ≤ R.inv (1 - t) := by
    apply R.sSup_le ⟨0, 0, rfl⟩
    rintro _ ⟨n, rfl⟩
    have h1 := R.mul_le_mul_of_nonneg_left (hfin n) (R.inv_pos h1t_pos).1
    rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt h1t_pos), R.one_mul, R.mul_one] at h1
    exact h1
  have h2 := R.mul_le_mul_of_nonneg_left hsup h1t
  rw [R.mul_inv_cancel (R.ne_of_gt h1t_pos)] at h2
  exact h2

-- Full exponential on R
noncomputable def R.exp (x : R) : R :=
  if 0 ≤ x then expPos x else R.inv (expPos (-x))

theorem R.exp_zero : R.exp 0 = 1 := by
  unfold R.exp; simp only [R.le_refl, ↓reduceIte]; exact expPos_zero

theorem R.exp_pos (x : R) : 0 < R.exp x := by
  unfold R.exp; split
  · rename_i hx
    have h1 := expPos_ge_one_add hx
    have h2 : (0 : R) < 1 + x := R.lt_of_lt_of_le R.zero_lt_one (by have := R.add_le_add_left hx 1; rw [R.add_zero] at this; exact this)
    exact R.lt_of_lt_of_le h2 h1
  · rename_i hx
    have hnx : 0 ≤ -x := by have := R.neg_le_neg (R.not_le_iff_lt.mp hx).1; rw [R.neg_zero] at this; exact this
    have h1 := expPos_ge_one_add hnx
    have h2 : (0 : R) < 1 + (-x) := R.lt_of_lt_of_le R.zero_lt_one (by have := R.add_le_add_left hnx 1; rw [R.add_zero] at this; exact this)
    exact R.inv_pos (R.lt_of_lt_of_le h2 h1)

theorem R.exp_neg (x : R) : R.exp (-x) = R.inv (R.exp x) := by
  by_cases hx : 0 ≤ x
  · by_cases h0 : x = 0
    · subst h0; rw [R.neg_zero, R.exp_zero]
      have := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rw [R.one_mul] at this; exact this.symm
    · have hpos : 0 < x := ⟨hx, fun h => h0 h.symm⟩
      have hnx : ¬(0 ≤ -x) := by
        intro h; have := R.neg_le_neg h; rw [R.neg_neg, R.neg_zero] at this
        exact (R.lt_iff_le_not_le.mp hpos).2 this
      unfold R.exp
      simp only [hx, hnx, ↓reduceIte, R.neg_neg]
  · have hnx : 0 ≤ -x := by have := R.neg_le_neg (R.not_le_iff_lt.mp hx).1; rw [R.neg_zero] at this; exact this
    unfold R.exp
    simp only [hx, hnx, ↓reduceIte]
    have hpos : 0 < expPos (-x) := by
      have h1 := expPos_ge_one_add hnx
      have h2 : (0 : R) < 1 + (-x) := R.lt_of_lt_of_le R.zero_lt_one (by have := R.add_le_add_left hnx 1; rw [R.add_zero] at this; exact this)
      exact R.lt_of_lt_of_le h2 h1
    have h1 : expPos (-x) * R.inv (expPos (-x)) = 1 := R.mul_inv_cancel (R.ne_of_gt hpos)
    have h2 := congrArg (fun t => t * R.inv (R.inv (expPos (-x)))) h1
    rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt (R.inv_pos hpos)), R.mul_one, R.one_mul] at h2
    exact h2

theorem R.exp_add (x y : R) : R.exp (x + y) = R.exp x * R.exp y := by
  have hmul_inv : ∀ a b : R, a ≠ 0 → b ≠ 0 → R.inv (a * b) = R.inv a * R.inv b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := by
      intro h0; have := congrArg (fun t => t * R.inv b) h0
      rw [R.mul_assoc, R.mul_inv_cancel hb, R.mul_one, R.zero_mul] at this; exact ha this
    have h1 : (a * b) * (R.inv a * R.inv b) = 1 := by
      rw [R.mul_assoc, ← R.mul_assoc b, R.mul_comm b (R.inv a), R.mul_assoc (R.inv a),
          R.mul_inv_cancel hb, R.mul_one, R.mul_inv_cancel ha]
    have h2 := congrArg (fun t => R.inv (a * b) * t) h1
    rw [← R.mul_assoc, R.inv_mul_cancel hab, R.one_mul, R.mul_one] at h2
    exact h2.symm
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x + y := by have := R.add_le_add hx hy; rw [R.zero_add] at this; exact this
    unfold R.exp; simp only [hx, hy, hxy, ↓reduceIte]; exact expPos_add hx hy
  · have hny : 0 ≤ -y := by have := R.neg_le_neg (R.not_le_iff_lt.mp hy).1; rw [R.neg_zero] at this; exact this
    by_cases hxy : 0 ≤ x + y
    · -- x = (x + y) + (-y), both ≥ 0
      have heq : (x + y) + (-y) = x := by rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
      have h1 : expPos x = expPos (x + y) * expPos (-y) := by
        have h := expPos_add hxy hny; rw [heq] at h; exact h
      unfold R.exp; simp only [hx, hy, hxy, ↓reduceIte]
      have h2 := congrArg (fun t => t * R.inv (expPos (-y))) h1
      have hne : expPos (-y) ≠ 0 := R.ne_of_gt (by
        have := R.exp_pos (-y); unfold R.exp at this; simp only [hny, ↓reduceIte] at this; exact this)
      rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one] at h2
      exact h2.symm
    · -- -y = x + (-(x + y)), both ≥ 0
      have hnxy : 0 ≤ -(x + y) := by have := R.neg_le_neg (R.not_le_iff_lt.mp hxy).1; rw [R.neg_zero] at this; exact this
      have heq : -y = x + -(x + y) := by
        rw [R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have h1 : expPos (-y) = expPos x * expPos (-(x + y)) := by
        rw [heq]; exact expPos_add hx hnxy
      unfold R.exp; simp only [hx, hy, hxy, ↓reduceIte]
      have hne1 : expPos x ≠ 0 := R.ne_of_gt (by
        have := R.exp_pos x; unfold R.exp at this; simp only [hx, ↓reduceIte] at this; exact this)
      have hne2 : expPos (-(x + y)) ≠ 0 := R.ne_of_gt (by
        have := R.exp_pos (-(x + y)); unfold R.exp at this; simp only [hnxy, ↓reduceIte] at this; exact this)
      rw [h1, hmul_inv _ _ hne1 hne2, ← R.mul_assoc, R.mul_inv_cancel hne1, R.one_mul]
  · -- x < 0, y ≥ 0: symmetric!
    have hnx : 0 ≤ -x := by have := R.neg_le_neg (R.not_le_iff_lt.mp hx).1; rw [R.neg_zero] at this; exact this
    by_cases hxy : 0 ≤ x + y
    · have heq : (x + y) + (-x) = y := by
        rw [R.add_comm x y, R.add_assoc, R.add_neg_cancel, R.add_zero]
      have h1 : expPos y = expPos (x + y) * expPos (-x) := by
        have h := expPos_add hxy hnx; rw [heq] at h; exact h
      unfold R.exp; simp only [hx, hy, hxy, ↓reduceIte]
      have h2 := congrArg (fun t => R.inv (expPos (-x)) * t) h1
      have hne : expPos (-x) ≠ 0 := R.ne_of_gt (by
        have := R.exp_pos (-x); unfold R.exp at this; simp only [hnx, ↓reduceIte] at this; exact this)
      rw [R.mul_comm (expPos (x + y)), ← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul] at h2
      exact h2.symm
    · have hnxy : 0 ≤ -(x + y) := by have := R.neg_le_neg (R.not_le_iff_lt.mp hxy).1; rw [R.neg_zero] at this; exact this
      have heq : -x = y + -(x + y) := by
        rw [R.neg_add, R.add_comm (-x) (-y), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have h1 : expPos (-x) = expPos y * expPos (-(x + y)) := by
        rw [heq]; exact expPos_add hy hnxy
      unfold R.exp; simp only [hx, hy, hxy, ↓reduceIte]
      have hne1 : expPos y ≠ 0 := R.ne_of_gt (by
        have := R.exp_pos y; unfold R.exp at this; simp only [hy, ↓reduceIte] at this; exact this)
      have hne2 : expPos (-(x + y)) ≠ 0 := R.ne_of_gt (by
        have := R.exp_pos (-(x + y)); unfold R.exp at this; simp only [hnxy, ↓reduceIte] at this; exact this)
      rw [h1, hmul_inv _ _ hne1 hne2, R.mul_comm (R.inv (expPos y)), R.mul_assoc,
          R.inv_mul_cancel hne1, R.mul_one]
  · -- x < 0, y < 0
    have hnx : 0 ≤ -x := by have := R.neg_le_neg (R.not_le_iff_lt.mp hx).1; rw [R.neg_zero] at this; exact this
    have hny : 0 ≤ -y := by have := R.neg_le_neg (R.not_le_iff_lt.mp hy).1; rw [R.neg_zero] at this; exact this
    have hxy : ¬(0 ≤ x + y) := by
      intro h
      have hlt := R.add_lt_add (R.not_le_iff_lt.mp hx) (R.not_le_iff_lt.mp hy)
      rw [R.add_zero] at hlt
      exact (R.lt_iff_le_not_le.mp hlt).2 h
    unfold R.exp; simp only [hx, hy, hxy, ↓reduceIte]
    rw [R.neg_add, expPos_add hnx hny]
    have hne1 : expPos (-x) ≠ 0 := R.ne_of_gt (by
      have := R.exp_pos (-x); unfold R.exp at this; simp only [hnx, ↓reduceIte] at this; exact this)
    have hne2 : expPos (-y) ≠ 0 := R.ne_of_gt (by
      have := R.exp_pos (-y); unfold R.exp at this; simp only [hny, ↓reduceIte] at this; exact this)
    exact hmul_inv _ _ hne1 hne2

theorem R.add_one_le_exp (x : R) : 1 + x ≤ R.exp x := by
  by_cases hx : 0 ≤ x
  · unfold R.exp; simp only [hx, ↓reduceIte]; exact expPos_ge_one_add hx
  · by_cases h1 : x ≤ -1
    · have hle0 : 1 + x ≤ 0 := by
        have := R.add_le_add_left h1 1; rw [R.add_neg_cancel] at this; exact this
      exact R.le_trans hle0 (R.exp_pos x).1
    · have hlt : -1 < x := R.not_le_iff_lt.mp h1
      have hnx0 : 0 ≤ -x := by have := R.neg_le_neg (R.not_le_iff_lt.mp hx).1; rw [R.neg_zero] at this; exact this
      have hnx1 : -x < 1 := by
        have h := R.sub_pos.mpr hlt
        rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.neg_neg x, ← R.sub_eq_add_neg] at h
        exact R.sub_pos.mp h
      have hbound := expPos_mul_one_sub_le_one hnx0 hnx1
      have h1x : 1 - (-x) = 1 + x := by rw [R.sub_eq_add_neg, R.neg_neg]
      rw [h1x] at hbound
      unfold R.exp; simp only [hx, ↓reduceIte]
      have hepos : 0 < expPos (-x) := by
        have := R.exp_pos (-x); unfold R.exp at this; simp only [hnx0, ↓reduceIte] at this; exact this
      have hmul := R.mul_le_mul_of_nonneg_right hbound (R.inv_pos hepos).1
      rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hepos), R.mul_one, R.one_mul] at hmul
      exact hmul

theorem R.exp_strictMono {x y : R} (h : x < y) : R.exp x < R.exp y := by
  have hd : 0 < y - x := R.sub_pos.mpr h
  have h1 : 1 < R.exp (y - x) := by
    have hle := R.add_one_le_exp (y - x)
    have hlt := R.add_lt_add_left hd 1; rw [R.add_zero] at hlt
    exact R.lt_of_lt_of_le hlt hle
  have heq : R.exp y = R.exp x * R.exp (y - x) := by
    rw [← R.exp_add, R.sub_eq_add_neg, R.add_comm y (-x), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [heq]
  have hpos := R.mul_pos (R.exp_pos x) (R.sub_pos.mpr h1)
  rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, R.mul_one, ← R.sub_eq_add_neg] at hpos
  exact R.sub_pos.mp hpos

theorem R.exp_mono {x y : R} (h : x ≤ y) : R.exp x ≤ R.exp y := by
  by_cases heq : x = y
  · rw [heq]; exact R.le_refl _
  · exact (R.exp_strictMono ⟨h, heq⟩).1

-- Logarithm on R
noncomputable def R.log (y : R) : R :=
  if 0 < y then R.sSup (fun x => R.exp x ≤ y) else 0

theorem R.exp_log {y : R} (hy : 0 < y) : R.exp (R.log y) = y := by
  unfold R.log; simp only [hy, ↓reduceIte]
  let S : R → Prop := fun x => R.exp x ≤ y
  have hne : ∃ x, S x := by
    refine ⟨-(R.inv y), ?_⟩
    change R.exp (-(R.inv y)) ≤ y
    rw [R.exp_neg]
    have h1 : R.inv y ≤ R.exp (R.inv y) := by
      have h2 := R.add_one_le_exp (R.inv y)
      have h3 := R.add_le_add_right R.zero_lt_one.1 (R.inv y); rw [R.zero_add] at h3
      exact R.le_trans h3 h2
    have hmul := R.mul_le_mul_of_nonneg_left h1 (R.mul_pos hy (R.inv_pos (R.exp_pos (R.inv y)))).1
    have lhs : (y * R.inv (R.exp (R.inv y))) * R.inv y = R.inv (R.exp (R.inv y)) := by
      rw [R.mul_comm y, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hy), R.mul_one]
    have rhs : (y * R.inv (R.exp (R.inv y))) * R.exp (R.inv y) = y := by
      rw [R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt (R.exp_pos _)), R.mul_one]
    rw [lhs, rhs] at hmul; exact hmul
  have hbdd : ∃ B, ∀ x, S x → x ≤ B := by
    refine ⟨y, fun x hx => ?_⟩
    have h1 := R.add_one_le_exp x
    have h2 := R.add_le_add_right R.zero_lt_one.1 x; rw [R.zero_add] at h2
    exact R.le_trans h2 (R.le_trans h1 hx)
  let L := R.sSup S
  -- Helper: for 0 < δ < 1, exp δ ≤ 1 / (1 - δ)
  have hexp_upper : ∀ δ : R, 0 < δ → δ < 1 → R.exp δ ≤ R.inv (1 - δ) := by
    intro δ hδ0 hδ1
    have h1 := expPos_mul_one_sub_le_one hδ0.1 hδ1
    have hnn : 0 ≤ δ := hδ0.1
    unfold R.exp; rw [ite_eq_left_iff.mpr (fun h => absurd hnn h)]
    have h1d : 0 < 1 - δ := R.sub_pos.mpr hδ1
    have h2 := R.mul_le_mul_of_nonneg_left h1 (R.inv_pos h1d).1
    rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt h1d), R.one_mul, R.mul_one] at h2
    exact h2
  apply R.le_antisymm
  · -- exp L ≤ y
    apply Classical.byContradiction; intro hnot
    have hlt : y < R.exp L := R.not_le_iff_lt.mp hnot
    let r := y / R.exp L
    have hr_pos : 0 < r := R.div_pos hy (R.exp_pos L)
    have hr_lt1 : r < 1 := by
      have h1 := R.mul_pos (R.sub_pos.mpr hlt) (R.inv_pos (R.exp_pos L))
      rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul,
          R.mul_inv_cancel (R.ne_of_gt (R.exp_pos L)), ← R.sub_eq_add_neg] at h1
      exact R.sub_pos.mp h1
    let δ := (1 - r) / 2
    have hδ0 : 0 < δ := R.half_pos (R.sub_pos.mpr hr_lt1)
    have hδ1 : δ < 1 := by
      have h1 : 1 - r < 1 := by
        have h := R.add_lt_add_left hr_pos (1 - r)
        rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h
        exact h
      have h2 : δ < 1 - r := by
        have h := R.add_lt_add_left hδ0 δ; rw [R.add_zero, R.half_add_half] at h; exact h
      exact R.lt_trans h2 h1
    -- Show L - δ is an upper bound of S
    have hub : ∀ x, S x → x ≤ L - δ := by
      intro x hx
      apply Classical.byContradiction; intro hnot2
      have hgt : L - δ < x := R.not_le_iff_lt.mp hnot2
      have hexp_lt : R.exp (L - δ) < R.exp x := R.exp_strictMono hgt
      -- R.exp (L - δ) = R.exp L * R.inv (R.exp δ) ≥ R.exp L * (1 - δ) > R.exp L * r = y
      have hinv_ge : 1 - δ ≤ R.inv (R.exp δ) := by
        have h1 := hexp_upper δ hδ0 hδ1
        have h1d : 0 < 1 - δ := R.sub_pos.mpr hδ1
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.mul_pos h1d (R.inv_pos (R.exp_pos δ))).1
        have lhs : ((1 - δ) * R.inv (R.exp δ)) * R.exp δ = 1 - δ := by
          rw [R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt (R.exp_pos δ)), R.mul_one]
        have rhs : ((1 - δ) * R.inv (R.exp δ)) * R.inv (1 - δ) = R.inv (R.exp δ) := by
          rw [R.mul_comm (1 - δ), R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt h1d), R.mul_one]
        rw [lhs, rhs] at h2; exact h2
      have hr_lt : r < 1 - δ := by
        have h1 : r + δ + δ = 1 := by
          rw [R.add_assoc, R.half_add_half, R.sub_eq_add_neg, R.add_comm 1 (-r),
              ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have h2 : 1 - δ = r + δ := by
          have := congrArg (fun t => t - δ) h1
          rw [R.sub_eq_add_neg (r + δ + δ), R.add_assoc, R.add_neg_cancel, R.add_zero] at this
          exact this.symm
        rw [h2]; have := R.add_lt_add_left hδ0 r; rw [R.add_zero] at this; exact this
      have hy_lt : y < R.exp (L - δ) := by
        rw [R.sub_eq_add_neg, R.exp_add, R.exp_neg]
        have h1 : y = R.exp L * r := by
          have := @R.div_mul_cancel y (R.exp L) (R.ne_of_gt (R.exp_pos L))
          rw [R.mul_comm] at this; exact this.symm
        have h2 : R.exp L * r < R.exp L * (1 - δ) := by
          have hp := R.mul_pos (R.exp_pos L) (R.sub_pos.mpr hr_lt)
          rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, ← R.sub_eq_add_neg] at hp
          exact R.sub_pos.mp hp
        have h3 : R.exp L * (1 - δ) ≤ R.exp L * R.inv (R.exp δ) :=
          R.mul_le_mul_of_nonneg_left hinv_ge (R.exp_pos L).1
        rw [h1]; exact R.lt_of_lt_of_le h2 h3
      exact (R.lt_iff_le_not_le.mp (R.lt_trans hy_lt hexp_lt)).2 hx
    have hle : L ≤ L - δ := R.sSup_le hne hub
    have hlt2 : L - δ < L := by
      have h := R.add_lt_add_left hδ0 (L - δ)
      rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h; exact h
    exact (R.lt_iff_le_not_le.mp hlt2).2 hle
  · -- y ≤ exp L
    apply Classical.byContradiction; intro hnot
    have hlt : R.exp L < y := R.not_le_iff_lt.mp hnot
    let r := R.exp L / y
    have hr_lt1 : r < 1 := by
      have h1 := R.mul_pos (R.sub_pos.mpr hlt) (R.inv_pos hy)
      rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul,
          R.mul_inv_cancel (R.ne_of_gt hy), ← R.sub_eq_add_neg] at h1
      exact R.sub_pos.mp h1
    let δ := (1 - r) / 2
    have hδ0 : 0 < δ := R.half_pos (R.sub_pos.mpr hr_lt1)
    have hδ1 : δ < 1 := by
      have hr_pos : 0 < r := R.div_pos (R.exp_pos L) hy
      have h1 : 1 - r < 1 := by
        have h := R.add_lt_add_left hr_pos (1 - r)
        rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h; exact h
      have h2 : δ < 1 - r := by
        have h := R.add_lt_add_left hδ0 δ; rw [R.add_zero, R.half_add_half] at h; exact h
      exact R.lt_trans h2 h1
    -- R.exp (L + δ) = R.exp L * R.exp δ ≤ R.exp L / (1 - δ) ≤ R.exp L / r = y!
    have h1d_ge : r ≤ 1 - δ := by
      have h1 : r + δ + δ = 1 := by
        rw [R.add_assoc, R.half_add_half, R.sub_eq_add_neg, R.add_comm 1 (-r),
            ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have h2 : 1 - δ = r + δ := by
        have := congrArg (fun t => t - δ) h1
        rw [R.sub_eq_add_neg (r + δ + δ), R.add_assoc, R.add_neg_cancel, R.add_zero] at this
        exact this.symm
      rw [h2]; have := R.add_le_add_left hδ0.1 r; rw [R.add_zero] at this; exact this
    have hmem : S (L + δ) := by
      change R.exp (L + δ) ≤ y
      rw [R.exp_add]
      have h1 := hexp_upper δ hδ0 hδ1
      have h2 : R.inv (1 - δ) ≤ R.inv r := by
        have h1d : 0 < 1 - δ := R.sub_pos.mpr hδ1
        have hrp : 0 < r := R.div_pos (R.exp_pos L) hy
        have ha := R.mul_le_mul_of_nonneg_left h1d_ge (R.mul_pos (R.inv_pos hrp) (R.inv_pos h1d)).1
        have lhs : (R.inv r * R.inv (1 - δ)) * r = R.inv (1 - δ) := by
          rw [R.mul_comm (R.inv r), R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hrp), R.mul_one]
        have rhs : (R.inv r * R.inv (1 - δ)) * (1 - δ) = R.inv r := by
          rw [R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt h1d), R.mul_one]
        rw [lhs, rhs] at ha; exact ha
      have h3 := R.mul_le_mul_of_nonneg_left (R.le_trans h1 h2) (R.exp_pos L).1
      have hrhs : R.exp L * R.inv r = y := by
        have hre : r * y = R.exp L := R.div_mul_cancel (R.ne_of_gt hy)
        have hrne : r ≠ 0 := R.ne_of_gt (R.div_pos (R.exp_pos L) hy)
        rw [← hre, R.mul_comm r y, R.mul_assoc, R.mul_inv_cancel hrne, R.mul_one]
      rw [hrhs] at h3; exact h3
    have hle : L + δ ≤ L := R.le_sSup hbdd hmem
    have hlt2 : L < L + δ := by have h := R.add_lt_add_left hδ0 L; rw [R.add_zero] at h; exact h
    exact (R.lt_iff_le_not_le.mp hlt2).2 hle

theorem R.exp_inj {x y : R} (h : R.exp x = R.exp y) : x = y := by
  rcases R.le_total x y with hxy | hyx
  · by_cases heq : x = y
    · exact heq
    · exact absurd h (R.ne_of_lt (R.exp_strictMono ⟨hxy, heq⟩))
  · by_cases heq : y = x
    · exact heq.symm
    · exact absurd h.symm (R.ne_of_lt (R.exp_strictMono ⟨hyx, heq⟩))

theorem R.log_exp (x : R) : R.log (R.exp x) = x :=
  R.exp_inj (R.exp_log (R.exp_pos x))

theorem R.log_mul {a b : R} (ha : 0 < a) (hb : 0 < b) : R.log (a * b) = R.log a + R.log b := by
  apply R.exp_inj
  rw [R.exp_log (R.mul_pos ha hb), R.exp_add, R.exp_log ha, R.exp_log hb]

theorem R.log_le_sub_one {y : R} (hy : 0 < y) : R.log y ≤ y - 1 := by
  have h1 := R.add_one_le_exp (R.log y)
  rw [R.exp_log hy] at h1
  have h2 := R.add_le_add_right h1 (-1)
  rw [R.add_comm 1 (R.log y), R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
  exact h2

-- Real power rpow x q = x^q for x ≥ 0, q ∈ R
noncomputable def R.rpow (x q : R) : R :=
  if x ≤ 0 then 0 else R.exp (q * R.log x)

theorem R.rpow_nonneg (x q : R) : 0 ≤ R.rpow x q := by
  unfold R.rpow; split; exact R.le_refl 0; exact (R.exp_pos _).1

theorem R.rpow_pos {x : R} (hx : 0 < x) (q : R) : 0 < R.rpow x q := by
  unfold R.rpow
  have hnot : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hx).2
  simp only [hnot, ↓reduceIte]; exact R.exp_pos _

theorem R.rpow_zero_left (q : R) : R.rpow 0 q = 0 := by
  unfold R.rpow; simp only [R.le_refl, ↓reduceIte]

theorem R.rpow_one_right {x : R} (hx : 0 ≤ x) : R.rpow x 1 = x := by
  by_cases h0 : x = 0
  · subst h0; exact R.rpow_zero_left 1
  · have hpos : 0 < x := ⟨hx, fun h => h0 h.symm⟩
    have hnot : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hpos).2
    unfold R.rpow; simp only [hnot, ↓reduceIte, R.one_mul, R.exp_log hpos]

theorem R.rpow_one_left (q : R) : R.rpow 1 q = 1 := by
  have hnot : ¬((1 : R) ≤ 0) := (R.lt_iff_le_not_le.mp R.zero_lt_one).2
  unfold R.rpow; simp only [hnot, ↓reduceIte]
  have hlog1 : R.log 1 = 0 := by apply R.exp_inj; rw [R.exp_log R.zero_lt_one, R.exp_zero]
  rw [hlog1, R.mul_zero, R.exp_zero]

theorem R.rpow_mul_left {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : R) :
    R.rpow (a * b) q = R.rpow a q * R.rpow b q := by
  by_cases ha0 : a = 0
  · subst ha0; rw [R.zero_mul, R.rpow_zero_left, R.zero_mul]
  · by_cases hb0 : b = 0
    · subst hb0; rw [R.mul_zero, R.rpow_zero_left, R.mul_zero]
    · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
      have hbp : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
      have habp : 0 < a * b := R.mul_pos hap hbp
      unfold R.rpow
      simp only [(R.lt_iff_le_not_le.mp hap).2, (R.lt_iff_le_not_le.mp hbp).2,
                 (R.lt_iff_le_not_le.mp habp).2, ↓reduceIte]
      rw [R.log_mul hap hbp, R.left_distrib, R.exp_add]

theorem R.rpow_rpow {x : R} (hx : 0 ≤ x) (p q : R) :
    R.rpow (R.rpow x p) q = R.rpow x (p * q) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [R.rpow_zero_left, R.rpow_zero_left, R.rpow_zero_left]
  · have hxp : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hnot1 : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hxp).2
    have hnot2 : ¬(R.exp (p * R.log x) ≤ 0) := (R.lt_iff_le_not_le.mp (R.exp_pos _)).2
    unfold R.rpow
    simp only [hnot1, hnot2, ↓reduceIte]
    rw [R.log_exp, R.mul_comm q (p * R.log x), R.mul_assoc, R.mul_comm (R.log x) q, ← R.mul_assoc]

theorem R.rpow_add_right {x : R} (hx : 0 < x) (p q : R) :
    R.rpow x (p + q) = R.rpow x p * R.rpow x q := by
  unfold R.rpow
  simp only [(R.lt_iff_le_not_le.mp hx).2, ↓reduceIte]
  rw [R.right_distrib, R.exp_add]

theorem R.rpow_mono_left {a b q : R} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) :
    R.rpow a q ≤ R.rpow b q := by
  by_cases ha0 : a = 0
  · subst ha0; rw [R.rpow_zero_left]; exact R.rpow_nonneg b q
  · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
    have hbp : 0 < b := R.lt_of_lt_of_le hap hab
    unfold R.rpow
    simp only [(R.lt_iff_le_not_le.mp hap).2, (R.lt_iff_le_not_le.mp hbp).2, ↓reduceIte]
    apply R.exp_mono
    apply R.mul_le_mul_of_nonneg_left _ hq
    -- log a ≤ log b
    rcases R.le_total (R.log a) (R.log b) with h | h
    · exact h
    · by_cases heq : R.log b = R.log a
      · rw [heq]; exact R.le_refl _
      · have hlt := R.exp_strictMono ⟨h, heq⟩
        rw [R.exp_log hbp, R.exp_log hap] at hlt
        exact absurd hab (R.lt_iff_le_not_le.mp hlt).2

-- Young's inequality: for 1 < q, 1/q + 1/q* = 1, a ≥ 0, b ≥ 0:
-- a * b ≤ a^q / q + b^{q*} / q*
theorem R.young_ineq {q : R} (hq : 1 < q) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let qstar := q / (q - 1)
    a * b ≤ R.rpow a q / q + R.rpow b qstar / qstar := by
  intro qstar
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqm1 : 0 < q - 1 := R.sub_pos.mpr hq
  have hqs0 : 0 < qstar := R.div_pos hq0 hqm1
  have hconj : 1 / q + 1 / qstar = 1 := by
    have hinv_qs : R.inv qstar = (q - 1) / q := by
      have h1 : qstar * ((q - 1) / q) = 1 := by
        change (q * R.inv (q - 1)) * ((q - 1) * R.inv q) = 1
        rw [R.mul_assoc, ← R.mul_assoc (R.inv (q - 1)), R.inv_mul_cancel (R.ne_of_gt hqm1),
            R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
      have h2 := congrArg (fun t => R.inv qstar * t) h1
      rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hqs0), R.one_mul, R.mul_one] at h2
      exact h2.symm
    change 1 * R.inv q + 1 * R.inv qstar = 1
    rw [R.one_mul, R.one_mul, hinv_qs]
    change R.inv q + (q - 1) * R.inv q = 1
    conv => lhs; arg 1; rw [← R.one_mul (R.inv q)]
    rw [← R.right_distrib, R.sub_eq_add_neg, R.add_comm q (-1), ← R.add_assoc,
        R.add_neg_cancel, R.zero_add, R.mul_inv_cancel (R.ne_of_gt hq0)]
  by_cases ha0 : a = 0
  · subst ha0; rw [R.zero_mul, R.rpow_zero_left]
    change 0 ≤ 0 * R.inv q + R.rpow b qstar * R.inv qstar
    rw [R.zero_mul, R.zero_add]; exact R.mul_nonneg (R.rpow_nonneg b qstar) (R.inv_pos hqs0).1
  · by_cases hb0 : b = 0
    · subst hb0; rw [R.mul_zero, R.rpow_zero_left]
      change 0 ≤ R.rpow a q * R.inv q + 0 * R.inv qstar
      rw [R.zero_mul, R.add_zero]; exact R.mul_nonneg (R.rpow_nonneg a q) (R.inv_pos hq0).1
    · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
      have hbp : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
      let A := R.rpow a q
      let B := R.rpow b qstar
      have hAp : 0 < A := R.rpow_pos hap q
      have hBp : 0 < B := R.rpow_pos hbp qstar
      let M := A / q + B / qstar
      have hMp : 0 < M := R.lt_of_lt_of_le (R.div_pos hAp hq0) (by
        have := R.add_le_add_left (R.div_pos hBp hqs0).1 (A / q); rw [R.add_zero] at this; exact this)
      let u := A / M
      let v := B / M
      have hup : 0 < u := R.div_pos hAp hMp
      have hvp : 0 < v := R.div_pos hBp hMp
      have hsum1 : u / q + v / qstar = 1 := by
        change (A * R.inv M) * R.inv q + (B * R.inv M) * R.inv qstar = 1
        rw [R.mul_right_comm A (R.inv M), R.mul_right_comm B (R.inv M), ← R.right_distrib]
        exact R.mul_inv_cancel (R.ne_of_gt hMp)
      have hlog_le : (1 / q) * R.log u + (1 / qstar) * R.log v ≤ 0 := by
        have h1 := R.mul_le_mul_of_nonneg_left (R.log_le_sub_one hup) (R.div_pos R.zero_lt_one hq0).1
        have h2 := R.mul_le_mul_of_nonneg_left (R.log_le_sub_one hvp) (R.div_pos R.zero_lt_one hqs0).1
        have h3 := R.add_le_add h1 h2
        have hrhs : (1 / q) * (u - 1) + (1 / qstar) * (v - 1) = 0 := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.left_distrib,
              R.mul_neg, R.mul_neg, R.mul_one, R.mul_one]
          have h1q : (1 / q) * u = u / q := by
            change (1 * R.inv q) * u = u * R.inv q; rw [R.one_mul, R.mul_comm]
          have h1qs : (1 / qstar) * v = v / qstar := by
            change (1 * R.inv qstar) * v = v * R.inv qstar; rw [R.one_mul, R.mul_comm]
          rw [h1q, h1qs]
          rw [R.add_assoc (u / q), ← R.add_assoc (-(1 / q)), R.add_comm (-(1 / q)) (v / qstar),
              R.add_assoc (v / qstar), ← R.add_assoc (u / q), hsum1, ← R.neg_add, hconj, R.add_neg_cancel]
        rw [hrhs] at h3; exact h3
      have hexp_le : R.exp ((1 / q) * R.log u + (1 / qstar) * R.log v) ≤ 1 := by
        have := R.exp_mono hlog_le; rw [R.exp_zero] at this; exact this
      have hlhs : R.exp ((1 / q) * R.log u + (1 / qstar) * R.log v) = (a * b) / M := by
        rw [R.exp_add]
        have hu : R.exp ((1 / q) * R.log u) = a * R.rpow (R.inv M) (1 / q) := by
          have hru : R.exp ((1 / q) * R.log u) = R.rpow u (1 / q) := by
            unfold R.rpow; simp only [(R.lt_iff_le_not_le.mp hup).2, ↓reduceIte]
          rw [hru]
          change R.rpow (A * R.inv M) (1 / q) = _
          rw [R.rpow_mul_left hAp.1 (R.inv_pos hMp).1, R.rpow_rpow ha]
          have hq1 : q * (1 / q) = 1 := by
            change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
          rw [hq1, R.rpow_one_right ha]
        have hv : R.exp ((1 / qstar) * R.log v) = b * R.rpow (R.inv M) (1 / qstar) := by
          have hrv : R.exp ((1 / qstar) * R.log v) = R.rpow v (1 / qstar) := by
            unfold R.rpow; simp only [(R.lt_iff_le_not_le.mp hvp).2, ↓reduceIte]
          rw [hrv]
          change R.rpow (B * R.inv M) (1 / qstar) = _
          rw [R.rpow_mul_left hBp.1 (R.inv_pos hMp).1, R.rpow_rpow hb]
          have hqs1 : qstar * (1 / qstar) = 1 := by
            change qstar * (1 * R.inv qstar) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hqs0)]
          rw [hqs1, R.rpow_one_right hb]
        rw [hu, hv]
        calc (a * R.rpow (R.inv M) (1 / q)) * (b * R.rpow (R.inv M) (1 / qstar))
            = (a * b) * (R.rpow (R.inv M) (1 / q) * R.rpow (R.inv M) (1 / qstar)) := by
                rw [R.mul_assoc a, ← R.mul_assoc (R.rpow (R.inv M) (1 / q)) b,
                    R.mul_comm (R.rpow (R.inv M) (1 / q)) b, R.mul_assoc b, ← R.mul_assoc a]
          _ = (a * b) * R.rpow (R.inv M) (1 / q + 1 / qstar) := by
                rw [R.rpow_add_right (R.inv_pos hMp)]
          _ = (a * b) * R.inv M := by rw [hconj, R.rpow_one_right (R.inv_pos hMp).1]
      rw [hlhs] at hexp_le
      have hmul := R.mul_le_mul_of_nonneg_right hexp_le hMp.1
      rw [R.div_mul_cancel (R.ne_of_gt hMp), R.one_mul] at hmul
      exact hmul

-- Holder's inequality for finite sums
theorem R.holder_ineq {q : R} (hq : 1 < q) {a b : Nat → R}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (N : Nat) :
    let qstar := q / (q - 1)
    R.finSum (fun i => a i * b i) N ≤
      R.rpow (R.finSum (fun i => R.rpow (a i) q) N) (1 / q) *
      R.rpow (R.finSum (fun i => R.rpow (b i) qstar) N) (1 / qstar) := by
  intro qstar
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqm1 : 0 < q - 1 := R.sub_pos.mpr hq
  have hqs0 : 0 < qstar := R.div_pos hq0 hqm1
  let SA := R.finSum (fun i => R.rpow (a i) q) N
  let SB := R.finSum (fun i => R.rpow (b i) qstar) N
  have hSA_nn : 0 ≤ SA := R.finSum_nonneg (fun i => R.rpow_nonneg (a i) q) N
  have hSB_nn : 0 ≤ SB := R.finSum_nonneg (fun i => R.rpow_nonneg (b i) qstar) N
  by_cases hSA0 : SA = 0
  · -- All a i = 0 for i < N, so LHS = 0 ≤ RHS
    have hzero : ∀ M, M ≤ N → R.finSum (fun i => R.rpow (a i) q) M = 0 →
        R.finSum (fun i => a i * b i) M = 0 := by
      intro M; induction M with
      | zero => intro _ _; rfl
      | succ M ih =>
        intro hM hsum
        unfold R.finSum at hsum ⊢
        have h1 : 0 ≤ R.finSum (fun i => R.rpow (a i) q) M := R.finSum_nonneg (fun i => R.rpow_nonneg _ _) M
        have h2 : 0 ≤ R.rpow (a M) q := R.rpow_nonneg _ _
        have hprev : R.finSum (fun i => R.rpow (a i) q) M = 0 := by
          apply R.le_antisymm _ h1
          have := R.add_le_add_left h2 (R.finSum (fun i => R.rpow (a i) q) M)
          rw [R.add_zero, hsum] at this; exact this
        have hcurr : R.rpow (a M) q = 0 := by
          rw [hprev, R.zero_add] at hsum; exact hsum
        have haM : a M = 0 := by
          by_cases h0 : a M = 0
          · exact h0
          · exact absurd hcurr (R.ne_of_gt (R.rpow_pos ⟨ha M, fun h => h0 h.symm⟩ q))
        rw [ih (by omega) hprev, haM, R.zero_mul, R.add_zero]
    rw [hzero N (Nat.le_refl N) hSA0]
    exact R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
  · by_cases hSB0 : SB = 0
    · have hzero : ∀ M, M ≤ N → R.finSum (fun i => R.rpow (b i) qstar) M = 0 →
          R.finSum (fun i => a i * b i) M = 0 := by
        intro M; induction M with
        | zero => intro _ _; rfl
        | succ M ih =>
          intro hM hsum
          unfold R.finSum at hsum ⊢
          have h1 : 0 ≤ R.finSum (fun i => R.rpow (b i) qstar) M := R.finSum_nonneg (fun i => R.rpow_nonneg _ _) M
          have h2 : 0 ≤ R.rpow (b M) qstar := R.rpow_nonneg _ _
          have hprev : R.finSum (fun i => R.rpow (b i) qstar) M = 0 := by
            apply R.le_antisymm _ h1
            have := R.add_le_add_left h2 (R.finSum (fun i => R.rpow (b i) qstar) M)
            rw [R.add_zero, hsum] at this; exact this
          have hcurr : R.rpow (b M) qstar = 0 := by
            rw [hprev, R.zero_add] at hsum; exact hsum
          have hbM : b M = 0 := by
            by_cases h0 : b M = 0
            · exact h0
            · exact absurd hcurr (R.ne_of_gt (R.rpow_pos ⟨hb M, fun h => h0 h.symm⟩ qstar))
          rw [ih (by omega) hprev, hbM, R.mul_zero, R.add_zero]
      rw [hzero N (Nat.le_refl N) hSB0]
      exact R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
    · have hSAp : 0 < SA := ⟨hSA_nn, fun h => hSA0 h.symm⟩
      have hSBp : 0 < SB := ⟨hSB_nn, fun h => hSB0 h.symm⟩
      let A := R.rpow SA (1 / q)
      let B := R.rpow SB (1 / qstar)
      have hAp : 0 < A := R.rpow_pos hSAp (1 / q)
      have hBp : 0 < B := R.rpow_pos hSBp (1 / qstar)
      have hAq : R.rpow A q = SA := by
        rw [R.rpow_rpow hSAp.1]
        have h1 : (1 / q) * q = 1 := by
          change (1 * R.inv q) * q = 1; rw [R.one_mul, R.inv_mul_cancel (R.ne_of_gt hq0)]
        rw [h1, R.rpow_one_right hSAp.1]
      have hBqs : R.rpow B qstar = SB := by
        rw [R.rpow_rpow hSBp.1]
        have h1 : (1 / qstar) * qstar = 1 := by
          change (1 * R.inv qstar) * qstar = 1; rw [R.one_mul, R.inv_mul_cancel (R.ne_of_gt hqs0)]
        rw [h1, R.rpow_one_right hSBp.1]
      have hsum : R.finSum (fun i => (a i / A) * (b i / B)) N ≤ 1 := by
        have hle := R.finSum_le_finSum (fun i => R.young_ineq hq
          (R.mul_nonneg (ha i) (R.inv_pos hAp).1) (R.mul_nonneg (hb i) (R.inv_pos hBp).1)) N
        rw [R.finSum_add] at hle
        have h1 : R.finSum (fun i => R.rpow (a i / A) q / q) N = 1 / q := by
          have heq : ∀ i, R.rpow (a i / A) q / q = R.rpow (a i) q * (R.inv SA / q) := by
            intro i
            change R.rpow (a i * R.inv A) q * R.inv q = R.rpow (a i) q * (R.inv SA * R.inv q)
            rw [R.rpow_mul_left (ha i) (R.inv_pos hAp).1, R.mul_assoc]
            congr 1; congr 1
            have hinvA : R.rpow (R.inv A) q = R.inv SA := by
              have hm : R.rpow (R.inv A) q * SA = 1 := by
                rw [← hAq, ← R.rpow_mul_left (R.inv_pos hAp).1 hAp.1,
                    R.inv_mul_cancel (R.ne_of_gt hAp), R.rpow_one_left]
              have h2 := congrArg (fun t => t * R.inv SA) hm
              rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hSAp), R.mul_one, R.one_mul] at h2
              exact h2
            exact hinvA
          have hfn : R.finSum (fun i => R.rpow (a i / A) q / q) N =
              R.finSum (fun i => R.rpow (a i) q * (R.inv SA / q)) N := by
            congr 1; exact funext heq
          rw [hfn, R.finSum_mul_right]
          change SA * (R.inv SA * R.inv q) = 1 * R.inv q
          rw [← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hSAp)]
        have h2 : R.finSum (fun i => R.rpow (b i / B) qstar / qstar) N = 1 / qstar := by
          have heq : ∀ i, R.rpow (b i / B) qstar / qstar = R.rpow (b i) qstar * (R.inv SB / qstar) := by
            intro i
            change R.rpow (b i * R.inv B) qstar * R.inv qstar = R.rpow (b i) qstar * (R.inv SB * R.inv qstar)
            rw [R.rpow_mul_left (hb i) (R.inv_pos hBp).1, R.mul_assoc]
            congr 1; congr 1
            have hinvB : R.rpow (R.inv B) qstar = R.inv SB := by
              have hm : R.rpow (R.inv B) qstar * SB = 1 := by
                rw [← hBqs, ← R.rpow_mul_left (R.inv_pos hBp).1 hBp.1,
                    R.inv_mul_cancel (R.ne_of_gt hBp), R.rpow_one_left]
              have h2' := congrArg (fun t => t * R.inv SB) hm
              rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hSBp), R.mul_one, R.one_mul] at h2'
              exact h2'
            exact hinvB
          have hfn : R.finSum (fun i => R.rpow (b i / B) qstar / qstar) N =
              R.finSum (fun i => R.rpow (b i) qstar * (R.inv SB / qstar)) N := by
            congr 1; exact funext heq
          rw [hfn, R.finSum_mul_right]
          change SB * (R.inv SB * R.inv qstar) = 1 * R.inv qstar
          rw [← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hSBp)]
        have hconj : 1 / q + 1 / qstar = 1 := by
          have hinv_qs : R.inv qstar = (q - 1) / q := by
            have h1' : qstar * ((q - 1) / q) = 1 := by
              change (q * R.inv (q - 1)) * ((q - 1) * R.inv q) = 1
              rw [R.mul_assoc, ← R.mul_assoc (R.inv (q - 1)), R.inv_mul_cancel (R.ne_of_gt hqm1),
                  R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
            have h2' := congrArg (fun t => R.inv qstar * t) h1'
            rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hqs0), R.one_mul, R.mul_one] at h2'
            exact h2'.symm
          change 1 * R.inv q + 1 * R.inv qstar = 1
          rw [R.one_mul, R.one_mul, hinv_qs]
          change R.inv q + (q - 1) * R.inv q = 1
          conv => lhs; arg 1; rw [← R.one_mul (R.inv q)]
          rw [← R.right_distrib, R.sub_eq_add_neg, R.add_comm q (-1), ← R.add_assoc,
              R.add_neg_cancel, R.zero_add, R.mul_inv_cancel (R.ne_of_gt hq0)]
        change R.finSum (fun i => (a i / A) * (b i / B)) N ≤
          R.finSum (fun i => R.rpow (a i / A) q / q) N +
          R.finSum (fun i => R.rpow (b i / B) qstar / qstar) N at hle
        rw [h1, h2, hconj] at hle; exact hle
      have hfactor : R.finSum (fun i => (a i / A) * (b i / B)) N =
          R.finSum (fun i => a i * b i) N * (R.inv A * R.inv B) := by
        rw [← R.finSum_mul_right]
        congr 1; funext i
        change (a i * R.inv A) * (b i * R.inv B) = (a i * b i) * (R.inv A * R.inv B)
        rw [R.mul_assoc (a i), ← R.mul_assoc (R.inv A) (b i), R.mul_comm (R.inv A) (b i),
            R.mul_assoc (b i), ← R.mul_assoc (a i)]
      rw [hfactor] at hsum
      have hmul := R.mul_le_mul_of_nonneg_right hsum (R.mul_pos hAp hBp).1
      rw [R.one_mul, R.mul_assoc,
          show (R.inv A * R.inv B) * (A * B) = 1 by
            rw [R.mul_assoc, ← R.mul_assoc (R.inv B) A, R.mul_comm (R.inv B) A,
                R.mul_assoc A, R.inv_mul_cancel (R.ne_of_gt hBp), R.mul_one,
                R.inv_mul_cancel (R.ne_of_gt hAp)],
          R.mul_one] at hmul
      exact hmul

-- Minkowski's inequality for finite sums
theorem R.minkowski_ineq {q : R} (hq : 1 < q) {a b : Nat → R}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (N : Nat) :
    R.rpow (R.finSum (fun i => R.rpow (a i + b i) q) N) (1 / q) ≤
      R.rpow (R.finSum (fun i => R.rpow (a i) q) N) (1 / q) +
      R.rpow (R.finSum (fun i => R.rpow (b i) q) N) (1 / q) := by
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqm1 : 0 < q - 1 := R.sub_pos.mpr hq
  let qstar := q / (q - 1)
  have hqs0 : 0 < qstar := R.div_pos hq0 hqm1
  let S := R.finSum (fun i => R.rpow (a i + b i) q) N
  have hS_nn : 0 ≤ S := R.finSum_nonneg (fun i => R.rpow_nonneg _ _) N
  by_cases hS0 : S = 0
  · change R.rpow S (1 / q) ≤ _
    rw [hS0, R.rpow_zero_left]
    have := R.add_le_add (R.rpow_nonneg (R.finSum (fun i => R.rpow (a i) q) N) (1 / q))
      (R.rpow_nonneg (R.finSum (fun i => R.rpow (b i) q) N) (1 / q))
    rw [R.zero_add] at this; exact this
  · have hSp : 0 < S := ⟨hS_nn, fun h => hS0 h.symm⟩
    -- (a_i + b_i)^q = a_i * (a_i + b_i)^{q-1} + b_i * (a_i + b_i)^{q-1}
    let c : Nat → R := fun i => R.rpow (a i + b i) (q - 1)
    have hc_nn : ∀ i, 0 ≤ c i := fun i => R.rpow_nonneg _ _
    have hsplit : S = R.finSum (fun i => a i * c i) N + R.finSum (fun i => b i * c i) N := by
      rw [← R.finSum_add]
      change R.finSum (fun i => R.rpow (a i + b i) q) N = _
      congr 1; funext i
      rw [← R.right_distrib]
      by_cases hab0 : a i + b i = 0
      · rw [hab0, R.rpow_zero_left, R.zero_mul]
      · have hab_nn : 0 ≤ a i + b i := by have := R.add_le_add (ha i) (hb i); rw [R.zero_add] at this; exact this
        have hab_p : 0 < a i + b i := ⟨hab_nn, fun h => hab0 h.symm⟩
        have hq_eq : q = 1 + (q - 1) := by
          rw [R.sub_eq_add_neg, R.add_comm q (-1), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        conv => lhs; rw [hq_eq, R.rpow_add_right hab_p, R.rpow_one_right hab_nn]
    have hcq : ∀ i, R.rpow (c i) qstar = R.rpow (a i + b i) q := by
      intro i
      have hab_nn : 0 ≤ a i + b i := by have := R.add_le_add (ha i) (hb i); rw [R.zero_add] at this; exact this
      dsimp [c]; rw [R.rpow_rpow hab_nn]
      have hmul : (q - 1) * qstar = q := by
        dsimp [qstar]; rw [R.mul_comm]; exact R.div_mul_cancel (R.ne_of_gt hqm1)
      rw [hmul]
    have h1 := R.holder_ineq hq ha hc_nn N
    have h2 := R.holder_ineq hq hb hc_nn N
    dsimp only at h1 h2
    have hsum_c : R.finSum (fun i => R.rpow (c i) qstar) N = S := by
      congr 1; exact funext hcq
    change R.finSum (fun i => a i * c i) N ≤
      R.rpow (R.finSum (fun i => R.rpow (a i) q) N) (1 / q) *
      R.rpow (R.finSum (fun i => R.rpow (c i) qstar) N) (1 / qstar) at h1
    change R.finSum (fun i => b i * c i) N ≤
      R.rpow (R.finSum (fun i => R.rpow (b i) q) N) (1 / q) *
      R.rpow (R.finSum (fun i => R.rpow (c i) qstar) N) (1 / qstar) at h2
    rw [hsum_c] at h1 h2
    have hle : S ≤ (R.rpow (R.finSum (fun i => R.rpow (a i) q) N) (1 / q) +
        R.rpow (R.finSum (fun i => R.rpow (b i) q) N) (1 / q)) * R.rpow S (1 / qstar) := by
      calc S = R.finSum (fun i => a i * c i) N + R.finSum (fun i => b i * c i) N := hsplit
        _ ≤ R.rpow (R.finSum (fun i => R.rpow (a i) q) N) (1 / q) * R.rpow S (1 / qstar) +
            R.rpow (R.finSum (fun i => R.rpow (b i) q) N) (1 / q) * R.rpow S (1 / qstar) := R.add_le_add h1 h2
        _ = (R.rpow (R.finSum (fun i => R.rpow (a i) q) N) (1 / q) +
            R.rpow (R.finSum (fun i => R.rpow (b i) q) N) (1 / q)) * R.rpow S (1 / qstar) := (R.right_distrib _ _ _).symm
    have hSqs_p : 0 < R.rpow S (1 / qstar) := R.rpow_pos hSp (1 / qstar)
    have hmul := R.mul_le_mul_of_nonneg_right hle (R.inv_pos hSqs_p).1
    rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hSqs_p), R.mul_one] at hmul
    have hlhs : S * R.inv (R.rpow S (1 / qstar)) = R.rpow S (1 / q) := by
      have hconj : 1 / q + 1 / qstar = 1 := by
        have hinv_qs : R.inv qstar = (q - 1) / q := by
          have h1' : qstar * ((q - 1) / q) = 1 := by
            change (q * R.inv (q - 1)) * ((q - 1) * R.inv q) = 1
            rw [R.mul_assoc, ← R.mul_assoc (R.inv (q - 1)), R.inv_mul_cancel (R.ne_of_gt hqm1),
                R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
          have h2' := congrArg (fun t => R.inv qstar * t) h1'
          rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hqs0), R.one_mul, R.mul_one] at h2'
          exact h2'.symm
        change 1 * R.inv q + 1 * R.inv qstar = 1
        rw [R.one_mul, R.one_mul, hinv_qs]
        change R.inv q + (q - 1) * R.inv q = 1
        conv => lhs; arg 1; rw [← R.one_mul (R.inv q)]
        rw [← R.right_distrib, R.sub_eq_add_neg, R.add_comm q (-1), ← R.add_assoc,
            R.add_neg_cancel, R.zero_add, R.mul_inv_cancel (R.ne_of_gt hq0)]
      have hprod : R.rpow S (1 / q) * R.rpow S (1 / qstar) = S := by
        rw [← R.rpow_add_right hSp, hconj, R.rpow_one_right hSp.1]
      conv => lhs; arg 1; rw [← hprod]
      rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hSqs_p), R.mul_one]
    rw [hlhs] at hmul
    exact hmul

-- ============================================================================
-- SECTION 2: BANACH SPACES, BOUNDED LINEAR OPERATORS, DUALS, FINITE RANK
-- ============================================================================

structure BanachSpace where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  norm : carrier → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ c x, norm (smul c x) = R.abs c * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  complete : ∀ f : Nat → carrier,
    (∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → norm (add (f m) (neg (f n))) < ε) →
    ∃ L : carrier, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → norm (add (f n) (neg L)) < ε

namespace BanachSpace

def sub (X : BanachSpace) (x y : X.carrier) : X.carrier := X.add x (X.neg y)

theorem add_zero (X : BanachSpace) (x : X.carrier) : X.add x X.zero = x := by
  rw [X.add_comm, X.zero_add]

theorem neg_add_cancel (X : BanachSpace) (x : X.carrier) : X.add (X.neg x) x = X.zero := by
  rw [X.add_comm, X.add_neg_cancel]

theorem zero_smul (X : BanachSpace) (x : X.carrier) : X.smul 0 x = X.zero := by
  have h : X.add (X.smul 0 x) (X.smul 0 x) = X.add (X.smul 0 x) X.zero := by
    rw [← X.add_smul, R.zero_add, X.add_zero]
  have h' := congrArg (fun t => X.add t (X.neg (X.smul 0 x))) h
  rw [X.add_assoc, X.add_neg_cancel, X.add_zero, X.add_neg_cancel] at h'
  exact h'

theorem smul_zero (X : BanachSpace) (c : R) : X.smul c X.zero = X.zero := by
  have h : X.add (X.smul c X.zero) (X.smul c X.zero) = X.add (X.smul c X.zero) X.zero := by
    rw [← X.smul_add, X.zero_add, X.add_zero]
  have h' := congrArg (fun t => X.add t (X.neg (X.smul c X.zero))) h
  rw [X.add_assoc, X.add_neg_cancel, X.add_zero, X.add_neg_cancel] at h'
  exact h'

theorem neg_eq_neg_one_smul (X : BanachSpace) (x : X.carrier) : X.neg x = X.smul (-1) x := by
  have h : X.add x (X.smul (-1) x) = X.zero := by
    have h1 : X.add x (X.smul (-1) x) = X.add (X.smul 1 x) (X.smul (-1) x) := by rw [X.one_smul]
    rw [h1, ← X.add_smul, R.add_neg_cancel, X.zero_smul]
  have h' := congrArg (fun t => X.add (X.neg x) t) h
  rw [← X.add_assoc, X.neg_add_cancel, X.zero_add, X.add_zero] at h'
  exact h'.symm

theorem neg_smul (X : BanachSpace) (c : R) (x : X.carrier) :
    X.smul (-c) x = X.neg (X.smul c x) := by
  have h : -c = (-1) * c := by rw [R.neg_mul, R.one_mul]
  rw [h, X.mul_smul, ← X.neg_eq_neg_one_smul]

theorem smul_neg (X : BanachSpace) (c : R) (x : X.carrier) :
    X.smul c (X.neg x) = X.neg (X.smul c x) := by
  rw [X.neg_eq_neg_one_smul, ← X.mul_smul, R.mul_comm, X.mul_smul, ← X.neg_eq_neg_one_smul]

theorem norm_zero (X : BanachSpace) : X.norm X.zero = 0 :=
  (X.norm_eq_zero X.zero).mpr rfl

theorem norm_neg (X : BanachSpace) (x : X.carrier) : X.norm (X.neg x) = X.norm x := by
  rw [X.neg_eq_neg_one_smul, X.norm_smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]

theorem norm_sub_comm (X : BanachSpace) (x y : X.carrier) :
    X.norm (X.sub x y) = X.norm (X.sub y x) := by
  have h : X.sub x y = X.neg (X.sub y x) := by
    unfold sub
    rw [X.neg_eq_neg_one_smul (X.add y (X.neg x)), X.smul_add, ← X.neg_eq_neg_one_smul y,
        X.smul_neg, ← X.neg_eq_neg_one_smul x]
    have hnn : X.neg (X.neg x) = x := by
      rw [X.neg_eq_neg_one_smul, X.neg_eq_neg_one_smul, ← X.mul_smul,
          R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, X.one_smul]
    rw [hnn, X.add_comm]
  rw [h, X.norm_neg]

theorem norm_sub_le (X : BanachSpace) (x y z : X.carrier) :
    X.norm (X.sub x z) ≤ X.norm (X.sub x y) + X.norm (X.sub y z) := by
  have h : X.sub x z = X.add (X.sub x y) (X.sub y z) := by
    unfold sub
    rw [X.add_assoc, ← X.add_assoc (X.neg y), X.neg_add_cancel, X.zero_add]
  rw [h]; exact X.norm_add_le _ _

theorem norm_sub_norm_le (X : BanachSpace) (x y : X.carrier) :
    R.abs (X.norm x - X.norm y) ≤ X.norm (X.sub x y) := by
  rw [R.abs_le_iff]
  constructor
  · have h1 : X.norm y ≤ X.norm (X.sub y x) + X.norm x := by
      have h : y = X.add (X.sub y x) x := by
        unfold sub; rw [X.add_assoc, X.neg_add_cancel, X.add_zero]
      conv => lhs; rw [h]
      exact X.norm_add_le _ _
    rw [X.norm_sub_comm] at h1
    have h2 := R.sub_nonneg.mpr h1
    have heq : X.norm (X.sub x y) + X.norm x - X.norm y =
        (X.norm x - X.norm y) - (-X.norm (X.sub x y)) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_neg,
          R.add_comm (X.norm (X.sub x y)), R.add_assoc, R.add_comm (X.norm (X.sub x y)), ← R.add_assoc]
    rw [heq] at h2; exact R.sub_nonneg.mp h2
  · have h1 : X.norm x ≤ X.norm (X.sub x y) + X.norm y := by
      have h : x = X.add (X.sub x y) y := by
        unfold sub; rw [X.add_assoc, X.neg_add_cancel, X.add_zero]
      conv => lhs; rw [h]
      exact X.norm_add_le _ _
    have h2 := R.sub_nonneg.mpr h1
    have heq : X.norm (X.sub x y) + X.norm y - X.norm x =
        X.norm (X.sub x y) - (X.norm x - X.norm y) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc, R.add_comm (X.norm y) (-X.norm x)]
    rw [heq] at h2; exact R.sub_nonneg.mp h2

def finSum (X : BanachSpace) (f : Nat → X.carrier) : Nat → X.carrier
  | 0 => X.zero
  | n + 1 => X.add (X.finSum f n) (f n)

theorem finSum_zero (X : BanachSpace) (f : Nat → X.carrier) : X.finSum f 0 = X.zero := rfl
theorem finSum_succ (X : BanachSpace) (f : Nat → X.carrier) (n : Nat) :
    X.finSum f (n + 1) = X.add (X.finSum f n) (f n) := rfl

theorem norm_finSum_le (X : BanachSpace) (f : Nat → X.carrier) (n : Nat) :
    X.norm (X.finSum f n) ≤ R.finSum (fun i => X.norm (f i)) n := by
  induction n with
  | zero => rw [X.finSum_zero, R.finSum_zero, X.norm_zero]; exact R.le_refl 0
  | succ n ih =>
    rw [X.finSum_succ, R.finSum_succ]
    exact R.le_trans (X.norm_add_le _ _) (R.add_le_add_right ih _)

def Tendsto (X : BanachSpace) (f : Nat → X.carrier) (L : X.carrier) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → X.norm (X.sub (f n) L) < ε

def HasSum (X : BanachSpace) (f : Nat → X.carrier) (s : X.carrier) : Prop :=
  X.Tendsto (X.finSum f) s

theorem tendsto_unique (X : BanachSpace) {f : Nat → X.carrier} {L1 L2 : X.carrier}
    (h1 : X.Tendsto f L1) (h2 : X.Tendsto f L2) : L1 = L2 := by
  have h0 : X.norm (X.sub L1 L2) = 0 := by
    apply R.le_antisymm _ (X.norm_nonneg _)
    apply R.le_of_forall_pos_le_add
    intro ε hε
    rw [R.zero_add]
    obtain ⟨N1, hN1⟩ := h1 (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 (ε / 2) (R.half_pos hε)
    let N := Nat.max N1 N2
    have a1 := hN1 N (Nat.le_max_left _ _)
    have a2 := hN2 N (Nat.le_max_right _ _)
    have htri := X.norm_sub_le L1 (f N) L2
    rw [X.norm_sub_comm L1 (f N)] at htri
    have hsum := R.add_lt_add a1 a2; rw [R.half_add_half] at hsum
    exact R.le_trans htri hsum.1
  have hsub := (X.norm_eq_zero _).mp h0
  have h' := congrArg (fun t => X.add t L2) hsub
  unfold sub at h'
  rw [X.add_assoc, X.neg_add_cancel, X.add_zero, X.zero_add] at h'
  exact h'

theorem hasSum_of_norm_summable (X : BanachSpace) {f : Nat → X.carrier}
    (hbdd : ∃ B : R, ∀ n, R.finSum (fun i => X.norm (f i)) n ≤ B) :
    ∃ s : X.carrier, X.HasSum f s := by
  have hconv := R.tendsto_of_monotone_bounded
    (fun n => by
      rw [R.finSum_succ]
      have := R.add_le_add_left (X.norm_nonneg (f n)) (R.finSum (fun i => X.norm (f i)) n)
      rw [R.add_zero] at this; exact this)
    hbdd
  apply X.complete (X.finSum f)
  intro ε hε
  obtain ⟨N, hN⟩ := hconv (ε / 2) (R.half_pos hε)
  refine ⟨N, fun m n hm hn => ?_⟩
  -- WLOG m ≤ n or n ≤ m
  have hdiff : ∀ p q, p ≤ q →
      X.norm (X.sub (X.finSum f q) (X.finSum f p)) ≤
      R.finSum (fun i => X.norm (f i)) q - R.finSum (fun i => X.norm (f i)) p := by
    intro p q hpq
    induction hpq with
    | refl =>
      have h0 : X.sub (X.finSum f p) (X.finSum f p) = X.zero := X.add_neg_cancel _
      rw [h0, X.norm_zero, R.sub_self]; exact R.le_refl 0
    | @step k hpk ih =>
      have hsub : X.sub (X.finSum f (k + 1)) (X.finSum f p) =
          X.add (X.sub (X.finSum f k) (X.finSum f p)) (f k) := by
        unfold sub; rw [X.finSum_succ, X.add_assoc, X.add_comm (f k), ← X.add_assoc]
      rw [hsub, R.finSum_succ]
      have htri := X.norm_add_le (X.sub (X.finSum f k) (X.finSum f p)) (f k)
      have heq : R.finSum (fun i => X.norm (f i)) k + X.norm (f k) - R.finSum (fun i => X.norm (f i)) p =
          (R.finSum (fun i => X.norm (f i)) k - R.finSum (fun i => X.norm (f i)) p) + X.norm (f k) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (X.norm (f k)), ← R.add_assoc]
      rw [heq]
      exact R.le_trans htri (R.add_le_add_right ih _)
  have h1 := hN m hm
  have h2 := hN n hn
  have hRtri := R.abs_tri (R.finSum (fun i => X.norm (f i)) m)
    (R.sSup (fun y => ∃ n, R.finSum (fun i => X.norm (f i)) n = y))
    (R.finSum (fun i => X.norm (f i)) n)
  rw [R.abs_sub_comm (R.sSup (fun y => ∃ n, R.finSum (fun i => X.norm (f i)) n = y))
      (R.finSum (fun i => X.norm (f i)) n)] at hRtri
  have hRlt := R.lt_of_le_of_lt hRtri (by have := R.add_lt_add h1 h2; rw [R.half_add_half] at this; exact this)
  by_cases hmn : m ≤ n
  · have hle := hdiff m n hmn
    rw [X.norm_sub_comm] at hle
    have hle2 := R.le_abs (R.finSum (fun i => X.norm (f i)) n - R.finSum (fun i => X.norm (f i)) m)
    rw [R.abs_sub_comm] at hle2
    exact R.lt_of_le_of_lt (R.le_trans hle hle2) hRlt
  · have hnm : n ≤ m := by omega
    have hle := hdiff n m hnm
    have hle2 := R.le_abs (R.finSum (fun i => X.norm (f i)) m - R.finSum (fun i => X.norm (f i)) n)
    exact R.lt_of_le_of_lt (R.le_trans hle hle2) hRlt

end BanachSpace

-- R as a BanachSpace
noncomputable abbrev R_Banach : BanachSpace where
  carrier := R
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  norm := R.abs
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_neg_cancel := R.add_neg_cancel
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul
  norm_nonneg := R.abs_nonneg
  norm_eq_zero := fun _ => R.abs_eq_zero
  norm_smul := R.abs_mul
  norm_add_le := R.abs_add
  complete := fun _ hf => R.cauchy_complete hf

-- Bounded Linear Operators L(X, Y)
structure BLin (X Y : BanachSpace) where
  toFun : X.carrier → Y.carrier
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (X.smul c x) = Y.smul c (toFun x)
  bounded : ∃ C : R, 0 ≤ C ∧ ∀ x, Y.norm (toFun x) ≤ C * X.norm x

namespace BLin

theorem ext {X Y : BanachSpace} {S T : BLin X Y} (h : ∀ x, S.toFun x = T.toFun x) : S = T := by
  cases S; cases T; congr; exact funext h

theorem map_zero {X Y : BanachSpace} (T : BLin X Y) : T.toFun X.zero = Y.zero := by
  rw [← X.zero_smul X.zero, T.map_smul, Y.zero_smul]

theorem map_neg {X Y : BanachSpace} (T : BLin X Y) (x : X.carrier) :
    T.toFun (X.neg x) = Y.neg (T.toFun x) := by
  rw [X.neg_eq_neg_one_smul, T.map_smul, Y.neg_eq_neg_one_smul]

theorem map_sub {X Y : BanachSpace} (T : BLin X Y) (x y : X.carrier) :
    T.toFun (X.sub x y) = Y.sub (T.toFun x) (T.toFun y) := by
  unfold BanachSpace.sub; rw [T.map_add, T.map_neg]

theorem map_finSum {X Y : BanachSpace} (T : BLin X Y) (f : Nat → X.carrier) (n : Nat) :
    T.toFun (X.finSum f n) = Y.finSum (fun i => T.toFun (f i)) n := by
  induction n with
  | zero => rw [X.finSum_zero, Y.finSum_zero, T.map_zero]
  | succ n ih => rw [X.finSum_succ, Y.finSum_succ, T.map_add, ih]

noncomputable def opNorm {X Y : BanachSpace} (T : BLin X Y) : R :=
  R.sSup (fun y => ∃ x : X.carrier, X.norm x ≤ 1 ∧ Y.norm (T.toFun x) = y)

theorem opNorm_nonneg {X Y : BanachSpace} (T : BLin X Y) : 0 ≤ T.opNorm := by
  obtain ⟨C, hC0, hC⟩ := T.bounded
  have hbdd : ∃ B, ∀ y, (∃ x, X.norm x ≤ 1 ∧ Y.norm (T.toFun x) = y) → y ≤ B := by
    refine ⟨C, fun y ⟨x, hx, hxy⟩ => ?_⟩
    rw [← hxy]
    exact R.le_trans (hC x) (by have := R.mul_le_mul_of_nonneg_left hx hC0; rw [R.mul_one] at this; exact this)
  have hmem : ∃ x, X.norm x ≤ 1 ∧ Y.norm (T.toFun x) = 0 :=
    ⟨X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [T.map_zero, Y.norm_zero]⟩
  exact R.le_sSup hbdd hmem

theorem opNorm_le {X Y : BanachSpace} (T : BLin X Y) {C : R} (hC0 : 0 ≤ C)
    (hC : ∀ x, Y.norm (T.toFun x) ≤ C * X.norm x) : T.opNorm ≤ C := by
  apply R.sSup_le ⟨0, X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [T.map_zero, Y.norm_zero]⟩
  rintro y ⟨x, hx, rfl⟩
  exact R.le_trans (hC x) (by have := R.mul_le_mul_of_nonneg_left hx hC0; rw [R.mul_one] at this; exact this)

theorem norm_apply_le {X Y : BanachSpace} (T : BLin X Y) (x : X.carrier) :
    Y.norm (T.toFun x) ≤ T.opNorm * X.norm x := by
  obtain ⟨C, hC0, hC⟩ := T.bounded
  have hbdd : ∃ B, ∀ y, (∃ z, X.norm z ≤ 1 ∧ Y.norm (T.toFun z) = y) → y ≤ B := by
    refine ⟨C, fun y ⟨z, hz, hzy⟩ => ?_⟩
    rw [← hzy]
    exact R.le_trans (hC z) (by have := R.mul_le_mul_of_nonneg_left hz hC0; rw [R.mul_one] at this; exact this)
  by_cases hx0 : x = X.zero
  · subst hx0; rw [T.map_zero, Y.norm_zero, X.norm_zero, R.mul_zero]; exact R.le_refl 0
  · have hxp : 0 < X.norm x := ⟨X.norm_nonneg x, fun h => hx0 ((X.norm_eq_zero x).mp h.symm)⟩
    let u := X.smul (R.inv (X.norm x)) x
    have hu : X.norm u ≤ 1 := by
      dsimp [u]; rw [X.norm_smul, R.abs_of_nonneg (R.inv_pos hxp).1, R.inv_mul_cancel (R.ne_of_gt hxp)]
      exact R.le_refl 1
    have hle : Y.norm (T.toFun u) ≤ T.opNorm := R.le_sSup hbdd ⟨u, hu, rfl⟩
    dsimp [u] at hle
    rw [T.map_smul, Y.norm_smul, R.abs_of_nonneg (R.inv_pos hxp).1] at hle
    have hmul := R.mul_le_mul_of_nonneg_right hle hxp.1
    rw [R.mul_comm (R.inv (X.norm x)), R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hxp), R.mul_one] at hmul
    exact hmul

theorem map_tendsto {X Y : BanachSpace} (T : BLin X Y) {f : Nat → X.carrier} {L : X.carrier}
    (hf : X.Tendsto f L) : Y.Tendsto (fun n => T.toFun (f n)) (T.toFun L) := by
  intro ε hε
  have hCpos : 0 < T.opNorm + 1 :=
    R.lt_of_le_of_lt T.opNorm_nonneg (by have := R.add_lt_add_left R.zero_lt_one T.opNorm; rw [R.add_zero] at this; exact this)
  obtain ⟨N, hN⟩ := hf (ε / (T.opNorm + 1)) (R.div_pos hε hCpos)
  refine ⟨N, fun n hn => ?_⟩
  rw [← T.map_sub]
  have h1 := T.norm_apply_le (X.sub (f n) L)
  have h2 := R.mul_le_mul_of_nonneg_right
    (by have := R.add_le_add_left R.zero_lt_one.1 T.opNorm; rw [R.add_zero] at this; exact this)
    (X.norm_nonneg (X.sub (f n) L))
  have h3 := R.mul_pos hCpos (R.sub_pos.mpr (hN n hn))
  rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
      R.mul_comm (T.opNorm + 1) (ε / (T.opNorm + 1)), R.div_mul_cancel (R.ne_of_gt hCpos),
      ← R.sub_eq_add_neg] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) (R.sub_pos.mp h3)

def zero (X Y : BanachSpace) : BLin X Y where
  toFun := fun _ => Y.zero
  map_add := fun _ _ => (Y.zero_add Y.zero).symm
  map_smul := fun c _ => (Y.smul_zero c).symm
  bounded := ⟨0, R.le_refl 0, fun _ => by rw [Y.norm_zero, R.zero_mul]; exact R.le_refl 0⟩

def id (X : BanachSpace) : BLin X X where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  bounded := ⟨1, R.zero_lt_one.1, fun x => by rw [R.one_mul]; exact R.le_refl _⟩

def add {X Y : BanachSpace} (S T : BLin X Y) : BLin X Y where
  toFun := fun x => Y.add (S.toFun x) (T.toFun x)
  map_add := fun x y => by
    rw [S.map_add, T.map_add, Y.add_assoc, ← Y.add_assoc (S.toFun y), Y.add_comm (S.toFun y),
        Y.add_assoc (T.toFun x), ← Y.add_assoc]
  map_smul := fun c x => by rw [S.map_smul, T.map_smul, Y.smul_add]
  bounded := ⟨S.opNorm + T.opNorm,
    by have := R.add_le_add S.opNorm_nonneg T.opNorm_nonneg; rw [R.zero_add] at this; exact this,
    fun x => by
      rw [R.right_distrib]
      exact R.le_trans (Y.norm_add_le _ _) (R.add_le_add (S.norm_apply_le x) (T.norm_apply_le x))⟩

def neg {X Y : BanachSpace} (T : BLin X Y) : BLin X Y where
  toFun := fun x => Y.neg (T.toFun x)
  map_add := fun x y => by
    rw [T.map_add, Y.neg_eq_neg_one_smul, Y.smul_add, ← Y.neg_eq_neg_one_smul, ← Y.neg_eq_neg_one_smul]
  map_smul := fun c x => by rw [T.map_smul, Y.smul_neg]
  bounded := ⟨T.opNorm, T.opNorm_nonneg, fun x => by rw [Y.norm_neg]; exact T.norm_apply_le x⟩

def smul {X Y : BanachSpace} (c : R) (T : BLin X Y) : BLin X Y where
  toFun := fun x => Y.smul c (T.toFun x)
  map_add := fun x y => by rw [T.map_add, Y.smul_add]
  map_smul := fun a x => by rw [T.map_smul, ← Y.mul_smul, R.mul_comm c a, Y.mul_smul]
  bounded := ⟨R.abs c * T.opNorm, R.mul_nonneg (R.abs_nonneg c) T.opNorm_nonneg, fun x => by
    rw [Y.norm_smul, R.mul_assoc]; exact R.mul_le_mul_of_nonneg_left (T.norm_apply_le x) (R.abs_nonneg c)⟩

def comp {X Y Z : BanachSpace} (S : BLin Y Z) (T : BLin X Y) : BLin X Z where
  toFun := fun x => S.toFun (T.toFun x)
  map_add := fun x y => by rw [T.map_add, S.map_add]
  map_smul := fun c x => by rw [T.map_smul, S.map_smul]
  bounded := ⟨S.opNorm * T.opNorm, R.mul_nonneg S.opNorm_nonneg T.opNorm_nonneg, fun x => by
    rw [R.mul_assoc]
    exact R.le_trans (S.norm_apply_le _) (R.mul_le_mul_of_nonneg_left (T.norm_apply_le x) S.opNorm_nonneg)⟩

-- Space of bounded linear operators L(X, Y) as a BanachSpace
noncomputable abbrev Space (X Y : BanachSpace) : BanachSpace where
  carrier := BLin X Y
  zero := BLin.zero X Y
  add := BLin.add
  neg := BLin.neg
  smul := BLin.smul
  norm := BLin.opNorm
  add_comm := fun S T => BLin.ext fun x => Y.add_comm _ _
  add_assoc := fun S T U => BLin.ext fun x => Y.add_assoc _ _ _
  zero_add := fun T => BLin.ext fun x => Y.zero_add _
  add_neg_cancel := fun T => BLin.ext fun x => Y.add_neg_cancel _
  smul_add := fun c S T => BLin.ext fun x => Y.smul_add _ _ _
  add_smul := fun a b T => BLin.ext fun x => Y.add_smul _ _ _
  mul_smul := fun a b T => BLin.ext fun x => Y.mul_smul _ _ _
  one_smul := fun T => BLin.ext fun x => Y.one_smul _
  norm_nonneg := BLin.opNorm_nonneg
  norm_eq_zero := fun T => by
    constructor
    · intro h
      apply BLin.ext; intro x
      have h1 := T.norm_apply_le x
      rw [h, R.zero_mul] at h1
      exact (Y.norm_eq_zero _).mp (R.le_antisymm h1 (Y.norm_nonneg _))
    · intro h; subst h
      apply R.le_antisymm _ (BLin.zero X Y).opNorm_nonneg
      exact (BLin.zero X Y).opNorm_le (R.le_refl 0) fun x => by rw [R.zero_mul]; exact (Y.norm_zero ▸ R.le_refl 0)
  norm_smul := fun c T => by
    apply R.le_antisymm
    · exact (BLin.smul c T).opNorm_le (R.mul_nonneg (R.abs_nonneg c) T.opNorm_nonneg) fun x => by
        change Y.norm (Y.smul c (T.toFun x)) ≤ _
        rw [Y.norm_smul, R.mul_assoc]
        exact R.mul_le_mul_of_nonneg_left (T.norm_apply_le x) (R.abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; rw [R.abs_zero, R.zero_mul]; exact (BLin.smul 0 T).opNorm_nonneg
      · have hcp : 0 < R.abs c := ⟨R.abs_nonneg c, fun h => hc (R.abs_eq_zero.mp h.symm)⟩
        have hT : T.opNorm ≤ R.inv (R.abs c) * (BLin.smul c T).opNorm := by
          apply T.opNorm_le (R.mul_nonneg (R.inv_pos hcp).1 (BLin.smul c T).opNorm_nonneg)
          intro x
          have h1 := (BLin.smul c T).norm_apply_le x
          change Y.norm (Y.smul c (T.toFun x)) ≤ _ at h1
          rw [Y.norm_smul] at h1
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.inv_pos hcp).1
          rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hcp), R.one_mul, ← R.mul_assoc] at h2
          exact h2
        have hmul := R.mul_le_mul_of_nonneg_left hT hcp.1
        rw [← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hcp), R.one_mul] at hmul
        exact hmul
  norm_add_le := fun S T => (BLin.add S T).opNorm_le
    (by have := R.add_le_add S.opNorm_nonneg T.opNorm_nonneg; rw [R.zero_add] at this; exact this)
    fun x => by
      change Y.norm (Y.add (S.toFun x) (T.toFun x)) ≤ _
      rw [R.right_distrib]
      exact R.le_trans (Y.norm_add_le _ _) (R.add_le_add (S.norm_apply_le x) (T.norm_apply_le x))
  complete := fun f hf => by
    -- Pointwise Cauchy in Y
    have hpt : ∀ x : X.carrier, ∃ y : Y.carrier, Y.Tendsto (fun n => (f n).toFun x) y := by
      intro x
      apply Y.complete (fun n => (f n).toFun x)
      intro ε hε
      have hxpos : 0 < X.norm x + 1 :=
        R.lt_of_le_of_lt (X.norm_nonneg x) (by have := R.add_lt_add_left R.zero_lt_one (X.norm x); rw [R.add_zero] at this; exact this)
      obtain ⟨N, hN⟩ := hf (ε / (X.norm x + 1)) (R.div_pos hε hxpos)
      refine ⟨N, fun m n hm hn => ?_⟩
      have h1 := (BLin.add (f m) (BLin.neg (f n))).norm_apply_le x
      change Y.norm (Y.add ((f m).toFun x) (Y.neg ((f n).toFun x))) ≤ _ at h1
      have h2 := R.mul_le_mul_of_nonneg_left
        (by have := R.add_le_add_left R.zero_lt_one.1 (X.norm x); rw [R.add_zero] at this; exact this)
        (BLin.add (f m) (BLin.neg (f n))).opNorm_nonneg
      have h3 := R.mul_pos (R.sub_pos.mpr (hN m n hm hn)) hxpos
      rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.div_mul_cancel (R.ne_of_gt hxpos),
          ← R.sub_eq_add_neg] at h3
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) (R.sub_pos.mp h3)
    let Lfun : X.carrier → Y.carrier := fun x => Classical.choose (hpt x)
    have hL : ∀ x, Y.Tendsto (fun n => (f n).toFun x) (Lfun x) := fun x => Classical.choose_spec (hpt x)
    -- Boundedness of (f n).opNorm
    obtain ⟨N0, hN0⟩ := hf 1 R.zero_lt_one
    have hL_add : ∀ x y, Lfun (X.add x y) = Y.add (Lfun x) (Lfun y) := by
      intro x y
      apply Y.tendsto_unique (hL (X.add x y))
      intro ε hε
      obtain ⟨N1, hN1⟩ := hL x (ε / 2) (R.half_pos hε)
      obtain ⟨N2, hN2⟩ := hL y (ε / 2) (R.half_pos hε)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      dsimp only
      rw [(f n).map_add]
      have hsub : Y.sub (Y.add ((f n).toFun x) ((f n).toFun y)) (Y.add (Lfun x) (Lfun y)) =
          Y.add (Y.sub ((f n).toFun x) (Lfun x)) (Y.sub ((f n).toFun y) (Lfun y)) := by
        unfold BanachSpace.sub
        rw [Y.neg_eq_neg_one_smul, Y.smul_add, ← Y.neg_eq_neg_one_smul, ← Y.neg_eq_neg_one_smul,
            Y.add_assoc, ← Y.add_assoc ((f n).toFun y), Y.add_comm ((f n).toFun y),
            Y.add_assoc (Y.neg (Lfun x)), ← Y.add_assoc]
      rw [hsub]
      have hsum := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
        (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
      rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt (Y.norm_add_le _ _) hsum
    have hL_smul : ∀ c x, Lfun (X.smul c x) = Y.smul c (Lfun x) := by
      intro c x
      apply Y.tendsto_unique (hL (X.smul c x))
      intro ε hε
      have hcpos : 0 < R.abs c + 1 :=
        R.lt_of_le_of_lt (R.abs_nonneg c) (by have := R.add_lt_add_left R.zero_lt_one (R.abs c); rw [R.add_zero] at this; exact this)
      obtain ⟨N1, hN1⟩ := hL x (ε / (R.abs c + 1)) (R.div_pos hε hcpos)
      refine ⟨N1, fun n hn => ?_⟩
      dsimp only
      rw [(f n).map_smul]
      have hsub : Y.sub (Y.smul c ((f n).toFun x)) (Y.smul c (Lfun x)) =
          Y.smul c (Y.sub ((f n).toFun x) (Lfun x)) := by
        unfold BanachSpace.sub; rw [Y.smul_add, Y.smul_neg]
      rw [hsub, Y.norm_smul]
      have h1 := R.mul_le_mul_of_nonneg_right
        (by have := R.add_le_add_left R.zero_lt_one.1 (R.abs c); rw [R.add_zero] at this; exact this)
        (Y.norm_nonneg (Y.sub ((f n).toFun x) (Lfun x)))
      have h2 := R.mul_pos hcpos (R.sub_pos.mpr (hN1 n hn))
      rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
          R.mul_comm (R.abs c + 1) (ε / (R.abs c + 1)), R.div_mul_cancel (R.ne_of_gt hcpos),
          ← R.sub_eq_add_neg] at h2
      exact R.lt_of_le_of_lt h1 (R.sub_pos.mp h2)
    have hL_bdd : ∀ x, Y.norm (Lfun x) ≤ ((f N0).opNorm + 1) * X.norm x := by
      intro x
      apply R.le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨N1, hN1⟩ := hL x ε hε
      let n := Nat.max N0 N1
      have htri := Y.norm_add_le (Y.sub (Lfun x) ((f n).toFun x)) ((f n).toFun x)
      have heq : Y.add (Y.sub (Lfun x) ((f n).toFun x)) ((f n).toFun x) = Lfun x := by
        unfold BanachSpace.sub; rw [Y.add_assoc, Y.neg_add_cancel, Y.add_zero]
      rw [heq, Y.norm_sub_comm] at htri
      have hfn : Y.norm ((f n).toFun x) ≤ ((f N0).opNorm + 1) * X.norm x := by
        have hfn_sub : Y.norm ((f n).toFun x) ≤ Y.norm (Y.sub ((f n).toFun x) ((f N0).toFun x)) + Y.norm ((f N0).toFun x) := by
          have h : (f n).toFun x = Y.add (Y.sub ((f n).toFun x) ((f N0).toFun x)) ((f N0).toFun x) := by
            unfold BanachSpace.sub; rw [Y.add_assoc, Y.neg_add_cancel, Y.add_zero]
          conv => lhs; rw [h]
          exact Y.norm_add_le _ _
        have hdiff := (BLin.add (f n) (BLin.neg (f N0))).norm_apply_le x
        have hlt := hN0 n N0 (Nat.le_max_left _ _) (Nat.le_refl N0)
        have hdiff2 : Y.norm (Y.sub ((f n).toFun x) ((f N0).toFun x)) ≤ 1 * X.norm x :=
          R.le_trans hdiff (R.mul_le_mul_of_nonneg_right hlt.1 (X.norm_nonneg x))
        rw [R.right_distrib, R.add_comm ((f N0).opNorm * X.norm x)]
        exact R.le_trans hfn_sub (R.add_le_add hdiff2 ((f N0).norm_apply_le x))
      rw [R.add_comm _ ε]
      exact R.le_trans htri (R.add_le_add (hN1 n (Nat.le_max_right _ _)).1 hfn)
    let L : BLin X Y := ⟨Lfun, hL_add, hL_smul, ⟨(f N0).opNorm + 1,
      by have := R.add_le_add (f N0).opNorm_nonneg R.zero_lt_one.1; rw [R.zero_add] at this; exact this,
      hL_bdd⟩⟩
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hf (ε / 2) (R.half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hle : (BLin.add (f n) (BLin.neg L)).opNorm ≤ ε / 2 := by
      apply (BLin.add (f n) (BLin.neg L)).opNorm_le (R.half_pos hε).1
      intro x
      change Y.norm (Y.sub ((f n).toFun x) (Lfun x)) ≤ (ε / 2) * X.norm x
      apply R.le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨N1, hN1⟩ := hL x δ hδ
      let m := Nat.max N N1
      have htri := Y.norm_sub_le ((f n).toFun x) ((f m).toFun x) (Lfun x)
      have h1 := (BLin.add (f n) (BLin.neg (f m))).norm_apply_le x
      have h2 : (BLin.add (f n) (BLin.neg (f m))).opNorm ≤ ε / 2 :=
        (hN n m hn (Nat.le_max_left _ _)).1
      have h3 : Y.norm (Y.sub ((f n).toFun x) ((f m).toFun x)) ≤ (ε / 2) * X.norm x :=
        R.le_trans h1 (R.mul_le_mul_of_nonneg_right h2 (X.norm_nonneg x))
      have h4 := (hN1 m (Nat.le_max_right _ _)).1
      exact R.le_trans htri (R.add_le_add h3 h4)
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hle hlt

end BLin

-- Dual Space X*
noncomputable abbrev Dual (X : BanachSpace) : BanachSpace := BLin.Space X R_Banach

-- Finite-Rank Operators F(X, Y)
def IsFiniteRank {X Y : BanachSpace} (T : BLin X Y) : Prop :=
  ∃ (m : Nat) (fs : Nat → BLin X R_Banach) (ys : Nat → Y.carrier),
    ∀ x : X.carrier, T.toFun x = Y.finSum (fun k => Y.smul ((fs k).toFun x) (ys k)) m

-- ============================================================================
-- SECTION 3: ZORN'S LEMMA AND HAHN-BANACH THEOREM
-- ============================================================================

section Zorn

private def IsChain {α : Type} (le : α → α → Prop) (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → le x y ∨ le y x

theorem zorn_lemma {α : Type} (le : α → α → Prop)
    (hrefl : ∀ x, le x x)
    (htrans : ∀ {x y z}, le x y → le y z → le x z)
    (hantisymm : ∀ {x y}, le x y → le y x → x = y)
    (hub : ∀ C : α → Prop, IsChain le C → ∃ u : α, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  let lt : α → α → Prop := fun x y => le x y ∧ x ≠ y
  apply Classical.byContradiction; intro hno_max
  -- For every element x, there exists a strictly larger element
  have hstrict : ∀ x : α, ∃ y : α, lt x y := by
    intro x
    apply Classical.byContradiction; intro h
    apply hno_max; refine ⟨x, fun y hy => ?_⟩
    apply Classical.byContradiction; intro hne
    exact h ⟨y, hy, fun heq => hne heq.symm⟩
  -- For every chain C, choose a strict upper bound g C
  let g : (α → Prop) → α := fun C =>
    if hC : IsChain le C then
      let u := Classical.choose (hub C hC)
      Classical.choose (hstrict u)
    else Classical.choose (hub (fun _ => False) (fun _ _ h => False.elim h))
  have hg_gt : ∀ C : α → Prop, IsChain le C → ∀ x, C x → lt x (g C) := by
    intro C hC x hx
    unfold g; simp only [hC, ↓reduceDIte]
    let u := Classical.choose (hub C hC)
    have hu : ∀ y, C y → le y u := Classical.choose_spec (hub C hC)
    have hgu : lt u (Classical.choose (hstrict u)) := Classical.choose_spec (hstrict u)
    refine ⟨htrans (hu x hx) hgu.1, fun heq => hgu.2 ?_⟩
    exact hantisymm hgu.1 (heq ▸ hu x hx)
  -- Initial segment of A strictly below x
  let seg : (α → Prop) → α → (α → Prop) := fun A x y => A y ∧ lt y x
  -- Conforming chain: A is a chain, well-founded on lt, and ∀ x ∈ A, x = g (seg A x)
  let Conforming : (α → Prop) → Prop := fun A =>
    IsChain le A ∧
    (∀ S : α → Prop, (∀ x, S x → A x) → (∃ x, S x) → ∃ m, S m ∧ ∀ y, S y → le m y) ∧
    (∀ x, A x → x = g (seg A x))
  -- Helper: initial segment predicate
  let InitSeg : (α → Prop) → (α → Prop) → Prop := fun A B =>
    (∀ x, A x → B x) ∧ (∀ x y, B x → A y → le x y → A x)
  -- Key lemma: any two conforming chains are comparable by InitSeg
  have hcomp : ∀ A B : α → Prop, Conforming A → Conforming B → InitSeg A B ∨ InitSeg B A := by
    intro A B ⟨hAc, hAwf, hAg⟩ ⟨hBc, hBwf, hBg⟩
    -- Let D = { x | A x ∧ B x ∧ seg A x = seg B x }
    -- Actually, look at the first element where A and B differ!
    let I : α → Prop := fun x => A x ∧ B x ∧ ∀ y, lt y x → (A y ↔ B y)
    have hI_segA : InitSeg I A := by
      refine ⟨fun x hx => hx.1, fun x y hAx hIy hxy => ?_⟩
      by_cases heq : x = y
      · subst heq; exact hIy
      · have hlt : lt x y := ⟨hxy, heq⟩
        have hBx : B x := (hIy.2.2 x hlt).mp hAx
        refine ⟨hAx, hBx, fun z hzx => hIy.2.2 z ⟨htrans hzx.1 hlt.1, fun hzy => ?_⟩⟩
        subst hzy; exact hzx.2 (hantisymm hzx.1 hlt.1)
    have hI_segB : InitSeg I B := by
      refine ⟨fun x hx => hx.2.1, fun x y hBx hIy hxy => ?_⟩
      by_cases heq : x = y
      · subst heq; exact hIy
      · have hlt : lt x y := ⟨hxy, heq⟩
        have hAx : A x := (hIy.2.2 x hlt).mpr hBx
        refine ⟨hAx, hBx, fun z hzx => hIy.2.2 z ⟨htrans hzx.1 hlt.1, fun hzy => ?_⟩⟩
        subst hzy; exact hzx.2 (hantisymm hzx.1 hlt.1)
    -- If A \ I is empty, A = I, so InitSeg A B!
    by_cases hA : ∀ x, A x → I x
    · left
      refine ⟨fun x hx => (hA x hx).2.1, fun x y hBx hAy hxy => ?_⟩
      exact (hI_segB.2 x y hBx (hA y hAy) hxy).1
    · by_cases hB : ∀ x, B x → I x
      · right
        refine ⟨fun x hx => (hB x hx).1, fun x y hAx hBy hxy => ?_⟩
        exact (hI_segA.2 x y hAx (hB y hBy) hxy).2.1
      · -- Both A \ I and B \ I are nonempty; take their least elements a0, b0
        have hAne : ∃ x, A x ∧ ¬I x := by
          apply Classical.byContradiction; intro h
          apply hA; intro x hx; apply Classical.byContradiction; intro hni
          exact h ⟨x, hx, hni⟩
        have hBne : ∃ x, B x ∧ ¬I x := by
          apply Classical.byContradiction; intro h
          apply hB; intro x hx; apply Classical.byContradiction; intro hni
          exact h ⟨x, hx, hni⟩
        obtain ⟨a0, ⟨ha0A, ha0nI⟩, ha0min⟩ := hAwf (fun x => A x ∧ ¬I x) (fun _ h => h.1) hAne
        obtain ⟨b0, ⟨hb0B, hb0nI⟩, hb0min⟩ := hBwf (fun x => B x ∧ ¬I x) (fun _ h => h.1) hBne
        -- Show seg A a0 = I and seg B b0 = I!
        have hsegA : seg A a0 = I := by
          funext y; apply propext; constructor
          · intro ⟨hyA, hylt⟩
            apply Classical.byContradiction; intro hynI
            have hle := ha0min y ⟨hyA, hynI⟩
            exact hylt.2 (hantisymm hylt.1 hle)
          · intro hyI
            refine ⟨hyI.1, ?_⟩
            rcases hAc y a0 hyI.1 ha0A with hle | hle
            · refine ⟨hle, fun heq => ha0nI (heq ▸ hyI)⟩
            · exact absurd (hI_segA.2 a0 y ha0A hyI hle) ha0nI
        have hsegB : seg B b0 = I := by
          funext y; apply propext; constructor
          · intro ⟨hyB, hylt⟩
            apply Classical.byContradiction; intro hynI
            have hle := hb0min y ⟨hyB, hynI⟩
            exact hylt.2 (hantisymm hylt.1 hle)
          · intro hyI
            refine ⟨hyI.2.1, ?_⟩
            rcases hBc y b0 hyI.2.1 hb0B with hle | hle
            · refine ⟨hle, fun heq => hb0nI (heq ▸ hyI)⟩
            · exact absurd (hI_segB.2 b0 y hb0B hyI hle) hb0nI
        -- Therefore a0 = g (seg A a0) = g I = g (seg B b0) = b0!
        have heq : a0 = b0 := by rw [hAg a0 ha0A, hsegA, ← hsegB, ← hBg b0 hb0B]
        -- Then a0 ∈ I, contradiction!
        have ha0I : I a0 := by
          refine ⟨ha0A, heq ▸ hb0B, fun y hlt => ?_⟩
          constructor
          · intro hyA
            have hyI : I y := by rw [← hsegA]; exact ⟨hyA, hlt⟩
            exact hyI.2.1
          · intro hyB
            have hyI : I y := by rw [← hsegB]; exact ⟨hyB, heq ▸ hlt⟩
            exact hyI.1
        exact absurd ha0I ha0nI
  -- Define U = union of all conforming chains
  let U : α → Prop := fun x => ∃ A, Conforming A ∧ A x
  have hU_chain : IsChain le U := by
    intro x y ⟨A, hA, hxA⟩ ⟨B, hB, hyB⟩
    rcases hcomp A B hA hB with ⟨hAB, _⟩ | ⟨hBA, _⟩
    · exact hB.1 x y (hAB x hxA) hyB
    · exact hA.1 x y hxA (hBA y hyB)
  have hU_seg : ∀ A, Conforming A → InitSeg A U := by
    intro A hA
    refine ⟨fun x hx => ⟨A, hA, hx⟩, fun x y ⟨B, hB, hxB⟩ hyA hxy => ?_⟩
    rcases hcomp A B hA hB with ⟨_, hAseg⟩ | ⟨hBA, _⟩
    · exact hAseg x y hxB hyA hxy
    · exact hBA x hxB
  have hU_conf : Conforming U := by
    refine ⟨hU_chain, ?_, ?_⟩
    · intro S hSU ⟨x0, hx0S⟩
      obtain ⟨A, hA, hx0A⟩ := hSU x0 hx0S
      obtain ⟨m, ⟨hmS, hmA⟩, hmin⟩ := hA.2.1 (fun x => S x ∧ A x) (fun _ h => h.2) ⟨x0, hx0S, hx0A⟩
      refine ⟨m, hmS, fun y hyS => ?_⟩
      rcases hU_chain m y (hSU m hmS) (hSU y hyS) with hle | hle
      · exact hle
      · have hyA : A y := (hU_seg A hA).2 y m (hSU y hyS) hmA hle
        exact hmin y ⟨hyS, hyA⟩
    · intro x ⟨A, hA, hxA⟩
      have hseg : seg U x = seg A x := by
        funext y; apply propext; constructor
        · intro ⟨hyU, hylt⟩
          exact ⟨(hU_seg A hA).2 y x hyU hxA hylt.1, hylt⟩
        · intro ⟨hyA, hylt⟩
          exact ⟨⟨A, hA, hyA⟩, hylt⟩
      rw [hseg]; exact hA.2.2 x hxA
  -- Now let U' = U ∪ {g U}
  let u := g U
  have hu_gt : ∀ x, U x → lt x u := hg_gt U hU_chain
  have hu_notU : ¬U u := fun hu => (hu_gt u hu).2 rfl
  let U' : α → Prop := fun x => U x ∨ x = u
  have hU'_conf : Conforming U' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hx hy
      rcases hx with hxU | rfl <;> rcases hy with hyU | rfl
      · exact hU_chain x y hxU hyU
      · exact Or.inl (hu_gt x hxU).1
      · exact Or.inr (hu_gt y hyU).1
      · exact Or.inl (hrefl u)
    · intro S hSU' ⟨x0, hx0S⟩
      by_cases hU : ∃ x, S x ∧ U x
      · obtain ⟨m, ⟨hmS, hmU⟩, hmin⟩ := hU_conf.2.1 (fun x => S x ∧ U x) (fun _ h => h.2) hU
        refine ⟨m, hmS, fun y hyS => ?_⟩
        rcases hSU' y hyS with hyU | rfl
        · exact hmin y ⟨hyS, hyU⟩
        · exact (hu_gt m hmU).1
      · refine ⟨u, ?_, fun y hyS => ?_⟩
        · rcases hSU' x0 hx0S with hx0U | rfl
          · exact absurd ⟨x0, hx0S, hx0U⟩ hU
          · exact hx0S
        · rcases hSU' y hyS with hyU | rfl
          · exact absurd ⟨y, hyS, hyU⟩ hU
          · exact hrefl u
    · intro x hx
      rcases hx with hxU | rfl
      · have hseg : seg U' x = seg U x := by
          funext y; apply propext; constructor
          · intro ⟨hyU', hylt⟩
            rcases hyU' with hyU | rfl
            · exact ⟨hyU, hylt⟩
            · have := hantisymm (hu_gt x hxU).1 hylt.1
              exact absurd this.symm hylt.2
          · intro ⟨hyU, hylt⟩; exact ⟨Or.inl hyU, hylt⟩
        rw [hseg]; exact hU_conf.2.2 x hxU
      · have hseg : seg U' u = U := by
          funext y; apply propext; constructor
          · intro ⟨hyU', hylt⟩
            rcases hyU' with hyU | rfl
            · exact hyU
            · exact absurd rfl hylt.2
          · intro hyU; exact ⟨Or.inl hyU, hu_gt y hyU⟩
        rw [hseg]
  -- Then u ∈ U' ⊆ U, contradiction!
  exact hu_notU ⟨U', hU'_conf, Or.inr rfl⟩

end Zorn

-- Analytic Hahn-Banach Theorem for a BanachSpace V
structure Subspace (V : BanachSpace) where
  mem : V.carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (V.add x y)
  smul_mem : ∀ c {x}, mem x → mem (V.smul c x)

theorem hahn_banach (V : BanachSpace) (p : V.carrier → R)
    (hp_add : ∀ x y, p (V.add x y) ≤ p x + p y)
    (hp_smul : ∀ c, 0 ≤ c → ∀ x, p (V.smul c x) = c * p x)
    (W : Subspace V) (f0 : V.carrier → R)
    (hf0_add : ∀ x y, W.mem x → W.mem y → f0 (V.add x y) = f0 x + f0 y)
    (hf0_smul : ∀ c x, W.mem x → f0 (V.smul c x) = c * f0 x)
    (hf0_le : ∀ x, W.mem x → f0 x ≤ p x) :
    ∃ f : V.carrier → R,
      (∀ x y, f (V.add x y) = f x + f y) ∧
      (∀ c x, f (V.smul c x) = c * f x) ∧
      (∀ x, W.mem x → f x = f0 x) ∧
      (∀ x, f x ≤ p x) := by
  -- Structure of partial extensions
  let Ext := { pair : Subspace V × (V.carrier → R) //
    (∀ x, W.mem x → pair.1.mem x) ∧
    (∀ x, W.mem x → pair.2 x = f0 x) ∧
    (∀ x y, pair.1.mem x → pair.1.mem y → pair.2 (V.add x y) = pair.2 x + pair.2 y) ∧
    (∀ c x, pair.1.mem x → pair.2 (V.smul c x) = c * pair.2 x) ∧
    (∀ x, pair.1.mem x → pair.2 x ≤ p x) }
  let leExt : Ext → Ext → Prop := fun e1 e2 =>
    (∀ x, e1.1.1.mem x → e2.1.1.mem x) ∧
    (∀ x, e1.1.1.mem x → e2.1.2 x = e1.1.2 x) ∧
    -- Canonicalize outside domain to 0 so antisymmetry holds!
    True
  -- Better: store functions on the subtype, OR force f x = 0 for ¬U.mem x!
  let Ext0 := { e : Ext // ∀ x, ¬e.1.1.mem x → e.1.2 x = 0 }
  let le0 : Ext0 → Ext0 → Prop := fun a b =>
    (∀ x, a.1.1.1.mem x → b.1.1.1.mem x) ∧
    (∀ x, a.1.1.1.mem x → b.1.1.2 x = a.1.1.2 x)
  have hbase : Ext0 :=
    ⟨⟨⟨W, fun x => if W.mem x then f0 x else 0⟩,
      fun _ h => h,
      fun x hx => by dsimp only; simp only [hx, ↓reduceIte],
      fun x y hx hy => by
        dsimp only at hx hy ⊢
        simp only [hx, hy, W.add_mem hx hy, ↓reduceIte]; exact hf0_add x y hx hy,
      fun c x hx => by
        dsimp only at hx ⊢
        simp only [hx, W.smul_mem c hx, ↓reduceIte]; exact hf0_smul c x hx,
      fun x hx => by
        dsimp only at hx ⊢
        simp only [hx, ↓reduceIte]; exact hf0_le x hx⟩,
     fun x hx => by
       dsimp only at hx ⊢
       rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]⟩
  have hmax : ∃ m : Ext0, ∀ e : Ext0, le0 m e → e = m := by
    apply zorn_lemma le0
    · intro a; exact ⟨fun _ h => h, fun _ _ => rfl⟩
    · intro a b c hab hbc
      exact ⟨fun x hx => hbc.1 x (hab.1 x hx), fun x hx => by rw [hbc.2 x (hab.1 x hx), hab.2 x hx]⟩
    · intro a b hab hba
      have hmem : a.1.1.1.mem = b.1.1.1.mem :=
        funext fun x => propext ⟨hab.1 x, hba.1 x⟩
      have hU : a.1.1.1 = b.1.1.1 := by
        cases a1 : a.1.1.1; cases b1 : b.1.1.1
        rw [a1, b1] at hmem; dsimp only at hmem; subst hmem; rfl
      have hfun : a.1.1.2 = b.1.1.2 := by
        funext x
        by_cases hx : a.1.1.1.mem x
        · exact (hab.2 x hx).symm
        · have hx' : ¬b.1.1.1.mem x := hU ▸ hx
          rw [a.2 x hx, b.2 x hx']
      cases a with | mk a1 a2 =>
      cases b with | mk b1 b2 =>
      cases a1 with | mk a11 a12 =>
      cases b1 with | mk b11 b12 =>
      cases a11 with | mk aU af =>
      cases b11 with | mk bU bf =>
      dsimp only at hU hfun; subst hU; subst hfun; rfl
    · intro C hC
      by_cases hCne : ∃ e, C e
      · let Umem : V.carrier → Prop := fun x => ∃ e, C e ∧ e.1.1.1.mem x
        have hU0 : Umem V.zero := by
          obtain ⟨e0, he0⟩ := hCne; exact ⟨e0, he0, e0.1.1.1.zero_mem⟩
        have hUadd : ∀ {x y}, Umem x → Umem y → Umem (V.add x y) := by
          intro x y ⟨e1, h1, hx1⟩ ⟨e2, h2, hy2⟩
          rcases hC e1 e2 h1 h2 with hle | hle
          · exact ⟨e2, h2, e2.1.1.1.add_mem (hle.1 x hx1) hy2⟩
          · exact ⟨e1, h1, e1.1.1.1.add_mem hx1 (hle.1 y hy2)⟩
        have hUsmul : ∀ c {x}, Umem x → Umem (V.smul c x) := by
          intro c x ⟨e1, h1, hx1⟩; exact ⟨e1, h1, e1.1.1.1.smul_mem c hx1⟩
        let U : Subspace V := ⟨Umem, hU0, hUadd, hUsmul⟩
        let fU : V.carrier → R := fun x =>
          if h : Umem x then (Classical.choose h).1.1.2 x else 0
        have hfU_eq : ∀ e, C e → ∀ x, e.1.1.1.mem x → fU x = e.1.1.2 x := by
          intro e he x hx
          have hUx : Umem x := ⟨e, he, hx⟩
          unfold fU; simp only [hUx, ↓reduceDIte]
          let e' := Classical.choose hUx
          have he' := Classical.choose_spec hUx
          rcases hC e e' he he'.1 with hle | hle
          · exact hle.2 x hx
          · exact (hle.2 x he'.2).symm
        let u : Ext0 :=
          ⟨⟨⟨U, fU⟩,
            fun x hx => by obtain ⟨e0, he0⟩ := hCne; exact ⟨e0, he0, e0.1.2.1 x hx⟩,
            fun x hx => by
              dsimp only; obtain ⟨e0, he0⟩ := hCne
              rw [hfU_eq e0 he0 x (e0.1.2.1 x hx)]; exact e0.1.2.2.1 x hx,
            fun x y ⟨e1, h1, hx1⟩ ⟨e2, h2, hy2⟩ => by
              dsimp only
              rcases hC e1 e2 h1 h2 with hle | hle
              · rw [hfU_eq e2 h2 (V.add x y) (e2.1.1.1.add_mem (hle.1 x hx1) hy2),
                    hfU_eq e2 h2 x (hle.1 x hx1), hfU_eq e2 h2 y hy2]
                exact e2.1.2.2.2.1 x y (hle.1 x hx1) hy2
              · rw [hfU_eq e1 h1 (V.add x y) (e1.1.1.1.add_mem hx1 (hle.1 y hy2)),
                    hfU_eq e1 h1 x hx1, hfU_eq e1 h1 y (hle.1 y hy2)]
                exact e1.1.2.2.2.1 x y hx1 (hle.1 y hy2),
            fun c x ⟨e1, h1, hx1⟩ => by
              dsimp only
              rw [hfU_eq e1 h1 (V.smul c x) (e1.1.1.1.smul_mem c hx1), hfU_eq e1 h1 x hx1]
              exact e1.1.2.2.2.2.1 c x hx1,
            fun x ⟨e1, h1, hx1⟩ => by
              dsimp only
              rw [hfU_eq e1 h1 x hx1]; exact e1.1.2.2.2.2.2 x hx1⟩,
           fun x hx => by
             change (if h : Umem x then (Classical.choose h).1.1.2 x else 0) = 0
             have hnot : ¬Umem x := hx
             rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]⟩
        exact ⟨u, fun e he => ⟨fun x hx => ⟨e, he, hx⟩, fun x hx => hfU_eq e he x hx⟩⟩
      · exact ⟨hbase, fun e he => absurd ⟨e, he⟩ hCne⟩
  obtain ⟨m, hm_max⟩ := hmax
  let U := m.1.1.1
  let f := m.1.1.2
  have hf_add : ∀ x y, U.mem x → U.mem y → f (V.add x y) = f x + f y := m.1.2.2.2.1
  have hf_smul : ∀ c x, U.mem x → f (V.smul c x) = c * f x := m.1.2.2.2.2.1
  have hf_le : ∀ x, U.mem x → f x ≤ p x := m.1.2.2.2.2.2
  -- Show U.mem v0 for ALL v0 : V.carrier!
  have hfull : ∀ v0 : V.carrier, U.mem v0 := by
    intro v0
    apply Classical.byContradiction; intro hv0
    -- α := sSup { f u - p (u - v0) | U.mem u }
    let S : R → Prop := fun r => ∃ u, U.mem u ∧ f u - p (V.sub u v0) = r
    have hSne : ∃ r, S r := ⟨f V.zero - p (V.sub V.zero v0), V.zero, U.zero_mem, rfl⟩
    have hpair : ∀ u1 u2, U.mem u1 → U.mem u2 →
        f u1 - p (V.sub u1 v0) ≤ p (V.add u2 v0) - f u2 := by
      intro u1 u2 h1 h2
      have hsum : V.add u1 u2 = V.add (V.sub u1 v0) (V.add u2 v0) := by
        unfold BanachSpace.sub
        rw [V.add_assoc, ← V.add_assoc (V.neg v0), V.add_comm (V.neg v0) u2,
            V.add_assoc u2, V.neg_add_cancel, V.add_zero]
      have hle : f u1 + f u2 ≤ p (V.sub u1 v0) + p (V.add u2 v0) := by
        rw [← hf_add u1 u2 h1 h2]
        exact R.le_trans (hf_le _ (U.add_mem h1 h2)) (hsum ▸ hp_add _ _)
      have hsub := R.sub_nonneg.mpr hle
      have heq : (p (V.sub u1 v0) + p (V.add u2 v0)) - (f u1 + f u2) =
          (p (V.add u2 v0) - f u2) - (f u1 - p (V.sub u1 v0)) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.neg_add, R.neg_add, R.neg_neg,
            R.add_comm (p (V.sub u1 v0)) (p (V.add u2 v0)), R.add_assoc (p (V.add u2 v0)),
            R.add_comm (p (V.sub u1 v0)) (-f u1 + -f u2), R.add_assoc (-f u1),
            R.add_comm (-f u1) (-f u2 + p (V.sub u1 v0)), R.add_assoc (-f u2),
            ← R.add_assoc (p (V.add u2 v0)), R.add_comm (p (V.sub u1 v0)) (-f u1)]
      rw [heq] at hsub; exact R.sub_nonneg.mp hsub
    have hSbdd : ∃ B, ∀ r, S r → r ≤ B := by
      refine ⟨p (V.add V.zero v0) - f V.zero, ?_⟩
      rintro _ ⟨u1, h1, rfl⟩
      exact hpair u1 V.zero h1 U.zero_mem
    let α := R.sSup S
    have hα_lo : ∀ u, U.mem u → f u - p (V.sub u v0) ≤ α := fun u hu => R.le_sSup hSbdd ⟨u, hu, rfl⟩
    have hα_hi : ∀ u, U.mem u → α ≤ p (V.add u v0) - f u := by
      intro u hu
      apply R.sSup_le hSne
      rintro _ ⟨u1, h1, rfl⟩
      exact hpair u1 u h1 hu
    -- Define extended subspace U' = { u + t • v0 | U.mem u, t : R }
    let U'mem : V.carrier → Prop := fun x => ∃ u t, U.mem u ∧ x = V.add u (V.smul t v0)
    have huniq : ∀ u1 u2 t1 t2, U.mem u1 → U.mem u2 →
        V.add u1 (V.smul t1 v0) = V.add u2 (V.smul t2 v0) → u1 = u2 ∧ t1 = t2 := by
      intro u1 u2 t1 t2 h1 h2 heq
      have ht : t1 = t2 := by
        apply Classical.byContradiction; intro hne
        have hdiff : t1 - t2 ≠ 0 := fun h => hne (R.eq_of_sub_eq_zero h)
        have hsub : V.smul (t1 - t2) v0 = V.sub u2 u1 := by
          have ha := congrArg (fun z => V.add (V.neg u1) z) heq
          rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at ha
          have hb := congrArg (fun z => V.add z (V.neg (V.smul t2 v0))) ha
          rw [V.add_assoc (V.neg u1), V.add_assoc u2, V.add_neg_cancel, V.add_zero,
              V.add_comm (V.neg u1) u2] at hb
          rw [R.sub_eq_add_neg, V.add_smul, V.neg_smul]; exact hb
        have hv0_mem : U.mem v0 := by
          have h1' : v0 = V.smul (R.inv (t1 - t2)) (V.sub u2 u1) := by
            rw [← hsub, ← V.mul_smul, R.inv_mul_cancel hdiff, V.one_smul]
          rw [h1']
          exact U.smul_mem _ (U.add_mem h2 (by rw [V.neg_eq_neg_one_smul]; exact U.smul_mem _ h1))
        exact hv0 hv0_mem
      subst ht
      have h' := congrArg (fun z => V.add z (V.neg (V.smul t1 v0))) heq
      rw [V.add_assoc, V.add_neg_cancel, V.add_zero, V.add_assoc, V.add_neg_cancel, V.add_zero] at h'
      exact ⟨h', rfl⟩
    have hU'_add : ∀ {x y}, U'mem x → U'mem y → U'mem (V.add x y) := by
      rintro x y ⟨u1, t1, h1, rfl⟩ ⟨u2, t2, h2, rfl⟩
      exact ⟨V.add u1 u2, t1 + t2, U.add_mem h1 h2, by
        rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v0),
            V.add_comm (V.smul t1 v0) u2, V.add_assoc u2, ← V.add_assoc]⟩
    have hU'_smul : ∀ c {x}, U'mem x → U'mem (V.smul c x) := by
      rintro c x ⟨u, t, hu, rfl⟩
      exact ⟨V.smul c u, c * t, U.smul_mem c hu, by rw [V.smul_add, V.mul_smul]⟩
    let U' : Subspace V :=
      ⟨U'mem, ⟨V.zero, 0, U.zero_mem, by rw [V.zero_smul, V.add_zero]⟩, hU'_add, hU'_smul⟩
    let f' : V.carrier → R := fun x =>
      if h : U'mem x then
        let u := Classical.choose h
        let t := Classical.choose (Classical.choose_spec h)
        f u + t * α
      else 0
    have hf'_eval : ∀ u t, U.mem u → f' (V.add u (V.smul t v0)) = f u + t * α := by
      intro u t hu
      have hmem : U'mem (V.add u (V.smul t v0)) := ⟨u, t, hu, rfl⟩
      unfold f'; simp only [hmem, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec hmem)
      obtain ⟨hu_eq, ht_eq⟩ := huniq _ u _ t hspec.1 hu hspec.2.symm
      congr 1
      · exact congrArg f hu_eq
      · exact congrArg (fun b => b * α) ht_eq
    have hf'_le : ∀ x, U'mem x → f' x ≤ p x := by
      rintro x ⟨u, t, hu, rfl⟩
      rw [hf'_eval u t hu]
      by_cases ht0 : t = 0
      · subst ht0; rw [R.zero_mul, R.add_zero, V.zero_smul, V.add_zero]; exact hf_le u hu
      · by_cases htpos : 0 < t
        · -- f u + t * α = t * (f (u/t) + α) ≤ t * p (u/t + v0) = p (u + t v0)
          let u1 := V.smul (R.inv t) u
          have hu1 : U.mem u1 := U.smul_mem _ hu
          have h1 := hα_hi u1 hu1
          have h2 := R.add_le_add_left h1 (f u1)
          rw [R.sub_eq_add_neg, R.add_comm (p (V.add u1 v0)), ← R.add_assoc,
              R.add_neg_cancel, R.zero_add] at h2
          have h3 := R.mul_le_mul_of_nonneg_left h2 htpos.1
          rw [R.left_distrib, ← hf_smul t u1 hu1, ← hp_smul t htpos.1, V.smul_add,
              ← V.mul_smul, R.mul_inv_cancel (R.ne_of_gt htpos), V.one_smul] at h3
          exact h3
        · -- t < 0, let s = -t > 0
          have hspos : 0 < -t := by
            have hlt := R.not_lt_iff_le.mp htpos
            have hne : -t ≠ 0 := fun h => ht0 (by rw [← R.neg_neg t, h, R.neg_zero])
            exact ⟨by have := R.neg_le_neg hlt; rw [R.neg_zero] at this; exact this, fun h => hne h.symm⟩
          let u1 := V.smul (R.inv (-t)) u
          have hu1 : U.mem u1 := U.smul_mem _ hu
          have h1 := hα_lo u1 hu1
          -- f u1 - α ≤ p (u1 - v0)
          have h2 : f u1 + (-α) ≤ p (V.sub u1 v0) := by
            have ha := R.sub_nonneg.mpr h1
            have heq : α - (f u1 - p (V.sub u1 v0)) = p (V.sub u1 v0) - (f u1 + (-α)) := by
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_add,
                  R.neg_neg, R.neg_neg, R.add_comm α (-f u1 + p (V.sub u1 v0)),
                  R.add_assoc (-f u1), R.add_comm (p (V.sub u1 v0)) α, ← R.add_assoc (-f u1),
                  R.add_comm (-f u1 + α), R.add_comm (-f u1) α]
            rw [heq] at ha; exact R.sub_nonneg.mp ha
          have h3 := R.mul_le_mul_of_nonneg_left h2 hspos.1
          rw [R.left_distrib, ← hf_smul (-t) u1 hu1, ← hp_smul (-t) hspos.1] at h3
          have hlhs : V.smul (-t) u1 = u := by
            dsimp [u1]; rw [← V.mul_smul, R.mul_inv_cancel (R.ne_of_gt hspos), V.one_smul]
          have hmul_a : (-t) * (-α) = t * α := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
          have hrhs : V.smul (-t) (V.sub u1 v0) = V.add u (V.smul t v0) := by
            unfold BanachSpace.sub
            rw [V.smul_add, hlhs, V.smul_neg, ← V.neg_smul, R.neg_neg]
          rw [hlhs, hmul_a, hrhs] at h3; exact h3
    have hm'_add : ∀ x y, U'.mem x → U'.mem y → f' (V.add x y) = f' x + f' y := by
      rintro x y ⟨u1, t1, h1, rfl⟩ ⟨u2, t2, h2, rfl⟩
      have hsum : V.add (V.add u1 (V.smul t1 v0)) (V.add u2 (V.smul t2 v0)) =
          V.add (V.add u1 u2) (V.smul (t1 + t2) v0) := by
        rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v0),
            V.add_comm (V.smul t1 v0) u2, V.add_assoc u2, ← V.add_assoc]
      rw [hsum, hf'_eval (V.add u1 u2) (t1 + t2) (U.add_mem h1 h2),
          hf'_eval u1 t1 h1, hf'_eval u2 t2 h2, hf_add u1 u2 h1 h2, R.right_distrib]
      rw [R.add_assoc, ← R.add_assoc (f u2), R.add_comm (f u2) (t1 * α),
          R.add_assoc (t1 * α), ← R.add_assoc]
    have hm'_smul : ∀ c x, U'.mem x → f' (V.smul c x) = c * f' x := by
      rintro c x ⟨u, t, hu, rfl⟩
      rw [V.smul_add, ← V.mul_smul, hf'_eval (V.smul c u) (c * t) (U.smul_mem c hu),
          hf'_eval u t hu, hf_smul c u hu, R.left_distrib, R.mul_assoc]
    let m' : Ext0 :=
      ⟨⟨⟨U', f'⟩,
        fun x hx => ⟨x, 0, m.1.2.1 x hx, by rw [V.zero_smul, V.add_zero]⟩,
        fun x hx => by
          dsimp only
          have h := hf'_eval x 0 (m.1.2.1 x hx)
          rw [V.zero_smul, V.add_zero, R.zero_mul, R.add_zero] at h
          rw [h]; exact m.1.2.2.1 x hx,
        hm'_add, hm'_smul, hf'_le⟩,
       fun x hx => by
         change (if h : U'mem x then _ else 0) = 0
         have hnot : ¬U'mem x := hx
         rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]⟩
    have hle_m : le0 m m' :=
      ⟨fun x hx => ⟨x, 0, hx, by rw [V.zero_smul, V.add_zero]⟩,
       fun x hx => by
         have h := hf'_eval x 0 hx
         rw [V.zero_smul, V.add_zero, R.zero_mul, R.add_zero] at h
         exact h⟩
    have heq : m' = m := hm_max m' hle_m
    have hv0_in : U'mem v0 := ⟨V.zero, 1, U.zero_mem, by rw [V.one_smul, V.zero_add]⟩
    have hv0_U : U.mem v0 := by
      have : m'.1.1.1.mem v0 := hv0_in
      rw [heq] at this; exact this
    exact hv0 hv0_U
  exact ⟨f, fun x y => hf_add x y (hfull x) (hfull y),
            fun c x => hf_smul c x (hfull x),
            m.1.2.2.1,
            fun x => hf_le x (hfull x)⟩

-- Corollary HB1: Separation of a point v0 from a subspace W by a seminorm p
theorem hahn_banach_sep (V : BanachSpace) (W : Subspace V)
    (p : V.carrier → R)
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_add : ∀ x y, p (V.add x y) ≤ p x + p y)
    (hp_smul : ∀ c x, p (V.smul c x) = R.abs c * p x)
    (v0 : V.carrier) (δ : R) (hδ : 0 < δ)
    (hdist : ∀ w, W.mem w → δ ≤ p (V.sub v0 w)) :
    ∃ Φ : V.carrier → R,
      (∀ x y, Φ (V.add x y) = Φ x + Φ y) ∧
      (∀ c x, Φ (V.smul c x) = c * Φ x) ∧
      (∀ w, W.mem w → Φ w = 0) ∧
      Φ v0 = 1 ∧
      (∀ x, R.abs (Φ x) ≤ (1 / δ) * p x) := by
  let q : V.carrier → R := fun x => (1 / δ) * p x
  have h1δ_pos : 0 < 1 / δ := R.div_pos R.zero_lt_one hδ
  have hq_add : ∀ x y, q (V.add x y) ≤ q x + q y := fun x y => by
    dsimp [q]; rw [← R.left_distrib]; exact R.mul_le_mul_of_nonneg_left (hp_add x y) h1δ_pos.1
  have hq_smul : ∀ c, 0 ≤ c → ∀ x, q (V.smul c x) = c * q x := fun c hc x => by
    dsimp [q]; rw [hp_smul, R.abs_of_nonneg hc, R.mul_left_comm]
  -- Subspace W1 = W + R v0
  let W1mem : V.carrier → Prop := fun x => ∃ w t, W.mem w ∧ x = V.add w (V.smul t v0)
  have hv0_notW : ¬W.mem v0 := by
    intro h
    have h1 := hdist v0 h
    have h0 : V.sub v0 v0 = V.zero := V.add_neg_cancel v0
    have hp0 : p V.zero = 0 := by
      have := hp_smul 0 V.zero; rw [V.zero_smul, R.abs_zero, R.zero_mul] at this; exact this
    rw [h0, hp0] at h1
    exact (R.lt_iff_le_not_le.mp hδ).2 h1
  have huniq : ∀ w1 w2 t1 t2, W.mem w1 → W.mem w2 →
      V.add w1 (V.smul t1 v0) = V.add w2 (V.smul t2 v0) → t1 = t2 := by
    intro w1 w2 t1 t2 h1 h2 heq
    apply Classical.byContradiction; intro hne
    have hdiff : t1 - t2 ≠ 0 := fun h => hne (R.eq_of_sub_eq_zero h)
    have hsub : V.smul (t1 - t2) v0 = V.sub w2 w1 := by
      have ha := congrArg (fun z => V.add (V.neg w1) z) heq
      rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at ha
      have hb := congrArg (fun z => V.add z (V.neg (V.smul t2 v0))) ha
      rw [V.add_assoc (V.neg w1), V.add_assoc w2, V.add_neg_cancel, V.add_zero,
          V.add_comm (V.neg w1) w2] at hb
      rw [R.sub_eq_add_neg, V.add_smul, V.neg_smul]; exact hb
    have hv0_in : W.mem v0 := by
      have h' : v0 = V.smul (R.inv (t1 - t2)) (V.sub w2 w1) := by
        rw [← hsub, ← V.mul_smul, R.inv_mul_cancel hdiff, V.one_smul]
      rw [h']
      exact W.smul_mem _ (W.add_mem h2 (by rw [V.neg_eq_neg_one_smul]; exact W.smul_mem _ h1))
    exact hv0_notW hv0_in
  let W1 : Subspace V :=
    ⟨W1mem,
     ⟨V.zero, 0, W.zero_mem, by rw [V.zero_smul, V.add_zero]⟩,
     fun {_ _} ⟨w1, t1, h1, hx⟩ ⟨w2, t2, h2, hy⟩ =>
       ⟨V.add w1 w2, t1 + t2, W.add_mem h1 h2, by
         rw [hx, hy, V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v0),
             V.add_comm (V.smul t1 v0) w2, V.add_assoc w2, ← V.add_assoc]⟩,
     fun c {_} ⟨w, t, hw, hx⟩ =>
       ⟨V.smul c w, c * t, W.smul_mem c hw, by rw [hx, V.smul_add, V.mul_smul]⟩⟩
  let f0 : V.carrier → R := fun x =>
    if h : W1mem x then Classical.choose (Classical.choose_spec h) else 0
  have hf0_eval : ∀ w t, W.mem w → f0 (V.add w (V.smul t v0)) = t := by
    intro w t hw
    have hmem : W1mem (V.add w (V.smul t v0)) := ⟨w, t, hw, rfl⟩
    unfold f0; simp only [hmem, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec hmem)
    exact huniq _ w _ t hspec.1 hw hspec.2.symm
  have hf0_le : ∀ x, W1mem x → f0 x ≤ q x := by
    rintro x ⟨w, t, hw, rfl⟩
    rw [hf0_eval w t hw]
    by_cases ht0 : t = 0
    · subst ht0; exact R.mul_nonneg h1δ_pos.1 (hp_nonneg _)
    · have hne : t ≠ 0 := ht0
      have habs_p : 0 < R.abs t := ⟨R.abs_nonneg t, fun h => hne (R.abs_eq_zero.mp h.symm)⟩
      let w' := V.smul (-(R.inv t)) w
      have hw' : W.mem w' := W.smul_mem _ hw
      have heq : V.add w (V.smul t v0) = V.smul t (V.sub v0 w') := by
        unfold BanachSpace.sub
        dsimp [w']
        rw [V.smul_add, V.smul_neg, V.neg_eq_neg_one_smul, ← V.mul_smul, ← V.mul_smul,
            R.mul_neg, R.neg_mul, R.one_mul, R.neg_mul, R.neg_neg,
            R.mul_inv_cancel hne, V.one_smul, V.add_comm]
      have hge : R.abs t * δ ≤ p (V.add w (V.smul t v0)) := by
        rw [heq, hp_smul]
        exact R.mul_le_mul_of_nonneg_left (hdist w' hw') (R.abs_nonneg t)
      have hmul := R.mul_le_mul_of_nonneg_left hge h1δ_pos.1
      have hlhs : (1 / δ) * (R.abs t * δ) = R.abs t := by
        change (1 * R.inv δ) * (R.abs t * δ) = R.abs t
        rw [R.one_mul, R.mul_left_comm, R.inv_mul_cancel (R.ne_of_gt hδ), R.mul_one]
      rw [hlhs] at hmul
      exact R.le_trans (R.le_abs t) hmul
  obtain ⟨Φ, hΦ_add, hΦ_smul, hΦ_eq, hΦ_le⟩ :=
    hahn_banach V q hq_add hq_smul W1 f0
      (fun x y ⟨w1, t1, h1, hx⟩ ⟨w2, t2, h2, hy⟩ => by
        subst hx; subst hy
        have hsum : V.add (V.add w1 (V.smul t1 v0)) (V.add w2 (V.smul t2 v0)) =
            V.add (V.add w1 w2) (V.smul (t1 + t2) v0) := by
          rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v0),
              V.add_comm (V.smul t1 v0) w2, V.add_assoc w2, ← V.add_assoc]
        rw [hsum, hf0_eval _ _ (W.add_mem h1 h2), hf0_eval _ _ h1, hf0_eval _ _ h2])
      (fun c x ⟨w, t, hw, hx⟩ => by
        subst hx
        rw [V.smul_add, ← V.mul_smul, hf0_eval _ _ (W.smul_mem c hw), hf0_eval _ _ hw])
      hf0_le
  refine ⟨Φ, hΦ_add, hΦ_smul, ?_, ?_, ?_⟩
  · intro w hw
    have hmem : W1mem w := ⟨w, 0, hw, by rw [V.zero_smul, V.add_zero]⟩
    rw [hΦ_eq w hmem]
    have h := hf0_eval w 0 hw; rw [V.zero_smul, V.add_zero] at h; exact h
  · have hmem : W1mem v0 := ⟨V.zero, 1, W.zero_mem, by rw [V.one_smul, V.zero_add]⟩
    rw [hΦ_eq v0 hmem]
    have h := hf0_eval V.zero 1 W.zero_mem; rw [V.one_smul, V.zero_add] at h; exact h
  · intro x
    rw [R.abs_le_iff]
    refine ⟨?_, hΦ_le x⟩
    have hneg := hΦ_le (V.neg x)
    rw [V.neg_eq_neg_one_smul, hΦ_smul, R.neg_mul, R.one_mul] at hneg
    have hq_neg : q (V.smul (-1) x) = q x := by
      dsimp [q]; rw [hp_smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]
    rw [hq_neg] at hneg
    have := R.neg_le_neg hneg; rw [R.neg_neg] at this; exact this

-- Corollary HB2: Normed Hahn-Banach extension to Dual Z
theorem hahn_banach_extend (Z : BanachSpace) (W : Subspace Z) (C : R) (hC : 0 ≤ C)
    (Φ0 : Z.carrier → R)
    (hΦ0_add : ∀ x y, W.mem x → W.mem y → Φ0 (Z.add x y) = Φ0 x + Φ0 y)
    (hΦ0_smul : ∀ c x, W.mem x → Φ0 (Z.smul c x) = c * Φ0 x)
    (hΦ0_bdd : ∀ w, W.mem w → R.abs (Φ0 w) ≤ C * Z.norm w) :
    ∃ Ψ : BLin Z R_Banach, (∀ w, W.mem w → Ψ.toFun w = Φ0 w) ∧ Ψ.opNorm ≤ C := by
  let p : Z.carrier → R := fun z => C * Z.norm z
  obtain ⟨f, hf_add, hf_smul, hf_eq, hf_le⟩ :=
    hahn_banach Z p
      (fun x y => by dsimp [p]; rw [← R.left_distrib]; exact R.mul_le_mul_of_nonneg_left (Z.norm_add_le x y) hC)
      (fun c hc x => by dsimp [p]; rw [Z.norm_smul, R.abs_of_nonneg hc, R.mul_left_comm])
      W Φ0 hΦ0_add hΦ0_smul (fun w hw => R.le_trans (R.le_abs _) (hΦ0_bdd w hw))
  have hf_abs : ∀ z, R.abs (f z) ≤ C * Z.norm z := by
    intro z; rw [R.abs_le_iff]; refine ⟨?_, hf_le z⟩
    have h1 := hf_le (Z.neg z)
    rw [Z.neg_eq_neg_one_smul, hf_smul, R.neg_mul, R.one_mul] at h1
    dsimp [p] at h1
    rw [Z.norm_smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul] at h1
    have := R.neg_le_neg h1; rw [R.neg_neg] at this; exact this
  let Ψ : BLin Z R_Banach := ⟨f, hf_add, hf_smul, ⟨C, hC, hf_abs⟩⟩
  exact ⟨Ψ, hf_eq, Ψ.opNorm_le hC hf_abs⟩

-- ============================================================================
-- SECTION 4: UNCONDITIONAL BASES, E-AP, q-AP, c_0(X), ℓ_q, (∑ ℓ_q)_{c_0}
-- ============================================================================

structure UncondBasisSpace where
  space : BanachSpace
  e : Nat → space.carrier
  eStar : Nat → BLin space R_Banach
  norm_e : ∀ n, space.norm (e n) = 1
  biorth : ∀ i j, (eStar i).toFun (e j) = if i = j then (1 : R) else (0 : R)
  expansion : ∀ x : space.carrier,
    space.HasSum (fun n => space.smul ((eStar n).toFun x) (e n)) x
  uncond : ∀ (a θ : Nat → R) (N : Nat), (∀ i, R.abs (θ i) ≤ 1) →
    space.norm (space.finSum (fun i => space.smul (θ i * a i) (e i)) N) ≤
    space.norm (space.finSum (fun i => space.smul (a i) (e i)) N)

-- Definition 11 of Kim & Zheng (2020): E(X), E-co, E-compact, E-AP
def IsESeq (E : UncondBasisSpace) (X : BanachSpace) (x : Nat → X.carrier) : Prop :=
  ∃ s : E.space.carrier, E.space.HasSum (fun n => E.space.smul (X.norm (x n)) (E.e n)) s

def E_co (E : UncondBasisSpace) (X : BanachSpace) (x : Nat → X.carrier) (y : X.carrier) : Prop :=
  ∃ eStar : BLin E.space R_Banach, eStar.opNorm ≤ 1 ∧
    X.HasSum (fun n => X.smul (eStar.toFun (E.e n)) (x n)) y

def IsECompact (E : UncondBasisSpace) (X : BanachSpace) (K : X.carrier → Prop) : Prop :=
  ∃ x : Nat → X.carrier, IsESeq E X x ∧ ∀ y, K y → E_co E X x y

def HasEAP (E : UncondBasisSpace) (X : BanachSpace) : Prop :=
  ∀ K : X.carrier → Prop, IsECompact E X K → ∀ ε : R, 0 < ε →
    ∃ S : BLin X X, IsFiniteRank S ∧ ∀ y, K y → X.norm (X.sub y (S.toFun y)) ≤ ε

-- Definition 10 of Kim & Zheng (2020): ℓ_q(X), q-co, q-compact, q-AP
def Is_lq_seq (q : R) (X : BanachSpace) (x : Nat → X.carrier) : Prop :=
  ∃ B : R, ∀ N : Nat, R.finSum (fun n => R.rpow (X.norm (x n)) q) N ≤ B

def q_co (q : R) (X : BanachSpace) (x : Nat → X.carrier) (y : X.carrier) : Prop :=
  ∃ α : Nat → R,
    (∀ N : Nat, R.finSum (fun n => R.rpow (R.abs (α n)) (q / (q - 1))) N ≤ 1) ∧
    X.HasSum (fun n => X.smul (α n) (x n)) y

def Is_qCompact (q : R) (X : BanachSpace) (K : X.carrier → Prop) : Prop :=
  ∃ x : Nat → X.carrier, Is_lq_seq q X x ∧ ∀ y, K y → q_co q X x y

def Has_qAP (q : R) (_hq : 1 < q) (X : BanachSpace) : Prop :=
  ∀ K : X.carrier → Prop, Is_qCompact q X K → ∀ ε : R, 0 < ε →
    ∃ S : BLin X X, IsFiniteRank S ∧ ∀ y, K y → X.norm (X.sub y (S.toFun y)) ≤ ε

-- Helper: coordinate functional of a normalized 1-unconditional basis has opNorm ≤ 1
theorem UncondBasisSpace.eStar_opNorm_le_one (E : UncondBasisSpace) (m : Nat) :
    (E.eStar m).opNorm ≤ 1 := by
  apply (E.eStar m).opNorm_le R.zero_lt_one.1
  intro x
  rw [R.one_mul]
  change R.abs ((E.eStar m).toFun x) ≤ E.space.norm x
  -- Take N = m + 1 and θ i = if i = m then 1 else 0; for any N > m:
  -- |eStar m x| = ‖eStar m x • e m‖ ≤ ‖finSum_{i<N} eStar i x • e i‖ → ‖x‖!
  apply R.le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N0, hN0⟩ := E.expansion x ε hε
  let N := Nat.max N0 (m + 1)
  have h1 : E.space.norm (E.space.finSum (fun i => E.space.smul ((if i = m then (1 : R) else 0) * (E.eStar i).toFun x) (E.e i)) N) ≤
      E.space.norm (E.space.finSum (fun i => E.space.smul ((E.eStar i).toFun x) (E.e i)) N) := by
    apply E.uncond (fun i => (E.eStar i).toFun x) (fun i => if i = m then 1 else 0) N
    intro i; split
    · rw [R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1
    · rw [R.abs_zero]; exact R.zero_lt_one.1
  have hlhs : E.space.finSum (fun i => E.space.smul ((if i = m then (1 : R) else 0) * (E.eStar i).toFun x) (E.e i)) N =
      E.space.smul ((E.eStar m).toFun x) (E.e m) := by
    have haux : ∀ L,
        E.space.finSum (fun i => E.space.smul ((if i = m then (1 : R) else 0) * (E.eStar i).toFun x) (E.e i)) L =
        if m < L then E.space.smul ((E.eStar m).toFun x) (E.e m) else E.space.zero := by
      intro L; induction L with
      | zero => rw [E.space.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]
      | succ L ih =>
        rw [E.space.finSum_succ, ih]
        by_cases hLm : L = m
        · subst hLm
          have h1' : ¬(L < L) := Nat.lt_irrefl L
          have h2' : L < L + 1 := Nat.lt_succ_self L
          simp only [h1', h2', ↓reduceIte, R.one_mul, E.space.zero_add]
        · have heq : (m < L) ↔ (m < L + 1) := by omega
          simp only [hLm, ↓reduceIte, R.zero_mul, E.space.zero_smul, E.space.add_zero, heq]
    have h := haux N
    have hmN : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right _ _)
    simp only [hmN, ↓reduceIte] at h
    exact h
  rw [hlhs, E.space.norm_smul, E.norm_e, R.mul_one] at h1
  have h2 := hN0 N (Nat.le_max_left _ _)
  have htri := E.space.norm_sub_norm_le (E.space.finSum (fun i => E.space.smul ((E.eStar i).toFun x) (E.e i)) N) x
  have h3 := R.le_trans (R.le_abs _) htri
  have h4 := R.le_trans h3 h2.1
  have h5 := R.add_le_add_right h4 (E.space.norm x)
  rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm ε] at h5
  exact R.le_trans h1 h5

-- ============================================================================
-- SECTION 4B: c_0(X) AS A BANACH SPACE, AND c_0 AS AN UncondBasisSpace
-- ============================================================================

structure c0Elem (X : BanachSpace) where
  seq : Nat → X.carrier
  tendsto_zero : R.Tendsto (fun n => X.norm (seq n)) 0

theorem c0Elem.ext {X : BanachSpace} {a b : c0Elem X} (h : ∀ n, a.seq n = b.seq n) : a = b := by
  cases a; cases b; congr; exact funext h

theorem c0Elem.bounded {X : BanachSpace} (a : c0Elem X) : ∃ B : R, ∀ n, X.norm (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.tendsto_zero 1 R.zero_lt_one
  have hfin : ∀ k : Nat, ∃ B : R, 0 ≤ B ∧ ∀ j, j < k → X.norm (a.seq j) ≤ B := by
    intro k; induction k with
    | zero => exact ⟨0, R.le_refl 0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      obtain ⟨B, hB0, hB⟩ := ih
      refine ⟨R.max B (X.norm (a.seq k)), ?_, fun j hj => ?_⟩
      · unfold R.max; split; exact X.norm_nonneg _; exact hB0
      · by_cases hjk : j = k
        · subst hjk; unfold R.max; split; exact R.le_refl _; exact (R.not_le_iff_lt.mp ‹_›).1
        · have h1 := hB j (by omega)
          unfold R.max; split; exact R.le_trans h1 ‹_›; exact h1
  obtain ⟨B, hB0, hB⟩ := hfin N
  refine ⟨R.max B 1, fun n => ?_⟩
  by_cases hn : n < N
  · have h1 := hB n hn
    unfold R.max; split; exact R.le_trans h1 ‹_›; exact h1
  · have hge : N ≤ n := by omega
    have h1 := hN n hge
    rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)] at h1
    unfold R.max; split; exact h1.1; exact R.le_trans h1.1 (R.not_le_iff_lt.mp ‹_›).1

noncomputable def c0Norm {X : BanachSpace} (a : c0Elem X) : R :=
  R.sSup (fun r => ∃ n : Nat, X.norm (a.seq n) = r)

theorem c0Norm_ge {X : BanachSpace} (a : c0Elem X) (n : Nat) : X.norm (a.seq n) ≤ c0Norm a := by
  obtain ⟨B, hB⟩ := a.bounded
  exact R.le_sSup ⟨B, fun _ ⟨k, hk⟩ => hk ▸ hB k⟩ ⟨n, rfl⟩

theorem c0Norm_le {X : BanachSpace} (a : c0Elem X) {B : R} (hB : ∀ n, X.norm (a.seq n) ≤ B) :
    c0Norm a ≤ B :=
  R.sSup_le ⟨X.norm (a.seq 0), 0, rfl⟩ fun _ ⟨k, hk⟩ => hk ▸ hB k

theorem c0Norm_nonneg {X : BanachSpace} (a : c0Elem X) : 0 ≤ c0Norm a :=
  R.le_trans (X.norm_nonneg (a.seq 0)) (c0Norm_ge a 0)

def c0Zero (X : BanachSpace) : c0Elem X :=
  ⟨fun _ => X.zero, fun ε hε => ⟨0, fun _ _ => by rw [X.norm_zero, R.sub_zero, R.abs_zero]; exact hε⟩⟩

def c0Add {X : BanachSpace} (a b : c0Elem X) : c0Elem X :=
  ⟨fun n => X.add (a.seq n) (b.seq n), fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.tendsto_zero (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.tendsto_zero (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)]
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)] at h1 h2
    have hsum := R.add_lt_add h1 h2; rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt (X.norm_add_le _ _) hsum⟩

def c0Neg {X : BanachSpace} (a : c0Elem X) : c0Elem X :=
  ⟨fun n => X.neg (a.seq n), fun ε hε => by
    obtain ⟨N, hN⟩ := a.tendsto_zero ε hε
    exact ⟨N, fun n hn => by dsimp only; rw [X.norm_neg]; exact hN n hn⟩⟩

def c0Smul {X : BanachSpace} (c : R) (a : c0Elem X) : c0Elem X :=
  ⟨fun n => X.smul c (a.seq n), fun ε hε => by
    have hcpos : 0 < R.abs c + 1 :=
      R.lt_of_le_of_lt (R.abs_nonneg c) (by have := R.add_lt_add_left R.zero_lt_one (R.abs c); rw [R.add_zero] at this; exact this)
    obtain ⟨N, hN⟩ := a.tendsto_zero (ε / (R.abs c + 1)) (R.div_pos hε hcpos)
    refine ⟨N, fun n hn => ?_⟩
    rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _), X.norm_smul]
    have h1 := hN n hn
    rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)] at h1
    have h2 := R.mul_le_mul_of_nonneg_right
      (by have := R.add_le_add_left R.zero_lt_one.1 (R.abs c); rw [R.add_zero] at this; exact this)
      (X.norm_nonneg (a.seq n))
    have h3 := R.mul_pos hcpos (R.sub_pos.mpr h1)
    rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
        R.mul_comm (R.abs c + 1) (ε / (R.abs c + 1)), R.div_mul_cancel (R.ne_of_gt hcpos),
        ← R.sub_eq_add_neg] at h3
    exact R.lt_of_le_of_lt h2 (R.sub_pos.mp h3)⟩

noncomputable abbrev c0_Banach (X : BanachSpace) : BanachSpace where
  carrier := c0Elem X
  zero := c0Zero X
  add := c0Add
  neg := c0Neg
  smul := c0Smul
  norm := c0Norm
  add_comm := fun a b => c0Elem.ext fun n => X.add_comm _ _
  add_assoc := fun a b c => c0Elem.ext fun n => X.add_assoc _ _ _
  zero_add := fun a => c0Elem.ext fun n => X.zero_add _
  add_neg_cancel := fun a => c0Elem.ext fun n => X.add_neg_cancel _
  smul_add := fun c a b => c0Elem.ext fun n => X.smul_add _ _ _
  add_smul := fun a b x => c0Elem.ext fun n => X.add_smul _ _ _
  mul_smul := fun a b x => c0Elem.ext fun n => X.mul_smul _ _ _
  one_smul := fun a => c0Elem.ext fun n => X.one_smul _
  norm_nonneg := c0Norm_nonneg
  norm_eq_zero := fun a => by
    constructor
    · intro h
      apply c0Elem.ext; intro n
      have h1 := c0Norm_ge a n; rw [h] at h1
      exact (X.norm_eq_zero _).mp (R.le_antisymm h1 (X.norm_nonneg _))
    · intro h; subst h
      apply R.le_antisymm _ (c0Norm_nonneg _)
      exact c0Norm_le _ fun _ => by dsimp [c0Zero]; rw [X.norm_zero]; exact R.le_refl 0
  norm_smul := fun c a => by
    apply R.le_antisymm
    · apply c0Norm_le; intro n
      dsimp [c0Smul]; rw [X.norm_smul]
      exact R.mul_le_mul_of_nonneg_left (c0Norm_ge a n) (R.abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        have h0 : R.abs 0 * c0Norm a = 0 := by rw [R.abs_zero, R.zero_mul]
        rw [h0]; exact c0Norm_nonneg _
      · have hcp : 0 < R.abs c := ⟨R.abs_nonneg c, fun h => hc (R.abs_eq_zero.mp h.symm)⟩
        have h1 : c0Norm a ≤ R.inv (R.abs c) * c0Norm (c0Smul c a) := by
          apply c0Norm_le; intro n
          have hge := c0Norm_ge (c0Smul c a) n
          dsimp [c0Smul] at hge; rw [X.norm_smul] at hge
          have hmul := R.mul_le_mul_of_nonneg_left hge (R.inv_pos hcp).1
          rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hcp), R.one_mul] at hmul
          exact hmul
        have hmul := R.mul_le_mul_of_nonneg_left h1 hcp.1
        rw [← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hcp), R.one_mul] at hmul
        exact hmul
  norm_add_le := fun a b => c0Norm_le _ fun n =>
    R.le_trans (X.norm_add_le _ _) (R.add_le_add (c0Norm_ge a n) (c0Norm_ge b n))
  complete := fun f hf => by
    have hcoord : ∀ k : Nat, ∃ y : X.carrier, X.Tendsto (fun n => (f n).seq k) y := by
      intro k; apply X.complete (fun n => (f n).seq k)
      intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
      refine ⟨N, fun m n hm hn => R.lt_of_le_of_lt (c0Norm_ge (c0Add (f m) (c0Neg (f n))) k) (hN m n hm hn)⟩
    let Lseq : Nat → X.carrier := fun k => Classical.choose (hcoord k)
    have hL : ∀ k, X.Tendsto (fun n => (f n).seq k) (Lseq k) := fun k => Classical.choose_spec (hcoord k)
    have hL_null : R.Tendsto (fun k => X.norm (Lseq k)) 0 := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := hf (ε / 3) (R.div_pos hε (by change R.ofRat 0 < R.ofRat 3; rw [R.ofRat_lt]; grind))
      obtain ⟨K, hK⟩ := (f N1).tendsto_zero (ε / 3) (R.div_pos hε (by change R.ofRat 0 < R.ofRat 3; rw [R.ofRat_lt]; grind))
      refine ⟨K, fun k hk => ?_⟩
      rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)]
      obtain ⟨N2, hN2⟩ := hL k (ε / 3) (R.div_pos hε (by change R.ofRat 0 < R.ofRat 3; rw [R.ofRat_lt]; grind))
      let n := Nat.max N1 N2
      have h1 := hN2 n (Nat.le_max_right _ _)
      have h2 : X.norm (X.sub ((f n).seq k) ((f N1).seq k)) < ε / 3 :=
        R.lt_of_le_of_lt (c0Norm_ge (c0Add (f n) (c0Neg (f N1))) k) (hN1 n N1 (Nat.le_max_left _ _) (Nat.le_refl N1))
      have h3 := hK k hk; rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)] at h3
      have htri1 : X.norm (Lseq k) ≤ X.norm (X.sub (Lseq k) ((f n).seq k)) + X.norm ((f n).seq k) := by
        have h : Lseq k = X.add (X.sub (Lseq k) ((f n).seq k)) ((f n).seq k) := by
          unfold BanachSpace.sub; rw [X.add_assoc, X.neg_add_cancel, X.add_zero]
        conv => lhs; rw [h]
        exact X.norm_add_le _ _
      have htri2 : X.norm ((f n).seq k) ≤ X.norm (X.sub ((f n).seq k) ((f N1).seq k)) + X.norm ((f N1).seq k) := by
        have h : (f n).seq k = X.add (X.sub ((f n).seq k) ((f N1).seq k)) ((f N1).seq k) := by
          unfold BanachSpace.sub; rw [X.add_assoc, X.neg_add_cancel, X.add_zero]
        conv => lhs; rw [h]
        exact X.norm_add_le _ _
      rw [X.norm_sub_comm] at htri1
      have hsum : ε / 3 + (ε / 3 + ε / 3) = ε := by
        change ε * R.inv 3 + (ε * R.inv 3 + ε * R.inv 3) = ε
        rw [← R.left_distrib, ← R.left_distrib]
        have h3' : R.inv 3 + (R.inv 3 + R.inv 3) = 1 := by
          have h3eq : (1 + (1 + 1) : R) = 3 := by
            change R.ofRat 1 + (R.ofRat 1 + R.ofRat 1) = R.ofRat 3
            rw [← R.ofRat_add, ← R.ofRat_add]; congr 1; grind
          have h3pos : (0 : R) < 3 := by change R.ofRat 0 < R.ofRat 3; rw [R.ofRat_lt]; grind
          rw [← R.one_mul (R.inv 3), ← R.right_distrib, ← R.right_distrib, h3eq,
              R.mul_inv_cancel (R.ne_of_gt h3pos)]
        rw [h3', R.mul_one]
      rw [← hsum]
      exact R.lt_of_le_of_lt (R.le_trans htri1 (R.add_le_add_left htri2 _)) (R.add_lt_add h1 (R.add_lt_add h2 h3))
    let L : c0Elem X := ⟨Lseq, hL_null⟩
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hf (ε / 2) (R.half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hle : c0Norm (c0Add (f n) (c0Neg L)) ≤ ε / 2 := by
      apply c0Norm_le; intro k
      change X.norm (X.sub ((f n).seq k) (Lseq k)) ≤ ε / 2
      apply R.le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨N1, hN1⟩ := hL k δ hδ
      let m := Nat.max N N1
      have htri := X.norm_sub_le ((f n).seq k) ((f m).seq k) (Lseq k)
      have h1 : X.norm (X.sub ((f n).seq k) ((f m).seq k)) ≤ ε / 2 :=
        R.le_trans (c0Norm_ge (c0Add (f n) (c0Neg (f m))) k) (hN n m hn (Nat.le_max_left _ _)).1
      exact R.le_trans htri (R.add_le_add h1 (hN1 m (Nat.le_max_right _ _)).1)
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hle hlt

-- Canonical basis vector δ_n(x) in c_0(X)
def c0Delta (X : BanachSpace) (n : Nat) (x : X.carrier) : c0Elem X where
  seq := fun k => if k = n then x else X.zero
  tendsto_zero := fun ε hε => ⟨n + 1, fun k hk => by
    have hne : k ≠ n := by omega
    simp only [hne, ↓reduceIte, X.norm_zero, R.sub_zero, R.abs_zero]; exact hε⟩

-- c_0 as an UncondBasisSpace
noncomputable def c0_space : UncondBasisSpace where
  space := c0_Banach R_Banach
  e := fun n => c0Delta R_Banach n 1
  eStar := fun n =>
    ⟨fun a => a.seq n, fun _ _ => rfl, fun _ _ => rfl,
     ⟨1, R.zero_lt_one.1, fun a => by rw [R.one_mul]; exact c0Norm_ge a n⟩⟩
  norm_e := fun n => by
    apply R.le_antisymm
    · apply c0Norm_le; intro k; dsimp [c0Delta]; split
      · change R.abs 1 ≤ 1; rw [R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1
      · change R.abs 0 ≤ 1; rw [R.abs_zero]; exact R.zero_lt_one.1
    · have h := c0Norm_ge (c0Delta R_Banach n 1) n
      dsimp [c0Delta] at h; simp only [↓reduceIte] at h
      change R.abs 1 ≤ _ at h; rw [R.abs_of_nonneg R.zero_lt_one.1] at h; exact h
  biorth := fun i j => by
    dsimp [c0Delta]
  expansion := fun a ε hε => by
    obtain ⟨N, hN⟩ := a.tendsto_zero (ε / 2) (R.half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hseq : ∀ m k, ((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (a.seq i) (c0Delta R_Banach i 1)) m).seq k =
        if k < m then a.seq k else 0 := by
      intro m k; induction m with
      | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      | succ m ih =>
        rw [(c0_Banach R_Banach).finSum_succ]
        change _ + (a.seq m * if k = m then 1 else 0) = _
        rw [ih]
        by_cases hkm : k = m
        · subst hkm
          have h1 : ¬(k < k) := Nat.lt_irrefl k
          have h2 : k < k + 1 := Nat.lt_succ_self k
          simp only [h1, h2, ↓reduceIte, R.mul_one, R.zero_add]
        · have heq : (k < m) ↔ (k < m + 1) := by omega
          simp only [hkm, ↓reduceIte, R.mul_zero, R.add_zero, heq]
    have hle : c0Norm ((c0_Banach R_Banach).sub
        ((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (a.seq i) (c0Delta R_Banach i 1)) n) a) ≤ ε / 2 := by
      apply c0Norm_le; intro k
      change R.abs (((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (a.seq i) (c0Delta R_Banach i 1)) n).seq k + -a.seq k) ≤ ε / 2
      rw [hseq n k]
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceIte, R.add_neg_cancel, R.abs_zero]; exact (R.half_pos hε).1
      · simp only [hkn, ↓reduceIte, R.zero_add, R.abs_neg]
        have hkN : N ≤ k := by omega
        have h1 := hN k hkN
        change R.abs (R.abs (a.seq k) - 0) < ε / 2 at h1
        rw [R.sub_zero, R.abs_of_nonneg (R.abs_nonneg _)] at h1
        exact h1.1
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hle hlt
  uncond := fun a θ N hθ => by
    have hseq : ∀ (f : Nat → R) (M k : Nat),
        ((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (f i) (c0Delta R_Banach i 1)) M).seq k =
        if k < M then f k else 0 := by
      intro f M k; induction M with
      | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      | succ M ih =>
        rw [(c0_Banach R_Banach).finSum_succ]
        change _ + (f M * if k = M then 1 else 0) = _
        rw [ih]
        by_cases hkM : k = M
        · subst hkM
          have h1 : ¬(k < k) := Nat.lt_irrefl k
          have h2 : k < k + 1 := Nat.lt_succ_self k
          simp only [h1, h2, ↓reduceIte, R.mul_one, R.zero_add]
        · have heq : (k < M) ↔ (k < M + 1) := by omega
          simp only [hkM, ↓reduceIte, R.mul_zero, R.add_zero, heq]
    apply c0Norm_le; intro k
    change R.abs (((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (θ i * a i) (c0Delta R_Banach i 1)) N).seq k) ≤ _
    rw [hseq (fun i => θ i * a i) N k]
    by_cases hkN : k < N
    · simp only [hkN, ↓reduceIte, R.abs_mul]
      have h1 : R.abs (θ k) * R.abs (a k) ≤ R.abs (a k) := by
        have := R.mul_le_mul_of_nonneg_right (hθ k) (R.abs_nonneg (a k)); rw [R.one_mul] at this; exact this
      have h2 := c0Norm_ge ((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (a i) (c0Delta R_Banach i 1)) N) k
      change R.abs (((c0_Banach R_Banach).finSum (fun i => (c0_Banach R_Banach).smul (a i) (c0Delta R_Banach i 1)) N).seq k) ≤ _ at h2
      rw [hseq a N k] at h2; simp only [hkN, ↓reduceIte] at h2
      exact R.le_trans h1 h2
    · simp only [hkN, ↓reduceIte, R.abs_zero]; exact c0Norm_nonneg _

-- ============================================================================
-- SECTION 4C: ℓ_q AND (∑ F_k)_{c_0}, IN PARTICULAR (∑ ℓ_q)_{c_0}
-- ============================================================================

structure lqElem (q : R) where
  seq : Nat → R
  summable : ∃ B : R, ∀ N : Nat, R.finSum (fun n => R.rpow (R.abs (seq n)) q) N ≤ B

theorem lqElem.ext {q : R} {a b : lqElem q} (h : ∀ n, a.seq n = b.seq n) : a = b := by
  cases a; cases b; congr; exact funext h

noncomputable def lqSumSup {q : R} (a : lqElem q) : R :=
  R.sSup (fun r => ∃ N : Nat, R.finSum (fun n => R.rpow (R.abs (a.seq n)) q) N = r)

theorem lqSumSup_nonneg {q : R} (a : lqElem q) : 0 ≤ lqSumSup a := by
  obtain ⟨B, hB⟩ := a.summable
  exact R.le_sSup ⟨B, fun _ ⟨N, hN⟩ => hN ▸ hB N⟩ ⟨0, rfl⟩

theorem lqFinSum_le_sup {q : R} (a : lqElem q) (N : Nat) :
    R.finSum (fun n => R.rpow (R.abs (a.seq n)) q) N ≤ lqSumSup a := by
  obtain ⟨B, hB⟩ := a.summable
  exact R.le_sSup ⟨B, fun _ ⟨M, hM⟩ => hM ▸ hB M⟩ ⟨N, rfl⟩

theorem lqSumSup_le {q : R} (a : lqElem q) {B : R}
    (hB : ∀ N, R.finSum (fun n => R.rpow (R.abs (a.seq n)) q) N ≤ B) : lqSumSup a ≤ B :=
  R.sSup_le ⟨0, 0, rfl⟩ fun _ ⟨N, hN⟩ => hN ▸ hB N

noncomputable def lqNorm {q : R} (a : lqElem q) : R := R.rpow (lqSumSup a) (1 / q)

theorem lqNorm_nonneg {q : R} (a : lqElem q) : 0 ≤ lqNorm a := R.rpow_nonneg _ _

theorem lqNorm_pow {q : R} (hq : 1 < q) (a : lqElem q) : R.rpow (lqNorm a) q = lqSumSup a := by
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  unfold lqNorm
  rw [R.rpow_rpow (lqSumSup_nonneg a)]
  have h1 : (1 / q) * q = 1 := by
    change (1 * R.inv q) * q = 1; rw [R.one_mul, R.inv_mul_cancel (R.ne_of_gt hq0)]
  rw [h1, R.rpow_one_right (lqSumSup_nonneg a)]

theorem lq_coord_le_norm {q : R} (hq : 1 < q) (a : lqElem q) (k : Nat) :
    R.abs (a.seq k) ≤ lqNorm a := by
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  have hterm : R.rpow (R.abs (a.seq k)) q ≤ R.finSum (fun n => R.rpow (R.abs (a.seq n)) q) (k + 1) := by
    rw [R.finSum_succ]
    have hnn := R.finSum_nonneg (fun n => R.rpow_nonneg (R.abs (a.seq n)) q) k
    have := R.add_le_add_right hnn (R.rpow (R.abs (a.seq k)) q)
    rw [R.zero_add] at this; exact this
  have hle := R.le_trans hterm (lqFinSum_le_sup a (k + 1))
  have hmono := R.rpow_mono_left (R.rpow_nonneg _ _) hle (R.div_pos R.zero_lt_one hq0).1
  rw [R.rpow_rpow (R.abs_nonneg _)] at hmono
  have h1 : q * (1 / q) = 1 := by
    change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
  rw [h1, R.rpow_one_right (R.abs_nonneg _)] at hmono
  exact hmono

def lqZero (q : R) : lqElem q :=
  ⟨fun _ => 0, ⟨0, fun N => by
    have h : R.finSum (fun _ => R.rpow (R.abs 0) q) N = 0 := by
      induction N with
      | zero => rfl
      | succ N ih => rw [R.finSum_succ, ih, R.abs_zero, R.rpow_zero_left, R.zero_add]
    rw [h]; exact R.le_refl 0⟩⟩

noncomputable def lqAdd {q : R} (hq : 1 < q) (a b : lqElem q) : lqElem q :=
  ⟨fun n => a.seq n + b.seq n, by
    have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
    refine ⟨R.rpow (lqNorm a + lqNorm b) q, fun N => ?_⟩
    have h1 : R.finSum (fun n => R.rpow (R.abs (a.seq n + b.seq n)) q) N ≤
        R.finSum (fun n => R.rpow (R.abs (a.seq n) + R.abs (b.seq n)) q) N :=
      R.finSum_le_finSum (fun n => R.rpow_mono_left (R.abs_nonneg _) (R.abs_add _ _) hq0.1) N
    have hmink := R.minkowski_ineq hq (fun n => R.abs_nonneg (a.seq n)) (fun n => R.abs_nonneg (b.seq n)) N
    have h2 : R.rpow (R.finSum (fun n => R.rpow (R.abs (a.seq n) + R.abs (b.seq n)) q) N) (1 / q) ≤
        lqNorm a + lqNorm b := by
      have ha := R.rpow_mono_left (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N) (lqFinSum_le_sup a N) (R.div_pos R.zero_lt_one hq0).1
      have hb := R.rpow_mono_left (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N) (lqFinSum_le_sup b N) (R.div_pos R.zero_lt_one hq0).1
      exact R.le_trans hmink (R.add_le_add ha hb)
    have h3 := R.rpow_mono_left (R.rpow_nonneg _ _) h2 hq0.1
    rw [R.rpow_rpow (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N)] at h3
    have h1q : (1 / q) * q = 1 := by
      change (1 * R.inv q) * q = 1; rw [R.one_mul, R.inv_mul_cancel (R.ne_of_gt hq0)]
    rw [h1q, R.rpow_one_right (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N)] at h3
    exact R.le_trans h1 h3⟩

def lqNeg {q : R} (a : lqElem q) : lqElem q :=
  ⟨fun n => -a.seq n, by
    obtain ⟨B, hB⟩ := a.summable
    exact ⟨B, fun N => by
      have heq : (fun n => R.rpow (R.abs (-a.seq n)) q) = (fun n => R.rpow (R.abs (a.seq n)) q) :=
        funext fun n => by rw [R.abs_neg]
      rw [heq]; exact hB N⟩⟩

noncomputable def lqSmul {q : R} (c : R) (a : lqElem q) : lqElem q :=
  ⟨fun n => c * a.seq n, by
    obtain ⟨B, hB⟩ := a.summable
    refine ⟨R.rpow (R.abs c) q * B, fun N => ?_⟩
    have heq : (fun n => R.rpow (R.abs (c * a.seq n)) q) =
        (fun n => R.rpow (R.abs c) q * R.rpow (R.abs (a.seq n)) q) :=
      funext fun n => by rw [R.abs_mul, R.rpow_mul_left (R.abs_nonneg c) (R.abs_nonneg _)]
    rw [heq, R.finSum_mul_left]
    exact R.mul_le_mul_of_nonneg_left (hB N) (R.rpow_nonneg _ _)⟩

private theorem lqNorm_add_le {q : R} (hq : 1 < q) (a b : lqElem q) :
    lqNorm (lqAdd hq a b) ≤ lqNorm a + lqNorm b := by
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  have hsup : lqSumSup (lqAdd hq a b) ≤ R.rpow (lqNorm a + lqNorm b) q := by
    apply lqSumSup_le; intro N
    have h1 : R.finSum (fun n => R.rpow (R.abs (a.seq n + b.seq n)) q) N ≤
        R.finSum (fun n => R.rpow (R.abs (a.seq n) + R.abs (b.seq n)) q) N :=
      R.finSum_le_finSum (fun n => R.rpow_mono_left (R.abs_nonneg _) (R.abs_add _ _) hq0.1) N
    have hmink := R.minkowski_ineq hq (fun n => R.abs_nonneg (a.seq n)) (fun n => R.abs_nonneg (b.seq n)) N
    have h2 : R.rpow (R.finSum (fun n => R.rpow (R.abs (a.seq n) + R.abs (b.seq n)) q) N) (1 / q) ≤
        lqNorm a + lqNorm b :=
      R.le_trans hmink (R.add_le_add
        (R.rpow_mono_left (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N) (lqFinSum_le_sup a N) (R.div_pos R.zero_lt_one hq0).1)
        (R.rpow_mono_left (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N) (lqFinSum_le_sup b N) (R.div_pos R.zero_lt_one hq0).1))
    have h3 := R.rpow_mono_left (R.rpow_nonneg _ _) h2 hq0.1
    rw [R.rpow_rpow (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N)] at h3
    have h1q : (1 / q) * q = 1 := by
      change (1 * R.inv q) * q = 1; rw [R.one_mul, R.inv_mul_cancel (R.ne_of_gt hq0)]
    rw [h1q, R.rpow_one_right (R.finSum_nonneg (fun n => R.rpow_nonneg _ _) N)] at h3
    exact R.le_trans h1 h3
  unfold lqNorm
  have hnn : 0 ≤ lqNorm a + lqNorm b := by
    have := R.add_le_add (lqNorm_nonneg a) (lqNorm_nonneg b); rw [R.zero_add] at this; exact this
  have h4 := R.rpow_mono_left (lqSumSup_nonneg _) hsup (R.div_pos R.zero_lt_one hq0).1
  rw [R.rpow_rpow hnn] at h4
  have h1q : q * (1 / q) = 1 := by
    change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
  rw [h1q, R.rpow_one_right hnn] at h4
  exact h4

noncomputable def lq_Banach (q : R) (hq : 1 < q) : BanachSpace where
  carrier := lqElem q
  zero := lqZero q
  add := lqAdd hq
  neg := lqNeg
  smul := lqSmul
  norm := lqNorm
  add_comm := fun a b => lqElem.ext fun n => R.add_comm _ _
  add_assoc := fun a b c => lqElem.ext fun n => R.add_assoc _ _ _
  zero_add := fun a => lqElem.ext fun n => R.zero_add _
  add_neg_cancel := fun a => lqElem.ext fun n => R.add_neg_cancel _
  smul_add := fun c a b => lqElem.ext fun n => R.left_distrib _ _ _
  add_smul := fun a b x => lqElem.ext fun n => R.right_distrib _ _ _
  mul_smul := fun a b x => lqElem.ext fun n => R.mul_assoc _ _ _
  one_smul := fun a => lqElem.ext fun n => R.one_mul _
  norm_nonneg := lqNorm_nonneg
  norm_eq_zero := fun a => by
    constructor
    · intro h
      apply lqElem.ext; intro n
      have h1 := lq_coord_le_norm hq a n; rw [h] at h1
      exact R.abs_eq_zero.mp (R.le_antisymm h1 (R.abs_nonneg _))
    · intro h; subst h
      have hsup : lqSumSup (lqZero q) = 0 := by
        apply R.le_antisymm _ (lqSumSup_nonneg _)
        apply lqSumSup_le; intro N
        have hz : R.finSum (fun _ => R.rpow (R.abs 0) q) N = 0 := by
          induction N with
          | zero => rfl
          | succ N ih => rw [R.finSum_succ, ih, R.abs_zero, R.rpow_zero_left, R.zero_add]
        exact hz ▸ R.le_refl 0
      unfold lqNorm; rw [hsup, R.rpow_zero_left]
  norm_smul := fun c a => by
    have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
    have hsup : lqSumSup (lqSmul c a) = R.rpow (R.abs c) q * lqSumSup a := by
      have hfn : ∀ N, R.finSum (fun n => R.rpow (R.abs ((lqSmul c a).seq n)) q) N =
          R.rpow (R.abs c) q * R.finSum (fun n => R.rpow (R.abs (a.seq n)) q) N := by
        intro N; rw [← R.finSum_mul_left]; congr 1; funext n
        dsimp [lqSmul]; rw [R.abs_mul, R.rpow_mul_left (R.abs_nonneg c) (R.abs_nonneg _)]
      apply R.le_antisymm
      · apply lqSumSup_le; intro N; rw [hfn N]
        exact R.mul_le_mul_of_nonneg_left (lqFinSum_le_sup a N) (R.rpow_nonneg _ _)
      · by_cases hc : c = 0
        · subst hc; rw [R.abs_zero, R.rpow_zero_left, R.zero_mul]; exact lqSumSup_nonneg _
        · have hcp : 0 < R.rpow (R.abs c) q := R.rpow_pos ⟨R.abs_nonneg c, fun h => hc (R.abs_eq_zero.mp h.symm)⟩ q
          have h1 : lqSumSup a ≤ R.inv (R.rpow (R.abs c) q) * lqSumSup (lqSmul c a) := by
            apply lqSumSup_le; intro N
            have hle := lqFinSum_le_sup (lqSmul c a) N; rw [hfn N] at hle
            have hm := R.mul_le_mul_of_nonneg_left hle (R.inv_pos hcp).1
            rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hcp), R.one_mul] at hm
            exact hm
          have hm := R.mul_le_mul_of_nonneg_left h1 hcp.1
          rw [← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hcp), R.one_mul] at hm
          exact hm
    unfold lqNorm; rw [hsup, R.rpow_mul_left (R.rpow_nonneg _ _) (lqSumSup_nonneg a), R.rpow_rpow (R.abs_nonneg c)]
    have h1 : q * (1 / q) = 1 := by
      change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
    rw [h1, R.rpow_one_right (R.abs_nonneg c)]
  norm_add_le := lqNorm_add_le hq
  complete := fun f hf => by
    have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
    have hcoord : ∀ k : Nat, ∃ y : R, R.Tendsto (fun n => (f n).seq k) y := by
      intro k; apply R.cauchy_complete
      intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
      refine ⟨N, fun m n hm hn => R.lt_of_le_of_lt (lq_coord_le_norm hq (lqAdd hq (f m) (lqNeg (f n))) k) (hN m n hm hn)⟩
    let Lseq : Nat → R := fun k => Classical.choose (hcoord k)
    have hL : ∀ k, R.Tendsto (fun n => (f n).seq k) (Lseq k) := fun k => Classical.choose_spec (hcoord k)
    -- Helper: if finSum |(f m).seq i - (f n).seq i|^q K ≤ C for all m ≥ N, then finSum |(f n).seq i - Lseq i|^q K ≤ C
    have hfatou : ∀ (g : Nat → R) (C : R) (K : Nat),
        (∀ δ : R, 0 < δ → ∃ m : Nat, (∀ i, i < K → R.abs ((f m).seq i - Lseq i) < δ) ∧
          R.finSum (fun i => R.rpow (R.abs (g i - (f m).seq i)) q) K ≤ C) →
        R.finSum (fun i => R.rpow (R.abs (g i - Lseq i)) q) K ≤ C := by
      intro g C K happrox
      apply R.le_of_forall_pos_le_add
      intro ε hε
      -- Continuity of finSum (|g i - x|^q) via Minkowski!
      have hKpos : (0 : R) < R.ofNat (K + 1) := R.ofNat_pos (Nat.succ_pos K)
      -- Choose δ > 0 so that (C^{1/q} + K^{1/q} * δ)^q ≤ C + ε
      -- Simpler: use Minkowski on |g i - Lseq i| ≤ |g i - (f m).seq i| + |(f m).seq i - Lseq i|!
      have hC_nn : 0 ≤ C := by
        obtain ⟨m, _, hmC⟩ := happrox 1 R.zero_lt_one
        exact R.le_trans (R.finSum_nonneg (fun i => R.rpow_nonneg _ _) K) hmC
      -- Show (finSum |g - L|^q)^{1/q} ≤ C^{1/q} + δ for every δ > 0!
      have hroot : R.rpow (R.finSum (fun i => R.rpow (R.abs (g i - Lseq i)) q) K) (1 / q) ≤ R.rpow C (1 / q) := by
        apply R.le_of_forall_pos_le_add
        intro δ hδ
        let δ' := δ / R.rpow (R.ofNat (K + 1)) (1 / q)
        have hδ'pos : 0 < δ' := R.div_pos hδ (R.rpow_pos hKpos (1 / q))
        obtain ⟨m, hm_close, hm_C⟩ := happrox δ' hδ'pos
        have htri : R.finSum (fun i => R.rpow (R.abs (g i - Lseq i)) q) K ≤
            R.finSum (fun i => R.rpow (R.abs (g i - (f m).seq i) + R.abs ((f m).seq i - Lseq i)) q) K :=
          R.finSum_le_finSum (fun i => R.rpow_mono_left (R.abs_nonneg _) (R.abs_tri _ _ _) hq0.1) K
        have h1 := R.rpow_mono_left (R.finSum_nonneg (fun i => R.rpow_nonneg _ _) K) htri (R.div_pos R.zero_lt_one hq0).1
        have hmink := R.minkowski_ineq hq (fun i => R.abs_nonneg (g i - (f m).seq i))
          (fun i => R.abs_nonneg ((f m).seq i - Lseq i)) K
        have h2 := R.rpow_mono_left (R.finSum_nonneg (fun i => R.rpow_nonneg _ _) K) hm_C (R.div_pos R.zero_lt_one hq0).1
        have h3 : R.finSum (fun i => R.rpow (R.abs ((f m).seq i - Lseq i)) q) K ≤
            R.ofNat (K + 1) * R.rpow δ' q := by
          have haux : ∀ L, L ≤ K →
              R.finSum (fun i => R.rpow (R.abs ((f m).seq i - Lseq i)) q) L ≤ R.ofNat L * R.rpow δ' q := by
            intro L; induction L with
            | zero => intro _; rw [R.finSum_zero]; change 0 ≤ 0 * _; rw [R.zero_mul]; exact R.le_refl 0
            | succ L ihL =>
              intro hL; rw [R.finSum_succ, R.ofNat_add, R.right_distrib]
              change _ ≤ R.ofNat L * R.rpow δ' q + 1 * R.rpow δ' q
              rw [R.one_mul]
              exact R.add_le_add (ihL (by omega)) (R.rpow_mono_left (R.abs_nonneg _) (hm_close L (by omega)).1 hq0.1)
          have hle := haux K (Nat.le_refl K)
          have hKK : R.ofNat K ≤ R.ofNat (K + 1) := by
            change R.ofRat (K : Rat) ≤ R.ofRat ((K + 1 : Nat) : Rat)
            rw [R.ofRat_le]; exact Rat.natCast_le_natCast.mpr (Nat.le_succ K)
          exact R.le_trans hle (R.mul_le_mul_of_nonneg_right hKK (R.rpow_nonneg _ _))
        have h4 := R.rpow_mono_left (R.finSum_nonneg (fun i => R.rpow_nonneg _ _) K) h3 (R.div_pos R.zero_lt_one hq0).1
        rw [R.rpow_mul_left hKpos.1 (R.rpow_nonneg _ _), R.rpow_rpow hδ'pos.1] at h4
        have h1q : q * (1 / q) = 1 := by
          change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
        rw [h1q, R.rpow_one_right hδ'pos.1] at h4
        have hcancel : R.rpow (R.ofNat (K + 1)) (1 / q) * δ' = δ := by
          dsimp [δ']; rw [R.mul_comm]; exact R.div_mul_cancel (R.ne_of_gt (R.rpow_pos hKpos (1 / q)))
        rw [hcancel] at h4
        exact R.le_trans h1 (R.le_trans hmink (R.add_le_add h2 h4))
      have hpow := R.rpow_mono_left (R.rpow_nonneg _ _) hroot hq0.1
      rw [R.rpow_rpow (R.finSum_nonneg (fun i => R.rpow_nonneg _ _) K), R.rpow_rpow hC_nn] at hpow
      have h1q : (1 / q) * q = 1 := by
        change (1 * R.inv q) * q = 1; rw [R.one_mul, R.inv_mul_cancel (R.ne_of_gt hq0)]
      rw [h1q, R.rpow_one_right (R.finSum_nonneg (fun i => R.rpow_nonneg _ _) K), R.rpow_one_right hC_nn] at hpow
      have := R.add_le_add_left hε.1 C; rw [R.add_zero] at this
      exact R.le_trans hpow this
    -- Simultaneous closeness of first K coordinates
    have hsimul : ∀ (N0 K : Nat) (δ : R), 0 < δ → ∃ m, N0 ≤ m ∧ ∀ i, i < K → R.abs ((f m).seq i - Lseq i) < δ := by
      intro N0 K δ hδ
      have haux : ∀ L, ∃ M, N0 ≤ M ∧ ∀ i, i < L → ∀ m, M ≤ m → R.abs ((f m).seq i - Lseq i) < δ := by
        intro L; induction L with
        | zero => exact ⟨N0, Nat.le_refl N0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        | succ L ih =>
          obtain ⟨M1, hM1, h1⟩ := ih
          obtain ⟨M2, hM2⟩ := hL L δ hδ
          refine ⟨Nat.max M1 M2, Nat.le_trans hM1 (Nat.le_max_left _ _), fun i hi m hm => ?_⟩
          by_cases hiL : i = L
          · subst hiL; exact hM2 m (Nat.le_trans (Nat.le_max_right _ _) hm)
          · exact h1 i (by omega) m (Nat.le_trans (Nat.le_max_left _ _) hm)
      obtain ⟨M, hM, hclose⟩ := haux K
      exact ⟨M, hM, fun i hi => hclose i hi M (Nat.le_refl M)⟩
    -- Lseq is in lqElem q!
    obtain ⟨N0, hN0⟩ := hf 1 R.zero_lt_one
    have hL_summable : ∃ B : R, ∀ K, R.finSum (fun i => R.rpow (R.abs (Lseq i)) q) K ≤ B := by
      refine ⟨R.rpow (lqNorm (f N0) + 1) q, fun K => ?_⟩
      have hle : R.finSum (fun i => R.rpow (R.abs (0 - Lseq i)) q) K ≤ R.rpow (lqNorm (f N0) + 1) q := by
        apply hfatou (fun _ => 0) _ K
        intro δ hδ
        obtain ⟨m, hmN0, hclose⟩ := hsimul N0 K δ hδ
        refine ⟨m, hclose, ?_⟩
        have hfn : ∀ i, R.abs (0 - (f m).seq i) = R.abs ((f m).seq i) := fun i => by rw [R.zero_sub, R.abs_neg]
        have hsum_eq : R.finSum (fun i => R.rpow (R.abs (0 - (f m).seq i)) q) K =
            R.finSum (fun i => R.rpow (R.abs ((f m).seq i)) q) K := by
          congr 1; funext i; rw [hfn i]
        rw [hsum_eq]
        have hnorm_m : lqNorm (f m) ≤ lqNorm (f N0) + 1 := by
          have htri : lqNorm (f m) ≤ lqNorm (lqAdd hq (f m) (lqNeg (f N0))) + lqNorm (f N0) := by
            have heq : f m = lqAdd hq (lqAdd hq (f m) (lqNeg (f N0))) (f N0) :=
              lqElem.ext fun i => by dsimp [lqAdd, lqNeg]; rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
            have h1 := lqNorm_add_le hq (lqAdd hq (f m) (lqNeg (f N0))) (f N0)
            rw [← heq] at h1; exact h1
          rw [R.add_comm (lqNorm (f N0)) 1]
          exact R.le_trans htri (R.add_le_add_right (hN0 m N0 hmN0 (Nat.le_refl N0)).1 _)
        have hle1 := lqFinSum_le_sup (f m) K
        rw [← lqNorm_pow hq (f m)] at hle1
        exact R.le_trans hle1 (R.rpow_mono_left (lqNorm_nonneg _) hnorm_m hq0.1)
      have hfn : ∀ i, R.abs (0 - Lseq i) = R.abs (Lseq i) := fun i => by rw [R.zero_sub, R.abs_neg]
      have hsum_eq : R.finSum (fun i => R.rpow (R.abs (0 - Lseq i)) q) K =
          R.finSum (fun i => R.rpow (R.abs (Lseq i)) q) K := by
        congr 1; funext i; rw [hfn i]
      rw [← hsum_eq]; exact hle
    let L : lqElem q := ⟨Lseq, hL_summable⟩
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hf (ε / 2) (R.half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hsup : lqSumSup (lqAdd hq (f n) (lqNeg L)) ≤ R.rpow (ε / 2) q := by
      apply lqSumSup_le; intro K
      apply hfatou (fun i => (f n).seq i) (R.rpow (ε / 2) q) K
      intro δ hδ
      obtain ⟨m, hmN, hclose⟩ := hsimul N K δ hδ
      refine ⟨m, hclose, ?_⟩
      have h1 := lqFinSum_le_sup (lqAdd hq (f n) (lqNeg (f m))) K
      rw [← lqNorm_pow hq] at h1
      exact R.le_trans h1 (R.rpow_mono_left (lqNorm_nonneg _) (hN n m hn hmN).1 hq0.1)
    have hle : lqNorm (lqAdd hq (f n) (lqNeg L)) ≤ ε / 2 := by
      unfold lqNorm
      have h1 := R.rpow_mono_left (lqSumSup_nonneg _) hsup (R.div_pos R.zero_lt_one hq0).1
      rw [R.rpow_rpow (R.half_pos hε).1] at h1
      have h1q : q * (1 / q) = 1 := by change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
      rw [h1q, R.rpow_one_right (R.half_pos hε).1] at h1
      exact h1
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hle hlt

def lqDelta (q : R) (n : Nat) : lqElem q where
  seq := fun k => if k = n then 1 else 0
  summable := ⟨1, fun N => by
    have h : ∀ M, R.finSum (fun k => R.rpow (R.abs (if k = n then (1 : R) else 0)) q) M =
        if n < M then 1 else 0 := by
      intro M; induction M with
      | zero => rw [R.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]
      | succ M ih =>
        rw [R.finSum_succ, ih]
        by_cases hMn : M = n
        · subst hMn
          have h1 : ¬(M < M) := Nat.lt_irrefl M
          have h2 : M < M + 1 := Nat.lt_succ_self M
          simp only [h1, h2, ↓reduceIte, R.abs_of_nonneg R.zero_lt_one.1, R.rpow_one_left, R.zero_add]
        · have heq : (n < M) ↔ (n < M + 1) := by omega
          simp only [hMn, ↓reduceIte, R.abs_zero, R.rpow_zero_left, R.add_zero, heq]
    rw [h N]; split; exact R.le_refl 1; exact R.zero_lt_one.1⟩

noncomputable def lq_space (q : R) (hq : 1 < q) : UncondBasisSpace where
  space := lq_Banach q hq
  e := lqDelta q
  eStar := fun n =>
    ⟨fun a => a.seq n, fun _ _ => rfl, fun _ _ => rfl,
     ⟨1, R.zero_lt_one.1, fun a => by rw [R.one_mul]; exact lq_coord_le_norm hq a n⟩⟩
  norm_e := fun n => by
    have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
    have h : ∀ M, R.finSum (fun k => R.rpow (R.abs ((lqDelta q n).seq k)) q) M =
        if n < M then 1 else 0 := by
      intro M; induction M with
      | zero => rw [R.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]
      | succ M ih =>
        rw [R.finSum_succ, ih]; dsimp [lqDelta]
        by_cases hMn : M = n
        · subst hMn
          have h1 : ¬(M < M) := Nat.lt_irrefl M
          have h2 : M < M + 1 := Nat.lt_succ_self M
          simp only [h1, h2, ↓reduceIte, R.abs_of_nonneg R.zero_lt_one.1, R.rpow_one_left, R.zero_add]
        · have heq : (n < M) ↔ (n < M + 1) := by omega
          simp only [hMn, ↓reduceIte, R.abs_zero, R.rpow_zero_left, R.add_zero, heq]
    have hsup : lqSumSup (lqDelta q n) = 1 := by
      apply R.le_antisymm
      · apply lqSumSup_le; intro M; rw [h M]; split; exact R.le_refl 1; exact R.zero_lt_one.1
      · have h1 := lqFinSum_le_sup (lqDelta q n) (n + 1); rw [h (n + 1)] at h1
        have hlt : n < n + 1 := Nat.lt_succ_self n
        simp only [hlt, ↓reduceIte] at h1; exact h1
    change lqNorm (lqDelta q n) = 1
    unfold lqNorm; rw [hsup, R.rpow_one_left]
  biorth := fun i j => by
    dsimp [lqDelta]
  expansion := fun a ε hε => by
    have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
    have hconv := R.tendsto_of_monotone_bounded
      (fun n => by
        rw [R.finSum_succ]
        have := R.add_le_add_left (R.rpow_nonneg (R.abs (a.seq n)) q)
          (R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n)
        rw [R.add_zero] at this; exact this)
      a.summable
    have hδpos : 0 < R.rpow (ε / 2) q := R.rpow_pos (R.half_pos hε) q
    obtain ⟨N, hN⟩ := hconv (R.rpow (ε / 2) q) hδpos
    refine ⟨N, fun n hn => ?_⟩
    have hseq : ∀ m k, ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a.seq i) (lqDelta q i)) m).seq k =
        if k < m then a.seq k else 0 := by
      intro m k; induction m with
      | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      | succ m ih =>
        rw [(lq_Banach q hq).finSum_succ]
        change _ + (a.seq m * if k = m then 1 else 0) = _
        rw [ih]
        by_cases hkm : k = m
        · subst hkm
          have h1 : ¬(k < k) := Nat.lt_irrefl k
          have h2 : k < k + 1 := Nat.lt_succ_self k
          simp only [h1, h2, ↓reduceIte, R.mul_one, R.zero_add]
        · have heq : (k < m) ↔ (k < m + 1) := by omega
          simp only [hkm, ↓reduceIte, R.mul_zero, R.add_zero, heq]
    have htail : lqSumSup ((lq_Banach q hq).sub
        ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a.seq i) (lqDelta q i)) n) a) ≤
        R.rpow (ε / 2) q := by
      apply lqSumSup_le; intro M
      have hsplit : ∀ L,
          R.finSum (fun k => R.rpow (R.abs (if k < n then (0 : R) else -a.seq k)) q) L +
          R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) (Nat.min L n) =
          R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) L := by
        intro L; induction L with
        | zero =>
          have hm : Nat.min 0 n = 0 := by simp
          rw [hm, R.finSum_zero, R.finSum_zero, R.add_zero]
        | succ L ih =>
          rw [R.finSum_succ, R.finSum_succ]
          by_cases hLn : L < n
          · have h1 : Nat.min L n = L := by simp only [Nat.min_def]; split <;> omega
            have h2 : Nat.min (L + 1) n = L + 1 := by simp only [Nat.min_def]; split <;> omega
            rw [h1] at ih; rw [h2, R.finSum_succ]
            simp only [hLn, ↓reduceIte, R.abs_zero, R.rpow_zero_left, R.add_zero]
            rw [← R.add_assoc, ih]
          · have h1 : Nat.min (L + 1) n = Nat.min L n := by simp only [Nat.min_def]; split <;> split <;> omega
            rw [h1]
            simp only [hLn, ↓reduceIte, R.abs_neg]
            rw [R.add_assoc, R.add_comm (R.rpow (R.abs (a.seq L)) q), ← R.add_assoc, ih]
      have hterm : ∀ k, R.abs (((lq_Banach q hq).sub
          ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a.seq i) (lqDelta q i)) n) a).seq k) =
          R.abs (if k < n then (0 : R) else -a.seq k) := by
        intro k
        change R.abs (((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a.seq i) (lqDelta q i)) n).seq k + -a.seq k) = _
        rw [hseq n k]
        by_cases hkn : k < n
        · simp only [hkn, ↓reduceIte, R.add_neg_cancel]
        · simp only [hkn, ↓reduceIte, R.zero_add]
      have hsum_eq : R.finSum (fun k => R.rpow (R.abs (((lq_Banach q hq).sub
          ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a.seq i) (lqDelta q i)) n) a).seq k)) q) M =
          R.finSum (fun k => R.rpow (R.abs (if k < n then (0 : R) else -a.seq k)) q) M := by
        congr 1; funext k; rw [hterm k]
      rw [hsum_eq]
      by_cases hMn : M ≤ n
      · have hmin : Nat.min M n = M := by simp only [Nat.min_def]; split <;> omega
        have hs := hsplit M; rw [hmin] at hs
        have h0 : R.finSum (fun k => R.rpow (R.abs (if k < n then (0 : R) else -a.seq k)) q) M = 0 := by
          have h' := congrArg (fun t => t - R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) M) hs
          rw [R.sub_self, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero] at h'
          exact h'
        rw [h0]; exact hδpos.1
      · have hmin : Nat.min M n = n := by simp only [Nat.min_def]; split <;> omega
        have hs := hsplit M; rw [hmin] at hs
        have hdiff : R.finSum (fun k => R.rpow (R.abs (if k < n then (0 : R) else -a.seq k)) q) M =
            R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) M - R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n := by
          have h' := congrArg (fun t => t - R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n) hs
          rw [R.sub_eq_add_neg (_ + _), R.add_assoc, R.add_neg_cancel, R.add_zero] at h'
          exact h'
        rw [hdiff]
        have hle1 : R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) M ≤ lqSumSup a := lqFinSum_le_sup a M
        have hle2 := (R.abs_lt_iff.mp (hN n hn)).1
        -- -δ < finSum n - sup  ==>  sup - finSum n < δ
        have hle3 : lqSumSup a - R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n ≤ R.rpow (ε / 2) q := by
          have h1 := R.sub_pos.mpr hle2
          have heq : R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n - lqSumSup a - -R.rpow (ε / 2) q =
              R.rpow (ε / 2) q - (lqSumSup a - R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
                R.neg_add, R.neg_neg, R.neg_neg,
                R.add_comm (R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n + -lqSumSup a) (R.rpow (ε / 2) q),
                R.add_comm (R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n) (-lqSumSup a)]
          have h1' : 0 < R.finSum (fun k => R.rpow (R.abs (a.seq k)) q) n - lqSumSup a - -R.rpow (ε / 2) q := h1
          rw [heq] at h1'; exact (R.sub_pos.mp h1').1
        exact R.le_trans (R.add_le_add_right hle1 _) hle3
    have hnorm_le : lqNorm ((lq_Banach q hq).sub
        ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a.seq i) (lqDelta q i)) n) a) ≤ ε / 2 := by
      unfold lqNorm
      have h1 := R.rpow_mono_left (lqSumSup_nonneg _) htail (R.div_pos R.zero_lt_one hq0).1
      rw [R.rpow_rpow (R.half_pos hε).1] at h1
      have h1q : q * (1 / q) = 1 := by change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
      rw [h1q, R.rpow_one_right (R.half_pos hε).1] at h1
      exact h1
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hnorm_le hlt
  uncond := fun a θ N hθ => by
    have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
    have hseq : ∀ (f : Nat → R) (M k : Nat),
        ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (f i) (lqDelta q i)) M).seq k =
        if k < M then f k else 0 := by
      intro f M k; induction M with
      | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      | succ M ih =>
        rw [(lq_Banach q hq).finSum_succ]
        change _ + (f M * if k = M then 1 else 0) = _
        rw [ih]
        by_cases hkM : k = M
        · subst hkM
          have h1 : ¬(k < k) := Nat.lt_irrefl k
          have h2 : k < k + 1 := Nat.lt_succ_self k
          simp only [h1, h2, ↓reduceIte, R.mul_one, R.zero_add]
        · have heq : (k < M) ↔ (k < M + 1) := by omega
          simp only [hkM, ↓reduceIte, R.mul_zero, R.add_zero, heq]
    have hsup : lqSumSup ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (θ i * a i) (lqDelta q i)) N) ≤
        lqSumSup ((lq_Banach q hq).finSum (fun i => (lq_Banach q hq).smul (a i) (lqDelta q i)) N) := by
      apply lqSumSup_le; intro M
      refine R.le_trans ?_ (lqFinSum_le_sup _ M)
      apply R.finSum_le_finSum; intro k
      rw [hseq (fun i => θ i * a i) N k, hseq a N k]
      by_cases hkN : k < N
      · simp only [hkN, ↓reduceIte]
        apply R.rpow_mono_left (R.abs_nonneg _) _ hq0.1
        rw [R.abs_mul]
        have := R.mul_le_mul_of_nonneg_right (hθ k) (R.abs_nonneg (a k))
        rw [R.one_mul] at this; exact this
      · simp only [hkN, ↓reduceIte]; exact R.le_refl _
    exact R.rpow_mono_left (lqSumSup_nonneg _) hsup (R.div_pos R.zero_lt_one hq0).1

-- Bijection Nat × Nat ≃ Nat (Cantor pairing)
def cPair (k m : Nat) : Nat := (k + m) * (k + m + 1) / 2 + m

private def cUnpairAux : Nat → Nat → Nat × Nat
  | d, r => if r ≤ d then (d - r, r) else cUnpairAux (d + 1) (r - (d + 1))

def cUnpair (n : Nat) : Nat × Nat := cUnpairAux 0 n

private theorem tri_step (d : Nat) : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
  have heven : ∃ t : Nat, d * (d + 1) = 2 * t := by
    by_cases h : d % 2 = 0
    · refine ⟨(d / 2) * (d + 1), ?_⟩
      have hd : d = 2 * (d / 2) := by omega
      conv => lhs; arg 1; rw [hd]
      rw [Nat.mul_assoc]
    · refine ⟨d * ((d + 1) / 2), ?_⟩
      have hd1 : d + 1 = 2 * ((d + 1) / 2) := by omega
      conv => lhs; arg 2; rw [hd1]
      rw [Nat.mul_left_comm]
  obtain ⟨t, ht⟩ := heven
  have h1 : (d + 1) * (d + 2) = 2 * (t + d + 1) := by
    have h2 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by grind
    omega
  omega

private theorem cUnpairAux_spec : ∀ n d k m,
    cUnpairAux d n = (k, m) → cPair k m = d * (d + 1) / 2 + n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d k m h
    unfold cUnpairAux at h
    split at h
    · rename_i hle
      have hk : k = d - n := by cases h; rfl
      have hm : m = n := by cases h; rfl
      rw [hk, hm]
      unfold cPair
      have hkm : d - n + n = d := by omega
      rw [hkm]
    · rename_i hgt
      have hlt : n - (d + 1) < n := by omega
      have hrec := ih (n - (d + 1)) hlt (d + 1) k m h
      rw [hrec, tri_step d]; omega

theorem cPair_cUnpair (n : Nat) : cPair (cUnpair n).1 (cUnpair n).2 = n := by
  have h := cUnpairAux_spec n 0 (cUnpair n).1 (cUnpair n).2 rfl
  simpa using h

theorem cUnpair_cPair (k m : Nat) : cUnpair (cPair k m) = (k, m) := by
  have haux : ∀ d r, d ≤ k + m → d * (d + 1) / 2 + r = cPair k m → cUnpairAux d r = (k, m) := by
    intro d r hd heq
    generalize hj : (k + m) - d = j
    induction j generalizing d r with
    | zero =>
      have hdeq : d = k + m := by omega
      subst hdeq
      unfold cPair at heq
      have hrm : r = m := by omega
      rw [hrm]
      unfold cUnpairAux
      have hle : m ≤ k + m := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
      exact Prod.ext (by omega) rfl
    | succ j ih =>
      have hlt : d < k + m := by omega
      have htri : (d + 1) * (d + 2) / 2 ≤ (k + m) * (k + m + 1) / 2 := by
        have h1 : (d + 1) * (d + 2) ≤ (k + m) * (k + m + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact Nat.div_le_div_right h1
      have hgt : ¬(r ≤ d) := by
        unfold cPair at heq
        have ht := tri_step d
        omega
      unfold cUnpairAux
      rw [ite_eq_right_iff.mpr (fun h => absurd h hgt)]
      apply ih (d + 1) (r - (d + 1)) (by omega) _ (by omega)
      rw [tri_step d]; omega
  exact haux 0 (cPair k m) (Nat.zero_le _) (by simp)

-- General c_0-direct sum (∑_{k=0}^∞ F_k)_{c_0} of ANY family of UncondBasisSpaces
structure c0SumElem (F : Nat → UncondBasisSpace) where
  seq : (k : Nat) → (F k).space.carrier
  tendsto_zero : R.Tendsto (fun k => (F k).space.norm (seq k)) 0

theorem c0SumElem.ext {F : Nat → UncondBasisSpace} {a b : c0SumElem F}
    (h : ∀ k, a.seq k = b.seq k) : a = b := by
  cases a; cases b; congr; exact funext h

theorem c0SumElem.bounded {F : Nat → UncondBasisSpace} (a : c0SumElem F) :
    ∃ B : R, ∀ k, (F k).space.norm (a.seq k) ≤ B := by
  obtain ⟨N, hN⟩ := a.tendsto_zero 1 R.zero_lt_one
  have hfin : ∀ m : Nat, ∃ B : R, 0 ≤ B ∧ ∀ j, j < m → (F j).space.norm (a.seq j) ≤ B := by
    intro m; induction m with
    | zero => exact ⟨0, R.le_refl 0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      obtain ⟨B, hB0, hB⟩ := ih
      refine ⟨R.max B ((F m).space.norm (a.seq m)), ?_, fun j hj => ?_⟩
      · unfold R.max; split; exact (F m).space.norm_nonneg _; exact hB0
      · by_cases hjm : j = m
        · subst hjm; unfold R.max; split; exact R.le_refl _; exact (R.not_le_iff_lt.mp ‹_›).1
        · have h1 := hB j (by omega)
          unfold R.max; split; exact R.le_trans h1 ‹_›; exact h1
  obtain ⟨B, _, hB⟩ := hfin N
  refine ⟨R.max B 1, fun k => ?_⟩
  by_cases hk : k < N
  · have h1 := hB k hk; unfold R.max; split; exact R.le_trans h1 ‹_›; exact h1
  · have h1 := hN k (by omega)
    rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)] at h1
    unfold R.max; split; exact h1.1; exact R.le_trans h1.1 (R.not_le_iff_lt.mp ‹_›).1

noncomputable def c0SumNorm {F : Nat → UncondBasisSpace} (a : c0SumElem F) : R :=
  R.sSup (fun r => ∃ k : Nat, (F k).space.norm (a.seq k) = r)

theorem c0SumNorm_ge {F : Nat → UncondBasisSpace} (a : c0SumElem F) (k : Nat) :
    (F k).space.norm (a.seq k) ≤ c0SumNorm a := by
  obtain ⟨B, hB⟩ := a.bounded
  exact R.le_sSup ⟨B, fun _ ⟨j, hj⟩ => hj ▸ hB j⟩ ⟨k, rfl⟩

theorem c0SumNorm_le {F : Nat → UncondBasisSpace} (a : c0SumElem F) {B : R}
    (hB : ∀ k, (F k).space.norm (a.seq k) ≤ B) : c0SumNorm a ≤ B :=
  R.sSup_le ⟨(F 0).space.norm (a.seq 0), 0, rfl⟩ fun _ ⟨j, hj⟩ => hj ▸ hB j

theorem c0SumNorm_nonneg {F : Nat → UncondBasisSpace} (a : c0SumElem F) : 0 ≤ c0SumNorm a :=
  R.le_trans ((F 0).space.norm_nonneg (a.seq 0)) (c0SumNorm_ge a 0)

def c0SumZero (F : Nat → UncondBasisSpace) : c0SumElem F :=
  ⟨fun k => (F k).space.zero, fun ε hε => ⟨0, fun k _ => by
    dsimp only; rw [(F k).space.norm_zero, R.sub_zero, R.abs_zero]; exact hε⟩⟩

def c0SumAdd {F : Nat → UncondBasisSpace} (a b : c0SumElem F) : c0SumElem F :=
  ⟨fun k => (F k).space.add (a.seq k) (b.seq k), fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.tendsto_zero (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.tendsto_zero (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun k hk => ?_⟩
    rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)]
    have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
    have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
    rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)] at h1 h2
    have hsum := R.add_lt_add h1 h2; rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt ((F k).space.norm_add_le _ _) hsum⟩

def c0SumNeg {F : Nat → UncondBasisSpace} (a : c0SumElem F) : c0SumElem F :=
  ⟨fun k => (F k).space.neg (a.seq k), fun ε hε => by
    obtain ⟨N, hN⟩ := a.tendsto_zero ε hε
    exact ⟨N, fun k hk => by dsimp only; rw [(F k).space.norm_neg]; exact hN k hk⟩⟩

def c0SumSmul {F : Nat → UncondBasisSpace} (c : R) (a : c0SumElem F) : c0SumElem F :=
  ⟨fun k => (F k).space.smul c (a.seq k), fun ε hε => by
    have hcpos : 0 < R.abs c + 1 :=
      R.lt_of_le_of_lt (R.abs_nonneg c) (by have := R.add_lt_add_left R.zero_lt_one (R.abs c); rw [R.add_zero] at this; exact this)
    obtain ⟨N, hN⟩ := a.tendsto_zero (ε / (R.abs c + 1)) (R.div_pos hε hcpos)
    refine ⟨N, fun k hk => ?_⟩
    rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _), (F k).space.norm_smul]
    have h1 := hN k hk; rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)] at h1
    have h2 := R.mul_le_mul_of_nonneg_right
      (by have := R.add_le_add_left R.zero_lt_one.1 (R.abs c); rw [R.add_zero] at this; exact this)
      ((F k).space.norm_nonneg (a.seq k))
    have h3 := R.mul_pos hcpos (R.sub_pos.mpr h1)
    rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
        R.mul_comm (R.abs c + 1) (ε / (R.abs c + 1)), R.div_mul_cancel (R.ne_of_gt hcpos),
        ← R.sub_eq_add_neg] at h3
    exact R.lt_of_le_of_lt h2 (R.sub_pos.mp h3)⟩

noncomputable abbrev c0Sum_Banach (F : Nat → UncondBasisSpace) : BanachSpace where
  carrier := c0SumElem F
  zero := c0SumZero F
  add := c0SumAdd
  neg := c0SumNeg
  smul := c0SumSmul
  norm := c0SumNorm
  add_comm := fun a b => c0SumElem.ext fun k => (F k).space.add_comm _ _
  add_assoc := fun a b c => c0SumElem.ext fun k => (F k).space.add_assoc _ _ _
  zero_add := fun a => c0SumElem.ext fun k => (F k).space.zero_add _
  add_neg_cancel := fun a => c0SumElem.ext fun k => (F k).space.add_neg_cancel _
  smul_add := fun c a b => c0SumElem.ext fun k => (F k).space.smul_add _ _ _
  add_smul := fun a b x => c0SumElem.ext fun k => (F k).space.add_smul _ _ _
  mul_smul := fun a b x => c0SumElem.ext fun k => (F k).space.mul_smul _ _ _
  one_smul := fun a => c0SumElem.ext fun k => (F k).space.one_smul _
  norm_nonneg := c0SumNorm_nonneg
  norm_eq_zero := fun a => by
    constructor
    · intro h; apply c0SumElem.ext; intro k
      have h1 := c0SumNorm_ge a k; rw [h] at h1
      exact ((F k).space.norm_eq_zero _).mp (R.le_antisymm h1 ((F k).space.norm_nonneg _))
    · intro h; subst h
      apply R.le_antisymm _ (c0SumNorm_nonneg _)
      exact c0SumNorm_le _ fun k => by dsimp [c0SumZero]; rw [(F k).space.norm_zero]; exact R.le_refl 0
  norm_smul := fun c a => by
    apply R.le_antisymm
    · apply c0SumNorm_le; intro k; dsimp [c0SumSmul]; rw [(F k).space.norm_smul]
      exact R.mul_le_mul_of_nonneg_left (c0SumNorm_ge a k) (R.abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; have h0 : R.abs 0 * c0SumNorm a = 0 := by rw [R.abs_zero, R.zero_mul]
        rw [h0]; exact c0SumNorm_nonneg _
      · have hcp : 0 < R.abs c := ⟨R.abs_nonneg c, fun h => hc (R.abs_eq_zero.mp h.symm)⟩
        have h1 : c0SumNorm a ≤ R.inv (R.abs c) * c0SumNorm (c0SumSmul c a) := by
          apply c0SumNorm_le; intro k
          have hge := c0SumNorm_ge (c0SumSmul c a) k; dsimp [c0SumSmul] at hge; rw [(F k).space.norm_smul] at hge
          have hm := R.mul_le_mul_of_nonneg_left hge (R.inv_pos hcp).1
          rw [← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hcp), R.one_mul] at hm; exact hm
        have hm := R.mul_le_mul_of_nonneg_left h1 hcp.1
        rw [← R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hcp), R.one_mul] at hm; exact hm
  norm_add_le := fun a b => c0SumNorm_le _ fun k =>
    R.le_trans ((F k).space.norm_add_le _ _) (R.add_le_add (c0SumNorm_ge a k) (c0SumNorm_ge b k))
  complete := fun f hf => by
    have hcoord : ∀ k : Nat, ∃ y : (F k).space.carrier, (F k).space.Tendsto (fun n => (f n).seq k) y := by
      intro k; apply (F k).space.complete (fun n => (f n).seq k)
      intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
      exact ⟨N, fun m n hm hn => R.lt_of_le_of_lt (c0SumNorm_ge (c0SumAdd (f m) (c0SumNeg (f n))) k) (hN m n hm hn)⟩
    let Lseq : (k : Nat) → (F k).space.carrier := fun k => Classical.choose (hcoord k)
    have hL : ∀ k, (F k).space.Tendsto (fun n => (f n).seq k) (Lseq k) := fun k => Classical.choose_spec (hcoord k)
    have hL_null : R.Tendsto (fun k => (F k).space.norm (Lseq k)) 0 := by
      intro ε hε
      have h3p : (0 : R) < 3 := by change R.ofRat 0 < R.ofRat 3; rw [R.ofRat_lt]; grind
      obtain ⟨N1, hN1⟩ := hf (ε / 3) (R.div_pos hε h3p)
      obtain ⟨K, hK⟩ := (f N1).tendsto_zero (ε / 3) (R.div_pos hε h3p)
      refine ⟨K, fun k hk => ?_⟩
      rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)]
      obtain ⟨N2, hN2⟩ := hL k (ε / 3) (R.div_pos hε h3p)
      let n := Nat.max N1 N2
      have h1 := hN2 n (Nat.le_max_right _ _)
      have h2 : (F k).space.norm ((F k).space.sub ((f n).seq k) ((f N1).seq k)) < ε / 3 :=
        R.lt_of_le_of_lt (c0SumNorm_ge (c0SumAdd (f n) (c0SumNeg (f N1))) k) (hN1 n N1 (Nat.le_max_left _ _) (Nat.le_refl N1))
      have h3 := hK k hk; rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)] at h3
      have htri1 : (F k).space.norm (Lseq k) ≤ (F k).space.norm ((F k).space.sub (Lseq k) ((f n).seq k)) + (F k).space.norm ((f n).seq k) := by
        have h : Lseq k = (F k).space.add ((F k).space.sub (Lseq k) ((f n).seq k)) ((f n).seq k) := by
          unfold BanachSpace.sub; rw [(F k).space.add_assoc, (F k).space.neg_add_cancel, (F k).space.add_zero]
        conv => lhs; rw [h]
        exact (F k).space.norm_add_le _ _
      have htri2 : (F k).space.norm ((f n).seq k) ≤ (F k).space.norm ((F k).space.sub ((f n).seq k) ((f N1).seq k)) + (F k).space.norm ((f N1).seq k) := by
        have h : (f n).seq k = (F k).space.add ((F k).space.sub ((f n).seq k) ((f N1).seq k)) ((f N1).seq k) := by
          unfold BanachSpace.sub; rw [(F k).space.add_assoc, (F k).space.neg_add_cancel, (F k).space.add_zero]
        conv => lhs; rw [h]
        exact (F k).space.norm_add_le _ _
      rw [(F k).space.norm_sub_comm] at htri1
      have hsum : ε / 3 + (ε / 3 + ε / 3) = ε := by
        change ε * R.inv 3 + (ε * R.inv 3 + ε * R.inv 3) = ε
        rw [← R.left_distrib, ← R.left_distrib]
        have h3eq : (1 + (1 + 1) : R) = 3 := by
          change R.ofRat 1 + (R.ofRat 1 + R.ofRat 1) = R.ofRat 3
          rw [← R.ofRat_add, ← R.ofRat_add]; congr 1; grind
        have h3' : R.inv 3 + (R.inv 3 + R.inv 3) = 1 := by
          rw [← R.one_mul (R.inv 3), ← R.right_distrib, ← R.right_distrib, h3eq,
              R.mul_inv_cancel (R.ne_of_gt h3p)]
        rw [h3', R.mul_one]
      rw [← hsum]
      exact R.lt_of_le_of_lt (R.le_trans htri1 (R.add_le_add_left htri2 _)) (R.add_lt_add h1 (R.add_lt_add h2 h3))
    let L : c0SumElem F := ⟨Lseq, hL_null⟩
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hf (ε / 2) (R.half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hle : c0SumNorm (c0SumAdd (f n) (c0SumNeg L)) ≤ ε / 2 := by
      apply c0SumNorm_le; intro k
      change (F k).space.norm ((F k).space.sub ((f n).seq k) (Lseq k)) ≤ ε / 2
      apply R.le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨N1, hN1⟩ := hL k δ hδ
      let m := Nat.max N N1
      have htri := (F k).space.norm_sub_le ((f n).seq k) ((f m).seq k) (Lseq k)
      have h1 : (F k).space.norm ((F k).space.sub ((f n).seq k) ((f m).seq k)) ≤ ε / 2 :=
        R.le_trans (c0SumNorm_ge (c0SumAdd (f n) (c0SumNeg (f m))) k) (hN n m hn (Nat.le_max_left _ _)).1
      exact R.le_trans htri (R.add_le_add h1 (hN1 m (Nat.le_max_right _ _)).1)
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hle hlt

def c0SumBasis (F : Nat → UncondBasisSpace) (n : Nat) : c0SumElem F where
  seq := fun k =>
    if h : k = (cUnpair n).1 then h ▸ (F (cUnpair n).1).e (cUnpair n).2 else (F k).space.zero
  tendsto_zero := fun ε hε => ⟨(cUnpair n).1 + 1, fun k hk => by
    have hne : k ≠ (cUnpair n).1 := by omega
    simp only [hne, ↓reduceDIte, (F k).space.norm_zero, R.sub_zero, R.abs_zero]; exact hε⟩

noncomputable def c0_sum_family (F : Nat → UncondBasisSpace) : UncondBasisSpace where
  space := c0Sum_Banach F
  e := c0SumBasis F
  eStar := fun n =>
    let km := cUnpair n
    ⟨fun a => ((F km.1).eStar km.2).toFun (a.seq km.1),
     fun a b => ((F km.1).eStar km.2).map_add _ _,
     fun c a => ((F km.1).eStar km.2).map_smul _ _,
     ⟨1, R.zero_lt_one.1, fun a => by
       rw [R.one_mul]
       have h1 := ((F km.1).eStar km.2).norm_apply_le (a.seq km.1)
       have h2 := R.mul_le_mul_of_nonneg_right ((F km.1).eStar_opNorm_le_one km.2) ((F km.1).space.norm_nonneg (a.seq km.1))
       rw [R.one_mul] at h2
       exact R.le_trans h1 (R.le_trans h2 (c0SumNorm_ge a km.1))⟩⟩
  norm_e := fun n => by
    apply R.le_antisymm
    · apply c0SumNorm_le; intro k; dsimp [c0SumBasis]
      by_cases hk : k = (cUnpair n).1
      · subst hk; rw [dite_eq_left_iff.mpr (fun h => absurd rfl h), (F (cUnpair n).1).norm_e]; exact R.le_refl 1
      · rw [dite_eq_right_iff.mpr (fun h => absurd h hk), (F k).space.norm_zero]; exact R.zero_lt_one.1
    · have h1 : (F (cUnpair n).1).space.norm ((c0SumBasis F n).seq (cUnpair n).1) = 1 := by
        dsimp [c0SumBasis]; simp only [↓reduceIte]; exact (F (cUnpair n).1).norm_e (cUnpair n).2
      rw [← h1]; exact c0SumNorm_ge (c0SumBasis F n) (cUnpair n).1
  biorth := fun i j => by
    dsimp [c0SumBasis]
    by_cases h1 : (cUnpair i).1 = (cUnpair j).1
    · simp only [h1, ↓reduceDIte]
      have hcast : ∀ (k1 k2 : Nat) (h : k1 = k2) (m1 m2 : Nat),
          ((F k1).eStar m1).toFun (h ▸ (F k2).e m2) = if m1 = m2 then (1 : R) else 0 := by
        intro k1 k2 h m1 m2; subst h; exact (F k1).biorth m1 m2
      rw [hcast _ _ h1 (cUnpair i).2 (cUnpair j).2]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
      · have hm : (cUnpair i).2 ≠ (cUnpair j).2 := by
          intro hm; apply hij
          rw [← cPair_cUnpair i, ← cPair_cUnpair j, h1, hm]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hm), ite_eq_right_iff.mpr (fun h => absurd h hij)]
    · have hij : i ≠ j := fun h => h1 (by rw [h])
      rw [dite_eq_right_iff.mpr (fun h => absurd h h1), ((F (cUnpair i).1).eStar (cUnpair i).2).map_zero,
          ite_eq_right_iff.mpr (fun h => absurd h hij)]
  expansion := fun a ε hε => by
    -- Find K such that ∀ k ≥ K, ‖a.seq k‖ < ε/2
    obtain ⟨K, hK⟩ := a.tendsto_zero (ε / 2) (R.half_pos hε)
    -- For each k < K, find M_k such that for all m ≥ M_k, partial sum of a.seq k is within ε/2
    have hexM : ∀ k, ∃ M, ∀ m, M ≤ m →
        (F k).space.norm ((F k).space.sub
          ((F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) m)
          (a.seq k)) < ε / 2 := fun k => (F k).expansion (a.seq k) (ε / 2) (R.half_pos hε)
    -- Bound max_{k < K, j < M_k} cPair k j + 1
    have hboundN : ∀ L, ∃ N0, ∀ k, k < L → ∀ j, j < Classical.choose (hexM k) → cPair k j < N0 := by
      intro L; induction L with
      | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ L ih =>
        obtain ⟨N1, hN1⟩ := ih
        let ML := Classical.choose (hexM L)
        refine ⟨Nat.max N1 (cPair L ML + 1), fun k hk j hj => ?_⟩
        by_cases hkL : k = L
        · subst hkL
          have hle : cPair k j ≤ cPair k ML := by
            unfold cPair
            have h1 : (k + j) * (k + j + 1) ≤ (k + ML) * (k + ML + 1) := Nat.mul_le_mul (by omega) (by omega)
            have h2 := Nat.div_le_div_right (c := 2) h1
            omega
          exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        · exact Nat.lt_of_lt_of_le (hN1 k (by omega) j hj) (Nat.le_max_left _ _)
    obtain ⟨N0, hN0⟩ := hboundN K
    -- Helper: k-th component of finSum_{i<n} (eStar i a • e i) equals
    -- finSum_{j < J} (if cPair k j < n then (eStar j (a k)) • e j else 0) for any J with ∀ j ≥ J, cPair k j ≥ n
    have hcomp : ∀ (n k : Nat),
        ((c0Sum_Banach F).finSum (fun i => (c0Sum_Banach F).smul
          (((F (cUnpair i).1).eStar (cUnpair i).2).toFun (a.seq (cUnpair i).1)) (c0SumBasis F i)) n).seq k =
        (F k).space.finSum (fun j =>
          if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) (n + 1) := by
      intro n k
      -- Notice cPair k j ≥ j always! So for j ≥ n + 1, cPair k j ≥ n + 1 > n.
      have hge_j : ∀ j, j ≤ cPair k j := fun j => by unfold cPair; omega
      induction n with
      | zero =>
        rw [(c0Sum_Banach F).finSum_zero, (F k).space.finSum_succ, (F k).space.finSum_zero]
        simp only [Nat.not_lt_zero, ↓reduceIte, (F k).space.zero_add]; rfl
      | succ n ih =>
        rw [(c0Sum_Banach F).finSum_succ]
        change (F k).space.add _ ((F k).space.smul _ ((c0SumBasis F n).seq k)) = _
        rw [ih]
        -- Peel off last term j = n + 1 from RHS (cPair k (n+1) ≥ n + 1, so it's 0!)
        have hlast : (F k).space.finSum (fun j =>
            if cPair k j < n + 1 then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) (n + 2) =
            (F k).space.finSum (fun j =>
            if cPair k j < n + 1 then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) (n + 1) := by
          rw [(F k).space.finSum_succ]
          have hnot : ¬(cPair k (n + 1) < n + 1) := by have := hge_j (n + 1); omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), (F k).space.add_zero]
        rw [hlast]
        dsimp [c0SumBasis]
        by_cases hk : k = (cUnpair n).1
        · simp only [hk, ↓reduceDIte]
          -- Cast transport
          have htr : ∀ (k1 k2 : Nat) (h : k1 = k2) (m : Nat),
              (F k1).space.smul (((F k2).eStar m).toFun (a.seq k2)) (h ▸ (F k2).e m) =
              (F k1).space.smul (((F k1).eStar m).toFun (a.seq k1)) ((F k1).e m) := by
            intro k1 k2 h m; subst h; rfl
          rw [htr k (cUnpair n).1 hk (cUnpair n).2]
          let m0 := (cUnpair n).2
          have hpair_eq : cPair k m0 = n := by rw [hk]; exact cPair_cUnpair n
          have hm0_lt : m0 < n + 1 := by have := hge_j m0; omega
          -- Add term at j = m0
          have hadd_one : ∀ L,
              (F k).space.add
                ((F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) L)
                (if m0 < L then (F k).space.smul (((F k).eStar m0).toFun (a.seq k)) ((F k).e m0) else (F k).space.zero) =
              (F k).space.finSum (fun j => if cPair k j < n + 1 then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) L := by
            intro L; induction L with
            | zero =>
              rw [(F k).space.finSum_zero, (F k).space.finSum_zero]
              simp only [Nat.not_lt_zero, ↓reduceIte, (F k).space.add_zero]
            | succ L ihL =>
              rw [(F k).space.finSum_succ, (F k).space.finSum_succ]
              by_cases hLm : L = m0
              · rw [hLm] at ihL ⊢
                have h1 : ¬(cPair k m0 < n) := by omega
                have h2 : cPair k m0 < n + 1 := by omega
                have h3 : ¬(m0 < m0) := Nat.lt_irrefl m0
                have h4 : m0 < m0 + 1 := Nat.lt_succ_self m0
                simp only [h1, h2, h3, h4, ↓reduceIte, (F k).space.add_zero] at ihL ⊢
                rw [ihL]
              · have hneq : cPair k L ≠ n := by
                  intro heq; apply hLm
                  have hu := congrArg cUnpair heq; rw [cUnpair_cPair] at hu
                  exact congrArg Prod.snd hu
                have heq1 : (cPair k L < n) ↔ (cPair k L < n + 1) := by omega
                have heq2 : (m0 < L) ↔ (m0 < L + 1) := by omega
                rw [(F k).space.add_assoc, (F k).space.add_comm (if cPair k L < n then _ else _),
                    ← (F k).space.add_assoc,
                    show (if m0 < L + 1 then (F k).space.smul (((F k).eStar m0).toFun (a.seq k)) ((F k).e m0) else (F k).space.zero) =
                         (if m0 < L then (F k).space.smul (((F k).eStar m0).toFun (a.seq k)) ((F k).e m0) else (F k).space.zero) by simp only [heq2],
                    ihL,
                    show (if cPair k L < n then (F k).space.smul (((F k).eStar L).toFun (a.seq k)) ((F k).e L) else (F k).space.zero) =
                         (if cPair k L < n + 1 then (F k).space.smul (((F k).eStar L).toFun (a.seq k)) ((F k).e L) else (F k).space.zero) by simp only [heq1]]
          have h := hadd_one (n + 1)
          simp only [hm0_lt, ↓reduceIte] at h
          rw [← hk]; exact h
        · rw [dite_eq_right_iff.mpr (fun h => absurd h hk), (F k).space.smul_zero, (F k).space.add_zero]
          congr 1; funext j
          have hneq : cPair k j ≠ n := fun heq => hk (by have := congrArg cUnpair heq; rw [cUnpair_cPair] at this; exact congrArg Prod.fst this)
          have heq : (cPair k j < n) ↔ (cPair k j < n + 1) := by omega
          simp only [heq]
    -- Now prove convergence for n ≥ N0!
    refine ⟨N0, fun n hn => ?_⟩
    have hle : c0SumNorm ((c0Sum_Banach F).sub
        ((c0Sum_Banach F).finSum (fun i => (c0Sum_Banach F).smul
          (((F (cUnpair i).1).eStar (cUnpair i).2).toFun (a.seq (cUnpair i).1)) (c0SumBasis F i)) n) a) ≤ ε / 2 := by
      apply c0SumNorm_le; intro k
      change (F k).space.norm ((F k).space.sub _ (a.seq k)) ≤ ε / 2
      rw [hcomp n k]
      by_cases hkK : k < K
      · -- For k < K: every j < M_k has cPair k j < N0 ≤ n, so the residual is a sub-sum of the tail ≥ M_k!
        -- Even simpler: let M = Classical.choose (hexM k).
        -- Split a.seq k = lim_{L→∞} finSum_{j<L} c_j e_j; for any L > n, the difference is
        -- finSum_{j<L} θ_j c_j e_j where θ_j = 0 for cPair k j < n (so for ALL j < M!), and θ_j = -1 otherwise!
        -- By 1-unconditionality, its norm ≤ ‖finSum_{M ≤ j < L} c_j e_j‖ → ‖a.seq k - S_M(a.seq k)‖ < ε/2!!
        let M := Classical.choose (hexM k)
        have hM : ∀ m, M ≤ m → (F k).space.norm ((F k).space.sub
            ((F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) m)
            (a.seq k)) < ε / 2 := Classical.choose_spec (hexM k)
        apply R.le_of_forall_pos_le_add
        intro δ hδ
        obtain ⟨L0, hL0⟩ := (F k).expansion (a.seq k) (δ / 2) (R.half_pos hδ)
        let L := Nat.max L0 (Nat.max (n + 1) M)
        have hLn : n + 1 ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hLM : M ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        let S_L := (F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) L
        let S_M := (F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) M
        let P_n := (F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) (n + 1)
        -- ‖P_n - a_k‖ ≤ ‖P_n - S_L‖ + ‖S_L - a_k‖
        have htri1 := (F k).space.norm_sub_le P_n S_L (a.seq k)
        -- Rewrite P_n - S_L as finSum_{j<L} (θ_j * c_j) e_j where θ_j = 0 if cPair k j < n, else -1!
        -- And S_M - S_L as finSum_{j<L} (φ_j * c_j) e_j where φ_j = 0 if j < M, else -1!
        -- Since j < M ==> cPair k j < N0 ≤ n, we have θ_j = ψ_j * φ_j with |ψ_j| ≤ 1!
        have hP_eq : P_n = (F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) L := by
          have haux : ∀ m, n + 1 ≤ m →
              (F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) m = P_n := by
            intro m hm; induction hm with
            | refl => rfl
            | @step m' hm' ih =>
              rw [(F k).space.finSum_succ, ih]
              have hnot : ¬(cPair k m' < n) := by
                have hge : m' ≤ cPair k m' := by unfold cPair; exact Nat.le_add_left m' _
                have hle' : n + 1 ≤ m' := hm'
                omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), (F k).space.add_zero]
          exact (haux L hLn).symm
        have hsub_eq : ∀ (p : Nat → Prop) [DecidablePred p] (hL' : Nat),
            (F k).space.sub
              ((F k).space.finSum (fun j => if p j then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) hL')
              ((F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) hL') =
            (F k).space.finSum (fun j => (F k).space.smul ((if p j then (0 : R) else -1) * ((F k).eStar j).toFun (a.seq k)) ((F k).e j)) hL' := by
          intro p _ hL'; induction hL' with
          | zero =>
            rw [(F k).space.finSum_zero, (F k).space.finSum_zero, (F k).space.finSum_zero]
            unfold BanachSpace.sub; rw [(F k).space.add_neg_cancel]
          | succ m ih =>
            rw [(F k).space.finSum_succ, (F k).space.finSum_succ, (F k).space.finSum_succ]
            have hstep : ∀ u1 u2 v1 v2 : (F k).space.carrier,
                (F k).space.sub ((F k).space.add u1 v1) ((F k).space.add u2 v2) =
                (F k).space.add ((F k).space.sub u1 u2) ((F k).space.sub v1 v2) := by
              intro u1 u2 v1 v2; unfold BanachSpace.sub
              rw [(F k).space.neg_eq_neg_one_smul ((F k).space.add u2 v2), (F k).space.smul_add,
                  ← (F k).space.neg_eq_neg_one_smul u2, ← (F k).space.neg_eq_neg_one_smul v2,
                  (F k).space.add_assoc, ← (F k).space.add_assoc v1, (F k).space.add_comm v1,
                  (F k).space.add_assoc ((F k).space.neg u2), ← (F k).space.add_assoc]
            rw [hstep, ih]; congr 1
            by_cases hp : p m
            · simp only [hp, ↓reduceIte, R.zero_mul, (F k).space.zero_smul]
              unfold BanachSpace.sub; rw [(F k).space.add_neg_cancel]
            · simp only [hp, ↓reduceIte, R.neg_mul, R.one_mul]
              unfold BanachSpace.sub; rw [(F k).space.zero_add, (F k).space.neg_smul]
        have hM_eq : S_M = (F k).space.finSum (fun j => if j < M then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) L := by
          have haux : ∀ m, M ≤ m →
              (F k).space.finSum (fun j => if j < M then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) m = S_M := by
            intro m hm; induction hm with
            | refl =>
              have haux2 : ∀ r, r ≤ M →
                  (F k).space.finSum (fun j => if j < M then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) r =
                  (F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) r := by
                intro r; induction r with
                | zero => intro _; rfl
                | succ r ihr =>
                  intro hr; rw [(F k).space.finSum_succ, (F k).space.finSum_succ, ihr (by omega)]
                  have hlt : r < M := by omega
                  simp only [hlt, ↓reduceIte]
              exact haux2 M (Nat.le_refl M)
            | @step m' hm' ih =>
              rw [(F k).space.finSum_succ, ih]
              have hle' : M ≤ m' := hm'
              have hnot : ¬(m' < M) := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), (F k).space.add_zero]
          exact (haux L hLM).symm
        have huncond : (F k).space.norm ((F k).space.sub P_n S_L) ≤ (F k).space.norm ((F k).space.sub S_M S_L) := by
          rw [hP_eq, hM_eq]
          dsimp only [S_L]
          rw [hsub_eq (fun j => cPair k j < n) L, hsub_eq (fun j => j < M) L]
          have hfac : (fun j => (F k).space.smul ((if cPair k j < n then (0 : R) else -1) * ((F k).eStar j).toFun (a.seq k)) ((F k).e j)) =
              (fun j => (F k).space.smul ((if cPair k j < n then (0 : R) else 1) * ((if j < M then (0 : R) else -1) * ((F k).eStar j).toFun (a.seq k))) ((F k).e j)) := by
            funext j; congr 1
            by_cases h1 : cPair k j < n
            · simp only [h1, ↓reduceIte, R.zero_mul]
            · have h2 : ¬(j < M) := fun hjM => h1 (Nat.lt_of_lt_of_le (hN0 k hkK j hjM) hn)
              simp only [h1, h2, ↓reduceIte, R.one_mul]
          rw [hfac]
          apply (F k).uncond (fun j => (if j < M then (0 : R) else -1) * ((F k).eStar j).toFun (a.seq k))
            (fun j => if cPair k j < n then 0 else 1) L
          intro j; split
          · rw [R.abs_zero]; exact R.zero_lt_one.1
          · rw [R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1
        have htri2 := (F k).space.norm_sub_le S_M (a.seq k) S_L
        rw [(F k).space.norm_sub_comm (a.seq k) S_L] at htri2
        have hML := hM M (Nat.le_refl M)
        have hSL := hL0 L (Nat.le_max_left _ _)
        have hsum : ε / 2 + δ / 2 + δ / 2 = ε / 2 + δ := by rw [R.add_assoc, R.half_add_half]
        rw [← hsum]
        exact R.le_trans htri1 (R.add_le_add (R.le_trans huncond (R.le_trans htri2 (R.add_le_add hML.1 hSL.1))) hSL.1)
      · -- For k ≥ K: ‖a.seq k‖ < ε/2, and by 1-unconditionality ‖P_n - a_k‖ ≤ ‖a_k‖ < ε/2!
        have hak := hK k (by omega)
        rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)] at hak
        apply R.le_of_forall_pos_le_add
        intro δ hδ
        obtain ⟨L0, hL0⟩ := (F k).expansion (a.seq k) (δ / 2) (R.half_pos hδ)
        let L := Nat.max L0 (n + 1)
        let S_L := (F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) L
        let P_n := (F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) (n + 1)
        have htri1 := (F k).space.norm_sub_le P_n S_L (a.seq k)
        have hP_eq : P_n = (F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) L := by
          have haux : ∀ m, n + 1 ≤ m →
              (F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) m = P_n := by
            intro m hm; induction hm with
            | refl => rfl
            | @step m' hm' ih =>
              rw [(F k).space.finSum_succ, ih]
              have hnot : ¬(cPair k m' < n) := by
                have hge : m' ≤ cPair k m' := by unfold cPair; exact Nat.le_add_left m' _
                have hle' : n + 1 ≤ m' := hm'
                omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), (F k).space.add_zero]
          exact (haux L (Nat.le_max_right _ _)).symm
        have hsub_eq : (F k).space.sub P_n S_L =
            (F k).space.finSum (fun j => (F k).space.smul ((if cPair k j < n then (0 : R) else -1) * ((F k).eStar j).toFun (a.seq k)) ((F k).e j)) L := by
          rw [hP_eq]
          have haux : ∀ m,
              (F k).space.sub
                ((F k).space.finSum (fun j => if cPair k j < n then (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j) else (F k).space.zero) m)
                ((F k).space.finSum (fun j => (F k).space.smul (((F k).eStar j).toFun (a.seq k)) ((F k).e j)) m) =
              (F k).space.finSum (fun j => (F k).space.smul ((if cPair k j < n then (0 : R) else -1) * ((F k).eStar j).toFun (a.seq k)) ((F k).e j)) m := by
            intro m; induction m with
            | zero =>
              rw [(F k).space.finSum_zero, (F k).space.finSum_zero, (F k).space.finSum_zero]
              unfold BanachSpace.sub; rw [(F k).space.add_neg_cancel]
            | succ m ih =>
              rw [(F k).space.finSum_succ, (F k).space.finSum_succ, (F k).space.finSum_succ]
              have hstep : ∀ u1 u2 v1 v2 : (F k).space.carrier,
                  (F k).space.sub ((F k).space.add u1 v1) ((F k).space.add u2 v2) =
                  (F k).space.add ((F k).space.sub u1 u2) ((F k).space.sub v1 v2) := by
                intro u1 u2 v1 v2; unfold BanachSpace.sub
                rw [(F k).space.neg_eq_neg_one_smul ((F k).space.add u2 v2), (F k).space.smul_add,
                    ← (F k).space.neg_eq_neg_one_smul u2, ← (F k).space.neg_eq_neg_one_smul v2,
                    (F k).space.add_assoc, ← (F k).space.add_assoc v1, (F k).space.add_comm v1,
                    (F k).space.add_assoc ((F k).space.neg u2), ← (F k).space.add_assoc]
              rw [hstep, ih]; congr 1
              by_cases hp : cPair k m < n
              · simp only [hp, ↓reduceIte, R.zero_mul, (F k).space.zero_smul]
                unfold BanachSpace.sub; rw [(F k).space.add_neg_cancel]
              · simp only [hp, ↓reduceIte, R.neg_mul, R.one_mul]
                unfold BanachSpace.sub; rw [(F k).space.zero_add, (F k).space.neg_smul]
          exact haux L
        have huncond : (F k).space.norm ((F k).space.sub P_n S_L) ≤ (F k).space.norm S_L := by
          rw [hsub_eq]
          apply (F k).uncond (fun j => ((F k).eStar j).toFun (a.seq k)) (fun j => if cPair k j < n then 0 else -1) L
          intro j; split
          · rw [R.abs_zero]; exact R.zero_lt_one.1
          · rw [R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1
        have hSL_norm : (F k).space.norm S_L ≤ (F k).space.norm (a.seq k) + δ / 2 := by
          have h1 := (F k).space.norm_sub_norm_le S_L (a.seq k)
          have h2 := R.le_trans (R.le_abs _) h1
          have h3 := R.le_trans h2 (hL0 L (Nat.le_max_left _ _)).1
          have h4 := R.add_le_add_right h3 ((F k).space.norm (a.seq k))
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm (δ / 2)] at h4
          exact h4
        have hsum : ε / 2 + δ / 2 + δ / 2 = ε / 2 + δ := by rw [R.add_assoc, R.half_add_half]
        rw [← hsum]
        exact R.le_trans htri1 (R.add_le_add (R.le_trans huncond (R.le_trans hSL_norm (R.add_le_add_right hak.1 _)))
          (hL0 L (Nat.le_max_left _ _)).1)
    have hlt : ε / 2 < ε := by
      have := R.add_lt_add_left (R.half_pos hε) (ε / 2); rw [R.add_zero, R.half_add_half] at this; exact this
    exact R.lt_of_le_of_lt hle hlt
  uncond := fun a θ N hθ => by
    -- Helper: k-th component of finSum_{i<N} (f i • e i) equals finSum_{j<N+1} (if cPair k j < N then f (cPair k j) else 0) • e j
    have hcomp : ∀ (f : Nat → R) (n k : Nat),
        ((c0Sum_Banach F).finSum (fun i => (c0Sum_Banach F).smul (f i) (c0SumBasis F i)) n).seq k =
        (F k).space.finSum (fun j => (F k).space.smul (if cPair k j < n then f (cPair k j) else 0) ((F k).e j)) (n + 1) := by
      intro f n k
      have hge_j : ∀ j, j ≤ cPair k j := fun j => by unfold cPair; omega
      induction n with
      | zero =>
        rw [(c0Sum_Banach F).finSum_zero, (F k).space.finSum_succ, (F k).space.finSum_zero]
        simp only [Nat.not_lt_zero, ↓reduceIte, (F k).space.zero_smul, (F k).space.zero_add]; rfl
      | succ n ih =>
        rw [(c0Sum_Banach F).finSum_succ]
        change (F k).space.add _ ((F k).space.smul (f n) ((c0SumBasis F n).seq k)) = _
        rw [ih]
        have hlast : (F k).space.finSum (fun j => (F k).space.smul (if cPair k j < n + 1 then f (cPair k j) else 0) ((F k).e j)) (n + 2) =
            (F k).space.finSum (fun j => (F k).space.smul (if cPair k j < n + 1 then f (cPair k j) else 0) ((F k).e j)) (n + 1) := by
          rw [(F k).space.finSum_succ]
          have hnot : ¬(cPair k (n + 1) < n + 1) := by have := hge_j (n + 1); omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), (F k).space.zero_smul, (F k).space.add_zero]
        rw [hlast]
        dsimp [c0SumBasis]
        by_cases hk : k = (cUnpair n).1
        · simp only [hk, ↓reduceDIte]
          have htr : ∀ (k1 k2 : Nat) (h : k1 = k2) (m : Nat),
              (F k1).space.smul (f n) (h ▸ (F k2).e m) = (F k1).space.smul (f n) ((F k1).e m) := by
            intro k1 k2 h m; subst h; rfl
          rw [htr k (cUnpair n).1 hk (cUnpair n).2]
          let m0 := (cUnpair n).2
          have hpair_eq : cPair k m0 = n := by rw [hk]; exact cPair_cUnpair n
          have hm0_lt : m0 < n + 1 := by have := hge_j m0; omega
          have hadd_one : ∀ L,
              (F k).space.add
                ((F k).space.finSum (fun j => (F k).space.smul (if cPair k j < n then f (cPair k j) else 0) ((F k).e j)) L)
                (if m0 < L then (F k).space.smul (f n) ((F k).e m0) else (F k).space.zero) =
              (F k).space.finSum (fun j => (F k).space.smul (if cPair k j < n + 1 then f (cPair k j) else 0) ((F k).e j)) L := by
            intro L; induction L with
            | zero =>
              rw [(F k).space.finSum_zero, (F k).space.finSum_zero]
              simp only [Nat.not_lt_zero, ↓reduceIte, (F k).space.add_zero]
            | succ L ihL =>
              rw [(F k).space.finSum_succ, (F k).space.finSum_succ]
              by_cases hLm : L = m0
              · rw [hLm] at ihL ⊢
                have h1 : ¬(cPair k m0 < n) := by omega
                have h2 : cPair k m0 < n + 1 := by omega
                have h3 : ¬(m0 < m0) := Nat.lt_irrefl m0
                have h4 : m0 < m0 + 1 := Nat.lt_succ_self m0
                simp only [h1, h2, h3, h4, ↓reduceIte, (F k).space.zero_smul, (F k).space.add_zero] at ihL ⊢
                rw [ihL, hpair_eq]
              · have hneq : cPair k L ≠ n := by
                  intro heq; apply hLm
                  have hu := congrArg cUnpair heq; rw [cUnpair_cPair] at hu
                  exact congrArg Prod.snd hu
                have heq1 : (cPair k L < n) ↔ (cPair k L < n + 1) := by omega
                have heq2 : (m0 < L) ↔ (m0 < L + 1) := by omega
                rw [(F k).space.add_assoc, (F k).space.add_comm ((F k).space.smul (if cPair k L < n then _ else _) _),
                    ← (F k).space.add_assoc,
                    show (if m0 < L + 1 then (F k).space.smul (f n) ((F k).e m0) else (F k).space.zero) =
                         (if m0 < L then (F k).space.smul (f n) ((F k).e m0) else (F k).space.zero) by simp only [heq2],
                    ihL,
                    show (if cPair k L < n then f (cPair k L) else 0) =
                         (if cPair k L < n + 1 then f (cPair k L) else 0) by simp only [heq1]]
          have h := hadd_one (n + 1)
          simp only [hm0_lt, ↓reduceIte] at h; rw [← hk]; exact h
        · rw [dite_eq_right_iff.mpr (fun h => absurd h hk), (F k).space.smul_zero, (F k).space.add_zero]
          congr 1; funext j
          have hneq : cPair k j ≠ n := fun heq => hk (by have := congrArg cUnpair heq; rw [cUnpair_cPair] at this; exact congrArg Prod.fst this)
          have heq : (cPair k j < n) ↔ (cPair k j < n + 1) := by omega
          simp only [heq]
    apply c0SumNorm_le; intro k
    rw [hcomp (fun i => θ i * a i) N k]
    have hfac : (fun j => (F k).space.smul (if cPair k j < N then θ (cPair k j) * a (cPair k j) else 0) ((F k).e j)) =
        (fun j => (F k).space.smul (θ (cPair k j) * (if cPair k j < N then a (cPair k j) else 0)) ((F k).e j)) := by
      funext j; split; rfl; rw [R.mul_zero]
    rw [hfac]
    have h1 := (F k).uncond (fun j => if cPair k j < N then a (cPair k j) else 0) (fun j => θ (cPair k j)) (N + 1) (fun j => hθ (cPair k j))
    rw [← hcomp a N k] at h1
    exact R.le_trans h1 (c0SumNorm_ge _ k)

-- The space (∑ ℓ_q)_{c_0} from Problem 3 of Kim & Zheng (2020)
noncomputable def c0_sum_lq (q : R) (hq : 1 < q) : UncondBasisSpace :=
  c0_sum_family (fun _ => lq_space q hq)

-- ============================================================================
-- SECTION 5: COMPLETE RESOLUTION OF PROBLEM 3 (KIM & ZHENG 2020)
-- ============================================================================

-- Section 5A: Helper lemmas and Sub-basis Monotonicity (Lemma 5.1)

theorem R_Banach_finSum (f : Nat → R) (N : Nat) : R_Banach.finSum f N = R.finSum f N := by
  induction N with
  | zero => rw [R_Banach.finSum_zero, R.finSum_zero]
  | succ N ih => rw [R_Banach.finSum_succ, R.finSum_succ, ih]

theorem BLin.map_hasSum {X Y : BanachSpace} (T : BLin X Y) (f : Nat → X.carrier) (x : X.carrier)
    (h : X.HasSum f x) : Y.HasSum (fun n => T.toFun (f n)) (T.toFun x) := by
  intro ε hε
  have hC : 0 < T.opNorm + 1 :=
    R.lt_of_le_of_lt T.opNorm_nonneg (by have := R.add_lt_add_left R.zero_lt_one T.opNorm; rw [R.add_zero] at this; exact this)
  obtain ⟨N, hN⟩ := h (ε / (T.opNorm + 1)) (R.div_pos hε hC)
  refine ⟨N, fun n hn => ?_⟩
  rw [← T.map_finSum, ← T.map_sub]
  have h1 := T.norm_apply_le (X.sub (X.finSum f n) x)
  have h2 := R.mul_le_mul_of_nonneg_right
    (by have := R.add_le_add_left R.zero_lt_one.1 T.opNorm; rw [R.add_zero] at this; exact this)
    (X.norm_nonneg (X.sub (X.finSum f n) x))
  have h3 := R.mul_pos hC (R.sub_pos.mpr (hN n hn))
  rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
      R.mul_comm (T.opNorm + 1) (ε / (T.opNorm + 1)), R.div_mul_cancel (R.ne_of_gt hC),
      ← R.sub_eq_add_neg] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) (R.sub_pos.mp h3)

theorem BLin.comp_opNorm_le {X Y Z : BanachSpace} (S : BLin Y Z) (T : BLin X Y) :
    (S.comp T).opNorm ≤ S.opNorm * T.opNorm := by
  apply (S.comp T).opNorm_le (R.mul_nonneg S.opNorm_nonneg T.opNorm_nonneg)
  intro x
  change Z.norm (S.toFun (T.toFun x)) ≤ (S.opNorm * T.opNorm) * X.norm x
  rw [R.mul_assoc]
  exact R.le_trans (S.norm_apply_le (T.toFun x)) (R.mul_le_mul_of_nonneg_left (T.norm_apply_le x) S.opNorm_nonneg)

-- Dual of c_0 has ℓ_1-norm bounded by operator norm
theorem c0_dual_l1_bound (f : BLin c0_space.space R_Banach) (N : Nat) :
    R.finSum (fun n => R.abs (f.toFun (c0_space.e n))) N ≤ f.opNorm := by
  let σ : Nat → R := fun n => if 0 ≤ f.toFun (c0_space.e n) then (1 : R) else -1
  let v : c0_space.space.carrier :=
    c0_space.space.finSum (fun n => c0_space.space.smul (σ n) (c0_space.e n)) N
  have hv_val : f.toFun v = R.finSum (fun n => R.abs (f.toFun (c0_space.e n))) N := by
    dsimp [v]; rw [f.map_finSum, R_Banach_finSum]
    congr 1; funext n
    rw [f.map_smul]; change σ n * f.toFun (c0_space.e n) = R.abs (f.toFun (c0_space.e n))
    dsimp [σ]; by_cases h : 0 ≤ f.toFun (c0_space.e n)
    · simp only [h, ↓reduceIte, R.one_mul, R.abs_of_nonneg h]
    · simp only [h, ↓reduceIte, R.neg_mul, R.one_mul]
      exact (R.abs_of_nonpos (R.not_lt_iff_le.mp (fun hlt => h hlt.1))).symm
  have hv_seq : ∀ m k,
      (c0_space.space.finSum (fun n => c0_space.space.smul (σ n) (c0_space.e n)) m).seq k =
      if k < m then σ k else 0 := by
    intro m k; induction m with
    | zero => rw [c0_space.space.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
    | succ m ih =>
      rw [c0_space.space.finSum_succ]
      change (c0_space.space.finSum (fun n => c0_space.space.smul (σ n) (c0_space.e n)) m).seq k +
        σ m * (if k = m then (1 : R) else 0) = if k < m + 1 then σ k else 0
      rw [ih]
      by_cases hkm : k = m
      · subst hkm
        have h1 : ¬(k < k) := Nat.lt_irrefl k
        have h2 : k < k + 1 := Nat.lt_succ_self k
        simp only [h1, h2, ↓reduceIte, R.mul_one, R.zero_add]
      · have heq : (k < m) ↔ (k < m + 1) := by omega
        simp only [hkm, ↓reduceIte, R.mul_zero, R.add_zero, heq]
  have hv_norm : c0_space.space.norm v ≤ 1 := by
    apply c0Norm_le; intro k
    change R.abs (v.seq k) ≤ 1
    rw [hv_seq N k]
    split
    · dsimp [σ]; split
      · rw [R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1
      · rw [R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1
    · rw [R.abs_zero]; exact R.zero_lt_one.1
  have h1 := f.norm_apply_le v
  change R.abs (f.toFun v) ≤ f.opNorm * c0_space.space.norm v at h1
  rw [hv_val] at h1
  have hnonneg : 0 ≤ R.finSum (fun n => R.abs (f.toFun (c0_space.e n))) N :=
    R.finSum_nonneg (fun n => R.abs_nonneg _) N
  rw [R.abs_of_nonneg hnonneg] at h1
  have h2 := R.mul_le_mul_of_nonneg_left hv_norm f.opNorm_nonneg
  rw [R.mul_one] at h2
  exact R.le_trans h1 h2

-- Each term x m of a sequence belongs to c0_co x
theorem c0_mem_c0_co (X : BanachSpace) (x : Nat → X.carrier) (m : Nat) :
    E_co c0_space X x (x m) := by
  refine ⟨c0_space.eStar m, c0_space.eStar_opNorm_le_one m, ?_⟩
  intro ε hε
  refine ⟨m + 1, fun n hn => ?_⟩
  have hsum : ∀ L, X.finSum (fun i => X.smul ((c0_space.eStar m).toFun (c0_space.e i)) (x i)) L =
      if m < L then x m else X.zero := by
    intro L; induction L with
    | zero => rw [X.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]
    | succ L ih =>
      rw [X.finSum_succ, ih, c0_space.biorth]
      by_cases hLm : m = L
      · subst hLm
        have h1 : ¬(m < m) := Nat.lt_irrefl m
        have h2 : m < m + 1 := Nat.lt_succ_self m
        simp only [h1, h2, ↓reduceIte, X.one_smul, X.zero_add]
      · have heq : (m < L) ↔ (m < L + 1) := by omega
        simp only [hLm, ↓reduceIte, X.zero_smul, X.add_zero, heq]
  rw [hsum n]
  have hmn : m < n := by omega
  simp only [hmn, ↓reduceIte]
  unfold BanachSpace.sub; rw [X.add_neg_cancel, X.norm_zero]; exact hε

-- Characterization of IsESeq for c_0: ‖x n‖ → 0
theorem c0_isESeq_iff_tendsto_zero (X : BanachSpace) (x : Nat → X.carrier) :
    IsESeq c0_space X x ↔ R.Tendsto (fun n => X.norm (x n)) 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have hseq : ∀ k, s.seq k = X.norm (x k) := by
      intro k
      have hk := (c0_space.eStar k).map_hasSum _ _ hs
      have hconst : R.Tendsto (fun n => R.finSum (fun i => ((c0_space.eStar k).toFun (c0_space.space.smul (X.norm (x i)) (c0_space.e i)))) n) (X.norm (x k)) := by
        intro ε hε
        refine ⟨k + 1, fun n hn => ?_⟩
        have hsum : ∀ L, R.finSum (fun i => ((c0_space.eStar k).toFun (c0_space.space.smul (X.norm (x i)) (c0_space.e i)))) L =
            if k < L then X.norm (x k) else 0 := by
          intro L; induction L with
          | zero => rw [R.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]
          | succ L ih =>
            rw [R.finSum_succ, ih, (c0_space.eStar k).map_smul, c0_space.biorth]
            change (if k < L then X.norm (x k) else 0) + X.norm (x L) * (if k = L then 1 else 0) = _
            by_cases hLk : k = L
            · subst hLk
              have h1 : ¬(k < k) := Nat.lt_irrefl k
              have h2 : k < k + 1 := Nat.lt_succ_self k
              simp only [h1, h2, ↓reduceIte, R.mul_one, R.zero_add]
            · have heq : (k < L) ↔ (k < L + 1) := by omega
              simp only [hLk, ↓reduceIte, R.mul_zero, R.add_zero, heq]
        dsimp only; rw [hsum n]
        have hkn : k < n := by omega
        simp only [hkn, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε
      have hk' : R.Tendsto (fun n => R.finSum (fun i => ((c0_space.eStar k).toFun (c0_space.space.smul (X.norm (x i)) (c0_space.e i)))) n) ((c0_space.eStar k).toFun s) := by
        intro ε hε; obtain ⟨N, hN⟩ := hk ε hε
        refine ⟨N, fun n hn => ?_⟩
        have h := hN n hn
        change R.abs (R_Banach.finSum _ n - _) < ε at h
        rw [R_Banach_finSum] at h; exact h
      have heq := R.tendsto_unique hk' hconst
      exact heq
    intro ε hε
    obtain ⟨N, hN⟩ := s.tendsto_zero ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    change R.abs (R.abs (s.seq n) - 0) < ε at h
    rw [hseq n, R.abs_of_nonneg (X.norm_nonneg _)] at h
    exact h
  · intro ht
    let s : c0Elem R_Banach := ⟨fun n => X.norm (x n), fun ε hε => by
      obtain ⟨N, hN⟩ := ht ε hε
      refine ⟨N, fun n hn => ?_⟩
      change R.abs (R.abs (X.norm (x n)) - 0) < ε
      rw [R.abs_of_nonneg (X.norm_nonneg _)]
      exact hN n hn⟩
    exact ⟨s, c0_space.expansion s⟩

-- Lemma 5.1: Sub-basis Monotonicity for (∑ F_k)_{c_0}
-- For ANY family F of Banach spaces with normalized 1-unconditional bases,
-- HasEAP (c0_sum_family F) Z → HasEAP c0_space Z.
theorem hasEAP_c0_of_c0_sum_family (F : Nat → UncondBasisSpace) (Z : BanachSpace)
    (h : HasEAP (c0_sum_family F) Z) : HasEAP c0_space Z := by
  intro K ⟨z, hz_seq, hz_co⟩ ε hε
  have hz_tend : R.Tendsto (fun k => Z.norm (z k)) 0 := (c0_isESeq_iff_tendsto_zero Z z).mp hz_seq
  -- Embed z into c0_sum_family F at coordinate (k, 0)
  let w : Nat → Z.carrier := fun n => if (cUnpair n).2 = 0 then z (cUnpair n).1 else Z.zero
  have hw_seq : IsESeq (c0_sum_family F) Z w := by
    let sF : c0SumElem F :=
      ⟨fun k => (F k).space.smul (Z.norm (z k)) ((F k).e 0),
       fun δ hδ => by
         obtain ⟨N, hN⟩ := hz_tend δ hδ
         refine ⟨N, fun k hk => ?_⟩
         dsimp only
         rw [(F k).space.norm_smul, (F k).norm_e, R.mul_one, R.abs_of_nonneg (Z.norm_nonneg _)]
         exact hN k hk⟩
    refine ⟨sF, ?_⟩
    have hexp := (c0_sum_family F).expansion sF
    have hterm : (fun n => (c0_sum_family F).space.smul (((c0_sum_family F).eStar n).toFun sF) ((c0_sum_family F).e n)) =
        (fun n => (c0_sum_family F).space.smul (Z.norm (w n)) ((c0_sum_family F).e n)) := by
      funext n; congr 1
      change ((F (cUnpair n).1).eStar (cUnpair n).2).toFun ((F (cUnpair n).1).space.smul (Z.norm (z (cUnpair n).1)) ((F (cUnpair n).1).e 0)) = Z.norm (w n)
      rw [((F (cUnpair n).1).eStar (cUnpair n).2).map_smul, (F (cUnpair n).1).biorth]
      change Z.norm (z (cUnpair n).1) * (if (cUnpair n).2 = 0 then 1 else 0) = Z.norm (w n)
      dsimp [w]
      split
      · rw [R.mul_one]
      · rw [R.mul_zero, Z.norm_zero]
    rw [← hterm]; exact hexp
  -- Define norm-1 projection P : (c0_sum_family F).space → c0_space.space
  let Pfun : (c0_sum_family F).space.carrier → c0_space.space.carrier := fun a =>
    ⟨fun k => ((F k).eStar 0).toFun (a.seq k),
     fun δ hδ => by
       obtain ⟨N, hN⟩ := a.tendsto_zero δ hδ
       refine ⟨N, fun k hk => ?_⟩
       have h1 := hN k hk
       dsimp only at h1 ⊢
       rw [R.sub_zero, R.abs_of_nonneg ((F k).space.norm_nonneg _)] at h1
       rw [R.sub_zero, R.abs_of_nonneg (R.abs_nonneg _)]
       have h2 := ((F k).eStar 0).norm_apply_le (a.seq k)
       change R.abs (((F k).eStar 0).toFun (a.seq k)) ≤ ((F k).eStar 0).opNorm * (F k).space.norm (a.seq k) at h2
       have h3 := R.mul_le_mul_of_nonneg_right ((F k).eStar_opNorm_le_one 0) ((F k).space.norm_nonneg (a.seq k))
       rw [R.one_mul] at h3
       exact R.lt_of_le_of_lt (R.le_trans h2 h3) h1⟩
  have hP_bdd : ∀ a, c0_space.space.norm (Pfun a) ≤ 1 * (c0_sum_family F).space.norm a := by
    intro a; rw [R.one_mul]
    apply c0Norm_le; intro k
    change R.abs (((F k).eStar 0).toFun (a.seq k)) ≤ c0SumNorm a
    have h1 := ((F k).eStar 0).norm_apply_le (a.seq k)
    change R.abs (((F k).eStar 0).toFun (a.seq k)) ≤ ((F k).eStar 0).opNorm * (F k).space.norm (a.seq k) at h1
    have h2 := R.mul_le_mul_of_nonneg_right ((F k).eStar_opNorm_le_one 0) ((F k).space.norm_nonneg (a.seq k))
    rw [R.one_mul] at h2
    exact R.le_trans (R.le_trans h1 h2) (c0SumNorm_ge a k)
  let P : BLin (c0_sum_family F).space c0_space.space :=
    ⟨Pfun,
     fun a b => by apply c0Elem.ext; intro k; exact ((F k).eStar 0).map_add (a.seq k) (b.seq k),
     fun c a => by apply c0Elem.ext; intro k; exact ((F k).eStar 0).map_smul c (a.seq k),
     ⟨1, R.zero_lt_one.1, hP_bdd⟩⟩
  have hP_norm : P.opNorm ≤ 1 := P.opNorm_le R.zero_lt_one.1 hP_bdd
  -- Show K is (c0_sum_family F)-compact via w
  have hK_comp : IsECompact (c0_sum_family F) Z K := by
    refine ⟨w, hw_seq, fun y hy => ?_⟩
    obtain ⟨fStar, hf_norm, hf_sum⟩ := hz_co y hy
    let eStar : BLin (c0_sum_family F).space R_Banach := fStar.comp P
    have he_norm : eStar.opNorm ≤ 1 := by
      have h1 := fStar.comp_opNorm_le P
      have h2 := R.mul_le_mul_of_nonneg_right hf_norm P.opNorm_nonneg
      rw [R.one_mul] at h2
      exact R.le_trans h1 (R.le_trans h2 hP_norm)
    have he_eval : ∀ n, eStar.toFun ((c0_sum_family F).e n) =
        if (cUnpair n).2 = 0 then fStar.toFun (c0_space.e (cUnpair n).1) else 0 := by
      intro n
      by_cases hm : (cUnpair n).2 = 0
      · simp only [hm, ↓reduceIte]
        have hPe : P.toFun ((c0_sum_family F).e n) = c0_space.e (cUnpair n).1 := by
          apply c0Elem.ext; intro k
          change ((F k).eStar 0).toFun ((c0SumBasis F n).seq k) = if k = (cUnpair n).1 then 1 else 0
          dsimp [c0SumBasis]
          by_cases hk : k = (cUnpair n).1
          · simp only [hk, ↓reduceDIte, ↓reduceIte]
            have hcast : ∀ (k1 k2 : Nat) (h : k1 = k2) (m : Nat),
                ((F k1).eStar 0).toFun (h ▸ (F k2).e m) = if 0 = m then (1 : R) else 0 := by
              intro k1 k2 h m; subst h; exact (F k1).biorth 0 m
            rw [hcast _ _ hk (cUnpair n).2, hm]; simp only [↓reduceIte]
          · simp only [hk, ↓reduceDIte, ↓reduceIte, ((F k).eStar 0).map_zero]
        exact congrArg fStar.toFun hPe
      · simp only [hm, ↓reduceIte]
        have hPe : P.toFun ((c0_sum_family F).e n) = c0_space.space.zero := by
          apply c0Elem.ext; intro k
          change ((F k).eStar 0).toFun ((c0SumBasis F n).seq k) = 0
          dsimp [c0SumBasis]
          by_cases hk : k = (cUnpair n).1
          · simp only [hk, ↓reduceDIte]
            have hcast : ∀ (k1 k2 : Nat) (h : k1 = k2) (m : Nat),
                ((F k1).eStar 0).toFun (h ▸ (F k2).e m) = if 0 = m then (1 : R) else 0 := by
              intro k1 k2 h m; subst h; exact (F k1).biorth 0 m
            rw [hcast _ _ hk (cUnpair n).2]
            have hne : 0 ≠ (cUnpair n).2 := fun h => hm h.symm
            simp only [hne, ↓reduceIte]
          · simp only [hk, ↓reduceDIte, ((F k).eStar 0).map_zero]
        change fStar.toFun (P.toFun ((c0_sum_family F).e n)) = 0
        rw [hPe, fStar.map_zero]
    refine ⟨eStar, he_norm, fun δ hδ => ?_⟩
    obtain ⟨K1, hK1⟩ := hz_tend (δ / 2) (R.half_pos hδ)
    obtain ⟨K2, hK2⟩ := hf_sum (δ / 2) (R.half_pos hδ)
    let K0 := Nat.max K1 K2
    let N0 := cPair K0 0 + 1
    refine ⟨N0, fun N hN => ?_⟩
    have hge_c0 : ∀ k, k ≤ cPair k 0 := by
      intro k; cases k with
      | zero => unfold cPair; omega
      | succ k =>
        unfold cPair; simp only [Nat.add_zero]
        have h1 : (k + 1) * 2 ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (k + 1) (by omega)
        have h2 := Nat.div_le_div_right (c := 2) h1
        have h3 : (k + 1) * 2 / 2 = k + 1 := Nat.mul_div_cancel (k + 1) (by omega)
        omega
    -- Reindex partial sum ∑_{n<N} eStar(e_n) • w n = ∑_{k<M} (if cPair k 0 < N then fStar(e_k) • z k else 0)
    have hreidx : ∀ n, Z.finSum (fun i => Z.smul (eStar.toFun ((c0_sum_family F).e i)) (w i)) n =
        Z.finSum (fun k => if cPair k 0 < n then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (n + 1) := by
      intro n
      have hge : ∀ k, k ≤ cPair k 0 := hge_c0
      induction n with
      | zero =>
        rw [Z.finSum_zero, Z.finSum_succ, Z.finSum_zero]
        simp only [Nat.not_lt_zero, ↓reduceIte, Z.zero_add]
      | succ n ih =>
        rw [Z.finSum_succ, ih]
        have hlast : Z.finSum (fun k => if cPair k 0 < n + 1 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (n + 2) =
            Z.finSum (fun k => if cPair k 0 < n + 1 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (n + 1) := by
          rw [Z.finSum_succ]
          have hnot : ¬(cPair (n + 1) 0 < n + 1) := by have := hge (n + 1); omega
          simp only [hnot, ↓reduceIte, Z.add_zero]
        rw [hlast, he_eval n]
        by_cases hm : (cUnpair n).2 = 0
        · simp only [hm, ↓reduceIte]
          have hw_n : w n = z (cUnpair n).1 := by dsimp [w]; simp only [hm, ↓reduceIte]
          rw [hw_n]
          let k0 := (cUnpair n).1
          have hpair : cPair k0 0 = n := by dsimp [k0]; rw [← hm]; exact cPair_cUnpair n
          have hk0_lt : k0 < n + 1 := by have := hge k0; omega
          have hadd : ∀ L,
              Z.add (Z.finSum (fun k => if cPair k 0 < n then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) L)
                (if k0 < L then Z.smul (fStar.toFun (c0_space.e k0)) (z k0) else Z.zero) =
              Z.finSum (fun k => if cPair k 0 < n + 1 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) L := by
            intro L; induction L with
            | zero => rw [Z.finSum_zero, Z.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte, Z.add_zero]
            | succ L ihL =>
              rw [Z.finSum_succ, Z.finSum_succ]
              by_cases hLk : L = k0
              · rw [hLk] at ihL ⊢
                have h1 : ¬(cPair k0 0 < n) := by omega
                have h2 : cPair k0 0 < n + 1 := by omega
                have h3 : ¬(k0 < k0) := Nat.lt_irrefl k0
                have h4 : k0 < k0 + 1 := Nat.lt_succ_self k0
                simp only [h1, h2, h3, h4, ↓reduceIte, Z.add_zero] at ihL ⊢
                rw [ihL]
              · have hneq : cPair L 0 ≠ n := by
                  intro heq; apply hLk
                  have hu := congrArg cUnpair heq; rw [cUnpair_cPair] at hu
                  exact congrArg Prod.fst hu
                have heq1 : (cPair L 0 < n) ↔ (cPair L 0 < n + 1) := by omega
                have heq2 : (k0 < L) ↔ (k0 < L + 1) := by omega
                rw [Z.add_assoc, Z.add_comm (if cPair L 0 < n then _ else _), ← Z.add_assoc,
                    show (if k0 < L + 1 then Z.smul (fStar.toFun (c0_space.e k0)) (z k0) else Z.zero) =
                         (if k0 < L then Z.smul (fStar.toFun (c0_space.e k0)) (z k0) else Z.zero) by simp only [heq2],
                    ihL,
                    show (if cPair L 0 < n then Z.smul (fStar.toFun (c0_space.e L)) (z L) else Z.zero) =
                         (if cPair L 0 < n + 1 then Z.smul (fStar.toFun (c0_space.e L)) (z L) else Z.zero) by simp only [heq1]]
          have h1 := hadd (n + 1)
          simp only [hk0_lt, ↓reduceIte] at h1
          exact h1
        · simp only [hm, ↓reduceIte, Z.zero_smul, Z.add_zero]
          congr 1; funext k
          have hneq : cPair k 0 ≠ n := by
            intro heq; apply hm
            have hu := congrArg cUnpair heq; rw [cUnpair_cPair] at hu
            exact (congrArg Prod.snd hu).symm
          have heq : (cPair k 0 < n) ↔ (cPair k 0 < n + 1) := by omega
          simp only [heq]
    rw [hreidx N]
    let S_K := Z.finSum (fun k => Z.smul (fStar.toFun (c0_space.e k)) (z k)) K0
    let S_N := Z.finSum (fun k => if cPair k 0 < N then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (N + 1)
    have htri := Z.norm_sub_le S_N S_K y
    -- Show K0 ≤ N + 1
    have hKN : K0 ≤ N + 1 := by
      have hge : K0 ≤ cPair K0 0 := hge_c0 K0
      omega
    -- Rewrite S_K as finSum up to N + 1 with indicator k < K0
    have hSK_eq : S_K = Z.finSum (fun k => if k < K0 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (N + 1) := by
      have haux : ∀ m, K0 ≤ m →
          Z.finSum (fun k => if k < K0 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) m = S_K := by
        intro m hm; induction hm with
        | refl =>
          have haux2 : ∀ r, r ≤ K0 →
              Z.finSum (fun k => if k < K0 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) r =
              Z.finSum (fun k => Z.smul (fStar.toFun (c0_space.e k)) (z k)) r := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr =>
              intro hr; rw [Z.finSum_succ, Z.finSum_succ, ihr (by omega)]
              have hlt : r < K0 := by omega
              simp only [hlt, ↓reduceIte]
          exact haux2 K0 (Nat.le_refl K0)
        | @step m' hm' ih =>
          rw [Z.finSum_succ, ih]
          have hle' : K0 ≤ m' := hm'
          have hnot : ¬(m' < K0) := by omega
          simp only [hnot, ↓reduceIte, Z.add_zero]
      exact (haux (N + 1) hKN).symm
    -- For k < K0, cPair k 0 < N
    have hlt_N : ∀ k, k < K0 → cPair k 0 < N := by
      intro k hk
      have hmono : cPair k 0 ≤ cPair K0 0 := by
        unfold cPair
        have h1 : (k + 0) * (k + 0 + 1) ≤ (K0 + 0) * (K0 + 0 + 1) := Nat.mul_le_mul (by omega) (by omega)
        have h2 := Nat.div_le_div_right (c := 2) h1
        omega
      omega
    -- S_N - S_K = finSum_{k<N+1} (if ¬(k < K0) ∧ cPair k 0 < N then fStar(e_k) • z k else 0)
    have hdiff : Z.sub S_N S_K =
        Z.finSum (fun k => if ¬(k < K0) ∧ cPair k 0 < N then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (N + 1) := by
      dsimp only [S_N]; rw [hSK_eq]
      have haux : ∀ m,
          Z.sub
            (Z.finSum (fun k => if cPair k 0 < N then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) m)
            (Z.finSum (fun k => if k < K0 then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) m) =
          Z.finSum (fun k => if ¬(k < K0) ∧ cPair k 0 < N then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) m := by
        intro m; induction m with
        | zero =>
          rw [Z.finSum_zero, Z.finSum_zero, Z.finSum_zero]
          unfold BanachSpace.sub; rw [Z.add_neg_cancel]
        | succ m ih =>
          rw [Z.finSum_succ, Z.finSum_succ, Z.finSum_succ]
          have hstep : ∀ u1 u2 v1 v2 : Z.carrier,
              Z.sub (Z.add u1 v1) (Z.add u2 v2) = Z.add (Z.sub u1 u2) (Z.sub v1 v2) := by
            intro u1 u2 v1 v2; unfold BanachSpace.sub
            rw [Z.neg_eq_neg_one_smul (Z.add u2 v2), Z.smul_add,
                ← Z.neg_eq_neg_one_smul u2, ← Z.neg_eq_neg_one_smul v2,
                Z.add_assoc, ← Z.add_assoc v1, Z.add_comm v1,
                Z.add_assoc (Z.neg u2), ← Z.add_assoc]
          rw [hstep, ih]; congr 1
          by_cases hmK : m < K0
          · have hmN : cPair m 0 < N := hlt_N m hmK
            have hnot : ¬(¬(m < K0) ∧ cPair m 0 < N) := fun h => h.1 hmK
            rw [ite_eq_left_iff.mpr (fun h => absurd hmN h),
                ite_eq_left_iff.mpr (fun h => absurd hmK h),
                ite_eq_right_iff.mpr (fun h => absurd h hnot)]
            unfold BanachSpace.sub; rw [Z.add_neg_cancel]
          · by_cases hmN : cPair m 0 < N
            · have hboth : ¬(m < K0) ∧ cPair m 0 < N := ⟨hmK, hmN⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hmN h),
                  ite_eq_right_iff.mpr (fun h => absurd h hmK),
                  ite_eq_left_iff.mpr (fun h => absurd hboth h)]
              unfold BanachSpace.sub; rw [Z.neg_eq_neg_one_smul, Z.smul_zero, Z.add_zero]
            · have hnot : ¬(¬(m < K0) ∧ cPair m 0 < N) := fun h => hmN h.2
              rw [ite_eq_right_iff.mpr (fun h => absurd h hmN),
                  ite_eq_right_iff.mpr (fun h => absurd h hmK),
                  ite_eq_right_iff.mpr (fun h => absurd h hnot)]
              unfold BanachSpace.sub; rw [Z.add_neg_cancel]
      exact haux (N + 1)
    have hdiff_le : Z.norm (Z.sub S_N S_K) ≤ δ / 2 := by
      rw [hdiff]
      have h1 := Z.norm_finSum_le (fun k => if ¬(k < K0) ∧ cPair k 0 < N then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero) (N + 1)
      have h2 : R.finSum (fun k => Z.norm (if ¬(k < K0) ∧ cPair k 0 < N then Z.smul (fStar.toFun (c0_space.e k)) (z k) else Z.zero)) (N + 1) ≤
          R.finSum (fun k => R.abs (fStar.toFun (c0_space.e k)) * (δ / 2)) (N + 1) := by
        apply R.finSum_le_finSum; intro k
        split
        · rename_i hcond
          rw [Z.norm_smul]
          have hk1 : K1 ≤ k := Nat.le_trans (Nat.le_max_left K1 K2) (Nat.le_of_not_lt hcond.1)
          have hzk := hK1 k hk1
          dsimp only at hzk
          rw [R.sub_zero, R.abs_of_nonneg (Z.norm_nonneg _)] at hzk
          exact R.mul_le_mul_of_nonneg_left hzk.1 (R.abs_nonneg _)
        · rw [Z.norm_zero]; exact R.mul_nonneg (R.abs_nonneg _) (R.half_pos hδ).1
      have h3 : R.finSum (fun k => R.abs (fStar.toFun (c0_space.e k)) * (δ / 2)) (N + 1) =
          R.finSum (fun k => R.abs (fStar.toFun (c0_space.e k))) (N + 1) * (δ / 2) := by
        have haux : ∀ m, R.finSum (fun k => R.abs (fStar.toFun (c0_space.e k)) * (δ / 2)) m =
            R.finSum (fun k => R.abs (fStar.toFun (c0_space.e k))) m * (δ / 2) := by
          intro m; induction m with
          | zero => rw [R.finSum_zero, R.finSum_zero, R.zero_mul]
          | succ m ih => rw [R.finSum_succ, R.finSum_succ, ih, R.right_distrib]
        exact haux (N + 1)
      have h4 : R.finSum (fun k => R.abs (fStar.toFun (c0_space.e k))) (N + 1) * (δ / 2) ≤ 1 * (δ / 2) :=
        R.mul_le_mul_of_nonneg_right (R.le_trans (c0_dual_l1_bound fStar (N + 1)) hf_norm) (R.half_pos hδ).1
      rw [R.one_mul] at h4
      exact R.le_trans h1 (R.le_trans h2 (h3 ▸ h4))
    have hSK_y := hK2 K0 (Nat.le_max_right K1 K2)
    have hsum : Z.norm (Z.sub S_N S_K) + Z.norm (Z.sub S_K y) < δ := by
      have h1 := R.add_le_add_right hdiff_le (Z.norm (Z.sub S_K y))
      have h2 := R.add_lt_add_left hSK_y (δ / 2)
      rw [R.half_add_half] at h2
      exact R.lt_of_le_of_lt h1 h2
    exact R.lt_of_le_of_lt htri hsum
  exact h K hK_comp ε hε

-- ============================================================================
-- Section 5B: Grothendieck Duality for c_0-AP (Theorem 5.2)
-- ============================================================================

-- Helper: attain opNorm within γ > 0 on the unit ball for a linear functional
theorem BLin.exists_norm_gt {X : BanachSpace} (f : BLin X R_Banach) (γ : R) (hγ : 0 < γ) :
    ∃ x : X.carrier, X.norm x ≤ 1 ∧ f.opNorm - γ ≤ f.toFun x := by
  have hlt : f.opNorm - γ < f.opNorm := by
    have h1 := R.add_lt_add_left hγ (f.opNorm - γ)
    rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
    exact h1
  have hnot_ub : ¬(∀ y, (∃ x : X.carrier, X.norm x ≤ 1 ∧ R.abs (f.toFun x) = y) → y ≤ f.opNorm - γ) := by
    intro hub
    have hne : ∃ y, ∃ x : X.carrier, X.norm x ≤ 1 ∧ R.abs (f.toFun x) = y :=
      ⟨0, X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [f.map_zero, R.abs_zero]⟩
    have hle : f.opNorm ≤ f.opNorm - γ := R.sSup_le hne hub
    exact (R.lt_iff_le_not_le.mp hlt).2 hle
  have hex : ∃ x : X.carrier, X.norm x ≤ 1 ∧ f.opNorm - γ < R.abs (f.toFun x) := by
    apply Classical.byContradiction; intro hno
    apply hnot_ub; rintro y ⟨x, hx, rfl⟩
    apply Classical.byContradiction; intro hgt
    exact hno ⟨x, hx, R.not_le_iff_lt.mp hgt⟩
  obtain ⟨x, hx, hfx⟩ := hex
  by_cases hpos : 0 ≤ f.toFun x
  · rw [R.abs_of_nonneg hpos] at hfx
    exact ⟨x, hx, hfx.1⟩
  · refine ⟨X.neg x, ?_, ?_⟩
    · rw [X.neg_eq_neg_one_smul, X.norm_smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]; exact hx
    · rw [f.map_neg]
      have hle0 : f.toFun x ≤ 0 := R.not_lt_iff_le.mp (fun h => hpos h.1)
      have habs := R.abs_of_nonpos hle0
      change f.opNorm - γ ≤ -f.toFun x
      rw [← habs]; exact hfx.1

-- Helper: absolute convergence implies norm convergence in any Banach space
theorem BanachSpace.hasSum_of_abs_bdd (X : BanachSpace) (f : Nat → X.carrier) (B : R)
    (hB : ∀ N, R.finSum (fun n => X.norm (f n)) N ≤ B) :
    ∃ s : X.carrier, X.HasSum f s := by
  -- Partial sums of norms form a bounded monotone sequence in R, hence converge
  let S : Nat → R := fun N => R.finSum (fun n => X.norm (f n)) N
  have hmono : ∀ n, S n ≤ S (n + 1) := by
    intro n; dsimp [S]; rw [R.finSum_succ]
    have := R.add_le_add_left (X.norm_nonneg (f n)) (R.finSum (fun k => X.norm (f k)) n)
    rw [R.add_zero] at this; exact this
  let L := R.sSup (fun y => ∃ n, S n = y)
  have hL : R.Tendsto S L := R.tendsto_of_monotone_bounded hmono ⟨B, hB⟩
  -- Hence partial sums X.finSum f N are Cauchy in X!
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      X.norm (X.sub (X.finSum f m) (X.finSum f n)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hL (ε / 2) (R.half_pos hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hsub_le : ∀ a b, a ≤ b → X.norm (X.sub (X.finSum f b) (X.finSum f a)) ≤ S b - S a := by
      intro a b hab
      induction hab with
      | refl =>
        unfold BanachSpace.sub; rw [X.add_neg_cancel, X.norm_zero, R.sub_self]; exact R.le_refl 0
      | @step b' hb' ih =>
        rw [X.finSum_succ]
        have hdecomp : X.sub (X.add (X.finSum f b') (f b')) (X.finSum f a) =
            X.add (X.sub (X.finSum f b') (X.finSum f a)) (f b') := by
          unfold BanachSpace.sub
          rw [X.add_assoc, X.add_comm (f b') (X.neg (X.finSum f a)), ← X.add_assoc]
        rw [hdecomp]
        have hS : S (b' + 1) - S a = (S b' - S a) + X.norm (f b') := by
          dsimp [S]; rw [R.finSum_succ, R.sub_eq_add_neg, R.sub_eq_add_neg,
              R.add_assoc, R.add_comm (X.norm (f b')) (-R.finSum (fun n => X.norm (f n)) a), ← R.add_assoc]
        rw [hS]
        exact R.le_trans (X.norm_add_le _ _) (R.add_le_add_right ih _)
    have hSdiff : R.abs (S m - S n) < ε := by
      have h1 := hN m hm
      have h2 := hN n hn
      have heq : S m - S n = (S m - L) - (S n - L) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.neg_add, R.neg_neg, R.add_assoc, ← R.add_assoc (-L),
            R.add_comm (-L) (-S n), R.add_assoc (-S n), R.neg_add_cancel, R.add_zero]
      rw [heq]
      have htri := R.abs_add (S m - L) (-(S n - L))
      rw [R.abs_neg] at htri
      have hsum := R.add_lt_add h1 h2
      rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt (by rw [R.sub_eq_add_neg]; exact htri) hsum
    rcases Nat.le_total m n with hmn | hnm
    · rw [X.norm_sub_comm]
      exact R.lt_of_le_of_lt (hsub_le m n hmn) (by
        rw [R.abs_sub_comm] at hSdiff
        exact R.lt_of_le_of_lt (R.le_abs _) hSdiff)
    · exact R.lt_of_le_of_lt (hsub_le n m hnm) (R.lt_of_le_of_lt (R.le_abs _) hSdiff)
  exact X.complete (fun N => X.finSum f N) hcauchy

-- Helper: finite-rank operators on X form a Subspace of BLin.Space X X
def finiteRankSubspace (X : BanachSpace) : Subspace (BLin.Space X X) where
  mem := fun T => IsFiniteRank T
  zero_mem := ⟨0, fun _ => BLin.zero X R_Banach, fun _ => X.zero, fun x => by
    rw [X.finSum_zero]; rfl⟩
  add_mem := by
    rintro T1 T2 ⟨m1, fs1, ys1, h1⟩ ⟨m2, fs2, ys2, h2⟩
    refine ⟨m1 + m2, fun k => if k < m1 then fs1 k else fs2 (k - m1),
            fun k => if k < m1 then ys1 k else ys2 (k - m1), fun x => ?_⟩
    change X.add (T1.toFun x) (T2.toFun x) = _
    rw [h1 x, h2 x]
    have hsplit : ∀ r,
        X.finSum (fun k => X.smul ((if k < m1 then fs1 k else fs2 (k - m1)).toFun x)
          (if k < m1 then ys1 k else ys2 (k - m1))) (m1 + r) =
        X.add (X.finSum (fun k => X.smul ((fs1 k).toFun x) (ys1 k)) m1)
              (X.finSum (fun k => X.smul ((fs2 k).toFun x) (ys2 k)) r) := by
      intro r; induction r with
      | zero =>
        rw [Nat.add_zero, X.finSum_zero, X.add_zero]
        have haux : ∀ j, j ≤ m1 →
            X.finSum (fun k => X.smul ((if k < m1 then fs1 k else fs2 (k - m1)).toFun x)
              (if k < m1 then ys1 k else ys2 (k - m1))) j =
            X.finSum (fun k => X.smul ((fs1 k).toFun x) (ys1 k)) j := by
          intro j; induction j with
          | zero => intro _; rw [X.finSum_zero, X.finSum_zero]
          | succ j ihj =>
            intro hj; rw [X.finSum_succ, X.finSum_succ, ihj (by omega)]
            have hlt : j < m1 := by omega
            simp only [hlt, ↓reduceIte]
        exact haux m1 (Nat.le_refl m1)
      | succ r ihr =>
        rw [Nat.add_succ, X.finSum_succ, X.finSum_succ, ihr, X.add_assoc]
        have hnot : ¬(m1 + r < m1) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    exact (hsplit m2).symm
  smul_mem := by
    rintro c T ⟨m, fs, ys, hT⟩
    refine ⟨m, fs, fun k => X.smul c (ys k), fun x => ?_⟩
    change X.smul c (T.toFun x) = _
    rw [hT x]
    have haux : ∀ r, X.smul c (X.finSum (fun k => X.smul ((fs k).toFun x) (ys k)) r) =
        X.finSum (fun k => X.smul ((fs k).toFun x) (X.smul c (ys k))) r := by
      intro r; induction r with
      | zero => rw [X.finSum_zero, X.finSum_zero, X.smul_zero]
      | succ r ihr =>
        rw [X.finSum_succ, X.finSum_succ, X.smul_add, ihr]
        congr 1; rw [← X.mul_smul, ← X.mul_smul, R.mul_comm]
    exact haux m

-- Helper: rank-1 operator zStar ⊗ z is finite-rank
noncomputable def rankOneOp (X : BanachSpace) (zStar : BLin X R_Banach) (z : X.carrier) : BLin X X where
  toFun := fun x => X.smul (zStar.toFun x) z
  map_add := fun x y => by rw [zStar.map_add]; exact X.add_smul _ _ z
  map_smul := fun c x => by rw [zStar.map_smul]; exact X.mul_smul c (zStar.toFun x) z
  bounded := ⟨zStar.opNorm * X.norm z, R.mul_nonneg zStar.opNorm_nonneg (X.norm_nonneg z), fun x => by
    rw [X.norm_smul, R.mul_comm (zStar.opNorm) (X.norm z), R.mul_assoc]
    rw [R.mul_comm (R.abs (zStar.toFun x)) (X.norm z)]
    exact R.mul_le_mul_of_nonneg_left (zStar.norm_apply_le x) (X.norm_nonneg z)⟩

theorem rankOneOp_isFiniteRank (X : BanachSpace) (zStar : BLin X R_Banach) (z : X.carrier) :
    IsFiniteRank (rankOneOp X zStar z) := by
  refine ⟨1, fun _ => zStar, fun _ => z, fun x => ?_⟩
  rw [X.finSum_succ, X.finSum_zero, X.zero_add]; rfl

-- Helper: R.HasSum is closed under finite sums
theorem R.hasSum_finSum_zero (m : Nat) (g : Nat → Nat → R)
    (hg : ∀ k, k < m → R.HasSum (fun n => g k n) 0) :
    R.HasSum (fun n => R.finSum (fun k => g k n) m) 0 := by
  induction m with
  | zero =>
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    have h0 : ∀ k, R.finSum (fun i => R.finSum (fun k => g k i) 0) k = 0 := by
      intro k; induction k with
      | zero => rw [R.finSum_zero]
      | succ k ih => rw [R.finSum_succ, ih, R.finSum_zero, R.add_zero]
    rw [h0 n, R.sub_self, R.abs_zero]; exact hε
  | succ m ih =>
    have hm := ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    have hlast := hg m (Nat.lt_succ_self m)
    intro ε hε
    obtain ⟨N1, hN1⟩ := hm (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := hlast (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hsplit : ∀ k, R.finSum (fun i => R.finSum (fun j => g j i) (m + 1)) k =
        R.finSum (fun i => R.finSum (fun j => g j i) m) k + R.finSum (fun i => g m i) k := by
      intro k; induction k with
      | zero => rw [R.finSum_zero, R.finSum_zero, R.finSum_zero, R.add_zero]
      | succ k ihk =>
        rw [R.finSum_succ, R.finSum_succ, R.finSum_succ, ihk, R.finSum_succ]
        rw [R.add_assoc, ← R.add_assoc (R.finSum (fun i => g m i) k),
            R.add_comm (R.finSum (fun i => g m i) k), R.add_assoc, ← R.add_assoc]
    rw [hsplit n, R.sub_zero]
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [R.sub_zero] at h1 h2
    have hsum := R.add_lt_add h1 h2
    rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt (R.abs_add _ _) hsum

-- Theorem 5.2: Grothendieck Duality for c_0-AP
-- If X* has the c_0-AP, then X has the c_0-AP.
theorem hasEAP_c0_of_dual (X : BanachSpace) (h : HasEAP c0_space (Dual X)) :
    HasEAP c0_space X := by
  apply Classical.byContradiction; intro hnot
  -- Extract K = c0_co u and ε > 0 failing finite-rank approximation
  have hex_fail : ∃ K : X.carrier → Prop, IsECompact c0_space X K ∧ ∃ ε : R, 0 < ε ∧
      ∀ T : BLin X X, IsFiniteRank T → ∃ y, K y ∧ ε < X.norm (X.sub y (T.toFun y)) := by
    apply Classical.byContradiction; intro hno
    apply hnot; intro K hK ε hε
    apply Classical.byContradiction; intro hnoT
    apply hno; refine ⟨K, hK, ε, hε, fun T hT => ?_⟩
    apply Classical.byContradiction; intro hnoy
    apply hnoT; refine ⟨T, hT, fun y hy => ?_⟩
    apply Classical.byContradiction; intro hgt
    exact hnoy ⟨y, hy, R.not_le_iff_lt.mp hgt⟩
  obtain ⟨K, ⟨u, hu_seq, hu_co⟩, ε, hε, hfail⟩ := hex_fail
  have hu_tend : R.Tendsto (fun n => X.norm (u n)) 0 := (c0_isESeq_iff_tendsto_zero X u).mp hu_seq
  let u_c0 : c0Elem X := ⟨u, hu_tend⟩
  -- Embedding J : BLin X X → c0Elem X, T ↦ (n ↦ T (u n))
  let J : BLin X X → c0Elem X := fun T =>
    ⟨fun n => T.toFun (u n), fun δ hδ => by
      have hC : 0 < T.opNorm + 1 :=
        R.lt_of_le_of_lt T.opNorm_nonneg (by have := R.add_lt_add_left R.zero_lt_one T.opNorm; rw [R.add_zero] at this; exact this)
      obtain ⟨N, hN⟩ := hu_tend (δ / (T.opNorm + 1)) (R.div_pos hδ hC)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      dsimp only at h1 ⊢
      rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)] at h1 ⊢
      have h2 := T.norm_apply_le (u n)
      have h3 := R.mul_le_mul_of_nonneg_right
        (by have := R.add_le_add_left R.zero_lt_one.1 T.opNorm; rw [R.add_zero] at this; exact this)
        (X.norm_nonneg (u n))
      have h4 := R.mul_pos hC (R.sub_pos.mpr h1)
      rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
          R.mul_comm (T.opNorm + 1) (δ / (T.opNorm + 1)), R.div_mul_cancel (R.ne_of_gt hC),
          ← R.sub_eq_add_neg] at h4
      exact R.lt_of_le_of_lt (R.le_trans h2 h3) (R.sub_pos.mp h4)⟩
  have hJ_add : ∀ T1 T2 : BLin X X, J (BLin.add T1 T2) = (c0_Banach X).add (J T1) (J T2) := by
    intro T1 T2; apply c0Elem.ext; intro n; rfl
  have hJ_smul : ∀ (c : R) (T : BLin X X), J (BLin.smul c T) = (c0_Banach X).smul c (J T) := by
    intro c T; apply c0Elem.ext; intro n; rfl
  -- Seminorm p(T) = c0Norm (J T) on BLin.Space X X
  let p : BLin X X → R := fun T => c0Norm (J T)
  have hp_nonneg : ∀ T, 0 ≤ p T := fun T => c0Norm_nonneg (J T)
  have hp_add : ∀ T1 T2, p ((BLin.Space X X).add T1 T2) ≤ p T1 + p T2 := fun T1 T2 => by
    change c0Norm (J (BLin.add T1 T2)) ≤ c0Norm (J T1) + c0Norm (J T2)
    rw [hJ_add]; exact (c0_Banach X).norm_add_le (J T1) (J T2)
  have hp_smul : ∀ c T, p ((BLin.Space X X).smul c T) = R.abs c * p T := fun c T => by
    change c0Norm (J (BLin.smul c T)) = R.abs c * c0Norm (J T)
    rw [hJ_smul]; exact (c0_Banach X).norm_smul c (J T)
  -- Key bound: ∀ T, ∀ y ∈ c0_co u, ‖T y‖ ≤ p T
  have hT_le_p : ∀ (T : BLin X X) (y : X.carrier), E_co c0_space X u y → X.norm (T.toFun y) ≤ p T := by
    intro T y ⟨eStar, he_norm, he_sum⟩
    have hTy_sum := T.map_hasSum _ _ he_sum
    apply R.le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨N, hN⟩ := hTy_sum δ hδ
    have htri := X.norm_sub_norm_le (T.toFun y)
      (X.finSum (fun n => T.toFun (X.smul (eStar.toFun (c0_space.e n)) (u n))) N)
    rw [X.norm_sub_comm] at htri
    have h1 := R.le_trans (R.le_abs _) htri
    have h2 := R.le_trans h1 (hN N (Nat.le_refl N)).1
    have h3 : X.norm (X.finSum (fun n => T.toFun (X.smul (eStar.toFun (c0_space.e n)) (u n))) N) ≤ p T := by
      have ha := X.norm_finSum_le (fun n => T.toFun (X.smul (eStar.toFun (c0_space.e n)) (u n))) N
      have hb : R.finSum (fun n => X.norm (T.toFun (X.smul (eStar.toFun (c0_space.e n)) (u n)))) N ≤
          R.finSum (fun n => R.abs (eStar.toFun (c0_space.e n)) * p T) N := by
        apply R.finSum_le_finSum; intro n
        rw [T.map_smul, X.norm_smul]
        exact R.mul_le_mul_of_nonneg_left (c0Norm_ge (J T) n) (R.abs_nonneg _)
      have hc : ∀ k, R.finSum (fun n => R.abs (eStar.toFun (c0_space.e n)) * p T) k =
          R.finSum (fun n => R.abs (eStar.toFun (c0_space.e n))) k * p T := by
        intro k; induction k with
        | zero => rw [R.finSum_zero, R.finSum_zero, R.zero_mul]
        | succ k ihk => rw [R.finSum_succ, R.finSum_succ, ihk, R.right_distrib]
      have hd : R.finSum (fun n => R.abs (eStar.toFun (c0_space.e n))) N * p T ≤ 1 * p T :=
        R.mul_le_mul_of_nonneg_right (R.le_trans (c0_dual_l1_bound eStar N) he_norm) (hp_nonneg T)
      rw [R.one_mul] at hd
      exact R.le_trans ha (R.le_trans hb ((hc N) ▸ hd))
    have h4 := R.add_le_add h2 h3
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm δ] at h4
    exact h4
  -- Distance from BLin.id X to finiteRankSubspace X under p is ≥ ε
  have hdist : ∀ T, (finiteRankSubspace X).mem T → ε ≤ p ((BLin.Space X X).sub (BLin.id X) T) := by
    intro T hT
    obtain ⟨y, hyK, hyeps⟩ := hfail T hT
    have hle := hT_le_p ((BLin.Space X X).sub (BLin.id X) T) y (hu_co y hyK)
    exact R.le_trans hyeps.1 hle
  -- Step 1: Hahn-Banach separation on BLin.Space X X
  obtain ⟨Φ, hΦ_add, hΦ_smul, hΦ_zero, hΦ_id, hΦ_bdd⟩ :=
    hahn_banach_sep (BLin.Space X X) (finiteRankSubspace X) p hp_nonneg hp_add hp_smul
      (BLin.id X) ε hε hdist
  -- Step 2: Hahn-Banach extension to Ψ ∈ (c_0(X))*
  let W0mem : (c0_Banach X).carrier → Prop := fun w => ∃ T : BLin X X, J T = w
  have hW0_zero : W0mem (c0_Banach X).zero := ⟨BLin.zero X X, by apply c0Elem.ext; intro n; rfl⟩
  have hW0_add : ∀ {w1 w2}, W0mem w1 → W0mem w2 → W0mem ((c0_Banach X).add w1 w2) := by
    rintro w1 w2 ⟨T1, rfl⟩ ⟨T2, rfl⟩
    exact ⟨BLin.add T1 T2, hJ_add T1 T2⟩
  have hW0_smul : ∀ c {w}, W0mem w → W0mem ((c0_Banach X).smul c w) := by
    rintro c w ⟨T, rfl⟩
    exact ⟨BLin.smul c T, hJ_smul c T⟩
  let W0 : Subspace (c0_Banach X) := ⟨W0mem, hW0_zero, hW0_add, hW0_smul⟩
  have hΦ_welldef : ∀ T1 T2 : BLin X X, J T1 = J T2 → Φ T1 = Φ T2 := by
    intro T1 T2 heq
    have hsub0 : J ((BLin.Space X X).sub T1 T2) = (c0_Banach X).zero := by
      apply c0Elem.ext; intro n
      change X.sub (T1.toFun (u n)) (T2.toFun (u n)) = X.zero
      have hn : T1.toFun (u n) = T2.toFun (u n) := congrArg (fun w => w.seq n) heq
      rw [hn]; unfold BanachSpace.sub; exact X.add_neg_cancel _
    have hp0 : p ((BLin.Space X X).sub T1 T2) = 0 := by
      dsimp [p]; rw [hsub0]; exact (c0_Banach X).norm_zero
    have hle0 := hΦ_bdd ((BLin.Space X X).sub T1 T2)
    rw [hp0, R.mul_zero] at hle0
    have h0 : Φ ((BLin.Space X X).sub T1 T2) = 0 :=
      R.abs_eq_zero.mp (R.le_antisymm hle0 (R.abs_nonneg _))
    have hlin : Φ ((BLin.Space X X).sub T1 T2) = Φ T1 - Φ T2 := by
      unfold BanachSpace.sub
      rw [hΦ_add, (BLin.Space X X).neg_eq_neg_one_smul, hΦ_smul, R.neg_mul, R.one_mul, R.sub_eq_add_neg]
    rw [hlin] at h0
    exact R.eq_of_sub_eq_zero h0
  let Φ0 : (c0_Banach X).carrier → R := fun w => if hw : W0mem w then Φ (Classical.choose hw) else 0
  have hΦ0_eval : ∀ T : BLin X X, Φ0 (J T) = Φ T := by
    intro T; have hw : W0mem (J T) := ⟨T, rfl⟩
    dsimp [Φ0]; simp only [hw, ↓reduceDIte]
    exact hΦ_welldef _ T (Classical.choose_spec hw)
  have h1ε_nonneg : 0 ≤ 1 / ε := (R.div_pos R.zero_lt_one hε).1
  obtain ⟨Ψ, hΨ_eq, hΨ_norm⟩ :=
    hahn_banach_extend (c0_Banach X) W0 (1 / ε) h1ε_nonneg Φ0
      (by rintro w1 w2 ⟨T1, rfl⟩ ⟨T2, rfl⟩; rw [← hJ_add, hΦ0_eval, hΦ0_eval, hΦ0_eval]; exact hΦ_add T1 T2)
      (by rintro c w ⟨T, rfl⟩; rw [← hJ_smul, hΦ0_eval, hΦ0_eval]; exact hΦ_smul c T)
      (by rintro w ⟨T, rfl⟩; rw [hΦ0_eval]; exact hΦ_bdd T)
  have hΨ_J : ∀ T : BLin X X, Ψ.toFun (J T) = Φ T := fun T => by
    rw [hΨ_eq (J T) ⟨T, rfl⟩, hΦ0_eval T]
  -- Step 3: Extract yStar n ∈ Dual X via yStar n (x) = Ψ (c0Delta X n x)
  have hc0Delta_add : ∀ n (x y : X.carrier),
      c0Delta X n (X.add x y) = (c0_Banach X).add (c0Delta X n x) (c0Delta X n y) := by
    intro n x y; apply c0Elem.ext; intro k; dsimp [c0Delta]
    change (if k = n then X.add x y else X.zero) = X.add (if k = n then x else X.zero) (if k = n then y else X.zero)
    split; rfl; rw [X.zero_add]
  have hc0Delta_smul : ∀ n (c : R) (x : X.carrier),
      c0Delta X n (X.smul c x) = (c0_Banach X).smul c (c0Delta X n x) := by
    intro n c x; apply c0Elem.ext; intro k; dsimp [c0Delta]
    change (if k = n then X.smul c x else X.zero) = X.smul c (if k = n then x else X.zero)
    split; rfl; rw [X.smul_zero]
  have hc0Delta_norm : ∀ n (x : X.carrier), (c0_Banach X).norm (c0Delta X n x) = X.norm x := by
    intro n x; apply R.le_antisymm
    · apply c0Norm_le; intro k; dsimp [c0Delta]; split
      · exact R.le_refl _
      · rw [X.norm_zero]; exact X.norm_nonneg x
    · have h1 := c0Norm_ge (c0Delta X n x) n; dsimp [c0Delta] at h1; simp only [↓reduceIte] at h1; exact h1
  let yStar : Nat → (Dual X).carrier := fun n =>
    ⟨fun x => Ψ.toFun (c0Delta X n x),
     fun x y => by rw [hc0Delta_add, Ψ.map_add],
     fun c x => by rw [hc0Delta_smul, Ψ.map_smul],
     ⟨Ψ.opNorm, Ψ.opNorm_nonneg, fun x => by
       have h1 := Ψ.norm_apply_le (c0Delta X n x)
       rw [hc0Delta_norm] at h1; exact h1⟩⟩
  -- ℓ_1 bound: ∀ N, ∑_{n<N} ‖yStar n‖ ≤ 1 / ε
  have hyStar_l1 : ∀ N, R.finSum (fun n => (yStar n).opNorm) N ≤ 1 / ε := by
    intro N
    apply R.le_of_forall_pos_le_add
    intro γ hγ
    have hofNat_succ : ∀ k : Nat, R.ofNat (k + 1) = R.ofNat k + 1 := by
      intro k; change R.ofRat (Nat.cast (k + 1)) = R.ofRat (Nat.cast k) + R.ofRat 1
      rw [← R.ofRat_add]; congr 1
      change (((k + 1 : Nat) : Int) : Rat) = ((k : Int) : Rat) + 1
      grind
    have hofNat_nn : ∀ k : Nat, (0 : R) ≤ R.ofNat k := by
      intro k; induction k with
      | zero => exact R.le_refl 0
      | succ k ih => rw [hofNat_succ]; exact R.le_trans ih (by have := R.add_le_add_left R.zero_lt_one.1 (R.ofNat k); rw [R.add_zero] at this; exact this)
    have hN1_pos : (0 : R) < R.ofNat (N + 1) := by
      rw [hofNat_succ]
      exact R.lt_of_le_of_lt (hofNat_nn N) (by have := R.add_lt_add_left R.zero_lt_one (R.ofNat N); rw [R.add_zero] at this; exact this)
    let γ' := γ / R.ofNat (N + 1)
    have hγ' : 0 < γ' := R.div_pos hγ hN1_pos
    let xpick : Nat → X.carrier := fun n => Classical.choose ((yStar n).exists_norm_gt γ' hγ')
    have hx_norm : ∀ n, X.norm (xpick n) ≤ 1 := fun n => (Classical.choose_spec ((yStar n).exists_norm_gt γ' hγ')).1
    have hx_val : ∀ n, (yStar n).opNorm - γ' ≤ (yStar n).toFun (xpick n) :=
      fun n => (Classical.choose_spec ((yStar n).exists_norm_gt γ' hγ')).2
    let v : (c0_Banach X).carrier := (c0_Banach X).finSum (fun n => c0Delta X n (xpick n)) N
    have hv_seq : ∀ m k, ((c0_Banach X).finSum (fun n => c0Delta X n (xpick n)) m).seq k =
        if k < m then xpick k else X.zero := by
      intro m k; induction m with
      | zero => rw [(c0_Banach X).finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
      | succ m ih =>
        rw [(c0_Banach X).finSum_succ]
        change X.add (((c0_Banach X).finSum (fun n => c0Delta X n (xpick n)) m).seq k)
          (if k = m then xpick m else X.zero) = if k < m + 1 then xpick k else X.zero
        rw [ih]
        by_cases hkm : k = m
        · subst hkm
          have h1 : ¬(k < k) := Nat.lt_irrefl k
          have h2 : k < k + 1 := Nat.lt_succ_self k
          simp only [h1, h2, ↓reduceIte, X.zero_add]
        · have heq : (k < m) ↔ (k < m + 1) := by omega
          simp only [hkm, ↓reduceIte, X.add_zero, heq]
    have hv_norm : (c0_Banach X).norm v ≤ 1 := by
      apply c0Norm_le; intro k; rw [hv_seq N k]; split
      · exact hx_norm k
      · rw [X.norm_zero]; exact R.zero_lt_one.1
    have hΨv : Ψ.toFun v = R.finSum (fun n => (yStar n).toFun (xpick n)) N := by
      dsimp [v]; rw [Ψ.map_finSum, R_Banach_finSum]
    have hsum_lo : R.finSum (fun n => (yStar n).opNorm) N - R.ofNat N * γ' ≤ Ψ.toFun v := by
      rw [hΨv]
      have h1 : R.finSum (fun n => (yStar n).opNorm - γ') N ≤ R.finSum (fun n => (yStar n).toFun (xpick n)) N :=
        R.finSum_le_finSum (fun n => hx_val n) N
      have h2 : ∀ k, R.finSum (fun n => (yStar n).opNorm - γ') k =
          R.finSum (fun n => (yStar n).opNorm) k - R.ofNat k * γ' := by
        intro k; induction k with
        | zero =>
          rw [R.finSum_zero, R.finSum_zero]
          change 0 = 0 - R.ofRat 0 * γ'
          rw [show R.ofRat 0 = (0 : R) from rfl, R.zero_mul, R.sub_zero]
        | succ m ihm =>
          rw [R.finSum_succ, R.finSum_succ, ihm, hofNat_succ, R.right_distrib, R.one_mul,
              R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
              R.add_assoc, ← R.add_assoc (-(R.ofNat m * γ')),
              R.add_comm (-(R.ofNat m * γ')) ((yStar m).opNorm), R.add_assoc ((yStar m).opNorm),
              ← R.add_assoc]
      rw [← h2 N]; exact h1
    have hΨv_hi : Ψ.toFun v ≤ 1 / ε := by
      have h1 := Ψ.norm_apply_le v
      change R.abs (Ψ.toFun v) ≤ Ψ.opNorm * (c0_Banach X).norm v at h1
      have h2 := R.mul_le_mul_of_nonneg_left hv_norm Ψ.opNorm_nonneg
      rw [R.mul_one] at h2
      exact R.le_trans (R.le_abs _) (R.le_trans h1 (R.le_trans h2 hΨ_norm))
    have hNγ_le : R.ofNat N * γ' ≤ γ := by
      have hle : R.ofNat N ≤ R.ofNat (N + 1) := by
        rw [hofNat_succ]; have := R.add_le_add_left R.zero_lt_one.1 (R.ofNat N); rw [R.add_zero] at this; exact this
      have h1 := R.mul_le_mul_of_nonneg_right hle hγ'.1
      have h2 : R.ofNat (N + 1) * γ' = γ := by
        dsimp [γ']; rw [R.mul_comm, R.div_mul_cancel (R.ne_of_gt hN1_pos)]
      rw [h2] at h1; exact h1
    have hfinal := R.add_le_add (R.le_trans hsum_lo hΨv_hi) hNγ_le
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at hfinal
    exact hfinal
  -- Expansion of Ψ: ∀ w ∈ c_0(X), R.HasSum (fun n => (yStar n).toFun (w.seq n)) (Ψ.toFun w)
  have hΨ_expand : ∀ w : (c0_Banach X).carrier,
      R.HasSum (fun n => (yStar n).toFun (w.seq n)) (Ψ.toFun w) := by
    intro w
    have hw_sum : (c0_Banach X).HasSum (fun n => c0Delta X n (w.seq n)) w := by
      intro δ hδ
      obtain ⟨N, hN⟩ := w.tendsto_zero (δ / 2) (R.half_pos hδ)
      refine ⟨N, fun n hn => ?_⟩
      have hseq : ∀ m k, ((c0_Banach X).finSum (fun i => c0Delta X i (w.seq i)) m).seq k =
          if k < m then w.seq k else X.zero := by
        intro m k; induction m with
        | zero => rw [(c0_Banach X).finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte]; rfl
        | succ m ih =>
          rw [(c0_Banach X).finSum_succ]
          change X.add (((c0_Banach X).finSum (fun i => c0Delta X i (w.seq i)) m).seq k)
            (if k = m then w.seq m else X.zero) = if k < m + 1 then w.seq k else X.zero
          rw [ih]
          by_cases hkm : k = m
          · subst hkm
            have h1 : ¬(k < k) := Nat.lt_irrefl k
            have h2 : k < k + 1 := Nat.lt_succ_self k
            simp only [h1, h2, ↓reduceIte, X.zero_add]
          · have heq : (k < m) ↔ (k < m + 1) := by omega
            simp only [hkm, ↓reduceIte, X.add_zero, heq]
      have hle : (c0_Banach X).norm ((c0_Banach X).sub ((c0_Banach X).finSum (fun i => c0Delta X i (w.seq i)) n) w) ≤ δ / 2 := by
        apply c0Norm_le; intro k
        change X.norm (X.sub (((c0_Banach X).finSum (fun i => c0Delta X i (w.seq i)) n).seq k) (w.seq k)) ≤ δ / 2
        rw [hseq n k]
        by_cases hkn : k < n
        · simp only [hkn, ↓reduceIte]; unfold BanachSpace.sub; rw [X.add_neg_cancel, X.norm_zero]; exact (R.half_pos hδ).1
        · simp only [hkn, ↓reduceIte]; unfold BanachSpace.sub; rw [X.zero_add, X.neg_eq_neg_one_smul, X.norm_smul,
              R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]
          have h1 := hN k (by omega)
          dsimp only at h1; rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)] at h1
          exact h1.1
      have hlt : δ / 2 < δ := by
        have := R.add_lt_add_left (R.half_pos hδ) (δ / 2); rw [R.add_zero, R.half_add_half] at this; exact this
      exact R.lt_of_le_of_lt hle hlt
    have hmap := Ψ.map_hasSum _ _ hw_sum
    intro δ hδ; obtain ⟨N, hN⟩ := hmap δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    change R.abs (R_Banach.finSum (fun i => (yStar i).toFun (w.seq i)) n - Ψ.toFun w) < δ at h1
    rw [R_Banach_finSum] at h1; exact h1
  -- Consequence 1: ∑_n yStar n (u n) = 1
  have hsum_one : R.HasSum (fun n => (yStar n).toFun (u n)) 1 := by
    have h1 := hΨ_expand (J (BLin.id X))
    rw [hΨ_J (BLin.id X), hΦ_id] at h1
    exact h1
  -- Consequence 2: ∀ z* ∈ Dual X, ∀ φ ∈ (Dual X)*, ∑_n z*(u n) * φ(yStar n) = 0
  have hsum_orth : ∀ (zStar : (Dual X).carrier) (φ : BLin (Dual X) R_Banach),
      R.HasSum (fun n => zStar.toFun (u n) * φ.toFun (yStar n)) 0 := by
    intro zStar φ
    -- Show ∑_n z*(u n) • yStar n converges in norm in Dual X to some g*
    have hbdd : ∀ N, R.finSum (fun n => (Dual X).norm ((Dual X).smul (zStar.toFun (u n)) (yStar n))) N ≤
        (zStar.opNorm * c0Norm u_c0) * (1 / ε) := by
      intro N
      have h1 : R.finSum (fun n => (Dual X).norm ((Dual X).smul (zStar.toFun (u n)) (yStar n))) N ≤
          R.finSum (fun n => (zStar.opNorm * c0Norm u_c0) * (yStar n).opNorm) N := by
        apply R.finSum_le_finSum; intro n
        rw [(Dual X).norm_smul]
        have ha : R.abs (zStar.toFun (u n)) ≤ zStar.opNorm * c0Norm u_c0 :=
          R.le_trans (zStar.norm_apply_le (u n)) (R.mul_le_mul_of_nonneg_left (c0Norm_ge u_c0 n) zStar.opNorm_nonneg)
        exact R.mul_le_mul_of_nonneg_right ha (yStar n).opNorm_nonneg
      have h2 : ∀ k, R.finSum (fun n => (zStar.opNorm * c0Norm u_c0) * (yStar n).opNorm) k =
          (zStar.opNorm * c0Norm u_c0) * R.finSum (fun n => (yStar n).opNorm) k := by
        intro k; induction k with
        | zero => rw [R.finSum_zero, R.finSum_zero, R.mul_zero]
        | succ k ihk => rw [R.finSum_succ, R.finSum_succ, ihk, R.left_distrib]
      exact R.le_trans h1 ((h2 N) ▸ R.mul_le_mul_of_nonneg_left (hyStar_l1 N)
        (R.mul_nonneg zStar.opNorm_nonneg (c0Norm_nonneg u_c0)))
    obtain ⟨gStar, hgStar⟩ := (Dual X).hasSum_of_abs_bdd
      (fun n => (Dual X).smul (zStar.toFun (u n)) (yStar n)) _ hbdd
    -- Show gStar = 0 by testing on every z : X.carrier via rank-1 operator zStar ⊗ z
    have hgStar_zero : gStar = (Dual X).zero := by
      apply BLin.ext; intro z
      let ev : BLin (Dual X) R_Banach :=
        ⟨fun f => f.toFun z, fun _ _ => rfl, fun _ _ => rfl,
         ⟨X.norm z, X.norm_nonneg z, fun f => by
           change R.abs (f.toFun z) ≤ X.norm z * f.opNorm
           rw [R.mul_comm]; exact f.norm_apply_le z⟩⟩
      have hev1 := ev.map_hasSum _ _ hgStar
      have hev1' : R.HasSum (fun n => zStar.toFun (u n) * (yStar n).toFun z) (gStar.toFun z) := by
        intro δ hδ; obtain ⟨N, hN⟩ := hev1 δ hδ
        refine ⟨N, fun n hn => ?_⟩
        have h1 := hN n hn
        change R.abs (R_Banach.finSum (fun i => zStar.toFun (u i) * (yStar i).toFun z) n - gStar.toFun z) < δ at h1
        rw [R_Banach_finSum] at h1; exact h1
      have hev2 := hΨ_expand (J (rankOneOp X zStar z))
      rw [hΨ_J, hΦ_zero _ (rankOneOp_isFiniteRank X zStar z)] at hev2
      have hterm : (fun n => (yStar n).toFun ((J (rankOneOp X zStar z)).seq n)) =
          (fun n => zStar.toFun (u n) * (yStar n).toFun z) := by
        funext n; exact (yStar n).map_smul (zStar.toFun (u n)) z
      rw [hterm] at hev2
      exact R.tendsto_unique hev1' hev2
    rw [hgStar_zero] at hgStar
    have hφ := φ.map_hasSum _ _ hgStar
    rw [φ.map_zero] at hφ
    intro δ hδ; obtain ⟨N, hN⟩ := hφ δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    change R.abs (R_Banach.finSum (fun i => φ.toFun ((Dual X).smul (zStar.toFun (u i)) (yStar i))) n - 0) < δ at h1
    rw [R_Banach_finSum] at h1
    have hterm : (fun i => φ.toFun ((Dual X).smul (zStar.toFun (u i)) (yStar i))) =
        (fun i => zStar.toFun (u i) * φ.toFun (yStar i)) := by
      funext i; exact φ.map_smul (zStar.toFun (u i)) (yStar i)
    rw [hterm] at h1; exact h1
  -- Step 4: Abel rescaling of (yStar n) into (lam n) and (wStar n) ∈ c_0(Dual X)
  let pSum : Nat → R := fun n => R.finSum (fun k => (yStar k).opNorm) n
  have hpSum_mono : ∀ n, pSum n ≤ pSum (n + 1) := by
    intro n; dsimp [pSum]; rw [R.finSum_succ]
    have := R.add_le_add_left (yStar n).opNorm_nonneg (R.finSum (fun k => (yStar k).opNorm) n)
    rw [R.add_zero] at this; exact this
  let S_tot := R.sSup (fun y => ∃ n, pSum n = y)
  have hS_tot : R.Tendsto pSum S_tot := R.tendsto_of_monotone_bounded hpSum_mono ⟨1 / ε, hyStar_l1⟩
  have hpSum_le_Stot : ∀ n, pSum n ≤ S_tot := by
    intro n; apply R.le_of_forall_pos_le_add; intro δ hδ
    obtain ⟨N, hN⟩ := hS_tot δ hδ
    let m := Nat.max n N
    have hle_m : pSum n ≤ pSum m := by
      have haux : ∀ k, n ≤ k → pSum n ≤ pSum k := by
        intro k hk; induction hk with
        | refl => exact R.le_refl _
        | @step k' _ ih => exact R.le_trans ih (hpSum_mono k')
      exact haux m (Nat.le_max_left n N)
    have h1 := hN m (Nat.le_max_right n N)
    have h2 := R.le_trans (R.le_abs _) h1.1
    have h3 := R.add_le_add_right h2 S_tot
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm δ] at h3
    exact R.le_trans hle_m h3
  let r : Nat → R := fun n => S_tot - pSum n
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n => R.sub_nonneg.mpr (hpSum_le_Stot n)
  have hr_diff : ∀ n, r n - r (n + 1) = (yStar n).opNorm := by
    intro n; dsimp [r, pSum]; rw [R.finSum_succ]
    have haux : ∀ a b c : R, (a - b) - (a - (b + c)) = c := by
      intro a b c
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc a (-b), ← R.add_assoc (-b) (-a), R.add_comm (-b) (-a),
          R.add_assoc (-a) (-b), ← R.add_assoc a (-a),
          R.add_neg_cancel, R.zero_add, ← R.add_assoc (-b), R.neg_add_cancel, R.zero_add]
    exact haux S_tot (R.finSum (fun k => (yStar k).opNorm) n) (yStar n).opNorm
  have hr_tend : R.Tendsto r 0 := by
    intro δ hδ; obtain ⟨N, hN⟩ := hS_tot δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    dsimp [r]; rw [R.sub_zero, R.abs_sub_comm]; exact h1
  let lam : Nat → R := fun n => R.sqrt (r n) - R.sqrt (r (n + 1))
  let s : Nat → R := fun n => R.sqrt (r n) + R.sqrt (r (n + 1))
  have hs_nonneg : ∀ n, 0 ≤ s n := fun n => by
    have := R.add_le_add (R.sqrt_nonneg (r n)) (R.sqrt_nonneg (r (n + 1)))
    rw [R.add_zero] at this; exact this
  have hlam_s : ∀ n, lam n * s n = (yStar n).opNorm := by
    intro n; dsimp [lam, s]
    rw [R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.left_distrib,
        R.neg_mul, R.neg_mul, R.sqrt_mul_self (hr_nonneg n), R.sqrt_mul_self (hr_nonneg (n + 1)),
        R.mul_comm (R.sqrt (r (n + 1))) (R.sqrt (r n)),
        R.add_assoc, ← R.add_assoc (R.sqrt (r n) * R.sqrt (r (n + 1))),
        R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
    exact hr_diff n
  have hlam_nonneg : ∀ n, 0 ≤ lam n := by
    intro n
    have hneg_lt : ∀ {a b : R}, a < b → -b < -a := fun {a b} h =>
      ⟨R.neg_le_neg h.1, fun heq => h.2 (by rw [← R.neg_neg a, ← heq, R.neg_neg])⟩
    apply Classical.byContradiction; intro hlt
    have hneg : lam n < 0 := R.not_le_iff_lt.mp hlt
    have hpos_s : 0 < s n := by
      have h1 : 0 ≤ R.sqrt (r n) := R.sqrt_nonneg _
      have h2 : R.sqrt (r n) < R.sqrt (r (n + 1)) := R.sub_pos.mp (by
        have := hneg_lt hneg; rw [R.neg_zero] at this
        rw [show -lam n = R.sqrt (r (n + 1)) - R.sqrt (r n) by
          dsimp [lam]; rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]] at this
        exact this)
      have h3 := R.add_lt_add_left (R.lt_of_le_of_lt h1 h2) (R.sqrt (r n))
      rw [R.add_zero] at h3; exact R.lt_of_le_of_lt h1 h3
    have hprod : lam n * s n < 0 := by
      have h1 := R.mul_pos (by have := hneg_lt hneg; rw [R.neg_zero] at this; exact this) hpos_s
      rw [R.neg_mul] at h1
      have h2 := hneg_lt h1; rw [R.neg_neg, R.neg_zero] at h2; exact h2
    rw [hlam_s n] at hprod
    exact (R.lt_iff_le_not_le.mp hprod).2 (yStar n).opNorm_nonneg
  have hlam_sum : ∀ N, R.finSum lam N ≤ R.sqrt (r 0) := by
    intro N
    have htele : R.finSum lam N = R.sqrt (r 0) - R.sqrt (r N) := by
      induction N with
      | zero => rw [R.finSum_zero, R.sub_self]
      | succ N ihN =>
        rw [R.finSum_succ, ihN]; dsimp [lam]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
            R.add_assoc, ← R.add_assoc (-R.sqrt (r N)), R.neg_add_cancel, R.zero_add]
    rw [htele]
    have := R.sub_nonneg.mpr (R.sqrt_nonneg (r N))
    have h1 := R.add_le_add_left (R.neg_le_neg (R.sqrt_nonneg (r N))) (R.sqrt (r 0))
    rw [R.neg_zero, R.add_zero, ← R.sub_eq_add_neg] at h1; exact h1
  let wStar : Nat → (Dual X).carrier := fun n =>
    if (yStar n).opNorm = 0 then (Dual X).zero
    else (Dual X).smul (s n / (yStar n).opNorm) (yStar n)
  have hwStar_eq : ∀ n, (Dual X).smul (lam n) (wStar n) = yStar n := by
    intro n; dsimp [wStar]
    by_cases h0 : (yStar n).opNorm = 0
    · simp only [h0, ↓reduceIte]
      change (Dual X).smul (lam n) (Dual X).zero = yStar n
      rw [(Dual X).smul_zero]
      exact (((Dual X).norm_eq_zero (yStar n)).mp h0).symm
    · simp only [h0, ↓reduceIte]
      change (Dual X).smul (lam n) ((Dual X).smul (s n / (yStar n).opNorm) (yStar n)) = yStar n
      rw [← (Dual X).mul_smul]
      have hfac : lam n * (s n / (yStar n).opNorm) = 1 := by
        change lam n * (s n * R.inv (yStar n).opNorm) = 1
        rw [← R.mul_assoc, hlam_s n, R.mul_inv_cancel h0]
      rw [hfac, (Dual X).one_smul]
  have hwStar_norm : ∀ n, (Dual X).norm (wStar n) ≤ s n := by
    intro n; dsimp [wStar]
    by_cases h0 : (yStar n).opNorm = 0
    · simp only [h0, ↓reduceIte]
      change (Dual X).norm (Dual X).zero ≤ s n
      rw [(Dual X).norm_zero]; exact hs_nonneg n
    · simp only [h0, ↓reduceIte]
      change (Dual X).norm ((Dual X).smul (s n / (yStar n).opNorm) (yStar n)) ≤ s n
      rw [(Dual X).norm_smul]
      have hpos : 0 < (yStar n).opNorm := ⟨(yStar n).opNorm_nonneg, fun heq => h0 heq.symm⟩
      have hdiv_nn : 0 ≤ s n / (yStar n).opNorm := R.mul_nonneg (hs_nonneg n) (R.inv_pos hpos).1
      rw [R.abs_of_nonneg hdiv_nn, R.div_mul_cancel h0]; exact R.le_refl _
  have hwStar_seq : IsESeq c0_space (Dual X) wStar := by
    rw [c0_isESeq_iff_tendsto_zero]
    intro δ hδ
    have hδ2 : 0 < (δ / 2) * (δ / 2) := R.mul_pos (R.half_pos hδ) (R.half_pos hδ)
    obtain ⟨N, hN⟩ := hr_tend ((δ / 2) * (δ / 2)) hδ2
    refine ⟨N, fun n hn => ?_⟩
    dsimp only; rw [R.sub_zero, R.abs_of_nonneg ((Dual X).norm_nonneg _)]
    have hsqrt_lt : ∀ m, N ≤ m → R.sqrt (r m) < δ / 2 := by
      intro m hm
      have h1 := hN m hm
      rw [R.sub_zero, R.abs_of_nonneg (hr_nonneg m)] at h1
      apply Classical.byContradiction; intro hnot
      have hge := R.not_lt_iff_le.mp hnot
      have hsq : (δ / 2) * (δ / 2) ≤ R.sqrt (r m) * R.sqrt (r m) :=
        R.le_trans (R.mul_le_mul_of_nonneg_left hge (R.half_pos hδ).1)
          (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg (r m)))
      rw [R.sqrt_mul_self (hr_nonneg m)] at hsq
      exact (R.lt_iff_le_not_le.mp h1).2 hsq
    have hs_lt : s n < δ := by
      dsimp [s]
      have h1 := R.add_lt_add (hsqrt_lt n hn) (hsqrt_lt (n + 1) (Nat.le_succ_of_le hn))
      rw [R.half_add_half] at h1; exact h1
    exact R.lt_of_le_of_lt (hwStar_norm n) hs_lt
  -- Step 5: Apply HasEAP c0_space (Dual X) to E_co c0_space (Dual X) wStar!
  let M_u := c0Norm u_c0
  let A := R.sqrt (r 0)
  have hMA_nn : 0 ≤ M_u * A := R.mul_nonneg (c0Norm_nonneg u_c0) (R.sqrt_nonneg (r 0))
  have hden_pos : 0 < 2 * (M_u * A + 1) :=
    R.mul_pos R.two_pos (R.lt_of_le_of_lt hMA_nn (by have := R.add_lt_add_left R.zero_lt_one (M_u * A); rw [R.add_zero] at this; exact this))
  let δ := 1 / (2 * (M_u * A + 1))
  have hδ_pos : 0 < δ := R.div_pos R.zero_lt_one hden_pos
  obtain ⟨S, ⟨m, φs, zStars, hS_eq⟩, hS_approx⟩ :=
    h (E_co c0_space (Dual X) wStar) ⟨wStar, hwStar_seq, fun _ hy => hy⟩ δ hδ_pos
  have hS_wStar : ∀ n, (Dual X).norm ((Dual X).sub (wStar n) (S.toFun (wStar n))) ≤ δ :=
    fun n => hS_approx (wStar n) (c0_mem_c0_co (Dual X) wStar n)
  -- Show ∑_n (S (yStar n)) (u n) = 0
  have hS_sum_zero : R.HasSum (fun n => (S.toFun (yStar n)).toFun (u n)) 0 := by
    have hterm : (fun n => (S.toFun (yStar n)).toFun (u n)) =
        (fun n => R.finSum (fun k => (zStars k).toFun (u n) * (φs k).toFun (yStar n)) m) := by
      funext n; rw [hS_eq (yStar n)]
      have haux : ∀ r, ((Dual X).finSum (fun k => (Dual X).smul ((φs k).toFun (yStar n)) (zStars k)) r).toFun (u n) =
          R.finSum (fun k => (zStars k).toFun (u n) * (φs k).toFun (yStar n)) r := by
        intro r; induction r with
        | zero => rw [(Dual X).finSum_zero, R.finSum_zero]; rfl
        | succ r ihr =>
          rw [(Dual X).finSum_succ, R.finSum_succ]
          change (((Dual X).finSum (fun k => (Dual X).smul ((φs k).toFun (yStar n)) (zStars k)) r).toFun (u n)) +
            ((φs r).toFun (yStar n) * (zStars r).toFun (u n)) = _
          rw [ihr, R.mul_comm]
      exact haux m
    rw [hterm]
    exact R.hasSum_finSum_zero m (fun k n => (zStars k).toFun (u n) * (φs k).toFun (yStar n))
      (fun k _ => hsum_orth (zStars k) (φs k))
  -- Therefore ∑_n ((yStar n) - S (yStar n)) (u n) = 1
  have hdiff_sum_one : R.HasSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) 1 := by
    intro γ hγ
    obtain ⟨N1, hN1⟩ := hsum_one (γ / 2) (R.half_pos hγ)
    obtain ⟨N2, hN2⟩ := hS_sum_zero (γ / 2) (R.half_pos hγ)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hsplit : ∀ k, R.finSum (fun i => ((Dual X).sub (yStar i) (S.toFun (yStar i))).toFun (u i)) k =
        R.finSum (fun i => (yStar i).toFun (u i)) k - R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) k := by
      intro k; induction k with
      | zero => rw [R.finSum_zero, R.finSum_zero, R.finSum_zero, R.sub_zero]
      | succ k ihk =>
        rw [R.finSum_succ, R.finSum_succ, R.finSum_succ, ihk]
        change (R.finSum (fun i => (yStar i).toFun (u i)) k - R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) k) +
          ((yStar k).toFun (u k) + -(S.toFun (yStar k)).toFun (u k)) = _
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.add_assoc,
            ← R.add_assoc (-(R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) k)),
            R.add_comm (-(R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) k)) ((yStar k).toFun (u k)),
            R.add_assoc ((yStar k).toFun (u k)), ← R.add_assoc]
    rw [hsplit n]
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [R.sub_zero] at h2
    have heq : (R.finSum (fun i => (yStar i).toFun (u i)) n - R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) n) - 1 =
        (R.finSum (fun i => (yStar i).toFun (u i)) n - 1) + -(R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) n) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
          R.add_assoc, R.add_comm (-(R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) n)) (-1), ← R.add_assoc]
    rw [heq]
    have htri := R.abs_add (R.finSum (fun i => (yStar i).toFun (u i)) n - 1) (-(R.finSum (fun i => (S.toFun (yStar i)).toFun (u i)) n))
    rw [R.abs_neg] at htri
    have hsum := R.add_lt_add h1 h2; rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt htri hsum
  -- On the other hand, every partial sum has absolute value ≤ 1/2!
  have hbound_half : ∀ N, R.abs (R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N) ≤ 1 / 2 := by
    intro N
    have h1 : R.abs (R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N) ≤
        R.finSum (fun n => R.abs (((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n))) N := by
      induction N with
      | zero => rw [R.finSum_zero, R.finSum_zero, R.abs_zero]; exact R.le_refl 0
      | succ N ihN =>
        rw [R.finSum_succ, R.finSum_succ]
        exact R.le_trans (R.abs_add _ _) (R.add_le_add_right ihN _)
    have h2 : R.finSum (fun n => R.abs (((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n))) N ≤
        R.finSum (fun n => lam n * (δ * M_u)) N := by
      apply R.finSum_le_finSum; intro n
      have hfac : (Dual X).sub (yStar n) (S.toFun (yStar n)) =
          (Dual X).smul (lam n) ((Dual X).sub (wStar n) (S.toFun (wStar n))) := by
        rw [← hwStar_eq n, S.map_smul]; unfold BanachSpace.sub; rw [(Dual X).smul_add, (Dual X).smul_neg]
      rw [hfac]
      change R.abs (lam n * ((Dual X).sub (wStar n) (S.toFun (wStar n))).toFun (u n)) ≤ lam n * (δ * M_u)
      rw [R.abs_mul, R.abs_of_nonneg (hlam_nonneg n)]
      apply R.mul_le_mul_of_nonneg_left _ (hlam_nonneg n)
      have ha := ((Dual X).sub (wStar n) (S.toFun (wStar n))).norm_apply_le (u n)
      exact R.le_trans ha (R.le_trans (R.mul_le_mul_of_nonneg_right (hS_wStar n) (X.norm_nonneg (u n)))
        (R.mul_le_mul_of_nonneg_left (c0Norm_ge u_c0 n) hδ_pos.1))
    have h3 : ∀ k, R.finSum (fun n => lam n * (δ * M_u)) k = R.finSum lam k * (δ * M_u) := by
      intro k; induction k with
      | zero => rw [R.finSum_zero, R.finSum_zero, R.zero_mul]
      | succ k ihk => rw [R.finSum_succ, R.finSum_succ, ihk, R.right_distrib]
    have h4 : R.finSum lam N * (δ * M_u) ≤ A * (δ * M_u) :=
      R.mul_le_mul_of_nonneg_right (hlam_sum N) (R.mul_nonneg hδ_pos.1 (c0Norm_nonneg u_c0))
    have h5 : A * (δ * M_u) ≤ 1 / 2 := by
      have heq : A * (δ * M_u) = (M_u * A) / (2 * (M_u * A + 1)) := by
        dsimp [δ]; change A * ((1 * R.inv (2 * (M_u * A + 1))) * M_u) = (M_u * A) * R.inv (2 * (M_u * A + 1))
        rw [R.one_mul, R.mul_comm (R.inv _) M_u, ← R.mul_assoc, R.mul_comm A M_u]
      rw [heq]
      have hle_num : M_u * A ≤ M_u * A + 1 := by
        have := R.add_le_add_left R.zero_lt_one.1 (M_u * A); rw [R.add_zero] at this; exact this
      have h6 := R.mul_le_mul_of_nonneg_right hle_num (R.inv_pos hden_pos).1
      have h7 : (M_u * A + 1) * R.inv (2 * (M_u * A + 1)) = 1 / 2 := by
        have hmul : ((M_u * A + 1) * R.inv (2 * (M_u * A + 1))) * (2 * (M_u * A + 1)) =
            (1 / 2) * (2 * (M_u * A + 1)) := by
          rw [R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hden_pos), R.mul_one]
          change M_u * A + 1 = (1 * R.inv 2) * (2 * (M_u * A + 1))
          rw [R.one_mul, ← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt R.two_pos), R.one_mul]
        have h8 := congrArg (fun z => z * R.inv (2 * (M_u * A + 1))) hmul
        rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hden_pos), R.mul_one,
            R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hden_pos), R.mul_one] at h8
        exact h8
      rw [h7] at h6; exact h6
    exact R.le_trans h1 (R.le_trans h2 ((h3 N) ▸ R.le_trans h4 h5))
  -- Contradiction: partial sums converge to 1, yet all have |·| ≤ 1/2!
  have h4pos : (0 : R) < 4 := by
    change R.ofRat 0 < R.ofRat 4; rw [R.ofRat_lt]; decide
  have h14_pos : (0 : R) < 1 / 4 := R.div_pos R.zero_lt_one h4pos
  obtain ⟨N, hN⟩ := hdiff_sum_one (1 / 4) h14_pos
  have h1 := hN N (Nat.le_refl N)
  have h2 := hbound_half N
  -- |1| ≤ |S_N| + |S_N - 1| ≤ 1/2 + 1/4 = 3/4 < 1
  have h3 : (1 : R) ≤ R.abs (R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N) +
      R.abs (R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N - 1) := by
    have heq : (1 : R) = R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N +
        (-(R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N - 1)) := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have habs1 : (1 : R) = R.abs 1 := (R.abs_of_nonneg R.zero_lt_one.1).symm
    have htri := R.abs_add (R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N)
      (-(R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N - 1))
    rw [← heq, ← habs1, R.abs_neg] at htri; exact htri
  have h4 : (1 : R) < 1 / 2 + 1 / 4 := by
    have ha := R.add_le_add_right h2 (R.abs (R.finSum (fun n => ((Dual X).sub (yStar n) (S.toFun (yStar n))).toFun (u n)) N - 1))
    have hb := R.add_lt_add_left h1 (1 / 2)
    exact R.lt_of_le_of_lt (R.le_trans h3 ha) hb
  have h5 : (1 : R) / 2 + 1 / 4 < 1 := by
    have hmul : ((1 : R) / 2 + 1 / 4) * 4 < 1 * 4 := by
      rw [R.right_distrib, R.one_mul]
      have h4eq : (4 : R) = 2 * 2 := by
        change R.ofRat 4 = R.ofRat 2 * R.ofRat 2; rw [← R.ofRat_mul]; congr 1; grind
      have h42 : (1 : R) / 2 * 4 = 2 := by
        rw [h4eq]; change (1 * R.inv 2) * (2 * 2) = 2
        rw [R.one_mul, ← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt R.two_pos), R.one_mul]
      have h44 : (1 : R) / 4 * 4 = 1 := R.div_mul_cancel (R.ne_of_gt h4pos)
      rw [h42, h44]
      change R.ofRat 2 + R.ofRat 1 < R.ofRat 4
      rw [← R.ofRat_add, R.ofRat_lt]; grind
    have hinv := R.mul_pos (R.sub_pos.mpr hmul) (R.inv_pos h4pos)
    rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt h4pos),
        R.mul_one, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt h4pos), R.mul_one, ← R.sub_eq_add_neg] at hinv
    exact R.sub_pos.mp hinv
  exact (R.lt_iff_le_not_le.mp (R.lt_trans h4 h5)).2 (R.le_refl 1)

-- ============================================================================
-- Section 5C: Grothendieck Compactness Criterion, q-Compactness, and Main Theorems
-- ============================================================================

def TotallyBounded (X : BanachSpace) (K : X.carrier → Prop) : Prop :=
  ∀ δ : R, 0 < δ → ∃ (m : Nat) (pts : Nat → X.carrier),
    ∀ x, K x → ∃ i, i < m ∧ X.norm (X.sub x (pts i)) ≤ δ

-- Helper powers of 2 on R
noncomputable def pow2R : Nat → R
  | 0 => 1
  | n + 1 => 2 * pow2R n

theorem pow2R_pos (n : Nat) : 0 < pow2R n := by
  induction n with
  | zero => exact R.zero_lt_one
  | succ n ih => exact R.mul_pos R.two_pos ih

theorem pow2R_ge_ofNat (n : Nat) : R.ofNat n ≤ pow2R n := by
  have hofNat_succ : ∀ k : Nat, R.ofNat (k + 1) = R.ofNat k + 1 := by
    intro k; change R.ofRat (Nat.cast (k + 1)) = R.ofRat (Nat.cast k) + R.ofRat 1
    rw [← R.ofRat_add]; congr 1
    change (((k + 1 : Nat) : Int) : Rat) = ((k : Int) : Rat) + 1; grind
  induction n with
  | zero => exact R.zero_lt_one.1
  | succ n ih =>
    rw [hofNat_succ]; unfold pow2R
    have h1 : (1 : R) ≤ pow2R n := by
      clear ih; induction n with
      | zero => exact R.le_refl 1
      | succ k ihk =>
        unfold pow2R
        have := R.mul_le_mul_of_nonneg_left ihk R.two_pos.1
        rw [R.mul_one] at this
        have h12 : (1 : R) ≤ 2 := by
          have := R.add_le_add_left R.zero_lt_one.1 1; rw [R.add_zero] at this
          have h2eq : (1 : R) + 1 = 2 := by change R.ofRat 1 + R.ofRat 1 = R.ofRat 2; rw [← R.ofRat_add]; congr 1; grind
          rw [h2eq] at this; exact this
        exact R.le_trans h12 this
    have h2 : (2 : R) * pow2R n = pow2R n + pow2R n := by
      have h2eq : (2 : R) = 1 + 1 := by change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1; grind
      rw [h2eq, R.right_distrib, R.one_mul]
    rw [h2]
    exact R.add_le_add ih h1

theorem pow2R_mono {a b : Nat} (h : a ≤ b) : pow2R a ≤ pow2R b := by
  induction h with
  | refl => exact R.le_refl _
  | @step b' _ ih =>
    change pow2R a ≤ 2 * pow2R b'
    have h2 : (2 : R) * pow2R b' = pow2R b' + pow2R b' := by
      have h2eq : (2 : R) = 1 + 1 := by change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1; grind
      rw [h2eq, R.right_distrib, R.one_mul]
    rw [h2]
    have hle := R.add_le_add_left (pow2R_pos b').1 (pow2R b')
    rw [R.add_zero] at hle
    exact R.le_trans ih hle

-- Helper: geometric series ∑_{k<N} 1 / 2^{k+1} = 1 - 1 / 2^N
theorem finSum_inv_pow2 (N : Nat) :
    R.finSum (fun k => 1 / pow2R (k + 1)) N = 1 - 1 / pow2R N := by
  induction N with
  | zero =>
    rw [R.finSum_zero]; unfold pow2R
    change 0 = 1 - 1 * R.inv 1
    have hinv1 : R.inv (1 : R) = 1 := by
      have h := R.mul_inv_cancel (R.ne_of_gt R.zero_lt_one); rw [R.one_mul] at h; exact h
    rw [hinv1, R.mul_one, R.sub_self]
  | succ N ih =>
    rw [R.finSum_succ, ih]
    have hhalf : 1 / pow2R (N + 1) + 1 / pow2R (N + 1) = 1 / pow2R N := by
      have hp : 0 < pow2R (N + 1) := pow2R_pos (N + 1)
      have hpN : 0 < pow2R N := pow2R_pos N
      have hmul : (1 / pow2R (N + 1) + 1 / pow2R (N + 1)) * pow2R (N + 1) = (1 / pow2R N) * pow2R (N + 1) := by
        rw [R.right_distrib, R.div_mul_cancel (R.ne_of_gt hp)]
        change 1 + 1 = (1 * R.inv (pow2R N)) * (2 * pow2R N)
        rw [R.one_mul, R.mul_comm 2 (pow2R N), ← R.mul_assoc, R.inv_mul_cancel (R.ne_of_gt hpN), R.one_mul]
        change R.ofRat 1 + R.ofRat 1 = R.ofRat 2; rw [← R.ofRat_add]; congr 1; grind
      have h2 := congrArg (fun z => z * R.inv (pow2R (N + 1))) hmul
      rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hp), R.mul_one,
          R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hp), R.mul_one] at h2
      exact h2
    rw [← hhalf, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
        R.add_assoc 1, R.add_assoc (-(1 / pow2R (N + 1))), R.neg_add_cancel, R.add_zero]

-- Helper: Archimedean bound for R.ofNat
theorem R.exists_ofNat_gt (x : R) : ∃ N : Nat, x < R.ofNat N := by
  obtain ⟨n, hn⟩ := R.archimedean x
  exact ⟨n, hn⟩

-- Helper: cPair monotonicity in both coordinates
theorem cPair_le_cPair {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    cPair a1 b1 ≤ cPair a2 b2 := by
  unfold cPair
  have h1 : (a1 + b1) * (a1 + b1 + 1) ≤ (a2 + b2) * (a2 + b2 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 := Nat.div_le_div_right (c := 2) h1
  omega

-- Lemma 5.3: Grothendieck Compactness Criterion
-- Every totally bounded subset K of a Banach space X is c_0-compact!
theorem isECompact_c0_of_totallyBounded (X : BanachSpace) (K : X.carrier → Prop)
    (hK : TotallyBounded X K) : IsECompact c0_space X K := by
  by_cases hne : ∃ x, K x
  · -- Pick a 1-net to get a uniform norm bound R_bound > 0 on K
    obtain ⟨m_b, pts_b, hpts_b⟩ := hK 1 R.zero_lt_one
    have hmax_ex : ∀ L, ∃ B : R, 0 ≤ B ∧ ∀ i, i < L → X.norm (pts_b i) ≤ B := by
      intro L; induction L with
      | zero => exact ⟨0, R.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      | succ L ih =>
        obtain ⟨B, hB0, hB⟩ := ih
        refine ⟨B + X.norm (pts_b L), by have := R.add_le_add hB0 (X.norm_nonneg (pts_b L)); rw [R.add_zero] at this; exact this,
                fun i hi => ?_⟩
        by_cases hiL : i = L
        · rw [hiL]; have := R.add_le_add_right hB0 (X.norm (pts_b L)); rw [R.zero_add] at this; exact this
        · have := R.add_le_add_left (X.norm_nonneg (pts_b L)) (X.norm (pts_b i)); rw [R.add_zero] at this
          exact R.le_trans (hB i (by omega)) (by have h2 := R.add_le_add_left (X.norm_nonneg (pts_b L)) B; rw [R.add_zero] at h2; exact h2)
    obtain ⟨B_pts, hB0, hB_pts⟩ := hmax_ex m_b
    let R_b : R := B_pts + 2
    have hRb_pos : 0 < R_b :=
      R.lt_of_le_of_lt hB0 (by have := R.add_lt_add_left R.two_pos B_pts; rw [R.add_zero] at this; exact this)
    have hK_bdd : ∀ x, K x → X.norm x ≤ R_b := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := hpts_b x hx
      have htri : X.norm x ≤ X.norm (X.sub x (pts_b i)) + X.norm (pts_b i) := by
        have heq : x = X.add (X.sub x (pts_b i)) (pts_b i) := by
          unfold BanachSpace.sub; rw [X.add_assoc, X.neg_add_cancel, X.add_zero]
        conv => lhs; rw [heq]
        exact X.norm_add_le _ _
      have h12 : (1 : R) ≤ 2 := by
        have := R.add_le_add_left R.zero_lt_one.1 1; rw [R.add_zero] at this
        have h2eq : (1 : R) + 1 = 2 := by change R.ofRat 1 + R.ofRat 1 = R.ofRat 2; rw [← R.ofRat_add]; congr 1; grind
        rw [h2eq] at this; exact this
      exact R.le_trans htri (by rw [R.add_comm]; exact R.add_le_add (hB_pts i hi) (R.le_trans hxi h12))
    -- For each k, choose a finite (R_b / (pow2R (k+1) * pow2R (k+1)))-net (mk k, Fk k) of K
    have hnet : ∀ k : Nat, ∃ (m : Nat) (pts : Nat → X.carrier),
        ∀ x, K x → ∃ i, i < m ∧ X.norm (X.sub x (pts i)) ≤ R_b / (pow2R (k + 1) * pow2R (k + 1)) :=
      fun k => hK (R_b / (pow2R (k + 1) * pow2R (k + 1)))
        (R.div_pos hRb_pos (R.mul_pos (pow2R_pos (k + 1)) (pow2R_pos (k + 1))))
    let mk : Nat → Nat := fun k => Classical.choose (hnet k)
    let Fk : Nat → Nat → X.carrier := fun k => Classical.choose (Classical.choose_spec (hnet k))
    have hFk : ∀ k x, K x → ∃ i, i < mk k ∧ X.norm (X.sub x (Fk k i)) ≤ R_b / (pow2R (k + 1) * pow2R (k + 1)) :=
      fun k => Classical.choose_spec (Classical.choose_spec (hnet k))
    -- Define sequence z : Nat → X.carrier via cUnpair
    let z : Nat → X.carrier := fun n =>
      match (cUnpair n).1 with
      | 0 =>
        let r := (cUnpair n).2
        if r < mk 0 then X.smul 2 (Fk 0 r) else X.zero
      | j + 1 =>
        let r := (cUnpair n).2
        let i1 := (cUnpair r).1
        let i2 := (cUnpair r).2
        let v := X.sub (Fk (j + 1) i1) (Fk j i2)
        if i1 < mk (j + 1) ∧ i2 < mk j ∧ X.norm v ≤ 2 * R_b / (pow2R (j + 1) * pow2R (j + 1)) then
          X.smul (pow2R (j + 2)) v
        else X.zero
    -- Helper: norm bound for z n when (cUnpair n).1 = j + 1
    have hz_norm_succ : ∀ n j, (cUnpair n).1 = j + 1 →
        X.norm (z n) ≤ 4 * R_b / pow2R j := by
      intro n j hj
      dsimp [z]; rw [hj]; dsimp only
      split
      · rename_i hcond
        rw [X.norm_smul, R.abs_of_nonneg (pow2R_pos (j + 2)).1]
        have h1 := R.mul_le_mul_of_nonneg_left hcond.2.2 (pow2R_pos (j + 2)).1
        have hsimp : pow2R (j + 2) * (2 * R_b / (pow2R (j + 1) * pow2R (j + 1))) = 2 * R_b / pow2R j := by
          have hpj := pow2R_pos j
          have hpj1 := pow2R_pos (j + 1)
          have hden := R.mul_pos hpj1 hpj1
          have hmul : (pow2R (j + 2) * (2 * R_b / (pow2R (j + 1) * pow2R (j + 1)))) * (pow2R (j + 1) * pow2R (j + 1)) =
              (2 * R_b / pow2R j) * (pow2R (j + 1) * pow2R (j + 1)) := by
            rw [R.mul_assoc, R.div_mul_cancel (R.ne_of_gt hden)]
            change (2 * pow2R (j + 1)) * (2 * R_b) = ((2 * R_b) * R.inv (pow2R j)) * ((2 * pow2R j) * pow2R (j + 1))
            rw [R.mul_assoc (2 * R_b), ← R.mul_assoc (R.inv (pow2R j)),
                R.mul_comm 2 (pow2R j), ← R.mul_assoc (R.inv (pow2R j)) (pow2R j),
                R.inv_mul_cancel (R.ne_of_gt hpj), R.one_mul, R.mul_comm (2 * pow2R (j + 1)) (2 * R_b)]
          have h2 := congrArg (fun t => t * R.inv (pow2R (j + 1) * pow2R (j + 1))) hmul
          rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hden), R.mul_one,
              R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hden), R.mul_one] at h2
          exact h2
        rw [hsimp] at h1
        have h24 : (2 : R) ≤ 4 := by change R.ofRat 2 ≤ R.ofRat 4; rw [R.ofRat_le]; decide
        have hle24 : 2 * R_b / pow2R j ≤ 4 * R_b / pow2R j :=
          R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_right h24 hRb_pos.1) (R.inv_pos (pow2R_pos j)).1
        exact R.le_trans h1 hle24
      · rw [X.norm_zero]; exact (R.div_pos (R.mul_pos (by change R.ofRat 0 < R.ofRat 4; rw [R.ofRat_lt]; decide) hRb_pos) (pow2R_pos j)).1
    -- Show z is a c_0-sequence (‖z n‖ → 0)
    have hz_seq : IsESeq c0_space X z := by
      rw [c0_isESeq_iff_tendsto_zero]
      intro δ hδ
      -- Pick K0 such that 4 * R_b / pow2R K0 < δ
      obtain ⟨K0, hK0⟩ := R.exists_ofNat_gt (4 * R_b / δ)
      -- Bound all active indices for k ≤ K0
      have hact_bdd : ∀ L, ∃ N0, ∀ n, N0 ≤ n → (cUnpair n).1 < L → z n = X.zero := by
        intro L; induction L with
        | zero => exact ⟨0, fun n _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
        | succ L ih =>
          obtain ⟨N1, hN1⟩ := ih
          cases L with
          | zero =>
            refine ⟨Nat.max N1 (cPair 0 (mk 0) + 1), fun n hn hlt => ?_⟩
            have hk0 : (cUnpair n).1 = 0 := by omega
            dsimp [z]; rw [hk0]
            have hnot : ¬((cUnpair n).2 < mk 0) := by
              intro hlt2
              have hle : n ≤ cPair 0 (mk 0) := by
                rw [← cPair_cUnpair n, hk0]; exact cPair_le_cPair (Nat.le_refl 0) (by omega)
              have hle2 := Nat.le_trans (Nat.le_max_right N1 (cPair 0 (mk 0) + 1)) hn
              omega
            simp only [hnot, ↓reduceIte]
          | succ j =>
            let B := cPair (j + 1) (cPair (mk (j + 1)) (mk j)) + 1
            refine ⟨Nat.max N1 B, fun n hn hlt => ?_⟩
            by_cases hkj : (cUnpair n).1 = j + 1
            · dsimp [z]; rw [hkj]
              have hnot : ¬((cUnpair (cUnpair n).2).1 < mk (j + 1) ∧ (cUnpair (cUnpair n).2).2 < mk j ∧
                  X.norm (X.sub (Fk (j + 1) (cUnpair (cUnpair n).2).1) (Fk j (cUnpair (cUnpair n).2).2)) ≤
                    2 * R_b / (pow2R (j + 1) * pow2R (j + 1))) := by
                intro hcond
                have hr_le : (cUnpair n).2 ≤ cPair (mk (j + 1)) (mk j) := by
                  rw [← cPair_cUnpair (cUnpair n).2]
                  exact cPair_le_cPair (by omega) (by omega)
                have hn_le : n ≤ cPair (j + 1) (cPair (mk (j + 1)) (mk j)) := by
                  rw [← cPair_cUnpair n, hkj]
                  exact cPair_le_cPair (Nat.le_refl _) hr_le
                have hle2 := Nat.le_trans (Nat.le_max_right N1 B) hn
                omega
              simp only [hnot, ↓reduceIte]
            · exact hN1 n (Nat.le_trans (Nat.le_max_left N1 B) hn) (by omega)
      obtain ⟨N0, hN0⟩ := hact_bdd (K0 + 1)
      refine ⟨N0, fun n hn => ?_⟩
      dsimp only; rw [R.sub_zero, R.abs_of_nonneg (X.norm_nonneg _)]
      by_cases hk : (cUnpair n).1 < K0 + 1
      · rw [hN0 n hn hk, X.norm_zero]; exact hδ
      · have hk_ge : K0 + 1 ≤ (cUnpair n).1 := Nat.le_of_not_lt hk
        let j := (cUnpair n).1 - 1
        have hj_eq : (cUnpair n).1 = j + 1 := by omega
        have hj_ge : K0 ≤ j := by omega
        have h1 := hz_norm_succ n j hj_eq
        have h2 : 4 * R_b / pow2R j ≤ 4 * R_b / pow2R K0 := by
          have h4Rb_nn : 0 ≤ 4 * R_b := R.mul_nonneg (by change R.ofRat 0 ≤ R.ofRat 4; rw [R.ofRat_le]; decide) hRb_pos.1
          have hinv : R.inv (pow2R j) ≤ R.inv (pow2R K0) := by
            have hpj := pow2R_pos j; have hpK := pow2R_pos K0
            have hm := pow2R_mono hj_ge
            have h3 := R.mul_le_mul_of_nonneg_left hm (R.inv_pos hpK).1
            rw [R.inv_mul_cancel (R.ne_of_gt hpK)] at h3
            have h4 := R.mul_le_mul_of_nonneg_right h3 (R.inv_pos hpj).1
            rw [R.one_mul, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hpj), R.mul_one] at h4
            exact h4
          exact R.mul_le_mul_of_nonneg_left hinv h4Rb_nn
        have h3 : 4 * R_b / pow2R K0 < δ := by
          have hlt1 : 4 * R_b / δ < pow2R K0 := R.lt_of_lt_of_le hK0 (pow2R_ge_ofNat K0)
          have hm1 := R.mul_pos (R.sub_pos.mpr hlt1) hδ
          rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.div_mul_cancel (R.ne_of_gt hδ), ← R.sub_eq_add_neg] at hm1
          have hm2 := R.mul_pos hm1 (R.inv_pos (pow2R_pos K0))
          rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.mul_comm (pow2R K0) δ,
              R.mul_assoc δ, R.mul_inv_cancel (R.ne_of_gt (pow2R_pos K0)), R.mul_one, ← R.sub_eq_add_neg] at hm2
          exact R.sub_pos.mp hm2
        exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
    -- Now show ∀ x, K x → E_co c0_space X z x
    refine ⟨z, hz_seq, fun x hx => ?_⟩
    let idx : Nat → Nat := fun k => Classical.choose (hFk k x hx)
    have hidx_lt : ∀ k, idx k < mk k := fun k => (Classical.choose_spec (hFk k x hx)).1
    have hidx_dist : ∀ k, X.norm (X.sub x (Fk k (idx k))) ≤ R_b / (pow2R (k + 1) * pow2R (k + 1)) :=
      fun k => (Classical.choose_spec (hFk k x hx)).2
    let pos : Nat → Nat := fun k =>
      match k with
      | 0 => cPair 0 (idx 0)
      | j + 1 => cPair (j + 1) (cPair (idx (j + 1)) (idx j))
    have hpos_fst : ∀ k, (cUnpair (pos k)).1 = k := by
      intro k; cases k with
      | zero => dsimp [pos]; rw [cUnpair_cPair]
      | succ j => dsimp [pos]; rw [cUnpair_cPair]
    have hpos_inj : ∀ k1 k2, pos k1 = pos k2 → k1 = k2 := by
      intro k1 k2 heq
      have h := congrArg (fun n => (cUnpair n).1) heq
      rw [hpos_fst k1, hpos_fst k2] at h; exact h
    -- Check z (pos k)
    have hz_pos0 : z (pos 0) = X.smul 2 (Fk 0 (idx 0)) := by
      dsimp [z, pos]; rw [cUnpair_cPair]; simp only [hidx_lt 0, ↓reduceIte]
    have hz_pos_succ : ∀ j, z (pos (j + 1)) = X.smul (pow2R (j + 2)) (X.sub (Fk (j + 1) (idx (j + 1))) (Fk j (idx j))) := by
      intro j; dsimp [z, pos]; rw [cUnpair_cPair]; dsimp only; rw [cUnpair_cPair]
      have hdist_v : X.norm (X.sub (Fk (j + 1) (idx (j + 1))) (Fk j (idx j))) ≤
          2 * R_b / (pow2R (j + 1) * pow2R (j + 1)) := by
        have htri := X.norm_sub_le (Fk (j + 1) (idx (j + 1))) x (Fk j (idx j))
        rw [X.norm_sub_comm (Fk (j + 1) (idx (j + 1))) x] at htri
        have hle1 : R_b / (pow2R (j + 2) * pow2R (j + 2)) ≤ R_b / (pow2R (j + 1) * pow2R (j + 1)) := by
          have hp1 := R.mul_pos (pow2R_pos (j + 1)) (pow2R_pos (j + 1))
          have hp2 := R.mul_pos (pow2R_pos (j + 2)) (pow2R_pos (j + 2))
          have hm := R.le_trans (R.mul_le_mul_of_nonneg_left (pow2R_mono (Nat.le_succ (j + 1))) (pow2R_pos (j + 1)).1)
            (R.mul_le_mul_of_nonneg_right (pow2R_mono (Nat.le_succ (j + 1))) (pow2R_pos (j + 2)).1)
          have hinv : R.inv (pow2R (j + 2) * pow2R (j + 2)) ≤ R.inv (pow2R (j + 1) * pow2R (j + 1)) := by
            have h3 := R.mul_le_mul_of_nonneg_left hm (R.inv_pos hp1).1
            rw [R.inv_mul_cancel (R.ne_of_gt hp1)] at h3
            have h4 := R.mul_le_mul_of_nonneg_right h3 (R.inv_pos hp2).1
            rw [R.one_mul, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hp2), R.mul_one] at h4
            exact h4
          exact R.mul_le_mul_of_nonneg_left hinv hRb_pos.1
        have hsum_eq : R_b / (pow2R (j + 1) * pow2R (j + 1)) + R_b / (pow2R (j + 1) * pow2R (j + 1)) =
            2 * R_b / (pow2R (j + 1) * pow2R (j + 1)) := by
          change R_b * R.inv _ + R_b * R.inv _ = (2 * R_b) * R.inv _
          rw [← R.right_distrib]
          have h2r : R_b + R_b = 2 * R_b := by
            have h2eq : (2 : R) = 1 + 1 := by change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1; grind
            rw [h2eq, R.right_distrib, R.one_mul]
          rw [h2r]
        rw [← hsum_eq]
        exact R.le_trans htri (R.add_le_add (R.le_trans (hidx_dist (j + 1)) hle1) (hidx_dist j))
      have hcond : idx (j + 1) < mk (j + 1) ∧ idx j < mk j ∧
          X.norm (X.sub (Fk (j + 1) (idx (j + 1))) (Fk j (idx j))) ≤ 2 * R_b / (pow2R (j + 1) * pow2R (j + 1)) :=
        ⟨hidx_lt (j + 1), hidx_lt j, hdist_v⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    -- Define eStar : BLin c0_space.space R_Banach by a ↦ ∑_k (1 / pow2R (k+1)) * a.seq (pos k)
    have heStar_sum_ex : ∀ a : c0_space.space.carrier,
        ∃ s : R, R.HasSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) s := by
      intro a
      have hbdd : ∀ N, R.finSum (fun k => R_Banach.norm ((1 / pow2R (k + 1)) * a.seq (pos k))) N ≤ c0Norm a := by
        intro N
        have h1 : R.finSum (fun k => R.abs ((1 / pow2R (k + 1)) * a.seq (pos k))) N ≤
            R.finSum (fun k => (1 / pow2R (k + 1)) * c0Norm a) N := by
          apply R.finSum_le_finSum; intro k
          rw [R.abs_mul, R.abs_of_nonneg (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1]
          exact R.mul_le_mul_of_nonneg_left (c0Norm_ge a (pos k)) (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1
        have h2 : ∀ M, R.finSum (fun k => (1 / pow2R (k + 1)) * c0Norm a) M =
            R.finSum (fun k => 1 / pow2R (k + 1)) M * c0Norm a := by
          intro M; induction M with
          | zero => rw [R.finSum_zero, R.finSum_zero, R.zero_mul]
          | succ M ihM => rw [R.finSum_succ, R.finSum_succ, ihM, R.right_distrib]
        have h3 : R.finSum (fun k => 1 / pow2R (k + 1)) N ≤ 1 := by
          rw [finSum_inv_pow2 N]
          have := R.add_le_add_left (R.neg_le_neg (R.div_pos R.zero_lt_one (pow2R_pos N)).1) 1
          rw [R.neg_zero, R.add_zero, ← R.sub_eq_add_neg] at this; exact this
        have h4 := R.mul_le_mul_of_nonneg_right h3 (c0Norm_nonneg a)
        rw [R.one_mul] at h4
        exact R.le_trans h1 ((h2 N) ▸ h4)
      obtain ⟨s, hs⟩ := R_Banach.hasSum_of_abs_bdd (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) (c0Norm a) hbdd
      refine ⟨s, fun δ hδ => ?_⟩
      obtain ⟨N, hN⟩ := hs δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      change R.abs (R_Banach.finSum _ n - s) < δ at h
      rw [R_Banach_finSum] at h; exact h
    let eStarFun : c0_space.space.carrier → R := fun a => Classical.choose (heStar_sum_ex a)
    have heStar_hasSum : ∀ a, R.HasSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) (eStarFun a) :=
      fun a => Classical.choose_spec (heStar_sum_ex a)
    have heStar_add : ∀ a b, eStarFun (c0_space.space.add a b) = eStarFun a + eStarFun b := by
      intro a b
      apply R.tendsto_unique (heStar_hasSum (c0_space.space.add a b))
      intro δ hδ
      obtain ⟨N1, hN1⟩ := heStar_hasSum a (δ / 2) (R.half_pos hδ)
      obtain ⟨N2, hN2⟩ := heStar_hasSum b (δ / 2) (R.half_pos hδ)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have hsplit : ∀ M, R.finSum (fun k => (1 / pow2R (k + 1)) * (c0_space.space.add a b).seq (pos k)) M =
          R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) M +
          R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) M := by
        intro M; induction M with
        | zero => rw [R.finSum_zero, R.finSum_zero, R.finSum_zero, R.add_zero]
        | succ M ihM =>
          rw [R.finSum_succ, R.finSum_succ, R.finSum_succ, ihM]
          change _ + (1 / pow2R (M + 1)) * (a.seq (pos M) + b.seq (pos M)) = _
          rw [R.left_distrib, R.add_assoc, ← R.add_assoc (R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) M),
              R.add_comm (R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) M), R.add_assoc, ← R.add_assoc]
      rw [hsplit n]
      have heq : (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) n +
                  R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) n) - (eStarFun a + eStarFun b) =
          (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) n - eStarFun a) +
          (R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) n - eStarFun b) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
            R.add_assoc, ← R.add_assoc (R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) n),
            R.add_comm (R.finSum (fun k => (1 / pow2R (k + 1)) * b.seq (pos k)) n) (-eStarFun a),
            R.add_assoc (-eStarFun a), ← R.add_assoc]
      rw [heq]
      have hsum := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
        (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
      rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt (R.abs_add _ _) hsum
    have heStar_smul : ∀ c a, eStarFun (c0_space.space.smul c a) = c * eStarFun a := by
      intro c a
      apply R.tendsto_unique (heStar_hasSum (c0_space.space.smul c a))
      intro δ hδ
      have hcpos : 0 < R.abs c + 1 :=
        R.lt_of_le_of_lt (R.abs_nonneg c) (by have := R.add_lt_add_left R.zero_lt_one (R.abs c); rw [R.add_zero] at this; exact this)
      obtain ⟨N, hN⟩ := heStar_hasSum a (δ / (R.abs c + 1)) (R.div_pos hδ hcpos)
      refine ⟨N, fun n hn => ?_⟩
      have hfac : ∀ M, R.finSum (fun k => (1 / pow2R (k + 1)) * (c0_space.space.smul c a).seq (pos k)) M =
          c * R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) M := by
        intro M; induction M with
        | zero => rw [R.finSum_zero, R.finSum_zero, R.mul_zero]
        | succ M ihM =>
          rw [R.finSum_succ, R.finSum_succ, ihM, R.left_distrib]
          congr 1; change (1 / pow2R (M + 1)) * (c * a.seq (pos M)) = c * ((1 / pow2R (M + 1)) * a.seq (pos M))
          rw [R.mul_left_comm]
      rw [hfac n, show c * R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) n - c * eStarFun a =
          c * (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) n - eStarFun a) by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg], R.abs_mul]
      have h1 := R.mul_le_mul_of_nonneg_right
        (by have := R.add_le_add_left R.zero_lt_one.1 (R.abs c); rw [R.add_zero] at this; exact this)
        (R.abs_nonneg (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) n - eStarFun a))
      have h2 := R.mul_pos hcpos (R.sub_pos.mpr (hN n hn))
      rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg,
          R.mul_comm (R.abs c + 1) (δ / (R.abs c + 1)), R.div_mul_cancel (R.ne_of_gt hcpos),
          ← R.sub_eq_add_neg] at h2
      exact R.lt_of_le_of_lt h1 (R.sub_pos.mp h2)
    have heStar_bdd : ∀ a, R.abs (eStarFun a) ≤ 1 * c0Norm a := by
      intro a; rw [R.one_mul]
      apply R.le_of_forall_pos_le_add; intro δ hδ
      obtain ⟨N, hN⟩ := heStar_hasSum a δ hδ
      have h1 := hN N (Nat.le_refl N)
      have h2 : R.abs (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N) ≤ c0Norm a := by
        have ha : ∀ M, R.abs (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) M) ≤
            R.finSum (fun k => R.abs ((1 / pow2R (k + 1)) * a.seq (pos k))) M := by
          intro M; induction M with
          | zero => rw [R.finSum_zero, R.finSum_zero, R.abs_zero]; exact R.le_refl 0
          | succ M ihM => rw [R.finSum_succ, R.finSum_succ]; exact R.le_trans (R.abs_add _ _) (R.add_le_add_right ihM _)
        have hb : R.finSum (fun k => R.abs ((1 / pow2R (k + 1)) * a.seq (pos k))) N ≤
            R.finSum (fun k => (1 / pow2R (k + 1)) * c0Norm a) N := by
          apply R.finSum_le_finSum; intro k
          rw [R.abs_mul, R.abs_of_nonneg (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1]
          exact R.mul_le_mul_of_nonneg_left (c0Norm_ge a (pos k)) (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1
        have hc : ∀ M, R.finSum (fun k => (1 / pow2R (k + 1)) * c0Norm a) M =
            R.finSum (fun k => 1 / pow2R (k + 1)) M * c0Norm a := by
          intro M; induction M with
          | zero => rw [R.finSum_zero, R.finSum_zero, R.zero_mul]
          | succ M ihM => rw [R.finSum_succ, R.finSum_succ, ihM, R.right_distrib]
        have hd : R.finSum (fun k => 1 / pow2R (k + 1)) N ≤ 1 := by
          rw [finSum_inv_pow2 N]
          have := R.add_le_add_left (R.neg_le_neg (R.div_pos R.zero_lt_one (pow2R_pos N)).1) 1
          rw [R.neg_zero, R.add_zero, ← R.sub_eq_add_neg] at this; exact this
        have he := R.mul_le_mul_of_nonneg_right hd (c0Norm_nonneg a); rw [R.one_mul] at he
        exact R.le_trans (ha N) (R.le_trans hb ((hc N) ▸ he))
      have htri : R.abs (eStarFun a) ≤ R.abs (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N) +
          R.abs (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N - eStarFun a) := by
        have heq : eStarFun a = R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N +
            -(R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N - eStarFun a) := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have h := R.abs_add (R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N)
          (-(R.finSum (fun k => (1 / pow2R (k + 1)) * a.seq (pos k)) N - eStarFun a))
        rw [← heq, R.abs_neg] at h; exact h
      exact R.le_trans htri (R.add_le_add h2 h1.1)
    let eStar : BLin c0_space.space R_Banach :=
      ⟨eStarFun, heStar_add, heStar_smul, ⟨1, R.zero_lt_one.1, heStar_bdd⟩⟩
    have heStar_norm : eStar.opNorm ≤ 1 := eStar.opNorm_le R.zero_lt_one.1 heStar_bdd
    -- Compute eStar (c0_space.e n)
    have heStar_e : ∀ n, eStar.toFun (c0_space.e n) =
        if n = pos (cUnpair n).1 then 1 / pow2R ((cUnpair n).1 + 1) else 0 := by
      intro n
      apply R.tendsto_unique (heStar_hasSum (c0_space.e n))
      intro δ hδ
      refine ⟨(cUnpair n).1 + 1, fun m hm => ?_⟩
      have hsum : ∀ L, R.finSum (fun k => (1 / pow2R (k + 1)) * (c0_space.e n).seq (pos k)) L =
          if n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L then 1 / pow2R ((cUnpair n).1 + 1) else 0 := by
        intro L; induction L with
        | zero =>
          rw [R.finSum_zero]
          have hnot : ¬(n = pos (cUnpair n).1 ∧ (cUnpair n).1 < 0) := fun h => Nat.not_lt_zero _ h.2
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
        | succ L ihL =>
          rw [R.finSum_succ, ihL]
          change (if n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L then 1 / pow2R ((cUnpair n).1 + 1) else 0) +
            (1 / pow2R (L + 1)) * (if pos L = n then 1 else 0) = _
          by_cases hL : pos L = n
          · have hL_eq : L = (cUnpair n).1 := by rw [← hL, hpos_fst L]
            have hnpos : n = pos (cUnpair n).1 := by rw [← hL_eq, hL]
            have h1 : ¬(n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L) := by omega
            have h2 : n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L + 1 := ⟨hnpos, by omega⟩
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                ite_eq_left_iff.mpr (fun h => absurd hL h),
                ite_eq_left_iff.mpr (fun h => absurd h2 h),
                R.zero_add, R.mul_one, hL_eq]
          · have hiff : (n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L) ↔ (n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L + 1) := by
              constructor
              · intro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
              · intro ⟨h1, h2⟩
                refine ⟨h1, ?_⟩
                by_cases heq : (cUnpair n).1 = L
                · exact absurd (by rw [← heq]; exact h1.symm) hL
                · omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hL), R.mul_zero, R.add_zero]
            by_cases hc : n = pos (cUnpair n).1 ∧ (cUnpair n).1 < L
            · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hc) h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hc)]
      rw [hsum m]
      have hlt : (cUnpair n).1 < m := by omega
      by_cases hn : n = pos (cUnpair n).1
      · have hboth : n = pos (cUnpair n).1 ∧ (cUnpair n).1 < m := ⟨hn, hlt⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hboth h), ite_eq_left_iff.mpr (fun h => absurd hn h),
            R.sub_self, R.abs_zero]; exact hδ
      · have hnot : ¬(n = pos (cUnpair n).1 ∧ (cUnpair n).1 < m) := fun h => hn h.1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), ite_eq_right_iff.mpr (fun h => absurd h hn),
            R.sub_self, R.abs_zero]; exact hδ
    -- Now prove X.HasSum (fun n => eStar(e_n) • z n) x!
    refine ⟨eStar, heStar_norm, fun δ hδ => ?_⟩
    -- Define the telescoping terms t_k = eStar (e_{pos k}) • z (pos k)
    let t : Nat → X.carrier := fun k =>
      match k with
      | 0 => Fk 0 (idx 0)
      | j + 1 => X.sub (Fk (j + 1) (idx (j + 1))) (Fk j (idx j))
    have ht_eq : ∀ k, X.smul (eStar.toFun (c0_space.e (pos k))) (z (pos k)) = t k := by
      intro k; rw [heStar_e (pos k), hpos_fst k]; simp only [↓reduceIte]
      cases k with
      | zero =>
        rw [hz_pos0, ← X.mul_smul]
        have h1 : (1 / pow2R 1) * 2 = 1 := by
          unfold pow2R; change (1 * R.inv (2 * 1)) * 2 = 1
          rw [R.one_mul, R.mul_one, R.inv_mul_cancel (R.ne_of_gt R.two_pos)]
        rw [h1, X.one_smul]
      | succ j =>
        rw [hz_pos_succ j, ← X.mul_smul, R.div_mul_cancel (R.ne_of_gt (pow2R_pos (j + 2))), X.one_smul]
    have ht_tele : ∀ M, X.finSum t (M + 1) = Fk M (idx M) := by
      intro M; induction M with
      | zero => rw [X.finSum_succ, X.finSum_zero, X.zero_add]
      | succ M ihM =>
        rw [X.finSum_succ, ihM]; dsimp [t]; unfold BanachSpace.sub
        rw [X.add_comm (Fk M (idx M)), X.add_assoc, X.neg_add_cancel, X.add_zero]
    -- Pick M0 such that R_b / pow4(M0+1) < δ/2 AND 4 * R_b / pow2R M0 < δ/2
    obtain ⟨M0, hM0⟩ := R.exists_ofNat_gt (4 * R_b / (δ / 2))
    have h4Rb_lt : 4 * R_b / pow2R M0 < δ / 2 := by
      have hlt1 : 4 * R_b / (δ / 2) < pow2R M0 := R.lt_of_lt_of_le hM0 (pow2R_ge_ofNat M0)
      have hm1 := R.mul_pos (R.sub_pos.mpr hlt1) (R.half_pos hδ)
      rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.div_mul_cancel (R.ne_of_gt (R.half_pos hδ)), ← R.sub_eq_add_neg] at hm1
      have hm2 := R.mul_pos hm1 (R.inv_pos (pow2R_pos M0))
      rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.mul_comm (pow2R M0) (δ / 2),
          R.mul_assoc (δ / 2), R.mul_inv_cancel (R.ne_of_gt (pow2R_pos M0)), R.mul_one, ← R.sub_eq_add_neg] at hm2
      exact R.sub_pos.mp hm2
    -- Pick N0 > pos k for all k ≤ M0
    have hpos_bdd : ∀ L, ∃ N0, ∀ k, k < L → pos k < N0 := by
      intro L; induction L with
      | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ L ih =>
        obtain ⟨N1, hN1⟩ := ih
        refine ⟨Nat.max N1 (pos L + 1), fun k hk => ?_⟩
        by_cases hkL : k = L
        · subst hkL; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
        · exact Nat.lt_of_lt_of_le (hN1 k (by omega)) (Nat.le_max_left _ _)
    obtain ⟨N0, hN0⟩ := hpos_bdd (M0 + 1)
    refine ⟨N0, fun N hN => ?_⟩
    -- Reindex ∑_{n<N} eStar(e_n) • z n = ∑_{k<N+1} (if pos k < N then t k else 0)
    have hge_pos : ∀ k, k ≤ pos k := by
      intro k; cases k with
      | zero => exact Nat.zero_le _
      | succ j =>
        let r := cPair (idx (j + 1)) (idx j)
        change j + 1 ≤ cPair (j + 1) r
        unfold cPair
        have h1 : (j + 1) * 2 ≤ (j + 1 + r) * (j + 1 + r + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 := Nat.div_le_div_right (c := 2) h1
        have h3 : (j + 1) * 2 / 2 = j + 1 := Nat.mul_div_cancel (j + 1) (by omega)
        omega
    have hreidx : ∀ n, X.finSum (fun i => X.smul (eStar.toFun (c0_space.e i)) (z i)) n =
        X.finSum (fun k => if pos k < n then t k else X.zero) (n + 1) := by
      intro n; induction n with
      | zero =>
        rw [X.finSum_zero, X.finSum_succ, X.finSum_zero]
        simp only [Nat.not_lt_zero, ↓reduceIte, X.zero_add]
      | succ n ih =>
        rw [X.finSum_succ, ih]
        have hlast : X.finSum (fun k => if pos k < n + 1 then t k else X.zero) (n + 2) =
            X.finSum (fun k => if pos k < n + 1 then t k else X.zero) (n + 1) := by
          rw [X.finSum_succ]
          have hnot : ¬(pos (n + 1) < n + 1) := by have := hge_pos (n + 1); omega
          simp only [hnot, ↓reduceIte, X.add_zero]
        rw [hlast]
        by_cases hnp : n = pos (cUnpair n).1
        · let k0 := (cUnpair n).1
          have hk0_pos : pos k0 = n := hnp.symm
          have hterm : X.smul (eStar.toFun (c0_space.e n)) (z n) = t k0 := by
            rw [← hk0_pos]; exact ht_eq k0
          rw [hterm]
          have hk0_lt : k0 < n + 1 := by have := hge_pos k0; omega
          have hadd : ∀ L,
              X.add (X.finSum (fun k => if pos k < n then t k else X.zero) L)
                (if k0 < L then t k0 else X.zero) =
              X.finSum (fun k => if pos k < n + 1 then t k else X.zero) L := by
            intro L; induction L with
            | zero => rw [X.finSum_zero, X.finSum_zero]; simp only [Nat.not_lt_zero, ↓reduceIte, X.add_zero]
            | succ L ihL =>
              rw [X.finSum_succ, X.finSum_succ]
              by_cases hLk : L = k0
              · rw [hLk] at ihL ⊢
                have h1 : ¬(pos k0 < n) := by omega
                have h2 : pos k0 < n + 1 := by omega
                have h3 : ¬(k0 < k0) := Nat.lt_irrefl k0
                have h4 : k0 < k0 + 1 := Nat.lt_succ_self k0
                simp only [h1, h2, h3, h4, ↓reduceIte, X.add_zero] at ihL ⊢
                rw [ihL]
              · have hneq : pos L ≠ n := fun heq => hLk (hpos_inj L k0 (heq.trans hk0_pos.symm))
                have heq1 : (pos L < n) ↔ (pos L < n + 1) := by omega
                have heq2 : (k0 < L) ↔ (k0 < L + 1) := by omega
                rw [X.add_assoc, X.add_comm (if pos L < n then t L else X.zero), ← X.add_assoc,
                    show (if k0 < L + 1 then t k0 else X.zero) = (if k0 < L then t k0 else X.zero) by simp only [heq2],
                    ihL,
                    show (if pos L < n then t L else X.zero) = (if pos L < n + 1 then t L else X.zero) by simp only [heq1]]
          have h1 := hadd (n + 1); simp only [hk0_lt, ↓reduceIte] at h1; exact h1
        · rw [heStar_e n, ite_eq_right_iff.mpr (fun h => absurd h hnp), X.zero_smul, X.add_zero]
          congr 1; funext k
          have hneq : pos k ≠ n := by
            intro heq; apply hnp
            have hf := congrArg (fun m => (cUnpair m).1) heq
            rw [hpos_fst k] at hf; rw [← hf]; exact heq.symm
          have heq : (pos k < n) ↔ (pos k < n + 1) := by omega
          simp only [heq]
    rw [hreidx N]
    let S_N := X.finSum (fun k => if pos k < N then t k else X.zero) (N + 1)
    let S_M := X.finSum t (M0 + 1)
    have htri := X.norm_sub_le S_N S_M x
    have hM0N : M0 + 1 ≤ N + 1 := by
      have h1 := hN0 M0 (Nat.lt_succ_self M0); have h2 := hge_pos M0; omega
    have hSM_eq : S_M = X.finSum (fun k => if k < M0 + 1 then t k else X.zero) (N + 1) := by
      have haux : ∀ m, M0 + 1 ≤ m → X.finSum (fun k => if k < M0 + 1 then t k else X.zero) m = S_M := by
        intro m hm; induction hm with
        | refl =>
          have haux2 : ∀ r, r ≤ M0 + 1 → X.finSum (fun k => if k < M0 + 1 then t k else X.zero) r = X.finSum t r := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr =>
              intro hr; rw [X.finSum_succ, X.finSum_succ, ihr (by omega)]
              have hlt : r < M0 + 1 := by omega
              simp only [hlt, ↓reduceIte]
          exact haux2 (M0 + 1) (Nat.le_refl _)
        | @step m' hm' ih =>
          rw [X.finSum_succ, ih]; have hle' : M0 + 1 ≤ m' := hm'
          have hnot : ¬(m' < M0 + 1) := by omega
          simp only [hnot, ↓reduceIte, X.add_zero]
      exact (haux (N + 1) hM0N).symm
    have hdiff : X.sub S_N S_M =
        X.finSum (fun k => if ¬(k < M0 + 1) ∧ pos k < N then t k else X.zero) (N + 1) := by
      dsimp only [S_N]; rw [hSM_eq]
      have haux : ∀ m,
          X.sub (X.finSum (fun k => if pos k < N then t k else X.zero) m)
                (X.finSum (fun k => if k < M0 + 1 then t k else X.zero) m) =
          X.finSum (fun k => if ¬(k < M0 + 1) ∧ pos k < N then t k else X.zero) m := by
        intro m; induction m with
        | zero => rw [X.finSum_zero, X.finSum_zero, X.finSum_zero]; unfold BanachSpace.sub; rw [X.add_neg_cancel]
        | succ m ih =>
          rw [X.finSum_succ, X.finSum_succ, X.finSum_succ]
          have hstep : ∀ u1 u2 v1 v2 : X.carrier,
              X.sub (X.add u1 v1) (X.add u2 v2) = X.add (X.sub u1 u2) (X.sub v1 v2) := by
            intro u1 u2 v1 v2; unfold BanachSpace.sub
            rw [X.neg_eq_neg_one_smul (X.add u2 v2), X.smul_add,
                ← X.neg_eq_neg_one_smul u2, ← X.neg_eq_neg_one_smul v2,
                X.add_assoc, ← X.add_assoc v1, X.add_comm v1, X.add_assoc (X.neg u2), ← X.add_assoc]
          rw [hstep, ih]; congr 1
          by_cases hmM : m < M0 + 1
          · have hmN : pos m < N := Nat.lt_of_lt_of_le (hN0 m hmM) hN
            have hnot : ¬(¬(m < M0 + 1) ∧ pos m < N) := fun h => h.1 hmM
            rw [ite_eq_left_iff.mpr (fun h => absurd hmN h),
                ite_eq_left_iff.mpr (fun h => absurd hmM h),
                ite_eq_right_iff.mpr (fun h => absurd h hnot)]
            unfold BanachSpace.sub; rw [X.add_neg_cancel]
          · by_cases hmN : pos m < N
            · have hboth : ¬(m < M0 + 1) ∧ pos m < N := ⟨hmM, hmN⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hmN h),
                  ite_eq_right_iff.mpr (fun h => absurd h hmM),
                  ite_eq_left_iff.mpr (fun h => absurd hboth h)]
              unfold BanachSpace.sub; rw [X.neg_eq_neg_one_smul, X.smul_zero, X.add_zero]
            · have hnot : ¬(¬(m < M0 + 1) ∧ pos m < N) := fun h => hmN h.2
              rw [ite_eq_right_iff.mpr (fun h => absurd h hmN),
                  ite_eq_right_iff.mpr (fun h => absurd h hmM),
                  ite_eq_right_iff.mpr (fun h => absurd h hnot)]
              unfold BanachSpace.sub; rw [X.add_neg_cancel]
      exact haux (N + 1)
    -- Bound ‖S_N - S_M‖ ≤ 4 * R_b / pow2R M0 < δ / 2
    have hdiff_le : X.norm (X.sub S_N S_M) < δ / 2 := by
      rw [hdiff]
      have h1 := X.norm_finSum_le (fun k => if ¬(k < M0 + 1) ∧ pos k < N then t k else X.zero) (N + 1)
      -- For k ≥ M0 + 1: ‖t k‖ ≤ (1 / pow2R (k+1)) * (4 * R_b / pow2R (k-1)) ≤ (1 / pow2R (k+1)) * (4 * R_b / pow2R M0)
      --Wait: even simpler! ‖t k‖ = ‖eStar(e_{pos k}) • z (pos k)‖ = (1 / pow2R (k+1)) * ‖z (pos k)‖ ≤ (1 / pow2R (k+1)) * (4 * R_b / pow2R M0)!
      have h2 : R.finSum (fun k => X.norm (if ¬(k < M0 + 1) ∧ pos k < N then t k else X.zero)) (N + 1) ≤
          R.finSum (fun k => (1 / pow2R (k + 1)) * (4 * R_b / pow2R M0)) (N + 1) := by
        apply R.finSum_le_finSum; intro k
        split
        · rename_i hcond
          rw [← ht_eq k, heStar_e (pos k), hpos_fst k]
          simp only [↓reduceIte, X.norm_smul, R.abs_of_nonneg (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1]
          apply R.mul_le_mul_of_nonneg_left _ (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1
          have hk_ge : M0 + 1 ≤ k := Nat.le_of_not_lt hcond.1
          let j := k - 1
          have hj_eq : (cUnpair (pos k)).1 = j + 1 := by rw [hpos_fst k]; omega
          have hj_ge : M0 ≤ j := by omega
          have hz1 := hz_norm_succ (pos k) j hj_eq
          have h4Rb_nn : 0 ≤ 4 * R_b := R.mul_nonneg (by change R.ofRat 0 ≤ R.ofRat 4; rw [R.ofRat_le]; decide) hRb_pos.1
          have hinv : R.inv (pow2R j) ≤ R.inv (pow2R M0) := by
            have hpj := pow2R_pos j; have hpM := pow2R_pos M0
            have h3 := R.mul_le_mul_of_nonneg_left (pow2R_mono hj_ge) (R.inv_pos hpM).1
            rw [R.inv_mul_cancel (R.ne_of_gt hpM)] at h3
            have h4 := R.mul_le_mul_of_nonneg_right h3 (R.inv_pos hpj).1
            rw [R.one_mul, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hpj), R.mul_one] at h4
            exact h4
          exact R.le_trans hz1 (R.mul_le_mul_of_nonneg_left hinv h4Rb_nn)
        · rw [X.norm_zero]
          exact R.mul_nonneg (R.div_pos R.zero_lt_one (pow2R_pos (k + 1))).1
            (R.div_pos (R.mul_pos (by change R.ofRat 0 < R.ofRat 4; rw [R.ofRat_lt]; decide) hRb_pos) (pow2R_pos M0)).1
      have h3 : ∀ L, R.finSum (fun k => (1 / pow2R (k + 1)) * (4 * R_b / pow2R M0)) L =
          R.finSum (fun k => 1 / pow2R (k + 1)) L * (4 * R_b / pow2R M0) := by
        intro L; induction L with
        | zero => rw [R.finSum_zero, R.finSum_zero, R.zero_mul]
        | succ L ihL => rw [R.finSum_succ, R.finSum_succ, ihL, R.right_distrib]
      have h4 : R.finSum (fun k => 1 / pow2R (k + 1)) (N + 1) ≤ 1 := by
        rw [finSum_inv_pow2 (N + 1)]
        have := R.add_le_add_left (R.neg_le_neg (R.div_pos R.zero_lt_one (pow2R_pos (N + 1))).1) 1
        rw [R.neg_zero, R.add_zero, ← R.sub_eq_add_neg] at this; exact this
      have h5 := R.mul_le_mul_of_nonneg_right h4
        (R.div_pos (R.mul_pos (by change R.ofRat 0 < R.ofRat 4; rw [R.ofRat_lt]; decide) hRb_pos) (pow2R_pos M0)).1
      rw [R.one_mul] at h5
      exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans h2 ((h3 (N + 1)) ▸ h5))) h4Rb_lt
    -- Bound ‖S_M - x‖ = ‖Fk M0 (idx M0) - x‖ ≤ R_b / pow4(M0+1) ≤ 4 * R_b / pow2R M0 < δ / 2
    have hSM_x : X.norm (X.sub S_M x) < δ / 2 := by
      dsimp only [S_M]; rw [ht_tele M0, X.norm_sub_comm]
      have h1 := hidx_dist M0
      have h2 : R_b / (pow2R (M0 + 1) * pow2R (M0 + 1)) ≤ 4 * R_b / pow2R M0 := by
        have h14 : R_b ≤ 4 * R_b := by
          have h14' : (1 : R) ≤ 4 := by change R.ofRat 1 ≤ R.ofRat 4; rw [R.ofRat_le]; decide
          have := R.mul_le_mul_of_nonneg_right h14' hRb_pos.1; rw [R.one_mul] at this; exact this
        have hpow_ge : pow2R M0 ≤ pow2R (M0 + 1) * pow2R (M0 + 1) := by
          have h1le : (1 : R) ≤ pow2R (M0 + 1) := by
            have := pow2R_mono (Nat.zero_le (M0 + 1)); exact this
          have h2le := pow2R_mono (Nat.le_succ M0)
          have h3 := R.mul_le_mul_of_nonneg_left h1le (pow2R_pos (M0 + 1)).1; rw [R.mul_one] at h3
          exact R.le_trans h2le h3
        have hp1 := pow2R_pos M0
        have hp2 := R.mul_pos (pow2R_pos (M0 + 1)) (pow2R_pos (M0 + 1))
        have hinv : R.inv (pow2R (M0 + 1) * pow2R (M0 + 1)) ≤ R.inv (pow2R M0) := by
          have h3 := R.mul_le_mul_of_nonneg_left hpow_ge (R.inv_pos hp1).1
          rw [R.inv_mul_cancel (R.ne_of_gt hp1)] at h3
          have h4 := R.mul_le_mul_of_nonneg_right h3 (R.inv_pos hp2).1
          rw [R.one_mul, R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hp2), R.mul_one] at h4
          exact h4
        exact R.le_trans (R.mul_le_mul_of_nonneg_right h14 (R.inv_pos hp2).1)
          (R.mul_le_mul_of_nonneg_left hinv (R.mul_nonneg (by change R.ofRat 0 ≤ R.ofRat 4; rw [R.ofRat_le]; decide) hRb_pos.1))
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) h4Rb_lt
    have hsum := R.add_lt_add hdiff_le hSM_x
    rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt htri hsum
  · -- K is empty
    refine ⟨fun _ => X.zero, ?_, fun y hy => absurd ⟨y, hy⟩ hne⟩
    rw [c0_isESeq_iff_tendsto_zero]
    intro δ hδ; refine ⟨0, fun _ _ => ?_⟩
    dsimp only; rw [X.norm_zero, R.sub_zero, R.abs_zero]; exact hδ

-- Helper: Nat power for base-B digit encoding
def natPow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * natPow b n

theorem natPow_pos {b : Nat} (hb : 0 < b) (n : Nat) : 0 < natPow b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos hb ih

-- Base-b encoding of a function d : Nat → Nat with ∀ k < N, d k < b
def baseEncode (b : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => baseEncode b d N + d N * natPow b N

theorem baseEncode_lt (b : Nat) (d : Nat → Nat) (N : Nat) (hd : ∀ k, k < N → d k < b) :
    baseEncode b d N < natPow b N := by
  induction N with
  | zero => exact Nat.zero_lt_one
  | succ N ih =>
    change baseEncode b d N + d N * natPow b N < b * natPow b N
    have h1 := ih (fun k hk => hd k (Nat.lt_succ_of_lt hk))
    have h2 : d N + 1 ≤ b := hd N (Nat.lt_succ_self N)
    have h3 : (d N + 1) * natPow b N ≤ b * natPow b N := Nat.mul_le_mul_right _ h2
    have h4 : (d N + 1) * natPow b N = natPow b N + d N * natPow b N := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem baseEncode_digit (b : Nat) (hb : 0 < b) (d : Nat → Nat) (N : Nat)
    (hd : ∀ k, k < N → d k < b) (k : Nat) (hk : k < N) :
    (baseEncode b d N / natPow b k) % b = d k := by
  -- Split baseEncode b d N = baseEncode b d k + d k * natPow b k + Q * (b * natPow b k)
  have hdiv : ∀ r, ∃ R : Nat, natPow b (k + 1 + r) = R * (b * natPow b k) := by
    intro r; induction r with
    | zero => exact ⟨1, by rw [Nat.add_zero]; change b * natPow b k = 1 * (b * natPow b k); rw [Nat.one_mul]⟩
    | succ r ihr =>
      obtain ⟨R, hR⟩ := ihr
      exact ⟨b * R, by rw [Nat.add_succ]; change b * natPow b (k + 1 + r) = (b * R) * (b * natPow b k); rw [hR, Nat.mul_assoc]⟩
  have hsplit : ∀ M, k + 1 ≤ M → ∃ Q : Nat,
      baseEncode b d M = baseEncode b d k + d k * natPow b k + Q * (b * natPow b k) := by
    intro M hM; induction hM with
    | refl => exact ⟨0, by change baseEncode b d k + d k * natPow b k = baseEncode b d k + d k * natPow b k + 0 * (b * natPow b k); omega⟩
    | @step m hm ih =>
      obtain ⟨Q, hQ⟩ := ih
      have hle : k + 1 ≤ m := hm
      obtain ⟨R, hR⟩ := hdiv (m - (k + 1))
      rw [Nat.add_sub_of_le hle] at hR
      refine ⟨Q + d m * R, ?_⟩
      change baseEncode b d m + d m * natPow b m = _
      rw [hQ, hR, Nat.add_mul, Nat.mul_assoc (d m) R, Nat.add_assoc]
  obtain ⟨Q, hQ⟩ := hsplit N (by omega)
  have hlt_low : baseEncode b d k < natPow b k := baseEncode_lt b d k (fun j hj => hd j (by omega))
  have hpk_pos : 0 < natPow b k := natPow_pos hb k
  have hval : baseEncode b d N = baseEncode b d k + (d k + Q * b) * natPow b k := by
    rw [hQ, Nat.add_mul, Nat.add_assoc]; congr 1; congr 1
    rw [Nat.mul_comm Q b, Nat.mul_assoc, Nat.mul_left_comm]
  rw [hval, Nat.add_mul_div_right _ _ hpk_pos, Nat.div_eq_of_lt hlt_low, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd k hk)]

-- Lemma 5.4: Every q-compact set (for 1 < q) is totally bounded!
theorem totallyBounded_of_qCompact (q : R) (hq : 1 < q) (X : BanachSpace) (K : X.carrier → Prop)
    (hK : Is_qCompact q X K) : TotallyBounded X K := by
  obtain ⟨x, ⟨B, hB⟩, hx_co⟩ := hK
  have hq0 : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqm1 : 0 < q - 1 := R.sub_pos.mpr hq
  let qstar := q / (q - 1)
  have hqs0 : 0 < qstar := R.div_pos hq0 hqm1
  have h1q_pos : 0 < 1 / q := R.div_pos R.zero_lt_one hq0
  have h1qs_pos : 0 < 1 / qstar := R.div_pos R.zero_lt_one hqs0
  -- Partial sums S n = ∑_{k<n} ‖x k‖^q converge to L = sSup { S n }
  let S : Nat → R := fun n => R.finSum (fun k => R.rpow (X.norm (x k)) q) n
  have hS_mono : ∀ n, S n ≤ S (n + 1) := by
    intro n; dsimp [S]; rw [R.finSum_succ]
    have := R.add_le_add_left (R.rpow_nonneg (X.norm (x n)) q) (R.finSum (fun k => R.rpow (X.norm (x k)) q) n)
    rw [R.add_zero] at this; exact this
  let L := R.sSup (fun y => ∃ n, S n = y)
  have hL : R.Tendsto S L := R.tendsto_of_monotone_bounded hS_mono ⟨B, hB⟩
  have hS_le_L : ∀ n, S n ≤ L := by
    intro n; exact R.le_sSup ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩ ⟨n, rfl⟩
  intro δ hδ
  -- Pick N such that L - S N < (δ / 2)^q
  have hδ2q : 0 < R.rpow (δ / 2) q := R.rpow_pos (R.half_pos hδ) q
  obtain ⟨N, hN_lim⟩ := hL (R.rpow (δ / 2) q) hδ2q
  have htail_q : ∀ M, N ≤ M → R.finSum (fun k => R.rpow (X.norm (x (N + k))) q) (M - N) ≤ R.rpow (δ / 2) q := by
    intro M hNM
    have hshift : ∀ r, S (N + r) = S N + R.finSum (fun k => R.rpow (X.norm (x (N + k))) q) r := by
      intro r; induction r with
      | zero => rw [Nat.add_zero, R.finSum_zero, R.add_zero]
      | succ r ihr => dsimp [S] at ihr ⊢; rw [Nat.add_succ, R.finSum_succ, R.finSum_succ, ihr, R.add_assoc]
    have hSNM := hshift (M - N)
    rw [Nat.add_sub_of_le hNM] at hSNM
    have hdiff : R.finSum (fun k => R.rpow (X.norm (x (N + k))) q) (M - N) = S M - S N := by
      rw [hSNM, R.sub_eq_add_neg, R.add_comm (S N), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hdiff]
    have h1 := hN_lim N (Nat.le_refl N)
    rw [R.abs_sub_comm, R.abs_of_nonneg (R.sub_nonneg.mpr (hS_le_L N))] at h1
    have h2 : S M - S N ≤ L - S N := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg]; exact R.add_le_add_right (hS_le_L M) (-S N)
    exact R.le_trans h2 h1.1
  -- Pick M ≥ 1 such that (∑_{n<N} ‖x n‖ + 1) / M ≤ δ / 2
  let C_N : R := R.finSum (fun n => X.norm (x n)) N + 1
  have hCN_pos : 0 < C_N :=
    R.lt_of_le_of_lt (R.finSum_nonneg (fun n => X.norm_nonneg (x n)) N)
      (by have := R.add_lt_add_left R.zero_lt_one (R.finSum (fun n => X.norm (x n)) N); rw [R.add_zero] at this; exact this)
  obtain ⟨M0, hM0⟩ := R.exists_ofNat_gt (C_N / (δ / 2))
  let M := M0 + 1
  have hofNat_succ : ∀ k : Nat, R.ofNat (k + 1) = R.ofNat k + 1 := by
    intro k; change R.ofRat (Nat.cast (k + 1)) = R.ofRat (Nat.cast k) + R.ofRat 1
    rw [← R.ofRat_add]; congr 1
    change (((k + 1 : Nat) : Int) : Rat) = ((k : Int) : Rat) + 1; grind
  have hofNat_nn : ∀ k : Nat, (0 : R) ≤ R.ofNat k := by
    intro k; induction k with
    | zero => exact R.le_refl 0
    | succ k ih => rw [hofNat_succ]; exact R.le_trans ih (by have := R.add_le_add_left R.zero_lt_one.1 (R.ofNat k); rw [R.add_zero] at this; exact this)
  have hM_pos : (0 : R) < R.ofNat M := by
    dsimp [M]; rw [hofNat_succ]
    exact R.lt_of_le_of_lt (hofNat_nn M0) (by have := R.add_lt_add_left R.zero_lt_one (R.ofNat M0); rw [R.add_zero] at this; exact this)
  have hCN_M : C_N / R.ofNat M ≤ δ / 2 := by
    have hlt1 : C_N / (δ / 2) < R.ofNat M := by
      dsimp [M]; rw [hofNat_succ]
      exact R.lt_of_lt_of_le hM0 (by have := R.add_le_add_left R.zero_lt_one.1 (R.ofNat M0); rw [R.add_zero] at this; exact this)
    have hm1 := R.mul_pos (R.sub_pos.mpr hlt1) (R.half_pos hδ)
    rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.div_mul_cancel (R.ne_of_gt (R.half_pos hδ)), ← R.sub_eq_add_neg] at hm1
    have hm2 := R.mul_pos hm1 (R.inv_pos hM_pos)
    rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.mul_comm (R.ofNat M) (δ / 2),
        R.mul_assoc (δ / 2), R.mul_inv_cancel (R.ne_of_gt hM_pos), R.mul_one, ← R.sub_eq_add_neg] at hm2
    exact (R.sub_pos.mp hm2).1
  -- Build the finite grid of size (2*M + 1)^N
  let b := 2 * M + 1
  have hb_pos : 0 < b := by omega
  let gridVal : Nat → R := fun d => (R.ofNat d - R.ofNat M) / R.ofNat M
  let pts : Nat → X.carrier := fun i =>
    X.finSum (fun n => X.smul (gridVal ((i / natPow b n) % b)) (x n)) N
  refine ⟨natPow b N, pts, fun y hy => ?_⟩
  obtain ⟨α, hα_norm, hα_sum⟩ := hx_co y hy
  -- Step 1: Bound the tail ‖y - ∑_{n<N} α_n x_n‖ ≤ δ / 2 via Hölder's inequality!
  have htail_y : X.norm (X.sub y (X.finSum (fun n => X.smul (α n) (x n)) N)) ≤ δ / 2 := by
    apply R.le_of_forall_pos_le_add; intro γ hγ
    obtain ⟨M1, hM1⟩ := hα_sum γ hγ
    let M2 := Nat.max N M1
    have htri := X.norm_sub_le y (X.finSum (fun n => X.smul (α n) (x n)) M2)
      (X.finSum (fun n => X.smul (α n) (x n)) N)
    rw [X.norm_sub_comm y (X.finSum (fun n => X.smul (α n) (x n)) M2)] at htri
    have h1 := hM1 M2 (Nat.le_max_right N M1)
    have hdiff_split : X.sub (X.finSum (fun n => X.smul (α n) (x n)) M2)
        (X.finSum (fun n => X.smul (α n) (x n)) N) =
        X.finSum (fun k => X.smul (α (N + k)) (x (N + k))) (M2 - N) := by
      have hshift : ∀ r, X.finSum (fun n => X.smul (α n) (x n)) (N + r) =
          X.add (X.finSum (fun n => X.smul (α n) (x n)) N)
            (X.finSum (fun k => X.smul (α (N + k)) (x (N + k))) r) := by
        intro r; induction r with
        | zero => rw [Nat.add_zero, X.finSum_zero, X.add_zero]
        | succ r ihr => rw [Nat.add_succ, X.finSum_succ, X.finSum_succ, ihr, X.add_assoc]
      have hM2N : N ≤ M2 := Nat.le_max_left N M1
      have hs := hshift (M2 - N); rw [Nat.add_sub_of_le hM2N] at hs
      rw [hs]; unfold BanachSpace.sub
      rw [X.add_comm (X.finSum (fun n => X.smul (α n) (x n)) N), X.add_assoc, X.add_neg_cancel, X.add_zero]
    have htail_fin : X.norm (X.finSum (fun k => X.smul (α (N + k)) (x (N + k))) (M2 - N)) ≤ δ / 2 := by
      have ha := X.norm_finSum_le (fun k => X.smul (α (N + k)) (x (N + k))) (M2 - N)
      have hb : R.finSum (fun k => X.norm (X.smul (α (N + k)) (x (N + k)))) (M2 - N) =
          R.finSum (fun k => X.norm (x (N + k)) * R.abs (α (N + k))) (M2 - N) := by
        congr 1; funext k; rw [X.norm_smul, R.mul_comm]
      rw [hb] at ha
      have hhold := R.holder_ineq hq (fun k => X.norm_nonneg (x (N + k)))
        (fun k => R.abs_nonneg (α (N + k))) (M2 - N)
      -- Bound first factor ≤ δ / 2
      have hf1 : R.rpow (R.finSum (fun k => R.rpow (X.norm (x (N + k))) q) (M2 - N)) (1 / q) ≤ δ / 2 := by
        have hle := htail_q M2 (Nat.le_max_left N M1)
        have hmono := R.rpow_mono_left (R.finSum_nonneg (fun k => R.rpow_nonneg _ _) (M2 - N)) hle h1q_pos.1
        rw [R.rpow_rpow (R.half_pos hδ).1] at hmono
        have hqq : q * (1 / q) = 1 := by
          change q * (1 * R.inv q) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hq0)]
        rw [hqq, R.rpow_one_right (R.half_pos hδ).1] at hmono
        exact hmono
      -- Bound second factor ≤ 1
      have hf2 : R.rpow (R.finSum (fun k => R.rpow (R.abs (α (N + k))) qstar) (M2 - N)) (1 / qstar) ≤ 1 := by
        have hsum_le1 : R.finSum (fun k => R.rpow (R.abs (α (N + k))) qstar) (M2 - N) ≤ 1 := by
          have hshift : ∀ r, R.finSum (fun n => R.rpow (R.abs (α n)) qstar) (N + r) =
              R.finSum (fun n => R.rpow (R.abs (α n)) qstar) N +
              R.finSum (fun k => R.rpow (R.abs (α (N + k))) qstar) r := by
            intro r; induction r with
            | zero => rw [Nat.add_zero, R.finSum_zero, R.add_zero]
            | succ r ihr => rw [Nat.add_succ, R.finSum_succ, R.finSum_succ, ihr, R.add_assoc]
          have hM2N : N ≤ M2 := Nat.le_max_left N M1
          have hs := hshift (M2 - N); rw [Nat.add_sub_of_le hM2N] at hs
          have hnn := R.finSum_nonneg (fun n => R.rpow_nonneg (R.abs (α n)) qstar) N
          have hle := R.add_le_add_right hnn (R.finSum (fun k => R.rpow (R.abs (α (N + k))) qstar) (M2 - N))
          rw [R.zero_add, ← hs] at hle
          exact R.le_trans hle (hα_norm M2)
        have hmono := R.rpow_mono_left (R.finSum_nonneg (fun k => R.rpow_nonneg _ _) (M2 - N)) hsum_le1 h1qs_pos.1
        rw [R.rpow_one_left] at hmono; exact hmono
      have hprod := R.le_trans (R.mul_le_mul_of_nonneg_left hf2 (R.rpow_nonneg _ _))
        (by rw [R.mul_one]; exact hf1)
      exact R.le_trans ha (R.le_trans hhold hprod)
    rw [hdiff_split] at htri
    rw [R.add_comm (δ / 2) γ]
    exact R.le_trans htri (R.add_le_add h1.1 htail_fin)
  -- Step 2: For each n < N, |α n| ≤ 1, so pick digit d n < b with |α n - gridVal (d n)| ≤ 1 / M
  have hα_le1 : ∀ n, R.abs (α n) ≤ 1 := by
    intro n
    have h1 : R.rpow (R.abs (α n)) qstar ≤ 1 := by
      have h2 := hα_norm (n + 1); rw [R.finSum_succ] at h2
      have hnn := R.finSum_nonneg (fun k => R.rpow_nonneg (R.abs (α k)) qstar) n
      have h3 := R.add_le_add_right hnn (R.rpow (R.abs (α n)) qstar)
      rw [R.zero_add] at h3; exact R.le_trans h3 h2
    have hmono := R.rpow_mono_left (R.rpow_nonneg _ _) h1 h1qs_pos.1
    rw [R.rpow_rpow (R.abs_nonneg _), R.rpow_one_left] at hmono
    have hqq : qstar * (1 / qstar) = 1 := by
      change qstar * (1 * R.inv qstar) = 1; rw [R.one_mul, R.mul_inv_cancel (R.ne_of_gt hqs0)]
    rw [hqq, R.rpow_one_right (R.abs_nonneg _)] at hmono
    exact hmono
  -- For any t ∈ [-1, 1], ∃ d < 2*M + 1 with |t - gridVal d| ≤ 1 / R.ofNat M
  have hex_digit : ∀ t : R, R.abs t ≤ 1 → ∃ d : Nat, d < b ∧ R.abs (t - gridVal d) ≤ 1 / R.ofNat M := by
    intro t ht
    -- Show by induction on k ≤ 2*M that either ∃ d ≤ k with R.ofNat d ≤ (t + 1) * M ≤ R.ofNat (d + 1),
    -- or (t + 1) * M > R.ofNat k
    let u := (t + 1) * R.ofNat M
    have ht_lo : -1 ≤ t := (R.abs_le_iff.mp ht).1
    have ht_hi : t ≤ 1 := (R.abs_le_iff.mp ht).2
    have hu_nn : 0 ≤ u := by
      have h1 := R.add_le_add_right ht_lo 1; rw [R.neg_add_cancel] at h1
      exact R.mul_nonneg h1 hM_pos.1
    have hu_hi : u ≤ R.ofNat (2 * M) := by
      have h1 : t + 1 ≤ 2 := by
        have := R.add_le_add_right ht_hi 1
        have h2eq : (1 : R) + 1 = 2 := by change R.ofRat 1 + R.ofRat 1 = R.ofRat 2; rw [← R.ofRat_add]; congr 1; grind
        rw [h2eq] at this; exact this
      have h2 := R.mul_le_mul_of_nonneg_right h1 hM_pos.1
      have h2M : (2 : R) * R.ofNat M = R.ofNat (2 * M) := by
        change R.ofRat 2 * R.ofRat (Nat.cast M) = R.ofRat (Nat.cast (2 * M))
        rw [← R.ofRat_mul]; congr 1
        change (2 : Rat) * ((M : Int) : Rat) = (((2 * M : Nat) : Int) : Rat); grind
      rw [h2M] at h2; exact h2
    have hfind : ∀ k, (∃ d : Nat, d ≤ k ∧ R.abs (u - R.ofNat d) ≤ 1) ∨ R.ofNat k < u := by
      intro k; induction k with
      | zero =>
        by_cases h1 : u ≤ 1
        · left; refine ⟨0, Nat.le_refl 0, ?_⟩
          change R.abs (u - 0) ≤ 1; rw [R.sub_zero, R.abs_of_nonneg hu_nn]; exact h1
        · right; exact R.lt_trans R.zero_lt_one (R.not_le_iff_lt.mp h1)
      | succ k ih =>
        rcases ih with ⟨d, hdk, hd⟩ | hgt
        · left; exact ⟨d, Nat.le_succ_of_le hdk, hd⟩
        · by_cases h1 : u ≤ R.ofNat (k + 1)
          · left; refine ⟨k + 1, Nat.le_refl _, ?_⟩
            rw [R.abs_sub_comm, R.abs_of_nonneg (R.sub_nonneg.mpr h1), hofNat_succ]
            -- R.ofNat k + 1 - u ≤ 1  <==>  R.ofNat k ≤ u
            have hle := R.add_le_add_left (R.neg_le_neg hgt.1) (R.ofNat k + 1)
            rw [R.add_comm (R.ofNat k) 1, R.add_assoc 1 (R.ofNat k) (-R.ofNat k), R.add_neg_cancel, R.add_zero,
                R.add_comm 1 (R.ofNat k)] at hle
            rw [R.sub_eq_add_neg]; exact hle
          · right; exact R.not_le_iff_lt.mp h1
    rcases hfind (2 * M) with ⟨d, hd_le, hd_abs⟩ | hgt
    · refine ⟨d, by omega, ?_⟩
      have heq : t - gridVal d = (u - R.ofNat d) / R.ofNat M := by
        dsimp [gridVal, u]
        have hmul : (t - (R.ofNat d - R.ofNat M) / R.ofNat M) * R.ofNat M = (t + 1) * R.ofNat M - R.ofNat d := by
          rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.div_mul_cancel (R.ne_of_gt hM_pos),
              R.right_distrib, R.one_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
              R.add_comm (-(R.ofNat d)) (R.ofNat M), R.add_assoc]
        have h2 := congrArg (fun z => z * R.inv (R.ofNat M)) hmul
        rw [R.mul_assoc, R.mul_inv_cancel (R.ne_of_gt hM_pos), R.mul_one] at h2
        exact h2
      rw [heq]
      change R.abs ((u - R.ofNat d) * R.inv (R.ofNat M)) ≤ 1 * R.inv (R.ofNat M)
      rw [R.abs_mul, R.abs_of_nonneg (R.inv_pos hM_pos).1]
      exact R.mul_le_mul_of_nonneg_right hd_abs (R.inv_pos hM_pos).1
    · exact absurd hu_hi (R.lt_iff_le_not_le.mp hgt).2
  let d : Nat → Nat := fun n => Classical.choose (hex_digit (α n) (hα_le1 n))
  have hd_lt : ∀ n, d n < b := fun n => (Classical.choose_spec (hex_digit (α n) (hα_le1 n))).1
  have hd_dist : ∀ n, R.abs (α n - gridVal (d n)) ≤ 1 / R.ofNat M :=
    fun n => (Classical.choose_spec (hex_digit (α n) (hα_le1 n))).2
  let idx := baseEncode b d N
  refine ⟨idx, baseEncode_lt b d N (fun k _ => hd_lt k), ?_⟩
  -- Triangle inequality: ‖y - pts idx‖ ≤ ‖y - ∑_{n<N} α_n x_n‖ + ‖∑_{n<N} α_n x_n - pts idx‖ ≤ δ/2 + δ/2 = δ
  have htri := X.norm_sub_le y (X.finSum (fun n => X.smul (α n) (x n)) N) (pts idx)
  have hhead : X.norm (X.sub (X.finSum (fun n => X.smul (α n) (x n)) N) (pts idx)) ≤ δ / 2 := by
    have hpts_eq : pts idx = X.finSum (fun n => X.smul (gridVal (d n)) (x n)) N := by
      dsimp [pts]
      have haux : ∀ r, r ≤ N →
          X.finSum (fun n => X.smul (gridVal ((idx / natPow b n) % b)) (x n)) r =
          X.finSum (fun n => X.smul (gridVal (d n)) (x n)) r := by
        intro r; induction r with
        | zero => intro _; rw [X.finSum_zero, X.finSum_zero]
        | succ r ihr =>
          intro hr; rw [X.finSum_succ, X.finSum_succ, ihr (by omega)]
          rw [baseEncode_digit b hb_pos d N (fun k _ => hd_lt k) r (by omega)]
      exact haux N (Nat.le_refl N)
    rw [hpts_eq]
    have hsub_eq : ∀ r, X.sub (X.finSum (fun n => X.smul (α n) (x n)) r)
        (X.finSum (fun n => X.smul (gridVal (d n)) (x n)) r) =
        X.finSum (fun n => X.smul (α n - gridVal (d n)) (x n)) r := by
      intro r; induction r with
      | zero => rw [X.finSum_zero, X.finSum_zero, X.finSum_zero]; unfold BanachSpace.sub; rw [X.add_neg_cancel]
      | succ r ihr =>
        rw [X.finSum_succ, X.finSum_succ, X.finSum_succ]
        have hstep : ∀ u1 u2 v1 v2 : X.carrier,
            X.sub (X.add u1 v1) (X.add u2 v2) = X.add (X.sub u1 u2) (X.sub v1 v2) := by
          intro u1 u2 v1 v2; unfold BanachSpace.sub
          rw [X.neg_eq_neg_one_smul (X.add u2 v2), X.smul_add,
              ← X.neg_eq_neg_one_smul u2, ← X.neg_eq_neg_one_smul v2,
              X.add_assoc, ← X.add_assoc v1, X.add_comm v1, X.add_assoc (X.neg u2), ← X.add_assoc]
        rw [hstep, ihr]; congr 1
        unfold BanachSpace.sub; rw [R.sub_eq_add_neg, X.add_smul, X.neg_smul]
    rw [hsub_eq N]
    have h1 := X.norm_finSum_le (fun n => X.smul (α n - gridVal (d n)) (x n)) N
    have h2 : R.finSum (fun n => X.norm (X.smul (α n - gridVal (d n)) (x n))) N ≤
        R.finSum (fun n => (1 / R.ofNat M) * X.norm (x n)) N := by
      apply R.finSum_le_finSum; intro n
      rw [X.norm_smul]
      exact R.mul_le_mul_of_nonneg_right (hd_dist n) (X.norm_nonneg (x n))
    have h3 : ∀ r, R.finSum (fun n => (1 / R.ofNat M) * X.norm (x n)) r =
        (1 / R.ofNat M) * R.finSum (fun n => X.norm (x n)) r := by
      intro r; induction r with
      | zero => rw [R.finSum_zero, R.finSum_zero, R.mul_zero]
      | succ r ihr => rw [R.finSum_succ, R.finSum_succ, ihr, R.left_distrib]
    have h4 : (1 / R.ofNat M) * R.finSum (fun n => X.norm (x n)) N ≤ C_N / R.ofNat M := by
      have hle : R.finSum (fun n => X.norm (x n)) N ≤ C_N := by
        dsimp [C_N]; have := R.add_le_add_left R.zero_lt_one.1 (R.finSum (fun n => X.norm (x n)) N); rw [R.add_zero] at this; exact this
      have h5 := R.mul_le_mul_of_nonneg_left hle (R.div_pos R.zero_lt_one hM_pos).1
      have heq : (1 / R.ofNat M) * C_N = C_N / R.ofNat M := by
        change (1 * R.inv (R.ofNat M)) * C_N = C_N * R.inv (R.ofNat M)
        rw [R.one_mul, R.mul_comm]
      rw [heq] at h5; exact h5
    exact R.le_trans h1 (R.le_trans h2 ((h3 N) ▸ R.le_trans h4 hCN_M))
  have hsum := R.add_le_add htail_y hhead
  rw [R.half_add_half] at hsum
  exact R.le_trans htri hsum

-- Theorem 5.5: c_0-AP implies q-AP for all 1 < q < ∞
theorem has_qAP_of_hasEAP_c0 (q : R) (hq : 1 < q) (X : BanachSpace)
    (h : HasEAP c0_space X) : Has_qAP q hq X :=
  fun K hK ε hε =>
    h K (isECompact_c0_of_totallyBounded X K (totallyBounded_of_qCompact q hq X K hK)) ε hε

-- ============================================================================
-- MAIN THEOREMS: COMPLETE AFFIRMATIVE RESOLUTION OF PROBLEM 3 (KIM & ZHENG 2020)
-- ============================================================================

/--
**Problem 3 of Kim & Zheng (Mathematics 2020, 8(7), 1117, Section 3, p. 12):**
Let `1 < q < ∞` and let `X` be a Banach space.
If `X*` has the `(∑ ℓ_q)_{c_0}`-AP, then `X` has the `q`-AP.
-/
theorem problem3_resolution (q : R) (hq : 1 < q) (X : BanachSpace)
    (h : HasEAP (c0_sum_lq q hq) (Dual X)) : Has_qAP q hq X :=
  has_qAP_of_hasEAP_c0 q hq X
    (hasEAP_c0_of_dual X
      (hasEAP_c0_of_c0_sum_family (fun _ => lq_space q hq) (Dual X) h))

/--
**Stronger Generalization (Covering Both Infinite-Dimensional and Finite-Dimensional Summands):**
For ANY family `F : Nat → UncondBasisSpace` of Banach spaces with normalized 1-unconditional bases
(covering both `(∑ ℓ_q)_{c_0}` and `(∑ ℓ_q^k)_{c_0}`), if `X*` has the `(∑ F_k)_{c_0}`-AP,
then `X` has the `c_0`-AP (classical AP) AND the `q`-AP for every `1 < q < ∞`.
-/
theorem problem3_implies_c0AP (F : Nat → UncondBasisSpace) (X : BanachSpace)
    (h : HasEAP (c0_sum_family F) (Dual X)) : HasEAP c0_space X :=
  hasEAP_c0_of_dual X (hasEAP_c0_of_c0_sum_family F (Dual X) h)

theorem problem3_resolution_general (F : Nat → UncondBasisSpace) (q : R) (hq : 1 < q)
    (X : BanachSpace) (h : HasEAP (c0_sum_family F) (Dual X)) : Has_qAP q hq X :=
  has_qAP_of_hasEAP_c0 q hq X (problem3_implies_c0AP F X h)

end Form20725

#print axioms Form20725.problem3_resolution
#print axioms Form20725.problem3_implies_c0AP
#print axioms Form20725.problem3_resolution_general
