/-
  Djakov & Mityagin (2012), arXiv:1210.0835, Question 5 (Label q2):
  Complete resolution in standalone pure Lean 4 (v4.36.0, Init-only, zero imports).

  Main Result:
  For every m >= 3, Question 5 has a NEGATIVE answer:
  the inequality
      sum_{x in X_n^+(F_m)} |h(x)| <= C(V) * |sum_{x in X_n^+(F_m)} h(x)|
  FAILS for almost all z = (V(2), V(4), ..., V(2m)) in C^m.
  Specifically, the exceptional set W = {z in C^m : C(z) = infinity}
  contains the open, dense, full-measure set
      U_m = {z in C^m : z_m != 0, z_{m-1} != 0, z_{m-1}^m / z_m^{m-1} not in [0, infinity)},
  whose complement C^m \ U_m is contained in the real algebraic hypersurface
  Im(z_{m-1}^m * conj(z_m)^{m-1}) = 0 and has Lebesgue/Jordan outer measure zero.
-/

set_option linter.unusedVariables false

namespace DjakovMityaginQ5

/-! ## Section 1: Self-contained Real Numbers via Cauchy Sequences of Rat -/

def qabs (q : Rat) : Rat := if q < 0 then -q else q

theorem qabs_nonneg (q : Rat) : 0 ≤ qabs q := by unfold qabs; split <;> grind
theorem qabs_zero : qabs 0 = 0 := by decide
theorem qabs_neg (q : Rat) : qabs (-q) = qabs q := by unfold qabs; split <;> split <;> grind
theorem qabs_of_nonneg {q : Rat} (h : 0 ≤ q) : qabs q = q := by unfold qabs; split <;> grind
theorem qabs_of_neg {q : Rat} (h : q < 0) : qabs q = -q := by unfold qabs; split <;> grind
theorem le_qabs (q : Rat) : q ≤ qabs q := by unfold qabs; split <;> grind
theorem neg_le_qabs (q : Rat) : -q ≤ qabs q := by unfold qabs; split <;> grind
theorem qabs_le_iff {q b : Rat} : qabs q ≤ b ↔ -b ≤ q ∧ q ≤ b := by unfold qabs; split <;> grind
theorem qabs_lt_iff {q b : Rat} : qabs q < b ↔ -b < q ∧ q < b := by unfold qabs; split <;> grind
theorem qabs_add_le (a b : Rat) : qabs (a + b) ≤ qabs a + qabs b := by unfold qabs; split <;> split <;> split <;> grind
theorem qabs_sub_comm (a b : Rat) : qabs (a - b) = qabs (b - a) := by unfold qabs; split <;> split <;> grind
theorem qabs_sub_le (a b c : Rat) : qabs (a - c) ≤ qabs (a - b) + qabs (b - c) := by
  have h := qabs_add_le (a - b) (b - c)
  have heq : (a - b) + (b - c) = a - c := by grind
  rw [heq] at h; exact h
theorem qabs_eq_zero {q : Rat} : qabs q = 0 ↔ q = 0 := by unfold qabs; split <;> grind

theorem qmul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Rat.mul_pos ha hb
theorem qmul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb

theorem qinv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  by_cases h : 0 < a⁻¹
  · exact h
  · have hle : a⁻¹ ≤ 0 := Rat.not_lt.mp h
    have h1 : 0 ≤ -a⁻¹ := by grind
    have h2 : 0 ≤ a * (-a⁻¹) := qmul_nonneg (Rat.le_of_lt ha) h1
    have hne : a ≠ 0 := by grind
    have h3 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a hne
    grind

theorem qdiv_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact qmul_pos ha (qinv_pos hb)

theorem qmul_inv_eq (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := fun hc => by
    have h1 : a⁻¹ * (a * b) = 0 := by rw [hc, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1
    exact hb h1
  have hmul : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    calc (a * b) * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by grind
      _ = a * 1 * a⁻¹ := by rw [Rat.mul_inv_cancel b hb]
      _ = a * a⁻¹ := by rw [Rat.mul_one]
      _ = 1 := Rat.mul_inv_cancel a ha
  calc (a * b)⁻¹ = (a * b)⁻¹ * 1 := (Rat.mul_one _).symm
    _ = (a * b)⁻¹ * ((a * b) * (b⁻¹ * a⁻¹)) := by rw [hmul]
    _ = ((a * b)⁻¹ * (a * b)) * (b⁻¹ * a⁻¹) := by rw [← Rat.mul_assoc]
    _ = 1 * (b⁻¹ * a⁻¹) := by rw [Rat.inv_mul_cancel _ hab]
    _ = b⁻¹ * a⁻¹ := Rat.one_mul _

theorem qabs_mul (a b : Rat) : qabs (a * b) = qabs a * qabs b := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hpos : 0 < a * b := by
      have := qmul_pos (show 0 < -a by grind) (show 0 < -b by grind)
      have heq : (-a) * (-b) = a * b := by grind
      rw [heq] at this; exact this
    rw [qabs_of_neg ha, qabs_of_neg hb, qabs_of_nonneg (Rat.le_of_lt hpos)]; grind
  · have hb0 : 0 ≤ b := Rat.not_lt.mp hb
    have hle : a * b ≤ 0 := by
      have := qmul_nonneg (show 0 ≤ -a by grind) hb0
      have heq : (-a) * b = -(a * b) := by grind
      grind
    rw [qabs_of_neg ha, qabs_of_nonneg hb0]
    by_cases hab : a * b = 0
    · rw [hab, qabs_zero]; grind
    · rw [qabs_of_neg (by grind)]; grind
  · have ha0 : 0 ≤ a := Rat.not_lt.mp ha
    have hle : a * b ≤ 0 := by
      have := qmul_nonneg ha0 (show 0 ≤ -b by grind)
      have heq : a * (-b) = -(a * b) := by grind
      grind
    rw [qabs_of_nonneg ha0, qabs_of_neg hb]
    by_cases hab : a * b = 0
    · rw [hab, qabs_zero]; grind
    · rw [qabs_of_neg (by grind)]; grind
  · have ha0 : 0 ≤ a := Rat.not_lt.mp ha
    have hb0 : 0 ≤ b := Rat.not_lt.mp hb
    rw [qabs_of_nonneg ha0, qabs_of_nonneg hb0, qabs_of_nonneg (qmul_nonneg ha0 hb0)]

theorem qabs_inv (a : Rat) : qabs (a⁻¹) = (qabs a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [Rat.inv_zero, qabs_zero, Rat.inv_zero]
  · have hpos : 0 < qabs a := by
      have h1 := qabs_nonneg a
      have h2 : qabs a ≠ 0 := fun hc => h0 (qabs_eq_zero.mp hc)
      grind
    have hmul : qabs a * qabs (a⁻¹) = 1 := by
      rw [← qabs_mul, Rat.mul_inv_cancel a h0]; decide
    have hne : qabs a ≠ 0 := by grind
    calc qabs (a⁻¹) = (qabs a)⁻¹ * (qabs a * qabs (a⁻¹)) := by
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul]
      _ = (qabs a)⁻¹ * 1 := by rw [hmul]
      _ = (qabs a)⁻¹ := Rat.mul_one _

def qmax (a b : Rat) : Rat := if a ≤ b then b else a
theorem le_qmax_left (a b : Rat) : a ≤ qmax a b := by unfold qmax; split <;> grind
theorem le_qmax_right (a b : Rat) : b ≤ qmax a b := by unfold qmax; split <;> grind

/-- A Cauchy sequence of rational numbers. -/
structure CauchySeq where
  seq : Nat → Rat
  isCauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → qabs (seq m - seq n) < ε

def CauchySeq.Equiv (a b : CauchySeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → qabs (a.seq n - b.seq n) < ε

theorem CauchySeq.equiv_refl (a : CauchySeq) : a.Equiv a :=
  fun ε hε => ⟨0, fun _ _ => by rw [Rat.sub_self, qabs_zero]; exact hε⟩

theorem CauchySeq.equiv_symm {a b : CauchySeq} (h : a.Equiv b) : b.Equiv a := by
  intro ε hε; obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [qabs_sub_comm]; exact hN n hn⟩

theorem CauchySeq.equiv_trans {a b c : CauchySeq} (hab : a.Equiv b) (hbc : b.Equiv c) : a.Equiv c := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) (qdiv_pos hε (by decide))
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) (qdiv_pos hε (by decide))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := qabs_sub_le (a.seq n) (b.seq n) (c.seq n)
  grind

instance cauchySetoid : Setoid CauchySeq where
  r := CauchySeq.Equiv
  iseqv := ⟨CauchySeq.equiv_refl, CauchySeq.equiv_symm, CauchySeq.equiv_trans⟩

def seqMaxUpTo (f : Nat → Rat) : Nat → Rat
  | 0 => qabs (f 0)
  | k + 1 => qmax (seqMaxUpTo f k) (qabs (f (k + 1)))

theorem seqMaxUpTo_ge (f : Nat → Rat) : ∀ k j : Nat, j ≤ k → qabs (f j) ≤ seqMaxUpTo f k := by
  intro k
  induction k with
  | zero => intro j hj; have : j = 0 := by omega
            subst this; exact Rat.le_refl
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · subst hjk; exact le_qmax_right _ _
    · exact Rat.le_trans (ih j (by omega)) (le_qmax_left _ _)

/-- Every Cauchy sequence is bounded. -/
theorem CauchySeq.bounded (a : CauchySeq) : ∃ B : Rat, 0 < B ∧ ∀ n : Nat, qabs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 (by decide)
  have hnonneg : 0 ≤ seqMaxUpTo a.seq N :=
    Rat.le_trans (qabs_nonneg (a.seq 0)) (seqMaxUpTo_ge a.seq N 0 (Nat.zero_le N))
  refine ⟨seqMaxUpTo a.seq N + 1, by grind, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := seqMaxUpTo_ge a.seq N n hn; grind
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have hAN := seqMaxUpTo_ge a.seq N N (Nat.le_refl N)
    have htri := qabs_add_le (a.seq n - a.seq N) (a.seq N)
    have heq : (a.seq n - a.seq N) + a.seq N = a.seq n := by grind
    rw [heq] at htri; grind

def CauchySeq.const (q : Rat) : CauchySeq where
  seq := fun _ => q
  isCauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Rat.sub_self, qabs_zero]; exact hε⟩

def CauchySeq.add (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  isCauchy := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε / 2) (qdiv_pos hε (by decide))
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε / 2) (qdiv_pos hε (by decide))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m + b.seq m - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by grind
    rw [heq]
    have h3 := qabs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    grind

def CauchySeq.neg (a : CauchySeq) : CauchySeq where
  seq := fun n => -a.seq n
  isCauchy := by
    intro ε hε
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [heq, qabs_neg]; exact hN m n hm hn

def CauchySeq.mul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  isCauchy := by
    intro ε hε
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε / (2 * Bb)) (qdiv_pos hε (qmul_pos (by decide) hBb_pos))
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε / (2 * Ba)) (qdiv_pos hε (qmul_pos (by decide) hBa_pos))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := qabs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [qabs_mul, qabs_mul] at htri
    have hbm := hBb m
    have han := hBa n
    have hterm1 : qabs (a.seq m - a.seq n) * qabs (b.seq m) < ε / 2 := by
      have ha1 : qabs (a.seq m - a.seq n) * qabs (b.seq m) ≤ qabs (a.seq m - a.seq n) * Bb := by
        have := qmul_nonneg (qabs_nonneg (a.seq m - a.seq n)) (show 0 ≤ Bb - qabs (b.seq m) by grind); grind
      have ha2 : qabs (a.seq m - a.seq n) * Bb < (ε / (2 * Bb)) * Bb := by
        have := qmul_pos (show 0 < ε / (2 * Bb) - qabs (a.seq m - a.seq n) by grind) hBb_pos; grind
      have ha3 : (ε / (2 * Bb)) * Bb = ε / 2 := by
        have hne : Bb ≠ 0 := by grind
        rw [Rat.div_def, Rat.div_def, qmul_inv_eq 2 Bb (by decide) hne]
        have : ε * (Bb⁻¹ * 2⁻¹) * Bb = (ε * 2⁻¹) * (Bb⁻¹ * Bb) := by grind
        rw [this, Rat.inv_mul_cancel Bb hne, Rat.mul_one]
      grind
    have hterm2 : qabs (a.seq n) * qabs (b.seq m - b.seq n) < ε / 2 := by
      have hb1 : qabs (a.seq n) * qabs (b.seq m - b.seq n) ≤ Ba * qabs (b.seq m - b.seq n) := by
        have := qmul_nonneg (show 0 ≤ Ba - qabs (a.seq n) by grind) (qabs_nonneg (b.seq m - b.seq n)); grind
      have hb2 : Ba * qabs (b.seq m - b.seq n) < Ba * (ε / (2 * Ba)) := by
        have := qmul_pos hBa_pos (show 0 < ε / (2 * Ba) - qabs (b.seq m - b.seq n) by grind); grind
      have hb3 : Ba * (ε / (2 * Ba)) = ε / 2 := by
        have hne : Ba ≠ 0 := by grind
        rw [Rat.div_def, Rat.div_def, qmul_inv_eq 2 Ba (by decide) hne]
        have : Ba * (ε * (Ba⁻¹ * 2⁻¹)) = (Ba * Ba⁻¹) * (ε * 2⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel Ba hne, Rat.one_mul]
      grind
    grind

def CauchySeq.Pos (a : CauchySeq) : Prop :=
  ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ a.seq n

theorem CauchySeq.not_equiv_zero_iff (a : CauchySeq) :
    ¬ a.Equiv (CauchySeq.const 0) ↔ a.Pos ∨ a.neg.Pos := by
  constructor
  · intro hne
    have h1 : ∃ ε : Rat, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ qabs (a.seq n) := by
      apply Classical.byContradiction
      intro hc; apply hne; intro ε hε
      apply Classical.byContradiction
      intro hN; apply hc; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction
      intro hn; apply hN; refine ⟨N, fun n hNn => ?_⟩
      apply Classical.byContradiction
      intro hlt; apply hn; refine ⟨n, hNn, ?_⟩
      change ¬ qabs (a.seq n - 0) < ε at hlt
      have : a.seq n - 0 = a.seq n := by grind
      rw [this] at hlt; grind
    obtain ⟨ε, hε, hall⟩ := h1
    obtain ⟨N0, hN0⟩ := a.isCauchy (ε / 2) (qdiv_pos hε (by decide))
    obtain ⟨n0, hn0_ge, hn0_abs⟩ := hall N0
    by_cases hsign : 0 ≤ a.seq n0
    · left
      refine ⟨ε / 2, qdiv_pos hε (by decide), N0, fun n hn => ?_⟩
      have hd := hN0 n n0 hn hn0_ge
      rw [qabs_of_nonneg hsign] at hn0_abs
      rw [qabs_lt_iff] at hd; grind
    · right
      refine ⟨ε / 2, qdiv_pos hε (by decide), N0, fun n hn => ?_⟩
      have hd := hN0 n n0 hn hn0_ge
      have hneg : a.seq n0 < 0 := by grind
      rw [qabs_of_neg hneg] at hn0_abs
      rw [qabs_lt_iff] at hd
      show ε / 2 ≤ -a.seq n; grind
  · intro h heq
    rcases h with ⟨δ, hδ, N1, hN1⟩ | ⟨δ, hδ, N1, hN1⟩
    · obtain ⟨N2, hN2⟩ := heq δ hδ
      let n := max N1 N2
      have h1 := hN1 n (Nat.le_max_left _ _)
      have h2 : qabs (a.seq n - 0) < δ := hN2 n (Nat.le_max_right _ _)
      have : a.seq n - 0 = a.seq n := by grind
      rw [this, qabs_of_nonneg (by grind)] at h2; grind
    · obtain ⟨N2, hN2⟩ := heq δ hδ
      let n := max N1 N2
      have h1 : δ ≤ -a.seq n := hN1 n (Nat.le_max_left _ _)
      have h2 : qabs (a.seq n - 0) < δ := hN2 n (Nat.le_max_right _ _)
      have : a.seq n - 0 = a.seq n := by grind
      rw [this, qabs_of_neg (by grind)] at h2; grind

/-- Real numbers as quotient of Cauchy sequences. -/
def R : Type := Quotient cauchySetoid

namespace R

def mk (a : CauchySeq) : R := Quotient.mk cauchySetoid a
def ofRat (q : Rat) : R := mk (CauchySeq.const q)

instance : OfNat R n where ofNat := ofRat (n : Rat)
instance : Zero R where zero := ofRat 0
instance : One R where one := ofRat 1

theorem add_equiv {a1 a2 b1 b2 : CauchySeq} (ha : a1.Equiv a2) (hb : b1.Equiv b2) :
    (a1.add b1).Equiv (a2.add b2) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (qdiv_pos hε (by decide))
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (qdiv_pos hε (by decide))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show qabs (a1.seq n + b1.seq n - (a2.seq n + b2.seq n)) < ε
  have heq : a1.seq n + b1.seq n - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by grind
  rw [heq]
  have h3 := qabs_add_le (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  grind

theorem neg_equiv {a1 a2 : CauchySeq} (ha : a1.Equiv a2) : a1.neg.Equiv a2.neg := by
  intro ε hε; obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  show qabs (-a1.seq n - -a2.seq n) < ε
  have heq : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by grind
  rw [heq, qabs_neg]; exact hN n hn

theorem mul_equiv {a1 a2 b1 b2 : CauchySeq} (ha : a1.Equiv a2) (hb : b1.Equiv b2) :
    (a1.mul b1).Equiv (a2.mul b2) := by
  intro ε hε
  obtain ⟨Ba, hBa_pos, hBa⟩ := a2.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b1.bounded
  obtain ⟨N1, hN1⟩ := ha (ε / (2 * Bb)) (qdiv_pos hε (qmul_pos (by decide) hBb_pos))
  obtain ⟨N2, hN2⟩ := hb (ε / (2 * Ba)) (qdiv_pos hε (qmul_pos (by decide) hBa_pos))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show qabs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < ε
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by grind
  rw [heq]
  have htri := qabs_add_le ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [qabs_mul, qabs_mul] at htri
  have hb1 := hBb n; have ha2 := hBa n
  have ht1 : qabs (a1.seq n - a2.seq n) * qabs (b1.seq n) < ε / 2 := by
    have p1 : qabs (a1.seq n - a2.seq n) * qabs (b1.seq n) ≤ qabs (a1.seq n - a2.seq n) * Bb := by
      have := qmul_nonneg (qabs_nonneg (a1.seq n - a2.seq n)) (show 0 ≤ Bb - qabs (b1.seq n) by grind); grind
    have p2 : qabs (a1.seq n - a2.seq n) * Bb < (ε / (2 * Bb)) * Bb := by
      have := qmul_pos (show 0 < ε / (2 * Bb) - qabs (a1.seq n - a2.seq n) by grind) hBb_pos; grind
    have p3 : (ε / (2 * Bb)) * Bb = ε / 2 := by
      have hne : Bb ≠ 0 := by grind
      rw [Rat.div_def, Rat.div_def, qmul_inv_eq 2 Bb (by decide) hne]
      have : ε * (Bb⁻¹ * 2⁻¹) * Bb = (ε * 2⁻¹) * (Bb⁻¹ * Bb) := by grind
      rw [this, Rat.inv_mul_cancel Bb hne, Rat.mul_one]
    grind
  have ht2 : qabs (a2.seq n) * qabs (b1.seq n - b2.seq n) < ε / 2 := by
    have p1 : qabs (a2.seq n) * qabs (b1.seq n - b2.seq n) ≤ Ba * qabs (b1.seq n - b2.seq n) := by
      have := qmul_nonneg (show 0 ≤ Ba - qabs (a2.seq n) by grind) (qabs_nonneg (b1.seq n - b2.seq n)); grind
    have p2 : Ba * qabs (b1.seq n - b2.seq n) < Ba * (ε / (2 * Ba)) := by
      have := qmul_pos hBa_pos (show 0 < ε / (2 * Ba) - qabs (b1.seq n - b2.seq n) by grind); grind
    have p3 : Ba * (ε / (2 * Ba)) = ε / 2 := by
      have hne : Ba ≠ 0 := by grind
      rw [Rat.div_def, Rat.div_def, qmul_inv_eq 2 Ba (by decide) hne]
      have : Ba * (ε * (Ba⁻¹ * 2⁻¹)) = (Ba * Ba⁻¹) * (ε * 2⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel Ba hne, Rat.one_mul]
    grind
  grind

def add : R → R → R := Quotient.lift₂ (fun a b => mk (a.add b)) (fun _ _ _ _ ha hb => Quotient.sound (add_equiv ha hb))
def neg : R → R := Quotient.lift (fun a => mk a.neg) (fun _ _ ha => Quotient.sound (neg_equiv ha))
def mul : R → R → R := Quotient.lift₂ (fun a b => mk (a.mul b)) (fun _ _ _ _ ha hb => Quotient.sound (mul_equiv ha hb))
def sub (x y : R) : R := add x (neg y)

instance : Add R where add := R.add
instance : Neg R where neg := R.neg
instance : Mul R where mul := R.mul
instance : Sub R where sub := R.sub

theorem ind {P : R → Prop} (h : ∀ a : CauchySeq, P (mk a)) (x : R) : P x :=
  Quotient.ind h x

theorem ind2 {P : R → R → Prop} (h : ∀ a b : CauchySeq, P (mk a) (mk b)) (x y : R) : P x y :=
  Quotient.ind₂ h x y

theorem add_mk (a b : CauchySeq) : mk a + mk b = mk (a.add b) := rfl
theorem neg_mk (a : CauchySeq) : -mk a = mk a.neg := rfl
theorem mul_mk (a b : CauchySeq) : mk a * mk b = mk (a.mul b) := rfl

theorem add_comm (x y : R) : x + y = y + x := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (a.seq n + b.seq n - (b.seq n + a.seq n)) < ε
    have : a.seq n + b.seq n - (b.seq n + a.seq n) = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem add_assoc (x y z : R) : (x + y) + z = x + (y + z) := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  rcases Quotient.exists_rep z with ⟨c, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (a.seq n + b.seq n + c.seq n - (a.seq n + (b.seq n + c.seq n))) < ε
    have : a.seq n + b.seq n + c.seq n - (a.seq n + (b.seq n + c.seq n)) = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem zero_add (x : R) : 0 + x = x := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (0 + a.seq n - a.seq n) < ε
    have : 0 + a.seq n - a.seq n = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem add_zero (x : R) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : R) : x + (-x) = 0 := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (a.seq n + -a.seq n - 0) < ε
    have : a.seq n + -a.seq n - 0 = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem neg_add_cancel (x : R) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : R) : x * y = y * x := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (a.seq n * b.seq n - b.seq n * a.seq n) < ε
    have : a.seq n * b.seq n - b.seq n * a.seq n = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem mul_assoc (x y z : R) : (x * y) * z = x * (y * z) := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  rcases Quotient.exists_rep z with ⟨c, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (a.seq n * b.seq n * c.seq n - a.seq n * (b.seq n * c.seq n)) < ε
    have : a.seq n * b.seq n * c.seq n - a.seq n * (b.seq n * c.seq n) = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem one_mul (x : R) : 1 * x = x := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (1 * a.seq n - a.seq n) < ε
    have : 1 * a.seq n - a.seq n = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem mul_one (x : R) : x * 1 = x := by rw [mul_comm, one_mul]

theorem mul_add (x y z : R) : x * (y + z) = x * y + x * z := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  rcases Quotient.exists_rep z with ⟨c, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) < ε
    have : a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n) = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem add_mul (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem zero_mul (x : R) : 0 * x = 0 := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (0 * a.seq n - 0) < ε
    have : 0 * a.seq n - 0 = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem mul_zero (x : R) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem sub_eq_add_neg (x y : R) : x - y = x + (-y) := rfl

theorem neg_neg (x : R) : -(-x) = x := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  exact Quotient.sound (fun ε hε => ⟨0, fun n _ => by
    show qabs (- -a.seq n - a.seq n) < ε
    have : - -a.seq n - a.seq n = 0 := by grind
    rw [this, qabs_zero]; exact hε⟩)

theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h : (-x) * y + x * y = 0 := by rw [← add_mul, neg_add_cancel, zero_mul]
  calc (-x) * y = (-x) * y + (x * y + -(x * y)) := by rw [add_neg_cancel, add_zero]
    _ = ((-x) * y + x * y) + -(x * y) := by rw [add_assoc]
    _ = -(x * y) := by rw [h, zero_add]

theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (x y : R) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
          rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x), add_assoc (-x) y (-y), ← add_assoc]
      _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
  calc -(x + y) = -(x + y) + ((x + y) + (-x + -y)) := by rw [h, add_zero]
    _ = (-(x + y) + (x + y)) + (-x + -y) := (add_assoc _ _ _).symm
    _ = -x + -y := by rw [neg_add_cancel, zero_add]

theorem sub_self (x : R) : x - x = 0 := add_neg_cancel x

/-- Multiplicative inverse on R (returns 0 for 0). -/
noncomputable def invAux (a : CauchySeq) : CauchySeq :=
  letI := Classical.propDecidable (a.Equiv (CauchySeq.const 0))
  if h : a.Equiv (CauchySeq.const 0) then CauchySeq.const 0
  else
    let hpos_or := (CauchySeq.not_equiv_zero_iff a).mp h
    let hbound : ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ qabs (a.seq n) := by
      rcases hpos_or with ⟨δ, hδ, N, hN⟩ | ⟨δ, hδ, N, hN⟩
      · exact ⟨δ, hδ, N, fun n hn => by have := hN n hn; rw [qabs_of_nonneg (by grind)]; exact this⟩
      · exact ⟨δ, hδ, N, fun n hn => by have h1 : δ ≤ -a.seq n := hN n hn; rw [qabs_of_neg (by grind)]; exact h1⟩
    let δ := Classical.choose hbound
    let hδ_and := Classical.choose_spec hbound
    let N0 := Classical.choose hδ_and.2
    { seq := fun n => if n < N0 then 0 else (a.seq n)⁻¹
      isCauchy := by
        intro ε hε
        have hδ_pos : 0 < δ := hδ_and.1
        have hN0 : ∀ n, N0 ≤ n → δ ≤ qabs (a.seq n) := Classical.choose_spec hδ_and.2
        obtain ⟨N1, hN1⟩ := a.isCauchy (ε * (δ * δ)) (qmul_pos hε (qmul_pos hδ_pos hδ_pos))
        refine ⟨max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have hmn : qabs (a.seq m - a.seq n) < ε * (δ * δ) :=
          hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        have hmlt : ¬ (m < N0) := by omega
        have hnlt : ¬ (n < N0) := by omega
        simp only [hmlt, hnlt, ↓reduceIte]
        have ham : δ ≤ qabs (a.seq m) := hN0 m hm0
        have han : δ ≤ qabs (a.seq n) := hN0 n hn0
        have hne_m : a.seq m ≠ 0 := fun hc => by rw [hc, qabs_zero] at ham; grind
        have hne_n : a.seq n ≠ 0 := fun hc => by rw [hc, qabs_zero] at han; grind
        have hdiff : (a.seq m)⁻¹ - (a.seq n)⁻¹ = (a.seq n - a.seq m) * ((a.seq m)⁻¹ * (a.seq n)⁻¹) := by
          have p1 : (a.seq m)⁻¹ * (a.seq m * (a.seq n)⁻¹) = (a.seq n)⁻¹ := by
            rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne_m, Rat.one_mul]
          have p2 : (a.seq n)⁻¹ * (a.seq n * (a.seq m)⁻¹) = (a.seq m)⁻¹ := by
            rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne_n, Rat.one_mul]
          calc (a.seq m)⁻¹ - (a.seq n)⁻¹
              = (a.seq n)⁻¹ * (a.seq n * (a.seq m)⁻¹) - (a.seq m)⁻¹ * (a.seq m * (a.seq n)⁻¹) := by rw [p1, p2]
            _ = (a.seq n - a.seq m) * ((a.seq m)⁻¹ * (a.seq n)⁻¹) := by grind
        rw [hdiff, qabs_mul, qabs_mul, qabs_inv, qabs_inv, qabs_sub_comm]
        have hprod_ge : δ * δ ≤ qabs (a.seq m) * qabs (a.seq n) := by
          have p1 : δ * δ ≤ qabs (a.seq m) * δ := by
            have := qmul_nonneg (show 0 ≤ qabs (a.seq m) - δ by grind) (Rat.le_of_lt hδ_pos); grind
          have p2 : qabs (a.seq m) * δ ≤ qabs (a.seq m) * qabs (a.seq n) := by
            have := qmul_nonneg (qabs_nonneg (a.seq m)) (show 0 ≤ qabs (a.seq n) - δ by grind); grind
          grind
        have hprod_pos : 0 < qabs (a.seq m) * qabs (a.seq n) := qmul_pos (by grind) (by grind)
        have hδ2_pos : 0 < δ * δ := qmul_pos hδ_pos hδ_pos
        have hne1 : qabs (a.seq m) * qabs (a.seq n) ≠ 0 := fun hc => by rw [hc] at hprod_pos; exact Rat.lt_irrefl hprod_pos
        have hne2 : δ * δ ≠ 0 := fun hc => by rw [hc] at hδ2_pos; exact Rat.lt_irrefl hδ2_pos
        have hinv_le : (qabs (a.seq m))⁻¹ * (qabs (a.seq n))⁻¹ ≤ (δ * δ)⁻¹ := by
          have h1 : (qabs (a.seq m))⁻¹ * (qabs (a.seq n))⁻¹ = (qabs (a.seq m) * qabs (a.seq n))⁻¹ := by
            rw [qmul_inv_eq (qabs (a.seq m)) (qabs (a.seq n)) (fun hc => hne_m (qabs_eq_zero.mp hc)) (fun hc => hne_n (qabs_eq_zero.mp hc))]; grind
          rw [h1]
          have h2 : 0 ≤ (qabs (a.seq m) * qabs (a.seq n) - δ * δ) * ((qabs (a.seq m) * qabs (a.seq n))⁻¹ * (δ * δ)⁻¹) :=
            qmul_nonneg (by grind) (qmul_nonneg (Rat.le_of_lt (qinv_pos hprod_pos)) (Rat.le_of_lt (qinv_pos hδ2_pos)))
          have h3 : (qabs (a.seq m) * qabs (a.seq n) - δ * δ) * ((qabs (a.seq m) * qabs (a.seq n))⁻¹ * (δ * δ)⁻¹) =
              (δ * δ)⁻¹ - (qabs (a.seq m) * qabs (a.seq n))⁻¹ := by
            have q1 : (qabs (a.seq m) * qabs (a.seq n)) * ((qabs (a.seq m) * qabs (a.seq n))⁻¹ * (δ * δ)⁻¹) = (δ * δ)⁻¹ := by
              rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hne1, Rat.one_mul]
            have q2 : (δ * δ) * ((qabs (a.seq m) * qabs (a.seq n))⁻¹ * (δ * δ)⁻¹) = (qabs (a.seq m) * qabs (a.seq n))⁻¹ := by
              have : (δ * δ) * ((qabs (a.seq m) * qabs (a.seq n))⁻¹ * (δ * δ)⁻¹) =
                  (qabs (a.seq m) * qabs (a.seq n))⁻¹ * ((δ * δ) * (δ * δ)⁻¹) := by grind
              rw [this, Rat.mul_inv_cancel _ hne2, Rat.mul_one]
            grind
          grind
        have hstep1 : qabs (a.seq m - a.seq n) * ((qabs (a.seq m))⁻¹ * (qabs (a.seq n))⁻¹) ≤
            qabs (a.seq m - a.seq n) * (δ * δ)⁻¹ := by
          have := qmul_nonneg (qabs_nonneg (a.seq m - a.seq n)) (show 0 ≤ (δ * δ)⁻¹ - (qabs (a.seq m))⁻¹ * (qabs (a.seq n))⁻¹ by grind)
          grind
        have hstep2 : qabs (a.seq m - a.seq n) * (δ * δ)⁻¹ < (ε * (δ * δ)) * (δ * δ)⁻¹ := by
          have := qmul_pos (show 0 < ε * (δ * δ) - qabs (a.seq m - a.seq n) by grind) (qinv_pos hδ2_pos)
          grind
        have hstep3 : (ε * (δ * δ)) * (δ * δ)⁻¹ = ε := by
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne2, Rat.mul_one]
        grind }

theorem mul_invAux_equiv (a : CauchySeq) (h : ¬ a.Equiv (CauchySeq.const 0)) :
    (a.mul (invAux a)).Equiv (CauchySeq.const 1) := by
  unfold invAux
  simp only [h, ↓reduceDIte]
  intro ε hε
  let hpos_or := (CauchySeq.not_equiv_zero_iff a).mp h
  have hbound : ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ qabs (a.seq n) := by
    rcases hpos_or with ⟨δ, hδ, N, hN⟩ | ⟨δ, hδ, N, hN⟩
    · exact ⟨δ, hδ, N, fun n hn => by have := hN n hn; rw [qabs_of_nonneg (by grind)]; exact this⟩
    · exact ⟨δ, hδ, N, fun n hn => by have h1 : δ ≤ -a.seq n := hN n hn; rw [qabs_of_neg (by grind)]; exact h1⟩
  let δ := Classical.choose hbound
  let hδ_and := Classical.choose_spec hbound
  let N0 := Classical.choose hδ_and.2
  have hN0 : ∀ n, N0 ≤ n → δ ≤ qabs (a.seq n) := Classical.choose_spec hδ_and.2
  refine ⟨N0, fun n hn => ?_⟩
  have hlt : ¬ (n < N0) := by omega
  show qabs (a.seq n * (if n < N0 then 0 else (a.seq n)⁻¹) - 1) < ε
  simp only [hlt, ↓reduceIte]
  have hne : a.seq n ≠ 0 := fun hc => by
    have h1 := hN0 n hn; rw [hc, qabs_zero] at h1; have := hδ_and.1; grind
  rw [Rat.mul_inv_cancel _ hne, Rat.sub_self, qabs_zero]; exact hε

theorem invAux_equiv {a b : CauchySeq} (hab : a.Equiv b) : (invAux a).Equiv (invAux b) := by
  by_cases ha : a.Equiv (CauchySeq.const 0)
  · have hb : b.Equiv (CauchySeq.const 0) := CauchySeq.equiv_trans (CauchySeq.equiv_symm hab) ha
    unfold invAux; simp only [ha, hb, ↓reduceDIte]; exact CauchySeq.equiv_refl _
  · have hb : ¬ b.Equiv (CauchySeq.const 0) := fun hc => ha (CauchySeq.equiv_trans hab hc)
    have eq_a : mk a * mk (invAux a) = 1 := Quotient.sound (mul_invAux_equiv a ha)
    have eq_b : mk b * mk (invAux b) = 1 := Quotient.sound (mul_invAux_equiv b hb)
    have eq_ab : mk a = mk b := Quotient.sound hab
    have eq_inv : mk (invAux a) = mk (invAux b) := by
      calc mk (invAux a) = mk (invAux a) * 1 := (mul_one _).symm
        _ = mk (invAux a) * (mk b * mk (invAux b)) := by rw [eq_b]
        _ = (mk (invAux a) * mk a) * mk (invAux b) := by rw [← eq_ab, ← mul_assoc]
        _ = (mk a * mk (invAux a)) * mk (invAux b) := by rw [mul_comm (mk (invAux a)) (mk a)]
        _ = 1 * mk (invAux b) := by rw [eq_a]
        _ = mk (invAux b) := one_mul _
    exact Quotient.exact eq_inv

noncomputable def inv : R → R :=
  Quotient.lift (fun a => mk (invAux a)) (fun _ _ hab => Quotient.sound (invAux_equiv hab))

noncomputable def div (x y : R) : R := x * inv y
noncomputable instance : Div R where div := R.div

theorem mul_inv_cancel {x : R} (hx : x ≠ 0) : x * inv x = 1 := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  have hne : ¬ a.Equiv (CauchySeq.const 0) := fun hc => hx (Quotient.sound hc)
  exact Quotient.sound (mul_invAux_equiv a hne)

theorem inv_mul_cancel {x : R} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

/-- Order on R. -/
theorem pos_equiv {a b : CauchySeq} (hab : a.Equiv b) : a.Pos ↔ b.Pos := by
  suffices ∀ x y : CauchySeq, x.Equiv y → x.Pos → y.Pos from ⟨this a b hab, this b a (CauchySeq.equiv_symm hab)⟩
  intro x y hxy ⟨δ, hδ, N1, hN1⟩
  obtain ⟨N2, hN2⟩ := hxy (δ / 2) (qdiv_pos hδ (by decide))
  refine ⟨δ / 2, qdiv_pos hδ (by decide), max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [qabs_lt_iff] at h2; grind

def Pos : R → Prop := Quotient.lift CauchySeq.Pos (fun _ _ hab => propext (pos_equiv hab))
def lt (x y : R) : Prop := Pos (y - x)
def le (x y : R) : Prop := lt x y ∨ x = y

instance : LT R where lt := R.lt
instance : LE R where le := R.le

theorem pos_add {x y : R} (hx : Pos x) (hy : Pos y) : Pos (x + y) := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  obtain ⟨δ1, hδ1, N1, hN1⟩ := hx
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hy
  refine ⟨δ1 + δ2, by grind, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show δ1 + δ2 ≤ a.seq n + b.seq n; grind

theorem pos_mul {x y : R} (hx : Pos x) (hy : Pos y) : Pos (x * y) := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rcases Quotient.exists_rep y with ⟨b, rfl⟩
  obtain ⟨δ1, hδ1, N1, hN1⟩ := hx
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hy
  refine ⟨δ1 * δ2, qmul_pos hδ1 hδ2, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show δ1 * δ2 ≤ a.seq n * b.seq n
  have p1 : δ1 * δ2 ≤ a.seq n * δ2 := by
    have := qmul_nonneg (show 0 ≤ a.seq n - δ1 by grind) (Rat.le_of_lt hδ2); grind
  have p2 : a.seq n * δ2 ≤ a.seq n * b.seq n := by
    have := qmul_nonneg (show 0 ≤ a.seq n by grind) (show 0 ≤ b.seq n - δ2 by grind); grind
  grind

theorem pos_irrefl (x : R) : ¬ (Pos x ∧ Pos (-x)) := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  rintro ⟨⟨δ1, hδ1, N1, hN1⟩, ⟨δ2, hδ2, N2, hN2⟩⟩
  let n := max N1 N2
  have h1 := hN1 n (Nat.le_max_left _ _)
  have h2 : δ2 ≤ -a.seq n := hN2 n (Nat.le_max_right _ _)
  grind

theorem pos_not_zero : ¬ Pos 0 := fun ⟨δ, hδ, N, hN⟩ => by
  have h : δ ≤ 0 := hN N (Nat.le_refl N); grind

theorem trichotomy (x : R) : Pos x ∨ x = 0 ∨ Pos (-x) := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  by_cases h : a.Equiv (CauchySeq.const 0)
  · exact Or.inr (Or.inl (Quotient.sound h))
  · rcases (CauchySeq.not_equiv_zero_iff a).mp h with hp | hn
    · exact Or.inl hp
    · exact Or.inr (Or.inr hn)

theorem lt_iff_pos_sub {x y : R} : x < y ↔ Pos (y - x) := Iff.rfl
theorem pos_iff_zero_lt {x : R} : Pos x ↔ 0 < x := by
  show Pos x ↔ Pos (x - 0)
  have : x - 0 = x := by
    rw [sub_eq_add_neg]
    have h0 : -(0 : R) = 0 := by
      calc -(0 : R) = -(0 : R) + 0 := (add_zero _).symm
        _ = 0 := neg_add_cancel 0
    rw [h0, add_zero]
  rw [this]

theorem lt_irrefl (x : R) : ¬ (x < x) := by
  rw [lt_iff_pos_sub, sub_self]; exact pos_not_zero

theorem lt_trans {x y z : R} (h1 : x < y) (h2 : y < z) : x < z := by
  have h : Pos ((z - y) + (y - x)) := pos_add h2 h1
  have heq : (z - y) + (y - x) = z - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_assoc, ← add_assoc (-y) y (-x), neg_add_cancel, zero_add]
  rw [heq] at h; exact h

theorem lt_asymm {x y : R} (h : x < y) : ¬ (y < x) :=
  fun h2 => lt_irrefl x (lt_trans h h2)

theorem le_refl (x : R) : x ≤ x := Or.inr rfl
theorem le_of_lt {x y : R} (h : x < y) : x ≤ y := Or.inl h
theorem le_trans {x y z : R} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lt_of_le_of_lt {x y z : R} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h1 with h1 | rfl
  · exact lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le {x y z : R} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h2 with h2 | rfl
  · exact lt_trans h1 h2
  · exact h1

theorem le_antisymm {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact False.elim (lt_asymm h1 h2)
    · rfl
  · rfl

theorem le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  rcases trichotomy (y - x) with h | h | h
  · exact Or.inl (Or.inl h)
  · left; right
    calc x = x + (y - x) := by rw [h, add_zero]
      _ = y := by rw [sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg_cancel, zero_add]
  · right; left
    have : -(y - x) = x - y := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
    rw [this] at h; exact h

theorem not_lt {x y : R} : ¬ (x < y) ↔ y ≤ x := by
  constructor
  · intro h
    rcases le_total y x with h1 | h1
    · exact h1
    · rcases h1 with hlt | heq
      · exact False.elim (h hlt)
      · subst heq; exact le_refl x
  · intro h hlt; exact lt_irrefl x (lt_of_lt_of_le hlt h)

theorem not_le {x y : R} : ¬ (x ≤ y) ↔ y < x := by
  constructor
  · intro h
    rcases le_total y x with h1 | h1
    · rcases h1 with hlt | heq
      · exact hlt
      · subst heq; exact False.elim (h (le_refl y))
    · exact False.elim (h h1)
  · intro h hle; exact lt_irrefl y (lt_of_lt_of_le h hle)

theorem add_lt_add_left {x y : R} (h : x < y) (z : R) : z + x < z + y := by
  show Pos ((z + y) - (z + x))
  have heq : (z + y) - (z + x) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    calc (z + y) + (-z + -x) = (z + -z) + (y + -x) := by
          rw [add_assoc, ← add_assoc y (-z) (-x), add_comm y (-z), add_assoc (-z) y (-x), ← add_assoc]
      _ = y + -x := by rw [add_neg_cancel, zero_add]
  rw [heq]; exact h

theorem add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem add_le_add_left {x y : R} (h : x ≤ y) (z : R) : z + x ≤ z + y := by
  rcases h with h | rfl
  · exact le_of_lt (add_lt_add_left h z)
  · exact le_refl _

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have p1 : a + c ≤ b + c := by rw [add_comm a c, add_comm b c]; exact add_le_add_left h1 c
  have p2 : b + c ≤ b + d := add_le_add_left h2 b
  exact le_trans p1 p2

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem mul_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  pos_iff_zero_lt.mp (pos_mul (pos_iff_zero_lt.mpr hx) (pos_iff_zero_lt.mpr hy))

theorem mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases hx with hx | rfl
  · rcases hy with hy | rfl
    · exact le_of_lt (mul_pos hx hy)
    · rw [mul_zero]; exact le_refl 0
  · rw [zero_mul]; exact le_refl 0

theorem mul_lt_mul_of_pos_left {x y z : R} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  show Pos (z * y - z * x)
  have heq : z * y - z * x = z * (y - x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]
  rw [heq]; exact pos_mul (pos_iff_zero_lt.mpr hz) h

theorem mul_le_mul_of_nonneg_left {x y z : R} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  rcases hz with hz | rfl
  · rcases h with h | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left h hz)
    · exact le_refl _
  · rw [zero_mul, zero_mul]; exact le_refl 0

theorem mul_le_mul_of_nonneg_right {x y z : R} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

theorem inv_pos {x : R} (hx : 0 < x) : 0 < inv x := by
  apply Classical.byContradiction
  intro hc
  have hle : inv x ≤ 0 := not_lt.mp hc
  have h1 : x * inv x ≤ x * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt hx)
  have hne : x ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hx)
  rw [mul_inv_cancel hne, mul_zero] at h1
  have h01 : (0 : R) < 1 := ⟨1, by decide, 0, fun _ _ => by show (1 : Rat) ≤ 1 + -0; grind⟩
  exact lt_irrefl 0 (lt_of_lt_of_le h01 h1)

theorem div_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by show qabs (p + q - (p + q)) < ε; rw [Rat.sub_self, qabs_zero]; exact hε⟩)

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = ofRat p * ofRat q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by show qabs (p * q - p * q) < ε; rw [Rat.sub_self, qabs_zero]; exact hε⟩)

theorem ofRat_neg (p : Rat) : ofRat (-p) = -ofRat p :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by show qabs (-p - -p) < ε; rw [Rat.sub_self, qabs_zero]; exact hε⟩)

theorem ofRat_lt_iff {p q : Rat} : ofRat p < ofRat q ↔ p < q := by
  constructor
  · intro ⟨δ, hδ, N, hN⟩
    have h : δ ≤ q + -p := hN N (Nat.le_refl N)
    grind
  · intro h
    exact ⟨q - p, by grind, 0, fun _ _ => by show q - p ≤ q + -p; grind⟩

theorem ofRat_le_iff {p q : Rat} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h; rcases h with h | h
    · exact Rat.le_of_lt (ofRat_lt_iff.mp h)
    · have heq := Quotient.exact h
      apply Classical.byContradiction
      intro hlt
      have hqp : q < p := Rat.not_le.mp hlt
      obtain ⟨N, hN⟩ := heq (p - q) (by grind)
      have h1 : qabs (p - q) < p - q := hN N (Nat.le_refl N)
      rw [qabs_of_nonneg (by grind)] at h1; grind
  · intro h
    by_cases heq : p = q
    · subst heq; exact le_refl _
    · exact le_of_lt (ofRat_lt_iff.mpr (by grind))

theorem exists_rat_gt (x : R) : ∃ q : Rat, x < ofRat q := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  obtain ⟨B, hB_pos, hB⟩ := a.bounded
  refine ⟨B + 1, 1, by decide, 0, fun n _ => ?_⟩
  show 1 ≤ (B + 1) + -(a.seq n)
  have := hB n; have := le_qabs (a.seq n); grind

def ofNat (n : Nat) : R := ofRat (n : Rat)

theorem rat_le_nat (q : Rat) : ∃ N : Nat, q ≤ (N : Rat) := by
  refine ⟨q.ceil.toNat, ?_⟩
  have h1 : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have h2 : q.ceil ≤ (q.ceil.toNat : Int) := by omega
  have h3 : (q.ceil : Rat) ≤ ((q.ceil.toNat : Nat) : Rat) := by
    have : ((q.ceil.toNat : Nat) : Rat) = ((q.ceil.toNat : Int) : Rat) := rfl
    rw [this]
    exact Rat.intCast_le_intCast.mpr h2
  exact Rat.le_trans h1 h3

theorem exists_nat_gt (x : R) : ∃ N : Nat, x < ofNat N := by
  obtain ⟨q, hq⟩ := exists_rat_gt x
  obtain ⟨N, hN⟩ := rat_le_nat q
  exact ⟨N, lt_of_lt_of_le hq (ofRat_le_iff.mpr hN)⟩

theorem neg_zero : -(0 : R) = 0 := by
  calc -(0 : R) = -(0 : R) + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

theorem zero_lt_one : (0 : R) < 1 := ofRat_lt_iff.mpr (by decide : (0 : Rat) < 1)

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := by
  show ofRat ((n + 1 : Nat) : Rat) = ofRat (n : Rat) + ofRat 1
  rw [← ofRat_add]; congr 1; grind

noncomputable def rmin (x y : R) : R :=
  letI := Classical.propDecidable (x ≤ y)
  if x ≤ y then x else y

theorem rmin_le_left (x y : R) : rmin x y ≤ x := by
  unfold rmin; split
  · exact le_refl x
  · rename_i h; exact le_of_lt (not_le.mp h)

theorem rmin_le_right (x y : R) : rmin x y ≤ y := by
  unfold rmin; split
  · rename_i h; exact h
  · exact le_refl y

theorem lt_rmin {a x y : R} (hx : a < x) (hy : a < y) : a < rmin x y := by
  unfold rmin; split <;> assumption

/-- Absolute value on R. -/
noncomputable def rabs (x : R) : R :=
  letI := Classical.propDecidable (x < 0)
  if x < 0 then -x else x

theorem neg_pos_iff {x : R} : 0 < -x ↔ x < 0 := by
  show Pos (-x - 0) ↔ Pos (0 - x)
  have h1 : -x - 0 = -x := by rw [sub_eq_add_neg, neg_zero, add_zero]
  have h2 : 0 - x = -x := by rw [sub_eq_add_neg, zero_add]
  rw [h1, h2]

theorem neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  rcases h with h | rfl
  · left; show Pos (-x - -y)
    have : -x - -y = y - x := by rw [sub_eq_add_neg, neg_neg, add_comm, sub_eq_add_neg]
    rw [this]; exact h
  · exact le_refl _

theorem neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  show Pos (-x - -y)
  have : -x - -y = y - x := by rw [sub_eq_add_neg, neg_neg, add_comm, sub_eq_add_neg]
  rw [this]; exact h

theorem rabs_nonneg (x : R) : 0 ≤ rabs x := by
  unfold rabs; split
  · rename_i h; exact le_of_lt (neg_pos_iff.mpr h)
  · rename_i h; exact not_lt.mp h

theorem rabs_of_nonneg {x : R} (h : 0 ≤ x) : rabs x = x := by
  unfold rabs; have h1 : ¬ (x < 0) := not_lt.mpr h; simp [h1]

theorem rabs_of_neg {x : R} (h : x < 0) : rabs x = -x := by
  unfold rabs; simp [h]

theorem rabs_zero : rabs 0 = 0 := rabs_of_nonneg (le_refl 0)

theorem rabs_neg (x : R) : rabs (-x) = rabs x := by
  by_cases h : x < 0
  · have hp : 0 < -x := neg_pos_iff.mpr h
    rw [rabs_of_neg h, rabs_of_nonneg (le_of_lt hp)]
  · have hge : 0 ≤ x := not_lt.mp h
    rcases hge with hp | heq
    · have hn : -x < 0 := by rw [← neg_pos_iff, neg_neg]; exact hp
      rw [rabs_of_neg hn, neg_neg, rabs_of_nonneg (le_of_lt hp)]
    · subst heq; rw [neg_zero]

theorem le_rabs (x : R) : x ≤ rabs x := by
  unfold rabs; split
  · rename_i h; exact le_trans (le_of_lt h) (le_of_lt (neg_pos_iff.mpr h))
  · exact le_refl x

theorem neg_le_rabs (x : R) : -x ≤ rabs x := by rw [← rabs_neg]; exact le_rabs (-x)

theorem rabs_le_iff {x b : R} : rabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg (le_trans (neg_le_rabs x) h); rwa [neg_neg] at h1
    · exact le_trans (le_rabs x) h
  · intro ⟨h1, h2⟩
    unfold rabs; split
    · have h3 := neg_le_neg h1; rwa [neg_neg] at h3
    · exact h2

theorem rabs_lt_iff {x b : R} : rabs x < b ↔ -b < x ∧ x < b := by
  constructor
  · intro h
    constructor
    · have h1 := neg_lt_neg (lt_of_le_of_lt (neg_le_rabs x) h); rwa [neg_neg] at h1
    · exact lt_of_le_of_lt (le_rabs x) h
  · intro ⟨h1, h2⟩
    unfold rabs; split
    · have h3 := neg_lt_neg h1; rwa [neg_neg] at h3
    · exact h2

theorem rabs_add_le (x y : R) : rabs (x + y) ≤ rabs x + rabs y := by
  rw [rabs_le_iff]
  constructor
  · have hx : -rabs x ≤ x := by have := neg_le_neg (neg_le_rabs x); rwa [neg_neg] at this
    have hy : -rabs y ≤ y := by have := neg_le_neg (neg_le_rabs y); rwa [neg_neg] at this
    rw [neg_add]; exact add_le_add hx hy
  · exact add_le_add (le_rabs x) (le_rabs y)

theorem rabs_sub_comm (x y : R) : rabs (x - y) = rabs (y - x) := by
  have : x - y = -(y - x) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [this, rabs_neg]

theorem rabs_sub_le (x y z : R) : rabs (x - z) ≤ rabs (x - y) + rabs (y - z) := by
  have : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y) y (-z), neg_add_cancel, zero_add]
  rw [this]; exact rabs_add_le (x - y) (y - z)

theorem rabs_mul (x y : R) : rabs (x * y) = rabs x * rabs y := by
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hpos : 0 < x * y := by
      have := mul_pos (neg_pos_iff.mpr hx) (neg_pos_iff.mpr hy)
      rwa [neg_mul, mul_neg, neg_neg] at this
    rw [rabs_of_neg hx, rabs_of_neg hy, rabs_of_nonneg (le_of_lt hpos), neg_mul, mul_neg, neg_neg]
  · have hy0 : 0 ≤ y := not_lt.mp hy
    have hle : x * y ≤ 0 := by
      have := mul_nonneg (le_of_lt (neg_pos_iff.mpr hx)) hy0
      rw [neg_mul] at this
      have h1 := neg_le_neg this
      rw [neg_neg, neg_zero] at h1
      exact h1
    rw [rabs_of_neg hx, rabs_of_nonneg hy0]
    rcases hle with hlt | heq
    · rw [rabs_of_neg hlt, neg_mul]
    · rw [heq, rabs_zero, neg_mul, heq, neg_zero]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    have hle : x * y ≤ 0 := by
      have := mul_nonneg hx0 (le_of_lt (neg_pos_iff.mpr hy))
      rw [mul_neg] at this
      have h1 := neg_le_neg this; rw [neg_neg, neg_zero] at h1
      exact h1
    rw [rabs_of_nonneg hx0, rabs_of_neg hy]
    rcases hle with hlt | heq
    · rw [rabs_of_neg hlt, mul_neg]
    · rw [heq, rabs_zero, mul_neg, heq, neg_zero]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    have hy0 : 0 ≤ y := not_lt.mp hy
    rw [rabs_of_nonneg hx0, rabs_of_nonneg hy0, rabs_of_nonneg (mul_nonneg hx0 hy0)]

theorem rabs_eq_zero {x : R} : rabs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x ≤ 0 := by rw [← h]; exact le_rabs x
    have h2 : -x ≤ 0 := by rw [← h]; exact neg_le_rabs x
    have h3 : 0 ≤ x := by
      have := neg_le_neg h2; rwa [neg_neg, neg_zero] at this
    exact le_antisymm h1 h3
  · intro h; subst h; exact rabs_zero

/-- Natural power on R. -/
def rpow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

theorem rpow_zero (x : R) : rpow x 0 = 1 := rfl
theorem rpow_succ (x : R) (n : Nat) : rpow x (n + 1) = rpow x n * x := rfl
theorem rpow_one (x : R) : rpow x 1 = x := one_mul x

theorem rpow_add (x : R) (a b : Nat) : rpow x (a + b) = rpow x a * rpow x b := by
  induction b with
  | zero => simp [rpow, mul_one]
  | succ b ih => rw [Nat.add_succ, rpow_succ, ih, rpow_succ, mul_assoc]

theorem rpow_mul_base (x y : R) (n : Nat) : rpow (x * y) n = rpow x n * rpow y n := by
  induction n with
  | zero => simp [rpow, mul_one]
  | succ n ih =>
    rw [rpow_succ, ih, rpow_succ, rpow_succ]
    calc rpow x n * rpow y n * (x * y) = rpow x n * (rpow y n * x) * y := by rw [mul_assoc, ← mul_assoc (rpow y n) x y, ← mul_assoc]
      _ = rpow x n * (x * rpow y n) * y := by rw [mul_comm (rpow y n) x]
      _ = (rpow x n * x) * (rpow y n * y) := by rw [← mul_assoc (rpow x n) x (rpow y n), mul_assoc (rpow x n * x) (rpow y n) y]

theorem rpow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ rpow x n := by
  induction n with
  | zero => exact le_of_lt (ofRat_lt_iff.mpr (by decide))
  | succ n ih => exact mul_nonneg ih hx

theorem rpow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < rpow x n := by
  induction n with
  | zero => exact ofRat_lt_iff.mpr (by decide)
  | succ n ih => exact mul_pos ih hx

theorem rpow_le_rpow {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : rpow x n ≤ rpow y n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    rw [rpow_succ, rpow_succ]
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (rpow_nonneg hy n))

theorem rpow_lt_rpow {x y : R} (hx : 0 ≤ x) (hxy : x < y) {n : Nat} (hn : 1 ≤ n) : rpow x n < rpow y n := by
  cases n with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa [rpow_one] using hxy
    | succ k ih =>
      have hy : 0 < y := lt_of_le_of_lt hx hxy
      rw [rpow_succ, rpow_succ]
      have h1 : rpow x (k + 1) * x ≤ rpow y (k + 1) * x :=
        mul_le_mul_of_nonneg_right (le_of_lt (ih (by omega))) hx
      have h2 : rpow y (k + 1) * x < rpow y (k + 1) * y :=
        mul_lt_mul_of_pos_left hxy (rpow_pos hy (k + 1))
      exact lt_of_le_of_lt h1 h2

theorem rpow_rabs (x : R) (n : Nat) : rabs (rpow x n) = rpow (rabs x) n := by
  induction n with
  | zero => exact rabs_of_nonneg (le_of_lt (ofRat_lt_iff.mpr (by decide)))
  | succ n ih => rw [rpow_succ, rabs_mul, ih, rpow_succ]

theorem bernoulli_r {x : R} (hx : 0 ≤ x) (n : Nat) : 1 + ofNat n * x ≤ rpow (1 + x) n := by
  induction n with
  | zero =>
    have h0 : ofNat 0 = (0 : R) := rfl
    rw [h0, zero_mul, add_zero, rpow_zero]; exact le_refl 1
  | succ n ih =>
    rw [rpow_succ]
    have h1x : 0 ≤ 1 + x := by
      have := add_le_add (le_of_lt zero_lt_one) hx; rwa [zero_add] at this
    have hstep : (1 + ofNat n * x) * (1 + x) ≤ rpow (1 + x) n * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hexp : (1 + ofNat n * x) * (1 + x) = 1 + ofNat (n + 1) * x + ofNat n * (x * x) := by
      rw [ofNat_succ, add_mul, one_mul, mul_add, mul_one, add_mul, one_mul]
      calc 1 + x + (ofNat n * x + ofNat n * x * x)
          = 1 + (x + ofNat n * x) + ofNat n * (x * x) := by rw [← add_assoc, add_assoc 1 x _, mul_assoc]
        _ = 1 + (ofNat n * x + x) + ofNat n * (x * x) := by rw [add_comm x (ofNat n * x)]
        _ = 1 + ofNat n * x + x + ofNat n * (x * x) := by rw [← add_assoc 1 (ofNat n * x) x]
        _ = 1 + (ofNat n * x + x) + ofNat n * (x * x) := by rw [add_assoc 1 (ofNat n * x) x]
    have hnn : 0 ≤ ofNat n * (x * x) :=
      mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le n)) (mul_nonneg hx hx)
    have hle : 1 + ofNat (n + 1) * x ≤ 1 + ofNat (n + 1) * x + ofNat n * (x * x) := by
      have := add_le_add_left hnn (1 + ofNat (n + 1) * x); rwa [add_zero] at this
    rw [← hexp] at hle
    exact le_trans hle hstep

/-! ### Bisection / Intermediate Value Theorem for Continuous Functions on R -/

def ContinuousAt (f : R → R) (c : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ x : R, rabs (x - c) < δ → rabs (f x - f c) < ε

theorem nat_lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

theorem qpow2_pos (n : Nat) : (0 : Rat) < ((2 ^ n : Nat) : Rat) := by
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  exact_mod_cast this

/-- Rational bisection sequence for predicate P on [a, b]. -/
noncomputable def bisectPair (P : Rat → Prop) (a b : Rat) : Nat → Rat × Rat
  | 0 => (a, b)
  | n + 1 =>
    let (l, r) := bisectPair P a b n
    let mid := (l + r) / 2
    letI := Classical.propDecidable (P mid)
    if P mid then (mid, r) else (l, mid)

theorem bisectPair_props (P : Rat → Prop) (a b : Rat) (hab : a ≤ b) (hPa : P a) (hPb : ¬ P b) :
    ∀ n : Nat,
      let (l, r) := bisectPair P a b n
      l ≤ r ∧ r - l = (b - a) / ((2 ^ n : Nat) : Rat) ∧ P l ∧ ¬ P r ∧ a ≤ l ∧ r ≤ b := by
  intro n
  induction n with
  | zero =>
    simp only [bisectPair, Nat.pow_zero]
    refine ⟨hab, ?_, hPa, hPb, Rat.le_refl, Rat.le_refl⟩
    rw [Rat.div_def]; grind
  | succ n ih =>
    rcases ih with ⟨hlr, hdiff, hPl, hPr, hal, hrb⟩
    simp only [bisectPair]
    let l := (bisectPair P a b n).1
    let r := (bisectPair P a b n).2
    let mid := (l + r) / 2
    have h2n_ne : ((2 ^ n : Nat) : Rat) ≠ 0 := fun hc => by
      have hpos := qpow2_pos n; rw [hc] at hpos; exact Rat.lt_irrefl hpos
    have hpow : ((2 ^ (n + 1) : Nat) : Rat) = ((2 ^ n : Nat) : Rat) * 2 := by
      rw [Nat.pow_succ]; grind
    have hhalf : (b - a) / ((2 ^ n : Nat) : Rat) / 2 = (b - a) / ((2 ^ (n + 1) : Nat) : Rat) := by
      rw [hpow, Rat.div_def, Rat.div_def, Rat.div_def, qmul_inv_eq _ 2 h2n_ne (by decide)]; grind
    letI := Classical.propDecidable (P mid)
    by_cases hPm : P mid
    · rw [ite_eq_left hPm]
      refine ⟨by grind, ?_, hPm, hPr, by grind, hrb⟩
      have : r - mid = (r - l) / 2 := by grind
      rw [this, hdiff, hhalf]
    · rw [ite_eq_right hPm]
      refine ⟨by grind, ?_, hPl, hPm, hal, by grind⟩
      have : mid - l = (r - l) / 2 := by grind
      rw [this, hdiff, hhalf]

theorem bisectPair_mono (P : Rat → Prop) (a b : Rat) (hab : a ≤ b) (hPa : P a) (hPb : ¬ P b) :
    ∀ n m : Nat, n ≤ m →
      (bisectPair P a b n).1 ≤ (bisectPair P a b m).1 ∧
      (bisectPair P a b m).2 ≤ (bisectPair P a b n).2 := by
  intro n m hnm
  induction hnm with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step m hnm ih =>
    have hprops := bisectPair_props P a b hab hPa hPb m
    have hlr : (bisectPair P a b m).1 ≤ (bisectPair P a b m).2 := hprops.1
    simp only [bisectPair]
    letI := Classical.propDecidable (P (((bisectPair P a b m).1 + (bisectPair P a b m).2) / 2))
    split
    · exact ⟨Rat.le_trans ih.1 (by grind), ih.2⟩
    · exact ⟨ih.1, Rat.le_trans (by grind) ih.2⟩

theorem bisect_root (f : R → R) (a b : Rat) (hab : a ≤ b)
    (hfa : f (ofRat a) ≤ 0) (hfb : 0 < f (ofRat b))
    (hcont : ∀ c : R, ofRat a ≤ c → c ≤ ofRat b → ContinuousAt f c) :
    ∃ c : R, ofRat a ≤ c ∧ c ≤ ofRat b ∧ f c = 0 := by
  let P : Rat → Prop := fun q => f (ofRat q) ≤ 0
  have hPa : P a := hfa
  have hPb : ¬ P b := not_le.mpr hfb
  have hCauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      qabs ((bisectPair P a b m).1 - (bisectPair P a b n).1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := rat_le_nat ((b - a) / ε + 1)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hwidth : (b - a) / ((2 ^ N : Nat) : Rat) < ε := by
      have h2N : (N : Rat) < ((2 ^ N : Nat) : Rat) := by exact_mod_cast nat_lt_pow2 N
      have hba_lt : (b - a) / ε < ((2 ^ N : Nat) : Rat) := by grind
      have h2N_pos : (0 : Rat) < ((2 ^ N : Nat) : Rat) := qpow2_pos N
      have h1 : b - a < ε * ((2 ^ N : Nat) : Rat) := by
        have := qmul_pos (show 0 < ((2 ^ N : Nat) : Rat) - (b - a) / ε by grind) hε
        have hmul : (b - a) / ε * ε = b - a := by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
        grind
      have h2 := qmul_pos (show 0 < ε * ((2 ^ N : Nat) : Rat) - (b - a) by grind) (qinv_pos h2N_pos)
      have h2N_ne : ((2 ^ N : Nat) : Rat) ≠ 0 := by grind
      have h3 : (ε * ((2 ^ N : Nat) : Rat)) * ((2 ^ N : Nat) : Rat)⁻¹ = ε := by
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2N_ne, Rat.mul_one]
      rw [Rat.div_def]; grind
    have hmono_m := bisectPair_mono P a b hab hPa hPb N m hm
    have hmono_n := bisectPair_mono P a b hab hPa hPb N n hn
    have hpm := bisectPair_props P a b hab hPa hPb m
    have hpn := bisectPair_props P a b hab hPa hPb n
    have hpN := bisectPair_props P a b hab hPa hPb N
    have hml : (bisectPair P a b N).1 ≤ (bisectPair P a b m).1 := hmono_m.1
    have hmr : (bisectPair P a b m).1 ≤ (bisectPair P a b N).2 := Rat.le_trans hpm.1 hmono_m.2
    have hnl : (bisectPair P a b N).1 ≤ (bisectPair P a b n).1 := hmono_n.1
    have hnr : (bisectPair P a b n).1 ≤ (bisectPair P a b N).2 := Rat.le_trans hpn.1 hmono_n.2
    have hd : (bisectPair P a b N).2 - (bisectPair P a b N).1 = (b - a) / ((2 ^ N : Nat) : Rat) := hpN.2.1
    rw [qabs_lt_iff]; grind
  let loSeq : CauchySeq := ⟨fun n => (bisectPair P a b n).1, hCauchy⟩
  let c : R := mk loSeq
  have hbound_n : ∀ n : Nat, ofRat (bisectPair P a b n).1 ≤ c ∧ c ≤ ofRat (bisectPair P a b n).2 := by
    intro n
    constructor
    · rw [← not_lt]
      intro ⟨δ, hδ, N, hN⟩
      let k := max n N
      have hk1 : δ ≤ (bisectPair P a b n).1 + -(bisectPair P a b k).1 := hN k (Nat.le_max_right _ _)
      have hk2 := (bisectPair_mono P a b hab hPa hPb n k (Nat.le_max_left _ _)).1
      grind
    · rw [← not_lt]
      intro ⟨δ, hδ, N, hN⟩
      let k := max n N
      have hk1 : δ ≤ (bisectPair P a b k).1 + -(bisectPair P a b n).2 := hN k (Nat.le_max_right _ _)
      have hk2 := (bisectPair_mono P a b hab hPa hPb n k (Nat.le_max_left _ _)).2
      have hk3 := (bisectPair_props P a b hab hPa hPb k).1
      grind
  have hac : ofRat a ≤ c := (hbound_n 0).1
  have hcb : c ≤ ofRat b := (hbound_n 0).2
  refine ⟨c, hac, hcb, ?_⟩
  have hfc_cont := hcont c hac hcb
  -- Show f c = 0 by contradiction from f c < 0 or 0 < f c
  rcases trichotomy (f c) with hpos | heq | hneg
  · -- 0 < f c: pick lo n close enough to c so f(lo n) > 0, contradicting P (lo n)
    have hfc_pos : 0 < f c := pos_iff_zero_lt.mp hpos
    obtain ⟨δ, hδ, hδ_cont⟩ := hfc_cont (f c) hfc_pos
    obtain ⟨qδ, hqδ⟩ := exists_rat_gt (inv δ)
    have hqδ_pos : 0 < qδ := by
      have h1 : (0 : R) < ofRat qδ := lt_trans (inv_pos hδ) hqδ
      exact ofRat_lt_iff.mp h1
    obtain ⟨N, hN⟩ := rat_le_nat ((b - a) * qδ + 1)
    have hwidth : ofRat ((b - a) / ((2 ^ N : Nat) : Rat)) < δ := by
      have h2N : (N : Rat) < ((2 ^ N : Nat) : Rat) := by exact_mod_cast nat_lt_pow2 N
      have h2N_pos : (0 : Rat) < ((2 ^ N : Nat) : Rat) := qpow2_pos N
      have hlt_q : (b - a) / ((2 ^ N : Nat) : Rat) < qδ⁻¹ := by
        have h1 : (b - a) * qδ < ((2 ^ N : Nat) : Rat) := by grind
        have h2 := qmul_pos (show 0 < ((2 ^ N : Nat) : Rat) - (b - a) * qδ by grind)
            (qmul_pos (qinv_pos h2N_pos) (qinv_pos hqδ_pos))
        have h2N_ne : ((2 ^ N : Nat) : Rat) ≠ 0 := by grind
        have hq_ne : qδ ≠ 0 := by grind
        have p1 : ((2 ^ N : Nat) : Rat) * (((2 ^ N : Nat) : Rat)⁻¹ * qδ⁻¹) = qδ⁻¹ := by
          rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ h2N_ne, Rat.one_mul]
        have p2 : ((b - a) * qδ) * (((2 ^ N : Nat) : Rat)⁻¹ * qδ⁻¹) = (b - a) * ((2 ^ N : Nat) : Rat)⁻¹ := by
          have : ((b - a) * qδ) * (((2 ^ N : Nat) : Rat)⁻¹ * qδ⁻¹) =
              ((b - a) * ((2 ^ N : Nat) : Rat)⁻¹) * (qδ * qδ⁻¹) := by grind
          rw [this, Rat.mul_inv_cancel _ hq_ne, Rat.mul_one]
        rw [Rat.div_def]; grind
      have hinv_lt : ofRat (qδ⁻¹) < δ := by
        have h1 : ofRat (qδ⁻¹) * ofRat qδ = 1 := by
          rw [← ofRat_mul, Rat.inv_mul_cancel _ (by grind)]; rfl
        have h2 : inv δ * δ = 1 := inv_mul_cancel (fun h0 => lt_irrefl 0 (h0 ▸ hδ))
        have h3 : inv δ * ofRat (qδ⁻¹) < ofRat qδ * ofRat (qδ⁻¹) := by
          rw [mul_comm (inv δ), mul_comm (ofRat qδ)]
          exact mul_lt_mul_of_pos_left hqδ (ofRat_lt_iff.mpr (qinv_pos hqδ_pos))
        rw [mul_comm (ofRat qδ), h1] at h3
        have h4 := mul_lt_mul_of_pos_left h3 hδ
        have hδ_ne : δ ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hδ)
        rw [mul_one, ← mul_assoc, mul_inv_cancel hδ_ne, one_mul] at h4
        exact h4
      exact lt_trans (ofRat_lt_iff.mpr hlt_q) hinv_lt
    have hdist : rabs (ofRat (bisectPair P a b N).1 - c) < δ := by
      have h1 := (hbound_n N).1
      have h2 := (hbound_n N).2
      have hdiff : ofRat (bisectPair P a b N).2 - ofRat (bisectPair P a b N).1 =
          ofRat ((b - a) / ((2 ^ N : Nat) : Rat)) := by
        rw [sub_eq_add_neg, ← ofRat_neg, ← ofRat_add]
        have := (bisectPair_props P a b hab hPa hPb N).2.1
        congr 1; grind
      rw [rabs_sub_comm]
      have hnonneg : 0 ≤ c - ofRat (bisectPair P a b N).1 := by
        rcases h1 with hlt | heq
        · exact le_of_lt (pos_iff_zero_lt.mp hlt)
        · rw [heq, sub_self]; exact le_refl 0
      rw [rabs_of_nonneg hnonneg]
      have hle : c - ofRat (bisectPair P a b N).1 ≤ ofRat (bisectPair P a b N).2 - ofRat (bisectPair P a b N).1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_comm c, add_comm (ofRat _)]
        exact add_le_add_left h2 _
      rw [hdiff] at hle
      exact lt_of_le_of_lt hle hwidth
    have hnear := hδ_cont (ofRat (bisectPair P a b N).1) hdist
    rw [rabs_lt_iff] at hnear
    have hP_lo : f (ofRat (bisectPair P a b N).1) ≤ 0 := (bisectPair_props P a b hab hPa hPb N).2.2.1
    have hcontra : 0 < f (ofRat (bisectPair P a b N).1) := by
      have h1 := add_lt_add_right hnear.1 (f c)
      rw [neg_add_cancel, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      exact h1
    exact False.elim (lt_irrefl 0 (lt_of_lt_of_le hcontra hP_lo))
  · exact heq
  · -- f c < 0: pick hi n close enough to c so f(hi n) < 0, contradicting ¬ P (hi n)
    have hfc_neg : 0 < -f c := pos_iff_zero_lt.mp hneg
    obtain ⟨δ, hδ, hδ_cont⟩ := hfc_cont (-f c) hfc_neg
    obtain ⟨qδ, hqδ⟩ := exists_rat_gt (inv δ)
    have hqδ_pos : 0 < qδ := ofRat_lt_iff.mp (lt_trans (inv_pos hδ) hqδ)
    obtain ⟨N, hN⟩ := rat_le_nat ((b - a) * qδ + 1)
    have hwidth : ofRat ((b - a) / ((2 ^ N : Nat) : Rat)) < δ := by
      have h2N : (N : Rat) < ((2 ^ N : Nat) : Rat) := by exact_mod_cast nat_lt_pow2 N
      have h2N_pos : (0 : Rat) < ((2 ^ N : Nat) : Rat) := qpow2_pos N
      have hlt_q : (b - a) / ((2 ^ N : Nat) : Rat) < qδ⁻¹ := by
        have h1 : (b - a) * qδ < ((2 ^ N : Nat) : Rat) := by grind
        have h2 := qmul_pos (show 0 < ((2 ^ N : Nat) : Rat) - (b - a) * qδ by grind)
            (qmul_pos (qinv_pos h2N_pos) (qinv_pos hqδ_pos))
        have h2N_ne : ((2 ^ N : Nat) : Rat) ≠ 0 := by grind
        have hq_ne : qδ ≠ 0 := by grind
        have p1 : ((2 ^ N : Nat) : Rat) * (((2 ^ N : Nat) : Rat)⁻¹ * qδ⁻¹) = qδ⁻¹ := by
          rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ h2N_ne, Rat.one_mul]
        have p2 : ((b - a) * qδ) * (((2 ^ N : Nat) : Rat)⁻¹ * qδ⁻¹) = (b - a) * ((2 ^ N : Nat) : Rat)⁻¹ := by
          have : ((b - a) * qδ) * (((2 ^ N : Nat) : Rat)⁻¹ * qδ⁻¹) =
              ((b - a) * ((2 ^ N : Nat) : Rat)⁻¹) * (qδ * qδ⁻¹) := by grind
          rw [this, Rat.mul_inv_cancel _ hq_ne, Rat.mul_one]
        rw [Rat.div_def]; grind
      have hinv_lt : ofRat (qδ⁻¹) < δ := by
        have h1 : ofRat (qδ⁻¹) * ofRat qδ = 1 := by
          rw [← ofRat_mul, Rat.inv_mul_cancel _ (by grind)]; rfl
        have h3 : inv δ * ofRat (qδ⁻¹) < ofRat qδ * ofRat (qδ⁻¹) := by
          rw [mul_comm (inv δ), mul_comm (ofRat qδ)]
          exact mul_lt_mul_of_pos_left hqδ (ofRat_lt_iff.mpr (qinv_pos hqδ_pos))
        rw [mul_comm (ofRat qδ), h1] at h3
        have h4 := mul_lt_mul_of_pos_left h3 hδ
        have hδ_ne : δ ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hδ)
        rw [mul_one, ← mul_assoc, mul_inv_cancel hδ_ne, one_mul] at h4
        exact h4
      exact lt_trans (ofRat_lt_iff.mpr hlt_q) hinv_lt
    have hdist : rabs (ofRat (bisectPair P a b N).2 - c) < δ := by
      have h1 := (hbound_n N).1
      have h2 := (hbound_n N).2
      have hdiff : ofRat (bisectPair P a b N).2 - ofRat (bisectPair P a b N).1 =
          ofRat ((b - a) / ((2 ^ N : Nat) : Rat)) := by
        rw [sub_eq_add_neg, ← ofRat_neg, ← ofRat_add]
        have := (bisectPair_props P a b hab hPa hPb N).2.1
        congr 1; grind
      have hnonneg : 0 ≤ ofRat (bisectPair P a b N).2 - c := by
        rcases h2 with hlt | heq
        · exact le_of_lt (pos_iff_zero_lt.mp hlt)
        · rw [heq, sub_self]; exact le_refl 0
      rw [rabs_of_nonneg hnonneg]
      have hle : ofRat (bisectPair P a b N).2 - c ≤ ofRat (bisectPair P a b N).2 - ofRat (bisectPair P a b N).1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add_left (neg_le_neg h1) _
      rw [hdiff] at hle
      exact lt_of_le_of_lt hle hwidth
    have hnear := hδ_cont (ofRat (bisectPair P a b N).2) hdist
    rw [rabs_lt_iff] at hnear
    have hP_hi : ¬ (f (ofRat (bisectPair P a b N).2) ≤ 0) := (bisectPair_props P a b hab hPa hPb N).2.2.2.1
    have hcontra : f (ofRat (bisectPair P a b N).2) < 0 := by
      have h1 := add_lt_add_right hnear.2 (f c)
      rw [neg_add_cancel, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      exact h1
    exact False.elim (hP_hi (le_of_lt hcontra))

/-- Continuity of x^m - a at any c. -/
theorem continuousAt_rpow_sub (m : Nat) (a c : R) : ContinuousAt (fun x => rpow x m - a) c := by
  intro ε hε
  -- For |x - c| < 1, |x| <= |c| + 1, so |x^m - c^m| <= m * (|c|+1)^m * |x - c|
  let M : R := ofNat (m + 1) * rpow (rabs c + 1) m
  have hM_pos : 0 < M := by
    have h1 : (0 : R) < ofNat (m + 1) := by
      rw [ofNat_succ]
      have hm0 : (0 : R) ≤ ofNat m := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)
      have := add_lt_add_right zero_lt_one (ofNat m)
      rw [zero_add] at this
      rw [add_comm]
      exact lt_of_le_of_lt hm0 this
    have h2 : (0 : R) < rabs c + 1 := lt_of_lt_of_le zero_lt_one
      (by have := add_le_add_left (rabs_nonneg c) 1; rw [add_zero] at this; rwa [add_comm] at this)
    exact mul_pos h1 (rpow_pos h2 m)
  let δ := rmin (ε / M) 1
  have hδ_pos : 0 < δ := lt_rmin (div_pos hε hM_pos) zero_lt_one
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  have hdiff_eq : (rpow x m - a) - (rpow c m - a) = rpow x m - rpow c m := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc rpow x m + -a + (-rpow c m + a) = rpow x m + -rpow c m + (-a + a) := by
          rw [add_assoc, ← add_assoc (-a) (-rpow c m) a, add_comm (-a) (-rpow c m), add_assoc (-rpow c m) (-a) a, ← add_assoc]
      _ = rpow x m + -rpow c m := by rw [neg_add_cancel, add_zero]
  rw [hdiff_eq]
  have hx1 : rabs (x - c) < 1 := lt_of_lt_of_le hx (rmin_le_right _ _)
  have hxb : rabs x ≤ rabs c + 1 := by
    have h1 : x = (x - c) + c := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    have h2 := rabs_add_le (x - c) c
    rw [← h1] at h2
    exact le_trans h2 (by rw [add_comm (rabs c) 1]; exact add_le_add (le_of_lt hx1) (le_refl _))
  have hcb : rabs c ≤ rabs c + 1 := by
    have := add_le_add_left (le_of_lt zero_lt_one) (rabs c)
    rwa [add_zero] at this
  have hB_pos : 0 ≤ rabs c + 1 := le_trans (rabs_nonneg c) hcb
  -- Induction: |x^k - c^k| <= k * B^k * |x - c| (where B = |c| + 1 >= 1)
  have hB_ge1 : 1 ≤ rabs c + 1 := by
    have := add_le_add_left (rabs_nonneg c) 1; rw [add_zero] at this; rwa [add_comm] at this
  have hind : ∀ k : Nat, rabs (rpow x k - rpow c k) ≤ ofNat k * rpow (rabs c + 1) k * rabs (x - c) := by
    intro k
    induction k with
    | zero =>
      rw [rpow_zero, rpow_zero, sub_self, rabs_zero]
      have h0 : ofNat 0 = (0 : R) := rfl
      rw [h0, zero_mul, zero_mul]; exact le_refl 0
    | succ k ih =>
      have hsplit : rpow x (k + 1) - rpow c (k + 1) = (rpow x k - rpow c k) * x + rpow c k * (x - c) := by
        rw [rpow_succ, rpow_succ, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_mul, neg_mul, mul_add, mul_neg]
        rw [add_assoc, ← add_assoc (-(rpow c k * x)) (rpow c k * x), neg_add_cancel, zero_add]
      rw [hsplit]
      have htri := rabs_add_le ((rpow x k - rpow c k) * x) (rpow c k * (x - c))
      rw [rabs_mul, rabs_mul, rpow_rabs] at htri
      have ht1 : rabs (rpow x k - rpow c k) * rabs x ≤ ofNat k * rpow (rabs c + 1) (k + 1) * rabs (x - c) := by
        have p1 := mul_le_mul_of_nonneg_right ih (rabs_nonneg x)
        have p2 : ofNat k * rpow (rabs c + 1) k * rabs (x - c) * rabs x ≤
            ofNat k * rpow (rabs c + 1) k * rabs (x - c) * (rabs c + 1) :=
          mul_le_mul_of_nonneg_left hxb (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le k)) (rpow_nonneg hB_pos k)) (rabs_nonneg _))
        have p3 : ofNat k * rpow (rabs c + 1) k * rabs (x - c) * (rabs c + 1) =
            ofNat k * rpow (rabs c + 1) (k + 1) * rabs (x - c) := by
          rw [rpow_succ, mul_assoc (ofNat k * rpow (rabs c + 1) k), mul_comm (rabs (x - c)), ← mul_assoc, ← mul_assoc]
        rw [p3] at p2; exact le_trans p1 p2
      have ht2 : rpow (rabs c) k * rabs (x - c) ≤ rpow (rabs c + 1) (k + 1) * rabs (x - c) := by
        have p1 : rpow (rabs c) k ≤ rpow (rabs c + 1) k := rpow_le_rpow (rabs_nonneg c) hcb k
        have p2 : rpow (rabs c + 1) k ≤ rpow (rabs c + 1) (k + 1) := by
          rw [rpow_succ]
          have := mul_le_mul_of_nonneg_left hB_ge1 (rpow_nonneg hB_pos k)
          rwa [mul_one] at this
        exact mul_le_mul_of_nonneg_right (le_trans p1 p2) (rabs_nonneg _)
      have hsum : ofNat k * rpow (rabs c + 1) (k + 1) * rabs (x - c) + rpow (rabs c + 1) (k + 1) * rabs (x - c) =
          ofNat (k + 1) * rpow (rabs c + 1) (k + 1) * rabs (x - c) := by
        rw [ofNat_succ, add_mul, one_mul, add_mul]
      exact le_trans htri (by rw [← hsum]; exact add_le_add ht1 ht2)
  have hle_M : ofNat m * rpow (rabs c + 1) m ≤ M := by
    have hm_le : ofNat m ≤ ofNat (m + 1) := ofRat_le_iff.mpr (by exact_mod_cast Nat.le_succ m)
    exact mul_le_mul_of_nonneg_right hm_le (rpow_nonneg hB_pos m)
  have h1 : rabs (rpow x m - rpow c m) ≤ M * rabs (x - c) :=
    le_trans (hind m) (mul_le_mul_of_nonneg_right hle_M (rabs_nonneg _))
  have h2 : M * rabs (x - c) < M * (ε / M) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le hx (rmin_le_left _ _)) hM_pos
  have h3 : M * (ε / M) = ε := by
    change M * (ε * inv M) = ε
    have hM_ne : M ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hM_pos)
    rw [mul_comm ε (inv M), ← mul_assoc, mul_inv_cancel hM_ne, one_mul]
  rw [h3] at h2
  exact lt_of_le_of_lt h1 h2

/-- Existence of exact m-th root for any x >= 0 and m >= 1. -/
theorem exists_nthRoot (m : Nat) (hm : 1 ≤ m) (x : R) (hx : 0 ≤ x) :
    ∃ r : R, 0 ≤ r ∧ rpow r m = x := by
  obtain ⟨q, hq⟩ := exists_rat_gt (x + 1)
  have hq_pos : (0 : Rat) < q := ofRat_lt_iff.mp (lt_of_lt_of_le (by
    have := add_le_add_left hx 1; rw [add_zero] at this; rw [add_comm] at this
    exact lt_of_lt_of_le zero_lt_one this) (le_of_lt hq))
  have hfa : rpow (ofRat 0) m - x ≤ 0 := by
    have h0 : rpow (ofRat 0) m = 0 := by
      cases m with | zero => omega | succ k => rw [rpow_succ]; exact mul_zero _
    rw [h0, sub_eq_add_neg, zero_add]
    have := neg_le_neg hx; rwa [neg_zero] at this
  have hfb : 0 < rpow (ofRat q) m - x := by
    have hq_ge1 : (1 : R) ≤ ofRat q := by
      have h1 : (1 : R) ≤ x + 1 := by
        have := add_le_add_left hx 1; rw [add_zero] at this; rwa [add_comm] at this
      exact le_trans h1 (le_of_lt hq)
    have hqm : ofRat q ≤ rpow (ofRat q) m := by
      clear hfa
      cases m with
      | zero => omega
      | succ k =>
        induction k with
        | zero => rw [rpow_one]; exact le_refl _
        | succ k ih =>
          rw [rpow_succ]
          have := mul_le_mul_of_nonneg_left hq_ge1 (rpow_nonneg (ofRat_le_iff.mpr (Rat.le_of_lt hq_pos)) (k + 1))
          rw [mul_one] at this
          exact le_trans (ih (by omega)) this
    have hx_lt : x < ofRat q := lt_trans (by
      have := add_lt_add_left zero_lt_one x; rwa [add_zero] at this) hq
    exact pos_iff_zero_lt.mp (lt_of_lt_of_le hx_lt hqm)
  obtain ⟨r, hr0, _, hreq⟩ := bisect_root (fun t => rpow t m - x) 0 q (Rat.le_of_lt hq_pos) hfa hfb
    (fun c _ _ => continuousAt_rpow_sub m x c)
  refine ⟨r, hr0, ?_⟩
  calc rpow r m = (rpow r m - x) + x := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    _ = 0 + x := by rw [hreq]
    _ = x := zero_add x

noncomputable def nthRoot (m : Nat) (x : R) : R :=
  letI := Classical.propDecidable (1 ≤ m ∧ 0 ≤ x)
  if h : 1 ≤ m ∧ 0 ≤ x then Classical.choose (exists_nthRoot m h.1 x h.2) else 0

theorem nthRoot_nonneg {m : Nat} (hm : 1 ≤ m) {x : R} (hx : 0 ≤ x) : 0 ≤ nthRoot m x := by
  unfold nthRoot; simp only [hm, hx, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_nthRoot m hm x hx)).1

theorem nthRoot_pow {m : Nat} (hm : 1 ≤ m) {x : R} (hx : 0 ≤ x) : rpow (nthRoot m x) m = x := by
  unfold nthRoot; simp only [hm, hx, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_nthRoot m hm x hx)).2

theorem nthRoot_pos {m : Nat} (hm : 1 ≤ m) {x : R} (hx : 0 < x) : 0 < nthRoot m x := by
  rcases nthRoot_nonneg hm (le_of_lt hx) with hp | heq
  · exact hp
  · exfalso
    have hpow := nthRoot_pow hm (le_of_lt hx)
    rw [← heq] at hpow
    cases m with
    | zero => omega
    | succ k => rw [rpow_succ, mul_zero] at hpow; exact lt_irrefl 0 (hpow ▸ hx)

theorem nthRoot_unique {m : Nat} (hm : 1 ≤ m) {r s : R} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (heq : rpow r m = rpow s m) : r = s := by
  rcases le_total r s with h1 | h1
  · rcases h1 with hlt | heq'
    · exfalso; exact lt_irrefl _ (heq ▸ rpow_lt_rpow hr hlt hm)
    · exact heq'
  · rcases h1 with hlt | heq'
    · exfalso; exact lt_irrefl _ (heq ▸ rpow_lt_rpow hs hlt hm)
    · exact heq'.symm

theorem nthRoot_mul {m : Nat} (hm : 1 ≤ m) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nthRoot m (x * y) = nthRoot m x * nthRoot m y := by
  apply nthRoot_unique hm (nthRoot_nonneg hm (mul_nonneg hx hy))
    (mul_nonneg (nthRoot_nonneg hm hx) (nthRoot_nonneg hm hy))
  rw [nthRoot_pow hm (mul_nonneg hx hy), rpow_mul_base, nthRoot_pow hm hx, nthRoot_pow hm hy]

theorem nthRoot_le_nthRoot {m : Nat} (hm : 1 ≤ m) {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    nthRoot m x ≤ nthRoot m y := by
  rw [← not_lt]
  intro hlt
  have h1 := rpow_lt_rpow (nthRoot_nonneg hm (le_trans hx hxy)) hlt hm
  rw [nthRoot_pow hm hx, nthRoot_pow hm (le_trans hx hxy)] at h1
  exact lt_irrefl x (lt_of_le_of_lt hxy h1)

noncomputable def sqrt (x : R) : R := nthRoot 2 x
theorem sqrt_nonneg {x : R} (hx : 0 ≤ x) : 0 ≤ sqrt x := nthRoot_nonneg (by omega) hx
theorem sqrt_sq {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have := nthRoot_pow (m := 2) (by omega) hx
  simpa [sqrt, rpow, one_mul] using this

end R



open R


/-! ## Section 2: Completeness of R, Complex Numbers C, cexpI, pi, omega, m-th Roots -/

/-- Rational approximation to any real number within a given positive rational tolerance. -/
theorem R.exists_rat_approx (x : R) (ε : Rat) (hε : 0 < ε) :
    ∃ q : Rat, rabs (x - ofRat q) < ofRat ε := by
  rcases Quotient.exists_rep x with ⟨a, rfl⟩
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) (qdiv_pos hε (by decide))
  refine ⟨a.seq N, ?_⟩
  rw [rabs_lt_iff]
  constructor
  · -- -ofRat ε < mk a - ofRat (a.seq N)
    refine ⟨ε / 2, qdiv_pos hε (by decide), N, fun n hn => ?_⟩
    have hd := hN n N hn (Nat.le_refl N)
    rw [qabs_lt_iff] at hd
    show ε / 2 ≤ (a.seq n + -(a.seq N)) + -(-ε)
    grind
  · -- mk a - ofRat (a.seq N) < ofRat ε
    refine ⟨ε / 2, qdiv_pos hε (by decide), N, fun n hn => ?_⟩
    have hd := hN n N hn (Nat.le_refl N)
    rw [qabs_lt_iff] at hd
    show ε / 2 ≤ ε + -(a.seq n + -(a.seq N))
    grind

def IsCauchyR (s : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → rabs (s m - s n) < ε

def TendstoR (s : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → rabs (s n - L) < ε

theorem tendstoR_unique {s : Nat → R} {L1 L2 : R} (h1 : TendstoR s L1) (h2 : TendstoR s L2) : L1 = L2 := by
  apply Classical.byContradiction
  intro hne
  have hd : 0 < rabs (L1 - L2) := by
    rcases rabs_nonneg (L1 - L2) with hp | heq
    · exact hp
    · exfalso; apply hne
      have hsub := rabs_eq_zero.mp heq.symm
      calc L1 = (L1 - L2) + L2 := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
        _ = 0 + L2 := by rw [hsub]
        _ = L2 := zero_add L2
  have h2pos : (0 : R) < ofRat 2 := ofRat_lt_iff.mpr (by decide : (0 : Rat) < 2)
  have hhalf : 0 < rabs (L1 - L2) / ofRat 2 := div_pos hd h2pos
  obtain ⟨N1, hN1⟩ := h1 _ hhalf
  obtain ⟨N2, hN2⟩ := h2 _ hhalf
  let n := max N1 N2
  have p1 := hN1 n (Nat.le_max_left _ _)
  have p2 := hN2 n (Nat.le_max_right _ _)
  rw [rabs_sub_comm] at p1
  have htri := rabs_sub_le L1 (s n) L2
  have hsum := add_lt_add p1 p2
  have h2eq : rabs (L1 - L2) / ofRat 2 + rabs (L1 - L2) / ofRat 2 = rabs (L1 - L2) := by
    change rabs (L1 - L2) * inv (ofRat 2) + rabs (L1 - L2) * inv (ofRat 2) = rabs (L1 - L2)
    rw [← mul_add]
    have hinv2 : inv (ofRat 2) + inv (ofRat 2) = 1 := by
      have hne2 : (ofRat 2 : R) ≠ 0 := fun hc => lt_irrefl 0 (hc ▸ h2pos)
      have h2eq' : ofRat 2 = (1 : R) + 1 := by
        rw [show (2 : Rat) = 1 + 1 by grind]; exact ofRat_add 1 1
      calc inv (ofRat 2) + inv (ofRat 2) = (1 + 1) * inv (ofRat 2) := by rw [add_mul, one_mul]
        _ = ofRat 2 * inv (ofRat 2) := by rw [← h2eq']
        _ = 1 := mul_inv_cancel hne2
    rw [hinv2, mul_one]
  rw [h2eq] at hsum
  exact lt_irrefl _ (lt_of_le_of_lt htri hsum)

/-- Completeness of R: every Cauchy sequence in R converges to a limit in R. -/
theorem exists_lim_R {s : Nat → R} (hs : IsCauchyR s) : ∃ L : R, TendstoR s L := by
  have hq : ∀ n : Nat, ∃ q : Rat, rabs (s n - ofRat q) < ofRat (1 / ((n + 1 : Nat) : Rat)) :=
    fun n => R.exists_rat_approx (s n) (1 / ((n + 1 : Nat) : Rat))
      (qdiv_pos (by decide) (by exact_mod_cast Nat.succ_pos n))
  let qseq : Nat → Rat := fun n => Classical.choose (hq n)
  have hq_spec : ∀ n : Nat, rabs (s n - ofRat (qseq n)) < ofRat (1 / ((n + 1 : Nat) : Rat)) :=
    fun n => Classical.choose_spec (hq n)
  have hCauchyQ : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → qabs (qseq m - qseq n) < ε := by
    intro ε hε
    have h3pos : (0 : Rat) < 3 := by decide
    obtain ⟨N1, hN1⟩ := hs (ofRat (ε / 3)) (ofRat_lt_iff.mpr (qdiv_pos hε h3pos))
    obtain ⟨N2, hN2⟩ := rat_le_nat (3 / ε + 1)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsmn := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h1n : ∀ k : Nat, N2 ≤ k → (1 : Rat) / ((k + 1 : Nat) : Rat) < ε / 3 := by
      intro k hk
      have hk_gt : 3 / ε < ((k + 1 : Nat) : Rat) := by
        have hle : (N2 : Rat) ≤ (k : Rat) := by exact_mod_cast hk
        have hsucc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
        grind
      have hk_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos k
      have h1 : 3 < ε * ((k + 1 : Nat) : Rat) := by
        have := qmul_pos (show 0 < ((k + 1 : Nat) : Rat) - 3 / ε by grind) hε
        have hmul : (3 / ε) * ε = 3 := by rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
        grind
      have h2 := qmul_pos (show 0 < ε * ((k + 1 : Nat) : Rat) - 3 by grind) (qmul_pos (qinv_pos h3pos) (qinv_pos hk_pos))
      have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
      have p1 : (ε * ((k + 1 : Nat) : Rat)) * (3⁻¹ * ((k + 1 : Nat) : Rat)⁻¹) = ε / 3 := by
        have : (ε * ((k + 1 : Nat) : Rat)) * (3⁻¹ * ((k + 1 : Nat) : Rat)⁻¹) =
            (ε * 3⁻¹) * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel _ hk_ne, Rat.mul_one, ← Rat.div_def]
      have p2 : (3 : Rat) * (3⁻¹ * ((k + 1 : Nat) : Rat)⁻¹) = 1 / ((k + 1 : Nat) : Rat) := by
        rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (by decide), Rat.one_mul, Rat.div_def, Rat.one_mul]
      grind
    have hqm := lt_trans (hq_spec m) (ofRat_lt_iff.mpr (h1n m (Nat.le_trans (Nat.le_max_right _ _) hm)))
    have hqn := lt_trans (hq_spec n) (ofRat_lt_iff.mpr (h1n n (Nat.le_trans (Nat.le_max_right _ _) hn)))
    rw [rabs_sub_comm] at hqm
    have htri1 := rabs_sub_le (ofRat (qseq m)) (s m) (s n)
    have htri2 := rabs_sub_le (ofRat (qseq m)) (s n) (ofRat (qseq n))
    have htot : rabs (ofRat (qseq m) - ofRat (qseq n)) < ofRat ε := by
      have hsum : ofRat (ε / 3) + ofRat (ε / 3) + ofRat (ε / 3) = ofRat ε := by
        rw [← ofRat_add, ← ofRat_add]; congr 1; grind
      rw [← hsum]
      exact lt_of_le_of_lt htri2 (add_lt_add (lt_of_le_of_lt htri1 (add_lt_add hqm hsmn)) hqn)
    have hqeq : ofRat (qseq m) - ofRat (qseq n) = ofRat (qseq m - qseq n) := by
      rw [sub_eq_add_neg, ← ofRat_neg, ← ofRat_add]; congr 1; grind
    rw [hqeq] at htot
    rw [rabs_lt_iff] at htot
    rw [qabs_lt_iff]
    exact ⟨ofRat_lt_iff.mp (by rw [ofRat_neg]; exact htot.1), ofRat_lt_iff.mp htot.2⟩
  let cseq : CauchySeq := ⟨qseq, hCauchyQ⟩
  let L : R := mk cseq
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨qε, hqε⟩ := exists_rat_gt (inv ε)
  have hqε_pos : 0 < qε := ofRat_lt_iff.mp (lt_trans (inv_pos hε) hqε)
  have hε_gt : ofRat (qε⁻¹) < ε := by
    have h1 : ofRat (qε⁻¹) * ofRat qε = 1 := by rw [← ofRat_mul, Rat.inv_mul_cancel _ (by grind)]; rfl
    have h3 : inv ε * ofRat (qε⁻¹) < ofRat qε * ofRat (qε⁻¹) := by
      rw [mul_comm (inv ε), mul_comm (ofRat qε)]
      exact mul_lt_mul_of_pos_left hqε (ofRat_lt_iff.mpr (qinv_pos hqε_pos))
    rw [mul_comm (ofRat qε), h1] at h3
    have h4 := mul_lt_mul_of_pos_left h3 hε
    have hε_ne : ε ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hε)
    rw [mul_one, ← mul_assoc, mul_inv_cancel hε_ne, one_mul] at h4
    exact h4
  let δ : Rat := qε⁻¹ / 3
  have hδ_pos : 0 < δ := qdiv_pos (qinv_pos hqε_pos) (by decide)
  obtain ⟨N1, hN1⟩ := cseq.isCauchy δ hδ_pos
  obtain ⟨N2, hN2⟩ := rat_le_nat (1 / δ + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : rabs (s n - ofRat (qseq n)) < ofRat δ := by
    have hlt : (1 : Rat) / ((n + 1 : Nat) : Rat) < δ := by
      have hn_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos n
      have hgt : 1 / δ < ((n + 1 : Nat) : Rat) := by
        have hle : (N2 : Rat) ≤ (n : Rat) := by exact_mod_cast hn2
        have hsucc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
        grind
      have p1 : 1 < δ * ((n + 1 : Nat) : Rat) := by
        have := qmul_pos (show 0 < ((n + 1 : Nat) : Rat) - 1 / δ by grind) hδ_pos
        have hmul : (1 / δ) * δ = 1 := by rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ (by grind)]
        grind
      have p2 := qmul_pos (show 0 < δ * ((n + 1 : Nat) : Rat) - 1 by grind) (qinv_pos hn_pos)
      have hn_ne : ((n + 1 : Nat) : Rat) ≠ 0 := by grind
      have p3 : (δ * ((n + 1 : Nat) : Rat)) * ((n + 1 : Nat) : Rat)⁻¹ = δ := by
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hn_ne, Rat.mul_one]
      rw [Rat.div_def]; grind
    exact lt_trans (hq_spec n) (ofRat_lt_iff.mpr hlt)
  have h2 : rabs (ofRat (qseq n) - L) < ofRat (2 * δ) := by
    rw [rabs_lt_iff]
    constructor
    · refine ⟨δ, hδ_pos, N1, fun k hk => ?_⟩
      have hd := hN1 n k hn1 hk
      rw [qabs_lt_iff] at hd
      show δ ≤ (qseq n + -(qseq k)) + -( -(2 * δ) )
      grind
    · refine ⟨δ, hδ_pos, N1, fun k hk => ?_⟩
      have hd := hN1 n k hn1 hk
      rw [qabs_lt_iff] at hd
      show δ ≤ (2 * δ) + -(qseq n + -(qseq k))
      grind
  have htri := rabs_sub_le (s n) (ofRat (qseq n)) L
  have hsum : ofRat δ + ofRat (2 * δ) = ofRat (qε⁻¹) := by
    rw [← ofRat_add]; congr 1; grind
  exact lt_trans (lt_of_le_of_lt htri (by rw [← hsum]; exact add_lt_add h1 h2)) hε_gt

/-- Complex numbers over R. -/
structure C where
  re : R
  im : R

namespace C

def zero : C := ⟨0, 0⟩
def one : C := ⟨1, 0⟩
def I : C := ⟨0, 1⟩
def ofR (x : R) : C := ⟨x, 0⟩
def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
def sub (z w : C) : C := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : C) : C := ⟨z.re, -z.im⟩
def normSq (z : C) : R := z.re * z.re + z.im * z.im
noncomputable def cabs (z : C) : R := sqrt (normSq z)

instance : Zero C where zero := C.zero
instance : One C where one := C.one
instance : Add C where add := C.add
instance : Neg C where neg := C.neg
instance : Sub C where sub := C.sub
instance : Mul C where mul := C.mul

def cpow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => cpow z n * z

theorem ext {z w : C} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := mul_pos (neg_pos_iff.mpr h) (neg_pos_iff.mpr h)
    rw [neg_mul, mul_neg, neg_neg] at this; exact le_of_lt this
  · exact mul_nonneg (not_lt.mp h) (not_lt.mp h)

theorem normSq_nonneg (z : C) : 0 ≤ z.normSq := by
  have := add_le_add (sq_nonneg z.re) (sq_nonneg z.im); rwa [add_zero] at this

theorem normSq_eq_zero {z : C} : z.normSq = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre0 : z.re * z.re = 0 := by
      have hle : z.re * z.re ≤ 0 := by
        have := add_le_add_left (sq_nonneg z.im) (z.re * z.re)
        rw [add_zero] at this; exact le_trans this (by rw [← h]; exact R.le_refl _)
      exact le_antisymm hle (sq_nonneg z.re)
    have him0 : z.im * z.im = 0 := by
      have hle : z.im * z.im ≤ 0 := by
        have := add_le_add_left (sq_nonneg z.re) (z.im * z.im)
        rw [add_zero, add_comm] at this; exact le_trans this (by rw [← h]; exact R.le_refl _)
      exact le_antisymm hle (sq_nonneg z.im)
    have hre : z.re = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := mul_inv_cancel hne
      have h2 : z.re * z.re * inv z.re = 0 := by rw [hre0, zero_mul]
      rw [mul_assoc, h1, mul_one] at h2; exact hne h2
    have him : z.im = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := mul_inv_cancel hne
      have h2 : z.im * z.im * inv z.im = 0 := by rw [him0, zero_mul]
      rw [mul_assoc, h1, mul_one] at h2; exact hne h2
    exact ext hre him
  · intro h; subst h; show (0 : R) * 0 + 0 * 0 = 0; rw [zero_mul, add_zero]

noncomputable def inv (z : C) : C := ⟨z.re * R.inv z.normSq, -z.im * R.inv z.normSq⟩
noncomputable def div (z w : C) : C := z * inv w
noncomputable instance : Div C where div := C.div

theorem add_comm (z w : C) : z + w = w + z :=
  ext (R.add_comm _ _) (R.add_comm _ _)

theorem add_assoc (a b c : C) : (a + b) + c = a + (b + c) :=
  ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem zero_add (z : C) : 0 + z = z :=
  ext (R.zero_add _) (R.zero_add _)

theorem add_zero (z : C) : z + 0 = z :=
  ext (R.add_zero _) (R.add_zero _)

theorem add_neg_cancel (z : C) : z + (-z) = 0 :=
  ext (R.add_neg_cancel _) (R.add_neg_cancel _)

theorem sub_eq_add_neg (z w : C) : z - w = z + (-w) := rfl

theorem mul_comm (z w : C) : z * w = w * z := by
  apply ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [R.mul_comm z.re w.re, R.mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [R.mul_comm z.re w.im, R.mul_comm z.im w.re, R.add_comm]

theorem mul_assoc (a b c : C) : (a * b) * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.neg_add, R.mul_assoc]
    -- Rearrange 4 terms
    have h1 : a.re * (b.re * c.re) + -(a.im * (b.im * c.re)) + (-(a.re * (b.im * c.im)) + -(a.im * (b.re * c.im))) =
        a.re * (b.re * c.re) + -(a.re * (b.im * c.im)) + (-(a.im * (b.re * c.im)) + -(a.im * (b.im * c.re))) := by
      rw [R.add_assoc, ← R.add_assoc (-(a.im * (b.im * c.re))), R.add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
          R.add_assoc (-(a.re * (b.im * c.im))), ← R.add_assoc, R.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
    exact h1
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.mul_assoc]
    rw [R.add_assoc, ← R.add_assoc (-(a.im * (b.im * c.im))), R.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        R.add_assoc (a.re * (b.im * c.re)), ← R.add_assoc, R.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

theorem one_mul (z : C) : 1 * z = z := by
  apply ext
  · show 1 * z.re - 0 * z.im = z.re
    rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · show 1 * z.im + 0 * z.re = z.im
    rw [R.one_mul, R.zero_mul, R.add_zero]

theorem mul_one (z : C) : z * 1 = z := by rw [mul_comm, one_mul]
theorem zero_mul (z : C) : 0 * z = 0 := by
  apply ext
  · show (0 : R) * z.re - 0 * z.im = 0; rw [R.zero_mul, R.zero_mul, R.sub_self]
  · show (0 : R) * z.im + 0 * z.re = 0; rw [R.zero_mul, R.zero_mul, R.add_zero]
theorem mul_zero (z : C) : z * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [R.sub_eq_add_neg, R.mul_add, R.neg_add]
    rw [R.add_assoc, ← R.add_assoc (a.re * c.re), R.add_comm (a.re * c.re) (-(a.im * b.im)),
        R.add_assoc (-(a.im * b.im)), ← R.add_assoc]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [R.mul_add]
    rw [R.add_assoc, ← R.add_assoc (a.re * c.im), R.add_comm (a.re * c.im) (a.im * b.re),
        R.add_assoc (a.im * b.re), ← R.add_assoc]

theorem add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {z : C} (hz : z ≠ 0) : z * inv z = 1 := by
  have hns : z.normSq ≠ 0 := fun hc => hz (normSq_eq_zero.mp hc)
  apply ext
  · show z.re * (z.re * R.inv z.normSq) - z.im * (-z.im * R.inv z.normSq) = 1
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.sub_eq_add_neg, R.neg_mul, R.neg_neg, ← R.add_mul]
    exact R.mul_inv_cancel hns
  · show z.re * (-z.im * R.inv z.normSq) + z.im * (z.re * R.inv z.normSq) = 0
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.mul_comm z.im z.re, R.neg_mul, R.neg_add_cancel]

theorem normSq_mul (z w : C) : (z * w).normSq = z.normSq * w.normSq := by
  show (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
      (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  -- Expand both sides
  have h1 : ∀ a b : R, (a - b) * (a - b) = a * a - (a * b + a * b) + b * b := by
    intro a b
    rw [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_add, R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg, R.mul_comm b a]
    rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc, R.add_assoc, ← R.add_assoc (-(a * b)) (-(a * b)) (b * b)]
  have h2 : ∀ a b : R, (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by
    intro a b
    rw [R.add_mul, R.mul_add, R.mul_add, R.mul_comm b a, R.add_assoc, R.add_assoc, ← R.add_assoc (a * b) (a * b) (b * b)]
  rw [h1, h2]
  have hcross : (z.re * w.re) * (z.im * w.im) = (z.re * w.im) * (z.im * w.re) := by
    calc z.re * w.re * (z.im * w.im) = z.re * (w.re * z.im) * w.im := by rw [R.mul_assoc, ← R.mul_assoc w.re z.im w.im, ← R.mul_assoc]
      _ = z.re * (z.im * w.re) * w.im := by rw [R.mul_comm w.re z.im]
      _ = z.re * w.im * (z.im * w.re) := by rw [R.mul_assoc, R.mul_comm (z.im * w.re) w.im, ← R.mul_assoc]
  rw [hcross]
  have hcancel : ∀ p q r s t : R, (p - t + q) + (r + t + s) = (p + r) + (s + q) := by
    intro p q r s t
    rw [R.sub_eq_add_neg]
    calc p + -t + q + (r + t + s)
        = (p + q + r + s) + (-t + t) := by
          rw [R.add_assoc p (-t) q, R.add_comm (-t) q, ← R.add_assoc p q (-t)]
          rw [R.add_assoc r t s, R.add_comm t s, ← R.add_assoc r s t]
          rw [R.add_assoc (p + q) (-t) (r + s + t)]
          rw [← R.add_assoc (-t) (r + s) t, R.add_comm (-t) (r + s), R.add_assoc (r + s) (-t) t]
          rw [← R.add_assoc (p + q) (r + s) (-t + t), ← R.add_assoc (p + q) r s]
      _ = p + q + r + s := by rw [R.neg_add_cancel, R.add_zero]
      _ = (p + r) + (s + q) := by
          rw [R.add_assoc p q r, R.add_comm q r, ← R.add_assoc p r q, R.add_assoc (p + r) q s, R.add_comm q s]
  rw [hcancel]
  have hsqmul : ∀ a b : R, a * b * (a * b) = (a * a) * (b * b) := by
    intro a b
    calc a * b * (a * b) = a * (b * a) * b := by rw [R.mul_assoc, ← R.mul_assoc b a b, ← R.mul_assoc]
      _ = a * (a * b) * b := by rw [R.mul_comm b a]
      _ = a * a * (b * b) := by rw [← R.mul_assoc a a b, R.mul_assoc (a * a) b b]
  rw [hsqmul, hsqmul, hsqmul, hsqmul, ← R.mul_add, ← R.mul_add, ← R.add_mul]

theorem cabs_nonneg (z : C) : 0 ≤ cabs z := sqrt_nonneg (normSq_nonneg z)
theorem cabs_sq (z : C) : cabs z * cabs z = z.normSq := sqrt_sq (normSq_nonneg z)

theorem cabs_mul (z w : C) : cabs (z * w) = cabs z * cabs w := by
  unfold cabs sqrt
  rw [normSq_mul, nthRoot_mul (by omega) (normSq_nonneg z) (normSq_nonneg w)]

theorem cabs_zero : cabs 0 = 0 := by
  apply nthRoot_unique (m := 2) (by omega) (cabs_nonneg 0) (R.le_refl 0)
  have h1 : rpow (cabs 0) 2 = (0 : C).normSq := nthRoot_pow (by omega) (normSq_nonneg 0)
  rw [h1, normSq_eq_zero.mpr rfl]; simp [rpow, R.mul_zero]

theorem cabs_one : cabs 1 = 1 := by
  apply nthRoot_unique (m := 2) (by omega) (cabs_nonneg 1) (le_of_lt zero_lt_one)
  have h1 : rpow (cabs 1) 2 = (1 : C).normSq := nthRoot_pow (by omega) (normSq_nonneg 1)
  rw [h1]; show (1 : R) * 1 + 0 * 0 = rpow 1 2
  simp [rpow, R.one_mul, R.zero_mul, R.add_zero]

theorem cabs_eq_zero {z : C} : cabs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq := cabs_sq z
    rw [h, R.zero_mul] at hsq
    exact normSq_eq_zero.mp hsq.symm
  · intro h; subst h; exact cabs_zero

theorem cabs_pos {z : C} (hz : z ≠ 0) : 0 < cabs z := by
  rcases cabs_nonneg z with hp | heq
  · exact hp
  · exfalso; exact hz (cabs_eq_zero.mp heq.symm)

theorem rabs_re_le_cabs (z : C) : rabs z.re ≤ cabs z := by
  rw [← not_lt]; intro hlt
  have hsq : cabs z * cabs z < rabs z.re * rabs z.re := by
    have := rpow_lt_rpow (cabs_nonneg z) hlt (n := 2) (by omega)
    simpa [rpow, R.one_mul] using this
  rw [cabs_sq, ← rabs_mul, rabs_of_nonneg (sq_nonneg z.re)] at hsq
  have hle : z.re * z.re ≤ z.normSq := by
    show z.re * z.re ≤ z.re * z.re + z.im * z.im
    have := add_le_add_left (sq_nonneg z.im) (z.re * z.re); rwa [R.add_zero] at this
  exact lt_irrefl _ (lt_of_lt_of_le hsq hle)

theorem rabs_im_le_cabs (z : C) : rabs z.im ≤ cabs z := by
  rw [← not_lt]; intro hlt
  have hsq : cabs z * cabs z < rabs z.im * rabs z.im := by
    have := rpow_lt_rpow (cabs_nonneg z) hlt (n := 2) (by omega)
    simpa [rpow, R.one_mul] using this
  rw [cabs_sq, ← rabs_mul, rabs_of_nonneg (sq_nonneg z.im)] at hsq
  have hle : z.im * z.im ≤ z.normSq := by
    show z.im * z.im ≤ z.re * z.re + z.im * z.im
    have := add_le_add_left (sq_nonneg z.re) (z.im * z.im); rwa [R.add_zero, R.add_comm] at this
  exact lt_irrefl _ (lt_of_lt_of_le hsq hle)

theorem cabs_add_le (z w : C) : cabs (z + w) ≤ cabs z + cabs w := by
  -- Compare squares: |z+w|^2 <= (|z| + |w|)^2 <=> z.re*w.re + z.im*w.im <= |z|*|w|
  rw [← not_lt]; intro hlt
  have hnn : 0 ≤ cabs z + cabs w := by
    have := R.add_le_add (cabs_nonneg z) (cabs_nonneg w); rwa [R.add_zero] at this
  have hsq : (cabs z + cabs w) * (cabs z + cabs w) < cabs (z + w) * cabs (z + w) := by
    have := rpow_lt_rpow hnn hlt (n := 2) (by omega)
    simpa [rpow, R.one_mul] using this
  rw [cabs_sq] at hsq
  have hcs : z.re * w.re + z.im * w.im ≤ cabs z * cabs w := by
    -- (z.re*w.re + z.im*w.im)^2 <= (z.re^2 + z.im^2)*(w.re^2 + w.im^2) = (|z|*|w|)^2
    have hdiff : (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) ≥ 0 := sq_nonneg _
    have hlag : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) +
        (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) = z.normSq * w.normSq := by
      have := normSq_mul z (conj w)
      -- normSq (z * conj w) = (z.re*w.re + z.im*w.im)^2 + (z.im*w.re - z.re*w.im)^2
      have hconj_ns : (conj w).normSq = w.normSq := by
        show w.re * w.re + (-w.im) * (-w.im) = w.re * w.re + w.im * w.im
        rw [R.neg_mul, R.mul_neg, R.neg_neg]
      rw [hconj_ns] at this
      have hre_eq : (z * conj w).re = z.re * w.re + z.im * w.im := by
        show z.re * w.re - z.im * (-w.im) = z.re * w.re + z.im * w.im
        rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
      have him_eq : (z * conj w).im * (z * conj w).im = (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := by
        have hneg : (z * conj w).im = -(z.re * w.im - z.im * w.re) := by
          show z.re * (-w.im) + z.im * w.re = -(z.re * w.im - z.im * w.re)
          rw [R.mul_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
        rw [hneg, R.neg_mul, R.mul_neg, R.neg_neg]
      show (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) +
          (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) = z.normSq * w.normSq
      rw [← hre_eq, ← him_eq]; exact this
    have hsq_le : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤
        (cabs z * cabs w) * (cabs z * cabs w) := by
      have hprod : (cabs z * cabs w) * (cabs z * cabs w) = z.normSq * w.normSq := by
        rw [← cabs_mul, cabs_sq, normSq_mul]
      rw [hprod, ← hlag]
      have := add_le_add_left hdiff ((z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im))
      rwa [R.add_zero] at this
    by_cases hneg : z.re * w.re + z.im * w.im < 0
    · exact le_trans (le_of_lt hneg) (mul_nonneg (cabs_nonneg z) (cabs_nonneg w))
    · rw [← not_lt]; intro hgt
      have hsq_lt := rpow_lt_rpow (mul_nonneg (cabs_nonneg z) (cabs_nonneg w)) hgt (n := 2) (by omega)
      simp only [rpow, R.one_mul] at hsq_lt
      exact lt_irrefl _ (lt_of_lt_of_le hsq_lt hsq_le)
  have hexp_lhs : (cabs z + cabs w) * (cabs z + cabs w) =
      z.normSq + w.normSq + (cabs z * cabs w + cabs z * cabs w) := by
    rw [R.add_mul, R.mul_add, R.mul_add, cabs_sq, cabs_sq, R.mul_comm (cabs w) (cabs z)]
    rw [R.add_assoc, ← R.add_assoc (cabs z * cabs w) (cabs z * cabs w) w.normSq,
        R.add_comm (cabs z * cabs w + cabs z * cabs w) w.normSq, ← R.add_assoc]
  have hexp_rhs : (z + w).normSq =
      z.normSq + w.normSq + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
    show (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) =
        (z.re * z.re + z.im * z.im) + (w.re * w.re + w.im * w.im) +
        ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im))
    have hsq2 : ∀ a b : R, (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := by
      intro a b
      rw [R.add_mul, R.mul_add, R.mul_add, R.mul_comm b a]
      rw [R.add_assoc, ← R.add_assoc (a * b) (a * b) (b * b), R.add_comm (a * b + a * b) (b * b), ← R.add_assoc]
    rw [hsq2 z.re w.re, hsq2 z.im w.im]
    have hrearr : ∀ A B E C1 D F : R, (A + B + (E + E)) + (C1 + D + (F + F)) = (A + C1) + (B + D) + ((E + F) + (E + F)) := by
      intro A B E C1 D F
      have p1 : (A + B) + (C1 + D) = (A + C1) + (B + D) := by
        rw [R.add_assoc, ← R.add_assoc B C1 D, R.add_comm B C1, R.add_assoc C1 B D, ← R.add_assoc]
      have p2 : (E + E) + (F + F) = (E + F) + (E + F) := by
        rw [R.add_assoc, ← R.add_assoc E F F, R.add_comm E F, R.add_assoc F E F, ← R.add_assoc, R.add_comm E F]
      rw [← p1, ← p2]
      rw [R.add_assoc (A + B) (E + E), ← R.add_assoc (E + E) (C1 + D) (F + F),
          R.add_comm (E + E) (C1 + D), R.add_assoc (C1 + D) (E + E) (F + F), ← R.add_assoc]
    exact hrearr _ _ _ _ _ _
  rw [hexp_lhs, hexp_rhs] at hsq
  have hle_rhs : z.normSq + w.normSq + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) ≤
      z.normSq + w.normSq + (cabs z * cabs w + cabs z * cabs w) :=
    R.add_le_add_left (R.add_le_add hcs hcs) _
  exact lt_irrefl _ (lt_of_lt_of_le hsq hle_rhs)

theorem cabs_neg (z : C) : cabs (-z) = cabs z := by
  unfold cabs normSq
  show sqrt ((-z.re) * (-z.re) + (-z.im) * (-z.im)) = sqrt (z.re * z.re + z.im * z.im)
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]

theorem cabs_conj (z : C) : cabs (conj z) = cabs z := by
  unfold cabs normSq
  show sqrt (z.re * z.re + (-z.im) * (-z.im)) = sqrt (z.re * z.re + z.im * z.im)
  rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem cabs_cpow (z : C) (n : Nat) : cabs (cpow z n) = rpow (cabs z) n := by
  induction n with
  | zero => exact cabs_one
  | succ n ih => rw [cpow, cabs_mul, ih, rpow_succ]

theorem cpow_add (z : C) (a b : Nat) : cpow z (a + b) = cpow z a * cpow z b := by
  induction b with
  | zero => simp [cpow, mul_one]
  | succ b ih => rw [Nat.add_succ, cpow, ih, cpow, mul_assoc]

theorem cpow_mul (z : C) (a b : Nat) : cpow z (a * b) = cpow (cpow z a) b := by
  induction b with
  | zero => simp [cpow]
  | succ b ih => rw [Nat.mul_succ, cpow_add, ih, cpow]

theorem cpow_mul_base (z w : C) (n : Nat) : cpow (z * w) n = cpow z n * cpow w n := by
  induction n with
  | zero => simp [cpow, mul_one]
  | succ n ih =>
    rw [cpow, ih, cpow, cpow]
    calc cpow z n * cpow w n * (z * w)
        = cpow z n * (cpow w n * z) * w := by rw [mul_assoc, ← mul_assoc (cpow w n) z w, ← mul_assoc]
      _ = cpow z n * (z * cpow w n) * w := by rw [mul_comm (cpow w n) z]
      _ = (cpow z n * z) * (cpow w n * w) := by rw [← mul_assoc (cpow z n) z (cpow w n), mul_assoc (cpow z n * z) (cpow w n) w]

theorem cabs_ofR (x : R) : cabs (ofR x) = rabs x := by
  apply nthRoot_unique (m := 2) (by omega) (cabs_nonneg _) (rabs_nonneg x)
  have h1 : rpow (cabs (ofR x)) 2 = (ofR x).normSq := nthRoot_pow (by omega) (normSq_nonneg _)
  rw [h1]; show x * x + 0 * 0 = rpow (rabs x) 2
  rw [R.zero_mul, R.add_zero, rpow, rpow, rpow_zero, R.one_mul, ← rabs_mul, rabs_of_nonneg (sq_nonneg x)]

theorem cabs_I : cabs I = 1 := by
  apply nthRoot_unique (m := 2) (by omega) (cabs_nonneg _) (le_of_lt zero_lt_one)
  have h1 : rpow (cabs I) 2 = I.normSq := nthRoot_pow (by omega) (normSq_nonneg _)
  rw [h1]; show (0 : R) * 0 + 1 * 1 = rpow 1 2
  simp [rpow, R.zero_mul, R.one_mul, R.zero_add]

theorem mul_conj (z : C) : z * conj z = ofR z.normSq := by
  apply ext
  · show z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
  · show z.re * (-z.im) + z.im * z.re = 0
    rw [R.mul_neg, R.mul_comm z.im z.re, R.neg_add_cancel]

end C



open C


/-! ## Section 2b: Complex Exponential cexpI, pi/2, Primitive Roots omega_m, and Complex m-th Roots -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_ge_pow2 (n : Nat) : 2 ^ n ≤ 2 * fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold fact
    rw [Nat.pow_succ]
    have h1 : 2 ≤ n + 1 ∨ n = 0 := by omega
    rcases h1 with hge | rfl
    · have : 2 * fact n * 2 ≤ 2 * ((n + 1) * fact n) := by
        have p1 : 2 * fact n ≤ (n + 1) * fact n := Nat.mul_le_mul_right (fact n) hge
        omega
      omega
    · decide

noncomputable def invFact (n : Nat) : R := R.inv (ofNat (fact n))

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [ofNat_succ]
    have hk0 : (0 : R) ≤ ofNat k := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le k)
    have h1 := add_lt_add_right zero_lt_one (ofNat k)
    rw [R.zero_add] at h1; rw [R.add_comm]
    exact lt_of_le_of_lt hk0 h1

theorem invFact_pos (n : Nat) : (0 : R) < invFact n := inv_pos (ofNat_pos (fact_pos n))

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  unfold ofNat; rw [← ofRat_mul]; congr 1; grind

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  unfold ofNat; rw [← ofRat_add]; congr 1; grind

theorem inv_mul_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : R.inv (a * b) = R.inv b * R.inv a := by
  have hab : a * b ≠ 0 := fun hc => by
    have h1 : R.inv a * (a * b) = 0 := by rw [hc, R.mul_zero]
    rw [← R.mul_assoc, R.inv_mul_cancel ha, R.one_mul] at h1; exact hb h1
  have hmul : (a * b) * (R.inv b * R.inv a) = 1 := by
    calc (a * b) * (R.inv b * R.inv a) = a * (b * R.inv b) * R.inv a := by
          rw [R.mul_assoc, ← R.mul_assoc b (R.inv b) (R.inv a), ← R.mul_assoc]
      _ = a * 1 * R.inv a := by rw [R.mul_inv_cancel hb]
      _ = a * R.inv a := by rw [R.mul_one]
      _ = 1 := R.mul_inv_cancel ha
  calc R.inv (a * b) = R.inv (a * b) * 1 := (R.mul_one _).symm
    _ = R.inv (a * b) * ((a * b) * (R.inv b * R.inv a)) := by rw [hmul]
    _ = (R.inv (a * b) * (a * b)) * (R.inv b * R.inv a) := by rw [← R.mul_assoc]
    _ = 1 * (R.inv b * R.inv a) := by rw [R.inv_mul_cancel hab]
    _ = R.inv b * R.inv a := R.one_mul _

theorem ne_zero_of_pos {x : R} (hx : 0 < x) : x ≠ 0 := fun hc => lt_irrefl 0 (hc ▸ hx)

theorem ofNat_two_eq : ofNat 2 = (1 : R) + 1 := by
  rw [ofNat_succ, ofNat_succ]; have h0 : ofNat 0 = (0 : R) := rfl; rw [h0, R.zero_add]

theorem half_add_half (ε : R) : ε / ofNat 2 + ε / ofNat 2 = ε := by
  change ε * R.inv (ofNat 2) + ε * R.inv (ofNat 2) = ε
  rw [← R.mul_add]
  have hne2 : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
  have hinv : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
    calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
      _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
      _ = 1 := R.mul_inv_cancel hne2
  rw [hinv, R.mul_one]

theorem invFact_succ (n : Nat) : invFact (n + 1) = invFact n * R.inv (ofNat (n + 1)) := by
  show R.inv (ofNat ((n + 1) * fact n)) = R.inv (ofNat (fact n)) * R.inv (ofNat (n + 1))
  rw [ofNat_mul, inv_mul_eq (ne_zero_of_pos (ofNat_pos (Nat.succ_pos n))) (ne_zero_of_pos (ofNat_pos (fact_pos n)))]

/-- Partial sum of sum_{k=0}^N (I * x)^k / k!. -/
noncomputable def expISum (x : R) : Nat → C
  | 0 => 1
  | n + 1 => expISum x n + ofR (invFact (n + 1)) * cpow (I * ofR x) (n + 1)

theorem cabs_expI_term (x : R) (k : Nat) :
    cabs (ofR (invFact k) * cpow (I * ofR x) k) = invFact k * rpow (rabs x) k := by
  rw [cabs_mul, cabs_ofR, rabs_of_nonneg (le_of_lt (invFact_pos k)), cabs_cpow, cabs_mul, cabs_I, R.one_mul, cabs_ofR]

/-- For k >= K and |x| <= K/2, the k-th term decays by at least 1/2 at each step. -/
theorem expI_term_step (x : R) (K : Nat) (hK : rabs x * ofNat 2 ≤ ofNat K) (k : Nat) (hk : K ≤ k) :
    invFact (k + 1) * rpow (rabs x) (k + 1) ≤ (invFact k * rpow (rabs x) k) * R.inv (ofNat 2) := by
  rw [invFact_succ, rpow_succ]
  have h1 : invFact k * R.inv (ofNat (k + 1)) * (rpow (rabs x) k * rabs x) =
      (invFact k * rpow (rabs x) k) * (rabs x * R.inv (ofNat (k + 1))) := by
    calc invFact k * R.inv (ofNat (k + 1)) * (rpow (rabs x) k * rabs x)
        = invFact k * (R.inv (ofNat (k + 1)) * rpow (rabs x) k) * rabs x := by
          rw [R.mul_assoc, ← R.mul_assoc (R.inv (ofNat (k + 1))), ← R.mul_assoc]
      _ = invFact k * (rpow (rabs x) k * R.inv (ofNat (k + 1))) * rabs x := by
          rw [R.mul_comm (R.inv (ofNat (k + 1))) (rpow (rabs x) k)]
      _ = (invFact k * rpow (rabs x) k) * (rabs x * R.inv (ofNat (k + 1))) := by
          rw [← R.mul_assoc (invFact k), R.mul_assoc (invFact k * rpow (rabs x) k), R.mul_comm (R.inv (ofNat (k + 1))) (rabs x)]
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (invFact_pos k)) (rpow_nonneg (rabs_nonneg x) k))
  -- Need: |x| / (k+1) <= 1/2, i.e. |x| * 2 <= k+1
  have hle : rabs x * ofNat 2 ≤ ofNat (k + 1) := by
    have hk_le : ofNat K ≤ ofNat (k + 1) := ofRat_le_iff.mpr (by exact_mod_cast (by omega : K ≤ k + 1))
    exact le_trans hK hk_le
  have hk1_pos : (0 : R) < ofNat (k + 1) := ofNat_pos (Nat.succ_pos k)
  have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide)
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (le_of_lt (inv_pos hk1_pos)) (le_of_lt (inv_pos h2_pos)))
  have hne1 : ofNat (k + 1) ≠ 0 := fun hc => lt_irrefl 0 (hc ▸ hk1_pos)
  have hne2 : ofNat 2 ≠ 0 := fun hc => lt_irrefl 0 (hc ▸ h2_pos)
  have p1 : (rabs x * ofNat 2) * (R.inv (ofNat (k + 1)) * R.inv (ofNat 2)) = rabs x * R.inv (ofNat (k + 1)) := by
    calc rabs x * ofNat 2 * (R.inv (ofNat (k + 1)) * R.inv (ofNat 2))
        = (rabs x * R.inv (ofNat (k + 1))) * (ofNat 2 * R.inv (ofNat 2)) := by
          rw [R.mul_assoc, ← R.mul_assoc (ofNat 2), R.mul_comm (ofNat 2) (R.inv (ofNat (k + 1))),
              R.mul_assoc (R.inv (ofNat (k + 1))), ← R.mul_assoc]
      _ = rabs x * R.inv (ofNat (k + 1)) := by rw [R.mul_inv_cancel hne2, R.mul_one]
  have p2 : ofNat (k + 1) * (R.inv (ofNat (k + 1)) * R.inv (ofNat 2)) = R.inv (ofNat 2) := by
    rw [← R.mul_assoc, R.mul_inv_cancel hne1, R.one_mul]
  rwa [p1, p2] at hmul

/-- Geometric tail bound for expISum: for n >= m >= K (with 2|x| <= K),
    |expISum x n - expISum x m| <= 2 * invFact (m+1) * |x|^{m+1}. -/
theorem expISum_tail_bound (x : R) (K : Nat) (hK : rabs x * ofNat 2 ≤ ofNat K) :
    ∀ m d : Nat, K ≤ m →
      cabs (expISum x (m + d) - expISum x m) ≤
        ofNat 2 * (invFact (m + 1) * rpow (rabs x) (m + 1)) * (1 - rpow (R.inv (ofNat 2)) d) := by
  intro m d hm
  induction d with
  | zero =>
    rw [Nat.add_zero, C.sub_eq_add_neg, C.add_neg_cancel, cabs_zero, rpow_zero, R.sub_self, R.mul_zero]
    exact R.le_refl 0
  | succ d ih =>
    have hsplit : expISum x (m + (d + 1)) - expISum x m =
        (expISum x (m + d) - expISum x m) + ofR (invFact (m + d + 1)) * cpow (I * ofR x) (m + d + 1) := by
      have hsucc : expISum x (m + (d + 1)) = expISum x (m + d) + ofR (invFact (m + d + 1)) * cpow (I * ofR x) (m + d + 1) := by
        rw [Nat.add_succ]; rfl
      rw [hsucc, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, C.add_comm (ofR _ * cpow _ _) (-expISum x m), ← C.add_assoc]
    rw [hsplit]
    have htri := cabs_add_le (expISum x (m + d) - expISum x m) (ofR (invFact (m + d + 1)) * cpow (I * ofR x) (m + d + 1))
    rw [cabs_expI_term] at htri
    have hterm : invFact (m + d + 1) * rpow (rabs x) (m + d + 1) ≤
        (invFact (m + 1) * rpow (rabs x) (m + 1)) * rpow (R.inv (ofNat 2)) d := by
      clear htri hsplit ih
      induction d with
      | zero => rw [Nat.add_zero, rpow_zero, R.mul_one]; exact R.le_refl _
      | succ d' ih' =>
        have hstep := expI_term_step x K hK (m + d' + 1) (by omega)
        have h1 : m + (d' + 1) + 1 = (m + d' + 1) + 1 := by omega
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right ih' (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2))))
        rw [R.mul_assoc (invFact (m + 1) * rpow (rabs x) (m + 1)), ← rpow_succ] at h2
        exact le_trans hstep h2
    have hsum := R.add_le_add ih hterm
    have halg : ∀ T p : R, ofNat 2 * T * (1 - p) + T * p = ofNat 2 * T * (1 - p * R.inv (ofNat 2)) := by
      intro T p
      have hhalf : ofNat 2 * R.inv (ofNat 2) = 1 := R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2)))
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_add, R.mul_one, R.mul_neg, R.mul_neg]
      have hp1 : ofNat 2 * T * (p * R.inv (ofNat 2)) = T * p := by
        calc ofNat 2 * T * (p * R.inv (ofNat 2))
            = (T * p) * (ofNat 2 * R.inv (ofNat 2)) := by
              rw [R.mul_comm (ofNat 2) T, R.mul_assoc T (ofNat 2), ← R.mul_assoc (ofNat 2) p,
                  R.mul_comm (ofNat 2) p, R.mul_assoc p (ofNat 2), ← R.mul_assoc T p]
          _ = T * p := by rw [hhalf, R.mul_one]
      rw [hp1]
      have h2T : ofNat 2 * T * p = T * p + T * p := by
        rw [ofNat_two_eq, R.add_mul, R.one_mul, R.add_mul]
      rw [h2T, R.neg_add, R.add_assoc, R.add_assoc, R.neg_add_cancel, R.add_zero]
    rw [rpow_succ (R.inv (ofNat 2)) d, ← halg]
    exact le_trans htri hsum

/-- Simpler geometric tail bound: |expISum x n - expISum x m| <= 2 * invFact (m+1) * |x|^{m+1}. -/
theorem expISum_diff_le (x : R) (K : Nat) (hK : rabs x * ofNat 2 ≤ ofNat K) (m n : Nat) (hm : K ≤ m) (hmn : m ≤ n) :
    cabs (expISum x n - expISum x m) ≤ ofNat 2 * (invFact (m + 1) * rpow (rabs x) (m + 1)) := by
  have heq : n = m + (n - m) := by omega
  rw [heq]
  have h1 := expISum_tail_bound x K hK m (n - m) hm
  have h2 : 1 - rpow (R.inv (ofNat 2)) (n - m) ≤ 1 := by
    have hnn := rpow_nonneg (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2)))) (n - m)
    rw [R.sub_eq_add_neg]
    have := add_le_add_left (neg_le_neg hnn) 1
    rwa [R.neg_zero, R.add_zero] at this
  have hnn_T : 0 ≤ ofNat 2 * (invFact (m + 1) * rpow (rabs x) (m + 1)) :=
    mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2)))
      (mul_nonneg (le_of_lt (invFact_pos _)) (rpow_nonneg (rabs_nonneg x) _))
  have h3 := mul_le_mul_of_nonneg_left h2 hnn_T
  rw [R.mul_one] at h3
  exact le_trans h1 h3

/-- For any x, the terms invFact m * |x|^m tend to 0. -/
theorem expI_term_small (x : R) (ε : R) (hε : 0 < ε) :
    ∃ M : Nat, rabs x * ofNat 2 ≤ ofNat M ∧ ofNat 2 * (invFact (M + 1) * rpow (rabs x) (M + 1)) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (rabs x * ofNat 2)
  have hK_le : rabs x * ofNat 2 ≤ ofNat K := le_of_lt hK
  -- At M = K + d, term(K + d + 1) <= term(K + 1) * (1/2)^d
  let T0 : R := ofNat 2 * (invFact (K + 1) * rpow (rabs x) (K + 1))
  obtain ⟨d, hd⟩ := exists_nat_gt (T0 / ε + 1)
  refine ⟨K + d, le_trans hK_le (ofRat_le_iff.mpr (by exact_mod_cast Nat.le_add_right K d)), ?_⟩
  have hdecay : ∀ d' : Nat, invFact (K + d' + 1) * rpow (rabs x) (K + d' + 1) ≤
      (invFact (K + 1) * rpow (rabs x) (K + 1)) * rpow (R.inv (ofNat 2)) d' := by
    intro d'
    induction d' with
    | zero => rw [Nat.add_zero, rpow_zero, R.mul_one]; exact R.le_refl _
    | succ d' ih' =>
      have hstep := expI_term_step x K hK_le (K + d' + 1) (by omega)
      have h1 : K + (d' + 1) + 1 = (K + d' + 1) + 1 := by omega
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right ih' (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2))))
      rw [R.mul_assoc (invFact (K + 1) * rpow (rabs x) (K + 1)), ← rpow_succ] at h2
      exact le_trans hstep h2
  have h1 : ofNat 2 * (invFact (K + d + 1) * rpow (rabs x) (K + d + 1)) ≤ T0 * rpow (R.inv (ofNat 2)) d := by
    have := mul_le_mul_of_nonneg_left (hdecay d) (le_of_lt (ofNat_pos (by decide : 0 < 2)))
    rw [← R.mul_assoc (ofNat 2) (invFact (K + 1) * rpow (rabs x) (K + 1))] at this
    exact this
  have hpow2 : ∀ d' : Nat, rpow (R.inv (ofNat 2)) d' = R.inv (ofNat (2 ^ d')) := by
    intro d'
    induction d' with
    | zero =>
      rw [rpow_zero, Nat.pow_zero]
      have h1' : ofNat 1 = (1 : R) := rfl
      rw [h1']
      calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
        _ = R.inv 1 := R.one_mul _
    | succ d' ih' =>
      rw [rpow_succ, ih', Nat.pow_succ, ofNat_mul,
          inv_mul_eq (ne_zero_of_pos (ofNat_pos (Nat.two_pow_pos d'))) (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))),
          R.mul_comm]
  rw [hpow2 d] at h1
  have h2d_gt : T0 / ε < ofNat (2 ^ d) := by
    have hlt1 : T0 / ε < T0 / ε + 1 := by
      have := add_lt_add_left zero_lt_one (T0 / ε); rwa [R.add_zero] at this
    have hlt2 : ofNat d < ofNat (2 ^ d) := ofRat_lt_iff.mpr (by exact_mod_cast nat_lt_pow2 d)
    exact lt_trans (lt_trans hlt1 hd) hlt2
  have h2d_pos : (0 : R) < ofNat (2 ^ d) := ofNat_pos (Nat.two_pow_pos d)
  have hmul1 : T0 < ε * ofNat (2 ^ d) := by
    have h := mul_lt_mul_of_pos_left h2d_gt hε
    have heq : ε * (T0 / ε) = T0 := by
      change ε * (T0 * R.inv ε) = T0
      rw [R.mul_comm T0 (R.inv ε), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hε), R.one_mul]
    rwa [heq] at h
  have hmul2 := mul_lt_mul_of_pos_left hmul1 (inv_pos h2d_pos)
  rw [R.mul_comm (R.inv (ofNat (2 ^ d))) T0] at hmul2
  have heq2 : R.inv (ofNat (2 ^ d)) * (ε * ofNat (2 ^ d)) = ε := by
    rw [R.mul_comm ε (ofNat (2 ^ d)), ← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h2d_pos), R.one_mul]
  rw [heq2] at hmul2
  exact lt_of_le_of_lt h1 hmul2

theorem expISum_isCauchy_re (x : R) : IsCauchyR (fun n => (expISum x n).re) := by
  intro ε hε
  obtain ⟨M, hMK, hMε⟩ := expI_term_small x (ε / ofNat 2) (div_pos hε (ofNat_pos (by decide : 0 < 2)))
  refine ⟨M, fun m n hm hn => ?_⟩
  have h1 : rabs ((expISum x m).re - (expISum x M).re) < ε / ofNat 2 :=
    lt_of_le_of_lt (rabs_re_le_cabs (expISum x m - expISum x M)) (lt_of_le_of_lt (expISum_diff_le x M hMK M m (Nat.le_refl M) hm) hMε)
  have h2 : rabs ((expISum x M).re - (expISum x n).re) < ε / ofNat 2 := by
    rw [rabs_sub_comm]
    exact lt_of_le_of_lt (rabs_re_le_cabs (expISum x n - expISum x M)) (lt_of_le_of_lt (expISum_diff_le x M hMK M n (Nat.le_refl M) hn) hMε)
  exact lt_of_le_of_lt (rabs_sub_le _ (expISum x M).re _) (by rw [← half_add_half ε]; exact add_lt_add h1 h2)

theorem expISum_isCauchy_im (x : R) : IsCauchyR (fun n => (expISum x n).im) := by
  intro ε hε
  obtain ⟨M, hMK, hMε⟩ := expI_term_small x (ε / ofNat 2) (div_pos hε (ofNat_pos (by decide : 0 < 2)))
  refine ⟨M, fun m n hm hn => ?_⟩
  have h1 : rabs ((expISum x m).im - (expISum x M).im) < ε / ofNat 2 :=
    lt_of_le_of_lt (rabs_im_le_cabs (expISum x m - expISum x M)) (lt_of_le_of_lt (expISum_diff_le x M hMK M m (Nat.le_refl M) hm) hMε)
  have h2 : rabs ((expISum x M).im - (expISum x n).im) < ε / ofNat 2 := by
    rw [rabs_sub_comm]
    exact lt_of_le_of_lt (rabs_im_le_cabs (expISum x n - expISum x M)) (lt_of_le_of_lt (expISum_diff_le x M hMK M n (Nat.le_refl M) hn) hMε)
  exact lt_of_le_of_lt (rabs_sub_le _ (expISum x M).im _) (by rw [← half_add_half ε]; exact add_lt_add h1 h2)

/-- Complex exponential e^{i x} = cos(x) + i sin(x). -/
noncomputable def rcos (x : R) : R := Classical.choose (exists_lim_R (expISum_isCauchy_re x))
noncomputable def rsin (x : R) : R := Classical.choose (exists_lim_R (expISum_isCauchy_im x))
noncomputable def cexpI (x : R) : C := ⟨rcos x, rsin x⟩

theorem tendsto_rcos (x : R) : TendstoR (fun n => (expISum x n).re) (rcos x) :=
  Classical.choose_spec (exists_lim_R (expISum_isCauchy_re x))

theorem tendsto_rsin (x : R) : TendstoR (fun n => (expISum x n).im) (rsin x) :=
  Classical.choose_spec (exists_lim_R (expISum_isCauchy_im x))

theorem cabs_le_re_add_im (z : C) : cabs z ≤ rabs z.re + rabs z.im := by
  rw [← not_lt]; intro hlt
  have hnn : 0 ≤ rabs z.re + rabs z.im := by
    have := R.add_le_add (rabs_nonneg z.re) (rabs_nonneg z.im); rwa [R.add_zero] at this
  have hsq := rpow_lt_rpow hnn hlt (n := 2) (by omega)
  simp only [rpow, R.one_mul] at hsq
  rw [cabs_sq] at hsq
  have hexp : (rabs z.re + rabs z.im) * (rabs z.re + rabs z.im) =
      z.normSq + (rabs z.re * rabs z.im + rabs z.re * rabs z.im) := by
    have hsq1 : rabs z.re * rabs z.re = z.re * z.re := by rw [← rabs_mul, rabs_of_nonneg (sq_nonneg z.re)]
    have hsq2 : rabs z.im * rabs z.im = z.im * z.im := by rw [← rabs_mul, rabs_of_nonneg (sq_nonneg z.im)]
    rw [R.add_mul, R.mul_add, R.mul_add, hsq1, hsq2, R.mul_comm (rabs z.im) (rabs z.re)]
    show z.re * z.re + rabs z.re * rabs z.im + (rabs z.re * rabs z.im + z.im * z.im) =
        z.re * z.re + z.im * z.im + (rabs z.re * rabs z.im + rabs z.re * rabs z.im)
    rw [R.add_assoc, ← R.add_assoc (rabs z.re * rabs z.im) (rabs z.re * rabs z.im) (z.im * z.im),
        R.add_comm (rabs z.re * rabs z.im + rabs z.re * rabs z.im) (z.im * z.im), ← R.add_assoc]
  rw [hexp] at hsq
  have hge : z.normSq ≤ z.normSq + (rabs z.re * rabs z.im + rabs z.re * rabs z.im) := by
    have hnn2 : 0 ≤ rabs z.re * rabs z.im + rabs z.re * rabs z.im := by
      have := R.add_le_add (mul_nonneg (rabs_nonneg z.re) (rabs_nonneg z.im))
          (mul_nonneg (rabs_nonneg z.re) (rabs_nonneg z.im))
      rwa [R.add_zero] at this
    have := add_le_add_left hnn2 z.normSq; rwa [R.add_zero] at this
  exact lt_irrefl _ (lt_of_lt_of_le hsq hge)

theorem tendsto_cexpI (x : R) : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → cabs (expISum x n - cexpI x) < ε := by
  intro ε hε
  have h2pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
  obtain ⟨N1, hN1⟩ := tendsto_rcos x (ε / ofNat 2) (div_pos hε h2pos)
  obtain ⟨N2, hN2⟩ := tendsto_rsin x (ε / ofNat 2) (div_pos hε h2pos)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have p1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have p2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h2eq : ε / ofNat 2 + ε / ofNat 2 = ε := by
    change ε * R.inv (ofNat 2) + ε * R.inv (ofNat 2) = ε
    rw [← R.mul_add]
    have h2 : ofNat 2 = (1 : R) + 1 := by
      rw [ofNat_succ, ofNat_succ]; have h0 : ofNat 0 = (0 : R) := rfl; rw [h0, R.zero_add]
    have hne2 : ofNat 2 ≠ (0 : R) := fun hc => lt_irrefl 0 (hc ▸ h2pos)
    have hinv : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
      calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
        _ = ofNat 2 * R.inv (ofNat 2) := by rw [← h2]
        _ = 1 := R.mul_inv_cancel hne2
    rw [hinv, R.mul_one]
  exact lt_of_le_of_lt (cabs_le_re_add_im _) (by rw [← h2eq]; exact add_lt_add p1 p2)

theorem cexpI_zero : cexpI 0 = 1 := by
  have hconst : ∀ n : Nat, expISum 0 n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold expISum; rw [ih]
      have h0 : I * ofR 0 = 0 := by
        apply C.ext
        · show (0 : R) * 0 - 1 * 0 = 0; rw [R.zero_mul, R.mul_zero, R.sub_self]
        · show (0 : R) * 0 + 1 * 0 = 0; rw [R.zero_mul, R.mul_zero, R.add_zero]
      rw [h0, cpow, C.mul_zero, C.mul_zero, C.add_zero]
  apply C.ext
  · exact (tendstoR_unique (tendsto_rcos 0) (fun ε hε => ⟨0, fun n _ => by
      rw [hconst n]; show rabs ((1 : R) - 1) < ε; rw [R.sub_self, rabs_zero]; exact hε⟩))
  · exact (tendstoR_unique (tendsto_rsin 0) (fun ε hε => ⟨0, fun n _ => by
      rw [hconst n]; show rabs ((0 : R) - 0) < ε; rw [R.sub_self, rabs_zero]; exact hε⟩))

theorem cexpI_neg (x : R) : cexpI (-x) = conj (cexpI x) := by
  have hconj_sum : ∀ n : Nat, expISum (-x) n = conj (expISum x n) := by
    intro n
    induction n with
    | zero => apply C.ext; rfl; show (0 : R) = -0; exact R.neg_zero.symm
    | succ n ih =>
      unfold expISum; rw [ih]
      have hconj_add : ∀ a b : C, conj (a + b) = conj a + conj b := fun a b => by
        apply C.ext
        · rfl
        · show -(a.im + b.im) = -a.im + -b.im; exact R.neg_add _ _
      have hconj_mul : ∀ a b : C, conj (a * b) = conj a * conj b := fun a b => by
        apply C.ext
        · show a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
          rw [R.neg_mul, R.mul_neg, R.neg_neg]
        · show -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
          rw [R.neg_add, R.mul_neg, R.neg_mul]
      have hconj_cpow : ∀ (z : C) (k : Nat), conj (cpow z k) = cpow (conj z) k := by
        intro z k; induction k with
        | zero => apply C.ext; rfl; show -(0 : R) = 0; exact R.neg_zero
        | succ k ihk => rw [cpow, hconj_mul, ihk, cpow]
      rw [hconj_add, hconj_mul, hconj_cpow]
      have h1 : conj (ofR (invFact (n + 1))) = ofR (invFact (n + 1)) := by
        apply C.ext <;> simp [ofR, conj, R.neg_zero]
      have h2 : conj (I * ofR x) = I * ofR (-x) := by
        apply C.ext
        · show 0 * x - 1 * 0 = 0 * (-x) - 1 * 0; rw [R.zero_mul, R.zero_mul]
        · show -(0 * 0 + 1 * x) = 0 * 0 + 1 * (-x); rw [R.zero_mul, R.zero_add, R.zero_add, R.one_mul, R.one_mul]
      rw [h1, h2]
  apply C.ext
  · exact tendstoR_unique (tendsto_rcos (-x)) (fun ε hε => by
      obtain ⟨N, hN⟩ := tendsto_rcos x ε hε
      exact ⟨N, fun n hn => by rw [hconj_sum n]; exact hN n hn⟩)
  · exact tendstoR_unique (tendsto_rsin (-x)) (fun ε hε => by
      obtain ⟨N, hN⟩ := tendsto_rsin x ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [hconj_sum n]
      show rabs (-(expISum x n).im - -rsin x) < ε
      have heq : -(expISum x n).im - -rsin x = -((expISum x n).im - rsin x) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
      rw [heq, rabs_neg]; exact hN n hn)


/-! ## Section 2c: Addition Formula for cexpI, piHalf, omega_m, and Complex m-th Roots -/

/-- Helper: finite sum of C over 0..n-1. -/
def csum (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => csum f n + f n

/-- Helper: finite sum of R over 0..n-1. -/
def rsum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem csum_add (f g : Nat → C) (n : Nat) :
    csum (fun k => f k + g k) n = csum f n + csum g n := by
  induction n with
  | zero => simp [csum, C.add_zero]
  | succ n ih =>
    simp only [csum, ih]
    rw [C.add_assoc, ← C.add_assoc (csum g n) (f n) (g n), C.add_comm (csum g n) (f n),
        C.add_assoc (f n) (csum g n) (g n), ← C.add_assoc]

theorem csum_mul_left (c : C) (f : Nat → C) (n : Nat) :
    c * csum f n = csum (fun k => c * f k) n := by
  induction n with
  | zero => simp [csum, C.mul_zero]
  | succ n ih => simp only [csum, C.mul_add, ih]

theorem csum_mul_right (f : Nat → C) (c : C) (n : Nat) :
    csum f n * c = csum (fun k => f k * c) n := by
  induction n with
  | zero => simp [csum, C.zero_mul]
  | succ n ih => simp only [csum, C.add_mul, ih]

theorem cabs_csum_le (f : Nat → C) (n : Nat) :
    cabs (csum f n) ≤ rsum (fun k => cabs (f k)) n := by
  induction n with
  | zero => simp [csum, rsum, cabs_zero, R.le_refl]
  | succ n ih =>
    simp only [csum, rsum]
    exact le_trans (cabs_add_le _ _) (R.add_le_add ih (R.le_refl _))

theorem rsum_le_rsum {f g : Nat → R} (h : ∀ k, f k ≤ g k) (n : Nat) :
    rsum f n ≤ rsum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih => exact R.add_le_add ih (h n)

theorem rsum_nonneg {f : Nat → R} (h : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ rsum f n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    have := R.add_le_add ih (h n); rwa [R.add_zero] at this

theorem rsum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    c * rsum f n = rsum (fun k => c * f k) n := by
  induction n with
  | zero => simp [rsum, R.mul_zero]
  | succ n ih => simp only [rsum, R.mul_add, ih]

theorem rsum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    rsum f n * c = rsum (fun k => f k * c) n := by
  induction n with
  | zero => simp [rsum, R.zero_mul]
  | succ n ih => simp only [rsum, R.add_mul, ih]

/-- Binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binom; rw [ih]
    have h0 : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ k => rfl
      | succ a iha => intro b hb; cases b with | zero => omega | succ k => unfold binom; rw [iha k (by omega), iha (k + 1) (by omega)]
    rw [h0 n (n + 1) (by omega)]

theorem binom_fact (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ n ih =>
    cases k with
    | zero => simp [binom, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have h1 : k = n := by omega
        subst h1
        rw [binom_self, Nat.sub_self]; simp [fact]
      · have hk_le : k ≤ n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        unfold binom
        rw [hsub1, Nat.add_mul]
        have t1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          have := ih k hk_le
          have hfact : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hfact]
          calc binom n k * ((k + 1) * fact k * fact (n - k))
              = (k + 1) * (binom n k * (fact k * fact (n - k))) := by grind
            _ = (k + 1) * fact n := by rw [this]
        have t2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have := ih (k + 1) hk1_le
          have hfact : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hsub2]
            show (n - (k + 1) + 1) * fact (n - (k + 1)) = (n - k) * fact (n - (k + 1))
            rw [← hsub2]
          rw [hfact]
          calc binom n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1))))
              = (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by grind
            _ = (n - k) * fact n := by rw [this]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

/-- Exponential term t(x, k) = (I * x)^k / k!. -/
noncomputable def expITerm (x : R) (k : Nat) : C := ofR (invFact k) * cpow (I * ofR x) k

theorem expISum_eq_csum (x : R) (n : Nat) : expISum x n = csum (expITerm x) (n + 1) := by
  induction n with
  | zero =>
    unfold expISum csum csum expITerm invFact fact
    have h1 : R.inv (ofNat 1) = 1 := by
      have h1' : ofNat 1 = (1 : R) := rfl
      rw [h1']
      calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)
    rw [h1, cpow, C.zero_add, C.mul_one]; rfl
  | succ n ih =>
    unfold expISum; rw [ih]; rfl

/-- Binomial identity for exponential terms:
    expITerm (a + b) n = sum_{k=0}^n expITerm a k * expITerm b (n - k). -/
theorem expITerm_add (a b : R) (n : Nat) :
    expITerm (a + b) n = csum (fun k => expITerm a k * expITerm b (n - k)) (n + 1) := by
  -- First prove (u + v)^n = sum_{k=0}^n binom n k * u^k * v^(n-k)
  have hbinom : ∀ (u v : C) (m : Nat),
      cpow (u + v) m = csum (fun k => ofR (ofNat (binom m k)) * (cpow u k * cpow v (m - k))) (m + 1) := by
    intro u v m
    induction m with
    | zero =>
      simp only [cpow, csum, C.zero_add, binom, Nat.sub_zero, C.mul_one]
      rfl
    | succ m ih =>
      rw [cpow, ih, C.mul_add, csum_mul_right, csum_mul_right]
      -- Split into two sums and reindex
      have h1 : csum (fun k => ofR (ofNat (binom m k)) * (cpow u k * cpow v (m - k)) * u) (m + 1) =
          csum (fun k => ofR (ofNat (binom m k)) * (cpow u (k + 1) * cpow v (m - k))) (m + 1) := by
        congr 1; funext k
        calc ofR (ofNat (binom m k)) * (cpow u k * cpow v (m - k)) * u
            = ofR (ofNat (binom m k)) * (cpow u k * (cpow v (m - k) * u)) := by rw [C.mul_assoc, C.mul_assoc]
          _ = ofR (ofNat (binom m k)) * (cpow u k * (u * cpow v (m - k))) := by rw [C.mul_comm (cpow v (m - k)) u]
          _ = ofR (ofNat (binom m k)) * (cpow u (k + 1) * cpow v (m - k)) := by rw [← C.mul_assoc (cpow u k) u, ← cpow]
      have h2 : csum (fun k => ofR (ofNat (binom m k)) * (cpow u k * cpow v (m - k)) * v) (m + 1) =
          csum (fun k => ofR (ofNat (binom m k)) * (cpow u k * cpow v (m - k + 1))) (m + 1) := by
        congr 1; funext k
        rw [C.mul_assoc, C.mul_assoc, ← cpow]
      rw [h1, h2]
      -- Verify sum equality by splitting off k=0 and k=m+1
      have hshift : ∀ (f : Nat → C) (N : Nat), csum f (N + 1) = f 0 + csum (fun k => f (k + 1)) N := by
        intro f N
        induction N with
        | zero => simp [csum, C.zero_add, C.add_zero]
        | succ N ihN =>
          change csum f (N + 1) + f (N + 1) = f 0 + (csum (fun k => f (k + 1)) N + f (N + 1))
          rw [ihN, C.add_assoc]
      rw [hshift (fun k => ofR (ofNat (binom (m + 1) k)) * (cpow u k * cpow v (m + 1 - k))) (m + 1)]
      rw [hshift (fun k => ofR (ofNat (binom m k)) * (cpow u k * cpow v (m - k + 1))) m]
      have hhead : ofR (ofNat (binom (m + 1) 0)) * (cpow u 0 * cpow v (m + 1 - 0)) =
          ofR (ofNat (binom m 0)) * (cpow u 0 * cpow v (m - 0 + 1)) := by
        simp [binom]
      rw [← hhead]
      -- Remaining: csum_{k=0}^m T1(k) + csum_{k=0}^{m-1} T2(k+1) = csum_{k=0}^m T3(k+1)
      have htail : csum (fun k => ofR (ofNat (binom m k)) * (cpow u (k + 1) * cpow v (m - k))) (m + 1) +
          csum (fun k => ofR (ofNat (binom m (k + 1))) * (cpow u (k + 1) * cpow v (m - (k + 1) + 1))) m =
          csum (fun k => ofR (ofNat (binom (m + 1) (k + 1))) * (cpow u (k + 1) * cpow v (m + 1 - (k + 1)))) (m + 1) := by
        -- Split last term of the (m+1) sums
        simp only [csum]
        have hlast : ofR (ofNat (binom m m)) * (cpow u (m + 1) * cpow v (m - m)) =
            ofR (ofNat (binom (m + 1) (m + 1))) * (cpow u (m + 1) * cpow v (m + 1 - (m + 1))) := by
          rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self]
        rw [C.add_assoc, C.add_comm (ofR (ofNat (binom m m)) * _) _, ← C.add_assoc, hlast]
        congr 1
        rw [← csum_add]
        have hcong : ∀ (f g : Nat → C) (N : Nat), (∀ k, k < N → f k = g k) → csum f N = csum g N := by
          intro f g N hfg
          induction N with
          | zero => rfl
          | succ N ihN =>
            simp only [csum]
            rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
        apply hcong
        intro k hk
        have hsub : m - (k + 1) + 1 = m - k := by omega
        have hsub' : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, hsub', ← C.add_mul]
        congr 1
        show ofR (ofNat (binom m k)) + ofR (ofNat (binom m (k + 1))) = ofR (ofNat (binom m k + binom m (k + 1)))
        apply C.ext
        · show ofNat (binom m k) + ofNat (binom m (k + 1)) = ofNat (binom m k + binom m (k + 1))
          exact (ofNat_add _ _).symm
        · show (0 : R) + 0 = 0; exact R.add_zero 0
      rw [C.add_comm (csum _ (m + 1)), C.add_assoc, C.add_comm (csum _ m), htail]
  -- Apply hbinom to u = I * ofR a, v = I * ofR b
  unfold expITerm
  have hsum_I : I * ofR (a + b) = I * ofR a + I * ofR b := by
    have hofR_add : ofR (a + b) = ofR a + ofR b := by
      apply C.ext; rfl; show (0 : R) = 0 + 0; exact (R.add_zero 0).symm
    rw [hofR_add, C.mul_add]
  rw [hsum_I, hbinom (I * ofR a) (I * ofR b) n, csum_mul_left]
  have hcong : ∀ (f g : Nat → C) (N : Nat), (∀ k, k < N → f k = g k) → csum f N = csum g N := by
    intro f g N hfg
    induction N with
    | zero => rfl
    | succ N ihN => simp only [csum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
  apply hcong
  intro k hk
  have hkle : k ≤ n := by omega
  have hcoef : invFact n * ofNat (binom n k) = invFact k * invFact (n - k) := by
    have hbf := binom_fact n k hkle
    have hbfR : ofNat (binom n k) * (ofNat (fact k) * ofNat (fact (n - k))) = ofNat (fact n) := by
      rw [← ofNat_mul, ← ofNat_mul, hbf]
    have hne_n : ofNat (fact n) ≠ 0 := ne_zero_of_pos (ofNat_pos (fact_pos n))
    have hne_k : ofNat (fact k) ≠ 0 := ne_zero_of_pos (ofNat_pos (fact_pos k))
    have hne_nk : ofNat (fact (n - k)) ≠ 0 := ne_zero_of_pos (ofNat_pos (fact_pos (n - k)))
    unfold invFact
    calc R.inv (ofNat (fact n)) * ofNat (binom n k)
        = R.inv (ofNat (fact n)) * ofNat (binom n k) * ((ofNat (fact k) * R.inv (ofNat (fact k))) * (ofNat (fact (n - k)) * R.inv (ofNat (fact (n - k))))) := by
          rw [R.mul_inv_cancel hne_k, R.mul_inv_cancel hne_nk, R.mul_one, R.mul_one]
      _ = (R.inv (ofNat (fact n)) * (ofNat (binom n k) * (ofNat (fact k) * ofNat (fact (n - k))))) * (R.inv (ofNat (fact k)) * R.inv (ofNat (fact (n - k)))) := by
          have hp : ∀ A B F1 I1 F2 I2 : R, A * B * (F1 * I1 * (F2 * I2)) = A * (B * (F1 * F2)) * (I1 * I2) := by
            intro A B F1 I1 F2 I2
            have h1 : (F1 * I1) * (F2 * I2) = (F1 * F2) * (I1 * I2) := by
              rw [R.mul_assoc, ← R.mul_assoc I1 F2 I2, R.mul_comm I1 F2, R.mul_assoc F2 I1 I2, ← R.mul_assoc]
            rw [h1, ← R.mul_assoc (A * B), R.mul_assoc A B (F1 * F2)]
          exact hp _ _ _ _ _ _
      _ = (R.inv (ofNat (fact n)) * ofNat (fact n)) * (R.inv (ofNat (fact k)) * R.inv (ofNat (fact (n - k)))) := by rw [hbfR]
      _ = R.inv (ofNat (fact k)) * R.inv (ofNat (fact (n - k))) := by rw [R.inv_mul_cancel hne_n, R.one_mul]
  have hofR_mul : ∀ x y : R, ofR x * ofR y = ofR (x * y) := fun x y => by
    apply C.ext
    · show x * y - 0 * 0 = x * y; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    · show x * 0 + 0 * y = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
  rw [← C.mul_assoc, hofR_mul, hcoef, ← hofR_mul]
  have hr : ∀ c1 c2 p1 p2 : C, (c1 * c2) * (p1 * p2) = (c1 * p1) * (c2 * p2) := by
    intro c1 c2 p1 p2
    rw [C.mul_assoc, ← C.mul_assoc c2 p1 p2, C.mul_comm c2 p1, C.mul_assoc p1 c2 p2, ← C.mul_assoc]
  exact hr _ _ _ _

/-- Cauchy product remainder identity:
    expISum a N * expISum b N - expISum (a + b) N is a sum of terms with i + j > N. -/
theorem cexpI_add (a b : R) : cexpI (a + b) = cexpI a * cexpI b := by
  -- Show |cexpI (a+b) - cexpI a * cexpI b| < ε for all ε > 0
  have hzero : cabs (cexpI (a + b) - cexpI a * cexpI b) = 0 := by
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < cabs (cexpI (a + b) - cexpI a * cexpI b) := by
      rcases cabs_nonneg _ with hp | heq
      · exact hp
      · exfalso; exact hne heq.symm
    -- For large N, |expISum (a+b) N - expISum a N * expISum b N| <= sum_{k=N+1}^{2N} (|a|+|b|)^k / k!
    -- Wait: let's prove directly that |expISum a N * expISum b N - expISum (a+b) N|
    -- <= (rsum_{i=0}^N |a|^i/i!) * (rsum_{j=0}^N |b|^j/j!) - rsum_{n=0}^N (|a|+|b|)^n/n!
    -- <= sum_{n=N+1}^{2N} (|a|+|b|)^n/n! -> 0!
    -- Even simpler: prove for ALL N:
    -- expISum a N * expISum b N - expISum (a+b) N = sum_{i=0}^N sum_{j=0}^N [i+j > N] expITerm a i * expITerm b j
    -- whose cabs <= sum_{i=0}^N sum_{j=0}^N [i+j > N] |a|^i/i! * |b|^j/j!
    -- <= (sum_{i > N/2} |a|^i/i!) * (sum_{j=0}^N |b|^j/j!) + (sum_{i=0}^N |a|^i/i!) * (sum_{j > N/2} |b|^j/j!)!
    have hprod_bound : ∀ N : Nat,
        cabs (expISum a (2 * N) * expISum b (2 * N) - expISum (a + b) (2 * N)) ≤
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (4 * N + 1) -
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * N + 1) := by
      intro N
      -- Prove more generally for any M:
      -- |expISum a M * expISum b M - expISum (a+b) M| <= rsum_{k=0}^{2M} t(|a|+|b|,k) - rsum_{k=0}^M t(|a|+|b|,k)
      suffices ∀ M : Nat,
          cabs (csum (expITerm a) (M + 1) * csum (expITerm b) (M + 1) - csum (expITerm (a + b)) (M + 1)) ≤
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * M + 1) -
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M + 1) by
        rw [expISum_eq_csum, expISum_eq_csum, expISum_eq_csum]
        have h4 : 2 * (2 * N) + 1 = 4 * N + 1 := by omega
        rw [← h4]; exact this (2 * N)
      intro M
      -- Expand double sum by diagonal k = i + j:
      -- csum_{i=0}^M f(i) * csum_{j=0}^M g(j) = sum_{k=0}^{2M} sum_{i <= M, k - M <= i <= k} f(i) g(k-i)
      -- Split into k <= M (which equals csum_{k=0}^M expITerm (a+b) k) and M < k <= 2M!
      let term (i j : Nat) : C := expITerm a i * expITerm b j
      let rterm (i j : Nat) : R := (invFact i * rpow (rabs a) i) * (invFact j * rpow (rabs b) j)
      have hterm_abs : ∀ i j, cabs (term i j) = rterm i j := fun i j => by
        show cabs (expITerm a i * expITerm b j) = _
        rw [cabs_mul, expITerm, expITerm, cabs_expI_term, cabs_expI_term]
      -- Define indicator sum: sum_{i=0}^M sum_{j=0}^M (if i+j <= M then 0 else term i j)
      have hsplit_sum :
          csum (expITerm a) (M + 1) * csum (expITerm b) (M + 1) - csum (expITerm (a + b)) (M + 1) =
          csum (fun i => csum (fun j => if i + j ≤ M then (0 : C) else term i j) (M + 1)) (M + 1) := by
        -- First show csum_{i=0}^M csum_{j=0}^M (if i+j <= M then term i j else 0) = csum_{n=0}^M expITerm (a+b) n
        have htri_eq : ∀ P : Nat,
            csum (fun i => csum (fun j => if i + j ≤ P then term i j else (0 : C)) (P + 1)) (P + 1) =
            csum (expITerm (a + b)) (P + 1) := by
          intro P
          induction P with
          | zero =>
            simp only [csum, C.zero_add, Nat.add_zero, Nat.le_refl, ↓reduceIte]
            rw [expITerm_add a b 0]; simp [csum, C.zero_add, term]
          | succ P ihP =>
            -- Peel off i+j = P+1 from LHS
            have hpeel : ∀ i : Nat, i ≤ P + 1 →
                csum (fun j => if i + j ≤ P + 1 then term i j else (0 : C)) (P + 2) =
                csum (fun j => if i + j ≤ P then term i j else (0 : C)) (P + 1) + term i (P + 1 - i) := by
              intro i hi
              -- For j <= P+1: i+j <= P+1 iff i+j <= P or j = P+1-i
              have hstep : ∀ L : Nat, L ≤ P + 2 →
                  csum (fun j => if i + j ≤ P + 1 then term i j else (0 : C)) L =
                  csum (fun j => if i + j ≤ P then term i j else (0 : C)) (min L (P + 1)) +
                  (if P + 1 - i < L then term i (P + 1 - i) else (0 : C)) := by
                intro L hL
                induction L with
                | zero => simp [csum, C.add_zero]
                | succ L ihL =>
                  rw [csum, ihL (by omega)]
                  by_cases hLP : L ≤ P
                  · have hmin1 : min (L + 1) (P + 1) = L + 1 := by omega
                    have hmin2 : min L (P + 1) = L := by omega
                    rw [hmin1, hmin2, csum]
                    by_cases heq : i + L = P + 1
                    · have hle1 : i + L ≤ P + 1 := by omega
                      have hnotle : ¬ (i + L ≤ P) := by omega
                      have hlt1 : P + 1 - i < L + 1 := by omega
                      have hnotlt : ¬ (P + 1 - i < L) := by omega
                      have hL_eq : L = P + 1 - i := by omega
                      rw [ite_eq_left hle1, ite_eq_right hnotle, ite_eq_left hlt1, ite_eq_right hnotlt, C.add_zero, hL_eq]
                    · by_cases hleP : i + L ≤ P
                      · have hle1 : i + L ≤ P + 1 := by omega
                        have hnotlt1 : ¬ (P + 1 - i < L + 1) := by omega
                        have hnotlt2 : ¬ (P + 1 - i < L) := by omega
                        simp only [hle1, hleP, hnotlt1, hnotlt2, ↓reduceIte, C.add_zero]
                      · have hnotle1 : ¬ (i + L ≤ P + 1) := by omega
                        have hlt1 : P + 1 - i < L + 1 := by omega
                        have hlt2 : P + 1 - i < L := by omega
                        simp only [hnotle1, hleP, hlt1, hlt2, ↓reduceIte, C.add_zero]
                  · have hL_eq : L = P + 1 := by omega
                    subst hL_eq
                    have hmin1 : min (P + 1 + 1) (P + 1) = P + 1 := by omega
                    have hmin2 : min (P + 1) (P + 1) = P + 1 := by omega
                    rw [hmin1, hmin2]
                    by_cases hi0 : i = 0
                    · subst hi0
                      simp only [Nat.zero_add, Nat.le_refl, ↓reduceIte, Nat.sub_zero, Nat.lt_irrefl,
                        Nat.lt_succ_self, C.add_zero]
                    · have hnotle : ¬ (i + (P + 1) ≤ P + 1) := by omega
                      have hlt1 : P + 1 - i < P + 1 + 1 := by omega
                      have hlt2 : P + 1 - i < P + 1 := by omega
                      simp only [hnotle, hlt1, hlt2, ↓reduceIte, C.add_zero]
              have hres := hstep (P + 2) (Nat.le_refl _)
              have hmin : min (P + 2) (P + 1) = P + 1 := by omega
              have hlt : P + 1 - i < P + 2 := by omega
              rw [hmin, ite_eq_left hlt] at hres
              exact hres
            -- Apply hpeel to each i <= P+1
            have hcong : ∀ (f g : Nat → C) (N : Nat), (∀ k, k < N → f k = g k) → csum f N = csum g N := by
              intro f g N hfg; induction N with
              | zero => rfl
              | succ N ihN => simp only [csum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
            rw [hcong _ (fun i => csum (fun j => if i + j ≤ P then term i j else (0 : C)) (P + 1) + term i (P + 1 - i)) (P + 2)
                (fun i hi => hpeel i (by omega))]
            rw [csum_add]
            -- First sum has last term i = P+1 which is 0!
            have hlast0 : csum (fun j => if (P + 1) + j ≤ P then term (P + 1) j else (0 : C)) (P + 1) = 0 := by
              have h0 : ∀ L, csum (fun j => if (P + 1) + j ≤ P then term (P + 1) j else (0 : C)) L = 0 := by
                intro L; induction L with
                | zero => rfl
                | succ L ihL =>
                  rw [csum, ihL, C.zero_add]
                  have hnot : ¬ ((P + 1) + L ≤ P) := by omega
                  simp [hnot]
              exact h0 (P + 1)
            have hsplit_last : csum (fun i => csum (fun j => if i + j ≤ P then term i j else (0 : C)) (P + 1)) (P + 2) =
                csum (fun i => csum (fun j => if i + j ≤ P then term i j else (0 : C)) (P + 1)) (P + 1) +
                csum (fun j => if (P + 1) + j ≤ P then term (P + 1) j else (0 : C)) (P + 1) := rfl
            rw [hsplit_last, hlast0, C.add_zero]
            rw [ihP, ← expITerm_add a b (P + 1)]
            rfl
        have hfull : csum (expITerm a) (M + 1) * csum (expITerm b) (M + 1) =
            csum (fun i => csum (fun j => term i j) (M + 1)) (M + 1) := by
          rw [csum_mul_right]
          congr 1; funext i; exact csum_mul_left (expITerm a i) (expITerm b) (M + 1)
        have hdecomp : csum (fun i => csum (fun j => term i j) (M + 1)) (M + 1) =
            csum (fun i => csum (fun j => if i + j ≤ M then term i j else (0 : C)) (M + 1)) (M + 1) +
            csum (fun i => csum (fun j => if i + j ≤ M then (0 : C) else term i j) (M + 1)) (M + 1) := by
          rw [← csum_add]; congr 1; funext i; rw [← csum_add]; congr 1; funext j
          by_cases h : i + j ≤ M <;> simp [h, C.add_zero, C.zero_add]
        rw [hfull, hdecomp, htri_eq M, C.sub_eq_add_neg, C.add_comm (csum (expITerm (a + b)) (M + 1)),
            C.add_assoc, C.add_neg_cancel, C.add_zero]
      rw [hsplit_sum]
      -- Take cabs of double sum
      have habs_le : cabs (csum (fun i => csum (fun j => if i + j ≤ M then (0 : C) else term i j) (M + 1)) (M + 1)) ≤
          rsum (fun i => rsum (fun j => if i + j ≤ M then (0 : R) else rterm i j) (M + 1)) (M + 1) := by
        apply le_trans (cabs_csum_le _ _)
        apply rsum_le_rsum; intro i
        apply le_trans (cabs_csum_le _ _)
        apply rsum_le_rsum; intro j
        by_cases h : i + j ≤ M
        · simp [h, cabs_zero, R.le_refl]
        · simp [h, hterm_abs, R.le_refl]
      -- And the real double sum equals:
      -- (rsum_{i=0}^M |a|^i/i!) * (rsum_{j=0}^M |b|^j/j!) - rsum_{k=0}^M (|a|+|b|)^k/k!
      -- <= rsum_{k=0}^{2M} (|a|+|b|)^k/k! - rsum_{k=0}^M (|a|+|b|)^k/k!
      -- Because every (i, j) with i <= M, j <= M has i+j <= 2M!
      have hreal_tri : ∀ P : Nat,
          rsum (fun i => rsum (fun j => if i + j ≤ P then rterm i j else (0 : R)) (P + 1)) (P + 1) =
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (P + 1) := by
        -- Prove using expITerm_add applied to real non-negative numbers? Wait: better, prove directly by induction like htri_eq!
        have hrt_add : ∀ n : Nat,
            invFact n * rpow (rabs a + rabs b) n = rsum (fun k => rterm k (n - k)) (n + 1) := by
          intro n
          -- From expITerm_add on a' = rabs a, b' = rabs b? No, just binomial theorem on R!
          have hbinomR : ∀ (u v : R) (m : Nat),
              rpow (u + v) m = rsum (fun k => ofNat (binom m k) * (rpow u k * rpow v (m - k))) (m + 1) := by
            intro u v m
            induction m with
            | zero => simp [rpow, rsum, binom, R.zero_add, R.mul_one]; rfl
            | succ m ih =>
              rw [rpow_succ, ih, R.mul_add, rsum_mul_right, rsum_mul_right]
              have h1 : rsum (fun k => ofNat (binom m k) * (rpow u k * rpow v (m - k)) * u) (m + 1) =
                  rsum (fun k => ofNat (binom m k) * (rpow u (k + 1) * rpow v (m - k))) (m + 1) := by
                congr 1; funext k
                calc ofNat (binom m k) * (rpow u k * rpow v (m - k)) * u
                    = ofNat (binom m k) * (rpow u k * (rpow v (m - k) * u)) := by rw [R.mul_assoc, R.mul_assoc]
                  _ = ofNat (binom m k) * (rpow u k * (u * rpow v (m - k))) := by rw [R.mul_comm (rpow v (m - k)) u]
                  _ = ofNat (binom m k) * (rpow u (k + 1) * rpow v (m - k)) := by rw [← R.mul_assoc (rpow u k) u, ← rpow_succ]
              have h2 : rsum (fun k => ofNat (binom m k) * (rpow u k * rpow v (m - k)) * v) (m + 1) =
                  rsum (fun k => ofNat (binom m k) * (rpow u k * rpow v (m - k + 1))) (m + 1) := by
                congr 1; funext k; rw [R.mul_assoc, R.mul_assoc, ← rpow_succ]
              rw [h1, h2]
              have hshift : ∀ (f : Nat → R) (N : Nat), rsum f (N + 1) = f 0 + rsum (fun k => f (k + 1)) N := by
                intro f N; induction N with
                | zero => simp [rsum, R.zero_add, R.add_zero]
                | succ N ihN =>
                  change rsum f (N + 1) + f (N + 1) = f 0 + (rsum (fun k => f (k + 1)) N + f (N + 1))
                  rw [ihN, R.add_assoc]
              have hrsum_add : ∀ (f g : Nat → R) (N : Nat), rsum (fun k => f k + g k) N = rsum f N + rsum g N := by
                intro f g N; induction N with
                | zero => simp [rsum, R.add_zero]
                | succ N ihN =>
                  simp only [rsum, ihN]
                  rw [R.add_assoc, ← R.add_assoc (rsum g N) (f N) (g N), R.add_comm (rsum g N) (f N),
                      R.add_assoc (f N) (rsum g N) (g N), ← R.add_assoc]
              rw [hshift (fun k => ofNat (binom (m + 1) k) * (rpow u k * rpow v (m + 1 - k))) (m + 1)]
              rw [hshift (fun k => ofNat (binom m k) * (rpow u k * rpow v (m - k + 1))) m]
              have hhead : ofNat (binom (m + 1) 0) * (rpow u 0 * rpow v (m + 1 - 0)) =
                  ofNat (binom m 0) * (rpow u 0 * rpow v (m - 0 + 1)) := by simp [binom]
              rw [← hhead]
              have htail : rsum (fun k => ofNat (binom m k) * (rpow u (k + 1) * rpow v (m - k))) (m + 1) +
                  rsum (fun k => ofNat (binom m (k + 1)) * (rpow u (k + 1) * rpow v (m - (k + 1) + 1))) m =
                  rsum (fun k => ofNat (binom (m + 1) (k + 1)) * (rpow u (k + 1) * rpow v (m + 1 - (k + 1)))) (m + 1) := by
                simp only [rsum]
                have hlast : ofNat (binom m m) * (rpow u (m + 1) * rpow v (m - m)) =
                    ofNat (binom (m + 1) (m + 1)) * (rpow u (m + 1) * rpow v (m + 1 - (m + 1))) := by
                  rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self]
                rw [R.add_assoc, R.add_comm (ofNat (binom m m) * _) _, ← R.add_assoc, hlast]
                congr 1
                rw [← hrsum_add]
                have hcong : ∀ (f g : Nat → R) (N : Nat), (∀ k, k < N → f k = g k) → rsum f N = rsum g N := by
                  intro f g N hfg; induction N with
                  | zero => rfl
                  | succ N ihN => simp only [rsum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
                apply hcong; intro k hk
                have hsub : m - (k + 1) + 1 = m - k := by omega
                have hsub' : m + 1 - (k + 1) = m - k := by omega
                rw [hsub, hsub', ← R.add_mul, ← ofNat_add]; rfl
              rw [R.add_comm (rsum _ (m + 1)), R.add_assoc, R.add_comm (rsum _ m), htail]
          rw [hbinomR (rabs a) (rabs b) n, rsum_mul_left]
          have hcong : ∀ (f g : Nat → R) (N : Nat), (∀ k, k < N → f k = g k) → rsum f N = rsum g N := by
            intro f g N hfg; induction N with
            | zero => rfl
            | succ N ihN => simp only [rsum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
          apply hcong; intro k hk
          have hkle : k ≤ n := by omega
          have hcoef : invFact n * ofNat (binom n k) = invFact k * invFact (n - k) := by
            have hbf := binom_fact n k hkle
            have hbfR : ofNat (binom n k) * (ofNat (fact k) * ofNat (fact (n - k))) = ofNat (fact n) := by
              rw [← ofNat_mul, ← ofNat_mul, hbf]
            have hne_n : ofNat (fact n) ≠ 0 := ne_zero_of_pos (ofNat_pos (fact_pos n))
            have hne_k : ofNat (fact k) ≠ 0 := ne_zero_of_pos (ofNat_pos (fact_pos k))
            have hne_nk : ofNat (fact (n - k)) ≠ 0 := ne_zero_of_pos (ofNat_pos (fact_pos (n - k)))
            unfold invFact
            calc R.inv (ofNat (fact n)) * ofNat (binom n k)
                = R.inv (ofNat (fact n)) * ofNat (binom n k) * ((ofNat (fact k) * R.inv (ofNat (fact k))) * (ofNat (fact (n - k)) * R.inv (ofNat (fact (n - k))))) := by
                  rw [R.mul_inv_cancel hne_k, R.mul_inv_cancel hne_nk, R.mul_one, R.mul_one]
              _ = (R.inv (ofNat (fact n)) * (ofNat (binom n k) * (ofNat (fact k) * ofNat (fact (n - k))))) * (R.inv (ofNat (fact k)) * R.inv (ofNat (fact (n - k)))) := by
                  have hp : ∀ A B F1 I1 F2 I2 : R, A * B * (F1 * I1 * (F2 * I2)) = A * (B * (F1 * F2)) * (I1 * I2) := by
                    intro A B F1 I1 F2 I2
                    have h1 : (F1 * I1) * (F2 * I2) = (F1 * F2) * (I1 * I2) := by
                      rw [R.mul_assoc, ← R.mul_assoc I1 F2 I2, R.mul_comm I1 F2, R.mul_assoc F2 I1 I2, ← R.mul_assoc]
                    rw [h1, ← R.mul_assoc (A * B), R.mul_assoc A B (F1 * F2)]
                  exact hp _ _ _ _ _ _
              _ = (R.inv (ofNat (fact n)) * ofNat (fact n)) * (R.inv (ofNat (fact k)) * R.inv (ofNat (fact (n - k)))) := by rw [hbfR]
              _ = R.inv (ofNat (fact k)) * R.inv (ofNat (fact (n - k))) := by rw [R.inv_mul_cancel hne_n, R.one_mul]
          rw [← R.mul_assoc, hcoef]
          show (invFact k * invFact (n - k)) * (rpow (rabs a) k * rpow (rabs b) (n - k)) =
              (invFact k * rpow (rabs a) k) * (invFact (n - k) * rpow (rabs b) (n - k))
          rw [R.mul_assoc, ← R.mul_assoc (invFact (n - k)), R.mul_comm (invFact (n - k)) (rpow (rabs a) k),
              R.mul_assoc (rpow (rabs a) k), ← R.mul_assoc]
        intro P
        induction P with
        | zero =>
          simp only [rsum, R.zero_add, Nat.add_zero, Nat.le_refl, ↓reduceIte]
          rw [hrt_add 0]; simp [rsum, R.zero_add]
        | succ P ihP =>
          have hpeel : ∀ i : Nat, i ≤ P + 1 →
              rsum (fun j => if i + j ≤ P + 1 then rterm i j else (0 : R)) (P + 2) =
              rsum (fun j => if i + j ≤ P then rterm i j else (0 : R)) (P + 1) + rterm i (P + 1 - i) := by
            intro i hi
            have hstep : ∀ L : Nat, L ≤ P + 2 →
                rsum (fun j => if i + j ≤ P + 1 then rterm i j else (0 : R)) L =
                rsum (fun j => if i + j ≤ P then rterm i j else (0 : R)) (min L (P + 1)) +
                (if P + 1 - i < L then rterm i (P + 1 - i) else (0 : R)) := by
              intro L hL
              induction L with
              | zero => simp [rsum, R.add_zero]
              | succ L ihL =>
                rw [rsum, ihL (by omega)]
                by_cases hLP : L ≤ P
                · have hmin1 : min (L + 1) (P + 1) = L + 1 := by omega
                  have hmin2 : min L (P + 1) = L := by omega
                  rw [hmin1, hmin2, rsum]
                  by_cases heq : i + L = P + 1
                  · have hle1 : i + L ≤ P + 1 := by omega
                    have hnotle : ¬ (i + L ≤ P) := by omega
                    have hlt1 : P + 1 - i < L + 1 := by omega
                    have hnotlt : ¬ (P + 1 - i < L) := by omega
                    have hL_eq : L = P + 1 - i := by omega
                    rw [ite_eq_left hle1, ite_eq_right hnotle, ite_eq_left hlt1, ite_eq_right hnotlt, R.add_zero, hL_eq]
                  · by_cases hleP : i + L ≤ P
                    · have hle1 : i + L ≤ P + 1 := by omega
                      have hnotlt1 : ¬ (P + 1 - i < L + 1) := by omega
                      have hnotlt2 : ¬ (P + 1 - i < L) := by omega
                      simp only [hle1, hleP, hnotlt1, hnotlt2, ↓reduceIte, R.add_zero]
                    · have hnotle1 : ¬ (i + L ≤ P + 1) := by omega
                      have hlt1 : P + 1 - i < L + 1 := by omega
                      have hlt2 : P + 1 - i < L := by omega
                      simp only [hnotle1, hleP, hlt1, hlt2, ↓reduceIte, R.add_zero]
                · have hL_eq : L = P + 1 := by omega
                  subst hL_eq
                  have hmin1 : min (P + 1 + 1) (P + 1) = P + 1 := by omega
                  have hmin2 : min (P + 1) (P + 1) = P + 1 := by omega
                  rw [hmin1, hmin2]
                  by_cases hi0 : i = 0
                  · subst hi0; simp only [Nat.zero_add, Nat.le_refl, ↓reduceIte, Nat.sub_zero, Nat.lt_irrefl, Nat.lt_succ_self, R.add_zero]
                  · have hnotle : ¬ (i + (P + 1) ≤ P + 1) := by omega
                    have hlt1 : P + 1 - i < P + 1 + 1 := by omega
                    have hlt2 : P + 1 - i < P + 1 := by omega
                    simp only [hnotle, hlt1, hlt2, ↓reduceIte, R.add_zero]
            have hres := hstep (P + 2) (Nat.le_refl _)
            have hmin : min (P + 2) (P + 1) = P + 1 := by omega
            have hlt : P + 1 - i < P + 2 := by omega
            rw [hmin, ite_eq_left hlt] at hres
            exact hres
          have hrsum_add : ∀ (f g : Nat → R) (N : Nat), rsum (fun k => f k + g k) N = rsum f N + rsum g N := by
            intro f g N; induction N with
            | zero => simp [rsum, R.add_zero]
            | succ N ihN =>
              simp only [rsum, ihN]
              rw [R.add_assoc, ← R.add_assoc (rsum g N) (f N) (g N), R.add_comm (rsum g N) (f N),
                  R.add_assoc (f N) (rsum g N) (g N), ← R.add_assoc]
          have hcong : ∀ (f g : Nat → R) (N : Nat), (∀ k, k < N → f k = g k) → rsum f N = rsum g N := by
            intro f g N hfg; induction N with
            | zero => rfl
            | succ N ihN => simp only [rsum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
          rw [hcong _ (fun i => rsum (fun j => if i + j ≤ P then rterm i j else (0 : R)) (P + 1) + rterm i (P + 1 - i)) (P + 2)
              (fun i hi => hpeel i (by omega))]
          rw [hrsum_add]
          have hlast0 : rsum (fun j => if (P + 1) + j ≤ P then rterm (P + 1) j else (0 : R)) (P + 1) = 0 := by
            have h0 : ∀ L, rsum (fun j => if (P + 1) + j ≤ P then rterm (P + 1) j else (0 : R)) L = 0 := by
              intro L; induction L with
              | zero => rfl
              | succ L ihL =>
                rw [rsum, ihL, R.zero_add]
                have hnot : ¬ ((P + 1) + L ≤ P) := by omega
                simp [hnot]
            exact h0 (P + 1)
          have hsplit_last : rsum (fun i => rsum (fun j => if i + j ≤ P then rterm i j else (0 : R)) (P + 1)) (P + 2) =
              rsum (fun i => rsum (fun j => if i + j ≤ P then rterm i j else (0 : R)) (P + 1)) (P + 1) +
              rsum (fun j => if (P + 1) + j ≤ P then rterm (P + 1) j else (0 : R)) (P + 1) := rfl
          rw [hsplit_last, hlast0, R.add_zero]
          rw [ihP, ← hrt_add (P + 1)]; rfl
      -- Now bound the real double sum over i <= M, j <= M, i+j > M by rsum_{k=M+1}^{2M}
      have hrt_nonneg : ∀ i j, 0 ≤ rterm i j := fun i j =>
        mul_nonneg (mul_nonneg (le_of_lt (invFact_pos i)) (rpow_nonneg (rabs_nonneg a) i))
                   (mul_nonneg (le_of_lt (invFact_pos j)) (rpow_nonneg (rabs_nonneg b) j))
      have hsum_le :
          rsum (fun i => rsum (fun j => if i + j ≤ M then (0 : R) else rterm i j) (M + 1)) (M + 1) +
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M + 1) ≤
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * M + 1) := by
        rw [← hreal_tri M, ← hreal_tri (2 * M)]
        have hrsum_add : ∀ (f g : Nat → R) (N : Nat), rsum (fun k => f k + g k) N = rsum f N + rsum g N := by
          intro f g N; induction N with
          | zero => simp [rsum, R.add_zero]
          | succ N ihN =>
            simp only [rsum, ihN]
            rw [R.add_assoc, ← R.add_assoc (rsum g N) (f N) (g N), R.add_comm (rsum g N) (f N),
                R.add_assoc (f N) (rsum g N) (g N), ← R.add_assoc]
        rw [← hrsum_add]
        have hcomb : rsum (fun i => rsum (fun j => if i + j ≤ M then (0 : R) else rterm i j) (M + 1) +
            rsum (fun j => if i + j ≤ M then rterm i j else (0 : R)) (M + 1)) (M + 1) =
            rsum (fun i => rsum (fun j => rterm i j) (M + 1)) (M + 1) := by
          congr 1; funext i; rw [← hrsum_add]; congr 1; funext j
          by_cases h : i + j ≤ M <;> simp [h, R.zero_add, R.add_zero]
        rw [hcomb]
        -- Since M+1 <= 2M+1 and every term is >= 0, rsum_{i<=M} rsum_{j<=M} rterm i j <= rsum_{i<=2M} rsum_{j<=2M} [i+j<=2M] rterm i j
        have hmono : ∀ (f : Nat → R) (A B : Nat), A ≤ B → (∀ k, 0 ≤ f k) → rsum f A ≤ rsum f B := by
          intro f A B hAB hf
          induction hAB with
          | refl => exact R.le_refl _
          | @step B hAB ih =>
            rw [rsum]; have := add_le_add_left (hf B) (rsum f B); rw [R.add_zero] at this
            exact le_trans ih this
        have h1 : rsum (fun i => rsum (fun j => rterm i j) (M + 1)) (M + 1) ≤
            rsum (fun i => rsum (fun j => if i + j ≤ 2 * M then rterm i j else (0 : R)) (2 * M + 1)) (M + 1) := by
          have hcong_le : ∀ (f g : Nat → R) (N : Nat), (∀ k, k < N → f k ≤ g k) → rsum f N ≤ rsum g N := by
            intro f g N hfg; induction N with
            | zero => exact R.le_refl 0
            | succ N ihN => exact R.add_le_add (ihN (fun k hk => hfg k (by omega))) (hfg N (by omega))
          apply hcong_le; intro i hi
          have hinner : rsum (fun j => rterm i j) (M + 1) =
              rsum (fun j => if i + j ≤ 2 * M then rterm i j else (0 : R)) (M + 1) := by
            have hcong : ∀ (f g : Nat → R) (N : Nat), (∀ k, k < N → f k = g k) → rsum f N = rsum g N := by
              intro f g N hfg; induction N with
              | zero => rfl
              | succ N ihN => simp only [rsum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
            apply hcong; intro j hj; have hle2M : i + j ≤ 2 * M := by omega
            exact (ite_eq_left hle2M).symm
          rw [hinner]
          exact hmono _ (M + 1) (2 * M + 1) (by omega) (fun j => by by_cases h : i + j ≤ 2 * M <;> simp [h, hrt_nonneg, R.le_refl])
        have h2 := hmono (fun i => rsum (fun j => if i + j ≤ 2 * M then rterm i j else (0 : R)) (2 * M + 1))
            (M + 1) (2 * M + 1) (by omega) (fun i => rsum_nonneg (fun j => by by_cases h : i + j ≤ 2 * M <;> simp [h, hrt_nonneg, R.le_refl]) _)
        exact le_trans h1 h2
      have hsub : rsum (fun i => rsum (fun j => if i + j ≤ M then (0 : R) else rterm i j) (M + 1)) (M + 1) ≤
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * M + 1) -
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M + 1) := by
        have := add_le_add_left hsum_le (-(rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M + 1)))
        rw [R.add_comm (-(rsum _ (M + 1))), R.add_comm (-(rsum _ (M + 1))), R.add_assoc, R.add_neg_cancel, R.add_zero] at this
        exact this
      exact le_trans habs_le hsub
    -- Now take N large enough that all 3 pieces are < hpos / 3!
    let ε := cabs (cexpI (a + b) - cexpI a * cexpI b) / ofNat 4
    have h4pos : (0 : R) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
    have hε : 0 < ε := div_pos hpos h4pos
    obtain ⟨N1, hN1⟩ := tendsto_cexpI (a + b) ε hε
    let Ba := cabs (cexpI a) + 1
    let Bb := cabs (cexpI b) + 1
    have hBa : 0 < Ba := lt_of_lt_of_le zero_lt_one (by have := add_le_add_left (cabs_nonneg (cexpI a)) 1; rw [R.add_zero] at this; rwa [R.add_comm] at this)
    have hBb : 0 < Bb := lt_of_lt_of_le zero_lt_one (by have := add_le_add_left (cabs_nonneg (cexpI b)) 1; rw [R.add_zero] at this; rwa [R.add_comm] at this)
    obtain ⟨N2, hN2⟩ := tendsto_cexpI a (rmin 1 (ε / Bb)) (lt_rmin zero_lt_one (div_pos hε hBb))
    obtain ⟨N3, hN3⟩ := tendsto_cexpI b (ε / Ba) (div_pos hε hBa)
    obtain ⟨M0, hM0K, hM0ε⟩ := expI_term_small (rabs a + rabs b) ε hε
    let N := max (max N1 N2) (max N3 M0)
    have h2N_ge_N1 : N1 ≤ 2 * N := by omega
    have h2N_ge_N2 : N2 ≤ 2 * N := by omega
    have h2N_ge_N3 : N3 ≤ 2 * N := by omega
    have h2N_ge_M0 : M0 ≤ 2 * N := by omega
    -- Bound |expISum (a+b) (2N) - cexpI (a+b)| < ε
    have p1 : cabs (cexpI (a + b) - expISum (a + b) (2 * N)) < ε := by
      have h := hN1 (2 * N) h2N_ge_N1
      have hneg : cexpI (a + b) - expISum (a + b) (2 * N) = -(expISum (a + b) (2 * N) - cexpI (a + b)) := by
        apply C.ext
        · show (cexpI (a + b)).re - (expISum (a + b) (2 * N)).re = -((expISum (a + b) (2 * N)).re - (cexpI (a + b)).re)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        · show (cexpI (a + b)).im - (expISum (a + b) (2 * N)).im = -((expISum (a + b) (2 * N)).im - (cexpI (a + b)).im)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [hneg, cabs_neg]; exact h
    -- Bound |expISum (a+b) (2N) - expISum a (2N) * expISum b (2N)| < ε
    have p2 : cabs (expISum (a + b) (2 * N) - expISum a (2 * N) * expISum b (2 * N)) < ε := by
      have hneg : expISum (a + b) (2 * N) - expISum a (2 * N) * expISum b (2 * N) =
          -(expISum a (2 * N) * expISum b (2 * N) - expISum (a + b) (2 * N)) := by
        apply C.ext
        · show (expISum (a + b) (2 * N)).re - (expISum a (2 * N) * expISum b (2 * N)).re =
              -((expISum a (2 * N) * expISum b (2 * N)).re - (expISum (a + b) (2 * N)).re)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        · show (expISum (a + b) (2 * N)).im - (expISum a (2 * N) * expISum b (2 * N)).im =
              -((expISum a (2 * N) * expISum b (2 * N)).im - (expISum (a + b) (2 * N)).im)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [hneg, cabs_neg]
      -- Bound rsum_{k=2N+1}^{4N} by geometric series <= 2 * invFact(2N+1) * (|a|+|b|)^{2N+1} <= 2 * invFact(M0+1) * (|a|+|b|)^{M0+1} < ε
      have hrsum_tail : rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (4 * N + 1) -
          rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * N + 1) ≤
          ofNat 2 * (invFact (M0 + 1) * rpow (rabs (rabs a + rabs b)) (M0 + 1)) := by
        have hab_nn : 0 ≤ rabs a + rabs b := by have := R.add_le_add (rabs_nonneg a) (rabs_nonneg b); rwa [R.add_zero] at this
        rw [rabs_of_nonneg hab_nn]
        -- Prove by induction on d that rsum (m + 1 + d) - rsum (m + 1) <= 2 * t(m+1) * (1 - 2^{-d})
        have htail_r : ∀ d : Nat,
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1 + d) -
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1) ≤
            ofNat 2 * (invFact (M0 + 1) * rpow (rabs a + rabs b) (M0 + 1)) * (1 - rpow (R.inv (ofNat 2)) d) := by
          intro d
          induction d with
          | zero => rw [Nat.add_zero, R.sub_self, rpow_zero, R.sub_self, R.mul_zero]; exact R.le_refl 0
          | succ d ih =>
            rw [Nat.add_succ, rsum]
            have hsplit : rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1 + d) +
                invFact (M0 + 1 + d) * rpow (rabs a + rabs b) (M0 + 1 + d) -
                rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1) =
                (rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1 + d) -
                rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1)) +
                invFact (M0 + 1 + d) * rpow (rabs a + rabs b) (M0 + 1 + d) := by
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (invFact _ * _) _, ← R.add_assoc]
            rw [hsplit]
            have hterm : invFact (M0 + 1 + d) * rpow (rabs a + rabs b) (M0 + 1 + d) ≤
                (invFact (M0 + 1) * rpow (rabs a + rabs b) (M0 + 1)) * rpow (R.inv (ofNat 2)) d := by
              clear ih hsplit
              induction d with
              | zero => rw [Nat.add_zero, rpow_zero, R.mul_one]; exact R.le_refl _
              | succ d' ih' =>
                have hstep := expI_term_step (rabs a + rabs b) M0 hM0K (M0 + 1 + d') (by omega)
                rw [rabs_of_nonneg hab_nn] at hstep
                have h1 : M0 + 1 + (d' + 1) = (M0 + 1 + d') + 1 := by omega
                rw [h1]
                have h2 := mul_le_mul_of_nonneg_right ih' (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2))))
                rw [R.mul_assoc (invFact (M0 + 1) * rpow (rabs a + rabs b) (M0 + 1)), ← rpow_succ] at h2
                exact le_trans hstep h2
            have halg : ∀ T p : R, ofNat 2 * T * (1 - p) + T * p = ofNat 2 * T * (1 - p * R.inv (ofNat 2)) := by
              intro T p
              have hhalf : ofNat 2 * R.inv (ofNat 2) = 1 := R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2)))
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_add, R.mul_one, R.mul_neg, R.mul_neg]
              have hp1 : ofNat 2 * T * (p * R.inv (ofNat 2)) = T * p := by
                calc ofNat 2 * T * (p * R.inv (ofNat 2))
                    = (T * p) * (ofNat 2 * R.inv (ofNat 2)) := by
                      rw [R.mul_comm (ofNat 2) T, R.mul_assoc T (ofNat 2), ← R.mul_assoc (ofNat 2) p,
                          R.mul_comm (ofNat 2) p, R.mul_assoc p (ofNat 2), ← R.mul_assoc T p]
                  _ = T * p := by rw [hhalf, R.mul_one]
              rw [hp1, ofNat_two_eq, R.add_mul, R.one_mul, R.add_mul, R.neg_add]
              rw [R.add_assoc (T + T), R.add_assoc (-(T * p)), R.neg_add_cancel, R.add_zero]
            rw [rpow_succ (R.inv (ofNat 2)) d, ← halg]
            exact R.add_le_add ih hterm
        have hmono : rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1) ≤
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * N + 1) := by
          have hstep : ∀ A B : Nat, A ≤ B →
              rsum (fun k => invFact k * rpow (rabs a + rabs b) k) A ≤
              rsum (fun k => invFact k * rpow (rabs a + rabs b) k) B := by
            intro A B hAB; induction hAB with
            | refl => exact R.le_refl _
            | @step B hAB ih =>
              rw [rsum]; have hnn := mul_nonneg (le_of_lt (invFact_pos B)) (rpow_nonneg hab_nn B)
              have hstep_le := add_le_add_left hnn (rsum (fun k => invFact k * rpow (rabs a + rabs b) k) B)
              rw [R.add_zero] at hstep_le; exact le_trans ih hstep_le
          exact hstep (M0 + 1) (2 * N + 1) (by omega)
        have hsub_le : rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (4 * N + 1) -
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (2 * N + 1) ≤
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (4 * N + 1) -
            rsum (fun k => invFact k * rpow (rabs a + rabs b) k) (M0 + 1) :=
          add_le_add_left (neg_le_neg hmono) _
        have heq4 : 4 * N + 1 = M0 + 1 + (4 * N - M0) := by omega
        rw [heq4]
        rw [heq4] at hsub_le
        have h1 := le_trans hsub_le (htail_r (4 * N - M0))
        have h2 : 1 - rpow (R.inv (ofNat 2)) (4 * N - M0) ≤ 1 := by
          have hnn := rpow_nonneg (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2)))) (4 * N - M0)
          rw [R.sub_eq_add_neg]; have := add_le_add_left (neg_le_neg hnn) 1; rwa [R.neg_zero, R.add_zero] at this
        have hnn_T : 0 ≤ ofNat 2 * (invFact (M0 + 1) * rpow (rabs a + rabs b) (M0 + 1)) :=
          mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (mul_nonneg (le_of_lt (invFact_pos _)) (rpow_nonneg hab_nn _))
        have h3 := mul_le_mul_of_nonneg_left h2 hnn_T; rw [R.mul_one] at h3
        exact le_trans h1 h3
      exact lt_of_le_of_lt (le_trans (hprod_bound N) hrsum_tail) hM0ε
    -- Bound |expISum a (2N) * expISum b (2N) - cexpI a * cexpI b| < 2 * ε
    have p3 : cabs (expISum a (2 * N) * expISum b (2 * N) - cexpI a * cexpI b) < ε + ε := by
      have hsplit : expISum a (2 * N) * expISum b (2 * N) - cexpI a * cexpI b =
          expISum a (2 * N) * (expISum b (2 * N) - cexpI b) + (expISum a (2 * N) - cexpI a) * cexpI b := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add, C.add_mul]
        have hm1 : expISum a (2 * N) * (-cexpI b) = -(expISum a (2 * N) * cexpI b) := by
          apply C.ext
          · show (expISum a (2 * N)).re * (-(cexpI b).re) - (expISum a (2 * N)).im * (-(cexpI b).im) =
                -((expISum a (2 * N)).re * (cexpI b).re - (expISum a (2 * N)).im * (cexpI b).im)
            rw [R.mul_neg, R.mul_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
          · show (expISum a (2 * N)).re * (-(cexpI b).im) + (expISum a (2 * N)).im * (-(cexpI b).re) =
                -((expISum a (2 * N)).re * (cexpI b).im + (expISum a (2 * N)).im * (cexpI b).re)
            rw [R.mul_neg, R.mul_neg, R.neg_add]
        have hm2 : (-cexpI a) * cexpI b = -(cexpI a * cexpI b) := by
          apply C.ext
          · show (-(cexpI a).re) * (cexpI b).re - (-(cexpI a).im) * (cexpI b).im =
                -((cexpI a).re * (cexpI b).re - (cexpI a).im * (cexpI b).im)
            rw [R.neg_mul, R.neg_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
          · show (-(cexpI a).re) * (cexpI b).im + (-(cexpI a).im) * (cexpI b).re =
                -((cexpI a).re * (cexpI b).im + (cexpI a).im * (cexpI b).re)
            rw [R.neg_mul, R.neg_mul, R.neg_add]
        rw [hm1, hm2, C.add_assoc, ← C.add_assoc (-(expISum a (2 * N) * cexpI b)), C.add_comm (-(expISum a (2 * N) * cexpI b)),
            C.add_neg_cancel, C.zero_add]
      rw [hsplit]
      have htri := cabs_add_le (expISum a (2 * N) * (expISum b (2 * N) - cexpI b)) ((expISum a (2 * N) - cexpI a) * cexpI b)
      rw [cabs_mul, cabs_mul] at htri
      have ha_diff := hN2 (2 * N) h2N_ge_N2
      have hb_diff := hN3 (2 * N) h2N_ge_N3
      have ha_le : cabs (expISum a (2 * N)) ≤ Ba := by
        have h1 : expISum a (2 * N) = (expISum a (2 * N) - cexpI a) + cexpI a := by
          rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-cexpI a), C.add_neg_cancel, C.add_zero]
        have h2 := cabs_add_le (expISum a (2 * N) - cexpI a) (cexpI a)
        rw [← h1] at h2
        have h3 : cabs (expISum a (2 * N) - cexpI a) < 1 := lt_of_lt_of_le ha_diff (rmin_le_left _ _)
        exact le_trans h2 (by show _ ≤ cabs (cexpI a) + 1; rw [R.add_comm (cabs (cexpI a)) 1]; exact R.add_le_add (le_of_lt h3) (R.le_refl _))
      have hb_le : cabs (cexpI b) ≤ Bb := by
        have := add_le_add_left (le_of_lt zero_lt_one) (cabs (cexpI b)); rwa [R.add_zero] at this
      have ht1 : cabs (expISum a (2 * N)) * cabs (expISum b (2 * N) - cexpI b) < ε := by
        have q1 := mul_le_mul_of_nonneg_right ha_le (cabs_nonneg (expISum b (2 * N) - cexpI b))
        have q2 := mul_lt_mul_of_pos_left hb_diff hBa
        have q3 : Ba * (ε / Ba) = ε := by
          change Ba * (ε * R.inv Ba) = ε
          rw [R.mul_comm ε (R.inv Ba), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hBa), R.one_mul]
        rw [q3] at q2; exact lt_of_le_of_lt q1 q2
      have ht2 : cabs (expISum a (2 * N) - cexpI a) * cabs (cexpI b) < ε := by
        have q1 := mul_le_mul_of_nonneg_left hb_le (cabs_nonneg (expISum a (2 * N) - cexpI a))
        have q2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le ha_diff (rmin_le_right _ _)) hBb
        rw [R.mul_comm Bb] at q2
        have q3 : (ε / Bb) * Bb = ε := by
          change (ε * R.inv Bb) * Bb = ε
          rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hBb), R.mul_one]
        rw [R.mul_comm Bb (ε / Bb), q3] at q2; exact lt_of_le_of_lt q1 q2
      exact lt_of_le_of_lt htri (add_lt_add ht1 ht2)
    -- Combine p1, p2, p3: |cexpI(a+b) - cexpI a * cexpI b| < 4 * ε = |...|!
    have hcomb : cabs (cexpI (a + b) - cexpI a * cexpI b) < (ε + ε) + (ε + ε) := by
      have hdecomp : cexpI (a + b) - cexpI a * cexpI b =
          (cexpI (a + b) - expISum (a + b) (2 * N)) +
          ((expISum (a + b) (2 * N) - expISum a (2 * N) * expISum b (2 * N)) +
           (expISum a (2 * N) * expISum b (2 * N) - cexpI a * cexpI b)) := by
        simp only [C.sub_eq_add_neg]
        rw [← C.add_assoc (cexpI (a + b) + -expISum (a + b) (2 * N)), C.add_assoc (cexpI (a + b)),
            ← C.add_assoc (-expISum (a + b) (2 * N)), C.add_comm (-expISum (a + b) (2 * N)), C.add_neg_cancel, C.zero_add]
        rw [C.add_assoc (cexpI (a + b)), ← C.add_assoc (-(expISum a (2 * N) * expISum b (2 * N))),
            C.add_comm (-(expISum a (2 * N) * expISum b (2 * N))), C.add_neg_cancel, C.zero_add]
      rw [hdecomp]
      have htri1 := cabs_add_le (cexpI (a + b) - expISum (a + b) (2 * N))
        ((expISum (a + b) (2 * N) - expISum a (2 * N) * expISum b (2 * N)) +
         (expISum a (2 * N) * expISum b (2 * N) - cexpI a * cexpI b))
      have htri2 := cabs_add_le (expISum (a + b) (2 * N) - expISum a (2 * N) * expISum b (2 * N))
        (expISum a (2 * N) * expISum b (2 * N) - cexpI a * cexpI b)
      have hsum1 := add_lt_add p1 (lt_of_le_of_lt htri2 (add_lt_add p2 p3))
      rw [← R.add_assoc] at hsum1
      exact lt_of_le_of_lt htri1 hsum1
    have h4ε : (ε + ε) + (ε + ε) = cabs (cexpI (a + b) - cexpI a * cexpI b) := by
      change (cabs (cexpI (a + b) - cexpI a * cexpI b) * R.inv (ofNat 4) +
              cabs (cexpI (a + b) - cexpI a * cexpI b) * R.inv (ofNat 4)) +
             (cabs (cexpI (a + b) - cexpI a * cexpI b) * R.inv (ofNat 4) +
              cabs (cexpI (a + b) - cexpI a * cexpI b) * R.inv (ofNat 4)) = _
      rw [← R.mul_add, ← R.mul_add]
      have h4eq : ofNat 4 = ((1 : R) + 1) + ((1 : R) + 1) := by
        rw [ofNat_succ, ofNat_succ, ofNat_succ, ofNat_succ]
        have h0 : ofNat 0 = (0 : R) := rfl; rw [h0, R.zero_add, R.add_assoc]
      have hinv4 : (R.inv (ofNat 4) + R.inv (ofNat 4)) + (R.inv (ofNat 4) + R.inv (ofNat 4)) = 1 := by
        calc (R.inv (ofNat 4) + R.inv (ofNat 4)) + (R.inv (ofNat 4) + R.inv (ofNat 4))
            = (((1 : R) + 1) + ((1 : R) + 1)) * R.inv (ofNat 4) := by rw [R.add_mul, R.add_mul, R.one_mul]
          _ = ofNat 4 * R.inv (ofNat 4) := by rw [← h4eq]
          _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h4pos)
      rw [hinv4, R.mul_one]
    rw [h4ε] at hcomb
    exact lt_irrefl _ hcomb
  have hsub := cabs_eq_zero.mp hzero
  calc cexpI (a + b) = (cexpI (a + b) - cexpI a * cexpI b) + cexpI a * cexpI b := by
        rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-(cexpI a * cexpI b)), C.add_neg_cancel, C.add_zero]
    _ = 0 + cexpI a * cexpI b := by rw [hsub]
    _ = cexpI a * cexpI b := C.zero_add _

theorem cabs_cexpI (x : R) : cabs (cexpI x) = 1 := by
  apply nthRoot_unique (m := 2) (by omega) (cabs_nonneg _) (le_of_lt zero_lt_one)
  have h1 : rpow (cabs (cexpI x)) 2 = (cexpI x).normSq := nthRoot_pow (by omega) (normSq_nonneg _)
  rw [h1]
  have h2 : ofR (cexpI x).normSq = 1 := by
    rw [← mul_conj, ← cexpI_neg, ← cexpI_add, R.add_neg_cancel, cexpI_zero]
  have hre : (cexpI x).normSq = 1 := congrArg C.re h2
  show (cexpI x).normSq = rpow 1 2
  rw [hre]; simp [rpow, R.one_mul]

theorem cexpI_cpow (x : R) (n : Nat) : cpow (cexpI x) n = cexpI (ofNat n * x) := by
  induction n with
  | zero =>
    have h0 : ofNat 0 = (0 : R) := rfl
    rw [cpow, h0, R.zero_mul, cexpI_zero]
  | succ n ih =>
    rw [cpow, ih, ← cexpI_add, ofNat_succ, R.add_mul, R.one_mul]


/-! ## Section 2d: Continuity of rcos, piHalf, Primitive Roots omega_m, and Complex m-th Roots -/

/-- Limit preserves non-strict upper bound. -/
theorem tendstoR_le {s : Nat → R} {L B : R} (hs : TendstoR s L) (hB : ∃ N0, ∀ n, N0 ≤ n → s n ≤ B) : L ≤ B := by
  rw [← not_lt]; intro hlt
  obtain ⟨N0, hN0⟩ := hB
  obtain ⟨N1, hN1⟩ := hs (L - B) (pos_iff_zero_lt.mp hlt)
  let n := max N0 N1
  have h1 := hN0 n (Nat.le_max_left _ _)
  have h2 := hN1 n (Nat.le_max_right _ _)
  rw [rabs_lt_iff] at h2
  have h3 : B < s n := by
    have p := add_lt_add_right h2.1 L
    rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-L) B, R.add_assoc, R.neg_add_cancel, R.add_zero] at p
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at p
    exact p
  exact lt_irrefl _ (lt_of_lt_of_le h3 h1)

/-- Limit preserves non-strict lower bound. -/
theorem tendstoR_ge {s : Nat → R} {L A : R} (hs : TendstoR s L) (hA : ∃ N0, ∀ n, N0 ≤ n → A ≤ s n) : A ≤ L := by
  rw [← not_lt]; intro hlt
  obtain ⟨N0, hN0⟩ := hA
  obtain ⟨N1, hN1⟩ := hs (A - L) (pos_iff_zero_lt.mp hlt)
  let n := max N0 N1
  have h1 := hN0 n (Nat.le_max_left _ _)
  have h2 := hN1 n (Nat.le_max_right _ _)
  rw [rabs_lt_iff] at h2
  have h3 : s n < A := by
    have p := add_lt_add_right h2.2 L
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at p
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at p
    exact p
  exact lt_irrefl _ (lt_of_le_of_lt h1 h3)

/-- Tail bound passed to the limit: for 2|x| <= K, |cexpI x - expISum x K| <= 2 * invFact (K+1) * |x|^{K+1}. -/
theorem cexpI_approx (x : R) (K : Nat) (hK : rabs x * ofNat 2 ≤ ofNat K) :
    cabs (cexpI x - expISum x K) ≤ ofNat 2 * (invFact (K + 1) * rpow (rabs x) (K + 1)) := by
  -- Use tendstoR_le on the norm sequence? Even simpler: direct epsilon argument!
  rw [← not_lt]; intro hlt
  let B := ofNat 2 * (invFact (K + 1) * rpow (rabs x) (K + 1))
  let ε := cabs (cexpI x - expISum x K) - B
  have hε : 0 < ε := pos_iff_zero_lt.mp hlt
  obtain ⟨N, hN⟩ := tendsto_cexpI x ε hε
  let n := max N K
  have h1 := hN n (Nat.le_max_left _ _)
  have h2 := expISum_diff_le x K hK K n (Nat.le_refl K) (Nat.le_max_right _ _)
  have hdecomp : cexpI x - expISum x K = (cexpI x - expISum x n) + (expISum x n - expISum x K) := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, ← C.add_assoc (-expISum x n),
        C.add_comm (-expISum x n), C.add_neg_cancel, C.zero_add]
  rw [hdecomp] at hlt
  have htri := cabs_add_le (cexpI x - expISum x n) (expISum x n - expISum x K)
  have hneg : cexpI x - expISum x n = -(expISum x n - cexpI x) := by
    apply C.ext
    · show (cexpI x).re - (expISum x n).re = -((expISum x n).re - (cexpI x).re)
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
    · show (cexpI x).im - (expISum x n).im = -((expISum x n).im - (cexpI x).im)
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
  rw [hneg, cabs_neg] at htri
  have hsum := lt_of_le_of_lt htri (lt_of_lt_of_le (add_lt_add_right h1 _) (R.add_le_add (R.le_refl _) h2))
  have hεB : ε + B = cabs (cexpI x - expISum x K) := by
    change cabs (cexpI x - expISum x K) - B + B = _
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [hεB, ← hneg, ← hdecomp] at hsum
  exact lt_irrefl _ hsum

/-- For |h| <= 1/2, |cexpI h - 1| <= 2 * |h| (using K = 1). -/
theorem cexpI_lipschitz_small {h : R} (hh : rabs h * ofNat 2 ≤ 1) :
    cabs (cexpI h - 1) ≤ ofNat 2 * rabs h := by
  have hK : rabs h * ofNat 2 ≤ ofNat 1 := hh
  have h1 := cexpI_approx h 1 hK
  -- expISum h 1 = 1 + I * ofR h
  have hexp1 : expISum h 1 = 1 + I * ofR h := by
    unfold expISum
    have hinv1 : invFact 1 = 1 := by
      show R.inv (ofNat 1) = 1
      have h1' : ofNat 1 = (1 : R) := rfl
      rw [h1']
      calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)
    rw [hinv1]
    have hofR1 : ofR (1 : R) = 1 := rfl
    rw [hofR1, C.one_mul, cpow, cpow, C.one_mul]
    rfl
  rw [hexp1] at h1
  have hdecomp : cexpI h - 1 = (cexpI h - (1 + I * ofR h)) + I * ofR h := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg]
    have hneg : -(1 + I * ofR h) = (-1 : C) + -(I * ofR h) := by
      apply C.ext <;> (show -(_ + _) = _ + _; exact R.neg_add _ _)
    rw [hneg, C.add_assoc (cexpI h), C.add_assoc (-1 : C), C.add_comm (-(I * ofR h)), C.add_neg_cancel, C.add_zero]
  rw [hdecomp]
  have htri := cabs_add_le (cexpI h - (1 + I * ofR h)) (I * ofR h)
  have hI : cabs (I * ofR h) = rabs h := by rw [cabs_mul, cabs_I, R.one_mul, cabs_ofR]
  rw [hI] at htri
  -- 2 * invFact 2 * |h|^2 = |h|^2 <= |h| (since |h| <= 1/2 <= 1)
  have hinv2 : ofNat 2 * invFact 2 = 1 := by
    unfold invFact fact
    have h2 : ofNat (2 * (1 * 1)) = ofNat 2 := rfl
    rw [h2]; exact R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2)))
  have hrem : ofNat 2 * (invFact 2 * rpow (rabs h) 2) ≤ rabs h := by
    rw [← R.mul_assoc, hinv2, R.one_mul, rpow, rpow, rpow_zero, R.one_mul]
    have hh1 : rabs h ≤ 1 := by
      have hle : rabs h ≤ rabs h * ofNat 2 := by
        rw [ofNat_two_eq, R.mul_add, R.mul_one]
        have := add_le_add_left (rabs_nonneg h) (rabs h); rwa [R.add_zero] at this
      exact le_trans hle hh
    have := mul_le_mul_of_nonneg_left hh1 (rabs_nonneg h); rwa [R.mul_one] at this
  have hsum := R.add_le_add (le_trans h1 hrem) (R.le_refl (rabs h))
  have h2h : rabs h + rabs h = ofNat 2 * rabs h := by rw [ofNat_two_eq, R.add_mul, R.one_mul]
  rw [h2h] at hsum
  exact le_trans htri hsum

/-- Continuity of rcos everywhere! -/
theorem continuousAt_rcos (c : R) : ContinuousAt rcos c := by
  intro ε hε
  have h2pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
  let δ := rmin (R.inv (ofNat 2)) (ε / ofNat 2)
  have hδ_pos : 0 < δ := lt_rmin (inv_pos h2pos) (div_pos hε h2pos)
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  have hhalf : rabs (x - c) * ofNat 2 ≤ 1 := by
    have h1 : rabs (x - c) ≤ R.inv (ofNat 2) := le_of_lt (lt_of_lt_of_le hx (rmin_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h2pos)
    rwa [R.inv_mul_cancel (ne_zero_of_pos h2pos)] at h2
  have hdiff : cexpI x - cexpI c = cexpI c * (cexpI (x - c) - 1) := by
    have h1 : cexpI x = cexpI c * cexpI (x - c) := by
      rw [← cexpI_add, R.sub_eq_add_neg, R.add_comm x (-c), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rw [h1, C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add]
    have hneg : cexpI c * (-1 : C) = -cexpI c := by
      apply C.ext
      · show (cexpI c).re * (-1) - (cexpI c).im * (-0) = -(cexpI c).re
        rw [R.mul_neg, R.mul_one, R.neg_zero, R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      · show (cexpI c).re * (-0) + (cexpI c).im * (-1) = -(cexpI c).im
        rw [R.neg_zero, R.mul_zero, R.zero_add, R.mul_neg, R.mul_one]
    rw [hneg]
  have h1 : rabs (rcos x - rcos c) ≤ cabs (cexpI x - cexpI c) := rabs_re_le_cabs (cexpI x - cexpI c)
  rw [hdiff, cabs_mul, cabs_cexpI, R.one_mul] at h1
  have h2 := le_trans h1 (cexpI_lipschitz_small hhalf)
  have h3 : ofNat 2 * rabs (x - c) < ofNat 2 * (ε / ofNat 2) :=
    mul_lt_mul_of_pos_left (lt_of_lt_of_le hx (rmin_le_right _ _)) h2pos
  have h4 : ofNat 2 * (ε / ofNat 2) = ε := by
    change ofNat 2 * (ε * R.inv (ofNat 2)) = ε
    rw [R.mul_comm ε (R.inv (ofNat 2)), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos h2pos), R.one_mul]
  rw [h4] at h3
  exact lt_of_le_of_lt h2 h3

/-- Explicit evaluation: expISum 2 4 has re = -131/315, and tail <= 2 * 2^5 / 5! = 64/120? Wait: K=4 => 2|x|=4 <= 4!
    Tail <= 2 * 2^5 / 120 = 64/120 = 8/15? Wait: -131/315 + 8/15 > 0! Use K = 6!
    For K = 6: re(expISum 2 6) = 1 - 2 + 2/3 - 4/45 = -19/45 (wait: 4/45 is k=4! k=0:1, k=2:-2, k=4:16/24=2/3, k=6:-64/720=-4/45).
    Sum up to k=6: 1 - 2 + 2/3 - 4/45 = -19/45 ≈ -0.4222.
    Tail at K=6: 2 * 2^7 / 7! = 256 / 5040 = 16 / 315 ≈ 0.0508!
    -19/45 + 16/315 = (-133 + 16)/315 = -117/315 < 0!! -/
def cpowQ (x y : Rat) : Nat → Rat × Rat
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := cpowQ x y n
    (a * x - b * y, a * y + b * x)

def expISumQ (q : Rat) : Nat → Rat × Rat
  | 0 => (1, 0)
  | n + 1 =>
    let (a, b) := expISumQ q n
    let (c, d) := cpowQ 0 q (n + 1)
    let f : Rat := ((fact (n + 1) : Nat) : Rat)⁻¹
    (a + f * c, b + f * d)

theorem ofRat_inv_eq (q : Rat) (hq : q ≠ 0) : R.inv (ofRat q) = ofRat (q⁻¹) := by
  have hne : ofRat q ≠ (0 : R) := fun hc => hq (by
    have h1 : ofRat q ≤ ofRat 0 := by rw [hc]; exact R.le_refl 0
    have h2 : ofRat 0 ≤ ofRat q := by rw [hc]; exact R.le_refl 0
    have q1 := ofRat_le_iff.mp h1
    have q2 := ofRat_le_iff.mp h2
    grind)
  calc R.inv (ofRat q) = R.inv (ofRat q) * 1 := (R.mul_one _).symm
    _ = R.inv (ofRat q) * (ofRat q * ofRat (q⁻¹)) := by rw [← ofRat_mul, Rat.mul_inv_cancel q hq]; rfl
    _ = (R.inv (ofRat q) * ofRat q) * ofRat (q⁻¹) := (R.mul_assoc _ _ _).symm
    _ = 1 * ofRat (q⁻¹) := by rw [R.inv_mul_cancel hne]
    _ = ofRat (q⁻¹) := R.one_mul _

theorem expISum_ofRat (q : Rat) (n : Nat) :
    expISum (ofRat q) n = ⟨ofRat (expISumQ q n).1, ofRat (expISumQ q n).2⟩ := by
  have hmul_rat : ∀ a b c d : Rat,
      (⟨ofRat a, ofRat b⟩ : C) * ⟨ofRat c, ofRat d⟩ = ⟨ofRat (a * c - b * d), ofRat (a * d + b * c)⟩ := by
    intro a b c d
    apply C.ext
    · show ofRat a * ofRat c - ofRat b * ofRat d = ofRat (a * c - b * d)
      rw [← ofRat_mul, ← ofRat_mul, R.sub_eq_add_neg, ← ofRat_neg, ← ofRat_add]; congr 1; grind
    · show ofRat a * ofRat d + ofRat b * ofRat c = ofRat (a * d + b * c)
      rw [← ofRat_mul, ← ofRat_mul, ← ofRat_add]
  have hadd_rat : ∀ a b c d : Rat,
      (⟨ofRat a, ofRat b⟩ : C) + ⟨ofRat c, ofRat d⟩ = ⟨ofRat (a + c), ofRat (b + d)⟩ := by
    intro a b c d; apply C.ext <;> (show ofRat _ + ofRat _ = ofRat _; exact (ofRat_add _ _).symm)
  have hIq : I * ofR (ofRat q) = ⟨ofRat 0, ofRat q⟩ := by
    apply C.ext
    · show ofRat 0 * ofRat q - ofRat 1 * ofRat 0 = ofRat 0
      rw [← ofRat_mul, ← ofRat_mul, R.sub_eq_add_neg, ← ofRat_neg, ← ofRat_add]; congr 1; grind
    · show ofRat 0 * ofRat 0 + ofRat 1 * ofRat q = ofRat q
      rw [← ofRat_mul, ← ofRat_mul, ← ofRat_add]; congr 1; grind
  have hcpow : ∀ k : Nat, cpow (I * ofR (ofRat q)) k = ⟨ofRat (cpowQ 0 q k).1, ofRat (cpowQ 0 q k).2⟩ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [cpow, ih, hIq, hmul_rat]; rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold expISum expISumQ
    rw [ih, hcpow (n + 1)]
    have hinvF : invFact (n + 1) = ofRat (((fact (n + 1) : Nat) : Rat)⁻¹) :=
      ofRat_inv_eq ((fact (n + 1) : Nat) : Rat) (by have := fact_pos (n + 1); exact_mod_cast Nat.ne_of_gt this)
    rw [hinvF]
    change ⟨ofRat (expISumQ q n).1, ofRat (expISumQ q n).2⟩ +
      (⟨ofRat (((fact (n + 1) : Nat) : Rat)⁻¹), ofRat 0⟩ : C) * ⟨ofRat (cpowQ 0 q (n + 1)).1, ofRat (cpowQ 0 q (n + 1)).2⟩ = _
    rw [hmul_rat, hadd_rat]
    apply C.ext <;> (congr 1; grind)

theorem rcos_two_neg : rcos (ofRat 2) < 0 := by
  have hK : rabs (ofRat 2) * ofNat 2 ≤ ofNat 6 := by
    rw [rabs_of_nonneg (ofRat_le_iff.mpr (by decide : (0 : Rat) ≤ 2))]
    show ofRat 2 * ofRat 2 ≤ ofRat 6
    rw [← ofRat_mul]; exact ofRat_le_iff.mpr (by grind)
  have happrox := cexpI_approx (ofRat 2) 6 hK
  have hre_diff : rabs (rcos (ofRat 2) - (expISum (ofRat 2) 6).re) ≤
      ofNat 2 * (invFact 7 * rpow (rabs (ofRat 2)) 7) :=
    le_trans (rabs_re_le_cabs (cexpI (ofRat 2) - expISum (ofRat 2) 6)) happrox
  have hsum6 : (expISum (ofRat 2) 6).re = ofRat (-19 / 45) := by
    rw [expISum_ofRat 2 6]
    show ofRat (expISumQ 2 6).1 = ofRat (-19 / 45)
    congr 1
    simp only [expISumQ, cpowQ, fact]
    grind
  have htail6 : ofNat 2 * (invFact 7 * rpow (rabs (ofRat 2)) 7) = ofRat (16 / 315) := by
    rw [rabs_of_nonneg (ofRat_le_iff.mpr (by decide : (0 : Rat) ≤ 2))]
    have hinv7 : invFact 7 = ofRat ((5040 : Rat)⁻¹) := ofRat_inv_eq 5040 (by decide)
    rw [hinv7]
    show ofRat 2 * (ofRat ((5040 : Rat)⁻¹) * rpow (ofRat 2) 7) = ofRat (16 / 315)
    simp only [rpow, R.one_mul, ← ofRat_mul]
    congr 1; grind
  rw [hsum6, htail6, rabs_le_iff] at hre_diff
  have hle : rcos (ofRat 2) ≤ ofRat (-19 / 45) + ofRat (16 / 315) := by
    have := add_le_add_left hre_diff.2 (ofRat (-19 / 45))
    rw [R.sub_eq_add_neg, R.add_comm (ofRat (-19 / 45)) (rcos (ofRat 2) + _), R.add_assoc, R.neg_add_cancel, R.add_zero] at this
    exact this
  rw [← ofRat_add] at hle
  exact lt_of_le_of_lt hle (ofRat_lt_iff.mpr (by grind : (-19 / 45 : Rat) + 16 / 315 < 0))

/-- For 0 < x <= 2, rsin x > 0!
    Proof: At K = 5 (since 2|x| <= 4 <= 5), expISum x 5 has im = x - x^3/6 + x^5/120,
    and tail <= 2 * x^6 / 720 = x^6 / 360.
    For 0 < x <= 2: x^2 <= 4, so:
    x - x^3/6 + x^5/120 - x^6/360 = x * (1 - x^2/6 + x^4/120 - x^5/360)
    >= x * (1 - 4/6 - 32/360) = x * (1/3 - 4/45) = x * 11/45 > 0!! -/
theorem rsin_pos_on_zero_two {x : R} (hx0 : 0 < x) (hx2 : x ≤ ofRat 2) : 0 < rsin x := by
  have hx_nn : 0 ≤ x := le_of_lt hx0
  have hK : rabs x * ofNat 2 ≤ ofNat 5 := by
    rw [rabs_of_nonneg hx_nn]
    have h1 : x * ofNat 2 ≤ ofRat 2 * ofNat 2 := mul_le_mul_of_nonneg_right hx2 (le_of_lt (ofNat_pos (by decide : 0 < 2)))
    have h2 : ofRat 2 * ofNat 2 ≤ ofNat 5 := by
      show ofRat 2 * ofRat 2 ≤ ofRat 5; rw [← ofRat_mul]; exact ofRat_le_iff.mpr (by grind)
    exact le_trans h1 h2
  have happrox := cexpI_approx x 5 hK
  have him_diff : rabs (rsin x - (expISum x 5).im) ≤ ofNat 2 * (invFact 6 * rpow (rabs x) 6) :=
    le_trans (rabs_im_le_cabs (cexpI x - expISum x 5)) happrox
  rw [rabs_of_nonneg hx_nn] at him_diff
  -- Compute (expISum x 5).im = x - invFact 3 * x^3 + invFact 5 * x^5
  have him5 : (expISum x 5).im = x - invFact 3 * rpow x 3 + invFact 5 * rpow x 5 := by
    have hIx : I * ofR x = ⟨0, x⟩ := by
      apply C.ext
      · show (0 : R) * x - 1 * 0 = 0; rw [R.zero_mul, R.mul_zero, R.sub_self]
      · show (0 : R) * 0 + 1 * x = x; rw [R.zero_mul, R.one_mul, R.zero_add]
    have hp2 : cpow (⟨0, x⟩ : C) 2 = ⟨-(x * x), 0⟩ := by
      apply C.ext
      · show (1 * 0 - 0 * x) * 0 - (1 * x + 0 * 0) * x = -(x * x)
        simp [R.zero_mul, R.mul_zero, R.one_mul, R.add_zero, R.sub_eq_add_neg, R.neg_zero, R.zero_add]
      · show (1 * 0 - 0 * x) * x + (1 * x + 0 * 0) * 0 = 0
        simp [R.zero_mul, R.mul_zero, R.add_zero, R.sub_self]
    have hp3 : cpow (⟨0, x⟩ : C) 3 = ⟨0, -(x * x * x)⟩ := by
      rw [cpow, hp2]
      apply C.ext
      · show -(x * x) * 0 - 0 * x = 0; rw [R.mul_zero, R.zero_mul, R.sub_self]
      · show -(x * x) * x + 0 * 0 = -(x * x * x); rw [R.zero_mul, R.add_zero, R.neg_mul]
    have hp4 : cpow (⟨0, x⟩ : C) 4 = ⟨x * x * x * x, 0⟩ := by
      rw [cpow, hp3]
      apply C.ext
      · show 0 * 0 - -(x * x * x) * x = x * x * x * x
        rw [R.zero_mul, R.neg_mul, R.sub_eq_add_neg, R.zero_add, R.neg_neg]
      · show 0 * x + -(x * x * x) * 0 = 0; rw [R.zero_mul, R.mul_zero, R.add_zero]
    have hp5 : cpow (⟨0, x⟩ : C) 5 = ⟨0, x * x * x * x * x⟩ := by
      rw [cpow, hp4]
      apply C.ext
      · show x * x * x * x * 0 - 0 * x = 0; rw [R.mul_zero, R.zero_mul, R.sub_self]
      · show x * x * x * x * x + 0 * 0 = x * x * x * x * x; rw [R.zero_mul, R.add_zero]
    have hinv1 : invFact 1 = 1 := by
      show R.inv (ofNat 1) = 1
      have h1' : ofNat 1 = (1 : R) := rfl; rw [h1']
      calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)
    have hadd_im : ∀ u v : C, (u + v).im = u.im + v.im := fun _ _ => rfl
    have hofR_mul_im : ∀ (r : R) (u : C), (ofR r * u).im = r * u.im := fun r u => by
      show r * u.im + 0 * u.re = r * u.im; rw [R.zero_mul, R.add_zero]
    have hp1 : cpow (⟨0, x⟩ : C) 1 = ⟨0, x⟩ := C.one_mul _
    simp only [expISum, hIx, hp1, hp2, hp3, hp4, hp5, hinv1, hadd_im, hofR_mul_im]
    show 0 + 1 * x + invFact 2 * 0 + invFact 3 * -(x * x * x) + invFact 4 * 0 + invFact 5 * (x * x * x * x * x) =
      x - invFact 3 * rpow x 3 + invFact 5 * rpow x 5
    simp only [R.zero_add, R.one_mul, R.mul_zero, R.add_zero, R.mul_neg, rpow, R.sub_eq_add_neg]
  -- Now bound: x - invFact 3 * x^3 + invFact 5 * x^5 - 2 * invFact 6 * x^6 > 0!
  rw [him5, rabs_le_iff] at him_diff
  have hlo : (x - invFact 3 * rpow x 3 + invFact 5 * rpow x 5) - ofNat 2 * (invFact 6 * rpow x 6) ≤ rsin x := by
    have := add_le_add_left him_diff.1 (x - invFact 3 * rpow x 3 + invFact 5 * rpow x 5)
    rw [R.sub_eq_add_neg (rsin x), R.add_comm (x - invFact 3 * rpow x 3 + invFact 5 * rpow x 5) (rsin x + _),
        R.add_assoc (rsin x), R.neg_add_cancel, R.add_zero] at this
    exact this
  -- Drop + invFact 5 * x^5 >= 0, and bound invFact 3 * x^3 + 2 * invFact 6 * x^6 <= x * (4/6 + 64/720) = x * 34/45 < x!
  have h5nn : 0 ≤ invFact 5 * rpow x 5 := mul_nonneg (le_of_lt (invFact_pos 5)) (rpow_nonneg hx_nn 5)
  have hinv3 : invFact 3 = ofRat (6⁻¹) := ofRat_inv_eq 6 (by decide)
  have hinv6 : invFact 6 = ofRat (720⁻¹) := ofRat_inv_eq 720 (by decide)
  have hx2_le : rpow x 2 ≤ ofRat 4 := by
    have := rpow_le_rpow hx_nn hx2 2
    have h4 : rpow (ofRat 2) 2 = ofRat 4 := by simp only [rpow, R.one_mul, ← ofRat_mul]; congr 1; grind
    rwa [h4] at this
  have hx5_le : rpow x 5 ≤ ofRat 32 := by
    have := rpow_le_rpow hx_nn hx2 5
    have h32 : rpow (ofRat 2) 5 = ofRat 32 := by simp only [rpow, R.one_mul, ← ofRat_mul]; congr 1; grind
    rwa [h32] at this
  have ht1 : invFact 3 * rpow x 3 ≤ x * ofRat (4 / 6) := by
    have hx3 : rpow x 3 = x * rpow x 2 := by rw [rpow, rpow, rpow, rpow_zero, R.one_mul, R.mul_comm (x * x) x]
    rw [hinv3, hx3, R.mul_comm (ofRat 6⁻¹), R.mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx_nn
    have := mul_le_mul_of_nonneg_right hx2_le (ofRat_le_iff.mpr (by grind : (0 : Rat) ≤ 6⁻¹))
    rw [← ofRat_mul] at this
    have heq : (4 : Rat) * 6⁻¹ = 4 / 6 := by grind
    rwa [heq] at this
  have ht2 : ofNat 2 * (invFact 6 * rpow x 6) ≤ x * ofRat (64 / 720) := by
    have hx6 : rpow x 6 = x * rpow x 5 := by
      have : rpow x 6 = rpow x (1 + 5) := rfl
      rw [this, rpow_add, rpow_one]
    rw [hinv6, hx6]
    have hrearr : ofNat 2 * (ofRat 720⁻¹ * (x * rpow x 5)) = x * (ofRat 2 * (ofRat 720⁻¹ * rpow x 5)) := by
      show ofRat 2 * (ofRat 720⁻¹ * (x * rpow x 5)) = x * (ofRat 2 * (ofRat 720⁻¹ * rpow x 5))
      rw [← R.mul_assoc (ofRat 720⁻¹) x, R.mul_comm (ofRat 720⁻¹) x, R.mul_assoc x (ofRat 720⁻¹),
          ← R.mul_assoc (ofRat 2) x, R.mul_comm (ofRat 2) x, R.mul_assoc x (ofRat 2)]
    rw [hrearr]
    apply mul_le_mul_of_nonneg_left _ hx_nn
    have h1 := mul_le_mul_of_nonneg_left hx5_le (ofRat_le_iff.mpr (by grind : (0 : Rat) ≤ 720⁻¹))
    have h2 := mul_le_mul_of_nonneg_left h1 (ofRat_le_iff.mpr (by grind : (0 : Rat) ≤ 2))
    rw [← ofRat_mul, ← ofRat_mul] at h2
    have heq : (2 : Rat) * (720⁻¹ * 32) = 64 / 720 := by grind
    rwa [heq] at h2
  have hsum_neg : invFact 3 * rpow x 3 + ofNat 2 * (invFact 6 * rpow x 6) ≤ x * ofRat (34 / 45) := by
    have h := R.add_le_add ht1 ht2
    rw [← R.mul_add, ← ofRat_add] at h
    have heq : (4 / 6 : Rat) + 64 / 720 = 34 / 45 := by grind
    rwa [heq] at h
  have hpos_diff : 0 < x - (invFact 3 * rpow x 3 + ofNat 2 * (invFact 6 * rpow x 6)) := by
    have h1 : x * ofRat (11 / 45) ≤ x - (invFact 3 * rpow x 3 + ofNat 2 * (invFact 6 * rpow x 6)) := by
      have h2 := add_le_add_left (neg_le_neg hsum_neg) x
      have h3 : x + -(x * ofRat (34 / 45)) = x * ofRat (11 / 45) := by
        calc x + -(x * ofRat (34 / 45)) = x * 1 + x * ofRat (-(34 / 45)) := by rw [R.mul_one, ofRat_neg, R.mul_neg]
          _ = x * (ofRat 1 + ofRat (-(34 / 45))) := (R.mul_add _ _ _).symm
          _ = x * ofRat (11 / 45) := by rw [← ofRat_add]; congr 1; grind
      rw [h3] at h2; exact h2
    exact lt_of_lt_of_le (mul_pos hx0 (ofRat_lt_iff.mpr (by grind : (0 : Rat) < 11 / 45))) h1
  have hge : x - (invFact 3 * rpow x 3 + ofNat 2 * (invFact 6 * rpow x 6)) ≤
      (x - invFact 3 * rpow x 3 + invFact 5 * rpow x 5) - ofNat 2 * (invFact 6 * rpow x 6) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    have h1 : x + (-(invFact 3 * rpow x 3) + -(ofNat 2 * (invFact 6 * rpow x 6))) =
        (x + -(invFact 3 * rpow x 3)) + -(ofNat 2 * (invFact 6 * rpow x 6)) := (R.add_assoc _ _ _).symm
    rw [h1]
    have h2 : x + -(invFact 3 * rpow x 3) ≤ x + -(invFact 3 * rpow x 3) + invFact 5 * rpow x 5 := by
      have := add_le_add_left h5nn (x + -(invFact 3 * rpow x 3)); rwa [R.add_zero] at this
    exact R.add_le_add h2 (R.le_refl _)
  exact lt_of_lt_of_le (lt_of_lt_of_le hpos_diff hge) hlo

/-- Existence of pi/2 in (0, 2) with rcos(pi/2) = 0 and rsin(pi/2) = 1. -/
theorem exists_piHalf : ∃ p : R, 0 < p ∧ p ≤ ofRat 2 ∧ rcos p = 0 ∧ rsin p = 1 := by
  have hfa : (-rcos (ofRat 0)) ≤ 0 := by
    have h0 : rcos (ofRat 0) = 1 := congrArg C.re cexpI_zero
    rw [h0]
    have := neg_le_neg (le_of_lt zero_lt_one); rwa [R.neg_zero] at this
  have hfb : 0 < (-rcos (ofRat 2)) := neg_pos_iff.mpr rcos_two_neg
  have hcont : ∀ c : R, ofRat 0 ≤ c → c ≤ ofRat 2 → ContinuousAt (fun t => -rcos t) c := by
    intro c _ _ ε hε
    obtain ⟨δ, hδ, hδc⟩ := continuousAt_rcos c ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have : -rcos x - -rcos c = -(rcos x - rcos c) := by rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    rw [this, rabs_neg]; exact hδc x hx
  obtain ⟨p, hp0, hp2, hpeq⟩ := bisect_root (fun t => -rcos t) 0 2 (by decide) hfa hfb hcont
  have hcos_p : rcos p = 0 := by
    calc rcos p = -(-rcos p) := (R.neg_neg _).symm
      _ = -(0 : R) := by rw [hpeq]
      _ = 0 := R.neg_zero
  have hp_pos : 0 < p := by
    rcases hp0 with hlt | heq
    · exact hlt
    · exfalso
      have h0 : rcos (ofRat 0) = 1 := congrArg C.re cexpI_zero
      rw [← heq, h0] at hcos_p
      exact lt_irrefl 0 (hcos_p ▸ zero_lt_one)
  have hsin_pos : 0 < rsin p := rsin_pos_on_zero_two hp_pos hp2
  have hsin_sq : rsin p * rsin p = 1 := by
    have h1 := cabs_sq (cexpI p)
    rw [cabs_cexpI, R.one_mul] at h1
    show rsin p * rsin p = 1
    have hns : (cexpI p).normSq = rcos p * rcos p + rsin p * rsin p := rfl
    rw [hns, hcos_p, R.zero_mul, R.zero_add] at h1
    exact h1.symm
  have hsin_one : rsin p = 1 := by
    apply nthRoot_unique (m := 2) (by omega) (le_of_lt hsin_pos) (le_of_lt zero_lt_one)
    simp only [rpow, R.one_mul, hsin_sq]
  exact ⟨p, hp_pos, hp2, hcos_p, hsin_one⟩

noncomputable def piHalf : R := Classical.choose exists_piHalf
theorem piHalf_pos : 0 < piHalf := (Classical.choose_spec exists_piHalf).1
theorem piHalf_le_two : piHalf ≤ ofRat 2 := (Classical.choose_spec exists_piHalf).2.1
theorem rcos_piHalf : rcos piHalf = 0 := (Classical.choose_spec exists_piHalf).2.2.1
theorem rsin_piHalf : rsin piHalf = 1 := (Classical.choose_spec exists_piHalf).2.2.2
theorem cexpI_piHalf : cexpI piHalf = I := C.ext rcos_piHalf rsin_piHalf

theorem cexpI_two_piHalf : cexpI (ofNat 2 * piHalf) = (-1 : C) := by
  rw [ofNat_two_eq, R.add_mul, R.one_mul, cexpI_add, cexpI_piHalf]
  apply C.ext
  · show (0 : R) * 0 - 1 * 1 = -1; rw [R.zero_mul, R.one_mul, R.sub_eq_add_neg, R.zero_add]
  · show (0 : R) * 1 + 1 * 0 = -0; rw [R.zero_mul, R.mul_zero, R.add_zero, R.neg_zero]

theorem cexpI_four_piHalf : cexpI (ofNat 4 * piHalf) = 1 := by
  have h4 : ofNat 4 * piHalf = ofNat 2 * piHalf + ofNat 2 * piHalf := by
    have h42 : ofNat 4 = ofNat 2 + ofNat 2 := by rw [← ofNat_add]
    rw [h42, R.add_mul]
  rw [h4, cexpI_add, cexpI_two_piHalf]
  apply C.ext
  · show (-1 : R) * (-1) - (-0) * (-0) = 1
    rw [R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, R.neg_zero, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · show (-1 : R) * (-0) + (-0) * (-1) = 0
    rw [R.neg_zero, R.mul_zero, R.zero_mul, R.add_zero]

/-- On (0, 2*piHalf), rsin x > 0! -/
theorem rsin_pos_on_zero_pi {x : R} (hx0 : 0 < x) (hxpi : x < ofNat 2 * piHalf) : 0 < rsin x := by
  by_cases h1 : x ≤ piHalf
  · exact rsin_pos_on_zero_two hx0 (le_trans h1 piHalf_le_two)
  · -- x = 2*piHalf - y where 0 < y < piHalf; sin(2*piHalf - y) = sin(y) > 0!
    have hgt : piHalf < x := not_le.mp h1
    let y := ofNat 2 * piHalf - x
    have hy0 : 0 < y := pos_iff_zero_lt.mp hxpi
    have hy_lt : y < piHalf := by
      have h2p : ofNat 2 * piHalf = piHalf + piHalf := by rw [ofNat_two_eq, R.add_mul, R.one_mul]
      show ofNat 2 * piHalf - x < piHalf
      rw [h2p, R.sub_eq_add_neg]
      have hneg := neg_lt_neg hgt
      have h1 := add_lt_add_left hneg (piHalf + piHalf)
      rw [R.add_assoc piHalf piHalf (-piHalf), R.add_neg_cancel, R.add_zero] at h1
      exact h1
    have hsin_eq : rsin x = rsin y := by
      have hx_eq : x = ofNat 2 * piHalf + (-y) := by
        show x = ofNat 2 * piHalf + -(ofNat 2 * piHalf - x)
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hcexp : cexpI x = (-1 : C) * conj (cexpI y) := by
        rw [hx_eq, cexpI_add, cexpI_two_piHalf, cexpI_neg]
      have him : rsin x = ((-1 : C) * conj (cexpI y)).im := congrArg C.im hcexp
      rw [him]
      show (-1 : R) * (-rsin y) + (-0) * rcos y = rsin y
      rw [R.neg_zero, R.zero_mul, R.add_zero, R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul]
    rw [hsin_eq]
    exact rsin_pos_on_zero_two hy0 (le_trans (le_of_lt hy_lt) piHalf_le_two)

/-- For 0 < x < 4*piHalf, cexpI x != 1! -/
theorem cexpI_ne_one_of_pos_lt_two_pi {x : R} (hx0 : 0 < x) (hx : x < ofNat 4 * piHalf) :
    cexpI x ≠ 1 := by
  intro heq
  by_cases h1 : x < ofNat 2 * piHalf
  · have hsin := rsin_pos_on_zero_pi hx0 h1
    have h0 : rsin x = 0 := congrArg C.im heq
    exact lt_irrefl 0 (h0 ▸ hsin)
  · have hge : ofNat 2 * piHalf ≤ x := not_lt.mp h1
    rcases hge with hgt | hxeq
    · -- x = 4*piHalf - y with 0 < y < 2*piHalf; sin(x) = -sin(y) < 0!
      let y := ofNat 4 * piHalf - x
      have hy0 : 0 < y := pos_iff_zero_lt.mp hx
      have hypi : y < ofNat 2 * piHalf := by
        have h42 : ofNat 4 * piHalf = ofNat 2 * piHalf + ofNat 2 * piHalf := by
          have : ofNat 4 = ofNat 2 + ofNat 2 := by rw [← ofNat_add]
          rw [this, R.add_mul]
        show ofNat 4 * piHalf - x < ofNat 2 * piHalf
        rw [h42, R.sub_eq_add_neg]
        have h1 := add_lt_add_left (neg_lt_neg hgt) (ofNat 2 * piHalf + ofNat 2 * piHalf)
        rw [R.add_assoc (ofNat 2 * piHalf) (ofNat 2 * piHalf) (-(ofNat 2 * piHalf)), R.add_neg_cancel, R.add_zero] at h1
        exact h1
      have hsin_y := rsin_pos_on_zero_pi hy0 hypi
      have hx_eq : x = ofNat 4 * piHalf + (-y) := by
        show x = ofNat 4 * piHalf + -(ofNat 4 * piHalf - x)
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hcexp : cexpI x = conj (cexpI y) := by
        rw [hx_eq, cexpI_add, cexpI_four_piHalf, C.one_mul, cexpI_neg]
      have h0 : -rsin y = 0 := by
        have := congrArg C.im (hcexp.symm.trans heq); exact this
      have hsy0 : rsin y = 0 := by
        calc rsin y = -(-rsin y) := (R.neg_neg _).symm
          _ = -(0 : R) := by rw [h0]
          _ = 0 := R.neg_zero
      exact lt_irrefl 0 (hsy0 ▸ hsin_y)
    · subst hxeq
      rw [cexpI_two_piHalf] at heq
      have hre : (-1 : R) = 1 := congrArg C.re heq
      have hlt : (-1 : R) < 1 := lt_trans (by rw [← neg_pos_iff, R.neg_neg]; exact zero_lt_one) zero_lt_one
      rw [hre] at hlt
      exact lt_irrefl 1 hlt

/-- Primitive m-th root of unity omega m = e^{2 pi i / m}. -/
noncomputable def omega (m : Nat) : C := cexpI (ofNat 4 * piHalf / ofNat m)

theorem cabs_omega (m : Nat) : cabs (omega m) = 1 := cabs_cexpI _

theorem omega_pow_m {m : Nat} (hm : 1 ≤ m) : cpow (omega m) m = 1 := by
  unfold omega
  rw [cexpI_cpow]
  have hne : ofNat m ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by omega))
  have heq : ofNat m * (ofNat 4 * piHalf / ofNat m) = ofNat 4 * piHalf := by
    change ofNat m * (ofNat 4 * piHalf * R.inv (ofNat m)) = ofNat 4 * piHalf
    rw [R.mul_comm (ofNat 4 * piHalf), ← R.mul_assoc, R.mul_inv_cancel hne, R.one_mul]
  rw [heq]; exact cexpI_four_piHalf

theorem omega_pow_ne_one {m j : Nat} (hj0 : 0 < j) (hjm : j < m) : cpow (omega m) j ≠ 1 := by
  unfold omega
  rw [cexpI_cpow]
  have hm_pos : (0 : R) < ofNat m := ofNat_pos (by omega)
  have hj_pos : (0 : R) < ofNat j := ofNat_pos hj0
  have h4p : 0 < ofNat 4 * piHalf := mul_pos (ofNat_pos (by decide : 0 < 4)) piHalf_pos
  have hx0 : 0 < ofNat j * (ofNat 4 * piHalf / ofNat m) := mul_pos hj_pos (div_pos h4p hm_pos)
  have hx_lt : ofNat j * (ofNat 4 * piHalf / ofNat m) < ofNat 4 * piHalf := by
    have hj_lt : ofNat j < ofNat m := ofRat_lt_iff.mpr (by exact_mod_cast hjm)
    have h1 := mul_lt_mul_of_pos_left hj_lt (div_pos h4p hm_pos)
    rw [R.mul_comm (ofNat 4 * piHalf / ofNat m) (ofNat j), R.mul_comm (ofNat 4 * piHalf / ofNat m) (ofNat m)] at h1
    have h2 : ofNat m * (ofNat 4 * piHalf / ofNat m) = ofNat 4 * piHalf := by
      change ofNat m * (ofNat 4 * piHalf * R.inv (ofNat m)) = ofNat 4 * piHalf
      rw [R.mul_comm (ofNat 4 * piHalf), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hm_pos), R.one_mul]
    rwa [h2] at h1
  exact cexpI_ne_one_of_pos_lt_two_pi hx0 hx_lt

theorem omega_pow_ne {m i j : Nat} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    cpow (omega m) i ≠ cpow (omega m) j := by
  have aux : ∀ a b : Nat, a < b → b < m → cpow (omega m) a = cpow (omega m) b → False := by
    intro a b hab hbm heq
    have hdiff : cpow (omega m) (b - a) = 1 := by
      have hb_eq : b = a + (b - a) := by omega
      rw [hb_eq, cpow_add] at heq
      have hinv : cpow (omega m) a ≠ 0 := fun hc => by
        have h1 := cabs_cpow (omega m) a
        rw [hc, cabs_zero, cabs_omega] at h1
        have h1pow : ∀ k : Nat, rpow (1 : R) k = 1 := fun k => by
          induction k with | zero => rfl | succ k ih => rw [rpow_succ, ih, R.mul_one]
        rw [h1pow a] at h1; exact lt_irrefl 0 (h1 ▸ zero_lt_one)
      calc cpow (omega m) (b - a) = 1 * cpow (omega m) (b - a) := (C.one_mul _).symm
        _ = (C.inv (cpow (omega m) a) * cpow (omega m) a) * cpow (omega m) (b - a) := by
            rw [C.mul_comm (C.inv _), C.mul_inv_cancel hinv]
        _ = C.inv (cpow (omega m) a) * (cpow (omega m) a * cpow (omega m) (b - a)) := C.mul_assoc _ _ _
        _ = C.inv (cpow (omega m) a) * cpow (omega m) a := by rw [← heq]
        _ = 1 := by rw [C.mul_comm, C.mul_inv_cancel hinv]
    exact omega_pow_ne_one (by omega) (by omega) hdiff
  intro heq
  by_cases hlt : i < j
  · exact aux i j hlt hj heq
  · exact aux j i (by omega) hi heq.symm

/-- Existence of polar angle for any unit complex number u (cabs u = 1):
    ∃ φ : R, cexpI φ = u. -/
theorem exists_polar_unit {u : C} (hu : cabs u = 1) : ∃ φ : R, cexpI φ = u := by
  -- Use bisect_root on f(t) = u.re - rcos t on [0, 4] (wait: 2*piHalf <= 4, and rcos(2*piHalf) = -1!)
  -- Even cleaner: use bisect_root on g(s) = u.re - rcos (s * (2 * piHalf)) on [0, 1]!
  -- At s = 0: g(0) = u.re - 1 <= 0. At s = 1: g(1) = u.re + 1 >= 0!
  have hu_le : rabs u.re ≤ 1 := by rw [← hu]; exact rabs_re_le_cabs u
  rw [rabs_le_iff] at hu_le
  by_cases hneg1 : u.re = -1
  · -- u = -1 = cexpI (2 * piHalf)
    have him0 : u.im = 0 := by
      have hsq := cabs_sq u
      rw [hu, R.one_mul] at hsq
      have hns : u.normSq = u.re * u.re + u.im * u.im := rfl
      rw [hns, hneg1, R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul] at hsq
      have him2 : u.im * u.im = 0 := by
        have := add_le_add_left (R.le_refl (u.im * u.im)) (1 : R)
        calc u.im * u.im = -1 + (1 + u.im * u.im) := by rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
          _ = -1 + 1 := by rw [← hsq]
          _ = 0 := R.neg_add_cancel 1
      apply Classical.byContradiction; intro hne
      have h1 : u.im * u.im * R.inv u.im = 0 := by rw [him2, R.zero_mul]
      rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one] at h1; exact hne h1
    refine ⟨ofNat 2 * piHalf, ?_⟩
    rw [cexpI_two_piHalf]
    apply C.ext; exact hneg1.symm; show -(0 : R) = u.im; rw [R.neg_zero, him0]
  · have hfb : 0 < u.re - rcos (ofRat 1 * (ofNat 2 * piHalf)) := by
      rw [show ofRat 1 = (1 : R) from rfl, R.one_mul]
      have hcos_pi : rcos (ofNat 2 * piHalf) = -1 := congrArg C.re cexpI_two_piHalf
      rw [hcos_pi, R.sub_eq_add_neg, R.neg_neg]
      rcases hu_le.1 with hlt | heq
      · have := add_lt_add_right hlt 1; rwa [R.neg_add_cancel] at this
      · exfalso; exact hneg1 heq.symm
    have hfa : u.re - rcos (ofRat 0 * (ofNat 2 * piHalf)) ≤ 0 := by
      rw [show ofRat 0 = (0 : R) from rfl, R.zero_mul]
      have hcos0 : rcos 0 = 1 := congrArg C.re cexpI_zero
      rw [hcos0, R.sub_eq_add_neg]
      have := add_le_add_left hu_le.2 (-1)
      rw [R.add_comm (-1) u.re, R.add_comm (-1) 1, R.add_neg_cancel] at this
      exact this
    have hcont : ∀ c : R, ofRat 0 ≤ c → c ≤ ofRat 1 → ContinuousAt (fun s => u.re - rcos (s * (ofNat 2 * piHalf))) c := by
      intro c _ _ ε hε
      obtain ⟨δ, hδ, hδc⟩ := continuousAt_rcos (c * (ofNat 2 * piHalf)) ε hε
      have h2p : 0 < ofNat 2 * piHalf := mul_pos (ofNat_pos (by decide : 0 < 2)) piHalf_pos
      refine ⟨δ / (ofNat 2 * piHalf), div_pos hδ h2p, fun x hx => ?_⟩
      have hdiff1 : (u.re - rcos (x * (ofNat 2 * piHalf))) - (u.re - rcos (c * (ofNat 2 * piHalf))) =
          -(rcos (x * (ofNat 2 * piHalf)) - rcos (c * (ofNat 2 * piHalf))) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.neg_add, R.neg_neg]
        calc u.re + -rcos (x * (ofNat 2 * piHalf)) + (-u.re + rcos (c * (ofNat 2 * piHalf)))
            = (u.re + -u.re) + (-rcos (x * (ofNat 2 * piHalf)) + rcos (c * (ofNat 2 * piHalf))) := by
              rw [R.add_assoc, ← R.add_assoc (-rcos (x * (ofNat 2 * piHalf))), R.add_comm (-rcos (x * (ofNat 2 * piHalf))) (-u.re),
                  R.add_assoc (-u.re), ← R.add_assoc]
          _ = -rcos (x * (ofNat 2 * piHalf)) + rcos (c * (ofNat 2 * piHalf)) := by rw [R.add_neg_cancel, R.zero_add]
      rw [hdiff1, rabs_neg]
      apply hδc
      have hmul : x * (ofNat 2 * piHalf) - c * (ofNat 2 * piHalf) = (x - c) * (ofNat 2 * piHalf) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_mul, R.neg_mul]
      rw [hmul, rabs_mul, rabs_of_nonneg (le_of_lt h2p)]
      have hlt := mul_lt_mul_of_pos_left hx h2p
      rw [R.mul_comm (ofNat 2 * piHalf) (rabs (x - c))] at hlt
      have heq : ofNat 2 * piHalf * (δ / (ofNat 2 * piHalf)) = δ := by
        change ofNat 2 * piHalf * (δ * R.inv (ofNat 2 * piHalf)) = δ
        rw [R.mul_comm δ, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos h2p), R.one_mul]
      rwa [heq] at hlt
    obtain ⟨s, _, _, hseq⟩ := bisect_root (fun s => u.re - rcos (s * (ofNat 2 * piHalf))) 0 1 (by decide) hfa hfb hcont
    let φ := s * (ofNat 2 * piHalf)
    have hcos_eq : rcos φ = u.re := by
      calc rcos φ = rcos φ + (u.re - rcos φ) := by rw [hseq, R.add_zero]
        _ = u.re := by rw [R.sub_eq_add_neg, R.add_comm u.re, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hsin_sq : rsin φ * rsin φ = u.im * u.im := by
      have h1 := cabs_sq (cexpI φ); rw [cabs_cexpI, R.one_mul] at h1
      have h2 := cabs_sq u; rw [hu, R.one_mul] at h2
      have hns1 : rcos φ * rcos φ + rsin φ * rsin φ = 1 := h1.symm
      have hns2 : u.re * u.re + u.im * u.im = 1 := h2.symm
      rw [hcos_eq] at hns1
      calc rsin φ * rsin φ = -(u.re * u.re) + (u.re * u.re + rsin φ * rsin φ) := by rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
        _ = -(u.re * u.re) + (u.re * u.re + u.im * u.im) := by rw [hns1, hns2]
        _ = u.im * u.im := by rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
    have hpm : rsin φ = u.im ∨ -rsin φ = u.im := by
      have hdiff : (rsin φ - u.im) * (rsin φ + u.im) = 0 := by
        rw [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_add, R.neg_mul, R.neg_mul, R.mul_comm u.im (rsin φ)]
        rw [R.add_assoc, ← R.add_assoc (rsin φ * u.im) (-(rsin φ * u.im)), R.add_neg_cancel, R.zero_add]
        rw [hsin_sq, R.add_neg_cancel]
      by_cases h1 : rsin φ - u.im = 0
      · left; calc rsin φ = (rsin φ - u.im) + u.im := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
          _ = u.im := by rw [h1, R.zero_add]
      · right
        have h2 : rsin φ + u.im = 0 := by
          have := congrArg (fun t => R.inv (rsin φ - u.im) * t) hdiff
          rw [R.mul_zero, ← R.mul_assoc, R.inv_mul_cancel h1, R.one_mul] at this; exact this
        calc -rsin φ = -rsin φ + (rsin φ + u.im) := by rw [h2, R.add_zero]
          _ = u.im := by rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
    rcases hpm with hpos | hneg
    · exact ⟨φ, C.ext hcos_eq hpos⟩
    · refine ⟨-φ, ?_⟩
      rw [cexpI_neg]
      exact C.ext hcos_eq hneg

/-- Every nonzero complex number has an exact m-th root! -/
theorem exists_cmplx_nthRoot (m : Nat) (hm : 1 ≤ m) (z : C) (hz : z ≠ 0) :
    ∃ ζ : C, cpow ζ m = z := by
  have hr_pos : 0 < cabs z := cabs_pos hz
  let u : C := ofR (R.inv (cabs z)) * z
  have hu : cabs u = 1 := by
    rw [cabs_mul, cabs_ofR, rabs_of_nonneg (le_of_lt (inv_pos hr_pos)), R.inv_mul_cancel (ne_zero_of_pos hr_pos)]
  obtain ⟨φ, hφ⟩ := exists_polar_unit hu
  let r := nthRoot m (cabs z)
  let ζ := ofR r * cexpI (φ / ofNat m)
  refine ⟨ζ, ?_⟩
  rw [cpow_mul_base, cexpI_cpow]
  have hofR_pow : ∀ (x : R) (k : Nat), cpow (ofR x) k = ofR (rpow x k) := by
    intro x k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [cpow, ih, rpow_succ]
      apply C.ext
      · show rpow x k * x - 0 * 0 = rpow x k * x; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      · show rpow x k * 0 + 0 * x = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
  rw [hofR_pow, nthRoot_pow hm (cabs_nonneg z)]
  have hφm : ofNat m * (φ / ofNat m) = φ := by
    change ofNat m * (φ * R.inv (ofNat m)) = φ
    rw [R.mul_comm φ, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by omega))), R.one_mul]
  rw [hφm, hφ]
  show ofR (cabs z) * (ofR (R.inv (cabs z)) * z) = z
  rw [← C.mul_assoc]
  have h1 : ofR (cabs z) * ofR (R.inv (cabs z)) = 1 := by
    apply C.ext
    · show cabs z * R.inv (cabs z) - 0 * 0 = 1
      rw [R.mul_inv_cancel (ne_zero_of_pos hr_pos), R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    · show cabs z * 0 + 0 * R.inv (cabs z) = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
  rw [h1, C.one_mul]


/-! ## Section 3: Djakov-Mityagin Admissible Walks X_n^+(F_m), Weights h_1, h, and Exact DP Equivalence -/

/-- Sum of a list of C. -/
def listCSum : List C → C
  | [] => 0
  | x :: xs => x + listCSum xs

/-- Sum of a list of R. -/
def listRSum : List R → R
  | [] => 0
  | x :: xs => x + listRSum xs

theorem listCSum_append (l1 l2 : List C) : listCSum (l1 ++ l2) = listCSum l1 + listCSum l2 := by
  induction l1 with
  | nil => simp [listCSum, C.zero_add]
  | cons x xs ih => simp [listCSum, ih, C.add_assoc]

theorem listRSum_append (l1 l2 : List R) : listRSum (l1 ++ l2) = listRSum l1 + listRSum l2 := by
  induction l1 with
  | nil => simp [listRSum, R.zero_add]
  | cons x xs ih => simp [listRSum, ih, R.add_assoc]

theorem listCSum_map_mul (c : C) (f : α → C) (l : List α) :
    listCSum (l.map (fun x => c * f x)) = c * listCSum (l.map f) := by
  induction l with
  | nil => simp [listCSum, C.mul_zero]
  | cons x xs ih => simp [listCSum, ih, C.mul_add]

theorem listRSum_map_mul (c : R) (f : α → R) (l : List α) :
    listRSum (l.map (fun x => c * f x)) = c * listRSum (l.map f) := by
  induction l with
  | nil => simp [listRSum, R.mul_zero]
  | cons x xs ih => simp [listRSum, ih, R.mul_add]

theorem listCSum_flatMap (f : α → List β) (g : β → C) (l : List α) :
    listCSum ((l.flatMap f).map g) = listCSum (l.map (fun x => listCSum ((f x).map g))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, listCSum_append, List.map_cons, listCSum, ih]

theorem listRSum_flatMap (f : α → List β) (g : β → R) (l : List α) :
    listRSum ((l.flatMap f).map g) = listRSum (l.map (fun x => listRSum ((f x).map g))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, listRSum_append, List.map_cons, listRSum, ih]

/-- Denominator d(n, k) = n^2 - (-n + 2k)^2 = 4 * k * (n - k) for 1 <= k <= n - 1. -/
def denomNat (n k : Nat) : Nat := 4 * k * (n - k)

theorem denomNat_eq_sq_diff (n k : Nat) (hk : k ≤ n) :
    (denomNat n k : Int) = (n : Int) * (n : Int) - (-(n : Int) + 2 * (k : Int)) * (-(n : Int) + 2 * (k : Int)) := by
  unfold denomNat
  have hsub : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := Int.ofNat_sub hk
  grind

theorem denomNat_pos {n k : Nat} (hk1 : 1 ≤ k) (hkn : k < n) : 0 < denomNat n k := by
  unfold denomNat
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

/-- Exact Djakov-Mityagin F_m^+-admissible walk from -n to n (steps r_t in {1, ..., m} represent +2*r_t). -/
def IsAdmissibleWalk (m n : Nat) (steps : List Nat) : Prop :=
  2 ≤ steps.length ∧ (∀ r ∈ steps, 1 ≤ r ∧ r ≤ m) ∧ steps.sum = n

/-- Automatic admissibility of intermediate vertices j(t) = -n + 2*s_t for any positive walk. -/
theorem admissible_intermediate_vertices {m n : Nat} {steps : List Nat}
    (hw : IsAdmissibleWalk m n steps) (t : Nat) (ht1 : 1 ≤ t) (ht2 : t < steps.length) :
    let s := (steps.take t).sum
    (-(n : Int) < -(n : Int) + 2 * (s : Int)) ∧ (-(n : Int) + 2 * (s : Int) < (n : Int)) := by
  have hsum_split : (steps.take t).sum + (steps.drop t).sum = steps.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have htake_pos : 1 ≤ (steps.take t).sum := by
    cases h : steps.take t with
    | nil =>
      have hlen := congrArg List.length h
      rw [List.length_take] at hlen; simp at hlen
      rcases hlen with rfl | rfl
      · omega
      · simp at ht2
    | cons a as =>
      have ha_mem : a ∈ steps := List.mem_of_mem_take (by rw [h]; exact List.mem_cons_self)
      have ha1 : 1 ≤ a := (hw.2.1 a ha_mem).1
      simp; omega
  have hdrop_pos : 1 ≤ (steps.drop t).sum := by
    cases h : steps.drop t with
    | nil =>
      have hlen := congrArg List.length h
      rw [List.length_drop] at hlen; simp at hlen; omega
    | cons a as =>
      have ha_mem : a ∈ steps := List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self)
      have ha1 : 1 ≤ a := (hw.2.1 a ha_mem).1
      simp; omega
  have htot : steps.sum = n := hw.2.2
  omega

/-- Partial-walk weight h1Aux n acc steps = prod_{intermediate vertices after acc} (4*s*(n-s))^{-1},
    excluding the final vertex (which is n for a complete walk). -/
noncomputable def h1Aux (n : Nat) (acc : Nat) : List Nat → R
  | [] => 1
  | [_] => 1
  | r :: r' :: rest => R.inv (ofNat (denomNat n (acc + r))) * h1Aux n (acc + r) (r' :: rest)

/-- Exact Djakov-Mityagin weight h_1(x) = prod_{t=1}^nu [n^2 - j(t)^2]^{-1}. -/
noncomputable def h1Weight (n : Nat) (steps : List Nat) : R := h1Aux n 0 steps

/-- Product of potential values prod_{t=1}^{nu+1} V(2*r_t), where z (r-1) = V(2*r). -/
def vProd (z : Nat → C) : List Nat → C
  | [] => 1
  | r :: rest => z (r - 1) * vProd z rest

/-- Product of |V(2*r_t)|. -/
noncomputable def vAbsProd (z : Nat → C) : List Nat → R
  | [] => 1
  | r :: rest => cabs (z (r - 1)) * vAbsProd z rest

/-- Exact Djakov-Mityagin walk weight h(x) = h_1(x) * prod V(x(t)). -/
noncomputable def hWeight (z : Nat → C) (n : Nat) (steps : List Nat) : C :=
  ofR (h1Weight n steps) * vProd z steps

/-- Exact |h(x)|. -/
noncomputable def hAbsWeight (z : Nat → C) (n : Nat) (steps : List Nat) : R :=
  cabs (hWeight z n steps)

theorem h1Aux_nonneg (n acc : Nat) (steps : List Nat) (hpos : ∀ r ∈ steps, 1 ≤ r) (hsum : acc + steps.sum ≤ n) :
    0 ≤ h1Aux n acc steps := by
  induction steps generalizing acc with
  | nil => exact le_of_lt zero_lt_one
  | cons r rest ih =>
    cases rest with
    | nil => exact le_of_lt zero_lt_one
    | cons r' rest' =>
      unfold h1Aux
      have hr : 1 ≤ r := hpos r List.mem_cons_self
      have hr' : 1 ≤ r' := hpos r' (List.mem_cons_of_mem _ List.mem_cons_self)
      have hd_pos : 0 < denomNat n (acc + r) := denomNat_pos (by omega) (by simp at hsum; omega)
      have h1 : 0 ≤ R.inv (ofNat (denomNat n (acc + r))) := le_of_lt (inv_pos (ofNat_pos hd_pos))
      have h2 := ih (acc + r) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (by simp at hsum ⊢; omega)
      exact mul_nonneg h1 h2

theorem cabs_vProd (z : Nat → C) (steps : List Nat) : cabs (vProd z steps) = vAbsProd z steps := by
  induction steps with
  | nil => exact cabs_one
  | cons r rest ih => rw [vProd, vAbsProd, cabs_mul, ih]

theorem hAbsWeight_eq (z : Nat → C) (n : Nat) (steps : List Nat)
    (hpos : ∀ r ∈ steps, 1 ≤ r) (hsum : steps.sum ≤ n) :
    hAbsWeight z n steps = h1Weight n steps * vAbsProd z steps := by
  unfold hAbsWeight hWeight h1Weight
  rw [cabs_mul, cabs_ofR, cabs_vProd]
  have hnn := h1Aux_nonneg n 0 steps hpos (by omega)
  rw [rabs_of_nonneg hnn]

/-- Reverse-built partial walk weight (appending a step at the end), matching left-to-right DP! -/
theorem h1Aux_append_singleton (n acc : Nat) (steps : List Nat) (r : Nat) (hne : steps ≠ []) :
    h1Aux n acc (steps ++ [r]) =
      h1Aux n acc steps * R.inv (ofNat (denomNat n (acc + steps.sum))) := by
  induction steps generalizing acc with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, h1Aux, List.sum_cons, List.sum_nil, Nat.add_zero, R.one_mul, R.mul_one]
    | cons b rest' =>
      simp only [List.cons_append, h1Aux]
      have hih := ih (acc + a) (List.cons_ne_nil b rest')
      simp only [List.cons_append] at hih
      rw [hih, R.mul_assoc]
      congr 5
      show acc + a + (b :: rest').sum = acc + (a :: b :: rest').sum
      simp only [List.sum_cons]; omega

theorem vProd_append_singleton (z : Nat → C) (steps : List Nat) (r : Nat) :
    vProd z (steps ++ [r]) = vProd z steps * z (r - 1) := by
  induction steps with
  | nil => simp [vProd, C.one_mul, C.mul_one]
  | cons a rest ih => simp [vProd, ih, C.mul_assoc]

theorem vAbsProd_append_singleton (z : Nat → C) (steps : List Nat) (r : Nat) :
    vAbsProd z (steps ++ [r]) = vAbsProd z steps * cabs (z (r - 1)) := by
  induction steps with
  | nil => simp [vAbsProd, R.one_mul, R.mul_one]
  | cons a rest ih => simp [vAbsProd, ih, R.mul_assoc]

/-- Exact finite enumeration of all lists of steps in {1, ..., m} summing to k. -/
def walksTo (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 =>
    (List.range m).flatMap fun i =>
      let r := i + 1
      if h : r ≤ k + 1 then
        (walksTo m (k + 1 - r)).map (fun w => w ++ [r])
      else []
termination_by k => k

/-- All F_m^+-admissible walks from -n to n (for n > m, this is exactly walksTo m n). -/
def allWalks (m n : Nat) : List (List Nat) := walksTo m n

theorem mem_walksTo_iff (m : Nat) : ∀ (k : Nat) (w : List Nat),
    w ∈ walksTo m k ↔ (∀ r ∈ w, 1 ≤ r ∧ r ≤ m) ∧ w.sum = k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w
    cases k with
    | zero =>
      unfold walksTo
      simp only [List.mem_singleton]
      constructor
      · intro h; subst h; simp
      · rintro ⟨hpos, hsum⟩
        cases w with
        | nil => rfl
        | cons a as =>
          have ha := (hpos a List.mem_cons_self).1
          simp at hsum; omega
    | succ k =>
      unfold walksTo
      simp only [List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨i, hi, hw⟩
        by_cases hle : i + 1 ≤ k + 1
        · simp only [hle, ↓reduceDIte, List.mem_map] at hw
          rcases hw with ⟨w0, hw0, rfl⟩
          have h0 := (ih (k + 1 - (i + 1)) (by omega) w0).mp hw0
          refine ⟨fun r hr => ?_, ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr0 | rfl
            · exact h0.1 r hr0
            · omega
          · rw [List.sum_append, h0.2]; simp; omega
        · simp only [hle, ↓reduceDIte, List.not_mem_nil] at hw
      · rintro ⟨hpos, hsum⟩
        -- w must be non-empty since sum = k + 1 >= 1
        have hne : w ≠ [] := fun hc => by subst hc; simp at hsum
        -- Split off last element of w
        have hsplit : ∃ w0 r, w = w0 ++ [r] := by
          cases hrev : w.reverse with
          | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp hrev))
          | cons r ws =>
            refine ⟨ws.reverse, r, ?_⟩
            have := congrArg List.reverse hrev
            simpa [List.reverse_reverse] using this
        rcases hsplit with ⟨w0, r, rfl⟩
        have hr_mem : r ∈ w0 ++ [r] := List.mem_append_right w0 List.mem_cons_self
        have hr_bounds := hpos r hr_mem
        have hsum_w0 : w0.sum + r = k + 1 := by simpa [List.sum_append] using hsum
        refine ⟨r - 1, by omega, ?_⟩
        have hr_eq : r - 1 + 1 = r := by omega
        rw [hr_eq]
        have hle' : r ≤ k + 1 := by omega
        simp only [hle', ↓reduceDIte, List.mem_map]
        refine ⟨w0, ?_, rfl⟩
        exact (ih (k + 1 - r) (by omega) w0).mpr
          ⟨fun x hx => hpos x (List.mem_append_left [r] hx), by omega⟩

theorem mem_allWalks_iff {m n : Nat} (hn : m < n) (w : List Nat) :
    w ∈ allWalks m n ↔ IsAdmissibleWalk m n w := by
  unfold allWalks IsAdmissibleWalk
  rw [mem_walksTo_iff]
  constructor
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, hpos, hsum⟩
    cases w with
    | nil => simp at hsum; omega
    | cons a as =>
      cases as with
      | nil =>
        have ha := (hpos a List.mem_cons_self).2
        simp at hsum; omega
      | cons b bs => simp
  · rintro ⟨_, hpos, hsum⟩; exact ⟨hpos, hsum⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l hl
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hc => ?_, ih hl.2⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨b, hb, hfb⟩
    exact hl.1 (hinj b a hfb ▸ hb)

theorem nodup_flatMap_aux {α β : Type} {f : α → List β} :
    ∀ l : List α,
      (∀ x ∈ l, (f x).Nodup) →
      List.Pairwise (fun a b => ∀ w, w ∈ f a → w ∈ f b → False) l →
      (l.flatMap f).Nodup := by
  intro l hnd hdisj
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.pairwise_cons] at hdisj
    refine ⟨hnd a List.mem_cons_self, ih (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) hdisj.2, ?_⟩
    intro x hxa y hys hxy
    subst hxy
    rw [List.mem_flatMap] at hys
    rcases hys with ⟨b, hb, hxb⟩
    exact hdisj.1 b hb x hxa hxb

theorem walksTo_nodup (m : Nat) : ∀ k : Nat, (walksTo m k).Nodup := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => unfold walksTo; simp [List.nodup_cons]
    | succ k =>
      unfold walksTo
      apply nodup_flatMap_aux
      · intro i hi
        by_cases hle : i + 1 ≤ k + 1
        · simp only [hle, ↓reduceDIte]
          exact nodup_map_inj (fun a b hab => (List.append_inj_left' hab rfl)) _ (ih (k + 1 - (i + 1)) (by omega))
        · simp only [hle, ↓reduceDIte]; exact List.nodup_nil
      · have hpair : ∀ l : List Nat, l.Nodup →
            List.Pairwise (fun i j => ∀ w,
              w ∈ (if h : i + 1 ≤ k + 1 then (walksTo m (k + 1 - (i + 1))).map (fun w => w ++ [i + 1]) else []) →
              w ∈ (if h : j + 1 ≤ k + 1 then (walksTo m (k + 1 - (j + 1))).map (fun w => w ++ [j + 1]) else []) → False) l := by
          intro l hl
          induction l with
          | nil => exact List.Pairwise.nil
          | cons a as ihl =>
            rw [List.nodup_cons] at hl
            refine List.Pairwise.cons ?_ (ihl hl.2)
            intro b hb w hwa hwb
            by_cases ha : a + 1 ≤ k + 1 <;> by_cases hb' : b + 1 ≤ k + 1
            · simp only [ha, ↓reduceDIte, List.mem_map] at hwa
              simp only [hb', ↓reduceDIte, List.mem_map] at hwb
              rcases hwa with ⟨wa, _, rfl⟩
              rcases hwb with ⟨wb, _, heq⟩
              have hlast := List.append_inj_right' heq rfl
              simp at hlast
              exact hl.1 (hlast ▸ hb)
            · simp only [hb', ↓reduceDIte, List.not_mem_nil] at hwb
            · simp only [ha, ↓reduceDIte, List.not_mem_nil] at hwa
            · simp only [ha, ↓reduceDIte, List.not_mem_nil] at hwa
        exact hpair (List.range m) List.nodup_range

/-- Exact DP recurrence for P_{m,n}(z):
    dpVal m n z 0 = 1
    dpVal m n z k = (1 / d(n, k)) * sum_{r=1}^m z(r-1) * dpVal m n z (k - r)   for 1 <= k < n
    P_mn m n z    = sum_{r=1}^m z(r-1) * dpVal m n z (n - r) -/
noncomputable def dpVal (m n : Nat) (z : Nat → C) : Nat → C
  | 0 => 1
  | k + 1 =>
    let s := csum (fun i => if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0) m
    if k + 1 < n then ofR (R.inv (ofNat (denomNat n (k + 1)))) * s else s
termination_by k => k

noncomputable def P_mn (m n : Nat) (z : Nat → C) : C := dpVal m n z n

/-- Exact DP recurrence for P_{m,n}(|z|). -/
noncomputable def dpAbs (m n : Nat) (z : Nat → C) : Nat → R
  | 0 => 1
  | k + 1 =>
    let s := rsum (fun i => if i + 1 ≤ k + 1 then cabs (z i) * dpAbs m n z (k + 1 - (i + 1)) else 0) m
    if k + 1 < n then R.inv (ofNat (denomNat n (k + 1))) * s else s
termination_by k => k

noncomputable def P_mn_abs (m n : Nat) (z : Nat → C) : R := dpAbs m n z n

theorem listCSum_range (f : Nat → C) (m : Nat) :
    listCSum ((List.range m).map f) = csum f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, listCSum_append, ih, List.map_singleton, listCSum, listCSum, C.add_zero]; rfl

theorem listRSum_range (f : Nat → R) (m : Nat) :
    listRSum ((List.range m).map f) = rsum f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, listRSum_append, ih, List.map_singleton, listRSum, listRSum, R.add_zero]; rfl

/-- Exact equivalence between summing h(x) over allWalks m n and the DP P_mn m n z! -/
theorem walks_sum_eq_dpVal (m n : Nat) (z : Nat → C) :
    ∀ k : Nat, k ≤ n →
      (if k < n ∧ 1 ≤ k then ofR (R.inv (ofNat (denomNat n k))) else 1) *
        listCSum ((walksTo m k).map (hWeight z n)) = dpVal m n z k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkn
    cases k with
    | zero =>
      unfold walksTo dpVal
      simp only [List.map_singleton, listCSum, C.add_zero, Nat.not_le_of_lt (Nat.zero_lt_one), and_false, ↓reduceIte, C.one_mul]
      unfold hWeight h1Weight h1Aux vProd
      have hofR1 : ofR (1 : R) = 1 := rfl
      rw [hofR1, C.one_mul]
    | succ k =>
      unfold walksTo dpVal
      rw [listCSum_flatMap, listCSum_range]
      have h1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hterm_eq : ∀ i : Nat, i < m →
          listCSum ((if h : i + 1 ≤ k + 1 then (walksTo m (k + 1 - (i + 1))).map (fun w => w ++ [i + 1]) else []).map (hWeight z n)) =
          if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0 := by
        intro i hi
        by_cases hle : i + 1 ≤ k + 1
        · simp only [hle, ↓reduceDIte, List.map_map]
          have hsub_lt : k + 1 - (i + 1) < k + 1 := by omega
          have hsub_le : k + 1 - (i + 1) ≤ n := by omega
          have hih := ih (k + 1 - (i + 1)) hsub_lt hsub_le
          by_cases hsub0 : k + 1 - (i + 1) = 0
          · -- walksTo m 0 = [[]]
            rw [hsub0] at hih ⊢
            unfold walksTo dpVal
            simp only [List.map_singleton, List.nil_append, Function.comp, listCSum, C.add_zero]
            unfold hWeight h1Weight h1Aux vProd
            simp only [Nat.add_sub_cancel, ↓reduceIte]
            have hofR1 : ofR (1 : R) = 1 := rfl
            rw [hofR1, C.one_mul, vProd, C.mul_one]
          · -- k + 1 - (i + 1) >= 1 and < n
            have hsub_pos : 1 ≤ k + 1 - (i + 1) := by omega
            have hsub_ltn : k + 1 - (i + 1) < n := by omega
            simp only [hsub_ltn, hsub_pos, and_self, ↓reduceIte] at hih
            -- For every w in walksTo m (k+1-(i+1)), w is nonempty and w.sum = k+1-(i+1)
            have hmap : ((walksTo m (k + 1 - (i + 1))).map (hWeight z n ∘ fun w => w ++ [i + 1])) =
                (walksTo m (k + 1 - (i + 1))).map (fun w => (z i * ofR (R.inv (ofNat (denomNat n (k + 1 - (i + 1)))))) * hWeight z n w) := by
              apply List.map_congr_left
              intro w hw
              have hw_prop := (mem_walksTo_iff m (k + 1 - (i + 1)) w).mp hw
              have hw_ne : w ≠ [] := fun hc => by subst hc; simp at hw_prop; omega
              simp only [Function.comp]
              unfold hWeight h1Weight
              rw [h1Aux_append_singleton n 0 w (i + 1) hw_ne, vProd_append_singleton, Nat.zero_add, hw_prop.2, Nat.add_sub_cancel]
              have hofR_mul : ∀ x y : R, ofR (x * y) = ofR x * ofR y := fun x y => by
                apply C.ext
                · show x * y = x * y - 0 * 0; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
                · show 0 = x * 0 + 0 * y; rw [R.mul_zero, R.zero_mul, R.add_zero]
              rw [hofR_mul]
              -- Rearrange (a * b) * (c * d) = (d * b) * (a * c)
              have hrearr : ∀ a b c d : C, (a * b) * (c * d) = (d * b) * (a * c) := by
                intro a b c d
                calc (a * b) * (c * d) = (a * c) * (b * d) := by
                      rw [C.mul_assoc, ← C.mul_assoc b c d, C.mul_comm b c, C.mul_assoc c b d, ← C.mul_assoc]
                  _ = (b * d) * (a * c) := C.mul_comm _ _
                  _ = (d * b) * (a * c) := by rw [C.mul_comm b d]
              exact hrearr _ _ _ _
            rw [hmap, listCSum_map_mul, C.mul_assoc, hih]; simp only [↓reduceIte]
        · simp only [hle, ↓reduceDIte, List.map_nil, listCSum, ↓reduceIte]
      have hcong : ∀ (f g : Nat → C) (N : Nat), (∀ k, k < N → f k = g k) → csum f N = csum g N := by
        intro f g N hfg; induction N with
        | zero => rfl
        | succ N ihN => simp only [csum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
      rw [hcong _ _ m hterm_eq]
      by_cases hlt : k + 1 < n
      · simp [hlt, h1]
      · simp [hlt, C.one_mul]

/-- Exact equivalence between summing |h(x)| over allWalks m n and the DP P_mn_abs m n z! -/
theorem walks_abs_sum_eq_dpAbs (m n : Nat) (z : Nat → C) :
    ∀ k : Nat, k ≤ n →
      (if k < n ∧ 1 ≤ k then R.inv (ofNat (denomNat n k)) else 1) *
        listRSum ((walksTo m k).map (hAbsWeight z n)) = dpAbs m n z k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkn
    cases k with
    | zero =>
      unfold walksTo dpAbs
      simp only [List.map_singleton, listRSum, R.add_zero, Nat.not_le_of_lt (Nat.zero_lt_one), and_false, ↓reduceIte, R.one_mul]
      unfold hAbsWeight hWeight h1Weight h1Aux vProd
      have hofR1 : ofR (1 : R) = 1 := rfl
      rw [hofR1, C.one_mul, cabs_one]
    | succ k =>
      unfold walksTo dpAbs
      rw [listRSum_flatMap, listRSum_range]
      have h1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hterm_eq : ∀ i : Nat, i < m →
          listRSum ((if h : i + 1 ≤ k + 1 then (walksTo m (k + 1 - (i + 1))).map (fun w => w ++ [i + 1]) else []).map (hAbsWeight z n)) =
          if i + 1 ≤ k + 1 then cabs (z i) * dpAbs m n z (k + 1 - (i + 1)) else 0 := by
        intro i hi
        by_cases hle : i + 1 ≤ k + 1
        · simp only [hle, ↓reduceDIte, List.map_map]
          have hsub_lt : k + 1 - (i + 1) < k + 1 := by omega
          have hsub_le : k + 1 - (i + 1) ≤ n := by omega
          have hih := ih (k + 1 - (i + 1)) hsub_lt hsub_le
          by_cases hsub0 : k + 1 - (i + 1) = 0
          · rw [hsub0] at hih ⊢
            unfold walksTo dpAbs
            simp only [List.map_singleton, List.nil_append, Function.comp, listRSum, R.add_zero]
            unfold hAbsWeight hWeight h1Weight h1Aux vProd
            simp only [Nat.add_sub_cancel, ↓reduceIte]
            have hofR1 : ofR (1 : R) = 1 := rfl
            rw [hofR1, C.one_mul, vProd, C.mul_one, R.mul_one]
          · have hsub_pos : 1 ≤ k + 1 - (i + 1) := by omega
            have hsub_ltn : k + 1 - (i + 1) < n := by omega
            simp only [hsub_ltn, hsub_pos, and_self, ↓reduceIte] at hih
            have hmap : ((walksTo m (k + 1 - (i + 1))).map (hAbsWeight z n ∘ fun w => w ++ [i + 1])) =
                (walksTo m (k + 1 - (i + 1))).map (fun w => (cabs (z i) * R.inv (ofNat (denomNat n (k + 1 - (i + 1))))) * hAbsWeight z n w) := by
              apply List.map_congr_left
              intro w hw
              have hw_prop := (mem_walksTo_iff m (k + 1 - (i + 1)) w).mp hw
              have hw_ne : w ≠ [] := fun hc => by subst hc; simp at hw_prop; omega
              have hw_pos : ∀ r ∈ w, 1 ≤ r := fun r hr => (hw_prop.1 r hr).1
              have hw_pos' : ∀ r ∈ w ++ [i + 1], 1 ≤ r := fun r hr => by
                rw [List.mem_append, List.mem_singleton] at hr
                rcases hr with hr0 | rfl
                · exact hw_pos r hr0
                · omega
              simp only [Function.comp]
              rw [hAbsWeight_eq z n (w ++ [i + 1]) hw_pos' (by rw [List.sum_append, hw_prop.2]; simp; omega)]
              rw [hAbsWeight_eq z n w hw_pos (by omega)]
              unfold h1Weight
              rw [h1Aux_append_singleton n 0 w (i + 1) hw_ne, vAbsProd_append_singleton, Nat.zero_add, hw_prop.2, Nat.add_sub_cancel]
              have hrearr : ∀ a b c d : R, (a * b) * (c * d) = (d * b) * (a * c) := by
                intro a b c d
                calc (a * b) * (c * d) = (a * c) * (b * d) := by
                      rw [R.mul_assoc, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc]
                  _ = (b * d) * (a * c) := R.mul_comm _ _
                  _ = (d * b) * (a * c) := by rw [R.mul_comm b d]
              exact hrearr _ _ _ _
            rw [hmap, listRSum_map_mul, R.mul_assoc, hih]; simp only [↓reduceIte]
        · simp only [hle, ↓reduceDIte, List.map_nil, listRSum, ↓reduceIte]
      have hcong : ∀ (f g : Nat → R) (N : Nat), (∀ k, k < N → f k = g k) → rsum f N = rsum g N := by
        intro f g N hfg; induction N with
        | zero => rfl
        | succ N ihN => simp only [rsum]; rw [ihN (fun k hk => hfg k (by omega)), hfg N (by omega)]
      rw [hcong _ _ m hterm_eq]
      by_cases hlt : k + 1 < n
      · simp [hlt, h1]
      · simp [hlt, R.one_mul]

/-- Main bridge theorem: sum_{x in X_n^+(F_m)} h(x) = P_mn m n z. -/
theorem sum_hWeight_eq_Pmn (m n : Nat) (z : Nat → C) :
    listCSum ((allWalks m n).map (hWeight z n)) = P_mn m n z := by
  have h := walks_sum_eq_dpVal m n z n (Nat.le_refl n)
  simp only [Nat.lt_irrefl, false_and, ↓reduceIte, C.one_mul] at h
  exact h

/-- Main bridge theorem: sum_{x in X_n^+(F_m)} |h(x)| = P_mn_abs m n z. -/
theorem sum_hAbsWeight_eq_PmnAbs (m n : Nat) (z : Nat → C) :
    listRSum ((allWalks m n).map (hAbsWeight z n)) = P_mn_abs m n z := by
  have h := walks_abs_sum_eq_dpAbs m n z n (Nat.le_refl n)
  simp only [Nat.lt_irrefl, false_and, ↓reduceIte, R.one_mul] at h
  exact h


/-! ## Section 4a: The Full-Measure Set U_m, Phase Gap Delta > 0, and Lower Bound on P_{m,n}(|z|) -/

/-- The open, dense, full-measure set U_m in C^m (indexed 0..m-1, so z (m-1) = V(2m), z (m-2) = V(2m-2)). -/
def InUm (m : Nat) (z : Nat → C) : Prop :=
  3 ≤ m ∧ z (m - 1) ≠ 0 ∧ z (m - 2) ≠ 0 ∧
  ¬ (∃ r : R, 0 ≤ r ∧ cpow (z (m - 2)) m = ofR r * cpow (z (m - 1)) (m - 1))

/-- Maximum of f 0, ..., f (k-1) in R (assuming k >= 1). -/
noncomputable def rmaxFin (f : Nat → R) : Nat → R
  | 0 => 0
  | 1 => f 0
  | k + 1 =>
    let prev := rmaxFin f k
    letI := Classical.propDecidable (prev ≤ f k)
    if prev ≤ f k then f k else prev

theorem le_rmaxFin (f : Nat → R) : ∀ (k j : Nat), j < k → f j ≤ rmaxFin f k := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro j hj; have : j = 0 := by omega
      subst this; exact R.le_refl _
    | succ k' =>
      intro j hj
      show f j ≤ (let prev := rmaxFin f (k' + 1); letI := Classical.propDecidable (prev ≤ f (k' + 1)); if prev ≤ f (k' + 1) then f (k' + 1) else prev)
      dsimp only
      by_cases hle : rmaxFin f (k' + 1) ≤ f (k' + 1)
      · rw [ite_eq_left hle]
        by_cases hjeq : j = k' + 1
        · subst hjeq; exact R.le_refl _
        · exact le_trans (ih j (by omega)) hle
      · rw [ite_eq_right hle]
        by_cases hjeq : j = k' + 1
        · subst hjeq; exact le_of_lt (not_le.mp hle)
        · exact ih j (by omega)

theorem rmaxFin_lt_iff (f : Nat → R) (B : R) : ∀ (k : Nat), 1 ≤ k →
    (∀ j, j < k → f j < B) → rmaxFin f k < B := by
  intro k hk hall
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hall 0 (by omega)
    | succ k' =>
      show (let prev := rmaxFin f (k' + 1); letI := Classical.propDecidable (prev ≤ f (k' + 1)); if prev ≤ f (k' + 1) then f (k' + 1) else prev) < B
      dsimp only
      by_cases hle : rmaxFin f (k' + 1) ≤ f (k' + 1)
      · rw [ite_eq_left hle]; exact hall (k' + 1) (by omega)
      · rw [ite_eq_right hle]; exact ih (by omega) (fun j hj => hall j (by omega))

/-- Key spectral gap lemma: for every z in U_m, there exist ζ, w, μ, Δ with:
    ζ^m = z(m-1), w = z(m-2) / ζ^{m-1}, max_{j<m} Re(w * ω^j) <= μ, and Δ = (|w| - μ) / m > 0! -/
theorem exists_gap_of_InUm {m : Nat} {z : Nat → C} (hz : InUm m z) :
    ∃ (ζ w : C) (μ Δ : R),
      ζ ≠ 0 ∧ cpow ζ m = z (m - 1) ∧
      w ≠ 0 ∧ w * cpow ζ (m - 1) = z (m - 2) ∧
      (∀ j : Nat, j < m → (w * cpow (omega m) j).re ≤ μ) ∧
      Δ = (cabs w - μ) / ofNat m ∧ 0 < Δ := by
  rcases hz with ⟨hm3, hzm, hzm1, hnotray⟩
  obtain ⟨ζ, hζm⟩ := exists_cmplx_nthRoot m (by omega) (z (m - 1)) hzm
  have hζ_ne : ζ ≠ 0 := fun hc => by
    subst hc; apply hzm; rw [← hζm]
    cases m with | zero => omega | succ k => rw [cpow, C.mul_zero]
  have hζm1_ne : cpow ζ (m - 1) ≠ 0 := fun hc => by
    have h1 := cabs_cpow ζ (m - 1); rw [hc, cabs_zero] at h1
    exact lt_irrefl 0 (h1 ▸ rpow_pos (cabs_pos hζ_ne) (m - 1))
  let w : C := z (m - 2) * C.inv (cpow ζ (m - 1))
  have hw_mul : w * cpow ζ (m - 1) = z (m - 2) := by
    show z (m - 2) * C.inv (cpow ζ (m - 1)) * cpow ζ (m - 1) = z (m - 2)
    rw [C.mul_assoc, C.mul_comm (C.inv _), C.mul_inv_cancel hζm1_ne, C.mul_one]
  have hw_ne : w ≠ 0 := fun hc => by rw [hc, C.zero_mul] at hw_mul; exact hzm1 hw_mul.symm
  let μ : R := rmaxFin (fun j => (w * cpow (omega m) j).re) m
  have hμ_ge : ∀ j, j < m → (w * cpow (omega m) j).re ≤ μ := fun j hj => le_rmaxFin _ m j hj
  -- Show for every j < m, Re(w * ω^j) < |w|!
  have hstrict : ∀ j, j < m → (w * cpow (omega m) j).re < cabs w := by
    intro j hj
    have hcab : cabs (w * cpow (omega m) j) = cabs w := by
      rw [cabs_mul, cabs_cpow, cabs_omega]
      have h1pow : ∀ k : Nat, rpow (1 : R) k = 1 := fun k => by
        induction k with | zero => rfl | succ k ih => rw [rpow_succ, ih, R.mul_one]
      rw [h1pow j, R.mul_one]
    have hle : (w * cpow (omega m) j).re ≤ cabs w := by
      rw [← hcab]; exact le_trans (le_rabs _) (rabs_re_le_cabs _)
    rcases hle with hlt | heq
    · exact hlt
    · -- If Re(u) = |u|, then Im(u) = 0, so u = ofR |w|, so u^m = ofR (|w|^m), contradicting hnotray!
      exfalso
      let u := w * cpow (omega m) j
      have hu_re : u.re = cabs w := heq
      have hu_sq := cabs_sq u
      rw [hcab] at hu_sq
      have hu_im2 : u.im * u.im = 0 := by
        have hns : u.re * u.re + u.im * u.im = cabs w * cabs w := hu_sq.symm
        rw [hu_re] at hns
        calc u.im * u.im = -(cabs w * cabs w) + (cabs w * cabs w + u.im * u.im) := by
              rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
          _ = -(cabs w * cabs w) + (cabs w * cabs w) := by rw [hns]
          _ = 0 := R.neg_add_cancel _
      have hu_im : u.im = 0 := by
        apply Classical.byContradiction; intro hne
        have h1 : u.im * u.im * R.inv u.im = 0 := by rw [hu_im2, R.zero_mul]
        rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one] at h1; exact hne h1
      have hu_eq : u = ofR (cabs w) := C.ext hu_re hu_im
      have hum : cpow u m = ofR (rpow (cabs w) m) := by
        rw [hu_eq]
        have hofR_pow : ∀ (x : R) (k : Nat), cpow (ofR x) k = ofR (rpow x k) := by
          intro x k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [cpow, ih, rpow_succ]
            apply C.ext
            · show rpow x k * x - 0 * 0 = rpow x k * x; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
            · show rpow x k * 0 + 0 * x = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
        exact hofR_pow (cabs w) m
      have hwm : cpow w m = ofR (rpow (cabs w) m) := by
        have h1 : cpow u m = cpow w m * cpow (cpow (omega m) j) m := cpow_mul_base w (cpow (omega m) j) m
        have h2 : cpow (cpow (omega m) j) m = 1 := by
          rw [← cpow_mul, Nat.mul_comm, cpow_mul, omega_pow_m (by omega)]
          have h1p : ∀ k : Nat, cpow (1 : C) k = 1 := fun k => by
            induction k with | zero => rfl | succ k ih => rw [cpow, ih, C.mul_one]
          exact h1p j
        rw [h2, C.mul_one] at h1
        rw [← h1]; exact hum
      -- Now (z (m-2))^m = (w * ζ^{m-1})^m = w^m * (ζ^m)^{m-1} = ofR (|w|^m) * (z (m-1))^{m-1}!
      apply hnotray
      refine ⟨rpow (cabs w) m, rpow_nonneg (cabs_nonneg w) m, ?_⟩
      rw [← hw_mul, cpow_mul_base, hwm, ← cpow_mul, Nat.mul_comm (m - 1) m, cpow_mul, hζm]
  have hμ_lt : μ < cabs w := rmaxFin_lt_iff _ (cabs w) m (by omega) hstrict
  let Δ := (cabs w - μ) / ofNat m
  have hΔ_pos : 0 < Δ := div_pos (pos_iff_zero_lt.mp hμ_lt) (ofNat_pos (by omega))
  exact ⟨ζ, w, μ, Δ, hζ_ne, hζm, hw_ne, hw_mul, hμ_ge, rfl, hΔ_pos⟩

/-- Finite product in R over j = a .. a + len - 1. -/
def rprod (f : Nat → R) : Nat → Nat → R
  | _, 0 => 1
  | a, len + 1 => rprod f a len * f (a + len)

/-- Finite product in C over j = a .. a + len - 1. -/
def cprod (f : Nat → C) : Nat → Nat → C
  | _, 0 => 1
  | a, len + 1 => cprod f a len * f (a + len)

theorem rprod_nonneg {f : Nat → R} (hf : ∀ j, 0 ≤ f j) (a len : Nat) : 0 ≤ rprod f a len := by
  induction len with
  | zero => exact le_of_lt zero_lt_one
  | succ len ih => exact mul_nonneg ih (hf (a + len))

theorem rprod_pos {f : Nat → R} (hf : ∀ j, a ≤ j → j < a + len → 0 < f j) : 0 < rprod f a len := by
  induction len with
  | zero => exact zero_lt_one
  | succ len ih =>
    unfold rprod
    exact mul_pos (ih (fun j hj1 hj2 => hf j hj1 (by omega))) (hf (a + len) (by omega) (by omega))

theorem rprod_le_rprod {f g : Nat → R} (a len : Nat)
    (hf : ∀ j, a ≤ j → j < a + len → 0 ≤ f j)
    (hfg : ∀ j, a ≤ j → j < a + len → f j ≤ g j) :
    rprod f a len ≤ rprod g a len := by
  induction len with
  | zero => exact R.le_refl 1
  | succ len ih =>
    unfold rprod
    have h1 := ih (fun j h1 h2 => hf j h1 (by omega)) (fun j h1 h2 => hfg j h1 (by omega))
    have hg_nn : 0 ≤ rprod g a len := by
      have hfn : 0 ≤ rprod f a len := by
        clear h1 ih hfg
        induction len with
        | zero => exact le_of_lt zero_lt_one
        | succ l ihl =>
          unfold rprod
          exact mul_nonneg (ihl (fun j h1 h2 => hf j h1 (by omega))) (hf (a + l) (by omega) (by omega))
      exact le_trans hfn h1
    have hf_last := hf (a + len) (by omega) (by omega)
    have hfg_last := hfg (a + len) (by omega) (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right h1 hf_last) (mul_le_mul_of_nonneg_left hfg_last hg_nn)

theorem rprod_mul (f g : Nat → R) (a len : Nat) :
    rprod (fun j => f j * g j) a len = rprod f a len * rprod g a len := by
  induction len with
  | zero => simp [rprod, R.mul_one]
  | succ len ih =>
    unfold rprod; rw [ih]
    calc rprod f a len * rprod g a len * (f (a + len) * g (a + len))
        = rprod f a len * (rprod g a len * f (a + len)) * g (a + len) := by
          rw [R.mul_assoc, ← R.mul_assoc (rprod g a len), ← R.mul_assoc]
      _ = rprod f a len * (f (a + len) * rprod g a len) * g (a + len) := by
          rw [R.mul_comm (rprod g a len) (f (a + len))]
      _ = (rprod f a len * f (a + len)) * (rprod g a len * g (a + len)) := by
          rw [← R.mul_assoc (rprod f a len), R.mul_assoc (rprod f a len * f (a + len))]

theorem rprod_const (c : R) (a len : Nat) : rprod (fun _ => c) a len = rpow c len := by
  induction len with
  | zero => rfl
  | succ len ih => unfold rprod; rw [ih, rpow_succ]

theorem rprod_split (f : Nat → R) (a l1 l2 : Nat) :
    rprod f a (l1 + l2) = rprod f a l1 * rprod f (a + l1) l2 := by
  induction l2 with
  | zero => simp [rprod, R.mul_one]
  | succ l2 ih =>
    rw [Nat.add_succ]
    change rprod f a (l1 + l2) * f (a + (l1 + l2)) = rprod f a l1 * (rprod f (a + l1) l2 * f (a + l1 + l2))
    rw [ih, R.mul_assoc]
    congr 1; congr 1; apply congrArg f; omega

theorem rprod_rpow (f : Nat → R) (a len m : Nat) :
    rpow (rprod f a len) m = rprod (fun j => rpow (f j) m) a len := by
  induction len with
  | zero =>
    unfold rprod
    induction m with | zero => rfl | succ k ih => rw [rpow_succ, ih, R.mul_one]
  | succ len ih =>
    unfold rprod; rw [rpow_mul_base, ih]

/-- Exact telescoping product: prod_{k=K}^{N-1} (k - s) / k >= 1 / N^s (when K >= s + 1 and K <= N)! -/
theorem telescoping_lower_bound (s K N : Nat) (hK : s + 1 ≤ K) (hKN : K ≤ N) :
    R.inv (rpow (ofNat N) s) ≤ rprod (fun k => ofNat (k - s) / ofNat k) K (N - K) := by
  -- Prove by multiplying both sides by prod_{j=0}^{s-1} ofNat (N - s + j) <= N^s!
  -- Actually even simpler: prove by induction on d = N - K that
  -- rprod (fun k => ofNat (k - s) / ofNat k) K d * rprod (fun j => ofNat (K + d - s + j)) 0 s =
  --   rprod (fun j => ofNat (K - s + j)) 0 s!
  have htele : ∀ d : Nat,
      rprod (fun k => ofNat (k - s) / ofNat k) K d * rprod (fun j => ofNat (K + d - s + j)) 0 s =
      rprod (fun j => ofNat (K - s + j)) 0 s := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; unfold rprod; exact R.one_mul _
    | succ d ih =>
      have hshift : ofNat (K + d - s) * rprod (fun j => ofNat (K + (d + 1) - s + j)) 0 s =
          rprod (fun j => ofNat (K + d - s + j)) 0 s * ofNat (K + d) := by
        cases s with
        | zero => simp [rprod, R.mul_one, R.one_mul]
        | succ s' =>
          have hcong : ∀ (f g : Nat → R) (a L : Nat), (∀ j, j < L → f (a + j) = g (a + j)) → rprod f a L = rprod g a L := by
            intro f g a L hfg; induction L with
            | zero => rfl
            | succ L ihL => unfold rprod; rw [ihL (fun j hj => hfg j (by omega)), hfg L (by omega)]
          have hshift_prod : ∀ (f : Nat → R) (L : Nat), rprod f 0 (L + 1) = f 0 * rprod (fun j => f (j + 1)) 0 L := by
            intro f L; induction L with
            | zero => simp [rprod, R.one_mul, R.mul_one]
            | succ L ihL =>
              change rprod f 0 (L + 1) * f (0 + (L + 1)) = f 0 * (rprod (fun j => f (j + 1)) 0 L * f (0 + L + 1))
              rw [ihL, R.mul_assoc, Nat.add_assoc 0 L 1]
          have h2 : rprod (fun j => ofNat (K + (d + 1) - (s' + 1) + j)) 0 (s' + 1) =
              rprod (fun j => ofNat (K + d - s' + j)) 0 s' * ofNat (K + d) := by
            change rprod (fun j => ofNat (K + (d + 1) - (s' + 1) + j)) 0 s' * ofNat (K + (d + 1) - (s' + 1) + (0 + s')) = _
            congr 1
            · apply hcong; intro j hj; apply congrArg ofNat; omega
            · apply congrArg ofNat; omega
          have h3 : rprod (fun j => ofNat (K + d - (s' + 1) + j)) 0 (s' + 1) =
              ofNat (K + d - (s' + 1)) * rprod (fun j => ofNat (K + d - s' + j)) 0 s' := by
            rw [hshift_prod]
            congr 1
            apply hcong; intro j hj; apply congrArg ofNat; omega
          rw [h2, h3, R.mul_assoc]
      have hKd_ne : ofNat (K + d) ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by omega))
      have hstep : (ofNat (K + d - s) / ofNat (K + d)) * rprod (fun j => ofNat (K + (d + 1) - s + j)) 0 s =
          rprod (fun j => ofNat (K + d - s + j)) 0 s := by
        change (ofNat (K + d - s) * R.inv (ofNat (K + d))) * rprod (fun j => ofNat (K + (d + 1) - s + j)) 0 s = _
        rw [R.mul_comm (ofNat (K + d - s)) (R.inv (ofNat (K + d))), R.mul_assoc, hshift,
            R.mul_comm (rprod _ 0 s) (ofNat (K + d)), ← R.mul_assoc, R.inv_mul_cancel hKd_ne, R.one_mul]
      change rprod (fun k => ofNat (k - s) / ofNat k) K d * (ofNat (K + d - s) / ofNat (K + d)) *
        rprod (fun j => ofNat (K + (d + 1) - s + j)) 0 s = rprod (fun j => ofNat (K - s + j)) 0 s
      rw [R.mul_assoc, hstep, ih]
  have hspec := htele (N - K)
  have hNK : K + (N - K) = N := by omega
  rw [hNK] at hspec
  -- RHS >= 1 (since every factor K - s + j >= 1)
  have hrhs_ge1 : (1 : R) ≤ rprod (fun j => ofNat (K - s + j)) 0 s := by
    have h1 : rprod (fun _ => (1 : R)) 0 s ≤ rprod (fun j => ofNat (K - s + j)) 0 s :=
      rprod_le_rprod 0 s (fun _ _ _ => le_of_lt zero_lt_one)
        (fun j _ _ => ofRat_le_iff.mpr (by exact_mod_cast (by omega : 1 ≤ K - s + j)))
    rw [rprod_const] at h1
    have h1p : ∀ k : Nat, rpow (1 : R) k = 1 := fun k => by
      induction k with | zero => rfl | succ k ih => rw [rpow_succ, ih, R.mul_one]
    rwa [h1p s] at h1
  -- Second factor on LHS <= N^s (since every factor N - s + j <= N)
  have hden_le : rprod (fun j => ofNat (N - s + j)) 0 s ≤ rpow (ofNat N) s := by
    rw [← rprod_const (ofNat N) 0 s]
    apply rprod_le_rprod 0 s (fun j _ _ => ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
    intro j _ hj; exact ofRat_le_iff.mpr (by exact_mod_cast (by omega : N - s + j ≤ N))
  have hprod_nn : 0 ≤ rprod (fun k => ofNat (k - s) / ofNat k) K (N - K) :=
    le_of_lt (rprod_pos (fun k hk1 _ => div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
  have hle1 : (1 : R) ≤ rprod (fun k => ofNat (k - s) / ofNat k) K (N - K) * rpow (ofNat N) s := by
    rw [← hspec] at hrhs_ge1
    exact le_trans hrhs_ge1 (mul_le_mul_of_nonneg_left hden_le hprod_nn)
  have hNs_pos : (0 : R) < rpow (ofNat N) s := rpow_pos (ofNat_pos (by omega)) s
  have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt (inv_pos hNs_pos))
  rw [R.one_mul, R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hNs_pos), R.mul_one] at hmul
  exact hmul

/-- Rescaling factor: scaleR m n r k = r^{-k} * prod_{j=1}^k d(n, j)^{1/m}. -/
noncomputable def scaleR (m n : Nat) (r : R) (k : Nat) : R :=
  rpow (R.inv r) k * rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 k

/-- Rescaled positive DP: cAbs m n z r k = scaleR m n r k * dpAbs m n z k. -/
noncomputable def cAbs (m n : Nat) (z : Nat → C) (r : R) (k : Nat) : R :=
  scaleR m n r k * dpAbs m n z k

/-- Step parameter eps m n k = d(n, k)^{-1/m}. -/
noncomputable def epsR (m n k : Nat) : R := R.inv (nthRoot m (ofNat (denomNat n k)))

theorem dpAbs_nonneg (m n : Nat) (z : Nat → C) : ∀ k : Nat, 0 ≤ dpAbs m n z k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => unfold dpAbs; exact le_of_lt zero_lt_one
    | succ k =>
      unfold dpAbs
      have hsum_nn : 0 ≤ rsum (fun i => if i + 1 ≤ k + 1 then cabs (z i) * dpAbs m n z (k + 1 - (i + 1)) else 0) m := by
        apply rsum_nonneg; intro i
        by_cases hle : i + 1 ≤ k + 1
        · rw [ite_eq_left hle]
          exact mul_nonneg (cabs_nonneg (z i)) (ih (k + 1 - (i + 1)) (by omega))
        · rw [ite_eq_right hle]; exact R.le_refl 0
      by_cases hlt : k + 1 < n
      · rw [ite_eq_left hlt]
        exact mul_nonneg (le_of_lt (inv_pos (ofNat_pos (denomNat_pos (by omega) hlt)))) hsum_nn
      · rw [ite_eq_right hlt]; exact hsum_nn

theorem dpAbs_succ_lt (m n : Nat) (z : Nat → C) (k : Nat) (hk : k + 1 < n) :
    dpAbs m n z (k + 1) =
      R.inv (ofNat (denomNat n (k + 1))) *
        rsum (fun i => if i + 1 ≤ k + 1 then cabs (z i) * dpAbs m n z (k + 1 - (i + 1)) else 0) m := by
  conv => lhs; unfold dpAbs
  exact ite_eq_left hk

/-- Two-term lower bound for dpAbs: for m <= k < n,
    dpAbs k >= (1 / d_k) * (|z(m-1)| * dpAbs (k - m) + |z(m-2)| * dpAbs (k - (m - 1))). -/
theorem dpAbs_two_term_ge {m n : Nat} (hm : 3 ≤ m) (z : Nat → C) {k : Nat} (hk1 : m ≤ k) (hk2 : k < n) :
    R.inv (ofNat (denomNat n k)) * (cabs (z (m - 1)) * dpAbs m n z (k - m) +
      cabs (z (m - 2)) * dpAbs m n z (k - (m - 1))) ≤ dpAbs m n z k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [dpAbs_succ_lt m n z k' hk2]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos (ofNat_pos (denomNat_pos (by omega) hk2))))
    have hsplit_m : ∀ (f : Nat → R), rsum f m = rsum f (m - 2) + f (m - 2) + f (m - 1) := by
      intro f
      have hm_eq : m = (m - 2) + 2 := by omega
      have h1 : m - 2 + 1 = m - 1 := by omega
      conv => lhs; rw [hm_eq]
      simp only [rsum, h1]
    rw [hsplit_m]
    have hnn_rest : 0 ≤ rsum (fun i => if i + 1 ≤ k' + 1 then cabs (z i) * dpAbs m n z (k' + 1 - (i + 1)) else 0) (m - 2) := by
      apply rsum_nonneg; intro i
      by_cases hle : i + 1 ≤ k' + 1
      · rw [ite_eq_left hle]; exact mul_nonneg (cabs_nonneg _) (dpAbs_nonneg m n z _)
      · rw [ite_eq_right hle]; exact R.le_refl 0
    have h1 : m - 2 + 1 = m - 1 := by omega
    have h2 : m - 1 + 1 = m := by omega
    have hle1 : m - 2 + 1 ≤ k' + 1 := by omega
    have hle2 : m - 1 + 1 ≤ k' + 1 := by omega
    rw [ite_eq_left hle1, ite_eq_left hle2, h1, h2]
    have h3 : cabs (z (m - 1)) * dpAbs m n z (k' + 1 - m) + cabs (z (m - 2)) * dpAbs m n z (k' + 1 - (m - 1)) =
        0 + cabs (z (m - 2)) * dpAbs m n z (k' + 1 - (m - 1)) + cabs (z (m - 1)) * dpAbs m n z (k' + 1 - m) := by
      rw [R.zero_add, R.add_comm]
    rw [h3]
    exact R.add_le_add (R.add_le_add hnn_rest (R.le_refl _)) (R.le_refl _)

/-- Frobenius coin base bound: for every k >= (m - 1) * (m - 2) with k < n,
    dpAbs m n z k >= (rmin (cabs (z (m-1))) (cabs (z (m-2))) / (ofNat n * ofNat n))^k (when rmin <= 1). -/
theorem frobenius_dpAbs_pos {m n : Nat} (hm : 3 ≤ m) {z : Nat → C}
    (hzm : z (m - 1) ≠ 0) (hzm1 : z (m - 2) ≠ 0) :
    let c0 := rmin 1 (rmin (cabs (z (m - 1))) (cabs (z (m - 2))))
    ∀ k : Nat, (m - 1) * (m - 2) ≤ k → k < n →
      rpow (c0 * R.inv (ofNat (n * n))) k ≤ dpAbs m n z k := by
  intro c0 k hk hkn
  -- Write k = r * m + (s - r) * (m - 1) where k = s * (m - 1) + r, r < m - 1, r <= s!
  let s := k / (m - 1)
  let r := k % (m - 1)
  have hr_lt : r < m - 1 := Nat.mod_lt k (by omega)
  have hdiv : k = s * (m - 1) + r := by
    show k = (k / (m - 1)) * (m - 1) + k % (m - 1)
    have := Nat.div_add_mod k (m - 1); rw [Nat.mul_comm] at this; exact this.symm
  have hr_le_s : r ≤ s := by
    -- Since k >= (m - 1) * (m - 2), s = k / (m - 1) >= m - 2 >= r!
    have hs_ge : m - 2 ≤ s := by
      have h1 : (m - 2) * (m - 1) ≤ k := by rw [Nat.mul_comm]; exact hk
      have h2 := Nat.div_le_div_right (c := m - 1) h1
      rw [Nat.mul_div_cancel (m - 2) (by omega)] at h2
      exact h2
    omega
  -- Prove by induction on p + q that for any p, q with p * m + q * (m - 1) < n:
  -- dpAbs (p * m + q * (m - 1)) >= (c0 / n^2)^(p + q) >= (c0 / n^2)^(p * m + q * (m - 1))!
  have hc0_pos : 0 < c0 := lt_rmin zero_lt_one (lt_rmin (cabs_pos hzm) (cabs_pos hzm1))
  have hc0_le1 : c0 ≤ 1 := rmin_le_left _ _
  have hc0_le_zm : c0 ≤ cabs (z (m - 1)) := le_trans (rmin_le_right _ _) (rmin_le_left _ _)
  have hc0_le_zm1 : c0 ≤ cabs (z (m - 2)) := le_trans (rmin_le_right _ _) (rmin_le_right _ _)
  have hn_pos : 0 < n := by omega
  have hnn_pos : (0 : R) < ofNat (n * n) := ofNat_pos (Nat.mul_pos hn_pos hn_pos)
  have hstep_base : ∀ (j step : Nat), 1 ≤ step → step ≤ m → step ≤ j → j < n →
      c0 * R.inv (ofNat (n * n)) * dpAbs m n z (j - step) ≤
      (if step = m then cabs (z (m - 1)) else cabs (z (m - 2))) * R.inv (ofNat (denomNat n j)) * dpAbs m n z (j - step) := by
    intro j step hst1 hstm hstj hjn
    apply mul_le_mul_of_nonneg_right _ (dpAbs_nonneg m n z _)
    have hc_le : c0 ≤ (if step = m then cabs (z (m - 1)) else cabs (z (m - 2))) := by
      by_cases h : step = m
      · rw [ite_eq_left h]; exact hc0_le_zm
      · rw [ite_eq_right h]; exact hc0_le_zm1
    -- denomNat n j = 4 * j * (n - j) <= n * n!
    have hd_le : denomNat n j ≤ n * n := by
      unfold denomNat
      -- 4 * j * (n - j) <= (j + (n - j))^2 = n^2 since (2j - n)^2 >= 0!
      have hsq : 4 * j * (n - j) ≤ (j + (n - j)) * (j + (n - j)) := by
        have h1 : ∀ a d : Nat, 4 * a * (a + d) ≤ (a + (a + d)) * (a + (a + d)) := by
          intro a d
          have heq : (a + (a + d)) * (a + (a + d)) = 4 * a * (a + d) + d * d := by
            have h2a : a + (a + d) = 2 * a + d := by omega
            rw [h2a, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            have p1 : 2 * a * (2 * a) = 4 * a * a := by grind
            have p2 : 2 * a * d + d * (2 * a) = 4 * a * d := by grind
            omega
          omega
        by_cases hle : j ≤ n - j
        · have hres := h1 j ((n - j) - j)
          have heq : j + ((n - j) - j) = n - j := by omega
          rwa [heq] at hres
        · have hres := h1 (n - j) (j - (n - j))
          have heq : (n - j) + (j - (n - j)) = j := by omega
          rw [heq] at hres
          have hcomm1 : 4 * (n - j) * j = 4 * j * (n - j) := by rw [Nat.mul_assoc, Nat.mul_comm (n - j) j, ← Nat.mul_assoc]
          have hcomm2 : (n - j) + j = j + (n - j) := Nat.add_comm _ _
          rwa [hcomm1, hcomm2] at hres
      have hsum : j + (n - j) = n := by omega
      rwa [hsum] at hsq
    have hinv_le : R.inv (ofNat (n * n)) ≤ R.inv (ofNat (denomNat n j)) := by
      have hd_pos : (0 : R) < ofNat (denomNat n j) := ofNat_pos (denomNat_pos (by omega) hjn)
      have h1 : ofNat (denomNat n j) ≤ ofNat (n * n) := ofRat_le_iff.mpr (by exact_mod_cast hd_le)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt (inv_pos hd_pos)) (le_of_lt (inv_pos hnn_pos)))
      have p1 : ofNat (denomNat n j) * (R.inv (ofNat (denomNat n j)) * R.inv (ofNat (n * n))) = R.inv (ofNat (n * n)) := by
        rw [← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hd_pos), R.one_mul]
      have p2 : ofNat (n * n) * (R.inv (ofNat (denomNat n j)) * R.inv (ofNat (n * n))) = R.inv (ofNat (denomNat n j)) := by
        rw [R.mul_comm (R.inv (ofNat (denomNat n j))), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hnn_pos), R.one_mul]
      rwa [p1, p2] at h2
    exact le_trans (mul_le_mul_of_nonneg_right hc_le (le_of_lt (inv_pos hnn_pos)))
      (mul_le_mul_of_nonneg_left hinv_le (le_trans (le_of_lt hc0_pos) hc_le))
  -- Single-step lower bound for dpAbs with step = m or step = m - 1:
  have hdp_step : ∀ (j idx : Nat), idx < m → idx + 1 ≤ j → j < n →
      R.inv (ofNat (denomNat n j)) * (cabs (z idx) * dpAbs m n z (j - (idx + 1))) ≤ dpAbs m n z j := by
    intro j idx hidx hle hjn
    cases j with
    | zero => omega
    | succ j' =>
      rw [dpAbs_succ_lt m n z j' hjn]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos (ofNat_pos (denomNat_pos (by omega) hjn))))
      have hsingle : ∀ (f : Nat → R) (M idx : Nat), idx < M → (∀ i, 0 ≤ f i) → f idx ≤ rsum f M := by
        intro f M idx hidx hf
        induction M with
        | zero => omega
        | succ M ihM =>
          unfold rsum
          by_cases heq : idx = M
          · subst heq
            have := add_le_add_left (rsum_nonneg hf idx) (f idx)
            rw [R.add_zero] at this; rwa [R.add_comm] at this
          · have h1 := ihM (by omega)
            have h2 := add_le_add_left (hf M) (rsum f M)
            rw [R.add_zero] at h2; exact le_trans h1 h2
      have h0 := hsingle (fun i => if i + 1 ≤ j' + 1 then cabs (z i) * dpAbs m n z (j' + 1 - (i + 1)) else 0) m idx hidx
        (fun i => by by_cases h : i + 1 ≤ j' + 1
                     · rw [ite_eq_left h]; exact mul_nonneg (cabs_nonneg _) (dpAbs_nonneg m n z _)
                     · rw [ite_eq_right h]; exact R.le_refl 0)
      rwa [ite_eq_left hle] at h0
  -- Induction on p + q:
  have hcomb : ∀ (p q : Nat), p * m + q * (m - 1) < n →
      rpow (c0 * R.inv (ofNat (n * n))) (p + q) ≤ dpAbs m n z (p * m + q * (m - 1)) := by
    intro p
    induction p with
    | zero =>
      intro q hqn
      induction q with
      | zero => simp [rpow, dpAbs, R.le_refl]
      | succ q ihq =>
        have hqmul : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := Nat.succ_mul q (m - 1)
        have hidx_eq : m - 2 + 1 = m - 1 := by omega
        rw [Nat.zero_add, rpow_succ, R.mul_comm]
        have hstep := hdp_step (0 * m + (q + 1) * (m - 1)) (m - 2) (by omega) (by rw [hqmul]; omega) hqn
        have hsub : 0 * m + (q + 1) * (m - 1) - (m - 2 + 1) = 0 * m + q * (m - 1) := by rw [hqmul, hidx_eq]; omega
        rw [hsub] at hstep
        have h1 := hstep_base (0 * m + (q + 1) * (m - 1)) (m - 1) (by omega) (by omega) (by rw [hqmul]; omega) hqn
        have hne_m : ¬ (m - 1 = m) := by omega
        rw [ite_eq_right hne_m] at h1
        have hsub' : 0 * m + (q + 1) * (m - 1) - (m - 1) = 0 * m + q * (m - 1) := by rw [hqmul]; omega
        rw [hsub'] at h1
        have hihq := ihq (by rw [hqmul] at hqn; omega)
        rw [Nat.zero_add] at hihq
        have h2 : c0 * R.inv (ofNat (n * n)) * rpow (c0 * R.inv (ofNat (n * n))) q ≤
            c0 * R.inv (ofNat (n * n)) * dpAbs m n z (0 * m + q * (m - 1)) :=
          mul_le_mul_of_nonneg_left hihq (mul_nonneg (le_of_lt hc0_pos) (le_of_lt (inv_pos hnn_pos)))
        have hrearr : cabs (z (m - 2)) * R.inv (ofNat (denomNat n (0 * m + (q + 1) * (m - 1)))) * dpAbs m n z (0 * m + q * (m - 1)) =
            R.inv (ofNat (denomNat n (0 * m + (q + 1) * (m - 1)))) * (cabs (z (m - 2)) * dpAbs m n z (0 * m + q * (m - 1))) := by
          rw [R.mul_comm (cabs (z (m - 2))), R.mul_assoc]
        rw [hrearr] at h1
        exact le_trans (le_trans h2 h1) hstep
    | succ p ihp =>
      intro q hqn
      have hpmul : (p + 1) * m = p * m + m := Nat.succ_mul p m
      have hidx_eq : m - 1 + 1 = m := by omega
      have hadd : (p + 1) + q = (p + q) + 1 := by omega
      rw [hadd, rpow_succ, R.mul_comm]
      have hstep := hdp_step ((p + 1) * m + q * (m - 1)) (m - 1) (by omega) (by rw [hpmul]; omega) hqn
      have hsub : (p + 1) * m + q * (m - 1) - (m - 1 + 1) = p * m + q * (m - 1) := by rw [hpmul, hidx_eq]; omega
      rw [hsub] at hstep
      have h1 := hstep_base ((p + 1) * m + q * (m - 1)) m (by omega) (by omega) (by rw [hpmul]; omega) hqn
      rw [ite_eq_left rfl] at h1
      have hsub' : (p + 1) * m + q * (m - 1) - m = p * m + q * (m - 1) := by rw [hpmul]; omega
      rw [hsub'] at h1
      have h2 : c0 * R.inv (ofNat (n * n)) * rpow (c0 * R.inv (ofNat (n * n))) (p + q) ≤
          c0 * R.inv (ofNat (n * n)) * dpAbs m n z (p * m + q * (m - 1)) :=
        mul_le_mul_of_nonneg_left (ihp q (by rw [hpmul] at hqn; omega)) (mul_nonneg (le_of_lt hc0_pos) (le_of_lt (inv_pos hnn_pos)))
      have hrearr : cabs (z (m - 1)) * R.inv (ofNat (denomNat n ((p + 1) * m + q * (m - 1)))) * dpAbs m n z (p * m + q * (m - 1)) =
          R.inv (ofNat (denomNat n ((p + 1) * m + q * (m - 1)))) * (cabs (z (m - 1)) * dpAbs m n z (p * m + q * (m - 1))) := by
        rw [R.mul_comm (cabs (z (m - 1))), R.mul_assoc]
      rw [hrearr] at h1
      exact le_trans (le_trans h2 h1) hstep
  have hk_eq : r * m + (s - r) * (m - 1) = k := by
    have h1 : r * m = r * (m - 1) + r := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv => lhs; rw [hm1]
      rw [Nat.mul_add, Nat.mul_one]
    have h2 : r * (m - 1) + (s - r) * (m - 1) = s * (m - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hr_le_s]
    omega
  have hres := hcomb r (s - r) (by omega)
  rw [hk_eq] at hres
  have hbase_le1 : c0 * R.inv (ofNat (n * n)) ≤ 1 := by
    have hnn_ge1 : (1 : R) ≤ ofNat (n * n) := ofRat_le_iff.mpr (by exact_mod_cast Nat.mul_pos hn_pos hn_pos)
    have hinv_le1 : R.inv (ofNat (n * n)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hnn_ge1 (le_of_lt (inv_pos hnn_pos))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hnn_pos)] at this
    exact le_trans (mul_le_mul_of_nonneg_right hc0_le1 (le_of_lt (inv_pos hnn_pos))) (by rwa [R.one_mul])
  have hpow_mono : ∀ (x : R) (a b : Nat), 0 ≤ x → x ≤ 1 → a ≤ b → rpow x b ≤ rpow x a := by
    intro x a b hx0 hx1 hab
    induction hab with
    | refl => exact R.le_refl _
    | @step b hab ih =>
      rw [rpow_succ]
      have := mul_le_mul_of_nonneg_left hx1 (rpow_nonneg hx0 b)
      rw [R.mul_one] at this; exact le_trans this ih
  have hs_le_k : r + (s - r) ≤ k := by
    have h1 : s ≤ s * (m - 1) := Nat.le_mul_of_pos_right s (by omega)
    omega
  exact le_trans (hpow_mono _ (r + (s - r)) k (mul_nonneg (le_of_lt hc0_pos) (le_of_lt (inv_pos hnn_pos))) hbase_le1 hs_le_k) hres


/-! ## Section 4b: Elementary Induction Lower Bound on cAbs and P_mn_abs -/

/-- For x >= 0 and x <= 1, (1 + x)^m <= 1 + m * x + m * 2^m * x^2 (crude elementary Taylor upper bound). -/
theorem rpow_one_add_le (m : Nat) {x : R} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rpow (1 + x) m ≤ 1 + ofNat m * x + ofNat (m * 2 ^ m) * (x * x) := by
  induction m with
  | zero =>
    rw [rpow_zero]
    have h0 : ofNat 0 = (0 : R) := rfl
    rw [Nat.zero_mul, h0, R.zero_mul, R.zero_mul, R.add_zero, R.add_zero]; exact R.le_refl 1
  | succ m ih =>
    rw [rpow_succ]
    have h1x : 0 ≤ 1 + x := by have := R.add_le_add (le_of_lt zero_lt_one) hx0; rwa [R.zero_add] at this
    have hstep := mul_le_mul_of_nonneg_right ih h1x
    -- Expand (1 + m*x + M*x^2) * (1 + x) = 1 + (m+1)*x + (m + M + M*x) * x^2
    -- Since x <= 1: m + M + M*x <= m + 2*M = m + 2*m*2^m <= (m+1)*2^(m+1)!
    let M := ofNat (m * 2 ^ m)
    have hexp : (1 + ofNat m * x + M * (x * x)) * (1 + x) =
        1 + ofNat (m + 1) * x + (ofNat m + M + M * x) * (x * x) := by
      rw [ofNat_succ, R.add_mul, R.add_mul, R.one_mul, R.mul_add, R.mul_add,
          R.mul_one, R.mul_one, R.add_mul, R.add_mul, R.add_mul, R.one_mul]
      have h1 : M * (x * x) * x = M * x * (x * x) := by
        rw [R.mul_assoc M (x * x) x, R.mul_comm (x * x) x, ← R.mul_assoc M x (x * x)]
      have h2 : ofNat m * x * x = ofNat m * (x * x) := R.mul_assoc _ _ _
      rw [h1, h2]
      have hrearr : ∀ a b c d : R, 1 + x + (a + b) + (c + d) = 1 + (a + x) + (b + c + d) := by
        intro a b c d
        calc 1 + x + (a + b) + (c + d)
            = (1 + (x + a) + b) + (c + d) := by rw [← R.add_assoc (1 + x) a b, R.add_assoc 1 x a]
          _ = 1 + (a + x) + (b + (c + d)) := by rw [R.add_comm x a, R.add_assoc (1 + (a + x)) b (c + d)]
          _ = 1 + (a + x) + (b + c + d) := by rw [← R.add_assoc b c d]
      exact hrearr _ _ _ _
    rw [hexp] at hstep
    have hcoeff : ofNat m + M + M * x ≤ ofNat ((m + 1) * 2 ^ (m + 1)) := by
      have hM_nn : 0 ≤ M := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)
      have hMx : M * x ≤ M := by have := mul_le_mul_of_nonneg_left hx1 hM_nn; rwa [R.mul_one] at this
      have hle1 : ofNat m + M + M * x ≤ ofNat m + M + M := R.add_le_add (R.le_refl _) hMx
      have hle2 : ofNat m + M + M = ofNat (m + m * 2 ^ m + m * 2 ^ m) := by
        rw [ofNat_add, ofNat_add]
      rw [hle2] at hle1
      have hnat : m + m * 2 ^ m + m * 2 ^ m ≤ (m + 1) * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hm1 : m ≤ m * (2 ^ m * 2) := by
          have : 1 ≤ 2 ^ m * 2 := by omega
          exact Nat.le_mul_of_pos_right m (by omega)
        have h2 : m * 2 ^ m + m * 2 ^ m = m * (2 ^ m * 2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (m * 2 ^ m) 2, Nat.two_mul]
        have h3 : m ≤ 2 ^ m * 2 := by
          have := nat_lt_pow2 m; omega
        omega
      exact le_trans hle1 (ofRat_le_iff.mpr (by exact_mod_cast hnat))
    have hfin := R.add_le_add (R.le_refl (1 + ofNat (m + 1) * x))
      (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hx0 hx0))
    exact le_trans hstep hfin

/-- Ratio of consecutive denominators: for k >= 2*m and k < n and 1 <= j <= m:
    denomNat n (k - j) / denomNat n k >= (k - m) / k! -/
theorem denom_ratio_lower {m n k j : Nat} (hm : 1 ≤ m) (hk : m < k) (hkn : k < n) (hj : j ≤ m) :
    ofNat (k - m) / ofNat k ≤ ofNat (denomNat n (k - j)) / ofNat (denomNat n k) := by
  have hk_pos : (0 : R) < ofNat k := ofNat_pos (by omega)
  have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) hkn)
  -- Cross-multiply: (k - m) * denomNat n k <= k * denomNat n (k - j)
  have hnat : (k - m) * denomNat n k ≤ k * denomNat n (k - j) := by
    unfold denomNat
    have h1 : (k - m) * (4 * k * (n - k)) = 4 * k * ((k - m) * (n - k)) := by grind
    have h2 : k * (4 * (k - j) * (n - (k - j))) = 4 * k * ((k - j) * (n - (k - j))) := by grind
    rw [h1, h2]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by omega) (by omega)
  have hR : ofNat (k - m) * ofNat (denomNat n k) ≤ ofNat k * ofNat (denomNat n (k - j)) := by
    rw [← ofNat_mul, ← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast hnat)
  have hmul := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hk_pos)) (le_of_lt (inv_pos hdk_pos)))
  have p1 : ofNat (k - m) * ofNat (denomNat n k) * (R.inv (ofNat k) * R.inv (ofNat (denomNat n k))) =
      ofNat (k - m) / ofNat k := by
    change ofNat (k - m) * ofNat (denomNat n k) * (R.inv (ofNat k) * R.inv (ofNat (denomNat n k))) =
      ofNat (k - m) * R.inv (ofNat k)
    rw [R.mul_assoc (ofNat (k - m)), ← R.mul_assoc (ofNat (denomNat n k)),
        R.mul_comm (ofNat (denomNat n k)) (R.inv (ofNat k)), R.mul_assoc (R.inv (ofNat k)),
        R.mul_inv_cancel (ne_zero_of_pos hdk_pos), R.mul_one]
  have p2 : ofNat k * ofNat (denomNat n (k - j)) * (R.inv (ofNat k) * R.inv (ofNat (denomNat n k))) =
      ofNat (denomNat n (k - j)) / ofNat (denomNat n k) := by
    change ofNat k * ofNat (denomNat n (k - j)) * (R.inv (ofNat k) * R.inv (ofNat (denomNat n k))) =
      ofNat (denomNat n (k - j)) * R.inv (ofNat (denomNat n k))
    rw [R.mul_comm (ofNat k) (ofNat (denomNat n (k - j))), R.mul_assoc (ofNat (denomNat n (k - j))),
        ← R.mul_assoc (ofNat k), R.mul_inv_cancel (ne_zero_of_pos hk_pos), R.one_mul]
  rwa [p1, p2] at hmul

/-- Lower bound on epsR ratio: for k >= 2*m, k < n, j <= m:
    epsR m n (k - j) <= epsR m n k * (ofNat k / ofNat (k - m))! -/
theorem epsR_shift_upper {m n k j : Nat} (hm : 1 ≤ m) (hk : m < k) (hkn : k < n) (hj : j ≤ m) :
    epsR m n (k - j) ≤ epsR m n k * (ofNat k / ofNat (k - m)) := by
  -- Equivalent to: nthRoot m d_k * (k - m) <= nthRoot m d_{k-j} * k,
  -- which follows from (d_{k-j} / d_k) >= (k - m) / k >= ((k - m) / k)^m!
  have hk_pos : (0 : R) < ofNat k := ofNat_pos (by omega)
  have hkm_pos : (0 : R) < ofNat (k - m) := ofNat_pos (by omega)
  have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) hkn)
  have hdkj_pos : (0 : R) < ofNat (denomNat n (k - j)) := ofNat_pos (denomNat_pos (by omega) (by omega))
  have hrat := denom_ratio_lower hm hk hkn hj
  -- Since (k-m)/k <= 1, ((k-m)/k)^m <= (k-m)/k <= d_{k-j} / d_k!
  have hle1 : ofNat (k - m) / ofNat k ≤ 1 := by
    change ofNat (k - m) * R.inv (ofNat k) ≤ 1
    have h1 : ofNat (k - m) ≤ ofNat k := ofRat_le_iff.mpr (by exact_mod_cast (by omega : k - m ≤ k))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hk_pos))
    rwa [R.mul_inv_cancel (ne_zero_of_pos hk_pos)] at h2
  have hpow_le : rpow (ofNat (k - m) / ofNat k) m ≤ ofNat (k - m) / ofNat k := by
    have aux : ∀ p : Nat, 1 ≤ p → rpow (ofNat (k - m) / ofNat k) p ≤ ofNat (k - m) / ofNat k := by
      intro p hp
      cases p with
      | zero => omega
      | succ p' =>
        induction p' with
        | zero => rw [rpow_one]; exact R.le_refl _
        | succ p'' ih =>
          rw [rpow_succ]
          have := mul_le_mul_of_nonneg_left hle1 (rpow_nonneg (le_of_lt (div_pos hkm_pos hk_pos)) (p'' + 1))
          rw [R.mul_one] at this; exact le_trans this (ih (by omega))
    exact aux m hm
  have hpow_le_d : rpow (ofNat (k - m) / ofNat k) m ≤ ofNat (denomNat n (k - j)) / ofNat (denomNat n k) :=
    le_trans hpow_le hrat
  -- Take m-th roots of both sides!
  have hroot_le : ofNat (k - m) / ofNat k ≤ nthRoot m (ofNat (denomNat n (k - j))) / nthRoot m (ofNat (denomNat n k)) := by
    have hrk_pos := nthRoot_pos hm hdk_pos
    have hrkj_pos := nthRoot_pos hm hdkj_pos
    have hr_div_pow : rpow (nthRoot m (ofNat (denomNat n (k - j))) / nthRoot m (ofNat (denomNat n k))) m =
        ofNat (denomNat n (k - j)) / ofNat (denomNat n k) := by
      change rpow (nthRoot m (ofNat (denomNat n (k - j))) * R.inv (nthRoot m (ofNat (denomNat n k)))) m = _
      rw [rpow_mul_base, nthRoot_pow hm (le_of_lt hdkj_pos)]
      have hinv_pow : ∀ (x : R) (p : Nat), x ≠ 0 → rpow (R.inv x) p = R.inv (rpow x p) := by
        intro x p hx; induction p with
        | zero =>
          rw [rpow_zero, rpow_zero]
          calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
            _ = R.inv 1 := R.one_mul _
        | succ p ihp =>
          have hpx : rpow x p ≠ 0 := by
            intro hc
            have h1 := rpow_rabs x p; rw [hc, rabs_zero] at h1
            have hax : 0 < rabs x := by
              rcases rabs_nonneg x with hp | heq
              · exact hp
              · exfalso; exact hx (rabs_eq_zero.mp heq.symm)
            exact lt_irrefl 0 (h1 ▸ rpow_pos hax p)
          rw [rpow_succ, ihp, rpow_succ, inv_mul_eq hpx hx, R.mul_comm]
      rw [hinv_pow _ m (ne_zero_of_pos hrk_pos), nthRoot_pow hm (le_of_lt hdk_pos)]; rfl
    rw [← not_lt]; intro hlt
    have hpow_lt := rpow_lt_rpow (le_of_lt (div_pos hrkj_pos hrk_pos)) hlt hm
    rw [hr_div_pow] at hpow_lt
    exact lt_irrefl _ (lt_of_lt_of_le hpow_lt hpow_le_d)
  -- Invert hroot_le: (d_k^{1/m} / d_{k-j}^{1/m}) <= k / (k - m), then divide by d_k^{1/m}!
  have hrk_pos := nthRoot_pos hm hdk_pos
  have hrkj_pos := nthRoot_pos hm hdkj_pos
  have hmul := mul_le_mul_of_nonneg_right hroot_le
    (mul_nonneg (le_of_lt (inv_pos hrkj_pos)) (le_of_lt (div_pos hk_pos hkm_pos)))
  have p1 : (ofNat (k - m) / ofNat k) * (R.inv (nthRoot m (ofNat (denomNat n (k - j)))) * (ofNat k / ofNat (k - m))) =
      epsR m n (k - j) := by
    unfold epsR
    change (ofNat (k - m) * R.inv (ofNat k)) * (R.inv (nthRoot m (ofNat (denomNat n (k - j)))) * (ofNat k * R.inv (ofNat (k - m)))) = _
    let e := R.inv (nthRoot m (ofNat (denomNat n (k - j))))
    have hprod1 : (ofNat (k - m) * R.inv (ofNat k)) * (ofNat k * R.inv (ofNat (k - m))) = 1 := by
      calc (ofNat (k - m) * R.inv (ofNat k)) * (ofNat k * R.inv (ofNat (k - m)))
          = ofNat (k - m) * ((R.inv (ofNat k) * ofNat k) * R.inv (ofNat (k - m))) := by
            rw [R.mul_assoc, ← R.mul_assoc (R.inv (ofNat k)) (ofNat k)]
        _ = ofNat (k - m) * R.inv (ofNat (k - m)) := by rw [R.inv_mul_cancel (ne_zero_of_pos hk_pos), R.one_mul]
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos hkm_pos)
    calc (ofNat (k - m) * R.inv (ofNat k)) * (e * (ofNat k * R.inv (ofNat (k - m))))
        = e * ((ofNat (k - m) * R.inv (ofNat k)) * (ofNat k * R.inv (ofNat (k - m)))) := by
          rw [R.mul_comm e, ← R.mul_assoc, R.mul_comm _ e]
      _ = e := by rw [hprod1, R.mul_one]
  have p2 : (nthRoot m (ofNat (denomNat n (k - j))) / nthRoot m (ofNat (denomNat n k))) *
      (R.inv (nthRoot m (ofNat (denomNat n (k - j)))) * (ofNat k / ofNat (k - m))) =
      epsR m n k * (ofNat k / ofNat (k - m)) := by
    unfold epsR
    change (nthRoot m (ofNat (denomNat n (k - j))) * R.inv (nthRoot m (ofNat (denomNat n k)))) *
      (R.inv (nthRoot m (ofNat (denomNat n (k - j)))) * (ofNat k / ofNat (k - m))) = _
    calc (nthRoot m (ofNat (denomNat n (k - j))) * R.inv (nthRoot m (ofNat (denomNat n k)))) *
          (R.inv (nthRoot m (ofNat (denomNat n (k - j)))) * (ofNat k / ofNat (k - m)))
        = (nthRoot m (ofNat (denomNat n (k - j))) * R.inv (nthRoot m (ofNat (denomNat n (k - j))))) *
          (R.inv (nthRoot m (ofNat (denomNat n k))) * (ofNat k / ofNat (k - m))) := by
          rw [R.mul_assoc, ← R.mul_assoc (R.inv (nthRoot m (ofNat (denomNat n k)))),
              R.mul_comm (R.inv (nthRoot m (ofNat (denomNat n k)))) (R.inv (nthRoot m (ofNat (denomNat n (k - j))))),
              R.mul_assoc (R.inv (nthRoot m (ofNat (denomNat n (k - j))))), ← R.mul_assoc]
      _ = R.inv (nthRoot m (ofNat (denomNat n k))) * (ofNat k / ofNat (k - m)) := by
          rw [R.mul_inv_cancel (ne_zero_of_pos hrkj_pos), R.one_mul]
  rwa [p1, p2] at hmul

/-- Rescaled recurrence lower bound for cAbs:
    for m <= k < n (with k > m),
    cAbs k >= ((k - m) / k) * cAbs (k - m) + |w| * epsR k * ((k - m) / k) * cAbs (k - (m - 1))! -/
theorem cAbs_recurrence_ge {m n : Nat} (hm : 3 ≤ m) {z : Nat → C} {ζ w : C}
    (hζ_ne : ζ ≠ 0) (hζm : cpow ζ m = z (m - 1)) (hw_mul : w * cpow ζ (m - 1) = z (m - 2))
    {k : Nat} (hk : m < k) (hkn : k < n) :
    (ofNat (k - m) / ofNat k) * cAbs m n z (cabs ζ) (k - m) +
    cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * cAbs m n z (cabs ζ) (k - (m - 1)) ≤
    cAbs m n z (cabs ζ) k := by
  have hr_pos : 0 < cabs ζ := cabs_pos hζ_ne
  have hscale_nn : 0 ≤ scaleR m n (cabs ζ) k :=
    mul_nonneg (rpow_nonneg (le_of_lt (inv_pos hr_pos)) k)
      (rprod_nonneg (fun j => nthRoot_nonneg (by omega) (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))) 1 k)
  have hdp := dpAbs_two_term_ge hm z (by omega) hkn
  have h1 := mul_le_mul_of_nonneg_left hdp hscale_nn
  change scaleR m n (cabs ζ) k * (R.inv (ofNat (denomNat n k)) * (cabs (z (m - 1)) * dpAbs m n z (k - m) +
      cabs (z (m - 2)) * dpAbs m n z (k - (m - 1)))) ≤ cAbs m n z (cabs ζ) k at h1
  rw [R.mul_add, R.mul_add] at h1
  -- Compute scaleR k / (d_k * scaleR (k - m)) * |z(m-1)| = prod_{j=k-m+1}^{k-1} (d_j / d_k)^{1/m} >= (k - m) / k!
  have hscale_split : ∀ (r : Nat), r ≤ k →
      scaleR m n (cabs ζ) k =
        scaleR m n (cabs ζ) (k - r) * rpow (R.inv (cabs ζ)) r *
        rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k - r + 1) r := by
    intro r hrk
    unfold scaleR
    have hk_eq : k = (k - r) + r := by omega
    conv => lhs; rw [hk_eq, rpow_add, rprod_split]
    have h1eq : 1 + (k - r) = k - r + 1 := by omega
    rw [h1eq]
    have hrearr : ∀ A B P Q : R, A * B * (P * Q) = A * P * B * Q := by
      intro A B P Q
      calc A * B * (P * Q) = A * (B * P) * Q := by rw [R.mul_assoc, ← R.mul_assoc B P Q, ← R.mul_assoc]
        _ = A * (P * B) * Q := by rw [R.mul_comm B P]
        _ = A * P * B * Q := by rw [← R.mul_assoc A P B]
    exact hrearr _ _ _ _
  -- Helper: (1/r)^p * r^p = 1
  have hinv_rpow : ∀ p : Nat, rpow (R.inv (cabs ζ)) p * rpow (cabs ζ) p = 1 := fun p => by
    rw [← rpow_mul_base, R.inv_mul_cancel (ne_zero_of_pos hr_pos)]
    induction p with | zero => rfl | succ k ih => rw [rpow_succ, ih, R.mul_one]
  have hzm_abs : cabs (z (m - 1)) = rpow (cabs ζ) m := by rw [← hζm, cabs_cpow]
  have hzm1_abs : cabs (z (m - 2)) = cabs w * rpow (cabs ζ) (m - 1) := by rw [← hw_mul, cabs_mul, cabs_cpow]
  -- Helper: for j in [k-m+1 .. k-1], (d_j / d_k)^{1/m} >= ((k - m) / k)^{1/m}, wait:
  -- even simpler: prod_{j=k-r+1}^k d_j^{1/m} / d_k = epsR k^{m - r} * prod_{j=k-r+1}^{k-1} (d_j / d_k)^{1/m},
  -- and each (d_j / d_k) >= (k - m) / k, so (prod_{j=k-r+1}^{k-1} (d_j / d_k)^{1/m})^m = prod_{j=k-r+1}^{k-1} (d_j / d_k) >= ((k - m) / k)^{r-1} >= ((k - m) / k)^m!
  -- Taking m-th root: prod_{j=k-r+1}^{k-1} (d_j / d_k)^{1/m} >= (k - m) / k!!
  have hprod_ge : ∀ r : Nat, 1 ≤ r → r ≤ m →
      ofNat (k - m) / ofNat k ≤
        rprod (fun j => nthRoot m (ofNat (denomNat n j)) * epsR m n k) (k - r + 1) (r - 1) := by
    intro r hr1 hrm
    have hk_pos : (0 : R) < ofNat k := ofNat_pos (by omega)
    have hkm_pos : (0 : R) < ofNat (k - m) := ofNat_pos (by omega)
    have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) hkn)
    have hle1 : ofNat (k - m) / ofNat k ≤ 1 := by
      change ofNat (k - m) * R.inv (ofNat k) ≤ 1
      have h1' : ofNat (k - m) ≤ ofNat k := ofRat_le_iff.mpr (by exact_mod_cast (by omega : k - m ≤ k))
      have h2' := mul_le_mul_of_nonneg_right h1' (le_of_lt (inv_pos hk_pos))
      rwa [R.mul_inv_cancel (ne_zero_of_pos hk_pos)] at h2'
    have hnn_rhs : 0 ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j)) * epsR m n k) (k - r + 1) (r - 1) :=
      rprod_nonneg (fun j => mul_nonneg (nthRoot_nonneg (by omega) (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)))
        (le_of_lt (inv_pos (nthRoot_pos (by omega) hdk_pos)))) _ _
    rw [← not_lt]; intro hlt
    have hpow_lt := rpow_lt_rpow hnn_rhs hlt (by omega : 1 ≤ m)
    rw [rprod_rpow] at hpow_lt
    -- Compute each factor's m-th power: (d_j^{1/m} * d_k^{-1/m})^m = d_j / d_k >= (k - m) / k!
    have hfac_ge : ∀ j : Nat, k - r + 1 ≤ j → j < k - r + 1 + (r - 1) →
        ofNat (k - m) / ofNat k ≤ rpow (nthRoot m (ofNat (denomNat n j)) * epsR m n k) m := by
      intro j hj1 hj2
      have hdj_nn : (0 : R) ≤ ofNat (denomNat n j) := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le (denomNat n j))
      rw [rpow_mul_base, nthRoot_pow (by omega) hdj_nn]
      have heps_pow : rpow (epsR m n k) m = R.inv (ofNat (denomNat n k)) := by
        unfold epsR
        have hrk_pos := nthRoot_pos (by omega : 1 ≤ m) hdk_pos
        have hinv_p : ∀ (x : R) (p : Nat), x ≠ 0 → rpow (R.inv x) p = R.inv (rpow x p) := by
          intro x p hx; induction p with
          | zero =>
            rw [rpow_zero, rpow_zero]
            calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
              _ = R.inv 1 := R.one_mul _
          | succ p ihp =>
            have hpx : rpow x p ≠ 0 := fun hc => by
              have h1 := rpow_rabs x p; rw [hc, rabs_zero] at h1
              have hax : 0 < rabs x := by
                rcases rabs_nonneg x with hp | heq
                · exact hp
                · exfalso; exact hx (rabs_eq_zero.mp heq.symm)
              exact lt_irrefl 0 (h1 ▸ rpow_pos hax p)
            rw [rpow_succ, ihp, rpow_succ, inv_mul_eq hpx hx, R.mul_comm]
        rw [hinv_p _ m (ne_zero_of_pos hrk_pos), nthRoot_pow (by omega) (le_of_lt hdk_pos)]
      rw [heps_pow]
      have hj_eq : j = k - (k - j) := by omega
      conv => rhs; rw [hj_eq]
      exact denom_ratio_lower (by omega) hk hkn (by omega)
    have hprod_pow_ge : rpow (ofNat (k - m) / ofNat k) (r - 1) ≤
        rprod (fun j => rpow (nthRoot m (ofNat (denomNat n j)) * epsR m n k) m) (k - r + 1) (r - 1) := by
      rw [← rprod_const (ofNat (k - m) / ofNat k) (k - r + 1) (r - 1)]
      exact rprod_le_rprod _ _ (fun _ _ _ => le_of_lt (div_pos hkm_pos hk_pos)) hfac_ge
    -- Since r - 1 <= m and (k-m)/k <= 1, ((k-m)/k)^m <= ((k-m)/k)^(r-1)!
    have hpow_mono : ∀ (a b : Nat), a ≤ b → rpow (ofNat (k - m) / ofNat k) b ≤ rpow (ofNat (k - m) / ofNat k) a := by
      intro a b hab; induction hab with
      | refl => exact R.le_refl _
      | @step b hab ih =>
        rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hle1 (rpow_nonneg (le_of_lt (div_pos hkm_pos hk_pos)) b)
        rw [R.mul_one] at this; exact le_trans this ih
    exact lt_irrefl _ (lt_of_lt_of_le hpow_lt (le_trans (hpow_mono (r - 1) m (by omega)) hprod_pow_ge))
  -- Now match the two terms of h1!
  have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) hkn)
  have hrk_pos := nthRoot_pos (by omega : 1 ≤ m) hdk_pos
  have heps_mul_root : nthRoot m (ofNat (denomNat n k)) * epsR m n k = 1 :=
    R.mul_inv_cancel (ne_zero_of_pos hrk_pos)
  have hd_inv_eq : R.inv (ofNat (denomNat n k)) = rpow (epsR m n k) m := by
    unfold epsR
    have hinv_p : ∀ (x : R) (p : Nat), x ≠ 0 → rpow (R.inv x) p = R.inv (rpow x p) := by
      intro x p hx; induction p with
      | zero =>
        rw [rpow_zero, rpow_zero]
        calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
          _ = R.inv 1 := R.one_mul _
      | succ p ihp =>
        have hpx : rpow x p ≠ 0 := fun hc => by
          have h1 := rpow_rabs x p; rw [hc, rabs_zero] at h1
          have hax : 0 < rabs x := by
            rcases rabs_nonneg x with hp | heq
            · exact hp
            · exfalso; exact hx (rabs_eq_zero.mp heq.symm)
          exact lt_irrefl 0 (h1 ▸ rpow_pos hax p)
        rw [rpow_succ, ihp, rpow_succ, inv_mul_eq hpx hx, R.mul_comm]
    rw [hinv_p _ m (ne_zero_of_pos hrk_pos), nthRoot_pow (by omega) (le_of_lt hdk_pos)]
  -- Term 1: scaleR k * (1/d_k * (|z(m-1)| * dpAbs(k-m))) = prod_{j=k-m+1}^{k-1} (d_j^{1/m} * epsR k) * cAbs(k-m)
  have ht1_eq : scaleR m n (cabs ζ) k * (R.inv (ofNat (denomNat n k)) * (cabs (z (m - 1)) * dpAbs m n z (k - m))) =
      rprod (fun j => nthRoot m (ofNat (denomNat n j)) * epsR m n k) (k - m + 1) (m - 1) * cAbs m n z (cabs ζ) (k - m) := by
    rw [hscale_split m (by omega), hzm_abs, hd_inv_eq]
    have hm1 : m = (m - 1) + 1 := by omega
    have hsplit_p : rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k - m + 1) m =
        rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k - m + 1) (m - 1) * nthRoot m (ofNat (denomNat n k)) := by
      have h1 : ∀ (f : Nat → R) (a L : Nat), rprod f a (L + 1) = rprod f a L * f (a + L) := fun _ _ _ => rfl
      have h2 := h1 (fun j => nthRoot m (ofNat (denomNat n j))) (k - m + 1) (m - 1)
      rw [← hm1] at h2
      rw [h2]; congr 1; apply congrArg (fun t => nthRoot m (ofNat (denomNat n t))); omega
    rw [hsplit_p]
    have heps_split : rpow (epsR m n k) m = rpow (epsR m n k) (m - 1) * epsR m n k := by
      have h1 := rpow_succ (epsR m n k) (m - 1)
      rwa [← hm1] at h1
    rw [heps_split, rprod_mul, rprod_const]
    unfold cAbs
    have halg : ∀ S Rinv Rm P dk E e D : R, Rinv * Rm = 1 → dk * e = 1 →
        S * Rinv * (P * dk) * (E * e * (Rm * D)) = (P * E) * (S * D) := by
      intro S Rinv Rm P dk E e D hRR hde
      calc S * Rinv * (P * dk) * (E * e * (Rm * D))
          = (P * E) * (S * D) * ((Rinv * Rm) * (dk * e)) := by
            have p1 : S * Rinv * (P * dk) = (S * P) * (Rinv * dk) := by
              rw [R.mul_assoc, ← R.mul_assoc Rinv P dk, R.mul_comm Rinv P, R.mul_assoc P Rinv dk, ← R.mul_assoc]
            have p2 : E * e * (Rm * D) = (E * D) * (Rm * e) := by
              rw [R.mul_assoc, ← R.mul_assoc e Rm D, R.mul_comm e Rm, R.mul_assoc Rm e D, R.mul_comm e D, ← R.mul_assoc Rm D e,
                  R.mul_comm Rm D, R.mul_assoc D Rm e, ← R.mul_assoc]
            rw [p1, p2]
            have p3 : (S * P) * (Rinv * dk) * ((E * D) * (Rm * e)) = ((S * P) * (E * D)) * ((Rinv * dk) * (Rm * e)) := by
              rw [R.mul_assoc, ← R.mul_assoc (Rinv * dk), R.mul_comm (Rinv * dk) (E * D), R.mul_assoc (E * D), ← R.mul_assoc]
            have p4 : (S * P) * (E * D) = (P * E) * (S * D) := by
              rw [R.mul_comm S P, R.mul_assoc, ← R.mul_assoc S E D, R.mul_comm S E, R.mul_assoc E S D, ← R.mul_assoc]
            have p5 : (Rinv * dk) * (Rm * e) = (Rinv * Rm) * (dk * e) := by
              rw [R.mul_assoc, ← R.mul_assoc dk Rm e, R.mul_comm dk Rm, R.mul_assoc Rm dk e, ← R.mul_assoc]
            rw [p3, p4, p5]
        _ = (P * E) * (S * D) := by rw [hRR, hde, R.mul_one, R.mul_one]
    exact halg _ _ _ _ _ _ _ _ (hinv_rpow m) heps_mul_root
  -- Term 2: scaleR k * (1/d_k * (|z(m-2)| * dpAbs(k-(m-1)))) = |w| * epsR k * prod_{j=k-m+2}^{k-1} (d_j^{1/m} * epsR k) * cAbs(k-(m-1))
  have ht2_eq : scaleR m n (cabs ζ) k * (R.inv (ofNat (denomNat n k)) * (cabs (z (m - 2)) * dpAbs m n z (k - (m - 1)))) =
      cabs w * epsR m n k * rprod (fun j => nthRoot m (ofNat (denomNat n j)) * epsR m n k) (k - (m - 1) + 1) (m - 2) *
      cAbs m n z (cabs ζ) (k - (m - 1)) := by
    rw [hscale_split (m - 1) (by omega), hzm1_abs, hd_inv_eq]
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    have hsplit_p : rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k - (m - 1) + 1) (m - 1) =
        rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k - (m - 1) + 1) (m - 2) * nthRoot m (ofNat (denomNat n k)) := by
      have h1 : ∀ (f : Nat → R) (a L : Nat), rprod f a (L + 1) = rprod f a L * f (a + L) := fun _ _ _ => rfl
      have h2 := h1 (fun j => nthRoot m (ofNat (denomNat n j))) (k - (m - 1) + 1) (m - 2)
      rw [← hm1] at h2
      rw [h2]; congr 1; apply congrArg (fun t => nthRoot m (ofNat (denomNat n t))); omega
    rw [hsplit_p]
    have heps_split : rpow (epsR m n k) m = rpow (epsR m n k) (m - 2) * (epsR m n k * epsR m n k) := by
      have hm2 : (m - 2) + 2 = m := by omega
      have h1 := rpow_add (epsR m n k) (m - 2) 2
      rw [hm2, rpow, rpow, rpow_zero, R.one_mul] at h1
      exact h1
    rw [heps_split, rprod_mul, rprod_const]
    unfold cAbs
    have halg : ∀ S Rinv Rm P dk E e D W : R, Rinv * Rm = 1 → dk * e = 1 →
        S * Rinv * (P * dk) * (E * (e * e) * (W * Rm * D)) = W * e * (P * E) * (S * D) := by
      intro S Rinv Rm P dk E e D W hRR hde
      calc S * Rinv * (P * dk) * (E * (e * e) * (W * Rm * D))
          = W * e * (P * E) * (S * D) * ((Rinv * Rm) * (dk * e)) := by
            have p1 : S * Rinv * (P * dk) = (S * P) * (Rinv * dk) := by
              rw [R.mul_assoc, ← R.mul_assoc Rinv P dk, R.mul_comm Rinv P, R.mul_assoc P Rinv dk, ← R.mul_assoc]
            have p2 : E * (e * e) * (W * Rm * D) = (W * e * E * D) * (Rm * e) := by
              have q1 : E * (e * e) = (e * E) * e := by rw [← R.mul_assoc, R.mul_comm E e]
              have q2 : W * Rm * D = (W * D) * Rm := by rw [R.mul_assoc, R.mul_comm Rm D, ← R.mul_assoc]
              rw [q1, q2]
              have q3 : (e * E) * e * ((W * D) * Rm) = ((e * E) * (W * D)) * (Rm * e) := by
                rw [R.mul_assoc, ← R.mul_assoc e (W * D) Rm, R.mul_comm e (W * D), R.mul_assoc (W * D) e Rm,
                    R.mul_comm e Rm, ← R.mul_assoc]
              have q4 : (e * E) * (W * D) = W * e * E * D := by
                rw [R.mul_comm (e * E) (W * D), R.mul_assoc W D (e * E), R.mul_comm D (e * E),
                    ← R.mul_assoc W (e * E) D, ← R.mul_assoc W e E]
              rw [q3, q4]
            rw [p1, p2]
            have p3 : (S * P) * (Rinv * dk) * ((W * e * E * D) * (Rm * e)) =
                ((S * P) * (W * e * E * D)) * ((Rinv * dk) * (Rm * e)) := by
              rw [R.mul_assoc, ← R.mul_assoc (Rinv * dk), R.mul_comm (Rinv * dk) (W * e * E * D),
                  R.mul_assoc (W * e * E * D), ← R.mul_assoc]
            have p4 : (S * P) * (W * e * E * D) = W * e * (P * E) * (S * D) := by
              calc (S * P) * (W * e * E * D)
                  = P * (W * e * E * (D * S)) := by
                    rw [R.mul_comm S P, R.mul_assoc P S, R.mul_comm S (W * e * E * D), R.mul_assoc (W * e * E) D S]
                _ = (P * (W * e * E)) * (S * D) := by rw [R.mul_comm D S, ← R.mul_assoc P (W * e * E) (S * D)]
                _ = W * e * (P * E) * (S * D) := by
                    rw [R.mul_comm P (W * e * E), R.mul_assoc (W * e) E P, R.mul_comm E P]
            have p5 : (Rinv * dk) * (Rm * e) = (Rinv * Rm) * (dk * e) := by
              rw [R.mul_assoc, ← R.mul_assoc dk Rm e, R.mul_comm dk Rm, R.mul_assoc Rm dk e, ← R.mul_assoc]
            rw [p3, p4, p5]
        _ = W * e * (P * E) * (S * D) := by rw [hRR, hde, R.mul_one, R.mul_one]
    exact halg _ _ _ _ _ _ _ _ _ (hinv_rpow (m - 1)) heps_mul_root
  rw [ht1_eq, ht2_eq] at h1
  have hcAbs_nn : ∀ j : Nat, 0 ≤ cAbs m n z (cabs ζ) j := fun j =>
    mul_nonneg (mul_nonneg (rpow_nonneg (le_of_lt (inv_pos hr_pos)) j)
      (rprod_nonneg (fun i => nthRoot_nonneg (by omega) (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))) 1 j))
      (dpAbs_nonneg m n z j)
  have hle_t1 := mul_le_mul_of_nonneg_right (hprod_ge m (by omega) (Nat.le_refl m)) (hcAbs_nn (k - m))
  have hle_t2 : cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * cAbs m n z (cabs ζ) (k - (m - 1)) ≤
      cabs w * epsR m n k * rprod (fun j => nthRoot m (ofNat (denomNat n j)) * epsR m n k) (k - (m - 1) + 1) (m - 2) *
      cAbs m n z (cabs ζ) (k - (m - 1)) := by
    have hp := hprod_ge (m - 1) (by omega) (by omega)
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub] at hp
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (mul_nonneg (cabs_nonneg w) (le_of_lt (inv_pos hrk_pos))))
      (hcAbs_nn (k - (m - 1)))
  exact le_trans (R.add_le_add hle_t1 hle_t2) h1


/-! ## Section 4c: Complete Lower Bound Theorem for P_mn_abs m n z -/

/-- Uniform upper bound on epsR m n k: for 1 <= k < n and n >= 2,
    epsR m n k <= R.inv (nthRoot m (ofNat n)). -/
theorem epsR_uniform_upper {m n k : Nat} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkn : k < n) :
    epsR m n k ≤ R.inv (nthRoot m (ofNat n)) := by
  have hd_ge : n ≤ denomNat n k := by
    unfold denomNat
    -- 4 * k * (n - k) >= 4 * (n - 1) >= n (since k >= 1 and n - k >= 1)!
    have h1 : n - 1 ≤ k * (n - k) := by
      -- (k - 1) * (n - k - 1) >= 0 => k * (n - k) >= k + (n - k) - 1 = n - 1!
      have ha : 1 ≤ k := hk1
      have hb : 1 ≤ n - k := by omega
      have hprod : (k - 1) * (n - k - 1) + k + (n - k) = k * (n - k) + 1 := by
        have hk_eq : k = (k - 1) + 1 := by omega
        have hnk_eq : n - k = (n - k - 1) + 1 := by omega
        calc (k - 1) * (n - k - 1) + k + (n - k)
            = (k - 1) * (n - k - 1) + (k - 1) + (n - k - 1) + 1 + 1 := by omega
          _ = ((k - 1) + 1) * ((n - k - 1) + 1) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          _ = k * (n - k) + 1 := by rw [← hk_eq, ← hnk_eq]
      omega
    have h4 : 4 * (n - 1) ≤ 4 * (k * (n - k)) := Nat.mul_le_mul_left 4 h1
    rw [← Nat.mul_assoc] at h4; omega
  have hn_pos : (0 : R) < ofNat n := ofNat_pos (by omega)
  have hd_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos hk1 hkn)
  have hrn_pos := nthRoot_pos hm hn_pos
  have hrd_pos := nthRoot_pos hm hd_pos
  have hr_le : nthRoot m (ofNat n) ≤ nthRoot m (ofNat (denomNat n k)) :=
    nthRoot_le_nthRoot hm (le_of_lt hn_pos) (ofRat_le_iff.mpr (by exact_mod_cast hd_ge))
  have hmul := mul_le_mul_of_nonneg_right hr_le (mul_nonneg (le_of_lt (inv_pos hrn_pos)) (le_of_lt (inv_pos hrd_pos)))
  have p1 : nthRoot m (ofNat n) * (R.inv (nthRoot m (ofNat n)) * R.inv (nthRoot m (ofNat (denomNat n k)))) =
      epsR m n k := by
    unfold epsR; rw [← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hrn_pos), R.one_mul]
  have p2 : nthRoot m (ofNat (denomNat n k)) * (R.inv (nthRoot m (ofNat n)) * R.inv (nthRoot m (ofNat (denomNat n k)))) =
      R.inv (nthRoot m (ofNat n)) := by
    rw [R.mul_comm (R.inv (nthRoot m (ofNat n))), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hrd_pos), R.one_mul]
  rwa [p1, p2] at hmul

/-- Uniform lower bound on epsR m n k: for 1 <= k < n,
    R.inv (nthRoot m (ofNat (n * n))) <= epsR m n k. -/
theorem epsR_uniform_lower {m n k : Nat} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkn : k < n) :
    R.inv (nthRoot m (ofNat (n * n))) ≤ epsR m n k := by
  have hd_le : denomNat n k ≤ n * n := by
    unfold denomNat
    have h1 : ∀ a d : Nat, 4 * a * (a + d) ≤ (a + (a + d)) * (a + (a + d)) := by
      intro a d
      have heq : (a + (a + d)) * (a + (a + d)) = 4 * a * (a + d) + d * d := by
        have h2a : a + (a + d) = 2 * a + d := by omega
        rw [h2a, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have p1 : 2 * a * (2 * a) = 4 * a * a := by grind
        have p2 : 2 * a * d + d * (2 * a) = 4 * a * d := by grind
        omega
      omega
    have hsq : 4 * k * (n - k) ≤ (k + (n - k)) * (k + (n - k)) := by
      by_cases hle : k ≤ n - k
      · have hres := h1 k ((n - k) - k)
        have heq : k + ((n - k) - k) = n - k := by omega
        rwa [heq] at hres
      · have hres := h1 (n - k) (k - (n - k))
        have heq : (n - k) + (k - (n - k)) = k := by omega
        rw [heq] at hres
        have hcomm1 : 4 * (n - k) * k = 4 * k * (n - k) := by rw [Nat.mul_assoc, Nat.mul_comm (n - k) k, ← Nat.mul_assoc]
        have hcomm2 : (n - k) + k = k + (n - k) := Nat.add_comm _ _
        rwa [hcomm1, hcomm2] at hres
    have hsum : k + (n - k) = n := by omega
    rwa [hsum] at hsq
  have hnn_pos : (0 : R) < ofNat (n * n) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hd_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos hk1 hkn)
  have hrnn_pos := nthRoot_pos hm hnn_pos
  have hrd_pos := nthRoot_pos hm hd_pos
  have hr_le : nthRoot m (ofNat (denomNat n k)) ≤ nthRoot m (ofNat (n * n)) :=
    nthRoot_le_nthRoot hm (le_of_lt hd_pos) (ofRat_le_iff.mpr (by exact_mod_cast hd_le))
  have hmul := mul_le_mul_of_nonneg_right hr_le (mul_nonneg (le_of_lt (inv_pos hrnn_pos)) (le_of_lt (inv_pos hrd_pos)))
  have p1 : nthRoot m (ofNat (denomNat n k)) * (R.inv (nthRoot m (ofNat (n * n))) * R.inv (nthRoot m (ofNat (denomNat n k)))) =
      R.inv (nthRoot m (ofNat (n * n))) := by
    rw [R.mul_comm (R.inv (nthRoot m (ofNat (n * n)))), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hrd_pos), R.one_mul]
  have p2 : nthRoot m (ofNat (n * n)) * (R.inv (nthRoot m (ofNat (n * n))) * R.inv (nthRoot m (ofNat (denomNat n k)))) =
      epsR m n k := by
    unfold epsR; rw [← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hrnn_pos), R.one_mul]
  rwa [p1, p2] at hmul

/-- For any positive tolerance η > 0, there exists N such that for all n >= N and 1 <= k < n, epsR m n k <= η. -/
theorem exists_epsR_small (m : Nat) (hm : 1 ≤ m) {η : R} (hη : 0 < η) :
    ∃ N : Nat, 2 ≤ N ∧ ∀ n k : Nat, N ≤ n → 1 ≤ k → k < n → epsR m n k ≤ η := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (rpow (R.inv η) m + 1)
  refine ⟨max 2 N0, Nat.le_max_left _ _, fun n k hn hk1 hkn => ?_⟩
  apply le_trans (epsR_uniform_upper hm hk1 hkn)
  have hN0_le : ofNat N0 ≤ ofNat n := ofRat_le_iff.mpr (by exact_mod_cast Nat.le_trans (Nat.le_max_right 2 N0) hn)
  have hpow_le : rpow (R.inv η) m ≤ ofNat n := by
    have hlt1 : rpow (R.inv η) m < rpow (R.inv η) m + 1 := by
      have := add_lt_add_left zero_lt_one (rpow (R.inv η) m); rwa [R.add_zero] at this
    exact le_of_lt (lt_of_lt_of_le (lt_trans hlt1 hN0) hN0_le)
  have hroot_ge : R.inv η ≤ nthRoot m (ofNat n) := by
    have hrn_pos := nthRoot_pos hm (ofNat_pos (by omega : 0 < n))
    rw [← not_lt]; intro hlt
    have hpow_lt := rpow_lt_rpow (le_of_lt hrn_pos) hlt hm
    rw [nthRoot_pow hm (le_of_lt (ofNat_pos (by omega : 0 < n)))] at hpow_lt
    exact lt_irrefl _ (lt_of_lt_of_le hpow_lt hpow_le)
  have hrn_pos := nthRoot_pos hm (ofNat_pos (by omega : 0 < n))
  have hmul := mul_le_mul_of_nonneg_right hroot_ge (mul_nonneg (le_of_lt hη) (le_of_lt (inv_pos hrn_pos)))
  have p1 : R.inv η * (η * R.inv (nthRoot m (ofNat n))) = R.inv (nthRoot m (ofNat n)) := by
    rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hη), R.one_mul]
  have p2 : nthRoot m (ofNat n) * (η * R.inv (nthRoot m (ofNat n))) = η := by
    rw [R.mul_comm η, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hrn_pos), R.one_mul]
  rwa [p1, p2] at hmul

/-- Main lower bound theorem for P_mn_abs m n z! -/
theorem lower_bound_P_mn_abs {m : Nat} {z : Nat → C} {ζ w : C} {μ Δ : R}
    (hm : 3 ≤ m) (hζ_ne : ζ ≠ 0) (hζm : cpow ζ m = z (m - 1))
    (hw_ne : w ≠ 0) (hw_mul : w * cpow ζ (m - 1) = z (m - 2))
    (hμ_ge : ∀ j, j < m → (w * cpow (omega m) j).re ≤ μ)
    (hΔ_eq : Δ = (cabs w - μ) / ofNat m) (hΔ_pos : 0 < Δ) :
    ∃ (K1 N0 D_lo : Nat) (c_lo : R),
      2 * m + 1 ≤ K1 ∧ 0 < c_lo ∧
      ∀ n : Nat, N0 ≤ n → K1 + m < n →
        c_lo * R.inv (rpow (ofNat n) D_lo) *
          R.inv (scaleR m n (cabs ζ) (n - m)) *
          rprod (fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) K1 (n - m + 1 - K1) ≤
        P_mn_abs m n z := by
  have hm_pos : (0 : R) < ofNat m := ofNat_pos (by omega)
  have h4_pos : (0 : R) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
  have hw_pos : 0 < cabs w := cabs_pos hw_ne
  let γ : R := cabs w / ofNat m - Δ / ofNat 4
  -- Prove 0 < γ! Since -|w| <= Re(w * 1) <= μ, Δ = (|w| - μ)/m <= 2|w|/m, so γ >= |w|/(2m) > 0!
  have hγ_pos : 0 < γ := by
    have hμ_ge_neg : -cabs w ≤ μ := by
      have h0 := hμ_ge 0 (by omega)
      rw [cpow, C.mul_one] at h0
      have hre : -cabs w ≤ w.re := by
        have := rabs_re_le_cabs w; rw [rabs_le_iff] at this; exact this.1
      exact le_trans hre h0
    have hdiff_le : cabs w - μ ≤ ofNat 2 * cabs w := by
      rw [R.sub_eq_add_neg, ofNat_two_eq, R.add_mul, R.one_mul]
      have hneg := neg_le_neg hμ_ge_neg; rw [R.neg_neg] at hneg
      exact add_le_add_left hneg (cabs w)
    have hΔ_le : Δ ≤ ofNat 2 * cabs w / ofNat m := by
      rw [hΔ_eq]
      exact mul_le_mul_of_nonneg_right hdiff_le (le_of_lt (inv_pos hm_pos))
    have hΔ4_le : Δ / ofNat 4 ≤ cabs w / ofNat m / ofNat 2 := by
      have h1 := mul_le_mul_of_nonneg_right hΔ_le (le_of_lt (inv_pos h4_pos))
      have h4eq : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
      have heq : ofNat 2 * cabs w / ofNat m * R.inv (ofNat 4) = cabs w / ofNat m / ofNat 2 := by
        change ofNat 2 * cabs w * R.inv (ofNat m) * R.inv (ofNat 4) = cabs w * R.inv (ofNat m) * R.inv (ofNat 2)
        rw [h4eq, inv_mul_eq h2ne h2ne]
        calc ofNat 2 * cabs w * R.inv (ofNat m) * (R.inv (ofNat 2) * R.inv (ofNat 2))
            = (ofNat 2 * R.inv (ofNat 2)) * (cabs w * R.inv (ofNat m) * R.inv (ofNat 2)) := by
              rw [R.mul_assoc (ofNat 2) (cabs w), R.mul_assoc (ofNat 2), R.mul_comm (cabs w * R.inv (ofNat m)),
                  ← R.mul_assoc (ofNat 2), ← R.mul_assoc (ofNat 2) (R.inv (ofNat 2)),
                  R.mul_assoc (ofNat 2 * R.inv (ofNat 2)), R.mul_comm (R.inv (ofNat 2)) (cabs w * R.inv (ofNat m))]
          _ = cabs w * R.inv (ofNat m) * R.inv (ofNat 2) := by rw [R.mul_inv_cancel h2ne, R.one_mul]
      rwa [heq] at h1
    have hhalf_pos : 0 < cabs w / ofNat m / ofNat 2 := div_pos (div_pos hw_pos hm_pos) (ofNat_pos (by decide : 0 < 2))
    have hsub : cabs w / ofNat m / ofNat 2 ≤ γ := by
      change cabs w / ofNat m / ofNat 2 ≤ cabs w / ofNat m - Δ / ofNat 4
      have h2 := add_le_add_left (neg_le_neg hΔ4_le) (cabs w / ofNat m)
      have hhh := half_add_half (cabs w / ofNat m)
      have heq : cabs w / ofNat m + -(cabs w / ofNat m / ofNat 2) = cabs w / ofNat m / ofNat 2 := by
        calc cabs w / ofNat m + -(cabs w / ofNat m / ofNat 2)
            = (cabs w / ofNat m / ofNat 2 + cabs w / ofNat m / ofNat 2) + -(cabs w / ofNat m / ofNat 2) := by rw [hhh]
          _ = cabs w / ofNat m / ofNat 2 + (cabs w / ofNat m / ofNat 2 + -(cabs w / ofNat m / ofNat 2)) := R.add_assoc _ _ _
          _ = cabs w / ofNat m / ofNat 2 := by rw [R.add_neg_cancel, R.add_zero]
      rwa [heq] at h2
    exact lt_of_lt_of_le hhalf_pos hsub
  -- Choose K1 large enough that:
  -- 1. K1 >= (m - 1) * (m - 2) + 4 * m + 1
  -- 2. For all k >= K1:
  --    (a) m * γ * (m / (k - m)) <= Δ / 4
  --    (b) |w| * (2*m / (k - m)) <= Δ / 4
  let M_K := (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * (ofNat 4 / Δ) + ofNat (2 * m + 1)
  obtain ⟨K_extra, hK_extra⟩ := exists_nat_gt M_K
  let K1 := max ((m - 1) * (m - 2) + 4 * m + 1) (K_extra + m)
  have hK1_ge1 : 2 * m + 1 ≤ K1 := by omega
  have hK1_ge4m : 4 * m + 1 ≤ K1 := by omega
  have hK1_ge_frob : (m - 1) * (m - 2) + m ≤ K1 := by omega
  -- Choose N0 large enough that for all n >= N0 and 1 <= k < n:
  -- (a) 2 * γ * epsR m n k <= 1
  -- (b) (m * 2^m) * (2 * γ)^2 * epsR m n k <= Δ / 4
  let M_eps := ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) + 1
  have hMeps_pos : 0 < M_eps := lt_of_lt_of_le zero_lt_one (by
    have h1 : 0 ≤ ofNat 2 * γ := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (le_of_lt hγ_pos)
    have h2 : 0 ≤ ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) h1) h1) (le_of_lt (div_pos h4_pos hΔ_pos))
    have h3 : 0 ≤ ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) := by
      have := R.add_le_add h1 h2; rwa [R.add_zero] at this
    have := add_le_add_left h3 1; rw [R.add_zero] at this; rwa [R.add_comm] at this)
  obtain ⟨N1, hN1_ge2, hN1⟩ := exists_epsR_small m (by omega) (inv_pos hMeps_pos)
  let N0 := max N1 (K1 + m + 2)
  -- Base constant c0 from Frobenius bound on [K1 - m, K1 - 1]:
  let c0 := rmin 1 (rmin (cabs (z (m - 1))) (cabs (z (m - 2))))
  have hzm_ne : z (m - 1) ≠ 0 := fun hc => by
    rw [hc] at hζm
    have h1 := cabs_cpow ζ m; rw [hζm, cabs_zero] at h1
    exact lt_irrefl 0 (h1 ▸ rpow_pos (cabs_pos hζ_ne) m)
  have hzm1_ne : z (m - 2) ≠ 0 := fun hc => by
    rw [hc] at hw_mul
    have h1 := cabs_mul w (cpow ζ (m - 1)); rw [hw_mul, cabs_zero, cabs_cpow] at h1
    exact lt_irrefl 0 (h1 ▸ mul_pos hw_pos (rpow_pos (cabs_pos hζ_ne) (m - 1)))
  have hc0_pos : 0 < c0 := lt_rmin zero_lt_one (lt_rmin (cabs_pos hzm_ne) (cabs_pos hzm1_ne))
  let r_inv_min := rmin 1 (R.inv (cabs ζ))
  have hrinv_pos : 0 < r_inv_min := lt_rmin zero_lt_one (inv_pos (cabs_pos hζ_ne))
  have h1γ_pos : 0 < 1 + γ := lt_trans zero_lt_one (by have := add_lt_add_left hγ_pos 1; rwa [R.add_zero] at this)
  let c_init : R := rpow (r_inv_min * c0) K1 * R.inv (rpow (1 + γ) m)
  have hcinit_pos : 0 < c_init := mul_pos (rpow_pos (mul_pos hrinv_pos hc0_pos) K1) (inv_pos (rpow_pos h1γ_pos m))
  -- Final constant: c_lo = |z(m-1)| * c_init, D_lo = 2 * K1 + 2 * m!
  refine ⟨K1, N0, 2 * K1 + 2 * m, cabs (z (m - 1)) * c_init, hK1_ge1, mul_pos (cabs_pos hzm_ne) hcinit_pos, ?_⟩
  intro n hn hK1n
  have hn_N1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  let ρ : Nat → R := fun k => (ofNat (k - 2 * m) / ofNat k) * (1 + γ * epsR m n k)
  -- Helper: epsR m n k <= 1 / M_eps for all 1 <= k < n
  have heps_small : ∀ k : Nat, 1 ≤ k → k < n → epsR m n k ≤ R.inv M_eps :=
    fun k hk1 hkn => hN1 n k hn_N1 hk1 hkn
  have heps_le1 : ∀ k : Nat, 1 ≤ k → k < n → epsR m n k ≤ 1 := fun k hk1 hkn => by
    have h1 := heps_small k hk1 hkn
    have hMeps_ge1 : (1 : R) ≤ M_eps := by
      have h1' : 0 ≤ ofNat 2 * γ := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (le_of_lt hγ_pos)
      have h2' : 0 ≤ ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) h1') h1') (le_of_lt (div_pos h4_pos hΔ_pos))
      have h3' : 0 ≤ ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) := by
        have := R.add_le_add h1' h2'; rwa [R.add_zero] at this
      have := add_le_add_left h3' 1; rw [R.add_zero] at this; rwa [R.add_comm] at this
    have hinv_le1 : R.inv M_eps ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hMeps_ge1 (le_of_lt (inv_pos hMeps_pos))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hMeps_pos)] at this
    exact le_trans h1 hinv_le1
  -- Helper: 0 < ρ j for all K1 - m <= j < n
  have hρ_pos : ∀ j : Nat, K1 - m ≤ j → j < n → 0 < ρ j := fun j hj1 hjn => by
    apply mul_pos (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
    have heps_pos : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) hjn)))
    have := add_lt_add_left (mul_pos hγ_pos heps_pos) 1; rw [R.add_zero] at this
    exact lt_trans zero_lt_one this
  -- Induction invariant: for all k with K1 - m <= k < n,
  -- c_init * R.inv (rpow (ofNat n) (2 * K1)) * rprod ρ (K1 - m) (k + 1 - (K1 - m)) <= cAbs m n z (cabs ζ) k!
  have hind : ∀ k : Nat, K1 - m ≤ k → k < n →
      c_init * R.inv (rpow (ofNat n) (2 * K1)) * rprod ρ (K1 - m) (k + 1 - (K1 - m)) ≤ cAbs m n z (cabs ζ) k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk_lo hkn
      by_cases hk_base : k < K1
      · -- Base case: K1 - m <= k < K1, so len = k + 1 - (K1 - m) <= m, and rprod ρ <= (1 + γ)^m!
        have hlen_le : k + 1 - (K1 - m) ≤ m := by omega
        have hrprod_le : rprod ρ (K1 - m) (k + 1 - (K1 - m)) ≤ rpow (1 + γ) m := by
          have h1 : rprod ρ (K1 - m) (k + 1 - (K1 - m)) ≤ rprod (fun _ => 1 + γ) (K1 - m) (k + 1 - (K1 - m)) := by
            apply rprod_le_rprod _ _ (fun j hj1 hj2 => le_of_lt (hρ_pos j hj1 (by omega)))
            intro j hj1 hj2
            have hrat_le1 : ofNat (j - 2 * m) / ofNat j ≤ 1 := by
              change ofNat (j - 2 * m) * R.inv (ofNat j) ≤ 1
              have hj_pos : (0 : R) < ofNat j := ofNat_pos (by omega)
              have hle_R : ofNat (j - 2 * m) ≤ ofNat j := ofRat_le_iff.mpr (by exact_mod_cast (by omega : j - 2 * m ≤ j))
              have hle := mul_le_mul_of_nonneg_right hle_R (le_of_lt (inv_pos hj_pos))
              rwa [R.mul_inv_cancel (ne_zero_of_pos hj_pos)] at hle
            have h1γ_le : 1 + γ * epsR m n j ≤ 1 + γ := by
              have hge := mul_le_mul_of_nonneg_left (heps_le1 j (by omega) (by omega)) (le_of_lt hγ_pos)
              rw [R.mul_one] at hge; exact add_le_add_left hge 1
            have hnn1 : 0 ≤ 1 + γ * epsR m n j := le_of_lt (lt_trans zero_lt_one (by
              have heps_p : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
              have := add_lt_add_left (mul_pos hγ_pos heps_p) 1; rwa [R.add_zero] at this))
            exact le_trans (mul_le_mul_of_nonneg_right hrat_le1 hnn1) (by rwa [R.one_mul])
          rw [rprod_const] at h1
          have h1γ_ge1 : (1 : R) ≤ 1 + γ := by have := add_le_add_left (le_of_lt hγ_pos) 1; rwa [R.add_zero] at this
          have hpow_mono : ∀ a b : Nat, a ≤ b → rpow (1 + γ) a ≤ rpow (1 + γ) b := by
            intro a b hab; induction hab with
            | refl => exact R.le_refl _
            | @step b hab ih' =>
              rw [rpow_succ]; have := mul_le_mul_of_nonneg_left h1γ_ge1 (rpow_nonneg (le_of_lt h1γ_pos) b)
              rw [R.mul_one] at this; exact le_trans ih' this
          exact le_trans h1 (hpow_mono _ m hlen_le)
        -- Multiply by c_init * n^{-2K1} => cancels (1 + γ)^m!
        have hstep0 : c_init * R.inv (rpow (ofNat n) (2 * K1)) * rprod ρ (K1 - m) (k + 1 - (K1 - m)) ≤
            rpow (r_inv_min * c0) K1 * R.inv (rpow (ofNat n) (2 * K1)) := by
          have hmul := mul_le_mul_of_nonneg_left hrprod_le
            (mul_nonneg (le_of_lt hcinit_pos) (le_of_lt (inv_pos (rpow_pos (ofNat_pos (by omega : 0 < n)) (2 * K1)))))
          have hcancel : c_init * R.inv (rpow (ofNat n) (2 * K1)) * rpow (1 + γ) m =
              rpow (r_inv_min * c0) K1 * R.inv (rpow (ofNat n) (2 * K1)) := by
            change rpow (r_inv_min * c0) K1 * R.inv (rpow (1 + γ) m) * R.inv (rpow (ofNat n) (2 * K1)) * rpow (1 + γ) m = _
            rw [R.mul_assoc (rpow (r_inv_min * c0) K1), R.mul_assoc (rpow (r_inv_min * c0) K1),
                R.mul_comm (R.inv (rpow (1 + γ) m)), R.mul_assoc (R.inv (rpow (ofNat n) (2 * K1))),
                R.inv_mul_cancel (ne_zero_of_pos (rpow_pos h1γ_pos m)), R.mul_one]
          rwa [hcancel] at hmul
        -- Now prove rpow (r_inv_min * c0) K1 * n^{-2K1} <= cAbs k via frobenius_dpAbs_pos!
        have hfrob := frobenius_dpAbs_pos hm hzm_ne hzm1_ne k (by omega) hkn
        have hscale_ge : rpow r_inv_min K1 ≤ scaleR m n (cabs ζ) k := by
          unfold scaleR
          have hprod_ge1 : (1 : R) ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 k := by
            have h1 := rprod_le_rprod 1 k (fun _ _ _ => le_of_lt zero_lt_one) (fun j hj1 hj2 => by
              have hd_ge1 : (1 : R) ≤ ofNat (denomNat n j) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos hj1 (by omega))
              have hrt1 : nthRoot m 1 = 1 := by
                have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
                  induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
                apply nthRoot_unique (m := m) (by omega) (nthRoot_nonneg (by omega) (le_of_lt zero_lt_one)) (le_of_lt zero_lt_one)
                rw [nthRoot_pow (by omega) (le_of_lt zero_lt_one), h1p m]
              rw [← hrt1]
              exact nthRoot_le_nthRoot (by omega) (le_of_lt zero_lt_one) hd_ge1)
            have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
              induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
            rwa [rprod_const, h1p k] at h1
          have hrinv_le : rpow r_inv_min K1 ≤ rpow (R.inv (cabs ζ)) k := by
            have h1 : rpow r_inv_min K1 ≤ rpow r_inv_min k := by
              have hmono : ∀ a b : Nat, a ≤ b → rpow r_inv_min b ≤ rpow r_inv_min a := by
                intro a b hab; induction hab with
                | refl => exact R.le_refl _
                | @step b hab ih' =>
                  rw [rpow_succ]; have := mul_le_mul_of_nonneg_left (rmin_le_left 1 (R.inv (cabs ζ))) (rpow_nonneg (le_of_lt hrinv_pos) b)
                  rw [R.mul_one] at this; exact le_trans this ih'
              exact hmono k K1 (by omega)
            exact le_trans h1 (rpow_le_rpow (le_of_lt hrinv_pos) (rmin_le_right 1 (R.inv (cabs ζ))) k)
          have hmul := mul_le_mul_of_nonneg_left hprod_ge1 (rpow_nonneg (le_of_lt hrinv_pos) K1)
          rw [R.mul_one] at hmul
          exact le_trans hmul (mul_le_mul_of_nonneg_right hrinv_le (le_trans (le_of_lt zero_lt_one) hprod_ge1))
        have hdp_ge : rpow c0 K1 * R.inv (rpow (ofNat n) (2 * K1)) ≤ dpAbs m n z k := by
          have hnn_pos : (0 : R) < ofNat (n * n) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
          have hbase_le1 : c0 * R.inv (ofNat (n * n)) ≤ 1 := by
            have hnn_ge1 : (1 : R) ≤ ofNat (n * n) := ofRat_le_iff.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n))
            have hinv_le1 : R.inv (ofNat (n * n)) ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hnn_ge1 (le_of_lt (inv_pos hnn_pos))
              rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hnn_pos)] at this
            exact le_trans (mul_le_mul_of_nonneg_right (rmin_le_left _ _) (le_of_lt (inv_pos hnn_pos))) (by rwa [R.one_mul])
          have hmono : rpow (c0 * R.inv (ofNat (n * n))) K1 ≤ rpow (c0 * R.inv (ofNat (n * n))) k := by
            have aux : ∀ a b : Nat, a ≤ b → rpow (c0 * R.inv (ofNat (n * n))) b ≤ rpow (c0 * R.inv (ofNat (n * n))) a := by
              intro a b hab; induction hab with
              | refl => exact R.le_refl _
              | @step b hab ih' =>
                rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hbase_le1 (rpow_nonneg (mul_nonneg (le_of_lt hc0_pos) (le_of_lt (inv_pos hnn_pos))) b)
                rw [R.mul_one] at this; exact le_trans this ih'
            exact aux k K1 (by omega)
          have hpow_eq : rpow (c0 * R.inv (ofNat (n * n))) K1 = rpow c0 K1 * R.inv (rpow (ofNat n) (2 * K1)) := by
            rw [rpow_mul_base]; congr 1
            have hinv_p : ∀ (x : R) (p : Nat), 0 < x → rpow (R.inv x) p = R.inv (rpow x p) := by
              intro x p hx; induction p with
              | zero =>
                rw [rpow_zero, rpow_zero]
                calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
                  _ = R.inv 1 := R.one_mul _
              | succ p ihp =>
                rw [rpow_succ, ihp, rpow_succ, inv_mul_eq (ne_zero_of_pos (rpow_pos hx p)) (ne_zero_of_pos hx), R.mul_comm]
            rw [hinv_p _ K1 hnn_pos]; congr 1; rw [ofNat_mul]
            have aux2 : ∀ p : Nat, rpow (ofNat n * ofNat n) p = rpow (ofNat n) (2 * p) := by
              intro p; induction p with
              | zero => rfl
              | succ p ihp =>
                have h2p : 2 * (p + 1) = 2 * p + 2 := by omega
                rw [rpow_succ, ihp, h2p, rpow_add, rpow, rpow, rpow_zero, R.one_mul]
            exact aux2 K1
          rw [← hpow_eq]; exact le_trans hmono hfrob
        unfold cAbs
        have hprod := le_trans (mul_le_mul_of_nonneg_right hscale_ge (mul_nonneg (rpow_nonneg (le_of_lt hc0_pos) K1) (le_of_lt (inv_pos (rpow_pos (ofNat_pos (by omega : 0 < n)) (2 * K1))))))
          (mul_le_mul_of_nonneg_left hdp_ge (le_trans (rpow_nonneg (le_of_lt hrinv_pos) K1) hscale_ge))
        conv at hstep0 => rhs; rw [rpow_mul_base, R.mul_assoc]
        exact le_trans hstep0 hprod
      · -- Inductive step: K1 <= k < n!
        have hk_ge : K1 ≤ k := Nat.not_lt.mp hk_base
        have hih_m := ih (k - m) (by omega) (by omega) (by omega)
        have hih_m1 := ih (k - (m - 1)) (by omega) (by omega) (by omega)
        have hrec := cAbs_recurrence_ge hm hζ_ne hζm hw_mul (by omega) hkn
        -- Let B = c_init * n^{-2K1} * rprod ρ (K1 - m) (k - m + 1 - (K1 - m)) >= 0
        let B := c_init * R.inv (rpow (ofNat n) (2 * K1)) * rprod ρ (K1 - m) (k - m + 1 - (K1 - m))
        have hB_nn : 0 ≤ B := mul_nonneg
          (mul_nonneg (le_of_lt hcinit_pos) (le_of_lt (inv_pos (rpow_pos (ofNat_pos (by omega : 0 < n)) (2 * K1)))))
          (le_of_lt (rprod_pos (fun j hj1 hj2 => hρ_pos j hj1 (by omega))))
        -- Split rprod ρ (K1 - m) (k + 1 - (K1 - m)) = rprod ρ (K1 - m) (k - m + 1 - (K1 - m)) * rprod ρ (k - m + 1) m
        have hsplit_k : rprod ρ (K1 - m) (k + 1 - (K1 - m)) =
            rprod ρ (K1 - m) (k - m + 1 - (K1 - m)) * rprod ρ (k - m + 1) m := by
          have heq1 : k + 1 - (K1 - m) = (k - m + 1 - (K1 - m)) + m := by omega
          have heq2 : (K1 - m) + (k - m + 1 - (K1 - m)) = k - m + 1 := by omega
          rw [heq1, rprod_split, heq2]
        have hsplit_m1 : rprod ρ (K1 - m) (k - (m - 1) + 1 - (K1 - m)) =
            rprod ρ (K1 - m) (k - m + 1 - (K1 - m)) * ρ (k - m + 1) := by
          have heq1 : k - (m - 1) + 1 - (K1 - m) = (k - m + 1 - (K1 - m)) + 1 := by omega
          have heq2 : (K1 - m) + (k - m + 1 - (K1 - m)) = k - m + 1 := by omega
          have hstep : ∀ (L : Nat), rprod ρ (K1 - m) (L + 1) = rprod ρ (K1 - m) L * ρ ((K1 - m) + L) := fun _ => rfl
          rw [heq1, hstep, heq2]
        -- Core inequality: rprod ρ (k - m + 1) m <= (k - m) / k + |w| * epsR k * ((k - m) / k) * ρ (k - m + 1)!
        have hcore : rprod ρ (k - m + 1) m ≤
            ofNat (k - m) / ofNat k + cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * ρ (k - m + 1) := by
          -- Step 1: split rprod ρ = rprod (j - 2m)/j * rprod (1 + γ * epsR j)
          rw [rprod_mul (fun j => ofNat (j - 2 * m) / ofNat j) (fun j => 1 + γ * epsR m n j)]
          have hk_pos : (0 : R) < ofNat k := ofNat_pos (by omega)
          have hkm_pos : (0 : R) < ofNat (k - m) := ofNat_pos (by omega)
          -- Step 2: rprod (j - 2m)/j <= (k - m) / k!
          have hrat_prod_le : rprod (fun j => ofNat (j - 2 * m) / ofNat j) (k - m + 1) m ≤ ofNat (k - m) / ofNat k := by
            have hm1 : m = (m - 1) + 1 := by omega
            have hlast : rprod (fun j => ofNat (j - 2 * m) / ofNat j) (k - m + 1) m =
                rprod (fun j => ofNat (j - 2 * m) / ofNat j) (k - m + 1) (m - 1) * (ofNat (k - 2 * m) / ofNat k) := by
              have h1 : ∀ (f : Nat → R) (a L : Nat), rprod f a (L + 1) = rprod f a L * f (a + L) := fun _ _ _ => rfl
              have h2 := h1 (fun j => ofNat (j - 2 * m) / ofNat j) (k - m + 1) (m - 1)
              rw [← hm1] at h2; rw [h2]; congr 1
              have : k - m + 1 + (m - 1) = k := by omega
              rw [this]
            rw [hlast]
            have hk_ge4m : 4 * m + 1 ≤ k := Nat.le_trans hK1_ge4m hk_ge
            have hpref_le1 : rprod (fun j => ofNat (j - 2 * m) / ofNat j) (k - m + 1) (m - 1) ≤ 1 := by
              have h1 := rprod_le_rprod (f := fun j => ofNat (j - 2 * m) / ofNat j) (g := fun _ => (1 : R)) (k - m + 1) (m - 1)
                (fun j hj1 _ => le_of_lt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
                (fun j hj1 _ => by
                  change ofNat (j - 2 * m) * R.inv (ofNat j) ≤ 1
                  have hj_p : (0 : R) < ofNat j := ofNat_pos (by omega)
                  have hle_R : ofNat (j - 2 * m) ≤ ofNat j := ofRat_le_iff.mpr (by exact_mod_cast (by omega : j - 2 * m ≤ j))
                  have := mul_le_mul_of_nonneg_right hle_R (le_of_lt (inv_pos hj_p))
                  rwa [R.mul_inv_cancel (ne_zero_of_pos hj_p)] at this)
              have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
                induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
              rwa [rprod_const, h1p] at h1
            have hlast_le : ofNat (k - 2 * m) / ofNat k ≤ ofNat (k - m) / ofNat k :=
              mul_le_mul_of_nonneg_right (ofRat_le_iff.mpr (by exact_mod_cast (by omega : k - 2 * m ≤ k - m))) (le_of_lt (inv_pos hk_pos))
            have hlast_nn : 0 ≤ ofNat (k - 2 * m) / ofNat k := le_of_lt (div_pos (ofNat_pos (by omega)) hk_pos)
            exact le_trans (mul_le_mul_of_nonneg_right hpref_le1 hlast_nn) (by rwa [R.one_mul])
          -- Step 3: rprod (1 + γ * epsR j) <= (1 + x)^m <= 1 + (|w| - Δ/4) * epsR k!
          let x : R := γ * epsR m n k * (ofNat k / ofNat (k - m))
          have hepsk_pos : 0 < epsR m n k := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) hkn)))
          have hx_pos : 0 < x := mul_pos (mul_pos hγ_pos hepsk_pos) (div_pos hk_pos hkm_pos)
          have hk_div_le2 : ofNat k / ofNat (k - m) ≤ ofNat 2 := by
            change ofNat k * R.inv (ofNat (k - m)) ≤ ofNat 2
            have h1 : ofNat k ≤ ofNat 2 * ofNat (k - m) := by
              rw [← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast (by omega : k ≤ 2 * (k - m)))
            have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hkm_pos))
            rwa [R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hkm_pos), R.mul_one] at h2
          have hx_le_2ge : x ≤ ofNat 2 * γ * epsR m n k := by
            have h1 := mul_le_mul_of_nonneg_left hk_div_le2 (le_of_lt (mul_pos hγ_pos hepsk_pos))
            have heq : γ * epsR m n k * ofNat 2 = ofNat 2 * γ * epsR m n k := by
              rw [R.mul_comm _ (ofNat 2), ← R.mul_assoc]
            rwa [heq] at h1
          have hx_le1 : x ≤ 1 := by
            have h1 : ofNat 2 * γ ≤ M_eps := by
              have hnn : 0 ≤ ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) + 1 := by
                have h2g : 0 ≤ ofNat 2 * γ := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (le_of_lt hγ_pos)
                have hq : 0 ≤ ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) h2g) h2g) (le_of_lt (div_pos h4_pos hΔ_pos))
                have := R.add_le_add hq (le_of_lt zero_lt_one); rwa [R.add_zero] at this
              show ofNat 2 * γ ≤ ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) + 1
              rw [R.add_assoc]; have := add_le_add_left hnn (ofNat 2 * γ); rwa [R.add_zero] at this
            have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hepsk_pos)
            have h3 := mul_le_mul_of_nonneg_left (heps_small k (by omega) hkn) (le_of_lt hMeps_pos)
            rw [R.mul_inv_cancel (ne_zero_of_pos hMeps_pos)] at h3
            exact le_trans hx_le_2ge (le_trans h2 h3)
          have h1x_prod : rprod (fun j => 1 + γ * epsR m n j) (k - m + 1) m ≤ rpow (1 + x) m := by
            rw [← rprod_const (1 + x) (k - m + 1) m]
            apply rprod_le_rprod _ _ (fun j hj1 hj2 => by
              have hej : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
              have := add_le_add_left (le_of_lt (mul_pos hγ_pos hej)) 1; rw [R.add_zero] at this
              exact le_trans (le_of_lt zero_lt_one) this)
            intro j hj1 hj2
            apply add_le_add_left _ 1
            have hj_eq : j = k - (k - j) := by omega
            have hsh := epsR_shift_upper (m := m) (n := n) (k := k) (j := k - j) (by omega) (by omega) hkn (by omega)
            rw [← hj_eq] at hsh
            have := mul_le_mul_of_nonneg_left hsh (le_of_lt hγ_pos)
            rwa [← R.mul_assoc] at this
          have hpow_ub := le_trans h1x_prod (rpow_one_add_le m (le_of_lt hx_pos) hx_le1)
          -- Bound each term of 1 + m*x + (m*2^m)*x^2 <= 1 + (|w| - Δ/4) * epsR k!
          -- First: k - m > (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * (ofNat 4 / Δ)
          have hkm_gt : (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * (ofNat 4 / Δ) < ofNat (k - m) := by
            have h1 : K_extra ≤ k - m := by omega
            have h2 : M_K < ofNat K_extra := hK_extra
            have h3 : (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * (ofNat 4 / Δ) < M_K := by
              show _ < _ + ofNat (2 * m + 1)
              have := add_lt_add_left (ofNat_pos (by omega : 0 < 2 * m + 1)) ((ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * (ofNat 4 / Δ))
              rwa [R.add_zero] at this
            exact lt_of_lt_of_le (lt_trans h3 h2) (ofRat_le_iff.mpr (by exact_mod_cast h1))
          have hkm_bound : (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) / ofNat (k - m) ≤ Δ / ofNat 4 := by
            have hmul := mul_le_mul_of_nonneg_right (le_of_lt hkm_gt)
              (mul_nonneg (le_of_lt (div_pos hΔ_pos h4_pos)) (le_of_lt (inv_pos hkm_pos)))
            have h4Δ : (ofNat 4 / Δ) * (Δ / ofNat 4) = 1 := by
              change (ofNat 4 * R.inv Δ) * (Δ * R.inv (ofNat 4)) = 1
              rw [R.mul_assoc, ← R.mul_assoc (R.inv Δ) Δ, R.inv_mul_cancel (ne_zero_of_pos hΔ_pos), R.one_mul,
                  R.mul_inv_cancel (ne_zero_of_pos h4_pos)]
            have p1 : (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * (ofNat 4 / Δ) * ((Δ / ofNat 4) * R.inv (ofNat (k - m))) =
                (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) / ofNat (k - m) := by
              change _ = (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)) * R.inv (ofNat (k - m))
              rw [← R.mul_assoc _ (Δ / ofNat 4), R.mul_assoc (ofNat m * γ * ofNat m + cabs w * ofNat (2 * m)), h4Δ, R.mul_one]
            have p2 : ofNat (k - m) * ((Δ / ofNat 4) * R.inv (ofNat (k - m))) = Δ / ofNat 4 := by
              rw [R.mul_comm (Δ / ofNat 4), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hkm_pos), R.one_mul]
            rwa [p1, p2] at hmul
          -- From hkm_bound, both m*γ*m / (k-m) <= Δ/4 and |w|*(2m) / (k-m) <= Δ/4!
          have hmgm_le : ofNat m * γ * ofNat m / ofNat (k - m) ≤ Δ / ofNat 4 := by
            have hnn : 0 ≤ cabs w * ofNat (2 * m) := mul_nonneg (cabs_nonneg w) (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
            have h1 : ofNat m * γ * ofNat m ≤ ofNat m * γ * ofNat m + cabs w * ofNat (2 * m) := by
              have := add_le_add_left hnn (ofNat m * γ * ofNat m); rwa [R.add_zero] at this
            exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hkm_pos))) hkm_bound
          have hw2m_le : cabs w * ofNat (2 * m) / ofNat (k - m) ≤ Δ / ofNat 4 := by
            have hnn : 0 ≤ ofNat m * γ * ofNat m := mul_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hγ_pos)) (le_of_lt hm_pos)
            have h1 : cabs w * ofNat (2 * m) ≤ ofNat m * γ * ofNat m + cabs w * ofNat (2 * m) := by
              have := add_le_add_left hnn (cabs w * ofNat (2 * m)); rw [R.add_zero] at this; rwa [R.add_comm] at this
            exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hkm_pos))) hkm_bound
          -- Bound m * x <= (|w| - Δ/2) * epsR k!
          have hmx_le : ofNat m * x ≤ (cabs w - Δ / ofNat 2) * epsR m n k := by
            -- ofNat k / ofNat (k - m) = 1 + ofNat m / ofNat (k - m)
            have hk_split : ofNat k / ofNat (k - m) = 1 + ofNat m / ofNat (k - m) := by
              have hadd : k = (k - m) + m := by omega
              change ofNat k * R.inv (ofNat (k - m)) = 1 + ofNat m * R.inv (ofNat (k - m))
              calc ofNat k * R.inv (ofNat (k - m))
                  = ofNat ((k - m) + m) * R.inv (ofNat (k - m)) := by rw [← hadd]
                _ = (ofNat (k - m) + ofNat m) * R.inv (ofNat (k - m)) := by rw [ofNat_add]
                _ = ofNat (k - m) * R.inv (ofNat (k - m)) + ofNat m * R.inv (ofNat (k - m)) := R.add_mul _ _ _
                _ = 1 + ofNat m * R.inv (ofNat (k - m)) := by rw [R.mul_inv_cancel (ne_zero_of_pos hkm_pos)]
            have hmx_eq : ofNat m * x = (ofNat m * γ + ofNat m * γ * ofNat m / ofNat (k - m)) * epsR m n k := by
              show ofNat m * (γ * epsR m n k * (ofNat k / ofNat (k - m))) = _
              rw [hk_split, R.mul_add, R.mul_one, R.mul_add]
              have q1 : ofNat m * (γ * epsR m n k) = ofNat m * γ * epsR m n k := (R.mul_assoc _ _ _).symm
              have q2 : ofNat m * (γ * epsR m n k * (ofNat m / ofNat (k - m))) = (ofNat m * γ * ofNat m / ofNat (k - m)) * epsR m n k := by
                change ofNat m * (γ * epsR m n k * (ofNat m * R.inv (ofNat (k - m)))) = ofNat m * γ * ofNat m * R.inv (ofNat (k - m)) * epsR m n k
                rw [← R.mul_assoc (ofNat m) (γ * epsR m n k), ← R.mul_assoc (ofNat m) γ (epsR m n k)]
                rw [R.mul_assoc (ofNat m * γ) (epsR m n k), R.mul_comm (epsR m n k) (ofNat m * R.inv (ofNat (k - m))),
                    ← R.mul_assoc (ofNat m * γ), ← R.mul_assoc (ofNat m * γ) (ofNat m)]
              rw [q1, q2, ← R.add_mul]
            rw [hmx_eq]
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hepsk_pos)
            -- ofNat m * γ = |w| - m * Δ / 4 <= |w| - 3 * Δ / 4 (since m >= 3)!
            have hmγ_eq : ofNat m * γ = cabs w - ofNat m * (Δ / ofNat 4) := by
              show ofNat m * (cabs w * R.inv (ofNat m) - Δ / ofNat 4) = _
              rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, R.mul_comm (cabs w) (R.inv (ofNat m)),
                  ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hm_pos), R.one_mul]; rfl
            have hm3_le : ofNat 3 * (Δ / ofNat 4) ≤ ofNat m * (Δ / ofNat 4) :=
              mul_le_mul_of_nonneg_right (ofRat_le_iff.mpr (by exact_mod_cast hm)) (le_of_lt (div_pos hΔ_pos h4_pos))
            have h1 : ofNat m * γ ≤ cabs w - ofNat 3 * (Δ / ofNat 4) := by
              rw [hmγ_eq, R.sub_eq_add_neg, R.sub_eq_add_neg]; exact add_le_add_left (neg_le_neg hm3_le) (cabs w)
            have h2 := R.add_le_add h1 hmgm_le
            have h3 : cabs w - ofNat 3 * (Δ / ofNat 4) + Δ / ofNat 4 = cabs w - Δ / ofNat 2 := by
              have h3eq : ofNat 3 = ofNat 2 + 1 := ofNat_succ 2
              have h2d4 : ofNat 2 * (Δ / ofNat 4) = Δ / ofNat 2 := by
                have h42 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
                have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
                change ofNat 2 * (Δ * R.inv (ofNat 4)) = Δ * R.inv (ofNat 2)
                rw [h42, inv_mul_eq h2ne h2ne, R.mul_comm Δ, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv_cancel h2ne, R.one_mul, R.mul_comm]
              rw [h3eq, R.add_mul, R.one_mul, h2d4, R.sub_eq_add_neg, R.neg_add, R.add_assoc, R.add_assoc, R.neg_add_cancel, R.add_zero]
              rfl
            rwa [h3] at h2
          -- Bound (m * 2^m) * x^2 <= (Δ / 4) * epsR k!
          have hquad_le : ofNat (m * 2 ^ m) * (x * x) ≤ (Δ / ofNat 4) * epsR m n k := by
            have hx2_le : x * x ≤ (ofNat 2 * γ) * (ofNat 2 * γ) * (epsR m n k * epsR m n k) := by
              have h1 := mul_le_mul_of_nonneg_right hx_le_2ge (le_of_lt hx_pos)
              have h2 := mul_le_mul_of_nonneg_left hx_le_2ge (le_of_lt (mul_pos (mul_pos (ofNat_pos (by decide : 0 < 2)) hγ_pos) hepsk_pos))
              have h3 := le_trans h1 h2
              have heq : ofNat 2 * γ * epsR m n k * (ofNat 2 * γ * epsR m n k) =
                  (ofNat 2 * γ) * (ofNat 2 * γ) * (epsR m n k * epsR m n k) := by
                rw [R.mul_assoc, ← R.mul_assoc (epsR m n k) (ofNat 2 * γ), R.mul_comm (epsR m n k) (ofNat 2 * γ),
                    R.mul_assoc (ofNat 2 * γ) (epsR m n k), ← R.mul_assoc]
              rwa [heq] at h3
            have hnn_m2 : (0 : R) ≤ ofNat (m * 2 ^ m) := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le (m * 2 ^ m))
            have h1 := mul_le_mul_of_nonneg_left hx2_le hnn_m2
            -- (m*2^m) * (2γ)^2 * (4/Δ) <= M_eps, so (m*2^m) * (2γ)^2 * epsR k <= Δ/4!
            have hM_ge : ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) ≤ M_eps := by
              show _ ≤ ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) + 1
              have hnn1 : 0 ≤ ofNat 2 * γ := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (le_of_lt hγ_pos)
              have hle1 : ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) ≤
                  ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) := by
                have := add_le_add_left hnn1 (ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ))
                rw [R.add_zero] at this; rwa [R.add_comm] at this
              have hle2 : ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) ≤
                  ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) + 1 := by
                have := add_le_add_left (le_of_lt zero_lt_one) (ofNat 2 * γ + ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ))
                rwa [R.add_zero] at this
              exact le_trans hle1 hle2
            have h2 : ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) * epsR m n k ≤ 1 := by
              have ha := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hepsk_pos)
              have hb := mul_le_mul_of_nonneg_left (heps_small k (by omega) hkn) (le_of_lt hMeps_pos)
              rw [R.mul_inv_cancel (ne_zero_of_pos hMeps_pos)] at hb
              exact le_trans ha hb
            have h3 : ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * epsR m n k ≤ Δ / ofNat 4 := by
              have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (div_pos hΔ_pos h4_pos))
              rw [R.one_mul] at hmul
              have h4Δ : (ofNat 4 / Δ) * (Δ / ofNat 4) = 1 := by
                change (ofNat 4 * R.inv Δ) * (Δ * R.inv (ofNat 4)) = 1
                rw [R.mul_assoc, ← R.mul_assoc (R.inv Δ) Δ, R.inv_mul_cancel (ne_zero_of_pos hΔ_pos), R.one_mul,
                    R.mul_inv_cancel (ne_zero_of_pos h4_pos)]
              have heq : ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ) * epsR m n k * (Δ / ofNat 4) =
                  ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * epsR m n k := by
                rw [R.mul_assoc (ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ)),
                    R.mul_comm (epsR m n k) (Δ / ofNat 4),
                    ← R.mul_assoc (ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * (ofNat 4 / Δ)),
                    R.mul_assoc (ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ)), h4Δ, R.mul_one]
              rwa [heq] at hmul
            have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hepsk_pos)
            have heq2 : ofNat (m * 2 ^ m) * ((ofNat 2 * γ) * (ofNat 2 * γ) * (epsR m n k * epsR m n k)) =
                ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ) * epsR m n k * epsR m n k := by
              rw [← R.mul_assoc (ofNat (m * 2 ^ m)), ← R.mul_assoc (ofNat (m * 2 ^ m)),
                  ← R.mul_assoc (ofNat (m * 2 ^ m) * (ofNat 2 * γ) * (ofNat 2 * γ))]
            rw [heq2] at h1
            exact le_trans h1 h4
          -- Combine hmx_le and hquad_le: 1 + m*x + (m*2^m)*x^2 <= 1 + (|w| - Δ/4) * epsR k!
          have hpow_fin : rprod (fun j => 1 + γ * epsR m n j) (k - m + 1) m ≤
              1 + (cabs w - Δ / ofNat 4) * epsR m n k := by
            have hsum := R.add_le_add hmx_le hquad_le
            rw [← R.add_mul] at hsum
            have hΔ_eq' : cabs w - Δ / ofNat 2 + Δ / ofNat 4 = cabs w - Δ / ofNat 4 := by
              have hhh : Δ / ofNat 4 + Δ / ofNat 4 = Δ / ofNat 2 := by
                have h42 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
                have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
                change Δ * R.inv (ofNat 4) + Δ * R.inv (ofNat 4) = Δ * R.inv (ofNat 2)
                rw [← R.mul_add, h42, inv_mul_eq h2ne h2ne, ← R.mul_add]
                have h1 : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
                  calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
                    _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
                    _ = 1 := R.mul_inv_cancel h2ne
                rw [h1, R.mul_one]
              rw [← hhh, R.sub_eq_add_neg, R.neg_add, R.add_assoc, R.add_assoc, R.neg_add_cancel, R.add_zero]; rfl
            rw [hΔ_eq'] at hsum
            have h1 := add_le_add_left hsum 1
            rw [← R.add_assoc 1 (ofNat m * x)] at h1
            exact le_trans hpow_ub h1
          -- Lower bound on ρ (k - m + 1): ρ (k - m + 1) >= (k - m - 2m) / (k - m) = 1 - 2m / (k - m)!
          have hρ_lo : 1 - ofNat (2 * m) / ofNat (k - m) ≤ ρ (k - m + 1) := by
            show 1 - ofNat (2 * m) / ofNat (k - m) ≤ (ofNat (k - m + 1 - 2 * m) / ofNat (k - m + 1)) * (1 + γ * epsR m n (k - m + 1))
            have h1_le : (1 : R) ≤ 1 + γ * epsR m n (k - m + 1) := by
              have he1 : 0 < epsR m n (k - m + 1) := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
              have := add_le_add_left (le_of_lt (mul_pos hγ_pos he1)) 1; rwa [R.add_zero] at this
            have hrat_ge : 1 - ofNat (2 * m) / ofNat (k - m) ≤ ofNat (k - m + 1 - 2 * m) / ofNat (k - m + 1) := by
              have hsub_eq : 1 - ofNat (2 * m) / ofNat (k - m) = ofNat (k - 3 * m) / ofNat (k - m) := by
                have hadd : (k - 3 * m) + 2 * m = k - m := by omega
                change 1 - ofNat (2 * m) * R.inv (ofNat (k - m)) = ofNat (k - 3 * m) * R.inv (ofNat (k - m))
                have h1 : (1 : R) = ofNat (k - m) * R.inv (ofNat (k - m)) := (R.mul_inv_cancel (ne_zero_of_pos hkm_pos)).symm
                rw [h1, ← hadd, ofNat_add, R.add_mul, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]
              rw [hsub_eq]
              -- Cross multiply: (k - 3m) * (k - m + 1) <= (k - m) * (k - 3m + 1)
              have hnat : (k - 3 * m) * (k - m + 1) ≤ (k - m) * (k - m + 1 - 2 * m) := by
                have heq : k - m + 1 - 2 * m = (k - 3 * m) + 1 := by omega
                rw [heq, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
                have hcomm : (k - 3 * m) * (k - m) = (k - m) * (k - 3 * m) := Nat.mul_comm _ _
                omega
              have hkm1_pos : (0 : R) < ofNat (k - m + 1) := ofNat_pos (by omega)
              have hR : ofNat (k - 3 * m) * ofNat (k - m + 1) ≤ ofNat (k - m) * ofNat (k - m + 1 - 2 * m) := by
                rw [← ofNat_mul, ← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast hnat)
              have hmul := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hkm_pos)) (le_of_lt (inv_pos hkm1_pos)))
              have p1 : ofNat (k - 3 * m) * ofNat (k - m + 1) * (R.inv (ofNat (k - m)) * R.inv (ofNat (k - m + 1))) =
                  ofNat (k - 3 * m) / ofNat (k - m) := by
                change _ = ofNat (k - 3 * m) * R.inv (ofNat (k - m))
                rw [R.mul_assoc (ofNat (k - 3 * m)), ← R.mul_assoc (ofNat (k - m + 1)),
                    R.mul_comm (ofNat (k - m + 1)) (R.inv (ofNat (k - m))), R.mul_assoc (R.inv (ofNat (k - m))),
                    R.mul_inv_cancel (ne_zero_of_pos hkm1_pos), R.mul_one]
              have p2 : ofNat (k - m) * ofNat (k - m + 1 - 2 * m) * (R.inv (ofNat (k - m)) * R.inv (ofNat (k - m + 1))) =
                  ofNat (k - m + 1 - 2 * m) / ofNat (k - m + 1) := by
                change _ = ofNat (k - m + 1 - 2 * m) * R.inv (ofNat (k - m + 1))
                rw [R.mul_comm (ofNat (k - m)), R.mul_assoc (ofNat (k - m + 1 - 2 * m)),
                    ← R.mul_assoc (ofNat (k - m)), R.mul_inv_cancel (ne_zero_of_pos hkm_pos), R.one_mul]
              rwa [p1, p2] at hmul
            have hnn_rat : 0 ≤ ofNat (k - m + 1 - 2 * m) / ofNat (k - m + 1) :=
              le_of_lt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
            have hmul := mul_le_mul_of_nonneg_left h1_le hnn_rat; rw [R.mul_one] at hmul
            exact le_trans hrat_ge hmul
          -- Now |w| * ρ(k-m+1) >= |w| - |w| * (2m) / (k-m) >= |w| - Δ/4!
          have hwρ_ge : cabs w - Δ / ofNat 4 ≤ cabs w * ρ (k - m + 1) := by
            have h1 := mul_le_mul_of_nonneg_left hρ_lo (cabs_nonneg w)
            rw [R.sub_eq_add_neg, R.mul_add, R.mul_one, R.mul_neg] at h1
            have h2 : cabs w * (ofNat (2 * m) / ofNat (k - m)) = cabs w * ofNat (2 * m) / ofNat (k - m) := by
              change cabs w * (ofNat (2 * m) * R.inv (ofNat (k - m))) = cabs w * ofNat (2 * m) * R.inv (ofNat (k - m))
              exact (R.mul_assoc _ _ _).symm
            rw [h2] at h1
            have h3 := add_le_add_left (neg_le_neg hw2m_le) (cabs w)
            exact le_trans h3 h1
          -- Put it all together!
          have h1 : rprod (fun j => ofNat (j - 2 * m) / ofNat j) (k - m + 1) m * rprod (fun j => 1 + γ * epsR m n j) (k - m + 1) m ≤
              (ofNat (k - m) / ofNat k) * (1 + (cabs w - Δ / ofNat 4) * epsR m n k) := by
            have hnn_f : 0 ≤ rprod (fun j => 1 + γ * epsR m n j) (k - m + 1) m := le_of_lt (rprod_pos (fun j hj1 hj2 => by
              have hej : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
              have := add_lt_add_left (mul_pos hγ_pos hej) 1; rw [R.add_zero] at this
              exact lt_trans zero_lt_one this))
            have hnn_rat : 0 ≤ ofNat (k - m) / ofNat k := le_of_lt (div_pos hkm_pos hk_pos)
            exact le_trans (mul_le_mul_of_nonneg_right hrat_prod_le hnn_f) (mul_le_mul_of_nonneg_left hpow_fin hnn_rat)
          have h2 : (ofNat (k - m) / ofNat k) * (1 + (cabs w - Δ / ofNat 4) * epsR m n k) ≤
              ofNat (k - m) / ofNat k + cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * ρ (k - m + 1) := by
            rw [R.mul_add, R.mul_one]
            apply add_le_add_left _ (ofNat (k - m) / ofNat k)
            have h3 := mul_le_mul_of_nonneg_right hwρ_ge (le_of_lt hepsk_pos)
            have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (div_pos hkm_pos hk_pos))
            have heq : ofNat (k - m) / ofNat k * (cabs w * ρ (k - m + 1) * epsR m n k) =
                cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * ρ (k - m + 1) := by
              rw [R.mul_assoc (cabs w) (ρ (k - m + 1)), R.mul_comm (ρ (k - m + 1)) (epsR m n k),
                  ← R.mul_assoc (cabs w) (epsR m n k), ← R.mul_assoc (ofNat (k - m) / ofNat k),
                  R.mul_comm (ofNat (k - m) / ofNat k) (cabs w * epsR m n k)]
            rwa [heq] at h4
          exact le_trans h1 h2
        -- Multiply hcore by B and compare with hrec!
        have hLHS_eq : c_init * R.inv (rpow (ofNat n) (2 * K1)) * rprod ρ (K1 - m) (k + 1 - (K1 - m)) = B * rprod ρ (k - m + 1) m := by
          rw [hsplit_k, ← R.mul_assoc]
        rw [hLHS_eq]
        have h1 := mul_le_mul_of_nonneg_left hcore hB_nn
        rw [R.mul_add] at h1
        have ht1 : B * (ofNat (k - m) / ofNat k) ≤ (ofNat (k - m) / ofNat k) * cAbs m n z (cabs ζ) (k - m) := by
          rw [R.mul_comm B]; exact mul_le_mul_of_nonneg_left hih_m (le_of_lt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
        have ht2 : B * (cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * ρ (k - m + 1)) ≤
            cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * cAbs m n z (cabs ζ) (k - (m - 1)) := by
          have heq : B * (cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * ρ (k - m + 1)) =
              cabs w * epsR m n k * (ofNat (k - m) / ofNat k) * (B * ρ (k - m + 1)) := by
            rw [← R.mul_assoc B, R.mul_comm B (cabs w * epsR m n k * (ofNat (k - m) / ofNat k)), R.mul_assoc]
          rw [heq]
          have hBρ : B * ρ (k - m + 1) ≤ cAbs m n z (cabs ζ) (k - (m - 1)) := by
            have hBeq : B * ρ (k - m + 1) = c_init * R.inv (rpow (ofNat n) (2 * K1)) * rprod ρ (K1 - m) (k - (m - 1) + 1 - (K1 - m)) := by
              rw [hsplit_m1]
              exact R.mul_assoc (c_init * R.inv (rpow (ofNat n) (2 * K1))) (rprod ρ (K1 - m) (k - m + 1 - (K1 - m))) (ρ (k - m + 1))
            rw [hBeq]; exact hih_m1
          exact mul_le_mul_of_nonneg_left hBρ
            (mul_nonneg (mul_nonneg (cabs_nonneg w) (le_of_lt (inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) hkn))))))
                        (le_of_lt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))))
        exact le_trans h1 (le_trans (R.add_le_add ht1 ht2) hrec)
  -- Finally, evaluate hind at k = n - m, use P_mn_abs >= |z(m-1)| * dpAbs (n - m), and apply telescoping_lower_bound!
  have hind_nm := hind (n - m) (by omega) (by omega)
  -- Split rprod ρ (K1 - m) (n - m + 1 - (K1 - m)) = rprod ρ (K1 - m) m * rprod ρ K1 (n - m + 1 - K1)
  have hsplit_nm : rprod ρ (K1 - m) (n - m + 1 - (K1 - m)) =
      rprod ρ (K1 - m) m * rprod ρ K1 (n - m + 1 - K1) := by
    have heq1 : n - m + 1 - (K1 - m) = m + (n - m + 1 - K1) := by omega
    have heq2 : (K1 - m) + m = K1 := by omega
    rw [heq1, rprod_split, heq2]
  -- Wait: rprod ρ (K1 - m) m could be < 1! Instead, split rprod ρ into rprod (j-2m)/j * rprod (1 + γ * epsR j) on [K1 - m, n - m],
  -- and note that on [K1 - m, K1 - 1], (1 + γ * epsR j) >= 1, while on [K1 - m, n - m], rprod (j-2m)/j >= n^{-2m}!
  rw [rprod_mul (fun j => ofNat (j - 2 * m) / ofNat j) (fun j => 1 + γ * epsR m n j)] at hind_nm
  have htele : R.inv (rpow (ofNat n) (2 * m)) ≤
      rprod (fun j => ofNat (j - 2 * m) / ofNat j) (K1 - m) (n - m + 1 - (K1 - m)) := by
    have h := telescoping_lower_bound (K := K1 - m) (N := n - m + 1) (s := 2 * m) (by omega) (by omega)
    have hle_n : ofNat (n - m + 1) ≤ ofNat n := ofRat_le_iff.mpr (by exact_mod_cast (by omega : n - m + 1 ≤ n))
    have hpow_le : rpow (ofNat (n - m + 1)) (2 * m) ≤ rpow (ofNat n) (2 * m) :=
      rpow_le_rpow (le_of_lt (ofNat_pos (by omega))) hle_n (2 * m)
    have hinv_le : R.inv (rpow (ofNat n) (2 * m)) ≤ R.inv (rpow (ofNat (n - m + 1)) (2 * m)) := by
      have hp1 : 0 < rpow (ofNat (n - m + 1)) (2 * m) := rpow_pos (ofNat_pos (by omega)) (2 * m)
      have hp2 : 0 < rpow (ofNat n) (2 * m) := rpow_pos (ofNat_pos (by omega)) (2 * m)
      have hmul := mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (le_of_lt (inv_pos hp1)) (le_of_lt (inv_pos hp2)))
      have p1 : rpow (ofNat (n - m + 1)) (2 * m) * (R.inv (rpow (ofNat (n - m + 1)) (2 * m)) * R.inv (rpow (ofNat n) (2 * m))) =
          R.inv (rpow (ofNat n) (2 * m)) := by
        rw [← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hp1), R.one_mul]
      have p2 : rpow (ofNat n) (2 * m) * (R.inv (rpow (ofNat (n - m + 1)) (2 * m)) * R.inv (rpow (ofNat n) (2 * m))) =
          R.inv (rpow (ofNat (n - m + 1)) (2 * m)) := by
        rw [R.mul_comm (R.inv (rpow (ofNat (n - m + 1)) (2 * m))), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hp2), R.one_mul]
      rwa [p1, p2] at hmul
    exact le_trans hinv_le h
  have h1γ_split : rprod (fun j => 1 + γ * epsR m n j) (K1 - m) (n - m + 1 - (K1 - m)) =
      rprod (fun j => 1 + γ * epsR m n j) (K1 - m) m * rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) := by
    have heq1 : n - m + 1 - (K1 - m) = m + (n - m + 1 - K1) := by omega
    have heq2 : (K1 - m) + m = K1 := by omega
    rw [heq1, rprod_split, heq2]
  have hpref_ge1 : (1 : R) ≤ rprod (fun j => 1 + γ * epsR m n j) (K1 - m) m := by
    have h1 := rprod_le_rprod (K1 - m) m (fun _ _ _ => le_of_lt zero_lt_one) (fun j hj1 hj2 => by
      have hej : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
      have := add_le_add_left (le_of_lt (mul_pos hγ_pos hej)) 1; rwa [R.add_zero] at this)
    have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
      induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
    rwa [rprod_const, h1p] at h1
  have h1γ_ge : rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) ≤
      rprod (fun j => 1 + γ * epsR m n j) (K1 - m) (n - m + 1 - (K1 - m)) := by
    rw [h1γ_split]
    have hnn : 0 ≤ rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) := le_of_lt (rprod_pos (fun j hj1 hj2 => by
      have hej : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
      have := add_lt_add_left (mul_pos hγ_pos hej) 1; rw [R.add_zero] at this
      exact lt_trans zero_lt_one this))
    have := mul_le_mul_of_nonneg_right hpref_ge1 hnn
    rwa [R.one_mul] at this
  -- Combine htele and h1γ_ge!
  have hn_pos : (0 : R) < ofNat n := ofNat_pos (by omega)
  have hprod_ge : R.inv (rpow (ofNat n) (2 * m)) * rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) ≤
      rprod (fun j => ofNat (j - 2 * m) / ofNat j) (K1 - m) (n - m + 1 - (K1 - m)) *
      rprod (fun j => 1 + γ * epsR m n j) (K1 - m) (n - m + 1 - (K1 - m)) := by
    have hnn1 : 0 ≤ rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) := le_of_lt (rprod_pos (fun j hj1 hj2 => by
      have hej : 0 < epsR m n j := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
      have := add_lt_add_left (mul_pos hγ_pos hej) 1; rw [R.add_zero] at this
      exact lt_trans zero_lt_one this))
    have hnn2 : 0 ≤ rprod (fun j => ofNat (j - 2 * m) / ofNat j) (K1 - m) (n - m + 1 - (K1 - m)) :=
      le_of_lt (rprod_pos (fun j hj1 hj2 => div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
    exact le_trans (mul_le_mul_of_nonneg_right htele hnn1) (mul_le_mul_of_nonneg_left h1γ_ge hnn2)
  have hcAbs_ge : c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) *
      rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) ≤ cAbs m n z (cabs ζ) (n - m) := by
    have h1 := mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg (le_of_lt hcinit_pos) (le_of_lt (inv_pos (rpow_pos hn_pos (2 * K1)))))
    have heq : c_init * R.inv (rpow (ofNat n) (2 * K1)) *
        (R.inv (rpow (ofNat n) (2 * m)) * rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1)) =
        c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) * rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) := by
      rw [← R.mul_assoc (c_init * R.inv (rpow (ofNat n) (2 * K1))), R.mul_assoc c_init,
          R.mul_comm (R.inv (rpow (ofNat n) (2 * K1))) (R.inv (rpow (ofNat n) (2 * m))),
          ← inv_mul_eq (ne_zero_of_pos (rpow_pos hn_pos (2 * K1))) (ne_zero_of_pos (rpow_pos hn_pos (2 * m))),
          ← rpow_add]
    rw [heq] at h1
    exact le_trans h1 hind_nm
  -- Now divide by scaleR (n - m) and multiply by |z(m-1)| to get P_mn_abs!
  have hsc_pos : 0 < scaleR m n (cabs ζ) (n - m) := by
    unfold scaleR
    exact mul_pos (rpow_pos (inv_pos (cabs_pos hζ_ne)) (n - m))
      (rprod_pos (fun j hj1 hj2 => nthRoot_pos (by omega) (ofNat_pos (denomNat_pos hj1 (by omega)))))
  have hdp_ge : c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) * R.inv (scaleR m n (cabs ζ) (n - m)) *
      rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) ≤ dpAbs m n z (n - m) := by
    have h1 := mul_le_mul_of_nonneg_left hcAbs_ge (le_of_lt (inv_pos hsc_pos))
    have hL : R.inv (scaleR m n (cabs ζ) (n - m)) *
        (c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) * rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1)) =
        c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) * R.inv (scaleR m n (cabs ζ) (n - m)) *
        rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1) := by
      rw [← R.mul_assoc, R.mul_comm (R.inv (scaleR m n (cabs ζ) (n - m)))]
    have hR : R.inv (scaleR m n (cabs ζ) (n - m)) * cAbs m n z (cabs ζ) (n - m) = dpAbs m n z (n - m) := by
      unfold cAbs; rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hsc_pos), R.one_mul]
    rwa [hL, hR] at h1
  -- P_mn_abs m n z >= |z(m-1)| * dpAbs m n z (n - m) (the i = m - 1 term in the sum defining dpAbs m n z n)!
  have hP_ge : cabs (z (m - 1)) * dpAbs m n z (n - m) ≤ P_mn_abs m n z := by
    unfold P_mn_abs
    have hn_eq : n = (n - 1) + 1 := by omega
    conv => rhs; rw [hn_eq]; unfold dpAbs
    rw [← hn_eq]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hrsum_step : ∀ f : Nat → R, rsum f m = rsum f (m - 1) + f (m - 1) := fun f => by
      conv => lhs; rw [hm_eq]; unfold rsum
    rw [hrsum_step]
    have hle_m : m - 1 + 1 ≤ n := by omega
    have hnn : 0 ≤ rsum (fun i => if i + 1 ≤ n then cabs (z i) * dpAbs m n z (n - (i + 1)) else 0) (m - 1) :=
      rsum_nonneg (fun i => by
        by_cases h : i + 1 ≤ n
        · simp only [h, ↓reduceIte]; exact mul_nonneg (cabs_nonneg _) (dpAbs_nonneg _ _ _ _)
        · simp only [h, ↓reduceIte]; exact R.le_refl 0) (m - 1)
    simp only [hle_m, ↓reduceIte]
    have hnm_eq : n - (m - 1 + 1) = n - m := by omega
    rw [hnm_eq]
    have := add_le_add_left hnn (cabs (z (m - 1)) * dpAbs m n z (n - m))
    rw [R.add_zero] at this; rwa [R.add_comm] at this
  have hfin := mul_le_mul_of_nonneg_left hdp_ge (cabs_nonneg (z (m - 1)))
  have hL_eq : cabs (z (m - 1)) *
      (c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) * R.inv (scaleR m n (cabs ζ) (n - m)) *
        rprod (fun j => 1 + γ * epsR m n j) K1 (n - m + 1 - K1)) =
      cabs (z (m - 1)) * c_init * R.inv (rpow (ofNat n) (2 * K1 + 2 * m)) * R.inv (scaleR m n (cabs ζ) (n - m)) *
      rprod (fun j => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n j) K1 (n - m + 1 - K1) := by
    rw [← R.mul_assoc (cabs (z (m - 1))), ← R.mul_assoc (cabs (z (m - 1))), ← R.mul_assoc (cabs (z (m - 1)))]
  rw [hL_eq] at hfin
  exact le_trans hfin hP_ge


/-! ## Section 5a: Complex Rescaling, Explicit DFT, Perturbation Cancellation, and Telescoping Upper Bound -/

/-- Complex rescaling factor: scaleC m n ζ k = ζ^{-k} * prod_{j=1}^k d(n, j)^{1/m}. -/
noncomputable def scaleC (m n : Nat) (ζ : C) (k : Nat) : C :=
  cpow (C.inv ζ) k * ofR (rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 k)

/-- Rescaled complex DP: cVal m n z ζ k = scaleC m n ζ k * dpVal m n z k. -/
noncomputable def cVal (m n : Nat) (z : Nat → C) (ζ : C) (k : Nat) : C :=
  scaleC m n ζ k * dpVal m n z k

theorem cabs_ofR_nonneg {r : R} (hr : 0 ≤ r) : cabs (ofR r) = r := by
  rw [cabs_ofR, rabs_of_nonneg hr]

theorem cabs_inv_eq {z : C} (hz : z ≠ 0) : cabs (C.inv z) = R.inv (cabs z) := by
  have h1 : cabs z * cabs (C.inv z) = 1 := by rw [← cabs_mul, C.mul_inv_cancel hz, cabs_one]
  have hne : cabs z ≠ 0 := ne_zero_of_pos (cabs_pos hz)
  calc cabs (C.inv z) = 1 * cabs (C.inv z) := (R.one_mul _).symm
    _ = (R.inv (cabs z) * cabs z) * cabs (C.inv z) := by rw [R.inv_mul_cancel hne]
    _ = R.inv (cabs z) * (cabs z * cabs (C.inv z)) := R.mul_assoc _ _ _
    _ = R.inv (cabs z) * 1 := by rw [h1]
    _ = R.inv (cabs z) := R.mul_one _

theorem cabs_scaleC {m n : Nat} {ζ : C} (hm : 1 ≤ m) (hζ : ζ ≠ 0) {k : Nat} (hkn : k < n) :
    cabs (scaleC m n ζ k) = scaleR m n (cabs ζ) k := by
  unfold scaleC scaleR
  rw [cabs_mul, cabs_cpow, cabs_inv_eq hζ]
  have hnn : 0 ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 k :=
    le_of_lt (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm (ofNat_pos (denomNat_pos hj1 (by omega)))))
  rw [cabs_ofR_nonneg hnn]

theorem c_neg_mul (a b : C) : (-a) * b = -(a * b) := by
  apply C.ext
  · show (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    rw [R.neg_mul, R.neg_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
  · show (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    rw [R.neg_mul, R.neg_mul, R.neg_add]

theorem c_neg_zero : -(0 : C) = 0 := by
  apply C.ext <;> exact R.neg_zero

theorem c_neg_add_cancel (a : C) : -a + a = 0 := by
  rw [C.add_comm, C.add_neg_cancel]

theorem ofR_add_eq (a b : R) : ofR (a + b) = ofR a + ofR b := by
  apply C.ext
  · rfl
  · show (0 : R) = 0 + 0; rw [R.add_zero]

theorem ofR_mul_eq (a b : R) : ofR (a * b) = ofR a * ofR b := by
  apply C.ext
  · show a * b = a * b - 0 * 0; rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · show (0 : R) = a * 0 + 0 * b; rw [R.mul_zero, R.zero_mul, R.add_zero]

/-- Geometric sum of m-th roots of unity:
    sum_{j=0}^{m-1} (omega m)^{j * d} = if d % m = 0 then ofNat m else 0. -/
theorem csum_omega_pow {m : Nat} (hm : 1 ≤ m) (d : Nat) :
    csum (fun j => cpow (omega m) (j * d)) m = if d % m = 0 then ofR (ofNat m) else 0 := by
  have hstep : ∀ (q : C) (N : Nat), (1 - q) * csum (fun j => cpow q j) N = 1 - cpow q N := by
    intro q N
    induction N with
    | zero =>
      unfold csum; rw [cpow, C.mul_zero, C.sub_eq_add_neg, C.add_neg_cancel]
    | succ N ih =>
      unfold csum; rw [C.mul_add, ih]
      have h1 : (1 - q) * cpow q N = cpow q N - cpow q (N + 1) := by
        rw [C.sub_eq_add_neg, C.add_mul, C.one_mul, c_neg_mul, cpow, C.mul_comm q]; rfl
      rw [h1, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
          C.add_assoc 1 (-(cpow q N)), ← C.add_assoc (-(cpow q N)) (cpow q N),
          c_neg_add_cancel, C.zero_add]
  have hpow_eq : ∀ j : Nat, cpow (omega m) (j * d) = cpow (cpow (omega m) d) j := by
    intro j; induction j with
    | zero => simp [cpow]
    | succ j ih =>
      have h1 : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, cpow_add, ih, cpow]
  have hcong : csum (fun j => cpow (omega m) (j * d)) m = csum (fun j => cpow (cpow (omega m) d) j) m := by
    have aux : ∀ (f g : Nat → C) (N : Nat), (∀ j, j < N → f j = g j) → csum f N = csum g N := by
      intro f g N hfg; induction N with
      | zero => rfl
      | succ N ih => unfold csum; rw [ih (fun j hj => hfg j (by omega)), hfg N (by omega)]
    exact aux _ _ m (fun j _ => hpow_eq j)
  rw [hcong]
  by_cases hdiv : d % m = 0
  · simp only [hdiv, ↓reduceIte]
    have hq1 : cpow (omega m) d = 1 := by
      have hd : d = m * (d / m) := by
        have := Nat.div_add_mod d m; rw [hdiv, Nat.add_zero] at this; exact this.symm
      rw [hd]
      have aux : ∀ k : Nat, cpow (omega m) (m * k) = 1 := fun k => by
        induction k with
        | zero => simp [cpow]
        | succ k ihk =>
          rw [Nat.mul_succ, cpow_add, ihk, C.one_mul, omega_pow_m hm]
      exact aux (d / m)
    have hsum1 : ∀ N : Nat, csum (fun j => cpow (1 : C) j) N = ofR (ofNat N) := fun N => by
      induction N with
      | zero => rfl
      | succ N ih =>
        unfold csum; rw [ih, ofNat_succ, ofR_add_eq]
        have h1p : ∀ p : Nat, cpow (1 : C) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [cpow, ihp, C.mul_one]
        rw [h1p N]; rfl
    rw [hq1, hsum1 m]
  · simp only [hdiv, ↓reduceIte]
    let q := cpow (omega m) d
    have hq_ne1 : q ≠ 1 := by
      have hd_eq : d = m * (d / m) + d % m := (Nat.div_add_mod d m).symm
      have hqm : cpow (omega m) (m * (d / m)) = 1 := by
        have aux : ∀ k : Nat, cpow (omega m) (m * k) = 1 := fun k => by
          induction k with
          | zero => simp [cpow]
          | succ k ihk => rw [Nat.mul_succ, cpow_add, ihk, C.one_mul, omega_pow_m hm]
        exact aux (d / m)
      have hq_red : q = cpow (omega m) (d % m) := by
        show cpow (omega m) d = _
        conv => lhs; rw [hd_eq]
        rw [cpow_add, hqm, C.one_mul]
      rw [hq_red]
      exact omega_pow_ne_one (by omega) (Nat.mod_lt d (by omega))
    have hqm1 : cpow q m = 1 := by
      have h1 : cpow q m = cpow (omega m) (m * d) := (hpow_eq m).symm
      rw [h1]
      have aux : ∀ k : Nat, cpow (omega m) (m * k) = 1 := fun k => by
        induction k with
        | zero => simp [cpow]
        | succ k ihk => rw [Nat.mul_succ, cpow_add, ihk, C.one_mul, omega_pow_m hm]
      exact aux d
    have hprod0 : (1 - q) * csum (fun j => cpow q j) m = 0 := by
      rw [hstep q m, hqm1, C.sub_eq_add_neg, C.add_neg_cancel]
    have h1q_ne0 : 1 - q ≠ 0 := fun hc => by
      have h1 : 1 = q := by
        calc (1 : C) = (1 - q) + q := by rw [C.sub_eq_add_neg, C.add_assoc, c_neg_add_cancel, C.add_zero]
          _ = 0 + q := by rw [hc]
          _ = q := C.zero_add q
      exact hq_ne1 h1.symm
    have hmul := congrArg (fun x => C.inv (1 - q) * x) hprod0
    rw [← C.mul_assoc, C.mul_comm (C.inv (1 - q)) (1 - q), C.mul_inv_cancel h1q_ne0, C.one_mul, C.mul_zero] at hmul
    exact hmul

/-- Explicit inverse DFT: (dftInv m v) i = (1 / m) * sum_{r=0}^{m-1} omega^{i * r} * v r. -/
noncomputable def dftInv (m : Nat) (v : Nat → C) (i : Nat) : C :=
  ofR (R.inv (ofNat m)) * csum (fun r => cpow (omega m) (i * r) * v r) m

/-- Explicit forward DFT: (dftFwd m u) r = sum_{j=0}^{m-1} omega^{j * (m - r)} * u j. -/
noncomputable def dftFwd (m : Nat) (u : Nat → C) (r : Nat) : C :=
  csum (fun j => cpow (omega m) (j * (m - r)) * u j) m

theorem csum_swap (f : Nat → Nat → C) (M N : Nat) :
    csum (fun i => csum (fun j => f i j) N) M = csum (fun j => csum (fun i => f i j) M) N := by
  induction M with
  | zero =>
    have hzero : ∀ K : Nat, csum (fun _ => (0 : C)) K = 0 := fun K => by
      induction K with
      | zero => rfl
      | succ K ihK => show csum (fun _ => (0 : C)) K + 0 = 0; rw [ihK, C.add_zero]
    exact (hzero N).symm
  | succ M ihM =>
    show csum (fun i => csum (fun j => f i j) N) M + csum (fun j => f M j) N =
         csum (fun j => csum (fun i => f i j) M + f M j) N
    rw [ihM, ← csum_add]

theorem csum_single {N k : Nat} (hk : k < N) (f : Nat → C) (h0 : ∀ j, j < N → j ≠ k → f j = 0) :
    csum f N = f k := by
  induction N with
  | zero => omega
  | succ N ih =>
    unfold csum
    by_cases heq : k = N
    · subst heq
      have hzero : csum f k = 0 := by
        clear ih
        have aux : ∀ L : Nat, L ≤ k → csum f L = 0 := fun L hLk => by
          induction L with
          | zero => rfl
          | succ L ihL => unfold csum; rw [ihL (by omega), h0 L (by omega) (by omega), C.add_zero]
        exact aux k (Nat.le_refl k)
      rw [hzero, C.zero_add]
    · rw [ih (by omega) (fun j hj hne => h0 j (by omega) hne), h0 N (by omega) (fun h => heq h.symm), C.add_zero]

/-- Exact DFT inversion: for 0 <= r < m, dftFwd m (dftInv m v) r = v r! -/
theorem dftFwd_dftInv {m : Nat} (hm : 1 ≤ m) (v : Nat → C) {r : Nat} (hr : r < m) :
    dftFwd m (dftInv m v) r = v r := by
  unfold dftFwd dftInv
  -- Pull out 1/m and swap sums
  have h1 : csum (fun j => cpow (omega m) (j * (m - r)) * (ofR (R.inv (ofNat m)) * csum (fun s => cpow (omega m) (j * s) * v s) m)) m =
      ofR (R.inv (ofNat m)) * csum (fun j => csum (fun s => cpow (omega m) (j * (m - r + s)) * v s) m) m := by
    have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ k, k < K → a k = b k) → csum a K = csum b K := by
      intro a b K hab; induction K with
      | zero => rfl
      | succ K ihK => unfold csum; rw [ihK (fun k hk => hab k (by omega)), hab K (by omega)]
    rw [csum_mul_left]
    apply hcong; intro j _
    rw [← C.mul_assoc, C.mul_comm (cpow (omega m) (j * (m - r))) (ofR (R.inv (ofNat m))), C.mul_assoc]
    congr 1; rw [csum_mul_left]
    apply hcong; intro s _
    rw [← C.mul_assoc, ← cpow_add, ← Nat.mul_add]
  rw [h1, csum_swap]
  have h2 : csum (fun s => csum (fun j => cpow (omega m) (j * (m - r + s)) * v s) m) m =
      ofR (ofNat m) * v r := by
    have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ k, k < K → a k = b k) → csum a K = csum b K := by
      intro a b K hab; induction K with
      | zero => rfl
      | succ K ihK => unfold csum; rw [ihK (fun k hk => hab k (by omega)), hab K (by omega)]
    have hinner : ∀ s, s < m → csum (fun j => cpow (omega m) (j * (m - r + s)) * v s) m =
        (if s = r then ofR (ofNat m) * v r else 0) := by
      intro s hs
      rw [← csum_mul_right (fun j => cpow (omega m) (j * (m - r + s))) (v s) m, csum_omega_pow hm (m - r + s)]
      by_cases hsr : s = r
      · subst hsr
        have hmod : (m - s + s) % m = 0 := by
          have : m - s + s = m := by omega
          rw [this]; exact Nat.mod_self m
        simp only [hmod, ↓reduceIte]
      · have hmod : (m - r + s) % m ≠ 0 := by
          by_cases hlt : s < r
          · have hltm : m - r + s < m := by omega
            have hpos : 0 < m - r + s := by omega
            rw [Nat.mod_eq_of_lt hltm]; omega
          · have hge : m < m - r + s := by omega
            have hlt2m : m - r + s < 2 * m := by omega
            have hsub : (m - r + s) % m = (m - r + s) - m := by
              have h1 : m - r + s = m + ((m - r + s) - m) := by omega
              conv => lhs; rw [h1]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]; omega
        simp only [hmod, hsr, ↓reduceIte, C.zero_mul]
    rw [hcong _ _ m hinner, csum_single hr]
    · simp only [↓reduceIte]
    · intro j _ hne; simp only [hne, ↓reduceIte]
  have hofR1 : ofR (1 : R) = 1 := rfl
  rw [h2, ← C.mul_assoc, ← ofR_mul_eq, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by omega))), hofR1, C.one_mul]

/-- Companion shift action on a vector: (compShift m v) 0 = v (m - 1), (compShift m v) (r + 1) = v r. -/
def compShift (m : Nat) (v : Nat → C) : Nat → C
  | 0 => v (m - 1)
  | r + 1 => v r

/-- Exact diagonalization of companion shift by dftInv:
    dftInv m (compShift m v) i = omega^i * dftInv m v i! -/
theorem dftInv_compShift {m : Nat} (hm : 1 ≤ m) (v : Nat → C) (i : Nat) :
    dftInv m (compShift m v) i = cpow (omega m) i * dftInv m v i := by
  unfold dftInv
  rw [← C.mul_assoc, C.mul_comm (cpow (omega m) i) (ofR (R.inv (ofNat m))), C.mul_assoc]
  congr 1
  rw [csum_mul_left]
  -- LHS = csum_{r=0}^{m-1} omega^{i*r} * compShift m v r
  --     = v(m-1) + csum_{r=0}^{m-2} omega^{i*(r+1)} * v r
  -- RHS = csum_{r=0}^{m-1} omega^i * (omega^{i*r} * v r)
  --     = csum_{r=0}^{m-2} omega^{i*(r+1)} * v r + omega^{i*m} * v(m-1)!
  have hm_eq : m = (m - 1) + 1 := by omega
  have hshift_sum : ∀ (f : Nat → C) (L : Nat), csum f (L + 1) = f 0 + csum (fun r => f (r + 1)) L := by
    intro f L; induction L with
    | zero => show (0 : C) + f 0 = f 0 + 0; rw [C.zero_add, C.add_zero]
    | succ L ih => show csum f (L + 1) + f (L + 1) = f 0 + (csum (fun r => f (r + 1)) L + f (L + 1)); rw [ih, C.add_assoc]
  have hcsum_shift : ∀ f : Nat → C, csum f m = f 0 + csum (fun r => f (r + 1)) (m - 1) := fun f => by
    conv => lhs; rw [hm_eq]
    exact hshift_sum f (m - 1)
  have hcsum_last : ∀ f : Nat → C, csum f m = csum f (m - 1) + f (m - 1) := fun f => by
    conv => lhs; rw [hm_eq]
    rfl
  have hL : csum (fun r => cpow (omega m) (i * r) * compShift m v r) m =
      v (m - 1) + csum (fun r => cpow (omega m) (i * (r + 1)) * v r) (m - 1) := by
    rw [hcsum_shift]
    simp only [Nat.mul_zero, cpow, C.one_mul, compShift]
  have hR : csum (fun r => cpow (omega m) i * (cpow (omega m) (i * r) * v r)) m =
      csum (fun r => cpow (omega m) (i * (r + 1)) * v r) (m - 1) + v (m - 1) := by
    rw [hcsum_last]
    congr 1
    · have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ k, k < K → a k = b k) → csum a K = csum b K := by
        intro a b K hab; induction K with
        | zero => rfl
        | succ K ihK => unfold csum; rw [ihK (fun k hk => hab k (by omega)), hab K (by omega)]
      apply hcong; intro r _
      rw [← C.mul_assoc, ← cpow_add]
      have : i + i * r = i * (r + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      rw [this]
    · rw [← C.mul_assoc, ← cpow_add]
      have hmi : i + i * (m - 1) = m * i := by
        have h1 : i + i * (m - 1) = i * (1 + (m - 1)) := by rw [Nat.mul_add, Nat.mul_one]
        have h2 : 1 + (m - 1) = m := by omega
        rw [h1, h2, Nat.mul_comm]
      rw [hmi]
      have hwm : ∀ k : Nat, cpow (omega m) (m * k) = 1 := fun k => by
        induction k with
        | zero => simp [cpow]
        | succ k ihk => rw [Nat.mul_succ, cpow_add, ihk, C.one_mul, omega_pow_m hm]
      rw [hwm i, C.one_mul]
  rw [hL, hR, C.add_comm]

/-- Perturbation matrix B_{i,j} = (1 / m) * omega^{2 * j}. -/
noncomputable def matB (m : Nat) (_i j : Nat) : C :=
  ofR (R.inv (ofNat m)) * cpow (omega m) (2 * j)

/-- Off-diagonal similarity matrix A_{i,j} = if i = j then 0 else - w * B_{i,j} / (omega^i - omega^j). -/
noncomputable def matA (m : Nat) (w : C) (i j : Nat) : C :=
  if i = j then 0 else -(w * matB m i j) * C.inv (cpow (omega m) i - cpow (omega m) j)

/-- Diagonal eigenvalue shift Lam_i = (w / m) * omega^{2 * i}. -/
noncomputable def diagLam (m : Nat) (w : C) (i : Nat) : C :=
  w * matB m i i

/-- Matrix-vector multiplication in C^m. -/
noncomputable def matVec (m : Nat) (M : Nat → Nat → C) (u : Nat → C) (i : Nat) : C :=
  csum (fun j => M i j * u j) m

/-- Exact algebraic cancellation: for 0 <= i, j < m,
    omega^i * A_{i,j} - A_{i,j} * omega^j + w * B_{i,j} = if i = j then diagLam m w i else 0! -/
theorem perturbation_cancel {m : Nat} (hm : 1 ≤ m) (w : C) {i j : Nat} (hi : i < m) (hj : j < m) :
    cpow (omega m) i * matA m w i j - matA m w i j * cpow (omega m) j + w * matB m i j =
    if i = j then diagLam m w i else 0 := by
  by_cases heq : i = j
  · subst heq
    unfold matA diagLam
    simp only [↓reduceIte, C.mul_zero, C.zero_mul, C.sub_eq_add_neg, c_neg_zero, C.add_zero, C.zero_add]
  · unfold matA
    simp only [heq, ↓reduceIte]
    have hne : cpow (omega m) i - cpow (omega m) j ≠ 0 := fun hc => by
      have h1 : cpow (omega m) i = cpow (omega m) j := by
        calc cpow (omega m) i = (cpow (omega m) i - cpow (omega m) j) + cpow (omega m) j := by
              rw [C.sub_eq_add_neg, C.add_assoc, c_neg_add_cancel, C.add_zero]
          _ = 0 + cpow (omega m) j := by rw [hc]
          _ = cpow (omega m) j := C.zero_add _
      exact omega_pow_ne hi hj heq h1
    let d := cpow (omega m) i - cpow (omega m) j
    let b := w * matB m i j
    calc cpow (omega m) i * (-b * C.inv d) - (-b * C.inv d) * cpow (omega m) j + b
        = (cpow (omega m) i - cpow (omega m) j) * (-b * C.inv d) + b := by
          rw [C.mul_comm (-b * C.inv d) (cpow (omega m) j), C.sub_eq_add_neg, C.sub_eq_add_neg,
              C.add_mul, c_neg_mul]
          rw [c_neg_mul]
      _ = d * (-b * C.inv d) + b := rfl
      _ = -b * (d * C.inv d) + b := by
          rw [← C.mul_assoc, C.mul_comm d (-b), C.mul_assoc]
      _ = -b * 1 + b := by rw [C.mul_inv_cancel hne]
      _ = 0 := by rw [C.mul_one, c_neg_add_cancel]

/-- Exact action of dftInv on the rank-1 perturbation vector e_0(v(m-2)):
    (1/m) * v(m-2) = matVec m (matB m) (dftInv m v) i! -/
theorem matB_dftInv_eq {m : Nat} (hm : 3 ≤ m) (v : Nat → C) (i : Nat) :
    matVec m (matB m) (dftInv m v) i = ofR (R.inv (ofNat m)) * v (m - 2) := by
  unfold matVec matB
  have h1 : csum (fun j => (ofR (R.inv (ofNat m)) * cpow (omega m) (2 * j)) * dftInv m v j) m =
      ofR (R.inv (ofNat m)) * dftFwd m (dftInv m v) (m - 2) := by
    unfold dftFwd
    rw [csum_mul_left]
    have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ k, k < K → a k = b k) → csum a K = csum b K := by
      intro a b K hab; induction K with
      | zero => rfl
      | succ K ihK => unfold csum; rw [ihK (fun k hk => hab k (by omega)), hab K (by omega)]
    apply hcong; intro j _
    rw [C.mul_assoc]
    congr 1; congr 1; congr 1
    have hsub : m - (m - 2) = 2 := by omega
    rw [hsub, Nat.mul_comm]
  rw [h1, dftFwd_dftInv (by omega) v (by omega)]

/-- Infinity norm of a vector in C^m: vecNorm m u = max_{0 <= i < m} cabs (u i). -/
noncomputable def vecNorm (m : Nat) (u : Nat → C) : R :=
  rmaxFin (fun i => cabs (u i)) m

theorem vecNorm_nonneg {m : Nat} (hm : 1 ≤ m) (u : Nat → C) : 0 ≤ vecNorm m u := by
  have h0 := le_rmaxFin (fun i => cabs (u i)) m 0 (by omega)
  exact le_trans (cabs_nonneg (u 0)) h0

theorem cabs_le_vecNorm {m i : Nat} (hi : i < m) (u : Nat → C) :
    cabs (u i) ≤ vecNorm m u :=
  le_rmaxFin (fun j => cabs (u j)) m i hi

theorem vecNorm_le_iff {m : Nat} (hm : 1 ≤ m) (u : Nat → C) (B : R) :
    vecNorm m u ≤ B ↔ ∀ i, i < m → cabs (u i) ≤ B := by
  constructor
  · intro h i hi; exact le_trans (cabs_le_vecNorm hi u) h
  · intro h
    unfold vecNorm
    have aux : ∀ K : Nat, 1 ≤ K → (∀ i, i < K → cabs (u i) ≤ B) → rmaxFin (fun i => cabs (u i)) K ≤ B := by
      intro K hK hB
      cases K with
      | zero => omega
      | succ K =>
        induction K with
        | zero => exact hB 0 (by omega)
        | succ K ih =>
          unfold rmaxFin
          have h1 := ih (by omega) (fun i hi => hB i (by omega))
          have h2 := hB (K + 1) (by omega)
          by_cases hle : rmaxFin (fun i => cabs (u i)) (K + 1) ≤ cabs (u (K + 1))
          · simp only [hle, ↓reduceIte]; exact h2
          · simp only [hle, ↓reduceIte]; exact h1
    exact aux m hm h

/-- Bound rsum of constant: rsum (fun _ => c) N = ofNat N * c. -/
theorem rsum_const (c : R) (N : Nat) : rsum (fun _ => c) N = ofNat N * c := by
  induction N with
  | zero => unfold rsum; show (0 : R) = 0 * c; rw [R.zero_mul]
  | succ N ih => unfold rsum; rw [ih, ofNat_succ, R.add_mul, R.one_mul]

/-- Matrix infinity norm: matNorm m M = max_{i < m} sum_{j < m} |M i j|. -/
noncomputable def matNorm (m : Nat) (M : Nat → Nat → C) : R :=
  rmaxFin (fun i => rsum (fun j => cabs (M i j)) m) m

theorem matNorm_nonneg {m : Nat} (hm : 1 ≤ m) (M : Nat → Nat → C) : 0 ≤ matNorm m M := by
  have h0 := le_rmaxFin (fun i => rsum (fun j => cabs (M i j)) m) m 0 (by omega)
  exact le_trans (rsum_nonneg (fun j => cabs_nonneg (M 0 j)) m) h0

theorem vecNorm_matVec_le {m : Nat} (hm : 1 ≤ m) (M : Nat → Nat → C) (u : Nat → C) :
    vecNorm m (matVec m M u) ≤ matNorm m M * vecNorm m u := by
  rw [vecNorm_le_iff hm]
  intro i hi
  unfold matVec
  have h1 := cabs_csum_le (fun j => M i j * u j) m
  have h2 : rsum (fun j => cabs (M i j * u j)) m ≤ rsum (fun j => cabs (M i j) * vecNorm m u) m := by
    have aux : ∀ K : Nat, K ≤ m → rsum (fun j => cabs (M i j * u j)) K ≤ rsum (fun j => cabs (M i j) * vecNorm m u) K := by
      intro K hKm; induction K with
      | zero => exact R.le_refl 0
      | succ K ihK =>
        unfold rsum; apply R.add_le_add (ihK (by omega))
        rw [cabs_mul]; exact mul_le_mul_of_nonneg_left (cabs_le_vecNorm (by omega) u) (cabs_nonneg (M i K))
    exact aux m (Nat.le_refl m)
  have h3 : rsum (fun j => cabs (M i j) * vecNorm m u) m = rsum (fun j => cabs (M i j)) m * vecNorm m u := by
    have aux : ∀ (f : Nat → R) (c : R) (N : Nat), rsum (fun j => f j * c) N = rsum f N * c := by
      intro f c N; induction N with
      | zero => unfold rsum; rw [R.zero_mul]
      | succ N ih => unfold rsum; rw [ih, R.add_mul]
    exact aux _ _ m
  have h4 := le_rmaxFin (fun i => rsum (fun j => cabs (M i j)) m) m i hi
  exact le_trans (le_trans h1 h2) (by rw [h3]; exact mul_le_mul_of_nonneg_right h4 (vecNorm_nonneg hm u))

/-- Bound on dftFwd norm: vecNorm m (dftFwd m u) <= ofNat m * vecNorm m u. -/
theorem vecNorm_dftFwd_le {m : Nat} (hm : 1 ≤ m) (u : Nat → C) :
    vecNorm m (dftFwd m u) ≤ ofNat m * vecNorm m u := by
  rw [vecNorm_le_iff hm]
  intro r hr
  unfold dftFwd
  have h1 := cabs_csum_le (fun j => cpow (omega m) (j * (m - r)) * u j) m
  have h2 : rsum (fun j => cabs (cpow (omega m) (j * (m - r)) * u j)) m ≤ rsum (fun _ => vecNorm m u) m := by
    have aux : ∀ K : Nat, K ≤ m → rsum (fun j => cabs (cpow (omega m) (j * (m - r)) * u j)) K ≤ rsum (fun _ => vecNorm m u) K := by
      intro K hKm; induction K with
      | zero => exact R.le_refl 0
      | succ K ihK =>
        unfold rsum; apply R.add_le_add (ihK (by omega))
        rw [cabs_mul, cabs_cpow, cabs_omega]
        have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
        rw [h1p, R.one_mul]; exact cabs_le_vecNorm (by omega) u
    exact aux m (Nat.le_refl m)
  rw [rsum_const] at h2
  exact le_trans h1 h2

/-- Bound on dftInv norm: vecNorm m (dftInv m v) <= vecNorm m v. -/
theorem vecNorm_dftInv_le {m : Nat} (hm : 1 ≤ m) (v : Nat → C) :
    vecNorm m (dftInv m v) ≤ vecNorm m v := by
  rw [vecNorm_le_iff hm]
  intro i hi
  unfold dftInv
  rw [cabs_mul, cabs_ofR_nonneg (le_of_lt (inv_pos (ofNat_pos (by omega))))]
  have h1 := cabs_csum_le (fun r => cpow (omega m) (i * r) * v r) m
  have h2 : rsum (fun r => cabs (cpow (omega m) (i * r) * v r)) m ≤ ofNat m * vecNorm m v := by
    rw [← rsum_const]
    have aux : ∀ K : Nat, K ≤ m → rsum (fun r => cabs (cpow (omega m) (i * r) * v r)) K ≤ rsum (fun _ => vecNorm m v) K := by
      intro K hKm; induction K with
      | zero => exact R.le_refl 0
      | succ K ihK =>
        unfold rsum; apply R.add_le_add (ihK (by omega))
        rw [cabs_mul, cabs_cpow, cabs_omega]
        have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
        rw [h1p, R.one_mul]; exact cabs_le_vecNorm (by omega) v
    exact aux m (Nat.le_refl m)
  have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
  rwa [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by omega : 0 < m))), R.one_mul] at h3

/-- Telescoping upper bound: for 1 <= K <= N and s : Nat,
    prod_{k=K}^{N-1} ((k + s) / k) <= (N + s)^s! -/
theorem telescoping_upper_bound {K N s : Nat} (hK : 1 ≤ K) (hKN : K ≤ N) :
    rprod (fun k => ofNat (k + s) / ofNat k) K (N - K) ≤ rpow (ofNat (N + s)) s := by
  -- Prove by induction on d = N - K:
  -- rprod (fun k => (k + s) / k) K d * rprod (fun j => K + j) 0 s = rprod (fun j => K + d + j) 0 s!
  have htele : ∀ d : Nat,
      rprod (fun k => ofNat (k + s) / ofNat k) K d * rprod (fun j => ofNat (K + j)) 0 s =
      rprod (fun j => ofNat (K + d + j)) 0 s := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; unfold rprod; exact R.one_mul _
    | succ d ih =>
      have hshift : ofNat (K + d + s) * rprod (fun j => ofNat (K + d + j)) 0 s =
          ofNat (K + d) * rprod (fun j => ofNat (K + (d + 1) + j)) 0 s := by
        cases s with
        | zero => simp [rprod, R.mul_one]
        | succ s' =>
          have hcong : ∀ (f g : Nat → R) (a L : Nat), (∀ j, j < L → f (a + j) = g (a + j)) → rprod f a L = rprod g a L := by
            intro f g a L hfg; induction L with
            | zero => rfl
            | succ L ihL => unfold rprod; rw [ihL (fun j hj => hfg j (by omega)), hfg L (by omega)]
          have hshift_prod : ∀ (f : Nat → R) (L : Nat), rprod f 0 (L + 1) = f 0 * rprod (fun j => f (j + 1)) 0 L := by
            intro f L; induction L with
            | zero => simp [rprod, R.one_mul, R.mul_one]
            | succ L ihL =>
              change rprod f 0 (L + 1) * f (0 + (L + 1)) = f 0 * (rprod (fun j => f (j + 1)) 0 L * f (0 + L + 1))
              rw [ihL, R.mul_assoc, Nat.add_assoc 0 L 1]
          have hL : rprod (fun j => ofNat (K + d + j)) 0 (s' + 1) =
              ofNat (K + d) * rprod (fun j => ofNat (K + d + 1 + j)) 0 s' := by
            rw [hshift_prod]; congr 1
            apply hcong; intro j hj; apply congrArg ofNat; omega
          have hR : rprod (fun j => ofNat (K + (d + 1) + j)) 0 (s' + 1) =
              rprod (fun j => ofNat (K + d + 1 + j)) 0 s' * ofNat (K + d + (s' + 1)) := by
            change rprod (fun j => ofNat (K + (d + 1) + j)) 0 s' * ofNat (K + (d + 1) + (0 + s')) = _
            have h1 : rprod (fun j => ofNat (K + (d + 1) + j)) 0 s' = rprod (fun j => ofNat (K + d + 1 + j)) 0 s' :=
              hcong _ _ 0 s' (fun j _ => congrArg ofNat (by omega))
            have h2 : ofNat (K + (d + 1) + (0 + s')) = ofNat (K + d + (s' + 1)) := congrArg ofNat (by omega)
            rw [h1, h2]
          rw [hL, hR]
          calc ofNat (K + d + (s' + 1)) * (ofNat (K + d) * rprod (fun j => ofNat (K + d + 1 + j)) 0 s')
              = ofNat (K + d) * (ofNat (K + d + (s' + 1)) * rprod (fun j => ofNat (K + d + 1 + j)) 0 s') := by
                rw [← R.mul_assoc, R.mul_comm (ofNat (K + d + (s' + 1))) (ofNat (K + d)), R.mul_assoc]
            _ = ofNat (K + d) * (rprod (fun j => ofNat (K + d + 1 + j)) 0 s' * ofNat (K + d + (s' + 1))) := by
                rw [R.mul_comm (ofNat (K + d + (s' + 1)))]
      have hKd_ne : ofNat (K + d) ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by omega))
      change rprod (fun k => ofNat (k + s) / ofNat k) K d * (ofNat (K + d + s) / ofNat (K + d)) *
        rprod (fun j => ofNat (K + j)) 0 s = rprod (fun j => ofNat (K + (d + 1) + j)) 0 s
      calc rprod (fun k => ofNat (k + s) / ofNat k) K d * (ofNat (K + d + s) / ofNat (K + d)) *
            rprod (fun j => ofNat (K + j)) 0 s
          = (ofNat (K + d + s) / ofNat (K + d)) * (rprod (fun k => ofNat (k + s) / ofNat k) K d *
              rprod (fun j => ofNat (K + j)) 0 s) := by
            rw [R.mul_comm (rprod (fun k => ofNat (k + s) / ofNat k) K d) (ofNat (K + d + s) / ofNat (K + d)), R.mul_assoc]
        _ = (ofNat (K + d + s) * R.inv (ofNat (K + d))) * rprod (fun j => ofNat (K + d + j)) 0 s := by
            rw [ih]; rfl
        _ = R.inv (ofNat (K + d)) * (ofNat (K + d + s) * rprod (fun j => ofNat (K + d + j)) 0 s) := by
            rw [R.mul_comm (ofNat (K + d + s)), R.mul_assoc]
        _ = R.inv (ofNat (K + d)) * (ofNat (K + d) * rprod (fun j => ofNat (K + (d + 1) + j)) 0 s) := by
            rw [hshift]
        _ = rprod (fun j => ofNat (K + (d + 1) + j)) 0 s := by
            rw [← R.mul_assoc, R.inv_mul_cancel hKd_ne, R.one_mul]
  have hspec := htele (N - K)
  have hNK : K + (N - K) = N := by omega
  rw [hNK] at hspec
  have hden_ge1 : (1 : R) ≤ rprod (fun j => ofNat (K + j)) 0 s := by
    have h1 := rprod_le_rprod (f := fun _ => (1 : R)) (g := fun j => ofNat (K + j)) 0 s
      (fun _ _ _ => le_of_lt zero_lt_one)
      (fun j _ _ => ofRat_le_iff.mpr (by exact_mod_cast (by omega : 1 ≤ K + j)))
    rw [rprod_const] at h1
    have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
      induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
    rwa [h1p s] at h1
  have hnum_le : rprod (fun j => ofNat (N + j)) 0 s ≤ rpow (ofNat (N + s)) s := by
    rw [← rprod_const (ofNat (N + s)) 0 s]
    apply rprod_le_rprod 0 s
      (fun j _ _ => ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
      (fun j _ hj => ofRat_le_iff.mpr (by exact_mod_cast (by omega : N + j ≤ N + s)))
  have hprod_nn : 0 ≤ rprod (fun k => ofNat (k + s) / ofNat k) K (N - K) :=
    le_of_lt (rprod_pos (fun k hk1 _ => div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
  have h1 := mul_le_mul_of_nonneg_left hden_ge1 hprod_nn
  rw [R.mul_one, hspec] at h1
  exact le_trans h1 hnum_le


/-! ## Section 5b: Denominator Ratio Bounds, cVal Recurrence, and Eigenvalue Modulus Bound -/

/-- Local relative variation deltaR m n k = m / k + m / (n - k). -/
noncomputable def deltaR (m n k : Nat) : R :=
  ofNat m / ofNat k + ofNat m / ofNat (n - k)

theorem deltaR_pos {m n k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) :
    0 < deltaR m n k := by
  unfold deltaR
  have h1 := div_pos (ofNat_pos (by omega : 0 < m)) (ofNat_pos (by omega : 0 < k))
  have h2 := div_pos (ofNat_pos (by omega : 0 < m)) (ofNat_pos (by omega : 0 < n - k))
  have := add_lt_add_left h2 (ofNat m / ofNat k)
  rw [R.add_zero] at this
  exact lt_trans h1 this

/-- Clean bound: for 2*m <= k and k + 2*m <= n, deltaR m n k <= 1. -/
theorem deltaR_le_one {m n k : Nat} (hm : 1 ≤ m) (hk : 2 * m ≤ k) (hkn : k + 2 * m ≤ n) :
    deltaR m n k ≤ 1 := by
  unfold deltaR
  have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
  have hle_half : ∀ a : Nat, 2 * m ≤ a → ofNat m / ofNat a ≤ R.inv (ofNat 2) := fun a ha => by
    have ha_pos : (0 : R) < ofNat a := ofNat_pos (by omega)
    have h1 : ofNat 2 * ofNat m ≤ ofNat a := by
      rw [← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast ha)
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt (inv_pos h2_pos)) (le_of_lt (inv_pos ha_pos)))
    have p1 : ofNat 2 * ofNat m * (R.inv (ofNat 2) * R.inv (ofNat a)) = ofNat m / ofNat a := by
      change ofNat 2 * ofNat m * (R.inv (ofNat 2) * R.inv (ofNat a)) = ofNat m * R.inv (ofNat a)
      rw [← R.mul_assoc, R.mul_assoc (ofNat 2), R.mul_comm (ofNat m) (R.inv (ofNat 2)),
          ← R.mul_assoc (ofNat 2), R.mul_inv_cancel (ne_zero_of_pos h2_pos), R.one_mul]
    have p2 : ofNat a * (R.inv (ofNat 2) * R.inv (ofNat a)) = R.inv (ofNat 2) := by
      rw [R.mul_comm (R.inv (ofNat 2)), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos ha_pos), R.one_mul]
    rwa [p1, p2] at hmul
  have hsum := R.add_le_add (hle_half k hk) (hle_half (n - k) (by omega))
  have hhalf : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
    calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
      _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
      _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h2_pos)
  rwa [hhalf] at hsum

/-- Elementary nthRoot bounds around 1:
    for 0 <= u <= 1, 1 - u <= nthRoot m (1 - u);
    for 0 <= u, nthRoot m (1 + u) <= 1 + u. -/
theorem one_sub_le_nthRoot {m : Nat} (hm : 1 ≤ m) {u : R} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u ≤ nthRoot m (1 - u) := by
  have hnn : 0 ≤ 1 - u := by
    have := add_le_add_left (neg_le_neg hu1) 1
    rw [R.add_neg_cancel] at this; exact this
  have hle1 : 1 - u ≤ 1 := by
    have := add_le_add_left (neg_le_neg hu0) 1
    rw [R.neg_zero, R.add_zero] at this; exact this
  have hpow_le : rpow (1 - u) m ≤ 1 - u := by
    cases m with
    | zero => omega
    | succ m' =>
      have aux : ∀ p : Nat, rpow (1 - u) (p + 1) ≤ 1 - u := fun p => by
        induction p with
        | zero => rw [rpow_succ, rpow_zero, R.one_mul]; exact R.le_refl _
        | succ p ih =>
          rw [rpow_succ]
          have h1 := mul_le_mul_of_nonneg_left hle1 (rpow_nonneg hnn (p + 1))
          rw [R.mul_one] at h1; exact le_trans h1 ih
      exact aux m'
  rw [← not_lt]; intro hlt
  have hpow_lt := rpow_lt_rpow (nthRoot_nonneg hm hnn) hlt hm
  rw [nthRoot_pow hm hnn] at hpow_lt
  exact lt_irrefl _ (lt_of_lt_of_le hpow_lt hpow_le)

theorem nthRoot_le_one_add {m : Nat} (hm : 1 ≤ m) {u : R} (hu0 : 0 ≤ u) :
    nthRoot m (1 + u) ≤ 1 + u := by
  have hge1 : (1 : R) ≤ 1 + u := by
    have := add_le_add_left hu0 1; rwa [R.add_zero] at this
  have hnn : 0 ≤ 1 + u := le_trans (le_of_lt zero_lt_one) hge1
  have hpow_ge : 1 + u ≤ rpow (1 + u) m := by
    cases m with
    | zero => omega
    | succ m' =>
      have aux : ∀ p : Nat, 1 + u ≤ rpow (1 + u) (p + 1) := fun p => by
        induction p with
        | zero => rw [rpow_succ, rpow_zero, R.one_mul]; exact R.le_refl _
        | succ p ih =>
          rw [rpow_succ]
          have h1 := mul_le_mul_of_nonneg_left hge1 (rpow_nonneg hnn (p + 1))
          rw [R.mul_one] at h1; exact le_trans ih h1
      exact aux m'
  rw [← not_lt]; intro hlt
  have hpow_lt := rpow_lt_rpow hnn hlt hm
  rw [nthRoot_pow hm hnn] at hpow_lt
  exact lt_irrefl _ (lt_of_le_of_lt hpow_ge hpow_lt)

/-- Ratio of consecutive denominators: for 2*m <= k, k + 2*m <= n, 0 <= r < m,
    1 - deltaR m n k <= ofNat (denomNat n (k - r)) / ofNat (denomNat n k) <= 1 + deltaR m n k. -/
theorem denomNat_ratio_bounds {m n k r : Nat} (hm : 1 ≤ m) (hk : 2 * m ≤ k) (hkn : k + 2 * m ≤ n) (hr : r < m) :
    1 - deltaR m n k ≤ ofNat (denomNat n (k - r)) / ofNat (denomNat n k) ∧
    ofNat (denomNat n (k - r)) / ofNat (denomNat n k) ≤ 1 + deltaR m n k := by
  have hk_pos : (0 : R) < ofNat k := ofNat_pos (by omega)
  have hnk_pos : (0 : R) < ofNat (n - k) := ofNat_pos (by omega)
  have h4_pos : (0 : R) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
  have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) (by omega))
  -- Exact identity: denomNat n (k - r) / denomNat n k = ((k - r) / k) * ((n - k + r) / (n - k))
  have hratio_eq : ofNat (denomNat n (k - r)) / ofNat (denomNat n k) =
      (ofNat (k - r) / ofNat k) * (ofNat (n - (k - r)) / ofNat (n - k)) := by
    unfold denomNat
    change ofNat (4 * (k - r) * (n - (k - r))) * R.inv (ofNat (4 * k * (n - k))) =
      (ofNat (k - r) * R.inv (ofNat k)) * (ofNat (n - (k - r)) * R.inv (ofNat (n - k)))
    rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul]
    rw [inv_mul_eq (ne_zero_of_pos (mul_pos h4_pos hk_pos)) (ne_zero_of_pos hnk_pos),
        inv_mul_eq (ne_zero_of_pos h4_pos) (ne_zero_of_pos hk_pos)]
    -- Cancel ofNat 4 * R.inv (ofNat 4)
    have h4ne : ofNat 4 ≠ (0 : R) := ne_zero_of_pos h4_pos
    calc ofNat 4 * ofNat (k - r) * ofNat (n - (k - r)) * (R.inv (ofNat (n - k)) * (R.inv (ofNat k) * R.inv (ofNat 4)))
        = (ofNat 4 * R.inv (ofNat 4)) * ((ofNat (k - r) * R.inv (ofNat k)) * (ofNat (n - (k - r)) * R.inv (ofNat (n - k)))) := by
          rw [R.mul_comm (R.inv (ofNat k)) (R.inv (ofNat 4)), ← R.mul_assoc (R.inv (ofNat (n - k))),
              R.mul_comm (R.inv (ofNat (n - k))) (R.inv (ofNat 4)), R.mul_assoc (R.inv (ofNat 4)),
              R.mul_comm (R.inv (ofNat (n - k))) (R.inv (ofNat k))]
          rw [R.mul_assoc (ofNat 4) (ofNat (k - r)), R.mul_assoc (ofNat 4),
              R.mul_comm (ofNat (k - r) * ofNat (n - (k - r))) (R.inv (ofNat 4) * (R.inv (ofNat k) * R.inv (ofNat (n - k)))),
              R.mul_assoc (R.inv (ofNat 4)), ← R.mul_assoc (ofNat 4) (R.inv (ofNat 4))]
          congr 1
          rw [R.mul_comm (R.inv (ofNat k) * R.inv (ofNat (n - k))),
              R.mul_assoc (ofNat (k - r)), ← R.mul_assoc (ofNat (n - (k - r))),
              R.mul_comm (ofNat (n - (k - r))) (R.inv (ofNat k)), R.mul_assoc (R.inv (ofNat k)),
              ← R.mul_assoc (ofNat (k - r))]
      _ = (ofNat (k - r) * R.inv (ofNat k)) * (ofNat (n - (k - r)) * R.inv (ofNat (n - k))) := by
          rw [R.mul_inv_cancel h4ne, R.one_mul]
  rw [hratio_eq]
  have hf1_ge : 1 - ofNat m / ofNat k ≤ ofNat (k - r) / ofNat k := by
    have h1 : ofNat (k - m) ≤ ofNat (k - r) := ofRat_le_iff.mpr (by exact_mod_cast (by omega : k - m ≤ k - r))
    have h2 : 1 - ofNat m / ofNat k = ofNat (k - m) / ofNat k := by
      have hadd : (k - m) + m = k := by omega
      change 1 - ofNat m * R.inv (ofNat k) = ofNat (k - m) * R.inv (ofNat k)
      calc 1 - ofNat m * R.inv (ofNat k)
          = ofNat k * R.inv (ofNat k) - ofNat m * R.inv (ofNat k) := by rw [R.mul_inv_cancel (ne_zero_of_pos hk_pos)]
        _ = ofNat ((k - m) + m) * R.inv (ofNat k) - ofNat m * R.inv (ofNat k) := by rw [hadd]
        _ = (ofNat (k - m) * R.inv (ofNat k) + ofNat m * R.inv (ofNat k)) - ofNat m * R.inv (ofNat k) := by rw [ofNat_add, R.add_mul]
        _ = ofNat (k - m) * R.inv (ofNat k) := by rw [R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hk_pos))
  have hf1_le : ofNat (k - r) / ofNat k ≤ 1 := by
    change ofNat (k - r) * R.inv (ofNat k) ≤ 1
    have h1 : ofNat (k - r) ≤ ofNat k := ofRat_le_iff.mpr (by exact_mod_cast (by omega : k - r ≤ k))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hk_pos))
    rwa [R.mul_inv_cancel (ne_zero_of_pos hk_pos)] at h2
  have hf2_ge : (1 : R) ≤ ofNat (n - (k - r)) / ofNat (n - k) := by
    change 1 ≤ ofNat (n - (k - r)) * R.inv (ofNat (n - k))
    have h1 : ofNat (n - k) ≤ ofNat (n - (k - r)) := ofRat_le_iff.mpr (by exact_mod_cast (by omega : n - k ≤ n - (k - r)))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hnk_pos))
    rwa [R.mul_inv_cancel (ne_zero_of_pos hnk_pos)] at h2
  have hf2_le : ofNat (n - (k - r)) / ofNat (n - k) ≤ 1 + ofNat m / ofNat (n - k) := by
    have h1 : ofNat (n - (k - r)) ≤ ofNat ((n - k) + m) := ofRat_le_iff.mpr (by exact_mod_cast (by omega : n - (k - r) ≤ (n - k) + m))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hnk_pos))
    rw [ofNat_add, R.add_mul, R.mul_inv_cancel (ne_zero_of_pos hnk_pos)] at h2
    exact h2
  constructor
  · -- Lower bound: >= 1 - deltaR m n k (since >= 1 - m/k >= 1 - deltaR)
    have hnn : 0 ≤ ofNat (k - r) / ofNat k := le_of_lt (div_pos (ofNat_pos (by omega)) hk_pos)
    have hmul := mul_le_mul_of_nonneg_left hf2_ge hnn
    rw [R.mul_one] at hmul
    have hsub : 1 - deltaR m n k ≤ 1 - ofNat m / ofNat k := by
      unfold deltaR
      have hnn2 : 0 ≤ ofNat m / ofNat (n - k) := le_of_lt (div_pos (ofNat_pos (by omega)) hnk_pos)
      have hle : ofNat m / ofNat k ≤ ofNat m / ofNat k + ofNat m / ofNat (n - k) := by
        have := add_le_add_left hnn2 (ofNat m / ofNat k); rwa [R.add_zero] at this
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg]; exact add_le_add_left (neg_le_neg hle) 1
    exact le_trans hsub (le_trans hf1_ge hmul)
  · -- Upper bound: <= 1 + deltaR m n k (since <= 1 + m/(n-k) <= 1 + deltaR)
    have hnn : 0 ≤ ofNat (n - (k - r)) / ofNat (n - k) := le_of_lt (div_pos (ofNat_pos (by omega)) hnk_pos)
    have hmul := mul_le_mul_of_nonneg_right hf1_le hnn
    rw [R.one_mul] at hmul
    have hadd : 1 + ofNat m / ofNat (n - k) ≤ 1 + deltaR m n k := by
      unfold deltaR
      have hnn1 : 0 ≤ ofNat m / ofNat k := le_of_lt (div_pos (ofNat_pos (by omega)) hk_pos)
      have hle : ofNat m / ofNat (n - k) ≤ ofNat m / ofNat k + ofNat m / ofNat (n - k) := by
        have := add_le_add_left hnn1 (ofNat m / ofNat (n - k)); rw [R.add_zero] at this; rwa [R.add_comm] at this
      exact add_le_add_left hle 1
    exact le_trans hmul (le_trans hf2_le hadd)

/-- Multiplicativity of nthRoot: nthRoot m (a * b) = nthRoot m a * nthRoot m b for a, b >= 0. -/
theorem nthRoot_mul {m : Nat} (hm : 1 ≤ m) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nthRoot m (a * b) = nthRoot m a * nthRoot m b := by
  apply nthRoot_unique (m := m) hm (nthRoot_nonneg hm (mul_nonneg ha hb))
    (mul_nonneg (nthRoot_nonneg hm ha) (nthRoot_nonneg hm hb))
  rw [nthRoot_pow hm (mul_nonneg ha hb), rpow_mul_base, nthRoot_pow hm ha, nthRoot_pow hm hb]

/-- Quotient of nthRoots: nthRoot m a / nthRoot m b = nthRoot m (a / b) for a >= 0, b > 0. -/
theorem nthRoot_div {m : Nat} (hm : 1 ≤ m) {a b : R} (ha : 0 ≤ a) (hb : 0 < b) :
    nthRoot m a / nthRoot m b = nthRoot m (a / b) := by
  have hrb := nthRoot_pos hm hb
  have h1 : nthRoot m (a / b) * nthRoot m b = nthRoot m a := by
    change nthRoot m (a * R.inv b) * nthRoot m b = nthRoot m a
    rw [← nthRoot_mul hm (mul_nonneg ha (le_of_lt (inv_pos hb))) (le_of_lt hb)]
    congr 1; rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hb), R.mul_one]
  change nthRoot m a * R.inv (nthRoot m b) = nthRoot m (a / b)
  rw [← h1, R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hrb), R.mul_one]

/-- Product of s consecutive nthRoot ratios is within (m + m * 2^m) * deltaR of 1! -/
theorem nthRoot_ratio_prod_approx {m n k s : Nat} (hm : 1 ≤ m) (hk : 2 * m ≤ k) (hkn : k + 2 * m ≤ n)
    (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    rabs (rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - s) s - 1) ≤
      ofNat (m + m * 2 ^ m) * deltaR m n k := by
  let δ := deltaR m n k
  have hδ0 : 0 ≤ δ := le_of_lt (deltaR_pos hm (by omega) (by omega))
  have hδ1 : δ ≤ 1 := deltaR_le_one hm hk hkn
  have h1mδ_nn : 0 ≤ 1 - δ := by
    have := add_le_add_left (neg_le_neg hδ1) 1; rwa [R.add_neg_cancel] at this
  have hfac : ∀ j : Nat, k + 1 - s ≤ j → j < k + 1 - s + s →
      1 - δ ≤ nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k)) ∧
      nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k)) ≤ 1 + δ := by
    intro j hj1 hj2
    have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) (by omega))
    have hdj_nn : (0 : R) ≤ ofNat (denomNat n j) := le_of_lt (ofNat_pos (denomNat_pos (by omega) (by omega)))
    rw [nthRoot_div hm hdj_nn hdk_pos]
    have hj_eq : j = k - (k - j) := by omega
    have hkr_lt : k - j < m := by omega
    have hbd := denomNat_ratio_bounds hm hk hkn hkr_lt
    rw [← hj_eq] at hbd
    constructor
    · exact le_trans (one_sub_le_nthRoot hm hδ0 hδ1) (nthRoot_le_nthRoot hm h1mδ_nn hbd.1)
    · exact le_trans (nthRoot_le_nthRoot hm (mul_nonneg hdj_nn (le_of_lt (inv_pos hdk_pos))) hbd.2) (nthRoot_le_one_add hm hδ0)
  -- Product lower bound: >= (1 - δ)^s >= 1 - s * δ >= 1 - (m + m*2^m) * δ
  have hlo : 1 - ofNat (m + m * 2 ^ m) * δ ≤
      rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - s) s := by
    have hp1 := rprod_le_rprod (f := fun _ => 1 - δ)
      (g := fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - s) s
      (fun _ _ _ => h1mδ_nn) (fun j hj1 hj2 => (hfac j hj1 hj2).1)
    rw [rprod_const] at hp1
    have hbern : 1 - ofNat s * δ ≤ rpow (1 - δ) s := by
      have aux : ∀ p : Nat, 1 - ofNat p * δ ≤ rpow (1 - δ) p := fun p => by
        induction p with
        | zero =>
          rw [rpow_zero]; show 1 - 0 * δ ≤ 1
          rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]; exact R.le_refl 1
        | succ p ih =>
          rw [rpow_succ]
          have h1 := mul_le_mul_of_nonneg_right ih h1mδ_nn
          have h2 : (1 - ofNat p * δ) * (1 - δ) = 1 - ofNat (p + 1) * δ + ofNat p * (δ * δ) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_add,
                R.one_mul, R.mul_one, R.neg_mul, R.mul_neg, R.mul_neg, R.neg_neg, R.one_mul, ofNat_succ, R.add_mul, R.one_mul]
            rw [R.sub_eq_add_neg, R.neg_add, R.mul_assoc (ofNat p) δ δ]
            calc 1 + -δ + (-(ofNat p * δ) + ofNat p * (δ * δ))
                = (1 + -δ + -(ofNat p * δ)) + ofNat p * (δ * δ) := (R.add_assoc _ _ _).symm
              _ = (1 + (-δ + -(ofNat p * δ))) + ofNat p * (δ * δ) := by rw [R.add_assoc 1]
              _ = (1 + (-(ofNat p * δ) + -δ)) + ofNat p * (δ * δ) := by rw [R.add_comm (-δ)]
          have hnn : 0 ≤ ofNat p * (δ * δ) :=
            mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le p)) (mul_nonneg hδ0 hδ0)
          have h3 : 1 - ofNat (p + 1) * δ ≤ 1 - ofNat (p + 1) * δ + ofNat p * (δ * δ) := by
            have := add_le_add_left hnn (1 - ofNat (p + 1) * δ); rwa [R.add_zero] at this
          rw [← h2] at h3; exact le_trans h3 h1
      exact aux s
    have hsm_le : ofNat s * δ ≤ ofNat (m + m * 2 ^ m) * δ :=
      mul_le_mul_of_nonneg_right (ofRat_le_iff.mpr (by exact_mod_cast (by omega : s ≤ m + m * 2 ^ m))) hδ0
    have h2 : 1 - ofNat (m + m * 2 ^ m) * δ ≤ 1 - ofNat s * δ := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg]; exact add_le_add_left (neg_le_neg hsm_le) 1
    exact le_trans h2 (le_trans hbern hp1)
  -- Product upper bound: <= (1 + δ)^s <= (1 + δ)^m <= 1 + (m + m*2^m) * δ
  have hhi : rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - s) s ≤
      1 + ofNat (m + m * 2 ^ m) * δ := by
    have hp1 := rprod_le_rprod (f := fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k)))
      (g := fun _ => 1 + δ) (k + 1 - s) s
      (fun j hj1 hj2 => le_trans h1mδ_nn (hfac j hj1 hj2).1) (fun j hj1 hj2 => (hfac j hj1 hj2).2)
    rw [rprod_const] at hp1
    have h1δ_ge1 : (1 : R) ≤ 1 + δ := by have := add_le_add_left hδ0 1; rwa [R.add_zero] at this
    have hpow_mono : rpow (1 + δ) s ≤ rpow (1 + δ) m := by
      have aux : ∀ a b : Nat, a ≤ b → rpow (1 + δ) a ≤ rpow (1 + δ) b := fun a b hab => by
        induction hab with
        | refl => exact R.le_refl _
        | @step b _ ih =>
          rw [rpow_succ]; have := mul_le_mul_of_nonneg_left h1δ_ge1 (rpow_nonneg (le_trans (le_of_lt zero_lt_one) h1δ_ge1) b)
          rw [R.mul_one] at this; exact le_trans ih this
      exact aux s m hsm
    have hpow_ub := rpow_one_add_le m hδ0 hδ1
    have hδ2_le : δ * δ ≤ δ := by
      have := mul_le_mul_of_nonneg_left hδ1 hδ0; rwa [R.mul_one] at this
    have hnn_m2 : (0 : R) ≤ ofNat (m * 2 ^ m) := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)
    have hq := mul_le_mul_of_nonneg_left hδ2_le hnn_m2
    have hsum : 1 + ofNat m * δ + ofNat (m * 2 ^ m) * (δ * δ) ≤ 1 + ofNat (m + m * 2 ^ m) * δ := by
      rw [ofNat_add, R.add_mul, ← R.add_assoc]
      exact add_le_add_left hq (1 + ofNat m * δ)
    exact le_trans hp1 (le_trans hpow_mono (le_trans hpow_ub hsum))
  rw [rabs_le_iff]
  constructor
  · have := R.add_le_add hlo (R.le_refl (-1))
    have hL : 1 - ofNat (m + m * 2 ^ m) * δ + -1 = -(ofNat (m + m * 2 ^ m) * δ) := by
      rw [R.sub_eq_add_neg, R.add_comm 1, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [hL] at this
  · have := R.add_le_add hhi (R.le_refl (-1))
    have hR : 1 + ofNat (m + m * 2 ^ m) * δ + -1 = ofNat (m + m * 2 ^ m) * δ := by
      rw [R.add_comm 1, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [hR] at this

/-- Difference of consecutive epsR values: for 2*m <= k, k + 2*m <= n,
    rabs (epsR m n (k - 1) - epsR m n k) <= ofNat 2 * deltaR m n k. -/
theorem rabs_epsR_diff_le {m n k : Nat} (hm : 2 ≤ m) (hk : 2 * m ≤ k) (hkn : k + 2 * m ≤ n) :
    rabs (epsR m n (k - 1) - epsR m n k) ≤ ofNat 2 * deltaR m n k := by
  let δ := deltaR m n k
  have hδ0 : 0 ≤ δ := le_of_lt (deltaR_pos (by omega) (by omega) (by omega))
  have hδ1 : δ ≤ 1 := deltaR_le_one (by omega) hk hkn
  have heps_pos : 0 < epsR m n k := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
  have heps_le1 : epsR m n k ≤ 1 := by
    unfold epsR
    have hd_ge1 : (1 : R) ≤ ofNat (denomNat n k) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ k) (by omega : k < n))
    have hrt1 : (1 : R) ≤ nthRoot m (ofNat (denomNat n k)) := by
      have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
        induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
      have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) (by omega) (nthRoot_nonneg (by omega) (le_of_lt zero_lt_one))
        (le_of_lt zero_lt_one) (by rw [nthRoot_pow (by omega) (le_of_lt zero_lt_one), h1p m])
      rw [← hrt]; exact nthRoot_le_nthRoot (by omega) (le_of_lt zero_lt_one) hd_ge1
    have hpos := nthRoot_pos (m := m) (by omega) (ofNat_pos (denomNat_pos (by omega : 1 ≤ k) (by omega : k < n)))
    have := mul_le_mul_of_nonneg_left hrt1 (le_of_lt (inv_pos hpos))
    rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hpos)] at this
  -- Compare denomNat n k / denomNat n (k - 1) using denomNat_ratio_bounds!
  -- Actually: 1 - δ <= d(k-1)/d(k) <= 1 + δ.
  -- If δ <= 1/2? Wait: what if δ > 1/2? We only know δ <= 1!
  -- Wait: if δ > 1/2, then 2 * δ >= 1, while |epsR(k-1) - epsR(k)| <= max(epsR(k-1), epsR(k)) <= 1 <= 2 * δ!!
  -- OH! WHAT A TRICK!!
  by_cases hhalf : δ ≤ R.inv (ofNat 2)
  · -- Case δ <= 1/2: then 1 - δ >= 1/2, so (1 - δ)^{-1} <= 1 + 2δ!
    have h1mδ_ge : R.inv (ofNat 2) ≤ 1 - δ := by
      have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
      have hhalf_eq : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
        calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
          _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
          _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h2_pos)
      have h1 := add_le_add_left (neg_le_neg hhalf) 1
      have hL : 1 + -R.inv (ofNat 2) = R.inv (ofNat 2) := by
        conv => lhs; rw [← hhalf_eq]
        rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [hL] at h1; exact h1
    have h1mδ_pos : 0 < 1 - δ := lt_of_lt_of_le (inv_pos (ofNat_pos (by decide : 0 < 2))) h1mδ_ge
    -- Let r = nthRoot m (d(k-1)) / nthRoot m (d(k)). Then epsR(k-1) = epsR(k) / r, and 1 - δ <= r <= 1 + δ!
    have hbd := denomNat_ratio_bounds (m := m) (n := n) (k := k) (r := 1) (by omega) hk hkn (by omega)
    have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) (by omega))
    have hdk1_pos : (0 : R) < ofNat (denomNat n (k - 1)) := ofNat_pos (denomNat_pos (by omega) (by omega))
    let q := nthRoot m (ofNat (denomNat n (k - 1))) / nthRoot m (ofNat (denomNat n k))
    have hq_lo : 1 - δ ≤ q := by
      show 1 - δ ≤ nthRoot m (ofNat (denomNat n (k - 1))) / nthRoot m (ofNat (denomNat n k))
      rw [nthRoot_div (by omega) (le_of_lt hdk1_pos) hdk_pos]
      exact le_trans (one_sub_le_nthRoot (by omega) hδ0 hδ1) (nthRoot_le_nthRoot (by omega) (le_of_lt h1mδ_pos) hbd.1)
    have hq_hi : q ≤ 1 + δ := by
      show nthRoot m (ofNat (denomNat n (k - 1))) / nthRoot m (ofNat (denomNat n k)) ≤ 1 + δ
      rw [nthRoot_div (by omega) (le_of_lt hdk1_pos) hdk_pos]
      exact le_trans (nthRoot_le_nthRoot (by omega) (le_of_lt (div_pos hdk1_pos hdk_pos)) hbd.2) (nthRoot_le_one_add (by omega) hδ0)
    have hq_pos : 0 < q := lt_of_lt_of_le h1mδ_pos hq_lo
    -- epsR (k - 1) - epsR k = epsR k * (1 - q) / q!
    have hdiff_eq : epsR m n (k - 1) - epsR m n k = epsR m n k * (1 - q) * R.inv q := by
      unfold epsR
      have hrtk := nthRoot_pos (m := m) (by omega) hdk_pos
      have hrtk1 := nthRoot_pos (m := m) (by omega) hdk1_pos
      have hq_inv : R.inv (nthRoot m (ofNat (denomNat n k))) * R.inv q = R.inv (nthRoot m (ofNat (denomNat n (k - 1)))) := by
        have h1 : q * R.inv (nthRoot m (ofNat (denomNat n (k - 1)))) = R.inv (nthRoot m (ofNat (denomNat n k))) := by
          show (nthRoot m (ofNat (denomNat n (k - 1))) * R.inv (nthRoot m (ofNat (denomNat n k)))) *
            R.inv (nthRoot m (ofNat (denomNat n (k - 1)))) = _
          rw [R.mul_comm (nthRoot m (ofNat (denomNat n (k - 1)))), R.mul_assoc,
              R.mul_inv_cancel (ne_zero_of_pos hrtk1), R.mul_one]
        rw [← h1, R.mul_comm q, R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hq_pos), R.mul_one]
      conv => rhs; rw [R.sub_eq_add_neg, R.mul_add, R.mul_one, R.mul_neg, R.add_mul, R.neg_mul,
          R.mul_assoc (R.inv (nthRoot m (ofNat (denomNat n k)))) q (R.inv q),
          R.mul_inv_cancel (ne_zero_of_pos hq_pos), R.mul_one, hq_inv]
      rfl
    rw [hdiff_eq, rabs_mul, rabs_mul, rabs_of_nonneg (le_of_lt heps_pos), rabs_of_nonneg (le_of_lt (inv_pos hq_pos))]
    have h1q_le : rabs (1 - q) ≤ δ := by
      rw [rabs_le_iff]; constructor
      · have := add_le_add_left (neg_le_neg hq_hi) 1
        have hL : 1 + -(1 + δ) = -δ := by rw [R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hL] at this
      · have := add_le_add_left (neg_le_neg hq_lo) 1
        have hR : 1 + -(1 - δ) = δ := by rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hR] at this
    have hinvq_le2 : R.inv q ≤ ofNat 2 := by
      have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
      have h1 : R.inv (ofNat 2) ≤ q := le_trans h1mδ_ge hq_lo
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt h2_pos) (le_of_lt (inv_pos hq_pos)))
      have p1 : R.inv (ofNat 2) * (ofNat 2 * R.inv q) = R.inv q := by
        rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h2_pos), R.one_mul]
      have p2 : q * (ofNat 2 * R.inv q) = ofNat 2 := by
        rw [R.mul_comm (ofNat 2), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hq_pos), R.one_mul]
      rwa [p1, p2] at h2
    have hprod1 : epsR m n k * rabs (1 - q) ≤ δ := by
      have := mul_le_mul_of_nonneg_right heps_le1 (rabs_nonneg (1 - q))
      rw [R.one_mul] at this; exact le_trans this h1q_le
    have hprod2 := le_trans (mul_le_mul_of_nonneg_right hprod1 (le_of_lt (inv_pos hq_pos)))
      (mul_le_mul_of_nonneg_left hinvq_le2 hδ0)
    rwa [R.mul_comm δ (ofNat 2)] at hprod2
  · -- Case δ > 1/2: then 1 <= 2 * δ, and |epsR(k-1) - epsR(k)| <= 1!
    have h2δ_ge1 : (1 : R) ≤ ofNat 2 * δ := by
      have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
      have hgt : R.inv (ofNat 2) ≤ δ := le_of_lt (not_le.mp hhalf)
      have := mul_le_mul_of_nonneg_left hgt (le_of_lt h2_pos)
      rwa [R.mul_inv_cancel (ne_zero_of_pos h2_pos)] at this
    have heps1_pos : 0 < epsR m n (k - 1) := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
    have heps1_le1 : epsR m n (k - 1) ≤ 1 := by
      unfold epsR
      have hd_ge1 : (1 : R) ≤ ofNat (denomNat n (k - 1)) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ k - 1) (by omega : k - 1 < n))
      have hrt1 : (1 : R) ≤ nthRoot m (ofNat (denomNat n (k - 1))) := by
        have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
        have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) (by omega) (nthRoot_nonneg (by omega) (le_of_lt zero_lt_one))
          (le_of_lt zero_lt_one) (by rw [nthRoot_pow (by omega) (le_of_lt zero_lt_one), h1p m])
        rw [← hrt]; exact nthRoot_le_nthRoot (by omega) (le_of_lt zero_lt_one) hd_ge1
      have hpos := nthRoot_pos (m := m) (by omega) (ofNat_pos (denomNat_pos (by omega : 1 ≤ k - 1) (by omega : k - 1 < n)))
      have := mul_le_mul_of_nonneg_left hrt1 (le_of_lt (inv_pos hpos))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hpos)] at this
    have hdiff_le1 : rabs (epsR m n (k - 1) - epsR m n k) ≤ 1 := by
      rw [rabs_le_iff]; constructor
      · have h1 := R.add_le_add (le_of_lt heps1_pos) (R.le_refl (-epsR m n k))
        rw [R.zero_add] at h1; exact le_trans (neg_le_neg heps_le1) h1
      · have h1 := add_le_add_left (neg_le_neg (le_of_lt heps_pos)) (epsR m n (k - 1))
        rw [R.neg_zero, R.add_zero] at h1; exact le_trans h1 heps1_le1
    exact le_trans hdiff_le1 h2δ_ge1

/-- Modulus bound on the perturbed diagonal eigenvalue:
    |omega^i + eps * diagLam m w i| <= 1 + (μ / m + Δ / 8) * eps
    whenever (|w| / m) * eps <= 1/2 and (|w| / m)^2 * eps <= Δ / 4! -/
theorem diag_eig_modulus_le {m i : Nat} {w : C} {μ Δ eps : R}
    (hm : 1 ≤ m) (hi : i < m)
    (hμ_ge : ∀ j, j < m → (w * cpow (omega m) j).re ≤ μ)
    (hΔ_pos : 0 < Δ) (heps0 : 0 ≤ eps)
    (heps_half : (cabs w / ofNat m) * eps ≤ R.inv (ofNat 2))
    (heps_sq : (cabs w / ofNat m) * (cabs w / ofNat m) * eps ≤ Δ / ofNat 4) :
    cabs (cpow (omega m) i + ofR eps * diagLam m w i) ≤ 1 + (μ / ofNat m + Δ / ofNat 8) * eps := by
  -- Factor out omega^i: omega^i + eps * (w / m) * omega^{2i} = omega^i * (1 + (w * omega^i / m) * eps)
  let α : C := ofR (R.inv (ofNat m)) * (w * cpow (omega m) i)
  have hfac : cpow (omega m) i + ofR eps * diagLam m w i = cpow (omega m) i * (1 + ofR eps * α) := by
    unfold diagLam matB
    rw [C.mul_add, C.mul_one]
    congr 1
    have h2i : cpow (omega m) (2 * i) = cpow (omega m) i * cpow (omega m) i := by
      have : 2 * i = i + i := by omega
      rw [this, cpow_add]
    rw [h2i]
    show ofR eps * (w * (ofR (R.inv (ofNat m)) * (cpow (omega m) i * cpow (omega m) i))) =
      cpow (omega m) i * (ofR eps * (ofR (R.inv (ofNat m)) * (w * cpow (omega m) i)))
    calc ofR eps * (w * (ofR (R.inv (ofNat m)) * (cpow (omega m) i * cpow (omega m) i)))
        = ofR eps * (ofR (R.inv (ofNat m)) * (w * (cpow (omega m) i * cpow (omega m) i))) := by
          congr 1; rw [← C.mul_assoc, C.mul_comm w (ofR (R.inv (ofNat m))), C.mul_assoc]
      _ = ofR eps * (ofR (R.inv (ofNat m)) * (cpow (omega m) i * (w * cpow (omega m) i))) := by
          congr 2; rw [← C.mul_assoc, C.mul_comm w (cpow (omega m) i), C.mul_assoc, C.mul_comm (cpow (omega m) i) w]
      _ = cpow (omega m) i * (ofR eps * (ofR (R.inv (ofNat m)) * (w * cpow (omega m) i))) := by
          rw [← C.mul_assoc (ofR (R.inv (ofNat m))), C.mul_comm (ofR (R.inv (ofNat m))) (cpow (omega m) i),
              C.mul_assoc (cpow (omega m) i), ← C.mul_assoc (ofR eps), C.mul_comm (ofR eps) (cpow (omega m) i),
              C.mul_assoc]
  rw [hfac, cabs_mul, cabs_cpow, cabs_omega]
  have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
    induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
  rw [h1p, R.one_mul]
  -- Now prove cabs (1 + ofR eps * α) <= r := 1 + (μ/m + Δ/8) * eps by squaring both sides!
  let r : R := 1 + (μ / ofNat m + Δ / ofNat 8) * eps
  have hm_pos : (0 : R) < ofNat m := ofNat_pos (by omega)
  have hμ_lo : -(cabs w) ≤ μ := by
    have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
    have hre := (rabs_le_iff.mp (rabs_re_le_cabs w)).1
    exact le_trans hre h0
  have hr_nn : 0 ≤ r := by
    have h1 : -(cabs w / ofNat m) ≤ μ / ofNat m := by
      change -(cabs w * R.inv (ofNat m)) ≤ μ * R.inv (ofNat m)
      rw [← R.neg_mul]; exact mul_le_mul_of_nonneg_right hμ_lo (le_of_lt (inv_pos hm_pos))
    have h2 : -(cabs w / ofNat m) ≤ μ / ofNat m + Δ / ofNat 8 := by
      have hnn := le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 8)))
      have := add_le_add_left hnn (μ / ofNat m); rw [R.add_zero] at this
      exact le_trans h1 this
    have h3 := mul_le_mul_of_nonneg_right h2 heps0
    rw [R.neg_mul] at h3
    have h4 : -R.inv (ofNat 2) ≤ (μ / ofNat m + Δ / ofNat 8) * eps := le_trans (neg_le_neg heps_half) h3
    have h5 := add_le_add_left h4 1
    have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
    have hhalf_eq : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
      calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
        _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h2_pos)
    have hL : 1 + -R.inv (ofNat 2) = R.inv (ofNat 2) := by
      conv => lhs; rw [← hhalf_eq]
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hL] at h5
    exact le_trans (le_of_lt (inv_pos h2_pos)) h5
  -- Compare squares: cabs (1 + ofR eps * α)^2 <= r^2!
  have hsq : cabs (1 + ofR eps * α) * cabs (1 + ofR eps * α) ≤ r * r := by
    rw [cabs_sq]; unfold normSq
    have hre_eq : (1 + ofR eps * α).re = 1 + eps * α.re := by
      show 1 + (eps * α.re - 0 * α.im) = 1 + eps * α.re
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    have him_eq : (1 + ofR eps * α).im = eps * α.im := by
      show 0 + (eps * α.im + 0 * α.re) = eps * α.im
      rw [R.zero_mul, R.add_zero, R.zero_add]
    rw [hre_eq, him_eq]
    have hLHS : (1 + eps * α.re) * (1 + eps * α.re) + (eps * α.im) * (eps * α.im) =
        1 + ofNat 2 * α.re * eps + (cabs α * cabs α) * (eps * eps) := by
      rw [cabs_sq]; unfold normSq
      rw [R.add_mul, R.mul_add, R.mul_add, R.one_mul, R.mul_one, R.one_mul, ofNat_two_eq, R.add_mul, R.one_mul, R.add_mul]
      rw [R.add_mul (α.re * α.re) (α.im * α.im) (eps * eps)]
      have p1 : eps * α.re = α.re * eps := R.mul_comm _ _
      have p2 : eps * α.re * (eps * α.re) = α.re * α.re * (eps * eps) := by
        rw [R.mul_assoc, ← R.mul_assoc α.re eps α.re, R.mul_comm α.re eps, R.mul_assoc eps α.re α.re,
            ← R.mul_assoc, R.mul_comm (eps * eps)]
      have p3 : eps * α.im * (eps * α.im) = α.im * α.im * (eps * eps) := by
        rw [R.mul_assoc, ← R.mul_assoc α.im eps α.im, R.mul_comm α.im eps, R.mul_assoc eps α.im α.im,
            ← R.mul_assoc, R.mul_comm (eps * eps)]
      rw [p2, p3, p1]
      calc 1 + α.re * eps + (α.re * eps + α.re * α.re * (eps * eps)) + α.im * α.im * (eps * eps)
          = (1 + (α.re * eps + α.re * eps) + α.re * α.re * (eps * eps)) + α.im * α.im * (eps * eps) := by
            rw [← R.add_assoc (1 + α.re * eps), R.add_assoc 1 (α.re * eps)]
        _ = 1 + (α.re * eps + α.re * eps) + (α.re * α.re * (eps * eps) + α.im * α.im * (eps * eps)) := R.add_assoc _ _ _
    have hRHS : r * r = 1 + ofNat 2 * (μ / ofNat m) * eps + (Δ / ofNat 4) * eps +
        ((μ / ofNat m + Δ / ofNat 8) * eps) * ((μ / ofNat m + Δ / ofNat 8) * eps) := by
      show (1 + (μ / ofNat m + Δ / ofNat 8) * eps) * (1 + (μ / ofNat m + Δ / ofNat 8) * eps) = _
      rw [R.add_mul, R.mul_add, R.mul_add, R.one_mul, R.mul_one, R.one_mul]
      have h2d8 : ofNat 2 * (Δ / ofNat 8) = Δ / ofNat 4 := by
        have h8 : ofNat 8 = ofNat 2 * ofNat 4 := by rw [← ofNat_mul]
        have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
        have h4ne : ofNat 4 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 4))
        change ofNat 2 * (Δ * R.inv (ofNat 8)) = Δ * R.inv (ofNat 4)
        rw [h8, inv_mul_eq h2ne h4ne, R.mul_comm Δ, ← R.mul_assoc, R.mul_comm (R.inv (ofNat 4)),
            ← R.mul_assoc, R.mul_inv_cancel h2ne, R.one_mul, R.mul_comm]
      have hlin : (μ / ofNat m + Δ / ofNat 8) * eps + (μ / ofNat m + Δ / ofNat 8) * eps =
          ofNat 2 * (μ / ofNat m) * eps + (Δ / ofNat 4) * eps := by
        have h2x : ∀ x : R, x + x = ofNat 2 * x := fun x => by rw [ofNat_two_eq, R.add_mul, R.one_mul]
        rw [h2x, ← R.mul_assoc, R.mul_add, h2d8, R.add_mul]
      rw [← R.add_assoc, R.add_assoc 1, hlin, ← R.add_assoc]
    rw [hLHS, hRHS]
    -- Compare term by term:
    -- 1. α.re <= μ / m
    have hα_re : α.re ≤ μ / ofNat m := by
      show R.inv (ofNat m) * (w * cpow (omega m) i).re - 0 * (w * cpow (omega m) i).im ≤ μ * R.inv (ofNat m)
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.mul_comm]
      exact mul_le_mul_of_nonneg_right (hμ_ge i hi) (le_of_lt (inv_pos hm_pos))
    -- 2. cabs α = cabs w / ofNat m
    have hα_abs : cabs α = cabs w / ofNat m := by
      show cabs (ofR (R.inv (ofNat m)) * (w * cpow (omega m) i)) = cabs w * R.inv (ofNat m)
      rw [cabs_mul, cabs_mul, cabs_ofR_nonneg (le_of_lt (inv_pos hm_pos)), cabs_cpow, cabs_omega, h1p i, R.mul_one, R.mul_comm]
    have ht1 : ofNat 2 * α.re * eps ≤ ofNat 2 * (μ / ofNat m) * eps :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_re (le_of_lt (ofNat_pos (by decide : 0 < 2)))) heps0
    have ht2 : cabs α * cabs α * (eps * eps) ≤ (Δ / ofNat 4) * eps := by
      rw [hα_abs, ← R.mul_assoc]
      exact mul_le_mul_of_nonneg_right heps_sq heps0
    have hsq_nn : 0 ≤ ((μ / ofNat m + Δ / ofNat 8) * eps) * ((μ / ofNat m + Δ / ofNat 8) * eps) :=
      sq_nonneg _
    have hsum1 := R.add_le_add (add_le_add_left ht1 1) ht2
    have hsum2 := add_le_add_left hsq_nn (1 + ofNat 2 * (μ / ofNat m) * eps + (Δ / ofNat 4) * eps)
    rw [R.add_zero] at hsum2
    exact le_trans hsum1 hsum2
  -- Deduce cabs <= r from cabs^2 <= r^2 and 0 <= cabs, 0 <= r
  rw [← not_lt]; intro hlt
  have h1 := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt hr_nn hlt)
  rw [R.mul_comm _ r] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hr_nn
  exact lt_irrefl _ (lt_of_le_of_lt hsq (lt_of_le_of_lt h2 h1))


/-! ## Section 5c: Companion Vector Recurrence, W_k Perturbation Bound, and Upper Bound on |P_mn| -/

/-- Companion vector V_k(r) = cVal m n z ζ (k - r) for r = 0..m-1. -/
noncomputable def compVec (m n : Nat) (z : Nat → C) (ζ : C) (k r : Nat) : C :=
  cVal m n z ζ (k - r)

/-- Exact rescaled recurrence for cVal m n z ζ k (for m <= k < n):
    cVal k = sum_{i=0}^{m-1} (z i * ζ^{-(i+1)} * ofR (R_{i+1}(k))) * cVal (k - (i + 1)),
    where R_s(k) = (1 / d_k) * prod_{j=k-s+1}^k d_j^{1/m}. -/
noncomputable def ratioR (m n k s : Nat) : R :=
  R.inv (ofNat (denomNat n k)) * rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k + 1 - s) s

theorem scaleC_ratio_eq {m n k s : Nat} {ζ : C} (hm : 1 ≤ m) (hζ : ζ ≠ 0)
    (hsk : s ≤ k) (hkn : k < n) :
    scaleC m n ζ k * ofR (R.inv (ofNat (denomNat n k))) =
      (cpow (C.inv ζ) s * ofR (ratioR m n k s)) * scaleC m n ζ (k - s) := by
  unfold scaleC ratioR
  have hk_eq : k = (k - s) + s := by omega
  have hcpow : cpow (C.inv ζ) k = cpow (C.inv ζ) s * cpow (C.inv ζ) (k - s) := by
    conv => lhs; rw [hk_eq]
    rw [cpow_add, C.mul_comm]
  have hprod : rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 k =
      rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (k - s) *
      rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k + 1 - s) s := by
    have h1 : 1 + (k - s) = k + 1 - s := by omega
    conv => lhs; rw [hk_eq]
    rw [rprod_split, h1]
  rw [hcpow, hprod, ofR_mul_eq, ofR_mul_eq]
  -- Pure AC rearrangement in C
  let a := cpow (C.inv ζ) s
  let b := cpow (C.inv ζ) (k - s)
  let p := ofR (rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (k - s))
  let q := ofR (rprod (fun j => nthRoot m (ofNat (denomNat n j))) (k + 1 - s) s)
  let d := ofR (R.inv (ofNat (denomNat n k)))
  calc a * b * (p * q) * d
      = (a * (d * q)) * (b * p) := by
        rw [C.mul_assoc (a * b), C.mul_comm (p * q) d, ← C.mul_assoc (a * b),
            C.mul_assoc a b d, C.mul_comm b d, ← C.mul_assoc a d b,
            C.mul_assoc (a * d) b (p * q), C.mul_comm p q, ← C.mul_assoc b q p,
            C.mul_comm b q, C.mul_assoc q b p, ← C.mul_assoc (a * d) q (b * p),
            C.mul_assoc a d q]

/-- Rewrite ratioR m n k s = (epsR m n k)^{m - s} * prod_{j=k+1-s}^k (d_j^{1/m} / d_k^{1/m})! -/
theorem ratioR_eq_epsR_mul_prod {m n k s : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) (hsk : s ≤ k) (hkn : k < n) (hsm : s ≤ m) :
    ratioR m n k s =
      rpow (epsR m n k) (m - s) *
      rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - s) s := by
  unfold ratioR epsR
  have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos hk hkn)
  have hrtk_pos : 0 < nthRoot m (ofNat (denomNat n k)) := nthRoot_pos hm hdk_pos
  have hinv_m : R.inv (ofNat (denomNat n k)) = rpow (R.inv (nthRoot m (ofNat (denomNat n k)))) m := by
    have hinv_p : ∀ (x : R) (p : Nat), 0 < x → rpow (R.inv x) p = R.inv (rpow x p) := fun x p hx => by
      induction p with
      | zero =>
        rw [rpow_zero, rpow_zero]
        calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
          _ = R.inv 1 := R.one_mul _
      | succ p ihp =>
        rw [rpow_succ, ihp, rpow_succ, inv_mul_eq (ne_zero_of_pos (rpow_pos hx p)) (ne_zero_of_pos hx), R.mul_comm]
    rw [hinv_p _ m hrtk_pos, nthRoot_pow hm (le_of_lt hdk_pos)]
  have hm_eq : m = (m - s) + s := by omega
  have hsplit : ∀ x : R, rpow x m = rpow x (m - s) * rpow x s := fun x => by
    conv => lhs; rw [hm_eq]
    exact rpow_add x (m - s) s
  rw [hinv_m, hsplit, R.mul_assoc]
  congr 1
  rw [← rprod_const (R.inv (nthRoot m (ofNat (denomNat n k)))) (k + 1 - s) s,
      R.mul_comm, ← rprod_mul]
  rfl

/-- Exact recurrence for cVal m n z ζ k when m <= k < n. -/
theorem cVal_recurrence {m n k : Nat} {z : Nat → C} {ζ : C}
    (hm : 1 ≤ m) (hζ : ζ ≠ 0) (hmk : m ≤ k) (hkn : k < n) :
    cVal m n z ζ k =
      csum (fun i => (z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1))) m := by
  unfold cVal
  have hk_eq : k = (k - 1) + 1 := by omega
  have hdp : dpVal m n z k = ofR (R.inv (ofNat (denomNat n k))) *
      csum (fun i => z i * dpVal m n z (k - (i + 1))) m := by
    conv => lhs; rw [hk_eq]; unfold dpVal
    rw [← hk_eq]
    have h1 : k < n ∧ 1 ≤ k := ⟨hkn, by omega⟩
    simp only [h1, ↓reduceIte]
    congr 1
    have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
      intro a b K hab; induction K with
      | zero => rfl
      | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
    apply hcong; intro i hi
    have hle : i + 1 ≤ k := by omega
    simp only [hle, ↓reduceIte]
  rw [hdp, ← C.mul_assoc, csum_mul_left]
  have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
    intro a b K hab; induction K with
    | zero => rfl
    | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
  apply hcong; intro i hi
  rw [scaleC_ratio_eq hm hζ (by omega : i + 1 ≤ k) hkn]
  -- Rearrange: (ζ^{-(i+1)} * ratioR) * scaleC(k-(i+1)) * (z i * dpVal(k-(i+1))) =
  --   (z i * ζ^{-(i+1)} * ratioR) * (scaleC(k-(i+1)) * dpVal(k-(i+1)))
  let a := cpow (C.inv ζ) (i + 1)
  let r := ofR (ratioR m n k (i + 1))
  let sc := scaleC m n ζ (k - (i + 1))
  let dp := dpVal m n z (k - (i + 1))
  calc a * r * sc * (z i * dp)
      = (a * r) * (sc * (z i * dp)) := C.mul_assoc _ _ _
    _ = (a * r) * (z i * (sc * dp)) := by
        congr 1; rw [← C.mul_assoc, C.mul_comm sc (z i), C.mul_assoc]
    _ = ((a * r) * z i) * (sc * dp) := (C.mul_assoc _ _ _).symm
    _ = (z i * a * r) * (sc * dp) := by
        congr 1; rw [C.mul_comm (a * r) (z i), ← C.mul_assoc]

/-- Error term of cVal recurrence relative to the 2-term model:
    cVal k - (cVal (k - m) + w * epsR k * cVal (k - (m - 1))). -/
noncomputable def cValErr (m n : Nat) (z : Nat → C) (ζ w : C) (k : Nat) : C :=
  cVal m n z ζ k - (cVal m n z ζ (k - m) + w * ofR (epsR m n k) * cVal m n z ζ (k - (m - 1)))

/-- Bound on cValErr m n z ζ w k for 2*m <= k and k + 2*m <= n! -/
theorem cabs_cValErr_le {m n k : Nat} {z : Nat → C} {ζ w : C}
    (hm : 3 ≤ m) (hζ : ζ ≠ 0) (hζm : cpow ζ m = z (m - 1))
    (hw_mul : w * cpow ζ (m - 1) = z (m - 2))
    (hk : 2 * m ≤ k) (hkn : k + 2 * m ≤ n) :
    cabs (cValErr m n z ζ w k) ≤
      (ofNat (m + m * 2 ^ m) * (1 + cabs w) * deltaR m n k +
       rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m) * (epsR m n k * epsR m n k)) *
      vecNorm m (compVec m n z ζ (k - 1)) := by
  unfold cValErr
  rw [cVal_recurrence (by omega) hζ (by omega) (by omega)]
  -- Split csum over m = (m - 2) + 1 + 1 into:
  --   i < m - 2 (tail), i = m - 2 (w * epsR term), i = m - 1 (leading term)!
  have hm_eq1 : m = (m - 1) + 1 := by omega
  have hm_eq2 : m - 1 = (m - 2) + 1 := by omega
  have hcsum_split : ∀ f : Nat → C, csum f m = csum f (m - 2) + f (m - 2) + f (m - 1) := fun f => by
    have hstep : ∀ L : Nat, csum f (L + 1) = csum f L + f L := fun _ => rfl
    calc csum f m = csum f ((m - 1) + 1) := by rw [← hm_eq1]
      _ = csum f (m - 1) + f (m - 1) := hstep (m - 1)
      _ = csum f ((m - 2) + 1) + f (m - 1) := by rw [← hm_eq2]
      _ = csum f (m - 2) + f (m - 2) + f (m - 1) := by rw [hstep (m - 2)]
  rw [hcsum_split]
  -- Simplify z(m-1) * ζ^{-m} = 1 and z(m-2) * ζ^{-(m-1)} = w!
  have hinv_p : ∀ p : Nat, cpow (C.inv ζ) p * cpow ζ p = 1 := fun p => by
    induction p with
    | zero => simp [cpow, C.one_mul]
    | succ p ih =>
      show (cpow (C.inv ζ) p * C.inv ζ) * (cpow ζ p * ζ) = 1
      calc (cpow (C.inv ζ) p * C.inv ζ) * (cpow ζ p * ζ)
          = (cpow (C.inv ζ) p * cpow ζ p) * (C.inv ζ * ζ) := by
            rw [C.mul_assoc, ← C.mul_assoc (C.inv ζ) (cpow ζ p) ζ, C.mul_comm (C.inv ζ) (cpow ζ p),
                C.mul_assoc (cpow ζ p) (C.inv ζ) ζ, ← C.mul_assoc]
        _ = 1 * 1 := by rw [ih, C.mul_comm (C.inv ζ) ζ, C.mul_inv_cancel hζ]
        _ = 1 := C.one_mul 1
  have hzm_eq : z (m - 1) * cpow (C.inv ζ) (m - 1 + 1) = 1 := by
    have : m - 1 + 1 = m := by omega
    rw [this, ← hζm, C.mul_comm, hinv_p m]
  have hzm1_eq : z (m - 2) * cpow (C.inv ζ) (m - 2 + 1) = w := by
    have : m - 2 + 1 = m - 1 := by omega
    rw [this, ← hw_mul, C.mul_assoc, C.mul_comm (cpow ζ (m - 1)), hinv_p (m - 1), C.mul_one]
  rw [hzm_eq, C.one_mul, hzm1_eq]
  have hk_m : k - (m - 1 + 1) = k - m := by omega
  have hk_m1 : k - (m - 2 + 1) = k - (m - 1) := by omega
  have hm_m : m - 1 + 1 = m := by omega
  have hm_m1 : m - 2 + 1 = m - 1 := by omega
  rw [hk_m, hk_m1, hm_m, hm_m1]
  -- Rearrange LHS = tail + (w * (ratioR(m-1) - epsR)) * cVal(k-(m-1)) + (ratioR(m) - 1) * cVal(k-m)!
  let S_tail := csum (fun i => (z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1))) (m - 2)
  let T1 := (ofR (ratioR m n k m) - 1) * cVal m n z ζ (k - m)
  let T2 := w * (ofR (ratioR m n k (m - 1)) - ofR (epsR m n k)) * cVal m n z ζ (k - (m - 1))
  have hrearr : S_tail + w * ofR (ratioR m n k (m - 1)) * cVal m n z ζ (k - (m - 1)) +
      ofR (ratioR m n k m) * cVal m n z ζ (k - m) -
      (cVal m n z ζ (k - m) + w * ofR (epsR m n k) * cVal m n z ζ (k - (m - 1))) =
      S_tail + T1 + T2 := by
    show _ = S_tail + (ofR (ratioR m n k m) - 1) * cVal m n z ζ (k - m) +
      w * (ofR (ratioR m n k (m - 1)) - ofR (epsR m n k)) * cVal m n z ζ (k - (m - 1))
    -- Expand both sides via distributivity in C
    have hT1 : (ofR (ratioR m n k m) - 1) * cVal m n z ζ (k - m) =
        ofR (ratioR m n k m) * cVal m n z ζ (k - m) - cVal m n z ζ (k - m) := by
      rw [C.sub_eq_add_neg, C.add_mul, c_neg_mul, C.one_mul]; rfl
    have c_mul_neg : ∀ x y : C, x * (-y) = -(x * y) := fun x y => by
      rw [C.mul_comm, c_neg_mul, C.mul_comm]
    have c_neg_add : ∀ x y : C, -(x + y) = -x + -y := fun x y => by
      apply C.ext <;> exact R.neg_add _ _
    have hT2 : w * (ofR (ratioR m n k (m - 1)) - ofR (epsR m n k)) * cVal m n z ζ (k - (m - 1)) =
        w * ofR (ratioR m n k (m - 1)) * cVal m n z ζ (k - (m - 1)) -
        w * ofR (epsR m n k) * cVal m n z ζ (k - (m - 1)) := by
      rw [C.sub_eq_add_neg, C.mul_add, C.add_mul, c_mul_neg, c_neg_mul]; rfl
    rw [hT1, hT2]
    let a := ofR (ratioR m n k m) * cVal m n z ζ (k - m)
    let b := cVal m n z ζ (k - m)
    let c := w * ofR (ratioR m n k (m - 1)) * cVal m n z ζ (k - (m - 1))
    let d := w * ofR (epsR m n k) * cVal m n z ζ (k - (m - 1))
    show S_tail + c + a - (b + d) = S_tail + (a - b) + (c - d)
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, c_neg_add]
    calc S_tail + c + a + (-b + -d)
        = S_tail + (c + a + (-b + -d)) := by rw [C.add_assoc, C.add_assoc, ← C.add_assoc c a]
      _ = S_tail + ((a + -b) + (c + -d)) := by
          congr 1
          calc c + a + (-b + -d)
              = (a + c) + (-b + -d) := by rw [C.add_comm c a]
            _ = a + (c + (-b + -d)) := C.add_assoc _ _ _
            _ = a + ((-b + c) + -d) := by rw [← C.add_assoc c (-b), C.add_comm c (-b)]
            _ = a + (-b + (c + -d)) := by rw [C.add_assoc (-b) c (-d)]
            _ = (a + -b) + (c + -d) := (C.add_assoc _ _ _).symm
      _ = S_tail + (a + -b) + (c + -d) := (C.add_assoc _ _ _).symm
  rw [hrearr]
  -- Bound |T1|, |T2|, and |S_tail| individually!
  have hVN_nn := vecNorm_nonneg (by omega : 1 ≤ m) (compVec m n z ζ (k - 1))
  have hcVal_le : ∀ s : Nat, 1 ≤ s → s ≤ m → cabs (cVal m n z ζ (k - s)) ≤ vecNorm m (compVec m n z ζ (k - 1)) := by
    intro s hs1 hsm
    have hEq : k - s = (k - 1) - (s - 1) := by omega
    rw [hEq]
    exact cabs_le_vecNorm (by omega : s - 1 < m) (compVec m n z ζ (k - 1))
  have hT1_le : cabs T1 ≤ ofNat (m + m * 2 ^ m) * deltaR m n k * vecNorm m (compVec m n z ζ (k - 1)) := by
    show cabs ((ofR (ratioR m n k m) - 1) * cVal m n z ζ (k - m)) ≤ _
    rw [cabs_mul]
    have hrm : ratioR m n k m =
        rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - m) m := by
      rw [ratioR_eq_epsR_mul_prod (by omega) (by omega) (by omega) (by omega) (Nat.le_refl m), Nat.sub_self, rpow_zero, R.one_mul]
    have hdiff : ofR (ratioR m n k m) - 1 = ofR (ratioR m n k m - 1) := by
      apply C.ext
      · rfl
      · show (0 : R) - 0 = 0; rw [R.sub_self]
    rw [hdiff, cabs_ofR, hrm]
    have h1 := nthRoot_ratio_prod_approx (by omega : 1 ≤ m) hk hkn (by omega : 1 ≤ m) (Nat.le_refl m)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (cabs_nonneg _))
      (mul_le_mul_of_nonneg_left (hcVal_le m (by omega) (Nat.le_refl m))
        (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) (le_of_lt (deltaR_pos (by omega) (by omega) (by omega)))))
  have hT2_le : cabs T2 ≤ ofNat (m + m * 2 ^ m) * cabs w * deltaR m n k * vecNorm m (compVec m n z ζ (k - 1)) := by
    show cabs (w * (ofR (ratioR m n k (m - 1)) - ofR (epsR m n k)) * cVal m n z ζ (k - (m - 1))) ≤ _
    rw [cabs_mul, cabs_mul]
    have hrm1 : ratioR m n k (m - 1) = epsR m n k *
        rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (m - 1)) (m - 1) := by
      rw [ratioR_eq_epsR_mul_prod (by omega) (by omega) (by omega) (by omega) (by omega)]
      have : m - (m - 1) = 1 := by omega
      rw [this, rpow_succ, rpow_zero, R.one_mul]
    have hdiff : ofR (ratioR m n k (m - 1)) - ofR (epsR m n k) =
        ofR (epsR m n k * (rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (m - 1)) (m - 1) - 1)) := by
      apply C.ext
      · show ratioR m n k (m - 1) - epsR m n k =
          epsR m n k * (rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (m - 1)) (m - 1) - 1)
        rw [hrm1, R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_neg, R.mul_one]
      · show (0 : R) - 0 = 0; rw [R.sub_self]
    rw [hdiff, cabs_ofR, rabs_mul]
    have heps_pos : 0 < epsR m n k := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
    have heps_le1 : epsR m n k ≤ 1 := by
      unfold epsR
      have hd_ge1 : (1 : R) ≤ ofNat (denomNat n k) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ k) (by omega : k < n))
      have hrt1 : (1 : R) ≤ nthRoot m (ofNat (denomNat n k)) := by
        have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
        have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) (by omega) (nthRoot_nonneg (by omega) (le_of_lt zero_lt_one))
          (le_of_lt zero_lt_one) (by rw [nthRoot_pow (by omega) (le_of_lt zero_lt_one), h1p m])
        rw [← hrt]; exact nthRoot_le_nthRoot (by omega) (le_of_lt zero_lt_one) hd_ge1
      have hpos := nthRoot_pos (m := m) (by omega) (ofNat_pos (denomNat_pos (by omega : 1 ≤ k) (by omega : k < n)))
      have := mul_le_mul_of_nonneg_left hrt1 (le_of_lt (inv_pos hpos))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hpos)] at this
    rw [rabs_of_nonneg (le_of_lt heps_pos)]
    have h1 := nthRoot_ratio_prod_approx (by omega : 1 ≤ m) hk hkn (by omega : 1 ≤ m - 1) (by omega)
    have h2 : epsR m n k * rabs (rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (m - 1)) (m - 1) - 1) ≤
        ofNat (m + m * 2 ^ m) * deltaR m n k := by
      have ha := mul_le_mul_of_nonneg_right heps_le1 (rabs_nonneg (rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (m - 1)) (m - 1) - 1))
      rw [R.one_mul] at ha; exact le_trans ha h1
    have h3 : cabs w * (ofNat (m + m * 2 ^ m) * deltaR m n k) = ofNat (m + m * 2 ^ m) * cabs w * deltaR m n k := by
      rw [← R.mul_assoc, R.mul_comm (cabs w)]
    have h4 := mul_le_mul_of_nonneg_left h2 (cabs_nonneg w)
    rw [h3] at h4
    exact le_trans (mul_le_mul_of_nonneg_right h4 (cabs_nonneg _))
      (mul_le_mul_of_nonneg_left (hcVal_le (m - 1) (by omega) (by omega))
        (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) (cabs_nonneg w))
          (le_of_lt (deltaR_pos (by omega) (by omega) (by omega)))))
  have hTail_le : cabs S_tail ≤
      rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m) * (epsR m n k * epsR m n k) *
      vecNorm m (compVec m n z ζ (k - 1)) := by
    have h1 := cabs_csum_le (fun i => (z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1))) (m - 2)
    -- Bound each term i < m - 2: ratioR m n k (i + 1) <= 2^m * epsR^2!
    have heps_pos : 0 < epsR m n k := inv_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
    have heps_le1 : epsR m n k ≤ 1 := by
      unfold epsR
      have hd_ge1 : (1 : R) ≤ ofNat (denomNat n k) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ k) (by omega : k < n))
      have hrt1 : (1 : R) ≤ nthRoot m (ofNat (denomNat n k)) := by
        have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
        have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) (by omega) (nthRoot_nonneg (by omega) (le_of_lt zero_lt_one))
          (le_of_lt zero_lt_one) (by rw [nthRoot_pow (by omega) (le_of_lt zero_lt_one), h1p m])
        rw [← hrt]; exact nthRoot_le_nthRoot (by omega) (le_of_lt zero_lt_one) hd_ge1
      have hpos := nthRoot_pos (m := m) (by omega) (ofNat_pos (denomNat_pos (by omega : 1 ≤ k) (by omega : k < n)))
      have := mul_le_mul_of_nonneg_left hrt1 (le_of_lt (inv_pos hpos))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hpos)] at this
    have hratio_le : ∀ i : Nat, i < m - 2 → ratioR m n k (i + 1) ≤ ofNat (2 ^ m) * (epsR m n k * epsR m n k) := by
      intro i hi
      rw [ratioR_eq_epsR_mul_prod (by omega) (by omega) (by omega) (by omega) (by omega)]
      have heps_pow : rpow (epsR m n k) (m - (i + 1)) ≤ epsR m n k * epsR m n k := by
        have hge2 : 2 ≤ m - (i + 1) := by omega
        have aux : ∀ p : Nat, 2 ≤ p → rpow (epsR m n k) p ≤ epsR m n k * epsR m n k := fun p hp => by
          induction p with
          | zero => omega
          | succ p ihp =>
            by_cases hp2 : p = 1
            · subst hp2; rw [rpow_succ, rpow_succ, rpow_zero, R.one_mul]; exact R.le_refl _
            · rw [rpow_succ]
              have h1 := mul_le_mul_of_nonneg_left heps_le1 (rpow_nonneg (le_of_lt heps_pos) p)
              rw [R.mul_one] at h1; exact le_trans h1 (ihp (by omega))
        exact aux (m - (i + 1)) hge2
      have hprod_le : rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (i + 1)) (i + 1) ≤ ofNat (2 ^ m) := by
        have h2pow : rpow (ofNat 2) m = ofNat (2 ^ m) := by
          clear h1 hT1_le hT2_le hrearr hzm_eq hzm1_eq hm_eq1 hm_eq2 hcsum_split hcVal_le
          have aux : ∀ p : Nat, rpow (ofNat 2) p = ofNat (2 ^ p) := fun p => by
            induction p with
            | zero => rfl
            | succ p ihp => rw [rpow_succ, ihp, ← ofNat_mul, Nat.pow_succ]
          exact aux m
        rw [← h2pow]
        have hp1 := rprod_le_rprod
          (f := fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k)))
          (g := fun _ => ofNat 2) (k + 1 - (i + 1)) (i + 1)
          (fun j hj1 hj2 => le_of_lt (div_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
            (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))))
          (fun j hj1 hj2 => by
            have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) (by omega))
            have hdj_nn : (0 : R) ≤ ofNat (denomNat n j) := le_of_lt (ofNat_pos (denomNat_pos (by omega) (by omega)))
            rw [nthRoot_div (by omega) hdj_nn hdk_pos]
            have hj_eq : j = k - (k - j) := by omega
            have hbd := denomNat_ratio_bounds (m := m) (n := n) (k := k) (r := k - j) (by omega) hk hkn (by omega)
            rw [← hj_eq] at hbd
            have hδ1 := deltaR_le_one (by omega : 1 ≤ m) hk hkn
            have hle2 : 1 + deltaR m n k ≤ ofNat 2 := by
              rw [ofNat_two_eq]; exact add_le_add_left hδ1 1
            exact le_trans (nthRoot_le_nthRoot (by omega) (mul_nonneg hdj_nn (le_of_lt (inv_pos hdk_pos))) hbd.2)
              (le_trans (nthRoot_le_one_add (by omega) (le_of_lt (deltaR_pos (by omega) (by omega) (by omega)))) hle2))
        rw [rprod_const] at hp1
        have hmono : rpow (ofNat 2) (i + 1) ≤ rpow (ofNat 2) m := by
          have h2ge1 : (1 : R) ≤ ofNat 2 := ofRat_le_iff.mpr (by exact_mod_cast (by decide : 1 ≤ 2))
          have aux : ∀ a b : Nat, a ≤ b → rpow (ofNat 2) a ≤ rpow (ofNat 2) b := fun a b hab => by
            induction hab with
            | refl => exact R.le_refl _
            | @step b _ ihb =>
              rw [rpow_succ]; have := mul_le_mul_of_nonneg_left h2ge1 (rpow_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) b)
              rw [R.mul_one] at this; exact le_trans ihb this
          exact aux (i + 1) m (by omega)
        exact le_trans hp1 hmono
      have hnn_p : 0 ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (i + 1)) (i + 1) :=
        le_of_lt (rprod_pos (fun j hj1 hj2 => div_pos (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))
          (nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))))
      have hmul := le_trans (mul_le_mul_of_nonneg_right heps_pow hnn_p)
        (mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (le_of_lt heps_pos) (le_of_lt heps_pos)))
      rwa [R.mul_comm (epsR m n k * epsR m n k) (ofNat (2 ^ m))] at hmul
    have hsum_le : rsum (fun i => cabs ((z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1)))) (m - 2) ≤
        rsum (fun i => (cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) * (ofNat (2 ^ m) * (epsR m n k * epsR m n k) * vecNorm m (compVec m n z ζ (k - 1)))) (m - 2) := by
      have aux : ∀ K : Nat, K ≤ m - 2 →
          rsum (fun i => cabs ((z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1)))) K ≤
          rsum (fun i => (cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) * (ofNat (2 ^ m) * (epsR m n k * epsR m n k) * vecNorm m (compVec m n z ζ (k - 1)))) K := by
        intro K hKm; induction K with
        | zero => exact R.le_refl 0
        | succ K ihK =>
          unfold rsum; apply R.add_le_add (ihK (by omega))
          rw [cabs_mul, cabs_mul, cabs_mul, cabs_cpow, cabs_inv_eq hζ]
          have hr_nn : 0 ≤ ratioR m n k (K + 1) := by
            unfold ratioR
            exact mul_nonneg (le_of_lt (inv_pos (ofNat_pos (denomNat_pos (by omega) (by omega)))))
              (le_of_lt (rprod_pos (fun j hj1 hj2 => nthRoot_pos (by omega) (ofNat_pos (denomNat_pos (by omega) (by omega))))))
          rw [cabs_ofR_nonneg hr_nn, R.mul_assoc (cabs (z K) * rpow (R.inv (cabs ζ)) (K + 1))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (cabs_nonneg _) (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ))) (K + 1)))
          exact le_trans (mul_le_mul_of_nonneg_right (hratio_le K (by omega)) (cabs_nonneg _))
            (mul_le_mul_of_nonneg_left (hcVal_le (K + 1) (by omega) (by omega))
              (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) (mul_nonneg (le_of_lt heps_pos) (le_of_lt heps_pos))))
      exact aux (m - 2) (Nat.le_refl _)
    have hpull : rsum (fun i => (cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) * (ofNat (2 ^ m) * (epsR m n k * epsR m n k) * vecNorm m (compVec m n z ζ (k - 1)))) (m - 2) =
        rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m) * (epsR m n k * epsR m n k) * vecNorm m (compVec m n z ζ (k - 1)) := by
      have aux : ∀ (f : Nat → R) (c : R) (N : Nat), rsum (fun j => f j * c) N = rsum f N * c := by
        intro f c N; induction N with
        | zero => unfold rsum; rw [R.zero_mul]
        | succ N ih => unfold rsum; rw [ih, R.add_mul]
      rw [aux, ← R.mul_assoc, ← R.mul_assoc]
    rw [hpull] at hsum_le
    exact le_trans h1 hsum_le
  -- Combine |S_tail + T1 + T2| <= |S_tail| + |T1| + |T2|!
  have htri : cabs (S_tail + T1 + T2) ≤ cabs S_tail + cabs T1 + cabs T2 :=
    le_trans (cabs_add_le _ _) (R.add_le_add (cabs_add_le _ _) (R.le_refl _))
  have hsum := R.add_le_add (R.add_le_add hTail_le hT1_le) hT2_le
  have hRHS_eq : rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m) * (epsR m n k * epsR m n k) *
        vecNorm m (compVec m n z ζ (k - 1)) +
      ofNat (m + m * 2 ^ m) * deltaR m n k * vecNorm m (compVec m n z ζ (k - 1)) +
      ofNat (m + m * 2 ^ m) * cabs w * deltaR m n k * vecNorm m (compVec m n z ζ (k - 1)) =
      (ofNat (m + m * 2 ^ m) * (1 + cabs w) * deltaR m n k +
       rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m) * (epsR m n k * epsR m n k)) *
      vecNorm m (compVec m n z ζ (k - 1)) := by
    rw [R.add_mul, R.mul_add (ofNat (m + m * 2 ^ m)) 1 (cabs w), R.mul_one, R.add_mul, R.add_mul,
        R.add_comm (ofNat (m + m * 2 ^ m) * deltaR m n k * vecNorm m (compVec m n z ζ (k - 1)) + _),
        ← R.add_assoc]
  rw [hRHS_eq] at hsum
  exact le_trans htri hsum

/-- Transformed vector U_k = dftInv m (compVec k). -/
noncomputable def U_vec (m n : Nat) (z : Nat → C) (ζ : C) (k : Nat) : Nat → C :=
  dftInv m (compVec m n z ζ k)

/-- Perturbed vector W_k = (I - epsR k * A) U_k. -/
noncomputable def W_vec (m n : Nat) (z : Nat → C) (ζ w : C) (k : Nat) (i : Nat) : C :=
  U_vec m n z ζ k i - ofR (epsR m n k) * matVec m (matA m w) (U_vec m n z ζ k) i

/-- Exact step equation for U_k in terms of U_{k-1} and cValErr k!
    U_k i = omega^i * U_{k-1} i + w * epsR k * (B U_{k-1}) i + (1/m) * cValErr k. -/
theorem U_vec_step {m n k : Nat} {z : Nat → C} {ζ w : C}
    (hm : 3 ≤ m) (hmk : m ≤ k) (hkn : k < n) (i : Nat) :
    U_vec m n z ζ k i =
      cpow (omega m) i * U_vec m n z ζ (k - 1) i +
      ofR (epsR m n k) * (w * matVec m (matB m) (U_vec m n z ζ (k - 1)) i) +
      ofR (R.inv (ofNat m)) * cValErr m n z ζ w k := by
  -- Express compVec k as compShift (compVec (k-1)) + e_0(w * epsR k * compVec(k-1)(m-2) + cValErr k)!
  have hcomp_eq : ∀ r : Nat, r < m →
      compVec m n z ζ k r = compShift m (compVec m n z ζ (k - 1)) r +
        (if r = 0 then w * ofR (epsR m n k) * compVec m n z ζ (k - 1) (m - 2) + cValErr m n z ζ w k else 0) := by
    intro r hr
    cases r with
    | zero =>
      simp only [compVec, compShift, ↓reduceIte, Nat.sub_zero]
      unfold cValErr
      have h1 : k - 1 - (m - 1) = k - m := by omega
      have h2 : k - 1 - (m - 2) = k - (m - 1) := by omega
      rw [h1, h2]
      let a := cVal m n z ζ k
      let b := cVal m n z ζ (k - m)
      let c := w * ofR (epsR m n k) * cVal m n z ζ (k - (m - 1))
      show a = b + (c + (a - (b + c)))
      rw [C.sub_eq_add_neg, ← C.add_assoc b c, C.add_comm (b + c) (a + -(b + c)),
          C.add_assoc a (-(b + c)) (b + c), c_neg_add_cancel, C.add_zero]
    | succ r =>
      simp only [compVec, compShift, Nat.succ_ne_zero, ↓reduceIte, C.add_zero]
      congr 1; omega
  unfold U_vec
  rw [matB_dftInv_eq hm (compVec m n z ζ (k - 1)) i]
  unfold dftInv
  have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
    intro a b K hab; induction K with
    | zero => rfl
    | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
  have hsum_eq : csum (fun r => cpow (omega m) (i * r) * compVec m n z ζ k r) m =
      csum (fun r => cpow (omega m) (i * r) * compShift m (compVec m n z ζ (k - 1)) r) m +
      (w * ofR (epsR m n k) * compVec m n z ζ (k - 1) (m - 2) + cValErr m n z ζ w k) := by
    have h1 : csum (fun r => cpow (omega m) (i * r) * compVec m n z ζ k r) m =
        csum (fun r => cpow (omega m) (i * r) * compShift m (compVec m n z ζ (k - 1)) r +
          cpow (omega m) (i * r) * (if r = 0 then w * ofR (epsR m n k) * compVec m n z ζ (k - 1) (m - 2) + cValErr m n z ζ w k else 0)) m := by
      apply hcong; intro r hr; rw [hcomp_eq r hr, C.mul_add]
    rw [h1, csum_add]
    congr 1
    rw [csum_single (k := 0) (by omega)]
    · simp only [Nat.mul_zero, cpow, C.one_mul, ↓reduceIte]
    · intro j _ hne; simp only [hne, ↓reduceIte, C.mul_zero]
  rw [hsum_eq, C.mul_add, C.mul_add, ← C.add_assoc]
  have hshift := dftInv_compShift (by omega : 1 ≤ m) (compVec m n z ζ (k - 1)) i
  unfold dftInv at hshift
  rw [hshift]
  congr 1; congr 1
  -- Rearrange: (1/m) * (w * epsR * v(m-2)) = epsR * (w * ((1/m) * v(m-2)))
  let invm := ofR (R.inv (ofNat m))
  let eps := ofR (epsR m n k)
  let v := compVec m n z ζ (k - 1) (m - 2)
  calc invm * (w * eps * v)
      = invm * (eps * (w * v)) := by congr 1; rw [C.mul_comm w eps, C.mul_assoc]
    _ = eps * (invm * (w * v)) := by rw [← C.mul_assoc, C.mul_comm invm eps, C.mul_assoc]
    _ = eps * (w * (invm * v)) := by congr 1; rw [← C.mul_assoc, C.mul_comm invm w, C.mul_assoc]

/-- Comparison between U_vec and W_vec: if epsR k * matNorm m (matA m w) <= 1/2,
    then vecNorm m (U_vec k) <= ofNat 2 * vecNorm m (W_vec k)! -/
theorem vecNorm_U_le_two_W {m n k : Nat} {z : Nat → C} {ζ w : C}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n)
    (hsmall : epsR m n k * matNorm m (matA m w) ≤ R.inv (ofNat 2)) :
    vecNorm m (U_vec m n z ζ k) ≤ ofNat 2 * vecNorm m (W_vec m n z ζ w k) := by
  have heps_nn : 0 ≤ epsR m n k := le_of_lt (inv_pos (nthRoot_pos hm (ofNat_pos (denomNat_pos hk hkn))))
  have hU_le : vecNorm m (U_vec m n z ζ k) ≤
      vecNorm m (W_vec m n z ζ w k) + epsR m n k * matNorm m (matA m w) * vecNorm m (U_vec m n z ζ k) := by
    rw [vecNorm_le_iff hm]
    intro i hi
    have heq : U_vec m n z ζ k i = W_vec m n z ζ w k i + ofR (epsR m n k) * matVec m (matA m w) (U_vec m n z ζ k) i := by
      unfold W_vec; rw [C.sub_eq_add_neg, C.add_assoc, c_neg_add_cancel, C.add_zero]
    rw [heq]
    have h1 := cabs_add_le (W_vec m n z ζ w k i) (ofR (epsR m n k) * matVec m (matA m w) (U_vec m n z ζ k) i)
    have h2 : cabs (W_vec m n z ζ w k i) ≤ vecNorm m (W_vec m n z ζ w k) := cabs_le_vecNorm hi _
    have h3 : cabs (ofR (epsR m n k) * matVec m (matA m w) (U_vec m n z ζ k) i) ≤
        epsR m n k * matNorm m (matA m w) * vecNorm m (U_vec m n z ζ k) := by
      rw [cabs_mul, cabs_ofR_nonneg heps_nn, R.mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans (cabs_le_vecNorm hi _) (vecNorm_matVec_le hm _ _)) heps_nn
    exact le_trans h1 (R.add_le_add h2 h3)
  have hhalf := mul_le_mul_of_nonneg_right hsmall (vecNorm_nonneg hm (U_vec m n z ζ k))
  have h2 := le_trans hU_le (add_le_add_left hhalf (vecNorm m (W_vec m n z ζ w k)))
  -- Multiply both sides by 2: 2 * |U| <= 2 * |W| + |U|, subtract |U|!
  have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt h2_pos)
  rw [R.mul_add, ← R.mul_assoc (ofNat 2), R.mul_inv_cancel (ne_zero_of_pos h2_pos), R.one_mul] at h3
  have h4 := R.add_le_add h3 (R.le_refl (-vecNorm m (U_vec m n z ζ k)))
  have hL : ofNat 2 * vecNorm m (U_vec m n z ζ k) + -vecNorm m (U_vec m n z ζ k) = vecNorm m (U_vec m n z ζ k) := by
    rw [ofNat_two_eq, R.add_mul, R.one_mul, R.add_assoc, R.add_neg_cancel, R.add_zero]
  have hR : ofNat 2 * vecNorm m (W_vec m n z ζ w k) + vecNorm m (U_vec m n z ζ k) + -vecNorm m (U_vec m n z ζ k) =
      ofNat 2 * vecNorm m (W_vec m n z ζ w k) := by
    rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
  rwa [hL, hR] at h4


/-! ## Section 5d: W_vec One-Step Identity, Norm Bound, and Main Upper Bound on |P_mn| -/

theorem c_mul_neg (x y : C) : x * (-y) = -(x * y) := by
  rw [C.mul_comm, c_neg_mul, C.mul_comm]

theorem c_neg_add (x y : C) : -(x + y) = -x + -y := by
  apply C.ext <;> exact R.neg_add _ _

theorem c_neg_neg (x : C) : -(-x) = x := by
  apply C.ext <;> exact R.neg_neg _

theorem ofR_sub_eq (a b : R) : ofR (a - b) = ofR a - ofR b := by
  apply C.ext
  · rfl
  · show (0 : R) = 0 - 0; rw [R.sub_self]

theorem cabs_neg (x : C) : cabs (-x) = cabs x := by
  have h1 : -x = (-1 : C) * x := by rw [c_neg_mul, C.one_mul]
  rw [h1, cabs_mul]
  have hneg1 : cabs (-1 : C) = 1 := by
    have : (-1 : C) = ofR (-1) := by apply C.ext; rfl; exact R.neg_zero.symm
    rw [this, cabs_ofR, rabs_neg, rabs_of_nonneg (le_of_lt zero_lt_one)]
  rw [hneg1, R.one_mul]

theorem matVec_add (m : Nat) (M : Nat → Nat → C) (u v : Nat → C) (i : Nat) :
    matVec m M (fun j => u j + v j) i = matVec m M u i + matVec m M v i := by
  unfold matVec
  rw [← csum_add]
  have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
    intro a b K hab; induction K with
    | zero => rfl
    | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
  exact hcong _ _ m (fun j _ => C.mul_add (M i j) (u j) (v j))

theorem matVec_smul (m : Nat) (M : Nat → Nat → C) (c : C) (u : Nat → C) (i : Nat) :
    matVec m M (fun j => c * u j) i = c * matVec m M u i := by
  unfold matVec
  rw [csum_mul_left]
  have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
    intro a b K hab; induction K with
    | zero => rfl
    | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
  exact hcong _ _ m (fun j _ => by rw [← C.mul_assoc, C.mul_comm (M i j) c, C.mul_assoc])

theorem matVec_congr (m : Nat) (M : Nat → Nat → C) (u v : Nat → C) (i : Nat) (h : ∀ j, j < m → u j = v j) :
    matVec m M u i = matVec m M v i := by
  unfold matVec
  have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
    intro a b K hab; induction K with
    | zero => rfl
    | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
  exact hcong _ _ m (fun j hj => by rw [h j hj])

/-- Exact 5-term algebraic step identity for W_vec k i (for 3 <= m, m <= k < n, i < m)! -/
theorem W_vec_step_identity {m n k : Nat} {z : Nat → C} {ζ w : C}
    (hm : 3 ≤ m) (hmk : m ≤ k) (hkn : k < n) {i : Nat} (hi : i < m) :
    W_vec m n z ζ w k i =
      (cpow (omega m) i + ofR (epsR m n k) * diagLam m w i) * W_vec m n z ζ w (k - 1) i +
      ofR (epsR m n k * epsR m n (k - 1)) * (diagLam m w i * matVec m (matA m w) (U_vec m n z ζ (k - 1)) i) +
      ofR (epsR m n (k - 1) - epsR m n k) * (cpow (omega m) i * matVec m (matA m w) (U_vec m n z ζ (k - 1)) i) -
      ofR (epsR m n k * epsR m n k) * (w * matVec m (matA m w) (matVec m (matB m) (U_vec m n z ζ (k - 1))) i) +
      (ofR (R.inv (ofNat m)) * cValErr m n z ζ w k -
       ofR (epsR m n k) * matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) i) := by
  let U0 := U_vec m n z ζ (k - 1)
  let W0 := W_vec m n z ζ w (k - 1)
  let ek := ofR (epsR m n k)
  let ek1 := ofR (epsR m n (k - 1))
  let err0 := ofR (R.inv (ofNat m)) * cValErr m n z ζ w k
  -- Expand matVec m (matA m w) (U_vec k) i using U_vec_step + matVec_add + matVec_smul!
  have hAU : matVec m (matA m w) (U_vec m n z ζ k) i =
      matVec m (matA m w) (fun j => cpow (omega m) j * U0 j) i +
      ek * (w * matVec m (matA m w) (matVec m (matB m) U0) i) +
      matVec m (matA m w) (fun _ => err0) i := by
    rw [matVec_congr m (matA m w) (U_vec m n z ζ k)
      (fun j => (cpow (omega m) j * U0 j + ek * (w * matVec m (matB m) U0 j)) + err0) i
      (fun j _ => U_vec_step hm hmk hkn j)]
    rw [matVec_add, matVec_add, matVec_smul, matVec_smul]
  -- Exact cancellation sum: omega^i * (A U0) i - (A (D U0)) i + w * (B U0) i = diagLam i * U0 i!
  have hcancel : cpow (omega m) i * matVec m (matA m w) U0 i -
      matVec m (matA m w) (fun j => cpow (omega m) j * U0 j) i +
      w * matVec m (matB m) U0 i = diagLam m w i * U0 i := by
    unfold matVec
    have hcong : ∀ (a b : Nat → C) (K : Nat), (∀ j, j < K → a j = b j) → csum a K = csum b K := by
      intro a b K hab; induction K with
      | zero => rfl
      | succ K ihK => unfold csum; rw [ihK (fun j hj => hab j (by omega)), hab K (by omega)]
    have hneg_sum : ∀ (f : Nat → C) (K : Nat), -(csum f K) = csum (fun j => -(f j)) K := fun f K => by
      induction K with
      | zero => exact c_neg_zero
      | succ K ihK => unfold csum; rw [c_neg_add, ihK]
    rw [C.sub_eq_add_neg, csum_mul_left, hneg_sum, csum_mul_left, ← csum_add, ← csum_add]
    have hterm : ∀ j, j < m →
        cpow (omega m) i * (matA m w i j * U0 j) + -(matA m w i j * (cpow (omega m) j * U0 j)) + w * (matB m i j * U0 j) =
        (if i = j then diagLam m w i else 0) * U0 j := by
      intro j hj
      rw [← perturbation_cancel (by omega : 1 ≤ m) w hi hj]
      rw [C.sub_eq_add_neg, C.add_mul, C.add_mul, c_neg_mul, C.mul_assoc, C.mul_assoc, C.mul_assoc]
    rw [hcong _ _ m hterm, csum_single hi]
    · simp only [↓reduceIte]
    · intro j _ hne; have hne' : i ≠ j := fun h => hne h.symm; simp only [hne', ↓reduceIte, C.zero_mul]
  -- Unfold W_vec k i = U_vec k i - ek * (A U_vec k) i and substitute!
  unfold W_vec
  rw [U_vec_step hm hmk hkn i, hAU]
  -- Write U0 i = W0 i + ek1 * (A U0) i
  have hU0_eq : U0 i = W0 i + ek1 * matVec m (matA m w) U0 i := by
    show U_vec m n z ζ (k - 1) i = (U_vec m n z ζ (k - 1) i - ek1 * matVec m (matA m w) U0 i) + ek1 * matVec m (matA m w) U0 i
    rw [C.sub_eq_add_neg, C.add_assoc, c_neg_add_cancel, C.add_zero]
  -- Now pure ring algebra using hcancel and hU0_eq!
  let om := cpow (omega m) i
  let lam := diagLam m w i
  let AU0 := matVec m (matA m w) U0 i
  let ADU0 := matVec m (matA m w) (fun j => cpow (omega m) j * U0 j) i
  let BU0 := matVec m (matB m) U0 i
  let ABU0 := matVec m (matA m w) (matVec m (matB m) U0) i
  let Aerr := matVec m (matA m w) (fun _ => err0) i
  have hcancel' : om * AU0 - ADU0 + w * BU0 = lam * U0 i := hcancel
  have h1 : om * U0 i + ek * (w * BU0) + err0 - ek * (ADU0 + ek * (w * ABU0) + Aerr) =
      om * W0 i + (ek1 - ek) * (om * AU0) + ek * (om * AU0 - ADU0 + w * BU0) - (ek * ek) * (w * ABU0) + (err0 - ek * Aerr) := by
    -- Substitute U0 i = W0 i + ek1 * AU0 into om * U0 i on LHS, then expand both sides!
    rw [hU0_eq, C.mul_add]
    -- Expand LHS and RHS into sums of elementary monomials!
    have hL : om * W0 i + om * (ek1 * AU0) + ek * (w * BU0) + err0 - ek * (ADU0 + ek * (w * ABU0) + Aerr) =
        om * W0 i + ek1 * (om * AU0) + ek * (w * BU0) + -(ek * ADU0) + -((ek * ek) * (w * ABU0)) + (err0 + -(ek * Aerr)) := by
      rw [C.sub_eq_add_neg, C.mul_add, C.mul_add, c_neg_add, c_neg_add, ← C.mul_assoc ek ek (w * ABU0),
          ← C.mul_assoc om ek1 AU0, C.mul_comm om ek1, C.mul_assoc ek1 om AU0]
      let t1 := om * W0 i
      let t2 := ek1 * (om * AU0)
      let t3 := ek * (w * BU0)
      let t4 := -(ek * ADU0)
      let t5 := -((ek * ek) * (w * ABU0))
      let t6 := -(ek * Aerr)
      show t1 + t2 + t3 + err0 + (t4 + t5 + t6) = t1 + t2 + t3 + t4 + t5 + (err0 + t6)
      calc t1 + t2 + t3 + err0 + (t4 + t5 + t6)
          = (t1 + t2 + t3) + (err0 + ((t4 + t5) + t6)) := by rw [C.add_assoc (t1 + t2 + t3)]
        _ = (t1 + t2 + t3) + ((t4 + t5) + (err0 + t6)) := by
            congr 1; rw [← C.add_assoc err0 (t4 + t5) t6, C.add_comm err0 (t4 + t5), C.add_assoc (t4 + t5) err0 t6]
        _ = t1 + t2 + t3 + t4 + t5 + (err0 + t6) := by
            rw [← C.add_assoc (t1 + t2 + t3), ← C.add_assoc (t1 + t2 + t3) t4 t5]
    have hR : om * W0 i + (ek1 - ek) * (om * AU0) + ek * (om * AU0 - ADU0 + w * BU0) - (ek * ek) * (w * ABU0) + (err0 - ek * Aerr) =
        om * W0 i + ek1 * (om * AU0) + ek * (w * BU0) + -(ek * ADU0) + -((ek * ek) * (w * ABU0)) + (err0 + -(ek * Aerr)) := by
      rw [C.sub_eq_add_neg ek1 ek, C.add_mul, c_neg_mul,
          C.sub_eq_add_neg (om * AU0) ADU0, C.mul_add ek, C.mul_add ek, c_mul_neg ek ADU0,
          C.sub_eq_add_neg _ ((ek * ek) * (w * ABU0)), C.sub_eq_add_neg err0 (ek * Aerr)]
      let t1 := om * W0 i
      let t2 := ek1 * (om * AU0)
      let s := ek * (om * AU0)
      let t3 := ek * (w * BU0)
      let t4 := -(ek * ADU0)
      let t5 := -((ek * ek) * (w * ABU0))
      let t6 := err0 + -(ek * Aerr)
      show t1 + (t2 + -s) + (s + t4 + t3) + t5 + t6 = t1 + t2 + t3 + t4 + t5 + t6
      congr 2
      calc t1 + (t2 + -s) + (s + t4 + t3)
          = (t1 + t2) + (-s + (s + (t4 + t3))) := by
            rw [← C.add_assoc t1 t2 (-s), C.add_assoc (t1 + t2) (-s), C.add_assoc s t4 t3]
        _ = (t1 + t2) + (t4 + t3) := by
            rw [← C.add_assoc (-s) s (t4 + t3), c_neg_add_cancel, C.zero_add]
        _ = t1 + t2 + t3 + t4 := by
            rw [C.add_comm t4 t3, ← C.add_assoc (t1 + t2) t3 t4]
    rw [hL, hR]
  -- Now substitute hcancel' and hU0_eq into the ek * (...) term!
  have h2 : om * W0 i + (ek1 - ek) * (om * AU0) + ek * (lam * U0 i) - (ek * ek) * (w * ABU0) + (err0 - ek * Aerr) =
      (om + ek * lam) * W0 i + (ek * ek1) * (lam * AU0) + (ek1 - ek) * (om * AU0) - (ek * ek) * (w * ABU0) + (err0 - ek * Aerr) := by
    rw [hU0_eq, C.mul_add lam, C.mul_add ek, C.add_mul om (ek * lam) (W0 i)]
    congr 2
    have hmul_eq : ek * (lam * (ek1 * AU0)) = (ek * ek1) * (lam * AU0) := by
      rw [← C.mul_assoc lam ek1 AU0, C.mul_comm lam ek1, C.mul_assoc ek1 lam AU0, ← C.mul_assoc ek ek1]
    rw [hmul_eq, ← C.mul_assoc ek lam (W0 i)]
    let a := om * W0 i
    let b := (ek1 - ek) * (om * AU0)
    let c := ek * lam * W0 i
    let d := (ek * ek1) * (lam * AU0)
    show a + b + (c + d) = a + c + d + b
    calc a + b + (c + d) = a + (b + (c + d)) := C.add_assoc _ _ _
      _ = a + ((c + d) + b) := by rw [C.add_comm b (c + d)]
      _ = a + c + d + b := by rw [← C.add_assoc a (c + d) b, ← C.add_assoc a c d]
  show om * U0 i + ek * (w * BU0) + err0 - ek * (ADU0 + ek * (w * ABU0) + Aerr) =
      (om + ek * lam) * W0 i + ofR (epsR m n k * epsR m n (k - 1)) * (lam * AU0) +
      ofR (epsR m n (k - 1) - epsR m n k) * (om * AU0) -
      ofR (epsR m n k * epsR m n k) * (w * ABU0) + (err0 - ek * Aerr)
  rw [ofR_mul_eq, ofR_sub_eq, ofR_mul_eq]
  rw [h1, hcancel', h2]

/-- One-step norm bound on W_vec k! -/
theorem vecNorm_W_step {m n k : Nat} {z : Nat → C} {ζ w : C} {μ Δ : R}
    (hm : 3 ≤ m) (hζ : ζ ≠ 0) (hζm : cpow ζ m = z (m - 1))
    (hw_mul : w * cpow ζ (m - 1) = z (m - 2))
    (hμ_ge : ∀ j, j < m → (w * cpow (omega m) j).re ≤ μ)
    (hΔ_pos : 0 < Δ) (hk : 2 * m ≤ k) (hkn : k + 2 * m ≤ n) :
    let C_e1 : R := ofNat (m + m * 2 ^ m) * (1 + cabs w)
    let C_e2 : R := rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m)
    let nA : R := matNorm m (matA m w)
    let nB : R := matNorm m (matB m)
    let C_quad : R := ofNat 2 * (cabs w / ofNat m) * nA + ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2
    let C_del : R := ofNat 4 * nA + ofNat 4 * ofNat m * C_e1
    epsR m n (k - 1) * nA ≤ R.inv (ofNat 2) →
    epsR m n k * nA ≤ 1 →
    (cabs w / ofNat m) * epsR m n k ≤ R.inv (ofNat 2) →
    (cabs w / ofNat m) * (cabs w / ofNat m) * epsR m n k ≤ Δ / ofNat 4 →
    C_quad * epsR m n (k - 1) ≤ Δ / ofNat 16 →
    C_quad * epsR m n k ≤ Δ / ofNat 16 →
    vecNorm m (W_vec m n z ζ w k) ≤
      (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) * (1 + ofNat 2 * C_del * deltaR m n k) *
      vecNorm m (W_vec m n z ζ w (k - 1)) := by
  intro C_e1 C_e2 nA nB C_quad C_del hA1 hAk hwhalf hwsq hq1 hqk
  have hm1 : 1 ≤ m := by omega
  have hepsk_pos : 0 < epsR m n k := inv_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) (by omega))))
  have hepsk1_pos : 0 < epsR m n (k - 1) := inv_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) (by omega))))
  have hW0_nn : 0 ≤ vecNorm m (W_vec m n z ζ w (k - 1)) := vecNorm_nonneg hm1 _
  have hU0_le : vecNorm m (U_vec m n z ζ (k - 1)) ≤ ofNat 2 * vecNorm m (W_vec m n z ζ w (k - 1)) :=
    vecNorm_U_le_two_W hm1 (by omega) (by omega) hA1
  have hV0_le : vecNorm m (compVec m n z ζ (k - 1)) ≤ ofNat 2 * ofNat m * vecNorm m (W_vec m n z ζ w (k - 1)) := by
    have h1 : vecNorm m (compVec m n z ζ (k - 1)) ≤ ofNat m * vecNorm m (U_vec m n z ζ (k - 1)) := by
      have hfwd := vecNorm_dftFwd_le hm1 (U_vec m n z ζ (k - 1))
      have heq : vecNorm m (compVec m n z ζ (k - 1)) ≤ vecNorm m (dftFwd m (U_vec m n z ζ (k - 1))) := by
        rw [vecNorm_le_iff hm1]; intro r hr
        rw [← dftFwd_dftInv hm1 (compVec m n z ζ (k - 1)) hr]
        exact cabs_le_vecNorm hr _
      exact le_trans heq hfwd
    have h2 := mul_le_mul_of_nonneg_left hU0_le (le_of_lt (ofNat_pos (by omega : 0 < m)))
    rw [← R.mul_assoc, R.mul_comm (ofNat m) (ofNat 2)] at h2
    exact le_trans h1 h2
  -- First prove additive bound: vecNorm (W k) <= (1 + (μ/m + Δ/4)*eps_k + C_del * delta_k) * vecNorm (W (k-1))!
  have hadd_bd : vecNorm m (W_vec m n z ζ w k) ≤
      (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k + C_del * deltaR m n k) *
      vecNorm m (W_vec m n z ζ w (k - 1)) := by
    rw [vecNorm_le_iff hm1]
    intro i hi
    rw [W_vec_step_identity hm (by omega) (by omega) hi]
    -- Apply triangle inequality to the 5 terms!
    let t1 := (cpow (omega m) i + ofR (epsR m n k) * diagLam m w i) * W_vec m n z ζ w (k - 1) i
    let t2 := ofR (epsR m n k * epsR m n (k - 1)) * (diagLam m w i * matVec m (matA m w) (U_vec m n z ζ (k - 1)) i)
    let t3 := ofR (epsR m n (k - 1) - epsR m n k) * (cpow (omega m) i * matVec m (matA m w) (U_vec m n z ζ (k - 1)) i)
    let t4 := ofR (epsR m n k * epsR m n k) * (w * matVec m (matA m w) (matVec m (matB m) (U_vec m n z ζ (k - 1))) i)
    let t5 := ofR (R.inv (ofNat m)) * cValErr m n z ζ w k -
       ofR (epsR m n k) * matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) i
    have htri : cabs (t1 + t2 + t3 - t4 + t5) ≤ cabs t1 + cabs t2 + cabs t3 + cabs t4 + cabs t5 := by
      have ha := cabs_add_le (t1 + t2 + t3 - t4) t5
      have hb : cabs (t1 + t2 + t3 - t4) ≤ cabs (t1 + t2 + t3) + cabs t4 := by
        rw [C.sub_eq_add_neg]; exact le_trans (cabs_add_le _ _) (by rw [cabs_neg]; exact R.le_refl _)
      have hc := cabs_add_le (t1 + t2) t3
      have hd := cabs_add_le t1 t2
      exact le_trans ha (R.add_le_add (le_trans hb (R.add_le_add (le_trans hc (R.add_le_add hd (R.le_refl _))) (R.le_refl _))) (R.le_refl _))
    have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
      induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
    have hlam_abs : cabs (diagLam m w i) = cabs w / ofNat m := by
      unfold diagLam matB
      rw [cabs_mul, cabs_mul, cabs_ofR_nonneg (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m)))),
          cabs_cpow, cabs_omega, h1p, R.mul_one]; rfl
    have hAU0_le : cabs (matVec m (matA m w) (U_vec m n z ζ (k - 1)) i) ≤
        ofNat 2 * nA * vecNorm m (W_vec m n z ζ w (k - 1)) := by
      have h1 := le_trans (cabs_le_vecNorm hi _) (vecNorm_matVec_le hm1 (matA m w) (U_vec m n z ζ (k - 1)))
      have h2 := mul_le_mul_of_nonneg_left hU0_le (matNorm_nonneg hm1 (matA m w))
      rw [← R.mul_assoc, R.mul_comm nA (ofNat 2)] at h2
      exact le_trans h1 h2
    -- Bound t1
    have ht1 : cabs t1 ≤ (1 + (μ / ofNat m + Δ / ofNat 8) * epsR m n k) * vecNorm m (W_vec m n z ζ w (k - 1)) := by
      show cabs ((cpow (omega m) i + ofR (epsR m n k) * diagLam m w i) * W_vec m n z ζ w (k - 1) i) ≤ _
      rw [cabs_mul]
      have hd := diag_eig_modulus_le hm1 hi hμ_ge hΔ_pos (le_of_lt hepsk_pos) hwhalf hwsq
      exact le_trans (mul_le_mul_of_nonneg_right hd (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left (cabs_le_vecNorm hi _) (le_trans (cabs_nonneg _) hd))
    -- Bound t2
    have hwm_nn : 0 ≤ cabs w / ofNat m := mul_nonneg (cabs_nonneg w) (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
    have ht2 : cabs t2 ≤ (ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1)) * epsR m n k *
        vecNorm m (W_vec m n z ζ w (k - 1)) := by
      show cabs (ofR (epsR m n k * epsR m n (k - 1)) * (diagLam m w i * matVec m (matA m w) (U_vec m n z ζ (k - 1)) i)) ≤ _
      rw [cabs_mul, cabs_mul, cabs_ofR_nonneg (mul_nonneg (le_of_lt hepsk_pos) (le_of_lt hepsk1_pos)), hlam_abs]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAU0_le hwm_nn)
        (mul_nonneg (le_of_lt hepsk_pos) (le_of_lt hepsk1_pos))
      have heq : epsR m n k * epsR m n (k - 1) * (cabs w / ofNat m * (ofNat 2 * nA * vecNorm m (W_vec m n z ζ w (k - 1)))) =
          ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) * epsR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) := by
        let ek := epsR m n k
        let ek1 := epsR m n (k - 1)
        let wm := cabs w / ofNat m
        let W := vecNorm m (W_vec m n z ζ w (k - 1))
        calc ek * ek1 * (wm * (ofNat 2 * nA * W))
            = (ek * ek1) * ((ofNat 2 * wm * nA) * W) := by
              congr 1; rw [← R.mul_assoc wm, R.mul_comm wm (ofNat 2 * nA), R.mul_assoc (ofNat 2) nA wm,
                R.mul_comm nA wm, ← R.mul_assoc (ofNat 2) wm nA]
          _ = ((ofNat 2 * wm * nA) * (ek1 * ek)) * W := by
              rw [← R.mul_assoc (ek * ek1), R.mul_comm (ek * ek1), R.mul_comm ek ek1]
          _ = ofNat 2 * wm * nA * ek1 * ek * W := by rw [← R.mul_assoc (ofNat 2 * wm * nA) ek1 ek]
      rwa [heq] at h1
    -- Bound t3
    have ht3 : cabs t3 ≤ ofNat 4 * nA * deltaR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) := by
      show cabs (ofR (epsR m n (k - 1) - epsR m n k) * (cpow (omega m) i * matVec m (matA m w) (U_vec m n z ζ (k - 1)) i)) ≤ _
      rw [cabs_mul, cabs_mul, cabs_ofR, cabs_cpow, cabs_omega, h1p, R.one_mul]
      have hdiff := rabs_epsR_diff_le (by omega : 2 ≤ m) hk hkn
      have h1 := le_trans (mul_le_mul_of_nonneg_right hdiff (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left hAU0_le (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2)))
          (le_of_lt (deltaR_pos hm1 (by omega) (by omega)))))
      have heq : ofNat 2 * deltaR m n k * (ofNat 2 * nA * vecNorm m (W_vec m n z ζ w (k - 1))) =
          ofNat 4 * nA * deltaR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) := by
        have h4 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        rw [h4, ← R.mul_assoc (ofNat 2 * deltaR m n k), R.mul_assoc (ofNat 2) (deltaR m n k),
            R.mul_comm (deltaR m n k) (ofNat 2 * nA), ← R.mul_assoc (ofNat 2) (ofNat 2 * nA),
            ← R.mul_assoc (ofNat 2) (ofNat 2) nA]
      rwa [heq] at h1
    -- Bound t4
    have ht4 : cabs t4 ≤ (ofNat 2 * cabs w * nA * nB * epsR m n k) * epsR m n k *
        vecNorm m (W_vec m n z ζ w (k - 1)) := by
      show cabs (ofR (epsR m n k * epsR m n k) * (w * matVec m (matA m w) (matVec m (matB m) (U_vec m n z ζ (k - 1))) i)) ≤ _
      rw [cabs_mul, cabs_mul, cabs_ofR_nonneg (mul_nonneg (le_of_lt hepsk_pos) (le_of_lt hepsk_pos))]
      have hABU : cabs (matVec m (matA m w) (matVec m (matB m) (U_vec m n z ζ (k - 1))) i) ≤
          ofNat 2 * nA * nB * vecNorm m (W_vec m n z ζ w (k - 1)) := by
        have h1 := le_trans (cabs_le_vecNorm hi _) (vecNorm_matVec_le hm1 (matA m w) (matVec m (matB m) (U_vec m n z ζ (k - 1))))
        have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (vecNorm_matVec_le hm1 (matB m) (U_vec m n z ζ (k - 1))) (matNorm_nonneg hm1 (matA m w)))
        have h3 := le_trans h2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU0_le (matNorm_nonneg hm1 (matB m))) (matNorm_nonneg hm1 (matA m w)))
        have heq : nA * (nB * (ofNat 2 * vecNorm m (W_vec m n z ζ w (k - 1)))) =
            ofNat 2 * nA * nB * vecNorm m (W_vec m n z ζ w (k - 1)) := by
          rw [← R.mul_assoc nB (ofNat 2), R.mul_comm nB (ofNat 2), R.mul_assoc (ofNat 2) nB,
              ← R.mul_assoc nA (ofNat 2), R.mul_comm nA (ofNat 2), R.mul_assoc (ofNat 2) nA,
              ← R.mul_assoc (ofNat 2) nA, ← R.mul_assoc (ofNat 2 * nA) nB]
        rwa [heq] at h3
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hABU (cabs_nonneg w))
        (mul_nonneg (le_of_lt hepsk_pos) (le_of_lt hepsk_pos))
      have heq : epsR m n k * epsR m n k * (cabs w * (ofNat 2 * nA * nB * vecNorm m (W_vec m n z ζ w (k - 1)))) =
          ofNat 2 * cabs w * nA * nB * epsR m n k * epsR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) := by
        let ek := epsR m n k
        let W := vecNorm m (W_vec m n z ζ w (k - 1))
        calc ek * ek * (cabs w * (ofNat 2 * nA * nB * W))
            = (ek * ek) * ((ofNat 2 * cabs w * nA * nB) * W) := by
              congr 1
              rw [← R.mul_assoc (cabs w), R.mul_comm (cabs w) (ofNat 2 * nA * nB),
                  R.mul_assoc (ofNat 2 * nA) nB (cabs w), R.mul_comm nB (cabs w),
                  ← R.mul_assoc (ofNat 2 * nA) (cabs w) nB,
                  R.mul_assoc (ofNat 2) nA (cabs w), R.mul_comm nA (cabs w),
                  ← R.mul_assoc (ofNat 2) (cabs w) nA]
          _ = ((ofNat 2 * cabs w * nA * nB) * (ek * ek)) * W := by
              rw [← R.mul_assoc (ek * ek), R.mul_comm (ek * ek)]
          _ = ofNat 2 * cabs w * nA * nB * ek * ek * W := by
              rw [← R.mul_assoc (ofNat 2 * cabs w * nA * nB) ek ek]
      rwa [heq] at h1
    -- Bound t5
    have ht5 : cabs t5 ≤ (ofNat 4 * ofNat m * C_e1 * deltaR m n k +
        (ofNat 4 * ofNat m * C_e2 * epsR m n k) * epsR m n k) * vecNorm m (W_vec m n z ζ w (k - 1)) := by
      show cabs (ofR (R.inv (ofNat m)) * cValErr m n z ζ w k -
        ofR (epsR m n k) * matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) i) ≤ _
      have hconst : vecNorm m (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) ≤ cabs (cValErr m n z ζ w k) := by
        rw [vecNorm_le_iff hm1]; intro j _
        rw [cabs_mul, cabs_ofR_nonneg (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))]
        have hm_ge1 : (1 : R) ≤ ofNat m := ofRat_le_iff.mpr (by exact_mod_cast hm1)
        have hinv_le1 : R.inv (ofNat m) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hm_ge1 (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
          rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by omega : 0 < m)))] at this
        have := mul_le_mul_of_nonneg_right hinv_le1 (cabs_nonneg (cValErr m n z ζ w k))
        rwa [R.one_mul] at this
      have htri5 : cabs t5 ≤ ofNat 2 * cabs (cValErr m n z ζ w k) := by
        show cabs (ofR (R.inv (ofNat m)) * cValErr m n z ζ w k -
          ofR (epsR m n k) * matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) i) ≤ _
        rw [C.sub_eq_add_neg]
        have h1 := cabs_add_le (ofR (R.inv (ofNat m)) * cValErr m n z ζ w k)
          (-(ofR (epsR m n k) * matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) i))
        rw [cabs_neg, cabs_mul (ofR (epsR m n k)), cabs_ofR_nonneg (le_of_lt hepsk_pos)] at h1
        have hp1 : cabs (ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) ≤ cabs (cValErr m n z ζ w k) :=
          le_trans (cabs_le_vecNorm hi (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k)) hconst
        have hp2 : epsR m n k * cabs (matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k) i) ≤
            cabs (cValErr m n z ζ w k) := by
          have ha := le_trans (cabs_le_vecNorm hi (matVec m (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k)))
            (vecNorm_matVec_le hm1 (matA m w) (fun _ => ofR (R.inv (ofNat m)) * cValErr m n z ζ w k))
          have hb := le_trans ha (mul_le_mul_of_nonneg_left hconst (matNorm_nonneg hm1 (matA m w)))
          have hc := mul_le_mul_of_nonneg_left hb (le_of_lt hepsk_pos)
          rw [← R.mul_assoc] at hc
          have hd := mul_le_mul_of_nonneg_right hAk (cabs_nonneg (cValErr m n z ζ w k))
          rw [R.one_mul] at hd
          exact le_trans hc hd
        have hsum := R.add_le_add hp1 hp2
        rw [← R.one_mul (cabs (cValErr m n z ζ w k)), ← R.add_mul, ← ofNat_two_eq] at hsum
        exact le_trans h1 hsum
      have herr := cabs_cValErr_le hm hζ hζm hw_mul hk hkn
      have hCe_nn : 0 ≤ C_e1 * deltaR m n k + C_e2 * (epsR m n k * epsR m n k) := by
        have h1 : 0 ≤ C_e1 * deltaR m n k :=
          mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
            (le_trans (le_of_lt zero_lt_one) (by have := add_le_add_left (cabs_nonneg w) 1; rwa [R.add_zero] at this)))
            (le_of_lt (deltaR_pos hm1 (by omega) (by omega)))
        have h2 : 0 ≤ C_e2 * (epsR m n k * epsR m n k) :=
          mul_nonneg (mul_nonneg (rsum_nonneg (fun j => mul_nonneg (cabs_nonneg _) (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ))) _)) _)
            (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)))
            (mul_nonneg (le_of_lt hepsk_pos) (le_of_lt hepsk_pos))
        have := R.add_le_add h1 h2; rwa [R.add_zero] at this
      have h1 := le_trans herr (mul_le_mul_of_nonneg_left hV0_le hCe_nn)
      have h2 := le_trans htri5 (mul_le_mul_of_nonneg_left h1 (le_of_lt (ofNat_pos (by decide : 0 < 2))))
      have heq : ofNat 2 * ((C_e1 * deltaR m n k + C_e2 * (epsR m n k * epsR m n k)) *
            (ofNat 2 * ofNat m * vecNorm m (W_vec m n z ζ w (k - 1)))) =
          (ofNat 4 * ofNat m * C_e1 * deltaR m n k + (ofNat 4 * ofNat m * C_e2 * epsR m n k) * epsR m n k) *
            vecNorm m (W_vec m n z ζ w (k - 1)) := by
        have h4 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        rw [h4, ← R.mul_assoc (ofNat 2), R.mul_add, R.add_mul, R.add_mul]
        congr 1
        · let W := vecNorm m (W_vec m n z ζ w (k - 1))
          let d := deltaR m n k
          calc ofNat 2 * (C_e1 * d) * (ofNat 2 * ofNat m * W)
              = (ofNat 2 * (ofNat 2 * ofNat m)) * (C_e1 * d) * W := by
                rw [← R.mul_assoc (ofNat 2 * (C_e1 * d)), R.mul_assoc (ofNat 2) (C_e1 * d),
                    R.mul_comm (C_e1 * d) (ofNat 2 * ofNat m), ← R.mul_assoc (ofNat 2)]
            _ = ofNat 2 * ofNat 2 * ofNat m * C_e1 * d * W := by
                rw [← R.mul_assoc (ofNat 2) (ofNat 2) (ofNat m), ← R.mul_assoc (ofNat 2 * ofNat 2 * ofNat m) C_e1 d]
        · let W := vecNorm m (W_vec m n z ζ w (k - 1))
          let ek := epsR m n k
          calc ofNat 2 * (C_e2 * (ek * ek)) * (ofNat 2 * ofNat m * W)
              = (ofNat 2 * (ofNat 2 * ofNat m)) * (C_e2 * (ek * ek)) * W := by
                rw [← R.mul_assoc (ofNat 2 * (C_e2 * (ek * ek))), R.mul_assoc (ofNat 2) (C_e2 * (ek * ek)),
                    R.mul_comm (C_e2 * (ek * ek)) (ofNat 2 * ofNat m), ← R.mul_assoc (ofNat 2)]
            _ = ofNat 2 * ofNat 2 * ofNat m * C_e2 * ek * ek * W := by
                rw [← R.mul_assoc (ofNat 2) (ofNat 2) (ofNat m), ← R.mul_assoc (ofNat 2 * ofNat 2 * ofNat m) C_e2,
                    ← R.mul_assoc (ofNat 2 * ofNat 2 * ofNat m * C_e2) ek ek]
      rwa [heq] at h2
    -- Sum ht1..ht5 and absorb quadratic terms into (Δ / 8) * epsR k!
    have hsum5 := R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add ht1 ht2) ht3) ht4) ht5
    have hcomb_alg : ∀ (a0 ek q1 d1 q2 d2 q3 W : R),
        (1 + a0 * ek) * W + q1 * ek * W + d1 * W + q2 * ek * W + (d2 + q3 * ek) * W =
        (1 + (a0 + (q1 + (q2 + q3))) * ek + (d1 + d2)) * W := by
      intro a0 ek q1 d1 q2 d2 q3 W
      rw [← R.add_mul, ← R.add_mul, ← R.add_mul, ← R.add_mul]
      congr 1
      rw [R.add_mul a0 (q1 + (q2 + q3)) ek, R.add_mul q1 (q2 + q3) ek, R.add_mul q2 q3 ek]
      calc 1 + a0 * ek + q1 * ek + d1 + q2 * ek + (d2 + q3 * ek)
          = (1 + a0 * ek + q1 * ek) + (d1 + q2 * ek) + (d2 + q3 * ek) := by
            rw [R.add_assoc (1 + a0 * ek + q1 * ek) d1 (q2 * ek)]
        _ = (1 + a0 * ek + q1 * ek) + (q2 * ek + d1) + (q3 * ek + d2) := by
            rw [R.add_comm d1 (q2 * ek), R.add_comm d2 (q3 * ek)]
        _ = (1 + a0 * ek + q1 * ek) + ((q2 * ek + d1) + (q3 * ek + d2)) := R.add_assoc _ _ _
        _ = (1 + a0 * ek + q1 * ek) + ((q2 * ek + q3 * ek) + (d1 + d2)) := by
            congr 1
            calc q2 * ek + d1 + (q3 * ek + d2)
                = q2 * ek + (d1 + (q3 * ek + d2)) := R.add_assoc _ _ _
              _ = q2 * ek + ((q3 * ek + d1) + d2) := by rw [← R.add_assoc d1 (q3 * ek) d2, R.add_comm d1 (q3 * ek)]
              _ = q2 * ek + (q3 * ek + (d1 + d2)) := by rw [R.add_assoc (q3 * ek) d1 d2]
              _ = (q2 * ek + q3 * ek) + (d1 + d2) := (R.add_assoc _ _ _).symm
        _ = (1 + a0 * ek + q1 * ek + (q2 * ek + q3 * ek)) + (d1 + d2) := (R.add_assoc _ _ _).symm
        _ = 1 + (a0 * ek + (q1 * ek + (q2 * ek + q3 * ek))) + (d1 + d2) := by
            congr 1; rw [R.add_assoc 1 (a0 * ek) (q1 * ek), R.add_assoc 1 (a0 * ek + q1 * ek),
              R.add_assoc (a0 * ek) (q1 * ek)]
    have hcomb : (1 + (μ / ofNat m + Δ / ofNat 8) * epsR m n k) * vecNorm m (W_vec m n z ζ w (k - 1)) +
        ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) * epsR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) +
        ofNat 4 * nA * deltaR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) +
        ofNat 2 * cabs w * nA * nB * epsR m n k * epsR m n k * vecNorm m (W_vec m n z ζ w (k - 1)) +
        (ofNat 4 * ofNat m * C_e1 * deltaR m n k + ofNat 4 * ofNat m * C_e2 * epsR m n k * epsR m n k) *
          vecNorm m (W_vec m n z ζ w (k - 1)) =
        (1 + (μ / ofNat m + Δ / ofNat 8 +
              (ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) +
               (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) * epsR m n k)) * epsR m n k +
         C_del * deltaR m n k) * vecNorm m (W_vec m n z ζ w (k - 1)) := by
      have h1 := hcomb_alg (μ / ofNat m + Δ / ofNat 8) (epsR m n k)
        (ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1))
        (ofNat 4 * nA * deltaR m n k)
        (ofNat 2 * cabs w * nA * nB * epsR m n k)
        (ofNat 4 * ofNat m * C_e1 * deltaR m n k)
        (ofNat 4 * ofNat m * C_e2 * epsR m n k)
        (vecNorm m (W_vec m n z ζ w (k - 1)))
      have hQ : (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) * epsR m n k =
          ofNat 2 * cabs w * nA * nB * epsR m n k + ofNat 4 * ofNat m * C_e2 * epsR m n k := R.add_mul _ _ _
      have hCd : C_del * deltaR m n k = ofNat 4 * nA * deltaR m n k + ofNat 4 * ofNat m * C_e1 * deltaR m n k :=
        R.add_mul _ _ _
      rw [hQ, hCd]; exact h1
    rw [hcomb] at hsum5
    -- Bound the quadratic coefficient by Δ / 8 (using hq1 and hqk: each <= Δ / 16, sum = Δ / 8)!
    have hq_le : ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) +
        (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) * epsR m n k ≤ Δ / ofNat 8 := by
      have hnn1 : 0 ≤ ofNat 2 * (cabs w / ofNat m) * nA :=
        mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hwm_nn) (matNorm_nonneg hm1 _)
      have hnn2 : 0 ≤ ofNat 2 * cabs w * nA * nB :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (cabs_nonneg w))
          (matNorm_nonneg hm1 _)) (matNorm_nonneg hm1 _)
      have hnn3 : 0 ≤ ofNat 4 * ofNat m * C_e2 :=
        mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) (le_of_lt (ofNat_pos (by omega : 0 < m))))
          (mul_nonneg (rsum_nonneg (fun j => mul_nonneg (cabs_nonneg _) (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ))) _)) _)
            (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)))
      have hp1 : ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) ≤ Δ / ofNat 16 := by
        have hle : ofNat 2 * (cabs w / ofNat m) * nA ≤ C_quad := by
          show ofNat 2 * (cabs w / ofNat m) * nA ≤
            ofNat 2 * (cabs w / ofNat m) * nA + ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2
          have hnn23 : 0 ≤ ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2 := by
            have := R.add_le_add hnn2 hnn3; rwa [R.add_zero] at this
          rw [R.add_assoc]; have := add_le_add_left hnn23 (ofNat 2 * (cabs w / ofNat m) * nA); rwa [R.add_zero] at this
        exact le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hepsk1_pos)) hq1
      have hp2 : (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) * epsR m n k ≤ Δ / ofNat 16 := by
        have hle : ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2 ≤ C_quad := by
          show ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2 ≤
            ofNat 2 * (cabs w / ofNat m) * nA + ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2
          rw [R.add_assoc]
          have h1 := add_le_add_left hnn1 (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2)
          rw [R.add_zero] at h1
          rwa [R.add_comm (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) (ofNat 2 * (cabs w / ofNat m) * nA)] at h1
        exact le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hepsk_pos)) hqk
      have h16 : Δ / ofNat 16 + Δ / ofNat 16 = Δ / ofNat 8 := by
        have h16eq : ofNat 16 = ofNat 2 * ofNat 8 := by rw [← ofNat_mul]
        have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
        have h8ne : ofNat 8 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 8))
        change Δ * R.inv (ofNat 16) + Δ * R.inv (ofNat 16) = Δ * R.inv (ofNat 8)
        rw [← R.add_mul, h16eq, inv_mul_eq h2ne h8ne]
        have h2d : Δ + Δ = ofNat 2 * Δ := by rw [ofNat_two_eq, R.add_mul, R.one_mul]
        rw [h2d, R.mul_comm (R.inv (ofNat 8)) (R.inv (ofNat 2)), ← R.mul_assoc (ofNat 2 * Δ),
            R.mul_assoc (ofNat 2) Δ (R.inv (ofNat 2)), R.mul_comm Δ (R.inv (ofNat 2)),
            ← R.mul_assoc (ofNat 2) (R.inv (ofNat 2)) Δ, R.mul_inv_cancel h2ne, R.one_mul]
      rw [← h16]; exact R.add_le_add hp1 hp2
    have h8 : Δ / ofNat 8 + Δ / ofNat 8 = Δ / ofNat 4 := by
      have h8eq : ofNat 8 = ofNat 2 * ofNat 4 := by rw [← ofNat_mul]
      have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
      have h4ne : ofNat 4 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 4))
      change Δ * R.inv (ofNat 8) + Δ * R.inv (ofNat 8) = Δ * R.inv (ofNat 4)
      rw [← R.add_mul, h8eq, inv_mul_eq h2ne h4ne]
      have h2d : Δ + Δ = ofNat 2 * Δ := by rw [ofNat_two_eq, R.add_mul, R.one_mul]
      rw [h2d, R.mul_comm (R.inv (ofNat 4)) (R.inv (ofNat 2)), ← R.mul_assoc (ofNat 2 * Δ),
          R.mul_assoc (ofNat 2) Δ (R.inv (ofNat 2)), R.mul_comm Δ (R.inv (ofNat 2)),
          ← R.mul_assoc (ofNat 2) (R.inv (ofNat 2)) Δ, R.mul_inv_cancel h2ne, R.one_mul]
    have hstep_le : μ / ofNat m + Δ / ofNat 8 +
        (ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) +
         (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) * epsR m n k) ≤ μ / ofNat m + Δ / ofNat 4 := by
      have h1 := add_le_add_left hq_le (μ / ofNat m + Δ / ofNat 8)
      have hR : μ / ofNat m + Δ / ofNat 8 + Δ / ofNat 8 = μ / ofNat m + Δ / ofNat 4 := by
        rw [R.add_assoc, h8]
      rwa [hR] at h1
    have hcoeff_le : 1 + (μ / ofNat m + Δ / ofNat 8 +
        (ofNat 2 * (cabs w / ofNat m) * nA * epsR m n (k - 1) +
         (ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2) * epsR m n k)) * epsR m n k + C_del * deltaR m n k ≤
        1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k + C_del * deltaR m n k :=
      R.add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right hstep_le (le_of_lt hepsk_pos)) 1) (R.le_refl _)
    exact le_trans htri (le_trans hsum5 (mul_le_mul_of_nonneg_right hcoeff_le hW0_nn))
  -- Factor 1 + a + b <= (1 + a) * (1 + 2 * b) since 1 + a >= 1/2 and b >= 0!
  have h1a_ge_half : R.inv (ofNat 2) ≤ 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k := by
    have hμ_lo : -(cabs w) ≤ μ := by
      have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
      exact le_trans (rabs_le_iff.mp (rabs_re_le_cabs w)).1 h0
    have h1 : -(cabs w / ofNat m) ≤ μ / ofNat m := by
      change -(cabs w * R.inv (ofNat m)) ≤ μ * R.inv (ofNat m)
      rw [← R.neg_mul]; exact mul_le_mul_of_nonneg_right hμ_lo (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
    have h2 : -(cabs w / ofNat m) ≤ μ / ofNat m + Δ / ofNat 4 := by
      have hnn := le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))
      have := add_le_add_left hnn (μ / ofNat m); rw [R.add_zero] at this; exact le_trans h1 this
    have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hepsk_pos)
    rw [R.neg_mul] at h3
    have h4 := add_le_add_left (le_trans (neg_le_neg hwhalf) h3) 1
    have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
    have hhalf_eq : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
      calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
        _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h2_pos)
    have hL : 1 + -R.inv (ofNat 2) = R.inv (ofNat 2) := by
      conv => lhs; rw [← hhalf_eq]
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [hL] at h4
  have hb_nn : 0 ≤ C_del * deltaR m n k := by
    have hC_nn : 0 ≤ C_del := by
      have h1 : 0 ≤ ofNat 4 * nA := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) (matNorm_nonneg hm1 _)
      have h2 : 0 ≤ ofNat 4 * ofNat m * C_e1 :=
        mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) (le_of_lt (ofNat_pos (by omega : 0 < m))))
          (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
            (le_trans (le_of_lt zero_lt_one) (by have := add_le_add_left (cabs_nonneg w) 1; rwa [R.add_zero] at this)))
      have := R.add_le_add h1 h2; rwa [R.add_zero] at this
    exact mul_nonneg hC_nn (le_of_lt (deltaR_pos hm1 (by omega) (by omega)))
  have hfac : 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k + C_del * deltaR m n k ≤
      (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) * (1 + ofNat 2 * C_del * deltaR m n k) := by
    let a := 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k
    let b := C_del * deltaR m n k
    show a + b ≤ a * (1 + ofNat 2 * C_del * deltaR m n k)
    rw [R.mul_assoc (ofNat 2) C_del, R.mul_add, R.mul_one]
    apply add_le_add_left _ a
    have h1 := mul_le_mul_of_nonneg_right h1a_ge_half (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hb_nn)
    have hL : R.inv (ofNat 2) * (ofNat 2 * b) = b := by
      rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))), R.one_mul]
    rwa [hL] at h1
  exact le_trans hadd_bd (mul_le_mul_of_nonneg_right hfac hW0_nn)


/-! ## Section 6: Upper Bound on |P_mn|, Exponential Growth, and Main Disproof of Question 5 for All m >= 3 -/

/-- Reversing the index of a product: rprod (fun k => f (n - k)) a L = rprod f (n + 1 - (a + L)) L. -/
theorem rprod_rev (f : Nat → R) (n a L : Nat) (h : a + L ≤ n + 1) :
    rprod (fun k => f (n - k)) a L = rprod f (n + 1 - (a + L)) L := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    have hshift : ∀ (g : Nat → R) (b M : Nat), rprod g b (M + 1) = g b * rprod g (b + 1) M := by
      intro g b M; induction M with
      | zero => unfold rprod; rw [Nat.add_zero]; show 1 * g b = g b * 1; rw [R.one_mul, R.mul_one]
      | succ M ihM =>
        change rprod g b (M + 1) * g (b + (M + 1)) = g b * (rprod g (b + 1) M * g (b + 1 + M))
        have hidx : b + (M + 1) = b + 1 + M := by omega
        rw [ihM, R.mul_assoc, hidx]
    calc rprod (fun k => f (n - k)) a (L + 1)
        = rprod (fun k => f (n - k)) a L * f (n - (a + L)) := rfl
      _ = rprod f (n + 1 - (a + L)) L * f (n - (a + L)) := by rw [ih a (by omega)]
      _ = f (n - (a + L)) * rprod f (n + 1 - (a + L)) L := R.mul_comm _ _
      _ = f (n + 1 - (a + (L + 1))) * rprod f (n + 1 - (a + (L + 1)) + 1) L := by
          have h1 : n - (a + L) = n + 1 - (a + (L + 1)) := by omega
          have h2 : n + 1 - (a + L) = n + 1 - (a + (L + 1)) + 1 := by omega
          rw [h1, h2]
      _ = rprod f (n + 1 - (a + (L + 1))) (L + 1) := (hshift f (n + 1 - (a + (L + 1))) L).symm

/-- Bound on the product of (1 + C * deltaR m n k) from K1 to n - 2*m! -/
theorem rprod_deltaR_upper {m K1 : Nat} {C_del : R} (hm : 1 ≤ m) (hK1 : 1 ≤ K1) (hC : 0 ≤ C_del) :
    ∃ (S : Nat), ∀ n : Nat, K1 + 2 * m ≤ n → S ≤ n →
      rprod (fun k => 1 + C_del * deltaR m n k) K1 (n - 2 * m + 1 - K1) ≤
        rpow (ofNat 2) (2 * S) * rpow (ofNat n) (2 * S) := by
  obtain ⟨S, hS⟩ := exists_nat_gt (C_del * ofNat m)
  refine ⟨S, fun n hKn hSn => ?_⟩
  have h1 : rprod (fun k => 1 + C_del * deltaR m n k) K1 (n - 2 * m + 1 - K1) ≤
      rprod (fun k => (ofNat (k + S) / ofNat k) * (ofNat (n - k + S) / ofNat (n - k))) K1 (n - 2 * m + 1 - K1) := by
    apply rprod_le_rprod K1 (n - 2 * m + 1 - K1)
    · intro k hk1 hk2
      have hnn := mul_nonneg hC (le_of_lt (deltaR_pos (m := m) (n := n) (k := k) hm (by omega) (by omega)))
      have := add_le_add_left hnn 1; rw [R.add_zero] at this
      exact le_trans (le_of_lt zero_lt_one) this
    · intro k hk1 hk2
      have hk_pos : (0 : R) < ofNat k := ofNat_pos (by omega)
      have hnk_pos : (0 : R) < ofNat (n - k) := ofNat_pos (by omega)
      have hrat1 : ofNat (k + S) / ofNat k = 1 + ofNat S / ofNat k := by
        change ofNat (k + S) * R.inv (ofNat k) = 1 + ofNat S * R.inv (ofNat k)
        rw [ofNat_add, R.add_mul, R.mul_inv_cancel (ne_zero_of_pos hk_pos)]
      have hrat2 : ofNat (n - k + S) / ofNat (n - k) = 1 + ofNat S / ofNat (n - k) := by
        change ofNat (n - k + S) * R.inv (ofNat (n - k)) = 1 + ofNat S * R.inv (ofNat (n - k))
        rw [ofNat_add, R.add_mul, R.mul_inv_cancel (ne_zero_of_pos hnk_pos)]
      rw [hrat1, hrat2]
      have hprod_ge : 1 + ofNat S / ofNat k + ofNat S / ofNat (n - k) ≤
          (1 + ofNat S / ofNat k) * (1 + ofNat S / ofNat (n - k)) := by
        rw [R.add_mul, R.mul_add, R.mul_add, R.one_mul, R.one_mul, R.mul_one, ← R.add_assoc,
            R.add_assoc 1 (ofNat S / ofNat (n - k)) (ofNat S / ofNat k),
            R.add_comm (ofNat S / ofNat (n - k)) (ofNat S / ofNat k),
            ← R.add_assoc 1 (ofNat S / ofNat k) (ofNat S / ofNat (n - k))]
        have hnn : 0 ≤ (ofNat S / ofNat k) * (ofNat S / ofNat (n - k)) :=
          mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le S)) (le_of_lt (inv_pos hk_pos)))
            (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le S)) (le_of_lt (inv_pos hnk_pos)))
        have := add_le_add_left hnn (1 + ofNat S / ofNat k + ofNat S / ofNat (n - k))
        rwa [R.add_zero] at this
      have hdel_le : C_del * deltaR m n k ≤ ofNat S / ofNat k + ofNat S / ofNat (n - k) := by
        unfold deltaR
        rw [R.mul_add]
        have hS_le : C_del * ofNat m ≤ ofNat S := le_of_lt hS
        have ha : C_del * (ofNat m / ofNat k) ≤ ofNat S / ofNat k := by
          change C_del * (ofNat m * R.inv (ofNat k)) ≤ ofNat S * R.inv (ofNat k)
          rw [← R.mul_assoc]; exact mul_le_mul_of_nonneg_right hS_le (le_of_lt (inv_pos hk_pos))
        have hb : C_del * (ofNat m / ofNat (n - k)) ≤ ofNat S / ofNat (n - k) := by
          change C_del * (ofNat m * R.inv (ofNat (n - k))) ≤ ofNat S * R.inv (ofNat (n - k))
          rw [← R.mul_assoc]; exact mul_le_mul_of_nonneg_right hS_le (le_of_lt (inv_pos hnk_pos))
        exact R.add_le_add ha hb
      exact le_trans (by rw [R.add_assoc]; exact add_le_add_left hdel_le 1) hprod_ge
  rw [rprod_mul] at h1
  -- Bound both products by (n + S)^S <= (2 * n)^S = 2^S * n^S!
  have hp1 : rprod (fun k => ofNat (k + S) / ofNat k) K1 (n - 2 * m + 1 - K1) ≤ rpow (ofNat (n + S)) S := by
    have h := telescoping_upper_bound (K := K1) (N := n - 2 * m + 1) (s := S) hK1 (by omega)
    have hle : ofNat (n - 2 * m + 1 + S) ≤ ofNat (n + S) :=
      ofRat_le_iff.mpr (by exact_mod_cast (by omega : n - 2 * m + 1 + S ≤ n + S))
    exact le_trans h (rpow_le_rpow (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) hle S)
  have hp2 : rprod (fun k => ofNat (n - k + S) / ofNat (n - k)) K1 (n - 2 * m + 1 - K1) ≤ rpow (ofNat (n + S)) S := by
    have hrev := rprod_rev (fun j => ofNat (j + S) / ofNat j) n K1 (n - 2 * m + 1 - K1) (by omega)
    rw [hrev]
    have hstart : n + 1 - (K1 + (n - 2 * m + 1 - K1)) = 2 * m := by omega
    rw [hstart]
    have hlen : n - 2 * m + 1 - K1 = (n + 1 - K1) - 2 * m := by omega
    rw [hlen]
    have h := telescoping_upper_bound (K := 2 * m) (N := n + 1 - K1) (s := S) (by omega) (by omega)
    have hle : ofNat (n + 1 - K1 + S) ≤ ofNat (n + S) :=
      ofRat_le_iff.mpr (by exact_mod_cast (by omega : n + 1 - K1 + S ≤ n + S))
    exact le_trans h (rpow_le_rpow (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) hle S)
  have hnn1 : 0 ≤ rprod (fun k => ofNat (k + S) / ofNat k) K1 (n - 2 * m + 1 - K1) :=
    le_of_lt (rprod_pos (fun k hk1 _ => div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
  have hnn2 : 0 ≤ rprod (fun k => ofNat (n - k + S) / ofNat (n - k)) K1 (n - 2 * m + 1 - K1) :=
    le_of_lt (rprod_pos (fun k hk1 hk2 => div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))
  have hprod_le : rprod (fun k => ofNat (k + S) / ofNat k) K1 (n - 2 * m + 1 - K1) *
      rprod (fun k => ofNat (n - k + S) / ofNat (n - k)) K1 (n - 2 * m + 1 - K1) ≤
      rpow (ofNat (n + S)) S * rpow (ofNat (n + S)) S :=
    le_trans (mul_le_mul_of_nonneg_right hp1 hnn2) (mul_le_mul_of_nonneg_left hp2 (rpow_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) S))
  have h2n : ofNat (n + S) ≤ ofNat 2 * ofNat n := by
    rw [← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast (by omega : n + S ≤ 2 * n))
  have hpow2n : rpow (ofNat (n + S)) S * rpow (ofNat (n + S)) S ≤ rpow (ofNat 2) (2 * S) * rpow (ofNat n) (2 * S) := by
    rw [← rpow_add, ← rpow_mul_base]
    have h2S : S + S = 2 * S := by omega
    rw [h2S]
    exact rpow_le_rpow (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) h2n (2 * S)
  exact le_trans h1 (le_trans hprod_le hpow2n)

/-- Crude initial bound on cabs (dpVal m n z k) for all k <= n:
    cabs (dpVal m n z k) <= rpow (1 + Zsum) k! -/
theorem cabs_dpVal_crude {m n : Nat} (z : Nat → C) :
    ∀ k : Nat, k ≤ n →
      cabs (dpVal m n z k) ≤ rpow (1 + rsum (fun i => cabs (z i)) m) k := by
  let Z := 1 + rsum (fun i => cabs (z i)) m
  have hZ_ge1 : (1 : R) ≤ Z := by
    have := add_le_add_left (rsum_nonneg (fun i => cabs_nonneg (z i)) m) 1
    rwa [R.add_zero] at this
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge1
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkn
    cases k with
    | zero =>
      unfold dpVal; rw [cabs_one, rpow_zero]; exact R.le_refl 1
    | succ k =>
      unfold dpVal
      have hsum_le : cabs (csum (fun i => if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0) m) ≤
          rsum (fun i => cabs (z i)) m * rpow Z k := by
        have h1 := cabs_csum_le (fun i => if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0) m
        have h2 : rsum (fun i => cabs (if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0)) m ≤
            rsum (fun i => cabs (z i) * rpow Z k) m := by
          have aux : ∀ L : Nat, rsum (fun i => cabs (if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0)) L ≤
              rsum (fun i => cabs (z i) * rpow Z k) L := fun L => by
            induction L with
            | zero => exact R.le_refl 0
            | succ L ihL =>
              unfold rsum; apply R.add_le_add ihL
              by_cases hle : L + 1 ≤ k + 1
              · simp only [hle, ↓reduceIte, cabs_mul]
                have hdp := ih (k + 1 - (L + 1)) (by omega) (by omega)
                have hmono : rpow Z (k + 1 - (L + 1)) ≤ rpow Z k := by
                  have aux2 : ∀ a b : Nat, a ≤ b → rpow Z a ≤ rpow Z b := fun a b hab => by
                    induction hab with
                    | refl => exact R.le_refl _
                    | @step b _ ihb =>
                      rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hZ_ge1 (rpow_nonneg (le_of_lt hZ_pos) b)
                      rw [R.mul_one] at this; exact le_trans ihb this
                  exact aux2 _ _ (by omega)
                exact mul_le_mul_of_nonneg_left (le_trans hdp hmono) (cabs_nonneg _)
              · simp only [hle, ↓reduceIte, cabs_zero]
                exact mul_nonneg (cabs_nonneg _) (rpow_nonneg (le_of_lt hZ_pos) k)
          exact aux m
        have hpull : ∀ (f : Nat → R) (c : R) (N : Nat), rsum (fun j => f j * c) N = rsum f N * c := fun f c N => by
          induction N with | zero => unfold rsum; rw [R.zero_mul] | succ N ihN => unfold rsum; rw [ihN, R.add_mul]
        rw [hpull] at h2
        exact le_trans h1 h2
      have hle_Z : rsum (fun i => cabs (z i)) m * rpow Z k ≤ rpow Z (k + 1) := by
        rw [rpow_succ, R.mul_comm (rpow Z k) Z]
        have h1 : rsum (fun i => cabs (z i)) m ≤ Z := by
          have := add_le_add_left (le_of_lt zero_lt_one) (rsum (fun i => cabs (z i)) m)
          rw [R.add_zero] at this; rwa [R.add_comm] at this
        exact mul_le_mul_of_nonneg_right h1 (rpow_nonneg (le_of_lt hZ_pos) k)
      by_cases hlt : k + 1 < n
      · simp only [hlt, ↓reduceIte, cabs_mul]
        have hd_pos : (0 : R) < ofNat (denomNat n (k + 1)) := ofNat_pos (denomNat_pos (by omega) hlt)
        rw [cabs_ofR_nonneg (le_of_lt (inv_pos hd_pos))]
        have hd_ge1 : (1 : R) ≤ ofNat (denomNat n (k + 1)) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ k + 1) hlt)
        have hinv_le1 : R.inv (ofNat (denomNat n (k + 1))) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hd_ge1 (le_of_lt (inv_pos hd_pos))
          rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hd_pos)] at this
        have hmul := mul_le_mul_of_nonneg_right hinv_le1 (cabs_nonneg (csum (fun i => if i + 1 ≤ k + 1 then z i * dpVal m n z (k + 1 - (i + 1)) else 0) m))
        rw [R.one_mul] at hmul
        exact le_trans hmul (le_trans hsum_le hle_Z)
      · simp only [hlt, ↓reduceIte]
        exact le_trans hsum_le hle_Z

/-- Main upper bound theorem for cabs (P_mn m n z)! -/
theorem upper_bound_P_mn {m K1 : Nat} {z : Nat → C} {ζ w : C} {μ Δ : R}
    (hm : 3 ≤ m) (hK1 : 2 * m + 1 ≤ K1)
    (hζ_ne : ζ ≠ 0) (hζm : cpow ζ m = z (m - 1))
    (hw_mul : w * cpow ζ (m - 1) = z (m - 2))
    (hμ_ge : ∀ j, j < m → (w * cpow (omega m) j).re ≤ μ)
    (hΔ_pos : 0 < Δ) :
    ∃ (N0 D_up : Nat) (c_up : R),
      0 < c_up ∧
      ∀ n : Nat, N0 ≤ n → K1 + 2 * m < n →
        cabs (P_mn m n z) ≤
          c_up * rpow (ofNat n) D_up *
            R.inv (scaleR m n (cabs ζ) (n - m)) *
            rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
  have hm1 : 1 ≤ m := by omega
  let C_e1 : R := ofNat (m + m * 2 ^ m) * (1 + cabs w)
  let C_e2 : R := rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) (m - 2) * ofNat (2 ^ m)
  let nA : R := matNorm m (matA m w)
  let nB : R := matNorm m (matB m)
  let C_quad : R := ofNat 2 * (cabs w / ofNat m) * nA + ofNat 2 * cabs w * nA * nB + ofNat 4 * ofNat m * C_e2
  let C_del : R := ofNat 4 * nA + ofNat 4 * ofNat m * C_e1
  have hnA_nn : 0 ≤ nA := matNorm_nonneg hm1 _
  have hnB_nn : 0 ≤ nB := matNorm_nonneg hm1 _
  have hwm_nn : 0 ≤ cabs w / ofNat m := mul_nonneg (cabs_nonneg w) (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
  have hCe1_nn : 0 ≤ C_e1 :=
    mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
      (le_trans (le_of_lt zero_lt_one) (by have := add_le_add_left (cabs_nonneg w) 1; rwa [R.add_zero] at this))
  have hCe2_nn : 0 ≤ C_e2 :=
    mul_nonneg (rsum_nonneg (fun j => mul_nonneg (cabs_nonneg _) (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ_ne))) _)) _)
      (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
  have hCq_nn : 0 ≤ C_quad := by
    have h1 : 0 ≤ ofNat 2 * (cabs w / ofNat m) * nA := mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hwm_nn) hnA_nn
    have h2 : 0 ≤ ofNat 2 * cabs w * nA * nB := mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (cabs_nonneg w)) hnA_nn) hnB_nn
    have h3 : 0 ≤ ofNat 4 * ofNat m * C_e2 := mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) (le_of_lt (ofNat_pos (by omega : 0 < m)))) hCe2_nn
    have h12 := R.add_le_add h1 h2; rw [R.add_zero] at h12
    have h123 := R.add_le_add h12 h3; rwa [R.add_zero] at h123
  have hCdel_nn : 0 ≤ C_del := by
    have h1 : 0 ≤ ofNat 4 * nA := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) hnA_nn
    have h2 : 0 ≤ ofNat 4 * ofNat m * C_e1 := mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) (le_of_lt (ofNat_pos (by omega : 0 < m)))) hCe1_nn
    have := R.add_le_add h1 h2; rwa [R.add_zero] at this
  -- Choose M_eps large enough that eps <= 1 / M_eps satisfies ALL 6 hypotheses of vecNorm_W_step!
  let M_eps : R := ofNat 2 * nA + ofNat 2 * (cabs w / ofNat m) +
    (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) + C_quad * (ofNat 16 / Δ) + 1
  have hMeps_pos : 0 < M_eps := by
    have h1 : 0 ≤ ofNat 2 * nA := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hnA_nn
    have h2 : 0 ≤ ofNat 2 * (cabs w / ofNat m) := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hwm_nn
    have h3 : 0 ≤ (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) :=
      mul_nonneg (mul_nonneg hwm_nn hwm_nn) (le_of_lt (div_pos (ofNat_pos (by decide : 0 < 4)) hΔ_pos))
    have h4 : 0 ≤ C_quad * (ofNat 16 / Δ) :=
      mul_nonneg hCq_nn (le_of_lt (div_pos (ofNat_pos (by decide : 0 < 16)) hΔ_pos))
    have s1 := R.add_le_add h1 h2; rw [R.add_zero] at s1
    have s2 := R.add_le_add s1 h3; rw [R.add_zero] at s2
    have s3 := R.add_le_add s2 h4; rw [R.add_zero] at s3
    have s4 := add_le_add_left s3 1; rw [R.add_zero, R.add_comm] at s4
    exact lt_of_lt_of_le zero_lt_one s4
  obtain ⟨N1, hN1_ge2, hN1⟩ := exists_epsR_small m hm1 (inv_pos hMeps_pos)
  -- Telescoping bound on rprod (1 + 2 * C_del * deltaR)!
  obtain ⟨S, hS⟩ := rprod_deltaR_upper (m := m) (K1 := K1) (C_del := ofNat 2 * C_del)
    hm1 (by omega) (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hCdel_nn)
  -- Constants for initial bound, end-of-interval bound, and P_mn conversion!
  let Z1 : R := 1 + rsum (fun i => cabs (z i)) m
  let r_max : R := 1 + R.inv (cabs ζ)
  let C_init : R := (1 + nA) * rpow r_max K1 * rpow Z1 K1
  let M_end : R := 1 + rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) m * rpow (ofNat (3 * m)) m
  let C_P : R := 1 + rsum (fun i => cabs (z i) * rpow (cabs ζ) (m - (i + 1))) m
  have hZ1_pos : 0 < Z1 := lt_of_lt_of_le zero_lt_one (by have := add_le_add_left (rsum_nonneg (fun i => cabs_nonneg (z i)) m) 1; rwa [R.add_zero] at this)
  have hrmax_pos : 0 < r_max := lt_of_lt_of_le zero_lt_one (by have := add_le_add_left (le_of_lt (inv_pos (cabs_pos hζ_ne))) 1; rwa [R.add_zero] at this)
  have hCinit_pos : 0 < C_init :=
    mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (by have := add_le_add_left hnA_nn 1; rwa [R.add_zero] at this))
      (rpow_pos hrmax_pos K1)) (rpow_pos hZ1_pos K1)
  have hMend_ge1 : (1 : R) ≤ M_end := by
    have h3m_nn : (0 : R) ≤ ofNat (3 * m) := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le (3 * m))
    have hnn := mul_nonneg (rsum_nonneg (fun i => mul_nonneg (cabs_nonneg (z i)) (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ_ne))) (i + 1))) m)
      (rpow_nonneg h3m_nn m)
    show 1 ≤ 1 + rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) m * rpow (ofNat (3 * m)) m
    have h1 := add_le_add_left hnn 1; rwa [R.add_zero] at h1
  have hMend_pos : 0 < M_end := lt_of_lt_of_le zero_lt_one hMend_ge1
  have hCP_pos : 0 < C_P := lt_of_lt_of_le zero_lt_one (by
    show 1 ≤ 1 + rsum (fun i => cabs (z i) * rpow (cabs ζ) (m - (i + 1))) m
    have h1 := add_le_add_left (rsum_nonneg (fun i => mul_nonneg (cabs_nonneg (z i)) (rpow_nonneg (cabs_nonneg ζ) (m - (i + 1)))) m) 1
    rwa [R.add_zero] at h1)
  let c_up : R := C_P * rpow M_end (2 * m) * ofNat 2 * ofNat m * C_init * rpow (ofNat 2) (2 * S)
  have hcup_pos : 0 < c_up :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hCP_pos (rpow_pos hMend_pos (2 * m)))
      (ofNat_pos (by decide : 0 < 2))) (ofNat_pos (by omega : 0 < m))) hCinit_pos)
      (rpow_pos (ofNat_pos (by decide : 0 < 2)) (2 * S))
  refine ⟨max (max N1 S) (K1 + 3 * m), 2 * K1 + 2 * S, c_up, hcup_pos, ?_⟩
  intro n hn hK1n
  have hn_N1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hn_S : S ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have heps_small : ∀ k : Nat, 1 ≤ k → k < n → epsR m n k ≤ R.inv M_eps :=
    fun k hk1 hkn => hN1 n k hn_N1 hk1 hkn
  -- Helper: from epsR <= 1 / M_eps, derive all 6 hypotheses of vecNorm_W_step for any 1 <= j < n!
  have hstep_hyps : ∀ j : Nat, 1 ≤ j → j < n →
      epsR m n j * nA ≤ R.inv (ofNat 2) ∧
      epsR m n j * nA ≤ 1 ∧
      (cabs w / ofNat m) * epsR m n j ≤ R.inv (ofNat 2) ∧
      (cabs w / ofNat m) * (cabs w / ofNat m) * epsR m n j ≤ Δ / ofNat 4 ∧
      C_quad * epsR m n j ≤ Δ / ofNat 16 := by
    intro j hj1 hjn
    have hej_pos : 0 < epsR m n j := inv_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos hj1 hjn)))
    have hMej : M_eps * epsR m n j ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (heps_small j hj1 hjn) (le_of_lt hMeps_pos)
      rwa [R.mul_inv_cancel (ne_zero_of_pos hMeps_pos)] at this
    have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
    have h4_pos : (0 : R) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
    have h16_pos : (0 : R) < ofNat 16 := ofNat_pos (by decide : 0 < 16)
    have hterm_le : ∀ a b : R, 0 ≤ a → 0 ≤ b → a ≤ a + b := fun a b _ hb => by
      have := add_le_add_left hb a; rwa [R.add_zero] at this
    have hterm_le' : ∀ a b : R, 0 ≤ a → 0 ≤ b → b ≤ a + b := fun a b ha _ => by
      have := add_le_add_left ha b; rw [R.add_zero] at this; rwa [R.add_comm] at this
    have hn1 : 0 ≤ ofNat 2 * nA := mul_nonneg (le_of_lt h2_pos) hnA_nn
    have hn2 : 0 ≤ ofNat 2 * (cabs w / ofNat m) := mul_nonneg (le_of_lt h2_pos) hwm_nn
    have hn3 : 0 ≤ (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) :=
      mul_nonneg (mul_nonneg hwm_nn hwm_nn) (le_of_lt (div_pos h4_pos hΔ_pos))
    have hn4 : 0 ≤ C_quad * (ofNat 16 / Δ) := mul_nonneg hCq_nn (le_of_lt (div_pos h16_pos hΔ_pos))
    have hsum12 : 0 ≤ ofNat 2 * nA + ofNat 2 * (cabs w / ofNat m) := by have := R.add_le_add hn1 hn2; rwa [R.add_zero] at this
    have hsum123 : 0 ≤ ofNat 2 * nA + ofNat 2 * (cabs w / ofNat m) + (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) := by
      have := R.add_le_add hsum12 hn3; rwa [R.add_zero] at this
    have hsum1234 : 0 ≤ ofNat 2 * nA + ofNat 2 * (cabs w / ofNat m) + (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) + C_quad * (ofNat 16 / Δ) := by
      have := R.add_le_add hsum123 hn4; rwa [R.add_zero] at this
    have hA_le : ofNat 2 * nA ≤ M_eps :=
      le_trans (hterm_le _ _ hn1 hn2) (le_trans (hterm_le _ _ hsum12 hn3) (le_trans (hterm_le _ _ hsum123 hn4) (hterm_le _ _ hsum1234 (le_of_lt zero_lt_one))))
    have hw_le : ofNat 2 * (cabs w / ofNat m) ≤ M_eps :=
      le_trans (hterm_le' _ _ hn1 hn2) (le_trans (hterm_le _ _ hsum12 hn3) (le_trans (hterm_le _ _ hsum123 hn4) (hterm_le _ _ hsum1234 (le_of_lt zero_lt_one))))
    have hwsq_le : (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) ≤ M_eps :=
      le_trans (hterm_le' _ _ hsum12 hn3) (le_trans (hterm_le _ _ hsum123 hn4) (hterm_le _ _ hsum1234 (le_of_lt zero_lt_one)))
    have hq_le : C_quad * (ofNat 16 / Δ) ≤ M_eps :=
      le_trans (hterm_le' _ _ hsum123 hn4) (hterm_le _ _ hsum1234 (le_of_lt zero_lt_one))
    have h1 : epsR m n j * nA ≤ R.inv (ofNat 2) := by
      have ha := le_trans (mul_le_mul_of_nonneg_right hA_le (le_of_lt hej_pos)) hMej
      have hb := mul_le_mul_of_nonneg_left ha (le_of_lt (inv_pos h2_pos))
      rw [R.mul_one, ← R.mul_assoc, ← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h2_pos), R.one_mul, R.mul_comm] at hb
      exact hb
    have hhalf_le1 : R.inv (ofNat 2) ≤ 1 := by
      have h2ge1 : (1 : R) ≤ ofNat 2 := ofRat_le_iff.mpr (by exact_mod_cast (by decide : 1 ≤ 2))
      have := mul_le_mul_of_nonneg_left h2ge1 (le_of_lt (inv_pos h2_pos))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos h2_pos)] at this
    have h3 : (cabs w / ofNat m) * epsR m n j ≤ R.inv (ofNat 2) := by
      have ha := le_trans (mul_le_mul_of_nonneg_right hw_le (le_of_lt hej_pos)) hMej
      have hb := mul_le_mul_of_nonneg_left ha (le_of_lt (inv_pos h2_pos))
      rw [R.mul_one, ← R.mul_assoc, ← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h2_pos), R.one_mul] at hb
      exact hb
    have h4 : (cabs w / ofNat m) * (cabs w / ofNat m) * epsR m n j ≤ Δ / ofNat 4 := by
      have ha := le_trans (mul_le_mul_of_nonneg_right hwsq_le (le_of_lt hej_pos)) hMej
      have hb := mul_le_mul_of_nonneg_right ha (le_of_lt (div_pos hΔ_pos h4_pos))
      rw [R.one_mul] at hb
      have h4Δ : (ofNat 4 / Δ) * (Δ / ofNat 4) = 1 := by
        change (ofNat 4 * R.inv Δ) * (Δ * R.inv (ofNat 4)) = 1
        rw [R.mul_assoc, ← R.mul_assoc (R.inv Δ) Δ, R.inv_mul_cancel (ne_zero_of_pos hΔ_pos), R.one_mul,
            R.mul_inv_cancel (ne_zero_of_pos h4_pos)]
      have heq : (cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ) * epsR m n j * (Δ / ofNat 4) =
          (cabs w / ofNat m) * (cabs w / ofNat m) * epsR m n j := by
        rw [R.mul_assoc ((cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ)), R.mul_comm (epsR m n j),
            ← R.mul_assoc ((cabs w / ofNat m) * (cabs w / ofNat m) * (ofNat 4 / Δ)),
            R.mul_assoc ((cabs w / ofNat m) * (cabs w / ofNat m)), h4Δ, R.mul_one]
      rwa [heq] at hb
    have h5 : C_quad * epsR m n j ≤ Δ / ofNat 16 := by
      have ha := le_trans (mul_le_mul_of_nonneg_right hq_le (le_of_lt hej_pos)) hMej
      have hb := mul_le_mul_of_nonneg_right ha (le_of_lt (div_pos hΔ_pos h16_pos))
      rw [R.one_mul] at hb
      have h16Δ : (ofNat 16 / Δ) * (Δ / ofNat 16) = 1 := by
        change (ofNat 16 * R.inv Δ) * (Δ * R.inv (ofNat 16)) = 1
        rw [R.mul_assoc, ← R.mul_assoc (R.inv Δ) Δ, R.inv_mul_cancel (ne_zero_of_pos hΔ_pos), R.one_mul,
            R.mul_inv_cancel (ne_zero_of_pos h16_pos)]
      have heq : C_quad * (ofNat 16 / Δ) * epsR m n j * (Δ / ofNat 16) = C_quad * epsR m n j := by
        rw [R.mul_assoc (C_quad * (ofNat 16 / Δ)), R.mul_comm (epsR m n j),
            ← R.mul_assoc (C_quad * (ofNat 16 / Δ)), R.mul_assoc C_quad, h16Δ, R.mul_one]
      rwa [heq] at hb
    exact ⟨h1, le_trans h1 hhalf_le1, h3, h4, h5⟩
  -- Step 1: Initial bound vecNorm m (W_vec (K1 - 1)) <= C_init * n^(2*K1)!
  have hW_init : vecNorm m (W_vec m n z ζ w (K1 - 1)) ≤ C_init * rpow (ofNat n) (2 * K1) := by
    have hV_init : vecNorm m (compVec m n z ζ (K1 - 1)) ≤ rpow r_max K1 * rpow Z1 K1 * rpow (ofNat n) (2 * K1) := by
      rw [vecNorm_le_iff hm1]; intro r hr
      unfold compVec cVal
      rw [cabs_mul, cabs_scaleC hm1 hζ_ne (by omega)]
      have hdp := cabs_dpVal_crude (m := m) (n := n) z (K1 - 1 - r) (by omega)
      have hZ_ge1 : (1 : R) ≤ Z1 := by have := add_le_add_left (rsum_nonneg (fun i => cabs_nonneg (z i)) m) 1; rwa [R.add_zero] at this
      have hdp_K1 : cabs (dpVal m n z (K1 - 1 - r)) ≤ rpow Z1 K1 := by
        have aux : ∀ a b : Nat, a ≤ b → rpow Z1 a ≤ rpow Z1 b := fun a b hab => by
          induction hab with
          | refl => exact R.le_refl _
          | @step b _ ihb =>
            rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hZ_ge1 (rpow_nonneg (le_of_lt hZ1_pos) b)
            rw [R.mul_one] at this; exact le_trans ihb this
        exact le_trans hdp (aux _ K1 (by omega))
      have hsc_K1 : scaleR m n (cabs ζ) (K1 - 1 - r) ≤ rpow r_max K1 * rpow (ofNat n) (2 * K1) := by
        unfold scaleR
        have hr_ge1 : (1 : R) ≤ r_max := by have := add_le_add_left (le_of_lt (inv_pos (cabs_pos hζ_ne))) 1; rwa [R.add_zero] at this
        have h1 : rpow (R.inv (cabs ζ)) (K1 - 1 - r) ≤ rpow r_max K1 := by
          have ha : R.inv (cabs ζ) ≤ r_max := by
            have := add_le_add_left (le_of_lt zero_lt_one) (R.inv (cabs ζ)); rw [R.add_zero] at this; rwa [R.add_comm] at this
          have hb := rpow_le_rpow (le_of_lt (inv_pos (cabs_pos hζ_ne))) ha (K1 - 1 - r)
          have aux : ∀ a b : Nat, a ≤ b → rpow r_max a ≤ rpow r_max b := fun a b hab => by
            induction hab with
            | refl => exact R.le_refl _
            | @step b _ ihb =>
              rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hr_ge1 (rpow_nonneg (le_of_lt hrmax_pos) b)
              rw [R.mul_one] at this; exact le_trans ihb this
          exact le_trans hb (aux _ K1 (by omega))
        have h2 : rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (K1 - 1 - r) ≤ rpow (ofNat n) (2 * K1) := by
          have hnn_ge1 : (1 : R) ≤ ofNat (n * n) := ofRat_le_iff.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n))
          have hfac : ∀ j, 1 ≤ j → j < 1 + (K1 - 1 - r) → nthRoot m (ofNat (denomNat n j)) ≤ ofNat (n * n) := fun j hj1 hj2 => by
            have hd_le : denomNat n j ≤ n * n := by
              unfold denomNat
              have hsq : 4 * j * (n - j) ≤ (j + (n - j)) * (j + (n - j)) := by
                have h1' : ∀ a d : Nat, 4 * a * (a + d) ≤ (a + (a + d)) * (a + (a + d)) := fun a d => by
                  have heq : (a + (a + d)) * (a + (a + d)) = 4 * a * (a + d) + d * d := by
                    have h2a : a + (a + d) = 2 * a + d := by omega
                    rw [h2a, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
                    have p1 : 2 * a * (2 * a) = 4 * a * a := by grind
                    have p2 : 2 * a * d + d * (2 * a) = 4 * a * d := by grind
                    omega
                  omega
                by_cases hle : j ≤ n - j
                · have hr' := h1' j ((n - j) - j); have heq : j + ((n - j) - j) = n - j := by omega
                  rw [heq] at hr'; exact hr'
                · have hr' := h1' (n - j) (j - (n - j)); have heq : (n - j) + (j - (n - j)) = j := by omega
                  rw [heq] at hr'
                  have c1 : 4 * (n - j) * j = 4 * j * (n - j) := by rw [Nat.mul_assoc, Nat.mul_comm (n - j) j, ← Nat.mul_assoc]
                  have c2 : (n - j) + j = j + (n - j) := Nat.add_comm _ _
                  rwa [c1, c2] at hr'
              have hsum : j + (n - j) = n := by omega
              rwa [hsum] at hsq
            have hle_R : ofNat (denomNat n j) ≤ ofNat (n * n) := ofRat_le_iff.mpr (by exact_mod_cast hd_le)
            have hrt_le : nthRoot m (ofNat (denomNat n j)) ≤ nthRoot m (ofNat (n * n)) :=
              nthRoot_le_nthRoot hm1 (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) hle_R
            have hrt_nn : nthRoot m (ofNat (n * n)) ≤ ofNat (n * n) := by
              have hsub : ofNat (n * n) = 1 + (ofNat (n * n) - 1) := by
                rw [R.sub_eq_add_neg, R.add_comm 1, R.add_assoc, R.neg_add_cancel, R.add_zero]
              have hu0 : 0 ≤ ofNat (n * n) - 1 := by
                have := R.add_le_add hnn_ge1 (R.le_refl (-1)); rw [R.add_neg_cancel] at this; exact this
              rw [hsub]; exact nthRoot_le_one_add hm1 hu0
            exact le_trans hrt_le hrt_nn
          have hp := rprod_le_rprod (f := fun j => nthRoot m (ofNat (denomNat n j))) (g := fun _ => ofNat (n * n)) 1 (K1 - 1 - r)
            (fun j hj1 hj2 => nthRoot_nonneg hm1 (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))) hfac
          rw [rprod_const] at hp
          have hmono : rpow (ofNat (n * n)) (K1 - 1 - r) ≤ rpow (ofNat (n * n)) K1 := by
            have aux : ∀ a b : Nat, a ≤ b → rpow (ofNat (n * n)) a ≤ rpow (ofNat (n * n)) b := fun a b hab => by
              induction hab with
              | refl => exact R.le_refl _
              | @step b _ ihb =>
                rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hnn_ge1 (rpow_nonneg (le_trans (le_of_lt zero_lt_one) hnn_ge1) b)
                rw [R.mul_one] at this; exact le_trans ihb this
            exact aux _ K1 (by omega)
          have hpow2 : rpow (ofNat (n * n)) K1 = rpow (ofNat n) (2 * K1) := by
            rw [ofNat_mul]
            have aux : ∀ p : Nat, rpow (ofNat n * ofNat n) p = rpow (ofNat n) (2 * p) := fun p => by
              induction p with
              | zero => rfl
              | succ p ihp =>
                have h2p : 2 * (p + 1) = 2 * p + 2 := by omega
                rw [rpow_succ, ihp, h2p, rpow_add, rpow, rpow, rpow_zero, R.one_mul]
            exact aux K1
          rw [← hpow2]; exact le_trans hp hmono
        have hnn_p : 0 ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (K1 - 1 - r) :=
          le_of_lt (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm1 (ofNat_pos (denomNat_pos hj1 (by omega)))))
        exact le_trans (mul_le_mul_of_nonneg_right h1 hnn_p) (mul_le_mul_of_nonneg_left h2 (rpow_nonneg (le_of_lt hrmax_pos) K1))
      have hmul := le_trans (mul_le_mul_of_nonneg_right hsc_K1 (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left hdp_K1 (mul_nonneg (rpow_nonneg (le_of_lt hrmax_pos) K1) (rpow_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) (2 * K1))))
      have heq : rpow r_max K1 * rpow (ofNat n) (2 * K1) * rpow Z1 K1 = rpow r_max K1 * rpow Z1 K1 * rpow (ofNat n) (2 * K1) := by
        rw [R.mul_assoc (rpow r_max K1), R.mul_comm (rpow (ofNat n) (2 * K1)) (rpow Z1 K1), ← R.mul_assoc]
      rwa [heq] at hmul
    -- vecNorm (W (K1 - 1)) <= (1 + nA) * vecNorm (U (K1 - 1)) <= (1 + nA) * vecNorm (compVec (K1 - 1))!
    have hWU : vecNorm m (W_vec m n z ζ w (K1 - 1)) ≤ (1 + nA) * vecNorm m (U_vec m n z ζ (K1 - 1)) := by
      rw [vecNorm_le_iff hm1]; intro i hi
      unfold W_vec; rw [C.sub_eq_add_neg]
      have h1 := cabs_add_le (U_vec m n z ζ (K1 - 1) i) (-(ofR (epsR m n (K1 - 1)) * matVec m (matA m w) (U_vec m n z ζ (K1 - 1)) i))
      have hepsK_nn : 0 ≤ epsR m n (K1 - 1) := le_of_lt (inv_pos (nthRoot_pos (m := m) hm1 (ofNat_pos (denomNat_pos (n := n) (k := K1 - 1) (by omega) (by omega)))))
      rw [cabs_neg, cabs_mul, cabs_ofR_nonneg hepsK_nn] at h1
      have heps_le1 : epsR m n (K1 - 1) ≤ 1 := by
        unfold epsR
        have hd_ge1 : (1 : R) ≤ ofNat (denomNat n (K1 - 1)) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ K1 - 1) (by omega : K1 - 1 < n))
        have hrt1 : (1 : R) ≤ nthRoot m (ofNat (denomNat n (K1 - 1))) := by
          have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
            induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
          have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) hm1 (nthRoot_nonneg hm1 (le_of_lt zero_lt_one))
            (le_of_lt zero_lt_one) (by rw [nthRoot_pow hm1 (le_of_lt zero_lt_one), h1p m])
          rw [← hrt]; exact nthRoot_le_nthRoot hm1 (le_of_lt zero_lt_one) hd_ge1
        have hpos := nthRoot_pos (m := m) hm1 (ofNat_pos (denomNat_pos (by omega : 1 ≤ K1 - 1) (by omega : K1 - 1 < n)))
        have := mul_le_mul_of_nonneg_left hrt1 (le_of_lt (inv_pos hpos))
        rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hpos)] at this
      have hp1 := cabs_le_vecNorm hi (U_vec m n z ζ (K1 - 1))
      have hp2 : epsR m n (K1 - 1) * cabs (matVec m (matA m w) (U_vec m n z ζ (K1 - 1)) i) ≤ nA * vecNorm m (U_vec m n z ζ (K1 - 1)) := by
        have ha := mul_le_mul_of_nonneg_right heps_le1 (cabs_nonneg (matVec m (matA m w) (U_vec m n z ζ (K1 - 1)) i))
        rw [R.one_mul] at ha
        exact le_trans ha (le_trans (cabs_le_vecNorm hi _) (vecNorm_matVec_le hm1 _ _))
      have hsum := R.add_le_add hp1 hp2
      have hsum_eq : vecNorm m (U_vec m n z ζ (K1 - 1)) + nA * vecNorm m (U_vec m n z ζ (K1 - 1)) =
          (1 + nA) * vecNorm m (U_vec m n z ζ (K1 - 1)) := by rw [R.add_mul, R.one_mul]
      rw [hsum_eq] at hsum
      exact le_trans h1 hsum
    have hUV := vecNorm_dftInv_le hm1 (compVec m n z ζ (K1 - 1))
    have h1nA_nn : 0 ≤ 1 + nA := le_trans (le_of_lt zero_lt_one) (by have := add_le_add_left hnA_nn 1; rwa [R.add_zero] at this)
    have hfin := le_trans hWU (le_trans (mul_le_mul_of_nonneg_left hUV h1nA_nn) (mul_le_mul_of_nonneg_left hV_init h1nA_nn))
    have heq : (1 + nA) * (rpow r_max K1 * rpow Z1 K1 * rpow (ofNat n) (2 * K1)) = C_init * rpow (ofNat n) (2 * K1) := by
      show (1 + nA) * (rpow r_max K1 * rpow Z1 K1 * rpow (ofNat n) (2 * K1)) =
        (1 + nA) * rpow r_max K1 * rpow Z1 K1 * rpow (ofNat n) (2 * K1)
      rw [← R.mul_assoc, ← R.mul_assoc]
    rwa [heq] at hfin
  -- Step 2: Induction from K1 - 1 to n - 2 * m using vecNorm_W_step!
  have hind : ∀ L : Nat, K1 + L ≤ n - 2 * m + 1 →
      vecNorm m (W_vec m n z ζ w (K1 - 1 + L)) ≤
        C_init * rpow (ofNat n) (2 * K1) *
        rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L *
        rprod (fun k => 1 + ofNat 2 * C_del * deltaR m n k) K1 L := by
    intro L
    induction L with
    | zero =>
      intro _; rw [Nat.add_zero]; unfold rprod; rw [R.mul_one, R.mul_one]; exact hW_init
    | succ L ih =>
      intro hL
      have hk_eq : K1 - 1 + (L + 1) = K1 + L := by omega
      have hk1_eq : K1 + L - 1 = K1 - 1 + L := by omega
      rw [hk_eq]
      have hy1 := hstep_hyps (K1 + L - 1) (by omega) (by omega)
      have hy2 := hstep_hyps (K1 + L) (by omega) (by omega)
      have hstep := vecNorm_W_step hm hζ_ne hζm hw_mul hμ_ge hΔ_pos (by omega : 2 * m ≤ K1 + L) (by omega : K1 + L + 2 * m ≤ n)
        hy1.1 hy2.2.1 hy2.2.2.1 hy2.2.2.2.1 hy1.2.2.2.2 hy2.2.2.2.2
      rw [hk1_eq] at hstep
      have hfac_nn : 0 ≤ (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n (K1 + L)) * (1 + ofNat 2 * C_del * deltaR m n (K1 + L)) := by
        have h1 : 0 ≤ 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n (K1 + L) := by
          have hμ_lo : -(cabs w) ≤ μ := by
            have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
            exact le_trans (rabs_le_iff.mp (rabs_re_le_cabs w)).1 h0
          have hek := inv_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega : 1 ≤ K1 + L) (by omega : K1 + L < n))))
          have ha : -(cabs w / ofNat m) ≤ μ / ofNat m + Δ / ofNat 4 := by
            have h1' : -(cabs w / ofNat m) ≤ μ / ofNat m := by
              change -(cabs w * R.inv (ofNat m)) ≤ μ * R.inv (ofNat m)
              rw [← R.neg_mul]; exact mul_le_mul_of_nonneg_right hμ_lo (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
            have h2' := add_le_add_left (le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))) (μ / ofNat m)
            rw [R.add_zero] at h2'; exact le_trans h1' h2'
          have hb := mul_le_mul_of_nonneg_right ha (le_of_lt hek)
          rw [R.neg_mul] at hb
          have hc := add_le_add_left (le_trans (neg_le_neg hy2.2.2.1) hb) 1
          have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
          have hhalf : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
            calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
              _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
              _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h2_pos)
          have hL' : 1 + -R.inv (ofNat 2) = R.inv (ofNat 2) := by
            conv => lhs; rw [← hhalf]
            rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
          rw [hL'] at hc; exact le_trans (le_of_lt (inv_pos h2_pos)) hc
        have h2 : 0 ≤ 1 + ofNat 2 * C_del * deltaR m n (K1 + L) := by
          have := add_le_add_left (mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) hCdel_nn)
            (le_of_lt (deltaR_pos (m := m) (n := n) (k := K1 + L) hm1 (by omega) (by omega)))) 1
          rw [R.add_zero] at this; exact le_trans (le_of_lt zero_lt_one) this
        exact mul_nonneg h1 h2
      have hmul := le_trans hstep (mul_le_mul_of_nonneg_left (ih (by omega)) hfac_nn)
      have heq : (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n (K1 + L)) * (1 + ofNat 2 * C_del * deltaR m n (K1 + L)) *
            (C_init * rpow (ofNat n) (2 * K1) *
              rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L *
              rprod (fun k => 1 + ofNat 2 * C_del * deltaR m n k) K1 L) =
          C_init * rpow (ofNat n) (2 * K1) *
            rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (L + 1) *
            rprod (fun k => 1 + ofNat 2 * C_del * deltaR m n k) K1 (L + 1) := by
        let a := 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n (K1 + L)
        let b := 1 + ofNat 2 * C_del * deltaR m n (K1 + L)
        let C0 := C_init * rpow (ofNat n) (2 * K1)
        let P := rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L
        let Q := rprod (fun k => 1 + ofNat 2 * C_del * deltaR m n k) K1 L
        show (a * b) * (C0 * P * Q) = C0 * (P * a) * (Q * b)
        calc (a * b) * (C0 * P * Q)
            = (C0 * P * Q) * (a * b) := R.mul_comm _ _
          _ = C0 * P * (Q * (a * b)) := R.mul_assoc (C0 * P) Q (a * b)
          _ = C0 * P * (a * (Q * b)) := by congr 1; rw [← R.mul_assoc Q a b, R.mul_comm Q a, R.mul_assoc a Q b]
          _ = C0 * (P * a) * (Q * b) := by rw [← R.mul_assoc (C0 * P) a (Q * b), R.mul_assoc C0 P a]
      rwa [heq] at hmul
  -- Evaluate hind at L = n - 2 * m + 1 - K1!
  have hW_end := hind (n - 2 * m + 1 - K1) (by omega)
  have hidx_eq : K1 - 1 + (n - 2 * m + 1 - K1) = n - 2 * m := by omega
  rw [hidx_eq] at hW_end
  -- Convert W_vec (n - 2*m) to compVec (n - 2*m): vecNorm (compVec (n - 2*m)) <= 2 * m * vecNorm (W_vec (n - 2*m))!
  have hV_mid : vecNorm m (compVec m n z ζ (n - 2 * m)) ≤ ofNat 2 * ofNat m * vecNorm m (W_vec m n z ζ w (n - 2 * m)) := by
    have hU := vecNorm_U_le_two_W (m := m) (n := n) (z := z) (ζ := ζ) (w := w) (k := n - 2 * m)
      hm1 (by omega) (by omega) (hstep_hyps (n - 2 * m) (by omega) (by omega)).1
    have h1 : vecNorm m (compVec m n z ζ (n - 2 * m)) ≤ ofNat m * vecNorm m (U_vec m n z ζ (n - 2 * m)) := by
      have hfwd := vecNorm_dftFwd_le hm1 (U_vec m n z ζ (n - 2 * m))
      have heq : vecNorm m (compVec m n z ζ (n - 2 * m)) ≤ vecNorm m (dftFwd m (U_vec m n z ζ (n - 2 * m))) := by
        rw [vecNorm_le_iff hm1]; intro r hr
        rw [← dftFwd_dftInv hm1 (compVec m n z ζ (n - 2 * m)) hr]
        exact cabs_le_vecNorm hr _
      exact le_trans heq hfwd
    have h2 := mul_le_mul_of_nonneg_left hU (le_of_lt (ofNat_pos (by omega : 0 < m)))
    rw [← R.mul_assoc, R.mul_comm (ofNat m) (ofNat 2)] at h2
    exact le_trans h1 h2
  -- Step 3: Last 2 * m steps from n - 2 * m to n - 1!
  have hstep_end : ∀ k : Nat, n - 2 * m < k → k < n →
      vecNorm m (compVec m n z ζ k) ≤ M_end * vecNorm m (compVec m n z ζ (k - 1)) := by
    intro k hklo hkn
    rw [vecNorm_le_iff hm1]; intro r hr
    cases r with
    | zero =>
      unfold compVec; rw [Nat.sub_zero, cVal_recurrence hm1 hζ_ne (by omega) hkn]
      have h1 := cabs_csum_le (fun i => (z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1))) m
      -- Bound ratioR m n k (i + 1) <= (3 * m)^m!
      have hrat_bd : ∀ i : Nat, i < m → ratioR m n k (i + 1) ≤ rpow (ofNat (3 * m)) m := by
        intro i hi
        rw [ratioR_eq_epsR_mul_prod hm1 (by omega) (by omega) hkn (by omega)]
        have heps_pos := inv_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega : 1 ≤ k) hkn)))
        have heps_le1 : epsR m n k ≤ 1 := by
          unfold epsR
          have hd_ge1 : (1 : R) ≤ ofNat (denomNat n k) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ k) hkn)
          have hrt1 : (1 : R) ≤ nthRoot m (ofNat (denomNat n k)) := by
            have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
              induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
            have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) hm1 (nthRoot_nonneg hm1 (le_of_lt zero_lt_one))
              (le_of_lt zero_lt_one) (by rw [nthRoot_pow hm1 (le_of_lt zero_lt_one), h1p m])
            rw [← hrt]; exact nthRoot_le_nthRoot hm1 (le_of_lt zero_lt_one) hd_ge1
          have hpos := nthRoot_pos (m := m) hm1 (ofNat_pos (denomNat_pos (by omega : 1 ≤ k) hkn))
          have := mul_le_mul_of_nonneg_left hrt1 (le_of_lt (inv_pos hpos))
          rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos hpos)] at this
        have heps_pow_le1 : rpow (epsR m n k) (m - (i + 1)) ≤ 1 := by
          have aux : ∀ p : Nat, rpow (epsR m n k) p ≤ 1 := fun p => by
            induction p with
            | zero => rw [rpow_zero]; exact R.le_refl 1
            | succ p ihp =>
              rw [rpow_succ]; have := mul_le_mul_of_nonneg_left heps_le1 (rpow_nonneg (le_of_lt heps_pos) p)
              rw [R.mul_one] at this; exact le_trans this ihp
          exact aux _
        have hprod_bd : rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (i + 1)) (i + 1) ≤ rpow (ofNat (3 * m)) m := by
          have hp := rprod_le_rprod
            (f := fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k)))
            (g := fun _ => ofNat (3 * m)) (k + 1 - (i + 1)) (i + 1)
            (fun j hj1 hj2 => le_of_lt (div_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) (by omega))))
              (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) hkn)))))
            (fun j hj1 hj2 => by
              have hdk_pos : (0 : R) < ofNat (denomNat n k) := ofNat_pos (denomNat_pos (by omega) hkn)
              have hdj_pos : (0 : R) < ofNat (denomNat n j) := ofNat_pos (denomNat_pos (by omega) (by omega))
              rw [nthRoot_div hm1 (le_of_lt hdj_pos) hdk_pos]
              have hd_le : denomNat n j ≤ (3 * m) * denomNat n k := by
                unfold denomNat
                have h1 : 4 * j ≤ 4 * k := by omega
                have h2 : n - j ≤ (3 * m) * (n - k) := by
                  have ha : n - j ≤ 3 * m := by omega
                  have hb : 1 ≤ n - k := by omega
                  exact Nat.le_trans ha (by simpa using Nat.mul_le_mul_left (3 * m) hb)
                have hmul := Nat.mul_le_mul h1 h2
                have heq : 4 * k * ((3 * m) * (n - k)) = (3 * m) * (4 * k * (n - k)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (4 * k) (3 * m), Nat.mul_assoc]
                rwa [heq] at hmul
              have hrat_le : ofNat (denomNat n j) / ofNat (denomNat n k) ≤ ofNat (3 * m) := by
                have h1 : ofNat (denomNat n j) ≤ ofNat (3 * m) * ofNat (denomNat n k) := by
                  rw [← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast hd_le)
                have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hdk_pos))
                rwa [R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hdk_pos), R.mul_one] at h2
              have h3m_ge1 : (1 : R) ≤ ofNat (3 * m) := ofRat_le_iff.mpr (by exact_mod_cast (by omega : 1 ≤ 3 * m))
              have hrt3m : nthRoot m (ofNat (3 * m)) ≤ ofNat (3 * m) := by
                have hsub : ofNat (3 * m) = 1 + (ofNat (3 * m) - 1) := by
                  rw [R.sub_eq_add_neg, R.add_comm 1, R.add_assoc, R.neg_add_cancel, R.add_zero]
                have hu0 : 0 ≤ ofNat (3 * m) - 1 := by
                  have := R.add_le_add h3m_ge1 (R.le_refl (-1)); rw [R.add_neg_cancel] at this; exact this
                rw [hsub]; exact nthRoot_le_one_add hm1 hu0
              exact le_trans (nthRoot_le_nthRoot hm1 (le_of_lt (div_pos hdj_pos hdk_pos)) hrat_le) hrt3m)
          rw [rprod_const] at hp
          have h3m_ge1 : (1 : R) ≤ ofNat (3 * m) := ofRat_le_iff.mpr (by exact_mod_cast (by omega : 1 ≤ 3 * m))
          have hmono : rpow (ofNat (3 * m)) (i + 1) ≤ rpow (ofNat (3 * m)) m := by
            have aux : ∀ a b : Nat, a ≤ b → rpow (ofNat (3 * m)) a ≤ rpow (ofNat (3 * m)) b := fun a b hab => by
              induction hab with
              | refl => exact R.le_refl _
              | @step b _ ihb =>
                rw [rpow_succ]; have := mul_le_mul_of_nonneg_left h3m_ge1 (rpow_nonneg (le_trans (le_of_lt zero_lt_one) h3m_ge1) b)
                rw [R.mul_one] at this; exact le_trans ihb this
            exact aux _ m (by omega)
          exact le_trans hp hmono
        have hnn_p : 0 ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j)) / nthRoot m (ofNat (denomNat n k))) (k + 1 - (i + 1)) (i + 1) :=
          le_of_lt (rprod_pos (fun j hj1 hj2 => div_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) (by omega))))
            (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) hkn)))))
        exact le_trans (mul_le_mul_of_nonneg_right heps_pow_le1 hnn_p) (by rwa [R.one_mul])
      have hsum_le : rsum (fun i => cabs ((z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1)))) m ≤
          rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) m * rpow (ofNat (3 * m)) m * vecNorm m (compVec m n z ζ (k - 1)) := by
        have aux : ∀ L : Nat, L ≤ m →
            rsum (fun i => cabs ((z i * cpow (C.inv ζ) (i + 1) * ofR (ratioR m n k (i + 1))) * cVal m n z ζ (k - (i + 1)))) L ≤
            rsum (fun i => (cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) * (rpow (ofNat (3 * m)) m * vecNorm m (compVec m n z ζ (k - 1)))) L := by
          intro L hLm; induction L with
          | zero => exact R.le_refl 0
          | succ L ihL =>
            unfold rsum; apply R.add_le_add (ihL (by omega))
            rw [cabs_mul, cabs_mul, cabs_mul, cabs_cpow, cabs_inv_eq hζ_ne]
            have hr_nn : 0 ≤ ratioR m n k (L + 1) := by
              unfold ratioR
              exact mul_nonneg (le_of_lt (inv_pos (ofNat_pos (denomNat_pos (by omega) hkn))))
                (le_of_lt (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega) (by omega))))))
            rw [cabs_ofR_nonneg hr_nn, R.mul_assoc (cabs (z L) * rpow (R.inv (cabs ζ)) (L + 1))]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (cabs_nonneg _) (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ_ne))) (L + 1)))
            have hcv : cabs (cVal m n z ζ (k - (L + 1))) ≤ vecNorm m (compVec m n z ζ (k - 1)) := by
              have hEq : k - (L + 1) = (k - 1) - L := by omega
              rw [hEq]; exact cabs_le_vecNorm (by omega : L < m) (compVec m n z ζ (k - 1))
            exact le_trans (mul_le_mul_of_nonneg_right (hrat_bd L (by omega)) (cabs_nonneg _))
              (mul_le_mul_of_nonneg_left hcv (rpow_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) m))
        have hpull : ∀ (f : Nat → R) (c : R) (N : Nat), rsum (fun j => f j * c) N = rsum f N * c := fun f c N => by
          induction N with | zero => unfold rsum; rw [R.zero_mul] | succ N ihN => unfold rsum; rw [ihN, R.add_mul]
        have h2 := aux m (Nat.le_refl m)
        rw [hpull, ← R.mul_assoc] at h2; exact h2
      have hle_M : rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) m * rpow (ofNat (3 * m)) m ≤ M_end := by
        have := add_le_add_left (le_of_lt zero_lt_one) (rsum (fun i => cabs (z i) * rpow (R.inv (cabs ζ)) (i + 1)) m * rpow (ofNat (3 * m)) m)
        rw [R.add_zero] at this; rwa [R.add_comm] at this
      exact le_trans h1 (le_trans hsum_le (mul_le_mul_of_nonneg_right hle_M (vecNorm_nonneg hm1 _)))
    | succ r =>
      unfold compVec
      have hEq : k - (r + 1) = (k - 1) - r := by omega
      rw [hEq]
      have h1 := cabs_le_vecNorm (by omega : r < m) (compVec m n z ζ (k - 1))
      have h2 := mul_le_mul_of_nonneg_right hMend_ge1 (vecNorm_nonneg hm1 (compVec m n z ζ (k - 1)))
      rw [R.one_mul] at h2
      exact le_trans h1 h2
  have hV_end : vecNorm m (compVec m n z ζ (n - 1)) ≤ rpow M_end (2 * m) * vecNorm m (compVec m n z ζ (n - 2 * m)) := by
    have aux : ∀ d : Nat, d ≤ 2 * m - 1 →
        vecNorm m (compVec m n z ζ (n - 2 * m + d)) ≤ rpow M_end d * vecNorm m (compVec m n z ζ (n - 2 * m)) := by
      intro d hd; induction d with
      | zero => rw [Nat.add_zero, rpow_zero, R.one_mul]; exact R.le_refl _
      | succ d ihd =>
        have h1 := hstep_end (n - 2 * m + (d + 1)) (by omega) (by omega)
        have hsub : n - 2 * m + (d + 1) - 1 = n - 2 * m + d := by omega
        rw [hsub] at h1
        have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (ihd (by omega)) (le_of_lt hMend_pos))
        rwa [← R.mul_assoc, R.mul_comm M_end (rpow M_end d), ← rpow_succ] at h2
    have h1 := aux (2 * m - 1) (Nat.le_refl _)
    have hidx : n - 2 * m + (2 * m - 1) = n - 1 := by omega
    rw [hidx] at h1
    have hmono : rpow M_end (2 * m - 1) ≤ rpow M_end (2 * m) := by
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      conv => rhs; rw [h2m]; rw [rpow_succ]
      have := mul_le_mul_of_nonneg_left hMend_ge1 (rpow_nonneg (le_of_lt hMend_pos) (2 * m - 1))
      rwa [R.mul_one] at this
    exact le_trans h1 (mul_le_mul_of_nonneg_right hmono (vecNorm_nonneg hm1 _))
  -- Step 4: Bound cabs (P_mn m n z) <= C_P * scaleR(n - m)^{-1} * vecNorm (compVec (n - 1))!
  have hP_bd : cabs (P_mn m n z) ≤ C_P * R.inv (scaleR m n (cabs ζ) (n - m)) * vecNorm m (compVec m n z ζ (n - 1)) := by
    unfold P_mn
    have hn_eq : n = (n - 1) + 1 := by omega
    conv => lhs; arg 1; rw [hn_eq]; unfold dpVal
    rw [← hn_eq]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have h1 := cabs_csum_le (fun i => if i + 1 ≤ n then z i * dpVal m n z (n - (i + 1)) else 0) m
    have hsc_nm_pos : 0 < scaleR m n (cabs ζ) (n - m) := by
      unfold scaleR
      exact mul_pos (rpow_pos (inv_pos (cabs_pos hζ_ne)) (n - m))
        (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm1 (ofNat_pos (denomNat_pos hj1 (by omega)))))
    have hterm : ∀ i : Nat, i < m →
        cabs (if i + 1 ≤ n then z i * dpVal m n z (n - (i + 1)) else 0) ≤
          (cabs (z i) * rpow (cabs ζ) (m - (i + 1))) * (R.inv (scaleR m n (cabs ζ) (n - m)) * vecNorm m (compVec m n z ζ (n - 1))) := by
      intro i hi
      have hle : i + 1 ≤ n := by omega
      simp only [hle, ↓reduceIte, cabs_mul]
      have hsc_pos : 0 < scaleR m n (cabs ζ) (n - (i + 1)) := by
        unfold scaleR
        exact mul_pos (rpow_pos (inv_pos (cabs_pos hζ_ne)) (n - (i + 1)))
          (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm1 (ofNat_pos (denomNat_pos hj1 (by omega)))))
      have hdp_eq : cabs (dpVal m n z (n - (i + 1))) = R.inv (scaleR m n (cabs ζ) (n - (i + 1))) * cabs (cVal m n z ζ (n - (i + 1))) := by
        unfold cVal; rw [cabs_mul, cabs_scaleC hm1 hζ_ne (by omega), ← R.mul_assoc,
            R.inv_mul_cancel (ne_zero_of_pos hsc_pos), R.one_mul]
      rw [hdp_eq]
      -- Ratio: scaleR(n - m) / scaleR(n - (i + 1)) <= |ζ|^{m - (i + 1)}!
      have hsc_ratio : R.inv (scaleR m n (cabs ζ) (n - (i + 1))) ≤ rpow (cabs ζ) (m - (i + 1)) * R.inv (scaleR m n (cabs ζ) (n - m)) := by
        have hrel : scaleR m n (cabs ζ) (n - m) ≤ rpow (cabs ζ) (m - (i + 1)) * scaleR m n (cabs ζ) (n - (i + 1)) := by
          unfold scaleR
          have hsub_eq : n - (i + 1) = (n - m) + (m - (i + 1)) := by omega
          have hpow_eq : rpow (cabs ζ) (m - (i + 1)) * rpow (R.inv (cabs ζ)) (n - (i + 1)) = rpow (R.inv (cabs ζ)) (n - m) := by
            conv => lhs; rhs; rw [hsub_eq]; rw [rpow_add]
            rw [R.mul_comm (rpow (R.inv (cabs ζ)) (n - m)), ← R.mul_assoc]
            have hcancel : ∀ p : Nat, rpow (cabs ζ) p * rpow (R.inv (cabs ζ)) p = 1 := fun p => by
              induction p with
              | zero => rw [rpow_zero, rpow_zero, R.one_mul]
              | succ p ihp =>
                rw [rpow_succ, rpow_succ, R.mul_assoc, ← R.mul_assoc (cabs ζ) (rpow (R.inv (cabs ζ)) p),
                    R.mul_comm (cabs ζ) (rpow (R.inv (cabs ζ)) p), R.mul_assoc (rpow (R.inv (cabs ζ)) p),
                    ← R.mul_assoc, ihp, R.one_mul, R.mul_inv_cancel (ne_zero_of_pos (cabs_pos hζ_ne))]
            rw [hcancel, R.one_mul]
          have hprod_ge : rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (n - m) ≤
              rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (n - (i + 1)) := by
            conv => rhs; rw [hsub_eq]; rw [rprod_split]
            have htail_ge1 : (1 : R) ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j))) (1 + (n - m)) (m - (i + 1)) := by
              have h1' := rprod_le_rprod (f := fun _ => (1 : R)) (g := fun j => nthRoot m (ofNat (denomNat n j)))
                (1 + (n - m)) (m - (i + 1)) (fun _ _ _ => le_of_lt zero_lt_one) (fun j hj1 hj2 => by
                  have hd_ge1 : (1 : R) ≤ ofNat (denomNat n j) := ofRat_le_iff.mpr (by exact_mod_cast denomNat_pos (by omega : 1 ≤ j) (by omega : j < n))
                  have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
                    induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
                  have hrt : nthRoot m 1 = 1 := nthRoot_unique (m := m) hm1 (nthRoot_nonneg hm1 (le_of_lt zero_lt_one))
                    (le_of_lt zero_lt_one) (by rw [nthRoot_pow hm1 (le_of_lt zero_lt_one), h1p m])
                  rw [← hrt]; exact nthRoot_le_nthRoot hm1 (le_of_lt zero_lt_one) hd_ge1)
              have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
                induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
              rwa [rprod_const, h1p] at h1'
            have hnn_p : 0 ≤ rprod (fun j => nthRoot m (ofNat (denomNat n j))) 1 (n - m) :=
              le_of_lt (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm1 (ofNat_pos (denomNat_pos hj1 (by omega)))))
            have := mul_le_mul_of_nonneg_left htail_ge1 hnn_p
            rwa [R.mul_one] at this
          rw [← R.mul_assoc, hpow_eq]
          exact mul_le_mul_of_nonneg_left hprod_ge (rpow_nonneg (le_of_lt (inv_pos (cabs_pos hζ_ne))) (n - m))
        have hmul := mul_le_mul_of_nonneg_right hrel (mul_nonneg (le_of_lt (inv_pos hsc_nm_pos)) (le_of_lt (inv_pos hsc_pos)))
        have p1 : scaleR m n (cabs ζ) (n - m) * (R.inv (scaleR m n (cabs ζ) (n - m)) * R.inv (scaleR m n (cabs ζ) (n - (i + 1)))) =
            R.inv (scaleR m n (cabs ζ) (n - (i + 1))) := by
          rw [← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hsc_nm_pos), R.one_mul]
        have p2 : rpow (cabs ζ) (m - (i + 1)) * scaleR m n (cabs ζ) (n - (i + 1)) *
            (R.inv (scaleR m n (cabs ζ) (n - m)) * R.inv (scaleR m n (cabs ζ) (n - (i + 1)))) =
            rpow (cabs ζ) (m - (i + 1)) * R.inv (scaleR m n (cabs ζ) (n - m)) := by
          rw [R.mul_assoc (rpow (cabs ζ) (m - (i + 1))), R.mul_comm (R.inv (scaleR m n (cabs ζ) (n - m))),
              ← R.mul_assoc (scaleR m n (cabs ζ) (n - (i + 1))), R.mul_inv_cancel (ne_zero_of_pos hsc_pos), R.one_mul]
        rwa [p1, p2] at hmul
      have hcv : cabs (cVal m n z ζ (n - (i + 1))) ≤ vecNorm m (compVec m n z ζ (n - 1)) := by
        have hEq : n - (i + 1) = (n - 1) - i := by omega
        rw [hEq]; exact cabs_le_vecNorm hi (compVec m n z ζ (n - 1))
      have ha := le_trans (mul_le_mul_of_nonneg_right hsc_ratio (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left hcv (mul_nonneg (rpow_nonneg (cabs_nonneg ζ) _) (le_of_lt (inv_pos hsc_nm_pos))))
      have hb := mul_le_mul_of_nonneg_left ha (cabs_nonneg (z i))
      have heq : cabs (z i) * (rpow (cabs ζ) (m - (i + 1)) * R.inv (scaleR m n (cabs ζ) (n - m)) * vecNorm m (compVec m n z ζ (n - 1))) =
          cabs (z i) * rpow (cabs ζ) (m - (i + 1)) * (R.inv (scaleR m n (cabs ζ) (n - m)) * vecNorm m (compVec m n z ζ (n - 1))) := by
        rw [R.mul_assoc (rpow (cabs ζ) (m - (i + 1))), ← R.mul_assoc (cabs (z i))]
      rwa [heq] at hb
    have hsum_le : rsum (fun i => cabs (if i + 1 ≤ n then z i * dpVal m n z (n - (i + 1)) else 0)) m ≤
        rsum (fun i => cabs (z i) * rpow (cabs ζ) (m - (i + 1))) m * (R.inv (scaleR m n (cabs ζ) (n - m)) * vecNorm m (compVec m n z ζ (n - 1))) := by
      have aux : ∀ L : Nat, L ≤ m →
          rsum (fun i => cabs (if i + 1 ≤ n then z i * dpVal m n z (n - (i + 1)) else 0)) L ≤
          rsum (fun i => (cabs (z i) * rpow (cabs ζ) (m - (i + 1))) * (R.inv (scaleR m n (cabs ζ) (n - m)) * vecNorm m (compVec m n z ζ (n - 1)))) L := by
        intro L hLm; induction L with
        | zero => exact R.le_refl 0
        | succ L ihL => unfold rsum; exact R.add_le_add (ihL (by omega)) (hterm L (by omega))
      have hpull : ∀ (f : Nat → R) (c : R) (N : Nat), rsum (fun j => f j * c) N = rsum f N * c := fun f c N => by
        induction N with | zero => unfold rsum; rw [R.zero_mul] | succ N ihN => unfold rsum; rw [ihN, R.add_mul]
      have h2 := aux m (Nat.le_refl m)
      rw [hpull] at h2; exact h2
    have hle_CP : rsum (fun i => cabs (z i) * rpow (cabs ζ) (m - (i + 1))) m ≤ C_P := by
      have := add_le_add_left (le_of_lt zero_lt_one) (rsum (fun i => cabs (z i) * rpow (cabs ζ) (m - (i + 1))) m)
      rw [R.add_zero] at this; rwa [R.add_comm] at this
    have hfin := le_trans h1 (le_trans hsum_le (mul_le_mul_of_nonneg_right hle_CP (mul_nonneg (le_of_lt (inv_pos hsc_nm_pos)) (vecNorm_nonneg hm1 _))))
    rwa [← R.mul_assoc] at hfin
  -- Step 5: Chain hP_bd, hV_end, hV_mid, hW_end, and hS!
  have hS_bd := hS n (by omega) hn_S
  have hsc_nm_pos : 0 < scaleR m n (cabs ζ) (n - m) := by
    unfold scaleR
    exact mul_pos (rpow_pos (inv_pos (cabs_pos hζ_ne)) (n - m))
      (rprod_pos (fun j hj1 hj2 => nthRoot_pos hm1 (ofNat_pos (denomNat_pos hj1 (by omega)))))
  have hP_eps_nn : 0 ≤ rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
    apply le_of_lt; apply rprod_pos; intro k hk1 hk2
    have hy := hstep_hyps k (by omega) (by omega)
    have hμ_lo : -(cabs w) ≤ μ := by
      have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
      exact le_trans (rabs_le_iff.mp (rabs_re_le_cabs w)).1 h0
    have hek := inv_pos (nthRoot_pos hm1 (ofNat_pos (denomNat_pos (by omega : 1 ≤ k) (by omega : k < n))))
    have ha : -(cabs w / ofNat m) ≤ μ / ofNat m + Δ / ofNat 4 := by
      have h1' : -(cabs w / ofNat m) ≤ μ / ofNat m := by
        change -(cabs w * R.inv (ofNat m)) ≤ μ * R.inv (ofNat m)
        rw [← R.neg_mul]; exact mul_le_mul_of_nonneg_right hμ_lo (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
      have h2' := add_le_add_left (le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))) (μ / ofNat m)
      rw [R.add_zero] at h2'; exact le_trans h1' h2'
    have hb := mul_le_mul_of_nonneg_right ha (le_of_lt hek)
    rw [R.neg_mul] at hb
    have hc := add_le_add_left (le_trans (neg_le_neg hy.2.2.1) hb) 1
    have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
    have hhalf : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
      calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
        _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos h2_pos)
    have hL' : 1 + -R.inv (ofNat 2) = R.inv (ofNat 2) := by
      conv => lhs; rw [← hhalf]
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hL'] at hc; exact lt_of_lt_of_le (inv_pos h2_pos) hc
  have hW_end2 : vecNorm m (W_vec m n z ζ w (n - 2 * m)) ≤
      C_init * rpow (ofNat 2) (2 * S) * rpow (ofNat n) (2 * K1 + 2 * S) *
        rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
    have h1 := le_trans hW_end (mul_le_mul_of_nonneg_left hS_bd
      (mul_nonneg (mul_nonneg (le_of_lt hCinit_pos) (rpow_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) (2 * K1))) hP_eps_nn))
    have heq : C_init * rpow (ofNat n) (2 * K1) *
          rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1) *
          (rpow (ofNat 2) (2 * S) * rpow (ofNat n) (2 * S)) =
        C_init * rpow (ofNat 2) (2 * S) * rpow (ofNat n) (2 * K1 + 2 * S) *
          rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
      rw [rpow_add]
      let p1 := rpow (ofNat n) (2 * K1)
      let p2 := rpow (ofNat n) (2 * S)
      let t2 := rpow (ofNat 2) (2 * S)
      let P := rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1)
      show C_init * p1 * P * (t2 * p2) = C_init * t2 * (p1 * p2) * P
      calc C_init * p1 * P * (t2 * p2)
          = (C_init * p1 * (t2 * p2)) * P := by
            rw [R.mul_assoc (C_init * p1) P (t2 * p2), R.mul_comm P (t2 * p2), ← R.mul_assoc (C_init * p1)]
        _ = C_init * t2 * (p1 * p2) * P := by
            congr 1; rw [R.mul_assoc C_init p1 (t2 * p2), ← R.mul_assoc p1 t2 p2, R.mul_comm p1 t2,
              R.mul_assoc t2 p1 p2, ← R.mul_assoc C_init t2 (p1 * p2)]
    rwa [heq] at h1
  have hc1 := le_trans hV_end (mul_le_mul_of_nonneg_left (le_trans hV_mid (mul_le_mul_of_nonneg_left hW_end2
    (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (le_of_lt (ofNat_pos (by omega : 0 < m)))))) (rpow_nonneg (le_of_lt hMend_pos) (2 * m)))
  have hc2 := le_trans hP_bd (mul_le_mul_of_nonneg_left hc1 (mul_nonneg (le_of_lt hCP_pos) (le_of_lt (inv_pos hsc_nm_pos))))
  have hfin_eq : C_P * R.inv (scaleR m n (cabs ζ) (n - m)) *
        (rpow M_end (2 * m) * (ofNat 2 * ofNat m *
          (C_init * rpow (ofNat 2) (2 * S) * rpow (ofNat n) (2 * K1 + 2 * S) *
            rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1)))) =
      c_up * rpow (ofNat n) (2 * K1 + 2 * S) * R.inv (scaleR m n (cabs ζ) (n - m)) *
        rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
    let sc := R.inv (scaleR m n (cabs ζ) (n - m))
    let Me := rpow M_end (2 * m)
    let t2 := rpow (ofNat 2) (2 * S)
    let pN := rpow (ofNat n) (2 * K1 + 2 * S)
    let P := rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 (n - 2 * m + 1 - K1)
    show C_P * sc * (Me * (ofNat 2 * ofNat m * (C_init * t2 * pN * P))) =
      C_P * Me * ofNat 2 * ofNat m * C_init * t2 * pN * sc * P
    calc C_P * sc * (Me * (ofNat 2 * ofNat m * (C_init * t2 * pN * P)))
        = (C_P * (Me * (ofNat 2 * ofNat m * (C_init * t2 * pN * P)))) * sc := by
          rw [R.mul_assoc C_P sc, R.mul_comm sc, ← R.mul_assoc C_P]
      _ = (C_P * Me * ofNat 2 * ofNat m * C_init * t2 * pN * P) * sc := by
          congr 1
          rw [← R.mul_assoc (C_P), ← R.mul_assoc (C_P * Me), ← R.mul_assoc (C_P * Me),
              ← R.mul_assoc (C_P * Me * ofNat 2 * ofNat m), ← R.mul_assoc (C_P * Me * ofNat 2 * ofNat m),
              ← R.mul_assoc (C_P * Me * ofNat 2 * ofNat m)]
      _ = C_P * Me * ofNat 2 * ofNat m * C_init * t2 * pN * sc * P := by
          rw [R.mul_assoc (C_P * Me * ofNat 2 * ofNat m * C_init * t2 * pN) P sc, R.mul_comm P sc, ← R.mul_assoc]
  rwa [hfin_eq] at hc2

/-- Elementary 1-block Bernoulli growth lemma: for m >= 3, c_step > 0, D : Nat, c0 > 0, B : R, K1 : Nat,
    there exists N such that for all n >= N:
    B < c0 * n^{-D} * rprod (1 + c_step * epsR m n k) K1 (n - 2*m + 1 - K1)! -/
theorem superpolynomial_epsR_growth {m K1 D : Nat} {c_step c0 : R}
    (hm : 3 ≤ m) (hK1 : 1 ≤ K1) (hc_step : 0 < c_step) (hc0 : 0 < c0) (B : R) :
    ∃ N : Nat, K1 + 2 * m < N ∧ ∀ n : Nat, N ≤ n →
      B < c0 * R.inv (rpow (ofNat n) D) *
        rprod (fun k => 1 + c_step * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
  let Rexp : Nat := 3 * m * (D + 1)
  have hR_pos : 0 < Rexp :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (by omega : 0 < m)) (by omega : 0 < D + 1)
  let coeff : R := c0 * rpow (c_step * R.inv (ofNat (4 * Rexp))) Rexp
  have hcoeff_pos : 0 < coeff := mul_pos hc0 (rpow_pos (mul_pos hc_step (inv_pos (ofNat_pos (by omega)))) Rexp)
  obtain ⟨N_B, hN_B⟩ := exists_nat_gt (rabs B * R.inv coeff + 1)
  let N := max (max N_B (4 * Rexp * (2 * m + K1 + 1))) (K1 + 2 * m + 1)
  refine ⟨N, by omega, fun n hn => ?_⟩
  have h4R_bound : 4 * (2 * m + K1 + 1) ≤ n := by
    have h1 : 4 * 1 * (2 * m + K1 + 1) ≤ 4 * Rexp * (2 * m + K1 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hR_pos)
    have h2 : 4 * Rexp * (2 * m + K1 + 1) ≤ n :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_right N_B _) (Nat.le_max_left _ _)) hn
    omega
  have hL_ge : n / 2 ≤ n - 2 * m + 1 - K1 := by omega
  let q : Nat := (n - 2 * m + 1 - K1) / Rexp
  have hq_ge : n ≤ 4 * Rexp * q := by
    have h1 : n - 2 * m + 1 - K1 < Rexp * q + Rexp := by
      have := Nat.lt_div_mul_add (a := n - 2 * m + 1 - K1) (b := Rexp) hR_pos
      rwa [Nat.mul_comm ((n - 2 * m + 1 - K1) / Rexp) Rexp] at this
    have h2 : n ≤ 2 * (n - 2 * m + 1 - K1) := by omega
    have h3 : 4 * Rexp ≤ n := by
      have ha : 4 * Rexp * 1 ≤ 4 * Rexp * (2 * m + K1 + 1) := Nat.mul_le_mul_left _ (by omega)
      have hb : 4 * Rexp * (2 * m + K1 + 1) ≤ n :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right N_B _) (Nat.le_max_left _ _)) hn
      omega
    have h4 : 2 * Rexp ≤ 2 * Rexp * q := by
      have hq1 : 1 ≤ q := by
        cases hq : q with
        | zero =>
          rw [hq, Nat.mul_zero, Nat.zero_add] at h1
          omega
        | succ _ => exact Nat.succ_pos _
      simpa using Nat.mul_le_mul_left (2 * Rexp) hq1
    have h5 : 2 * (n - 2 * m + 1 - K1) ≤ 2 * Rexp * q + 2 * Rexp := by
      have := Nat.mul_le_mul_left 2 (Nat.le_of_lt h1)
      rwa [Nat.mul_add, ← Nat.mul_assoc] at this
    have h6 : 2 * Rexp * q + 2 * Rexp * q = 4 * Rexp * q := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hRq_le : Rexp * q ≤ n - 2 * m + 1 - K1 := Nat.mul_div_le (n - 2 * m + 1 - K1) Rexp
  -- Uniform lower bound u = c_step / nthRoot m (n * n) <= c_step * epsR m n k!
  let u : R := c_step * R.inv (nthRoot m (ofNat (n * n)))
  have hu_pos : 0 < u := mul_pos hc_step (inv_pos (nthRoot_pos (by omega) (ofNat_pos (Nat.mul_pos (by omega) (by omega)))))
  have hprod_ge_pow : rpow (1 + u) (Rexp * q) ≤ rprod (fun k => 1 + c_step * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
    have h1 : rpow (1 + u) (n - 2 * m + 1 - K1) ≤ rprod (fun k => 1 + c_step * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
      rw [← rprod_const (1 + u) K1 (n - 2 * m + 1 - K1)]
      apply rprod_le_rprod K1 (n - 2 * m + 1 - K1)
      · intro _ _ _; have := add_le_add_left (le_of_lt hu_pos) 1; rw [R.add_zero] at this; exact le_trans (le_of_lt zero_lt_one) this
      · intro k hk1 hk2
        apply add_le_add_left _ 1
        exact mul_le_mul_of_nonneg_left (epsR_uniform_lower (by omega) (by omega) (by omega)) (le_of_lt hc_step)
    have h1u_ge1 : (1 : R) ≤ 1 + u := by have := add_le_add_left (le_of_lt hu_pos) 1; rwa [R.add_zero] at this
    have hmono : rpow (1 + u) (Rexp * q) ≤ rpow (1 + u) (n - 2 * m + 1 - K1) := by
      have aux : ∀ a b : Nat, a ≤ b → rpow (1 + u) a ≤ rpow (1 + u) b := fun a b hab => by
        induction hab with
        | refl => exact R.le_refl _
        | @step b _ ihb =>
          rw [rpow_succ]; have := mul_le_mul_of_nonneg_left h1u_ge1 (rpow_nonneg (le_trans (le_of_lt zero_lt_one) h1u_ge1) b)
          rw [R.mul_one] at this; exact le_trans ihb this
      exact aux _ _ hRq_le
    exact le_trans hmono h1
  -- Split rpow (1 + u) (Rexp * q) = rpow (rpow (1 + u) q) Rexp >= rpow (ofNat q * u) Rexp!
  have hpow_mul : ∀ (x : R) (a b : Nat), rpow x (a * b) = rpow (rpow x b) a := fun x a b => by
    induction a with
    | zero => simp [rpow_zero]
    | succ a iha => rw [Nat.succ_mul, rpow_add, iha, rpow_succ]
  have hbern : ofNat q * u ≤ rpow (1 + u) q := by
    have h1 := bernoulli_r (le_of_lt hu_pos) q
    have h2 : ofNat q * u ≤ 1 + ofNat q * u := by
      have := add_le_add_left (le_of_lt zero_lt_one) (ofNat q * u); rw [R.add_zero] at this; rwa [R.add_comm] at this
    exact le_trans h2 h1
  have hpow_ge : rpow (ofNat q * u) Rexp ≤ rprod (fun k => 1 + c_step * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
    rw [hpow_mul] at hprod_ge_pow
    exact le_trans (rpow_le_rpow (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le q)) (le_of_lt hu_pos)) hbern Rexp) hprod_ge_pow
  -- Bound ofNat q * u >= (ofNat n / (4 * Rexp)) * c_step / nthRoot m (n * n)!
  have hq_R : ofNat n * R.inv (ofNat (4 * Rexp)) ≤ ofNat q := by
    have h1 : ofNat n ≤ ofNat (4 * Rexp) * ofNat q := by
      rw [← ofNat_mul]; exact ofRat_le_iff.mpr (by exact_mod_cast hq_ge)
    have h4R_pos : (0 : R) < ofNat (4 * Rexp) := ofNat_pos (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h4R_pos))
    rwa [R.mul_comm (ofNat (4 * Rexp)), R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos h4R_pos), R.mul_one] at h2
  have hqu_ge : (c_step * R.inv (ofNat (4 * Rexp))) * ofNat n * R.inv (nthRoot m (ofNat (n * n))) ≤ ofNat q * u := by
    have h1 := mul_le_mul_of_nonneg_right hq_R (le_of_lt hu_pos)
    have heq : ofNat n * R.inv (ofNat (4 * Rexp)) * u =
        c_step * R.inv (ofNat (4 * Rexp)) * ofNat n * R.inv (nthRoot m (ofNat (n * n))) := by
      show ofNat n * R.inv (ofNat (4 * Rexp)) * (c_step * R.inv (nthRoot m (ofNat (n * n)))) = _
      rw [← R.mul_assoc, R.mul_assoc (ofNat n), R.mul_comm (R.inv (ofNat (4 * Rexp))) c_step,
          ← R.mul_assoc (ofNat n), R.mul_comm (ofNat n) c_step, R.mul_assoc c_step (ofNat n),
          R.mul_comm (ofNat n) (R.inv (ofNat (4 * Rexp))), ← R.mul_assoc c_step]
    rwa [heq] at h1
  -- Take Rexp = 3 * m * (D + 1) power:
  -- rpow (inv (nthRoot m (n * n))) (3 * m * (D + 1)) = inv (n^(6 * (D + 1)))!
  have hn_pos : (0 : R) < ofNat n := ofNat_pos (by omega)
  have hnn_pos : (0 : R) < ofNat (n * n) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hrt_pow : rpow (R.inv (nthRoot m (ofNat (n * n)))) Rexp = R.inv (rpow (ofNat n) (6 * (D + 1))) := by
    have hR_eq : Rexp = (3 * (D + 1)) * m := by
      show 3 * m * (D + 1) = 3 * (D + 1) * m
      rw [Nat.mul_assoc, Nat.mul_comm m (D + 1), ← Nat.mul_assoc]
    rw [hR_eq, hpow_mul]
    have hinv_p : ∀ (x : R) (p : Nat), 0 < x → rpow (R.inv x) p = R.inv (rpow x p) := fun x p hx => by
      induction p with
      | zero =>
        rw [rpow_zero, rpow_zero]
        calc (1 : R) = 1 * R.inv 1 := (R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)).symm
          _ = R.inv 1 := R.one_mul _
      | succ p ihp =>
        rw [rpow_succ, ihp, rpow_succ, inv_mul_eq (ne_zero_of_pos (rpow_pos hx p)) (ne_zero_of_pos hx), R.mul_comm]
    rw [hinv_p _ m (nthRoot_pos (by omega) hnn_pos), nthRoot_pow (by omega) (le_of_lt hnn_pos),
        hinv_p _ (3 * (D + 1)) hnn_pos]
    congr 1; rw [ofNat_mul]
    have aux : ∀ p : Nat, rpow (ofNat n * ofNat n) p = rpow (ofNat n) (2 * p) := fun p => by
      induction p with
      | zero => rfl
      | succ p ihp =>
        have h2p : 2 * (p + 1) = 2 * p + 2 := by omega
        rw [rpow_succ, ihp, h2p, rpow_add, rpow, rpow, rpow_zero, R.one_mul]
    rw [aux (3 * (D + 1))]
    congr 1; omega
  have hmain_ge : coeff * ofNat n ≤ c0 * R.inv (rpow (ofNat n) D) *
      rprod (fun k => 1 + c_step * epsR m n k) K1 (n - 2 * m + 1 - K1) := by
    have h1 := le_trans (rpow_le_rpow (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc_step) (le_of_lt (inv_pos (ofNat_pos (by omega))))) (le_of_lt hn_pos))
      (le_of_lt (inv_pos (nthRoot_pos (by omega) hnn_pos)))) hqu_ge Rexp) hpow_ge
    rw [rpow_mul_base, rpow_mul_base, hrt_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hc0) (le_of_lt (inv_pos (rpow_pos hn_pos D))))
    -- Net exponent of n on LHS: Rexp - (6 * (D + 1) + D) = 3 * m * (D + 1) - 7 * D - 6 >= 1!
    have hexp : 6 * (D + 1) + D + 1 ≤ Rexp := by
      show 6 * (D + 1) + D + 1 ≤ 3 * m * (D + 1)
      have h9 : 9 * (D + 1) ≤ 3 * m * (D + 1) := Nat.mul_le_mul_right (D + 1) (by omega : 9 ≤ 3 * m)
      omega
    have hn_ge1 : (1 : R) ≤ ofNat n := ofRat_le_iff.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    have hnet : ofNat n ≤ R.inv (rpow (ofNat n) D) * (rpow (ofNat n) Rexp * R.inv (rpow (ofNat n) (6 * (D + 1)))) := by
      have hsplit : rpow (ofNat n) Rexp = rpow (ofNat n) (6 * (D + 1) + D + 1) * rpow (ofNat n) (Rexp - (6 * (D + 1) + D + 1)) := by
        have heq : Rexp = (6 * (D + 1) + D + 1) + (Rexp - (6 * (D + 1) + D + 1)) := by omega
        conv => lhs; rw [heq]
        exact rpow_add _ _ _
      have hrem_ge1 : (1 : R) ≤ rpow (ofNat n) (Rexp - (6 * (D + 1) + D + 1)) := by
        have aux : ∀ p : Nat, (1 : R) ≤ rpow (ofNat n) p := fun p => by
          induction p with
          | zero => rw [rpow_zero]; exact R.le_refl 1
          | succ p ihp =>
            rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hn_ge1 (le_trans (le_of_lt zero_lt_one) ihp)
            rw [R.mul_one] at this; exact le_trans ihp this
        exact aux _
      have hge1 : rpow (ofNat n) (6 * (D + 1) + D + 1) ≤ rpow (ofNat n) Rexp := by
        rw [hsplit]
        have h1' := mul_le_mul_of_nonneg_left hrem_ge1 (rpow_nonneg (le_of_lt hn_pos) (6 * (D + 1) + D + 1))
        rwa [R.mul_one] at h1'
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge1 (le_of_lt (inv_pos (rpow_pos hn_pos (6 * (D + 1))))))
        (le_of_lt (inv_pos (rpow_pos hn_pos D)))
      have hcancel : R.inv (rpow (ofNat n) D) * (rpow (ofNat n) (6 * (D + 1) + D + 1) * R.inv (rpow (ofNat n) (6 * (D + 1)))) = ofNat n := by
        rw [rpow_add, rpow_add, rpow_succ, rpow_zero, R.one_mul]
        have hdne : rpow (ofNat n) D ≠ 0 := ne_zero_of_pos (rpow_pos hn_pos D)
        have h6ne : rpow (ofNat n) (6 * (D + 1)) ≠ 0 := ne_zero_of_pos (rpow_pos hn_pos (6 * (D + 1)))
        let p6 := rpow (ofNat n) (6 * (D + 1))
        let pD := rpow (ofNat n) D
        calc R.inv pD * (p6 * pD * ofNat n * R.inv p6)
            = (R.inv pD * pD) * ((p6 * R.inv p6) * ofNat n) := by
              rw [R.mul_assoc (p6 * pD) (ofNat n) (R.inv p6), R.mul_comm (ofNat n) (R.inv p6),
                  ← R.mul_assoc (p6 * pD) (R.inv p6) (ofNat n), R.mul_assoc p6 pD (R.inv p6),
                  R.mul_comm pD (R.inv p6), ← R.mul_assoc p6 (R.inv p6) pD,
                  R.mul_comm (p6 * R.inv p6) pD, R.mul_assoc pD (p6 * R.inv p6) (ofNat n),
                  ← R.mul_assoc (R.inv pD) pD]
          _ = ofNat n := by rw [R.inv_mul_cancel hdne, R.mul_inv_cancel h6ne, R.one_mul, R.one_mul]
      rwa [hcancel] at hmul
    have h3 := mul_le_mul_of_nonneg_left hnet (le_of_lt hcoeff_pos)
    have hL_eq : coeff * (R.inv (rpow (ofNat n) D) * (rpow (ofNat n) Rexp * R.inv (rpow (ofNat n) (6 * (D + 1))))) =
        c0 * R.inv (rpow (ofNat n) D) * (rpow (c_step * R.inv (ofNat (4 * Rexp))) Rexp * rpow (ofNat n) Rexp * R.inv (rpow (ofNat n) (6 * (D + 1)))) := by
      let cR := rpow (c_step * R.inv (ofNat (4 * Rexp))) Rexp
      let iD := R.inv (rpow (ofNat n) D)
      let pR := rpow (ofNat n) Rexp
      let i6 := R.inv (rpow (ofNat n) (6 * (D + 1)))
      show (c0 * cR) * (iD * (pR * i6)) = c0 * iD * (cR * pR * i6)
      rw [R.mul_assoc c0 cR, ← R.mul_assoc cR iD, R.mul_comm cR iD, R.mul_assoc iD cR, ← R.mul_assoc c0 iD, ← R.mul_assoc cR pR i6]
    rw [hL_eq] at h3
    exact le_trans h3 h2
  -- Finally, B < coeff * ofNat n since N_B <= n and rabs B / coeff + 1 < N_B!
  have hB_lt : B < coeff * ofNat n := by
    have h1 : rabs B * R.inv coeff < ofNat n := by
      have ha : rabs B * R.inv coeff < rabs B * R.inv coeff + 1 := by
        have := add_lt_add_left zero_lt_one (rabs B * R.inv coeff); rwa [R.add_zero] at this
      have hb : ofNat N_B ≤ ofNat n := ofRat_le_iff.mpr (by exact_mod_cast (by omega : N_B ≤ n))
      exact lt_of_lt_of_le (lt_trans ha hN_B) hb
    have h2 := mul_lt_mul_of_pos_left h1 hcoeff_pos
    rw [← R.mul_assoc, R.mul_comm coeff (rabs B), R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hcoeff_pos), R.mul_one] at h2
    exact lt_of_le_of_lt (rabs_le_iff.mp (R.le_refl (rabs B))).2 h2
  exact lt_of_lt_of_le hB_lt hmain_ge

/-- **MAIN THEOREM 1 (Complete Disproof of Question 5 for all m >= 3 on U_m)**:
    For every m >= 3, every z in U_m, and every bound B : R, there exists n > m such that
      sum_{x in X_n^+(F_m)} |h(x)| > B * |sum_{x in X_n^+(F_m)} h(x)|. -/
theorem question5_disproof_all_m_ge_3 {m : Nat} {z : Nat → C} (hm : 3 ≤ m) (hz : InUm m z) (B : R) :
    ∃ n : Nat, m < n ∧
      B * cabs (listCSum ((allWalks m n).map (hWeight z n))) <
      listRSum ((allWalks m n).map (hAbsWeight z n)) := by
  obtain ⟨ζ, w, μ, Δ, hζ_ne, hζm, hw_ne, hw_mul, hμ_ge, hΔ_eq, hΔ_pos⟩ := exists_gap_of_InUm hz
  obtain ⟨K1, N_lo, D_lo, c_lo, hK1_ge, hclo_pos, hlo⟩ :=
    lower_bound_P_mn_abs hm hζ_ne hζm hw_ne hw_mul hμ_ge hΔ_eq hΔ_pos
  obtain ⟨N_up, D_up, c_up, hcup_pos, hup⟩ :=
    upper_bound_P_mn hm hK1_ge hζ_ne hζm hw_mul hμ_ge hΔ_pos
  -- Choose N_eps so that epsR m n k * (|w|/m + Δ/4) <= 1 (so 1 + (μ/m + Δ/4)*epsR <= 2)!
  let M_b := cabs w / ofNat m + Δ / ofNat 4 + 1
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (by
    have h1 := mul_nonneg (cabs_nonneg w) (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
    have h2 := le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))
    have s := R.add_le_add h1 h2; rw [R.add_zero] at s
    have s2 := add_le_add_left s 1; rw [R.add_zero] at s2; rwa [R.add_comm] at s2)
  obtain ⟨N_b, _, hNb⟩ := exists_epsR_small m (by omega) (inv_pos hMb_pos)
  -- Apply superpolynomial_epsR_growth with c_step = Δ / 4, c0 = c_lo / c_up, D = D_lo + D_up!
  let Bmax : R := rabs B + 1
  obtain ⟨N_gr, hNgr_gt, hgr⟩ := superpolynomial_epsR_growth (m := m) (K1 := K1) (D := D_lo + D_up)
    (c_step := Δ / ofNat 4) (c0 := c_lo * R.inv c_up) hm (by omega)
    (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4))) (mul_pos hclo_pos (inv_pos hcup_pos)) Bmax
  let n := max (max (max N_lo N_up) (max N_b N_gr)) (K1 + 2 * m + 1)
  have hn_lo : N_lo ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)) (Nat.le_refl n)
  have hn_up : N_up ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)) (Nat.le_refl n)
  have hn_b : N_b ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)) (Nat.le_refl n)
  have hn_gr : N_gr ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)) (Nat.le_refl n)
  have hn_K1 : K1 + 2 * m + 1 ≤ n := Nat.le_max_right _ _
  refine ⟨n, by omega, ?_⟩
  rw [sum_hWeight_eq_Pmn, sum_hAbsWeight_eq_PmnAbs]
  have hlo_n := hlo n hn_lo (by omega)
  have hup_n := hup n hn_up (by omega)
  have hgr_n := hgr n hn_gr
  have hB_le : B ≤ Bmax := by
    have h1 : B ≤ rabs B := (rabs_le_iff.mp (R.le_refl (rabs B))).2
    have h2 : rabs B ≤ rabs B + 1 := by have := add_le_add_left (le_of_lt zero_lt_one) (rabs B); rwa [R.add_zero] at this
    exact le_trans h1 h2
  have hBmax_pos : 0 < Bmax := lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_left (rabs_nonneg B) 1; rw [R.add_zero] at this; rwa [R.add_comm] at this)
  -- First, shorten the lower-bound product from [K1, n - m] to [K1, n - 2*m] (the extra m factors are >= 1)!
  have hγ_pos : 0 < cabs w / ofNat m - Δ / ofNat 4 := by
    have hμ_ge_neg : -cabs w ≤ μ := by
      have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
      exact le_trans (rabs_le_iff.mp (rabs_re_le_cabs w)).1 h0
    have hdiff_le : cabs w - μ ≤ ofNat 2 * cabs w := by
      rw [R.sub_eq_add_neg, ofNat_two_eq, R.add_mul, R.one_mul]
      have hneg := neg_le_neg hμ_ge_neg; rw [R.neg_neg] at hneg
      exact add_le_add_left hneg (cabs w)
    have hΔ_le : Δ ≤ ofNat 2 * cabs w / ofNat m := by
      rw [hΔ_eq]; exact mul_le_mul_of_nonneg_right hdiff_le (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
    have hΔ4_le : Δ / ofNat 4 ≤ cabs w / ofNat m / ofNat 2 := by
      have h1 := mul_le_mul_of_nonneg_right hΔ_le (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 4))))
      have h4eq : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
      have heq : ofNat 2 * cabs w / ofNat m * R.inv (ofNat 4) = cabs w / ofNat m / ofNat 2 := by
        change ofNat 2 * cabs w * R.inv (ofNat m) * R.inv (ofNat 4) = cabs w * R.inv (ofNat m) * R.inv (ofNat 2)
        rw [h4eq, inv_mul_eq h2ne h2ne, R.mul_assoc (ofNat 2) (cabs w), R.mul_assoc (ofNat 2),
            R.mul_comm (cabs w * R.inv (ofNat m)), ← R.mul_assoc (ofNat 2), ← R.mul_assoc (ofNat 2) (R.inv (ofNat 2)),
            R.mul_inv_cancel h2ne, R.one_mul, R.mul_comm (R.inv (ofNat 2))]
      rwa [heq] at h1
    have hhalf_pos : 0 < cabs w / ofNat m / ofNat 2 := div_pos (div_pos (cabs_pos hw_ne) (ofNat_pos (by omega : 0 < m))) (ofNat_pos (by decide : 0 < 2))
    have hhhh := half_add_half (cabs w / ofNat m)
    have h2 := add_le_add_left (neg_le_neg hΔ4_le) (cabs w / ofNat m)
    have heq : cabs w / ofNat m + -(cabs w / ofNat m / ofNat 2) = cabs w / ofNat m / ofNat 2 := by
      calc cabs w / ofNat m + -(cabs w / ofNat m / ofNat 2)
          = (cabs w / ofNat m / ofNat 2 + cabs w / ofNat m / ofNat 2) + -(cabs w / ofNat m / ofNat 2) := by rw [hhhh]
        _ = cabs w / ofNat m / ofNat 2 + (cabs w / ofNat m / ofNat 2 + -(cabs w / ofNat m / ofNat 2)) := R.add_assoc _ _ _
        _ = cabs w / ofNat m / ofNat 2 := by rw [R.add_neg_cancel, R.add_zero]
    rw [heq] at h2; exact lt_of_lt_of_le hhalf_pos h2
  let L := n - 2 * m + 1 - K1
  have hshort : rprod (fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) K1 L ≤
      rprod (fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) K1 (n - m + 1 - K1) := by
    have hsplit : n - m + 1 - K1 = L + m := by omega
    rw [hsplit, rprod_split]
    have htail_ge1 : (1 : R) ≤ rprod (fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) (K1 + L) m := by
      have h1 := rprod_le_rprod (f := fun _ => (1 : R))
        (g := fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) (K1 + L) m
        (fun _ _ _ => le_of_lt zero_lt_one) (fun k hk1 hk2 => by
          have hek : 0 < epsR m n k := inv_pos (nthRoot_pos (m := m) (by omega : 1 ≤ m) (ofNat_pos (denomNat_pos (n := n) (k := k) (by omega) (by omega))))
          have := add_le_add_left (le_of_lt (mul_pos hγ_pos hek)) 1; rwa [R.add_zero] at this)
      have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
        induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
      rwa [rprod_const, h1p] at h1
    have hnn : 0 ≤ rprod (fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) K1 L :=
      le_of_lt (rprod_pos (fun k hk1 hk2 => by
        have hek : 0 < epsR m n k := inv_pos (nthRoot_pos (m := m) (by omega : 1 ≤ m) (ofNat_pos (denomNat_pos (n := n) (k := k) (by omega) (by omega))))
        have := add_lt_add_left (mul_pos hγ_pos hek) 1; rw [R.add_zero] at this; exact lt_trans zero_lt_one this))
    have := mul_le_mul_of_nonneg_left htail_ge1 hnn; rwa [R.mul_one] at this
  -- Compare products term-by-term:
  -- (1 + (μ/m + Δ/4) * epsR k) * (1 + (Δ/4) * epsR k) <= 1 + (|w|/m - Δ/4) * epsR k!
  have hprod_cmp :
      rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L *
      rprod (fun k => 1 + (Δ / ofNat 4) * epsR m n k) K1 L ≤
      rprod (fun k => 1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k) K1 L := by
    rw [← rprod_mul]
    apply rprod_le_rprod K1 L
    · intro k hk1 hk2
      have hek : 0 < epsR m n k := inv_pos (nthRoot_pos (m := m) (by omega : 1 ≤ m) (ofNat_pos (denomNat_pos (n := n) (k := k) (by omega) (by omega))))
      have h1 : 0 ≤ 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k := by
        have hMek : M_b * epsR m n k ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (hNb n k hn_b (by omega) (by omega)) (le_of_lt hMb_pos)
          rwa [R.mul_inv_cancel (ne_zero_of_pos hMb_pos)] at this
        have hwm_le : cabs w / ofNat m ≤ M_b := by
          have h1' := le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))
          have h2' := add_le_add_left h1' (cabs w / ofNat m); rw [R.add_zero] at h2'
          have h3' := add_le_add_left (le_of_lt zero_lt_one) (cabs w / ofNat m + Δ / ofNat 4); rw [R.add_zero] at h3'
          exact le_trans h2' h3'
        have hμ_lo : -(cabs w) ≤ μ := by
          have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
          exact le_trans (rabs_le_iff.mp (rabs_re_le_cabs w)).1 h0
        have ha : -(cabs w / ofNat m) ≤ μ / ofNat m + Δ / ofNat 4 := by
          have h1' : -(cabs w / ofNat m) ≤ μ / ofNat m := by
            change -(cabs w * R.inv (ofNat m)) ≤ μ * R.inv (ofNat m)
            rw [← R.neg_mul]; exact mul_le_mul_of_nonneg_right hμ_lo (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
          have h2' := add_le_add_left (le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))) (μ / ofNat m)
          rw [R.add_zero] at h2'; exact le_trans h1' h2'
        have hb := mul_le_mul_of_nonneg_right ha (le_of_lt hek)
        rw [R.neg_mul] at hb
        have hc : (cabs w / ofNat m) * epsR m n k ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hwm_le (le_of_lt hek)) hMek
        have hd := add_le_add_left (le_trans (neg_le_neg hc) hb) 1
        rwa [R.add_neg_cancel] at hd
      have h2 : 0 ≤ 1 + (Δ / ofNat 4) * epsR m n k := by
        have := add_le_add_left (le_of_lt (mul_pos (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4))) hek)) 1
        rw [R.add_zero] at this; exact le_trans (le_of_lt zero_lt_one) this
      exact mul_nonneg h1 h2
    · intro k hk1 hk2
      have hek : 0 < epsR m n k := inv_pos (nthRoot_pos (m := m) (by omega : 1 ≤ m) (ofNat_pos (denomNat_pos (n := n) (k := k) (by omega) (by omega))))
      have hMek : M_b * epsR m n k ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (hNb n k hn_b (by omega) (by omega)) (le_of_lt hMb_pos)
        rwa [R.mul_inv_cancel (ne_zero_of_pos hMb_pos)] at this
      -- (1 + a * e) * (1 + (Δ/4) * e) = 1 + (a + Δ/4 + a * (Δ/4) * e) * e
      -- Since a <= |w|/m + Δ/4 <= M_b, a * e <= 1, so a * (Δ/4) * e <= Δ/4!
      -- Thus a + Δ/4 + a * (Δ/4) * e <= μ/m + 3*Δ/4 = |w|/m - Δ/4 (since Δ = (|w| - μ)/m)!
      have ha_le_Mb : μ / ofNat m + Δ / ofNat 4 ≤ M_b := by
        have hμ_le : μ ≤ cabs w := by
          have h1 : 0 < cabs w - μ := by
            have := mul_pos hΔ_pos (ofNat_pos (by omega : 0 < m))
            rw [hΔ_eq] at this
            change 0 < (cabs w - μ) * R.inv (ofNat m) * ofNat m at this
            rwa [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by omega : 0 < m))), R.mul_one] at this
          exact le_of_lt (pos_iff_zero_lt.mpr h1)
        have h1 : μ / ofNat m ≤ cabs w / ofNat m :=
          mul_le_mul_of_nonneg_right hμ_le (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
        have h2 := R.add_le_add h1 (R.le_refl (Δ / ofNat 4))
        have h3 := add_le_add_left (le_of_lt zero_lt_one) (cabs w / ofNat m + Δ / ofNat 4); rw [R.add_zero] at h3
        exact le_trans h2 h3
      have hae_le1 : (μ / ofNat m + Δ / ofNat 4) * epsR m n k ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right ha_le_Mb (le_of_lt hek)) hMek
      have hquad : (μ / ofNat m + Δ / ofNat 4) * epsR m n k * ((Δ / ofNat 4) * epsR m n k) ≤ (Δ / ofNat 4) * epsR m n k := by
        have := mul_le_mul_of_nonneg_right hae_le1 (le_of_lt (mul_pos (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4))) hek))
        rwa [R.one_mul] at this
      have hexp : (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) * (1 + (Δ / ofNat 4) * epsR m n k) =
          1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k + (Δ / ofNat 4) * epsR m n k +
          (μ / ofNat m + Δ / ofNat 4) * epsR m n k * ((Δ / ofNat 4) * epsR m n k) := by
        rw [R.add_mul, R.mul_add, R.mul_add, R.one_mul, R.one_mul, R.mul_one, ← R.add_assoc,
            R.add_assoc 1 ((Δ / ofNat 4) * epsR m n k), R.add_comm ((Δ / ofNat 4) * epsR m n k),
            ← R.add_assoc 1 ((μ / ofNat m + Δ / ofNat 4) * epsR m n k)]
      rw [hexp]
      have h1 := add_le_add_left hquad (1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k + (Δ / ofNat 4) * epsR m n k)
      -- Now simplify RHS = 1 + (μ/m + 3*Δ/4) * epsR k = 1 + (|w|/m - Δ/4) * epsR k!
      have hΔ_id : μ / ofNat m + Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 = cabs w / ofNat m - Δ / ofNat 4 := by
        have h4Δ : Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 = Δ := by
          have h1 : Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 = ofNat 4 * (Δ / ofNat 4) := by
            have h4eq : ofNat 4 = (1 + 1) + (1 + 1) := by
              have h2 := ofNat_two_eq
              have h4 : ofNat 4 = ofNat 2 + ofNat 2 := by rw [← ofNat_add]
              rw [h4, h2]
            let x := Δ / ofNat 4
            show x + x + x + x = ofNat 4 * x
            rw [h4eq, R.add_mul, R.add_mul, R.one_mul, ← R.add_assoc]
          rw [h1]; change ofNat 4 * (Δ * R.inv (ofNat 4)) = Δ
          rw [R.mul_comm Δ, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 4))), R.one_mul]
        have hμ_Δ : μ / ofNat m + Δ = cabs w / ofNat m := by
          rw [hΔ_eq]
          change μ * R.inv (ofNat m) + (cabs w - μ) * R.inv (ofNat m) = cabs w * R.inv (ofNat m)
          rw [← R.add_mul, R.sub_eq_add_neg, R.add_comm (cabs w) (-μ), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        calc μ / ofNat m + Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4
            = μ / ofNat m + (Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4) + -(Δ / ofNat 4) := by
              rw [R.add_assoc (μ / ofNat m) (Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4),
                  R.add_assoc (Δ / ofNat 4 + Δ / ofNat 4 + Δ / ofNat 4) (Δ / ofNat 4) (-(Δ / ofNat 4)),
                  R.add_neg_cancel, R.add_zero, ← R.add_assoc, ← R.add_assoc]
          _ = cabs w / ofNat m - Δ / ofNat 4 := by rw [h4Δ, hμ_Δ]; rfl
      have hR_eq : 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k + (Δ / ofNat 4) * epsR m n k + (Δ / ofNat 4) * epsR m n k =
          1 + (cabs w / ofNat m - Δ / ofNat 4) * epsR m n k := by
        rw [R.add_assoc 1, R.add_assoc 1, ← R.add_mul, ← R.add_mul, hΔ_id]
      rwa [hR_eq] at h1
  -- Now chain everything: B * cabs (P_mn) <= (rmax B 1) * cabs (P_mn) < P_mn_abs!
  have hn_pos : (0 : R) < ofNat n := ofNat_pos (by omega)
  have hsc_pos : 0 < scaleR m n (cabs ζ) (n - m) := by
    unfold scaleR
    exact mul_pos (rpow_pos (inv_pos (cabs_pos hζ_ne)) (n - m))
      (rprod_pos (fun j hj1 hj2 => nthRoot_pos (by omega) (ofNat_pos (denomNat_pos hj1 (by omega)))))
  have hP_up_pos : 0 < rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L := by
    apply rprod_pos; intro k hk1 hk2
    have hek : 0 < epsR m n k := inv_pos (nthRoot_pos (m := m) (by omega : 1 ≤ m) (ofNat_pos (denomNat_pos (n := n) (k := k) (by omega) (by omega))))
    have hMek : M_b * epsR m n k ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hNb n k hn_b (by omega) (by omega)) (le_of_lt hMb_pos)
      rwa [R.mul_inv_cancel (ne_zero_of_pos hMb_pos)] at this
    have hwm_le : cabs w / ofNat m ≤ M_b := by
      have h1' := le_of_lt (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4)))
      have h2' := add_le_add_left h1' (cabs w / ofNat m); rw [R.add_zero] at h2'
      have h3' := add_le_add_left (le_of_lt zero_lt_one) (cabs w / ofNat m + Δ / ofNat 4); rw [R.add_zero] at h3'
      exact le_trans h2' h3'
    have hμ_lo : -(cabs w) ≤ μ := by
      have h0 := hμ_ge 0 (by omega); rw [cpow, C.mul_one] at h0
      exact le_trans (rabs_le_iff.mp (rabs_re_le_cabs w)).1 h0
    have h1' : -(cabs w / ofNat m) ≤ μ / ofNat m := by
      change -(cabs w * R.inv (ofNat m)) ≤ μ * R.inv (ofNat m)
      rw [← R.neg_mul]; exact mul_le_mul_of_nonneg_right hμ_lo (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < m))))
    have ha : -(cabs w / ofNat m) < μ / ofNat m + Δ / ofNat 4 := by
      have h2' := add_lt_add_left (div_pos hΔ_pos (ofNat_pos (by decide : 0 < 4))) (μ / ofNat m)
      rw [R.add_zero] at h2'; exact lt_of_le_of_lt h1' h2'
    have hb := mul_lt_mul_of_pos_left ha hek
    rw [R.mul_comm (epsR m n k), R.mul_comm (epsR m n k), R.neg_mul] at hb
    have hc : (cabs w / ofNat m) * epsR m n k ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hwm_le (le_of_lt hek)) hMek
    have hd := add_lt_add_left (lt_of_le_of_lt (neg_le_neg hc) hb) 1
    rwa [R.add_neg_cancel] at hd
  -- Multiply hgr_n by the positive factor c_up * n^{D_up} * scaleR(n-m)^{-1} * P_up!
  let F : R := c_up * rpow (ofNat n) D_up * R.inv (scaleR m n (cabs ζ) (n - m)) *
    rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L
  have hF_pos : 0 < F := mul_pos (mul_pos (mul_pos hcup_pos (rpow_pos hn_pos D_up)) (inv_pos hsc_pos)) hP_up_pos
  have hstrict : Bmax * F <
      c_lo * R.inv (rpow (ofNat n) D_lo) * R.inv (scaleR m n (cabs ζ) (n - m)) *
      (rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L *
       rprod (fun k => 1 + (Δ / ofNat 4) * epsR m n k) K1 L) := by
    have h1 := mul_lt_mul_of_pos_left hgr_n hF_pos
    rw [R.mul_comm F Bmax] at h1
    have hR_eq : F * (c_lo * R.inv c_up * R.inv (rpow (ofNat n) (D_lo + D_up)) *
          rprod (fun k => 1 + (Δ / ofNat 4) * epsR m n k) K1 L) =
        c_lo * R.inv (rpow (ofNat n) D_lo) * R.inv (scaleR m n (cabs ζ) (n - m)) *
        (rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L *
         rprod (fun k => 1 + (Δ / ofNat 4) * epsR m n k) K1 L) := by
      have hinv_split : R.inv (rpow (ofNat n) (D_lo + D_up)) = R.inv (rpow (ofNat n) D_up) * R.inv (rpow (ofNat n) D_lo) := by
        rw [rpow_add, inv_mul_eq (ne_zero_of_pos (rpow_pos hn_pos D_lo)) (ne_zero_of_pos (rpow_pos hn_pos D_up))]
      rw [hinv_split]
      let pU := rpow (ofNat n) D_up
      let ipU := R.inv (rpow (ofNat n) D_up)
      let ipL := R.inv (rpow (ofNat n) D_lo)
      let sc := R.inv (scaleR m n (cabs ζ) (n - m))
      let P1 := rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L
      let P2 := rprod (fun k => 1 + (Δ / ofNat 4) * epsR m n k) K1 L
      show (c_up * pU * sc * P1) * (c_lo * R.inv c_up * (ipU * ipL) * P2) = c_lo * ipL * sc * (P1 * P2)
      have hc_cancel : c_up * R.inv c_up = 1 := R.mul_inv_cancel (ne_zero_of_pos hcup_pos)
      have hp_cancel : pU * ipU = 1 := R.mul_inv_cancel (ne_zero_of_pos (rpow_pos hn_pos D_up))
      calc (c_up * pU * sc * P1) * (c_lo * R.inv c_up * (ipU * ipL) * P2)
          = ((c_up * R.inv c_up) * (pU * ipU)) * (c_lo * ipL * sc * (P1 * P2)) := by
            have h1' : (c_up * pU * sc * P1) * (c_lo * R.inv c_up * (ipU * ipL) * P2) =
                ((c_up * pU * sc) * (c_lo * R.inv c_up * (ipU * ipL))) * (P1 * P2) := by
              rw [R.mul_assoc (c_up * pU * sc) P1, ← R.mul_assoc P1 (c_lo * R.inv c_up * (ipU * ipL)) P2,
                  R.mul_comm P1 (c_lo * R.inv c_up * (ipU * ipL)), R.mul_assoc (c_lo * R.inv c_up * (ipU * ipL)) P1 P2,
                  ← R.mul_assoc (c_up * pU * sc)]
            rw [h1']; clear h1'
            have h2' : (c_up * pU * sc) * (c_lo * R.inv c_up * (ipU * ipL)) =
                ((c_up * R.inv c_up) * (pU * ipU)) * (c_lo * ipL * sc) := by
              calc (c_up * pU * sc) * (c_lo * R.inv c_up * (ipU * ipL))
                  = ((c_up * pU) * (c_lo * R.inv c_up * (ipU * ipL))) * sc := by
                    rw [R.mul_assoc (c_up * pU) sc, R.mul_comm sc, ← R.mul_assoc (c_up * pU)]
                _ = ((c_up * R.inv c_up) * (pU * (ipU * ipL)) * c_lo) * sc := by
                    congr 1
                    rw [R.mul_comm c_lo (R.inv c_up), R.mul_assoc (R.inv c_up) c_lo, R.mul_comm c_lo (ipU * ipL),
                        ← R.mul_assoc (R.inv c_up) (ipU * ipL) c_lo, ← R.mul_assoc (c_up * pU),
                        R.mul_assoc c_up pU (R.inv c_up * (ipU * ipL)), ← R.mul_assoc pU (R.inv c_up),
                        R.mul_comm pU (R.inv c_up), R.mul_assoc (R.inv c_up) pU, ← R.mul_assoc c_up (R.inv c_up)]
                _ = ((c_up * R.inv c_up) * (pU * ipU)) * (c_lo * ipL * sc) := by
                    rw [← R.mul_assoc pU ipU ipL, ← R.mul_assoc (c_up * R.inv c_up) (pU * ipU) ipL,
                        R.mul_assoc ((c_up * R.inv c_up) * (pU * ipU)) ipL c_lo,
                        R.mul_comm ipL c_lo, R.mul_assoc ((c_up * R.inv c_up) * (pU * ipU)) (c_lo * ipL) sc]
            rw [h2', R.mul_assoc]
        _ = c_lo * ipL * sc * (P1 * P2) := by rw [hc_cancel, hp_cancel, R.one_mul, R.one_mul]
    rwa [hR_eq] at h1
  have hRHS_le : c_lo * R.inv (rpow (ofNat n) D_lo) * R.inv (scaleR m n (cabs ζ) (n - m)) *
      (rprod (fun k => 1 + (μ / ofNat m + Δ / ofNat 4) * epsR m n k) K1 L *
       rprod (fun k => 1 + (Δ / ofNat 4) * epsR m n k) K1 L) ≤ P_mn_abs m n z :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans hprod_cmp hshort)
      (mul_nonneg (mul_nonneg (le_of_lt hclo_pos) (le_of_lt (inv_pos (rpow_pos hn_pos D_lo)))) (le_of_lt (inv_pos hsc_pos)))) hlo_n
  have hLHS_le : B * cabs (P_mn m n z) ≤ Bmax * F :=
    le_trans (mul_le_mul_of_nonneg_right hB_le (cabs_nonneg _)) (mul_le_mul_of_nonneg_left hup_n (le_of_lt hBmax_pos))
  exact lt_of_le_of_lt hLHS_le (lt_of_lt_of_le hstrict hRHS_le)

/-- **MAIN THEOREM 2 (Exact negation of Djakov–Mityagin (9.5) on U_m for all m >= 3)**:
    For every m >= 3 and every z in U_m, there is NO finite constant C(V) such that
      sum_{x in X_n^+(F_m)} |h(x)| <= C(V) * |sum_{x in X_n^+(F_m)} h(x)| for all n > m. -/
theorem question5_no_finite_C {m : Nat} {z : Nat → C} (hm : 3 ≤ m) (hz : InUm m z) :
    ¬ ∃ C_val : R, ∀ n : Nat, m < n →
      listRSum ((allWalks m n).map (hAbsWeight z n)) ≤
      C_val * cabs (listCSum ((allWalks m n).map (hWeight z n))) := by
  rintro ⟨C_val, hC⟩
  obtain ⟨n, hmn, hgt⟩ := question5_disproof_all_m_ge_3 hm hz C_val
  exact lt_irrefl _ (lt_of_lt_of_le hgt (hC n hmn))


/-! ## Section 7: Exact Structure of the Exceptional Set W = {z : C(z) = ∞} -/

/-- The exceptional set W = {z : C(z) = ∞} where Djakov–Mityagin's (9.5) fails. -/
def exceptionalSet (m : Nat) (z : Nat → C) : Prop :=
  ¬ ∃ C_val : R, ∀ n : Nat, m < n →
    listRSum ((allWalks m n).map (hAbsWeight z n)) ≤
    C_val * cabs (listCSum ((allWalks m n).map (hWeight z n)))

/-- For every m >= 3, U_m is a subset of the exceptional set W. -/
theorem Um_subset_W {m : Nat} (hm : 3 ≤ m) {z : Nat → C} (hz : InUm m z) :
    exceptionalSet m z :=
  question5_no_finite_C hm hz

/-- Equivalence: for b ≠ 0, (∃ r ≥ 0, a^m = r * b^{m-1}) ↔ (Im(a^m * conj(b)^{m-1}) = 0 ∧ 0 ≤ Re(a^m * conj(b)^{m-1})). -/
theorem InUm_cond_iff {m : Nat} {a b : C} (hb : b ≠ 0) :
    (∃ r : R, 0 ≤ r ∧ cpow a m = ofR r * cpow b (m - 1)) ↔
      ((cpow a m * cpow (conj b) (m - 1)).im = 0 ∧ 0 ≤ (cpow a m * cpow (conj b) (m - 1)).re) := by
  have hbc : b * conj b = ofR (cabs b * cabs b) := by
    apply C.ext
    · show b.re * b.re - b.im * (-b.im) = cabs b * cabs b
      rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg, cabs_sq]; rfl
    · show b.re * (-b.im) + b.im * b.re = 0
      rw [R.mul_neg, R.mul_comm b.im b.re, R.add_comm, R.add_neg_cancel]
  have hbc_pow : cpow b (m - 1) * cpow (conj b) (m - 1) = ofR (rpow (cabs b * cabs b) (m - 1)) := by
    have aux : ∀ p : Nat, cpow b p * cpow (conj b) p = ofR (rpow (cabs b * cabs b) p) := fun p => by
      induction p with
      | zero => simp [cpow, rpow_zero]; exact C.one_mul 1
      | succ p ihp =>
        rw [cpow, cpow, rpow_succ, ofR_mul_eq]
        calc (cpow b p * b) * (cpow (conj b) p * conj b)
            = (cpow b p * cpow (conj b) p) * (b * conj b) := by
              rw [C.mul_assoc, ← C.mul_assoc b (cpow (conj b) p) (conj b), C.mul_comm b (cpow (conj b) p),
                  C.mul_assoc (cpow (conj b) p) b (conj b), ← C.mul_assoc]
          _ = ofR (rpow (cabs b * cabs b) p) * ofR (cabs b * cabs b) := by rw [ihp, hbc]
    exact aux (m - 1)
  have hnorm_pos : 0 < rpow (cabs b * cabs b) (m - 1) :=
    rpow_pos (mul_pos (cabs_pos hb) (cabs_pos hb)) (m - 1)
  constructor
  · rintro ⟨r, hr0, heq⟩
    rw [heq, C.mul_assoc, hbc_pow, ← ofR_mul_eq]
    exact ⟨rfl, mul_nonneg hr0 (le_of_lt hnorm_pos)⟩
  · rintro ⟨him, hre⟩
    let F := cpow a m * cpow (conj b) (m - 1)
    have hF_ofR : F = ofR F.re := by apply C.ext; rfl; exact him
    let r := F.re * R.inv (rpow (cabs b * cabs b) (m - 1))
    refine ⟨r, mul_nonneg hre (le_of_lt (inv_pos hnorm_pos)), ?_⟩
    have hcb_ne : cpow (conj b) (m - 1) ≠ 0 := fun hc => by
      have h1 := cabs_cpow (conj b) (m - 1); rw [hc, cabs_zero, cabs_conj] at h1
      exact lt_irrefl 0 (h1 ▸ rpow_pos (cabs_pos hb) (m - 1))
    have hmul : cpow a m * cpow (conj b) (m - 1) = (ofR r * cpow b (m - 1)) * cpow (conj b) (m - 1) := by
      rw [C.mul_assoc, hbc_pow, ← ofR_mul_eq]
      have hr_cancel : r * rpow (cabs b * cabs b) (m - 1) = F.re := by
        show F.re * R.inv (rpow (cabs b * cabs b) (m - 1)) * rpow (cabs b * cabs b) (m - 1) = F.re
        rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hnorm_pos), R.mul_one]
      rw [hr_cancel]; exact hF_ofR
    have hc := congrArg (fun x => x * C.inv (cpow (conj b) (m - 1))) hmul
    rwa [C.mul_assoc, C.mul_assoc, C.mul_inv_cancel hcb_ne, C.mul_one, C.mul_one] at hc

/-- For every m >= 3, every point outside W lies on the real algebraic hypersurface
    Im(z_{m-2}^m * conj(z_{m-1})^{m-1}) = 0! -/
theorem complement_in_hypersurface {m : Nat} (hm : 3 ≤ m) {z : Nat → C}
    (hnotW : ¬ exceptionalSet m z) :
    (cpow (z (m - 2)) m * cpow (conj (z (m - 1))) (m - 1)).im = 0 := by
  have hnotU : ¬ InUm m z := fun hu => hnotW (Um_subset_W hm hu)
  unfold InUm at hnotU
  by_cases h1 : z (m - 1) = 0
  · have hconj0 : conj (0 : C) = 0 := by apply C.ext; rfl; exact R.neg_zero
    have hpow0 : cpow (0 : C) (m - 1) = 0 := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1, cpow, C.mul_zero]
    rw [h1, hconj0, hpow0, C.mul_zero]; rfl
  · by_cases h2 : z (m - 2) = 0
    · have hpow0 : cpow (0 : C) m = 0 := by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, cpow, C.mul_zero]
      rw [h2, hpow0, C.zero_mul]; rfl
    · apply Classical.byContradiction; intro him
      apply hnotU
      refine ⟨hm, h1, h2, fun hex => ?_⟩
      exact him ((InUm_cond_iff h1).mp hex).1

/-- Helper: difference of complex powers |a^k - b^k| <= k * M^{k-1} * |a - b| when |a|, |b| <= M. -/
theorem cabs_cpow_sub_le (a b : C) {M : R} (ha : cabs a ≤ M) (hb : cabs b ≤ M) (k : Nat) :
    cabs (cpow a k - cpow b k) ≤ ofNat k * rpow M (k - 1) * cabs (a - b) := by
  have hM_nn : 0 ≤ M := le_trans (cabs_nonneg a) ha
  induction k with
  | zero =>
    simp only [cpow, C.sub_eq_add_neg, C.add_neg_cancel, cabs_zero]
    show (0 : R) ≤ 0 * rpow M 0 * cabs (a - b); rw [R.zero_mul, R.zero_mul]; exact R.le_refl 0
  | succ k ih =>
    cases k with
    | zero =>
      simp only [cpow, C.one_mul, Nat.sub_self, rpow_zero, R.mul_one]
      have h1 : ofNat 1 = (1 : R) := rfl
      rw [h1, R.one_mul]; exact R.le_refl _
    | succ k =>
      -- a^{k+2} - b^{k+2} = (a^{k+1} - b^{k+1}) * a + b^{k+1} * (a - b)
      have hid : cpow a (k + 2) - cpow b (k + 2) =
          (cpow a (k + 1) - cpow b (k + 1)) * a + cpow b (k + 1) * (a - b) := by
        show cpow a (k + 1) * a - cpow b (k + 1) * b = _
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_mul, C.mul_add,
            c_neg_mul, c_mul_neg, C.add_assoc (cpow a (k + 1) * a),
            ← C.add_assoc (-(cpow b (k + 1) * a)) (cpow b (k + 1) * a), c_neg_add_cancel, C.zero_add]
      rw [hid]
      have htri := cabs_add_le ((cpow a (k + 1) - cpow b (k + 1)) * a) (cpow b (k + 1) * (a - b))
      rw [cabs_mul, cabs_mul, cabs_cpow] at htri
      have ht1 : cabs (cpow a (k + 1) - cpow b (k + 1)) * cabs a ≤
          ofNat (k + 1) * rpow M (k + 1) * cabs (a - b) := by
        have h1 := le_trans (mul_le_mul_of_nonneg_right ih (cabs_nonneg a))
          (mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _))
            (rpow_nonneg hM_nn _)) (cabs_nonneg _)))
        have heq : ofNat (k + 1) * rpow M (k + 1 - 1) * cabs (a - b) * M =
            ofNat (k + 1) * rpow M (k + 1) * cabs (a - b) := by
          have hk1 : k + 1 - 1 = k := by omega
          rw [hk1, R.mul_assoc (ofNat (k + 1) * rpow M k), R.mul_comm (cabs (a - b)) M,
              ← R.mul_assoc (ofNat (k + 1) * rpow M k), R.mul_assoc (ofNat (k + 1)) (rpow M k) M, ← rpow_succ]
        rwa [heq] at h1
      have ht2 : rpow (cabs b) (k + 1) * cabs (a - b) ≤ rpow M (k + 1) * cabs (a - b) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow (cabs_nonneg b) hb (k + 1)) (cabs_nonneg _)
      have hsum := R.add_le_add ht1 ht2
      have hR : ofNat (k + 1) * rpow M (k + 1) * cabs (a - b) + rpow M (k + 1) * cabs (a - b) =
          ofNat (k + 2) * rpow M (k + 2 - 1) * cabs (a - b) := by
        have hk2 : k + 2 - 1 = k + 1 := by omega
        rw [hk2, ← R.add_mul, ofNat_succ (k + 1), R.add_mul (ofNat (k + 1)) 1 (rpow M (k + 1)), R.one_mul]
      rw [hR] at hsum
      exact le_trans htri hsum

/-- Continuity of the defining polynomial f(a, b) = a^m * conj(b)^{m-1}:
    U_m is OPEN in C^m (in the l_infinity metric)! -/
theorem Um_is_open {m : Nat} (hm : 3 ≤ m) {z : Nat → C} (hz : InUm m z) :
    ∃ δ : R, 0 < δ ∧ ∀ z' : Nat → C, (∀ i, i < m → cabs (z' i - z i) < δ) → InUm m z' := by
  rcases hz with ⟨_, hzm_ne, hzm1_ne, hnotpos_raw⟩
  have hnotpos : ¬ ((cpow (z (m - 2)) m * cpow (conj (z (m - 1))) (m - 1)).im = 0 ∧
      0 ≤ (cpow (z (m - 2)) m * cpow (conj (z (m - 1))) (m - 1)).re) :=
    fun h => hnotpos_raw ((InUm_cond_iff hzm_ne).mpr h)
  let a := z (m - 2)
  let b := z (m - 1)
  let F := cpow a m * cpow (conj b) (m - 1)
  -- Since ¬ (F.im = 0 ∧ 0 ≤ F.re), we have a positive distance dF > 0 from F to [0, ∞)!
  have hdist_pos : ∃ dF : R, 0 < dF ∧ ∀ G : C, cabs (G - F) < dF → ¬ (G.im = 0 ∧ 0 ≤ G.re) := by
    by_cases him : F.im = 0
    · have hre_neg : F.re < 0 := not_le.mp (fun hge => hnotpos ⟨him, hge⟩)
      refine ⟨-F.re, neg_pos_iff.mpr hre_neg, fun G hG ⟨_, hGre⟩ => ?_⟩
      have h1 : rabs (G.re - F.re) < -F.re := lt_of_le_of_lt (rabs_re_le_cabs (G - F)) hG
      have h2 : G.re - F.re < -F.re := lt_of_le_of_lt (rabs_le_iff.mp (R.le_refl _)).2 h1
      have h3 : -F.re ≤ G.re - F.re := by
        rw [R.sub_eq_add_neg]; have := add_le_add_left hGre (-F.re); rw [R.add_zero] at this; rwa [R.add_comm] at this
      exact lt_irrefl _ (lt_of_le_of_lt h3 h2)
    · have him_pos : 0 < rabs F.im := by
        by_cases hlt : F.im < 0
        · rw [rabs_of_neg hlt]; exact neg_pos_iff.mpr hlt
        · have hge : 0 ≤ F.im := not_lt.mp hlt
          rcases hge with hgt | heq
          · rw [rabs_of_nonneg (le_of_lt hgt)]; exact hgt
          · exact False.elim (him heq.symm)
      refine ⟨rabs F.im, him_pos, fun G hG ⟨hGim, _⟩ => ?_⟩
      have h1 : rabs (G.im - F.im) < rabs F.im := lt_of_le_of_lt (rabs_im_le_cabs (G - F)) hG
      have heq : G.im - F.im = -F.im := by rw [hGim, R.sub_eq_add_neg, R.zero_add]
      rw [heq, rabs_neg] at h1
      exact lt_irrefl _ h1
  obtain ⟨dF, hdF_pos, hdF⟩ := hdist_pos
  -- Lipschitz bound on G - F for |a' - a|, |b' - b| < min(1, |a|/2, |b|/2):
  let M : R := cabs a + cabs b + 1
  have hM_ge1 : (1 : R) ≤ M := by
    have hnn : 0 ≤ cabs a + cabs b := by have := R.add_le_add (cabs_nonneg a) (cabs_nonneg b); rwa [R.add_zero] at this
    have := add_le_add_left hnn 1; rw [R.add_zero] at this; rwa [R.add_comm] at this
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let L_lip : R := ofNat m * rpow M (2 * m) + ofNat m * rpow M (2 * m) + 1
  have hL_pos : 0 < L_lip := lt_of_lt_of_le zero_lt_one (by
    have h1 : 0 ≤ ofNat m * rpow M (2 * m) := mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)) (rpow_nonneg (le_of_lt hM_pos) _)
    have s := R.add_le_add h1 h1; rw [R.add_zero] at s
    have s2 := add_le_add_left s 1; rw [R.add_zero] at s2; rwa [R.add_comm] at s2)
  let δ := rmin (rmin 1 (rmin (cabs a / ofNat 2) (cabs b / ofNat 2))) (dF * R.inv L_lip)
  have hδ_pos : 0 < δ :=
    lt_rmin (lt_rmin zero_lt_one (lt_rmin (div_pos (cabs_pos hzm1_ne) (ofNat_pos (by decide : 0 < 2)))
      (div_pos (cabs_pos hzm_ne) (ofNat_pos (by decide : 0 < 2))))) (mul_pos hdF_pos (inv_pos hL_pos))
  refine ⟨δ, hδ_pos, fun z' hz' => ?_⟩
  let a' := z' (m - 2)
  let b' := z' (m - 1)
  have ha'd : cabs (a' - a) < δ := hz' (m - 2) (by omega)
  have hb'd : cabs (b' - b) < δ := hz' (m - 1) (by omega)
  have hδ_le1 : δ ≤ 1 := le_trans (rmin_le_left _ _) (rmin_le_left _ _)
  have hδ_lea : δ ≤ cabs a / ofNat 2 := le_trans (rmin_le_left _ _) (le_trans (rmin_le_right _ _) (rmin_le_left _ _))
  have hδ_leb : δ ≤ cabs b / ofNat 2 := le_trans (rmin_le_left _ _) (le_trans (rmin_le_right _ _) (rmin_le_right _ _))
  have hδ_leF : δ ≤ dF * R.inv L_lip := rmin_le_right _ _
  -- Check b' ≠ 0 and a' ≠ 0
  have hb'_ne : b' ≠ 0 := fun hc => by
    have h1 : cabs (b' - b) = cabs b := by rw [hc, C.sub_eq_add_neg, C.zero_add, cabs_neg]
    rw [h1] at hb'd
    have h2 : cabs b / ofNat 2 < cabs b := by
      have hhh := half_add_half (cabs b)
      have hpos := div_pos (cabs_pos hzm_ne) (ofNat_pos (by decide : 0 < 2))
      have := add_lt_add_left hpos (cabs b / ofNat 2); rwa [R.add_zero, hhh] at this
    exact lt_irrefl _ (lt_trans hb'd (lt_of_le_of_lt hδ_leb h2))
  have ha'_ne : a' ≠ 0 := fun hc => by
    have h1 : cabs (a' - a) = cabs a := by rw [hc, C.sub_eq_add_neg, C.zero_add, cabs_neg]
    rw [h1] at ha'd
    have h2 : cabs a / ofNat 2 < cabs a := by
      have hhh := half_add_half (cabs a)
      have hpos := div_pos (cabs_pos hzm1_ne) (ofNat_pos (by decide : 0 < 2))
      have := add_lt_add_left hpos (cabs a / ofNat 2); rwa [R.add_zero, hhh] at this
    exact lt_irrefl _ (lt_trans ha'd (lt_of_le_of_lt hδ_lea h2))
  -- Check |a'|, |a|, |b'|, |b| <= M
  have ha_leM : cabs a ≤ M := by
    have h1 : cabs a ≤ cabs a + cabs b := by have := add_le_add_left (cabs_nonneg b) (cabs a); rwa [R.add_zero] at this
    exact le_trans h1 (by have := add_le_add_left (le_of_lt zero_lt_one) (cabs a + cabs b); rwa [R.add_zero] at this)
  have hb_leM : cabs b ≤ M := by
    have h1 : cabs b ≤ cabs a + cabs b := by have := add_le_add_left (cabs_nonneg a) (cabs b); rw [R.add_zero] at this; rwa [R.add_comm] at this
    exact le_trans h1 (by have := add_le_add_left (le_of_lt zero_lt_one) (cabs a + cabs b); rwa [R.add_zero] at this)
  have ha'_leM : cabs a' ≤ M := by
    have h1 : a' = a + (a' - a) := by rw [C.sub_eq_add_neg, C.add_comm a', ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    rw [h1]; have h2 := cabs_add_le a (a' - a)
    have h3 : cabs a ≤ cabs a + cabs b := by have := add_le_add_left (cabs_nonneg b) (cabs a); rwa [R.add_zero] at this
    exact le_trans h2 (R.add_le_add h3 (le_trans (le_of_lt ha'd) hδ_le1))
  have hb'_leM : cabs b' ≤ M := by
    have h1 : b' = b + (b' - b) := by rw [C.sub_eq_add_neg, C.add_comm b', ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    rw [h1]; have h2 := cabs_add_le b (b' - b)
    have h3 : cabs b ≤ cabs a + cabs b := by have := add_le_add_left (cabs_nonneg a) (cabs b); rw [R.add_zero] at this; rwa [R.add_comm] at this
    exact le_trans h2 (R.add_le_add h3 (le_trans (le_of_lt hb'd) hδ_le1))
  -- Bound |a'^m * conj(b')^{m-1} - a^m * conj(b)^{m-1}| < dF!
  have hGF : cabs (cpow a' m * cpow (conj b') (m - 1) - F) < dF := by
    have hid : cpow a' m * cpow (conj b') (m - 1) - cpow a m * cpow (conj b) (m - 1) =
        (cpow a' m - cpow a m) * cpow (conj b') (m - 1) + cpow a m * (cpow (conj b') (m - 1) - cpow (conj b) (m - 1)) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_mul, C.mul_add, c_neg_mul, c_mul_neg,
          C.add_assoc (cpow a' m * cpow (conj b') (m - 1)),
          ← C.add_assoc (-(cpow a m * cpow (conj b') (m - 1))) (cpow a m * cpow (conj b') (m - 1)),
          c_neg_add_cancel, C.zero_add]
    show cabs (cpow a' m * cpow (conj b') (m - 1) - cpow a m * cpow (conj b) (m - 1)) < dF
    rw [hid]
    have htri := cabs_add_le ((cpow a' m - cpow a m) * cpow (conj b') (m - 1))
      (cpow a m * (cpow (conj b') (m - 1) - cpow (conj b) (m - 1)))
    rw [cabs_mul, cabs_mul, cabs_cpow, cabs_cpow, cabs_conj] at htri
    have hmonoM : ∀ p q : Nat, p ≤ q → rpow M p ≤ rpow M q := fun p q hpq => by
      induction hpq with
      | refl => exact R.le_refl _
      | @step q _ ihq =>
        rw [rpow_succ]; have := mul_le_mul_of_nonneg_left hM_ge1 (rpow_nonneg (le_of_lt hM_pos) q)
        rw [R.mul_one] at this; exact le_trans ihq this
    have ht1 : cabs (cpow a' m - cpow a m) * rpow (cabs b') (m - 1) ≤ ofNat m * rpow M (2 * m) * δ := by
      have h1 := cabs_cpow_sub_le a' a ha'_leM ha_leM m
      have h2 := rpow_le_rpow (cabs_nonneg b') hb'_leM (m - 1)
      have h3 := le_trans (mul_le_mul_of_nonneg_right h1 (rpow_nonneg (cabs_nonneg b') _))
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)) (rpow_nonneg (le_of_lt hM_pos) _)) (cabs_nonneg _)))
      have heq : ofNat m * rpow M (m - 1) * cabs (a' - a) * rpow M (m - 1) =
          ofNat m * rpow M ((m - 1) + (m - 1)) * cabs (a' - a) := by
        rw [rpow_add, R.mul_assoc (ofNat m * rpow M (m - 1)), R.mul_comm (cabs (a' - a)) (rpow M (m - 1)),
            ← R.mul_assoc (ofNat m * rpow M (m - 1)), R.mul_assoc (ofNat m) (rpow M (m - 1)) (rpow M (m - 1))]
      rw [heq] at h3
      have hm_nn : (0 : R) ≤ ofNat m := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)
      have h4 := mul_le_mul_of_nonneg_left (hmonoM ((m - 1) + (m - 1)) (2 * m) (by omega)) hm_nn
      exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right h4 (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_of_lt ha'd) (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)) (rpow_nonneg (le_of_lt hM_pos) _))))
    have ht2 : rpow (cabs a) m * cabs (cpow (conj b') (m - 1) - cpow (conj b) (m - 1)) ≤ ofNat m * rpow M (2 * m) * δ := by
      have hcb' : cabs (conj b') ≤ M := by rw [cabs_conj]; exact hb'_leM
      have hcb : cabs (conj b) ≤ M := by rw [cabs_conj]; exact hb_leM
      have h1 := cabs_cpow_sub_le (conj b') (conj b) hcb' hcb (m - 1)
      have hdiff_conj : cabs (conj b' - conj b) = cabs (b' - b) := by
        have : conj b' - conj b = conj (b' - b) := by
          apply C.ext
          · rfl
          · show -b'.im - -b.im = -(b'.im - b.im)
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
        rw [this, cabs_conj]
      rw [hdiff_conj] at h1
      have h2 := rpow_le_rpow (cabs_nonneg a) ha_leM m
      have h3 := le_trans (mul_le_mul_of_nonneg_right h2 (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left h1 (rpow_nonneg (le_of_lt hM_pos) m))
      have heq : rpow M m * (ofNat (m - 1) * rpow M (m - 1 - 1) * cabs (b' - b)) =
          ofNat (m - 1) * rpow M (m + (m - 1 - 1)) * cabs (b' - b) := by
        rw [rpow_add, ← R.mul_assoc (rpow M m), ← R.mul_assoc (rpow M m), R.mul_comm (rpow M m) (ofNat (m - 1)),
            R.mul_assoc (ofNat (m - 1)) (rpow M m) (rpow M (m - 1 - 1))]
      rw [heq] at h3
      have h4a : ofNat (m - 1) ≤ ofNat m := ofRat_le_iff.mpr (by exact_mod_cast (by omega : m - 1 ≤ m))
      have h4b := hmonoM (m + (m - 1 - 1)) (2 * m) (by omega)
      have h4 := le_trans (mul_le_mul_of_nonneg_right h4a (rpow_nonneg (le_of_lt hM_pos) _))
        (mul_le_mul_of_nonneg_left h4b (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)))
      exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_right h4 (cabs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_of_lt hb'd) (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m)) (rpow_nonneg (le_of_lt hM_pos) _))))
    have hsum := le_trans htri (R.add_le_add ht1 ht2)
    rw [← R.add_mul] at hsum
    have hlt_L : (ofNat m * rpow M (2 * m) + ofNat m * rpow M (2 * m)) * δ < L_lip * δ := by
      have h1 : ofNat m * rpow M (2 * m) + ofNat m * rpow M (2 * m) < L_lip := by
        show _ < _ + 1; have := add_lt_add_left zero_lt_one (ofNat m * rpow M (2 * m) + ofNat m * rpow M (2 * m))
        rwa [R.add_zero] at this
      have := mul_lt_mul_of_pos_left h1 hδ_pos
      rwa [R.mul_comm δ, R.mul_comm δ] at this
    have hLδ_le : L_lip * δ ≤ dF := by
      have := mul_le_mul_of_nonneg_left hδ_leF (le_of_lt hL_pos)
      rwa [R.mul_comm dF, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hL_pos), R.one_mul] at this
    exact lt_of_le_of_lt hsum (lt_of_lt_of_le hlt_L hLδ_le)
  exact ⟨hm, hb'_ne, ha'_ne, fun hex => hdF _ hGF ((InUm_cond_iff hb'_ne).mp hex)⟩

/-- Helper: |cexpI θ - 1| <= 3 * θ for 0 <= θ <= 1/2 (from cexpI_approx at K = 1). -/
theorem cabs_cexpI_sub_one_le {θ : R} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ R.inv (ofNat 2)) :
    cabs (cexpI θ - 1) ≤ ofNat 3 * θ := by
  have hK : rabs θ * ofNat 2 ≤ ofNat 1 := by
    rw [rabs_of_nonneg hθ0]
    have := mul_le_mul_of_nonneg_right hθ1 (le_of_lt (ofNat_pos (by decide : 0 < 2)))
    rwa [R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2)))] at this
  have happrox := cexpI_approx θ 1 hK
  have hexp1 : expISum θ 1 - 1 = I * ofR θ := by
    unfold expISum expISum
    have hinv1 : invFact 1 = 1 := by
      show R.inv (ofNat 1) = 1
      have h1' : ofNat 1 = (1 : R) := rfl; rw [h1']
      calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel (ne_zero_of_pos zero_lt_one)
    have hofR1 : ofR (1 : R) = 1 := rfl
    rw [hinv1, hofR1, cpow, cpow, C.one_mul, C.one_mul, C.sub_eq_add_neg, C.add_comm 1, C.add_assoc, C.add_neg_cancel, C.add_zero]
  have hsplit : cexpI θ - 1 = (cexpI θ - expISum θ 1) + (expISum θ 1 - 1) := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc (cexpI θ),
        ← C.add_assoc (-(expISum θ 1)) (expISum θ 1), c_neg_add_cancel, C.zero_add]
  rw [hsplit, hexp1]
  have htri := cabs_add_le (cexpI θ - expISum θ 1) (I * ofR θ)
  rw [cabs_mul, cabs_I, R.one_mul, cabs_ofR_nonneg hθ0] at htri
  have hθ_le1 : θ ≤ 1 := by
    have h2ge1 : (1 : R) ≤ ofNat 2 := ofRat_le_iff.mpr (by exact_mod_cast (by decide : 1 ≤ 2))
    have hhalf : R.inv (ofNat 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2ge1 (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2))))
      rwa [R.mul_one, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2)))] at this
    exact le_trans hθ1 hhalf
  have htail : ofNat 2 * (invFact 2 * rpow (rabs θ) 2) ≤ θ := by
    rw [rabs_of_nonneg hθ0]
    have hinv2 : ofNat 2 * invFact 2 = 1 := by
      show ofNat 2 * R.inv (ofNat 2) = 1
      exact R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2)))
    rw [← R.mul_assoc, hinv2, R.one_mul, rpow_succ, rpow_succ, rpow_zero, R.one_mul]
    have := mul_le_mul_of_nonneg_left hθ_le1 hθ0; rwa [R.mul_one] at this
  have h2θ : θ + θ ≤ ofNat 3 * θ := by
    have h1 : θ + θ = ofNat 2 * θ := by rw [ofNat_two_eq, R.add_mul, R.one_mul]
    rw [h1]; exact mul_le_mul_of_nonneg_right (ofRat_le_iff.mpr (by exact_mod_cast (by decide : 2 ≤ 3))) hθ0
  exact le_trans htri (le_trans (R.add_le_add (le_trans happrox htail) (R.le_refl θ)) h2θ)

/-- U_m is DENSE in C^m (in the l_infinity metric)! -/
theorem Um_is_dense {m : Nat} (hm : 3 ≤ m) (z : Nat → C) {ε : R} (hε : 0 < ε) :
    ∃ z' : Nat → C, InUm m z' ∧ ∀ i, i < m → cabs (z' i - z i) < ε := by
  -- Step 1: Choose b' near z (m - 1) with b' ≠ 0 and |b' - z(m-1)| < ε
  let b := z (m - 1)
  have hb'_ex : ∃ b' : C, b' ≠ 0 ∧ cabs (b' - b) < ε := by
    by_cases h0 : b = 0
    · refine ⟨ofR (ε / ofNat 2), ?_, ?_⟩
      · intro hc
        have hre : ε / ofNat 2 = 0 := congrArg C.re hc
        exact lt_irrefl 0 (hre ▸ div_pos hε (ofNat_pos (by decide : 0 < 2)))
      · rw [h0, C.sub_eq_add_neg, c_neg_zero, C.add_zero, cabs_ofR_nonneg (le_of_lt (div_pos hε (ofNat_pos (by decide : 0 < 2))))]
        have hhh := half_add_half ε
        have := add_lt_add_left (div_pos hε (ofNat_pos (by decide : 0 < 2))) (ε / ofNat 2)
        rwa [R.add_zero, hhh] at this
    · refine ⟨b, h0, ?_⟩
      rw [C.sub_eq_add_neg, C.add_neg_cancel, cabs_zero]; exact hε
  obtain ⟨b', hb'_ne, hb'_dist⟩ := hb'_ex
  -- Step 2: Choose a' near z (m - 2) with a' ≠ 0, |a' - z(m-2)| < ε, and a'^m * conj(b')^{m-1} ∉ [0, ∞)!
  let a := z (m - 2)
  let u := cpow (conj b') (m - 1)
  have hu_ne : u ≠ 0 := fun hc => by
    have h1 : cabs u = rpow (cabs (conj b')) (m - 1) := cabs_cpow (conj b') (m - 1)
    rw [hc, cabs_zero, cabs_conj] at h1
    exact lt_irrefl 0 (h1 ▸ rpow_pos (cabs_pos hb'_ne) (m - 1))
  have ha'_exists : ∃ a' : C, a' ≠ 0 ∧ cabs (a' - a) < ε ∧ ¬ ((cpow a' m * u).im = 0 ∧ 0 ≤ (cpow a' m * u).re) := by
    by_cases ha0 : a = 0
    · have hIu_ne : I * C.inv u ≠ 0 := fun hc => by
        have h1 := cabs_mul I (C.inv u); rw [hc, cabs_zero, cabs_I, R.one_mul, cabs_inv_eq hu_ne] at h1
        exact lt_irrefl 0 (h1 ▸ inv_pos (cabs_pos hu_ne))
      obtain ⟨v, hv_pow⟩ := exists_cmplx_nthRoot m (by omega : 1 ≤ m) (I * C.inv u) hIu_ne
      have hv_ne : v ≠ 0 := fun hc => by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hc, hm1, cpow, C.mul_zero] at hv_pow
        have h1 : cabs (I * C.inv u) = 0 := by rw [← hv_pow, cabs_zero]
        rw [cabs_mul, cabs_I, R.one_mul, cabs_inv_eq hu_ne] at h1
        exact lt_irrefl 0 (h1 ▸ inv_pos (cabs_pos hu_ne))
      let r := ε / ofNat 2 * R.inv (cabs v)
      have hr_pos : 0 < r := mul_pos (div_pos hε (ofNat_pos (by decide : 0 < 2))) (inv_pos (cabs_pos hv_ne))
      let a' := ofR r * v
      refine ⟨a', ?_, ?_, ?_⟩
      · intro hc
        have h1 : cabs a' = cabs (ofR r) * cabs v := cabs_mul (ofR r) v
        rw [hc, cabs_zero, cabs_ofR_nonneg (le_of_lt hr_pos)] at h1
        exact lt_irrefl 0 (h1 ▸ mul_pos hr_pos (cabs_pos hv_ne))
      · rw [ha0, C.sub_eq_add_neg, c_neg_zero, C.add_zero]
        show cabs (ofR r * v) < ε
        rw [cabs_mul, cabs_ofR_nonneg (le_of_lt hr_pos)]
        have heq : r * cabs v = ε / ofNat 2 := by
          show ε / ofNat 2 * R.inv (cabs v) * cabs v = ε / ofNat 2
          rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos (cabs_pos hv_ne)), R.mul_one]
        rw [heq]
        have hhh := half_add_half ε
        have := add_lt_add_left (div_pos hε (ofNat_pos (by decide : 0 < 2))) (ε / ofNat 2)
        rwa [R.add_zero, hhh] at this
      · intro ⟨him, _⟩
        have hcpow : cpow a' m = ofR (rpow r m) * cpow v m := by
          have aux : ∀ (s : R) (p : Nat), cpow (ofR s * v) p = ofR (rpow s p) * cpow v p := fun s p => by
            induction p with
            | zero => simp [cpow, rpow_zero]; exact (C.one_mul 1).symm
            | succ p ihp =>
              rw [cpow, ihp, rpow_succ, ofR_mul_eq, cpow]
              rw [C.mul_assoc (ofR (rpow s p)), ← C.mul_assoc (cpow v p) (ofR s) v,
                  C.mul_comm (cpow v p) (ofR s), C.mul_assoc (ofR s) (cpow v p) v, ← C.mul_assoc]
          exact aux r m
        rw [hcpow, hv_pow, C.mul_assoc, C.mul_assoc, C.mul_comm (C.inv u) u, C.mul_inv_cancel hu_ne, C.mul_one] at him
        have hI_im : (ofR (rpow r m) * I).im = rpow r m := by
          show rpow r m * 1 + 0 * 0 = rpow r m; rw [R.mul_one, R.mul_zero, R.add_zero]
        rw [hI_im] at him
        exact lt_irrefl 0 (him ▸ rpow_pos hr_pos m)
    · -- a ≠ 0: either (a^m * u) ∉ [0, ∞) already, or rotate a by a tiny angle θ!
      by_cases halready : ¬ ((cpow a m * u).im = 0 ∧ 0 ≤ (cpow a m * u).re)
      · refine ⟨a, ha0, ?_, halready⟩
        rw [C.sub_eq_add_neg, C.add_neg_cancel, cabs_zero]; exact hε
      · have hpos_re : (cpow a m * u).im = 0 ∧ 0 ≤ (cpow a m * u).re :=
          Classical.byContradiction halready
        have hF_ne : cpow a m * u ≠ 0 := fun hc => by
          have h1 := cabs_mul (cpow a m) u; rw [hc, cabs_zero, cabs_cpow] at h1
          exact lt_irrefl 0 (h1 ▸ mul_pos (rpow_pos (cabs_pos ha0) m) (cabs_pos hu_ne))
        have hF_re_pos : 0 < (cpow a m * u).re := by
          rcases hpos_re.2 with hlt | heq0
          · exact hlt
          · exfalso; apply hF_ne; apply C.ext; exact heq0.symm; exact hpos_re.1
        -- Pick tiny angle θ > 0: θ < min(1/2, piHalf / m, ε / (6 * |a|))!
        let θ := rmin (rmin (R.inv (ofNat 2)) (piHalf / ofNat m)) (ε / (ofNat 6 * cabs a))
        have hθ_pos : 0 < θ :=
          lt_rmin (lt_rmin (inv_pos (ofNat_pos (by decide : 0 < 2))) (div_pos piHalf_pos (ofNat_pos (by omega : 0 < m))))
            (div_pos hε (mul_pos (ofNat_pos (by decide : 0 < 6)) (cabs_pos ha0)))
        have hθ_le1 : θ ≤ R.inv (ofNat 2) := le_trans (rmin_le_left _ _) (rmin_le_left _ _)
        have hθ_pi : θ ≤ piHalf / ofNat m := le_trans (rmin_le_left _ _) (rmin_le_right _ _)
        have hθ_eps : θ ≤ ε / (ofNat 6 * cabs a) := rmin_le_right _ _
        let a' := a * cexpI θ
        refine ⟨a', ?_, ?_, ?_⟩
        · intro hc
          have h1 : cabs a' = cabs a * cabs (cexpI θ) := cabs_mul a (cexpI θ)
          rw [hc, cabs_zero, cabs_cexpI, R.mul_one] at h1
          exact lt_irrefl 0 (h1 ▸ cabs_pos ha0)
        · have hdiff : a' - a = a * (cexpI θ - 1) := by
            show a * cexpI θ - a = _; rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add, c_mul_neg, C.mul_one]
          rw [hdiff, cabs_mul]
          have h1 := mul_le_mul_of_nonneg_left (cabs_cexpI_sub_one_le (le_of_lt hθ_pos) hθ_le1) (cabs_nonneg a)
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_eps (le_of_lt (ofNat_pos (by decide : 0 < 3)))) (cabs_nonneg a)
          have h3 : cabs a * (ofNat 3 * (ε / (ofNat 6 * cabs a))) = ε / ofNat 2 := by
            have h6 : ofNat 6 = ofNat 2 * ofNat 3 := by rw [← ofNat_mul]
            have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
            have h3ne : ofNat 3 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 3))
            have hane : cabs a ≠ 0 := ne_zero_of_pos (cabs_pos ha0)
            change cabs a * (ofNat 3 * (ε * R.inv (ofNat 6 * cabs a))) = ε * R.inv (ofNat 2)
            rw [h6, inv_mul_eq (ne_zero_of_pos (mul_pos (ofNat_pos (by decide : 0 < 2)) (ofNat_pos (by decide : 0 < 3)))) hane,
                inv_mul_eq h2ne h3ne]
            calc cabs a * (ofNat 3 * (ε * (R.inv (cabs a) * (R.inv (ofNat 3) * R.inv (ofNat 2)))))
                = (cabs a * R.inv (cabs a)) * ((ofNat 3 * R.inv (ofNat 3)) * (ε * R.inv (ofNat 2))) := by
                  rw [R.mul_comm ε, ← R.mul_assoc (R.inv (cabs a)), R.mul_assoc (R.inv (cabs a) * R.inv (ofNat 3)),
                      R.mul_comm (R.inv (ofNat 2)) ε, R.mul_assoc (R.inv (cabs a)) (R.inv (ofNat 3)),
                      ← R.mul_assoc (ofNat 3) (R.inv (cabs a)), R.mul_comm (ofNat 3) (R.inv (cabs a)),
                      R.mul_assoc (R.inv (cabs a)) (ofNat 3), ← R.mul_assoc (cabs a) (R.inv (cabs a)),
                      ← R.mul_assoc (ofNat 3) (R.inv (ofNat 3))]
              _ = ε * R.inv (ofNat 2) := by rw [R.mul_inv_cancel hane, R.mul_inv_cancel h3ne, R.one_mul, R.one_mul]
          rw [h3] at h2
          have hhalf_lt : ε / ofNat 2 < ε := by
            have hhh := half_add_half ε
            have := add_lt_add_left (div_pos hε (ofNat_pos (by decide : 0 < 2))) (ε / ofNat 2)
            rwa [R.add_zero, hhh] at this
          exact lt_of_le_of_lt (le_trans h1 h2) hhalf_lt
        · intro ⟨him, _⟩
          have hcpow : cpow a' m = cpow a m * cexpI (ofNat m * θ) := by
            have aux : ∀ p : Nat, cpow (a * cexpI θ) p = cpow a p * cpow (cexpI θ) p := fun p => by
              induction p with
              | zero => simp [cpow]; exact (C.one_mul 1).symm
              | succ p ihp =>
                rw [cpow, ihp, cpow, cpow]
                rw [C.mul_assoc (cpow a p), ← C.mul_assoc (cpow (cexpI θ) p) a (cexpI θ),
                    C.mul_comm (cpow (cexpI θ) p) a, C.mul_assoc a (cpow (cexpI θ) p) (cexpI θ), ← C.mul_assoc]
            rw [aux m, cexpI_cpow]
          rw [hcpow, C.mul_assoc, C.mul_comm (cexpI (ofNat m * θ)) u, ← C.mul_assoc] at him
          have him_eq : (cpow a m * u * cexpI (ofNat m * θ)).im = (cpow a m * u).re * rsin (ofNat m * θ) := by
            show (cpow a m * u).re * rsin (ofNat m * θ) + (cpow a m * u).im * rcos (ofNat m * θ) = _
            rw [hpos_re.1, R.zero_mul, R.add_zero]
          rw [him_eq] at him
          have hmθ_pos : 0 < ofNat m * θ := mul_pos (ofNat_pos (by omega : 0 < m)) hθ_pos
          have hmθ_lt : ofNat m * θ < ofNat 2 * piHalf := by
            have h1 := mul_le_mul_of_nonneg_left hθ_pi (le_of_lt (ofNat_pos (by omega : 0 < m)))
            have h2 : ofNat m * (piHalf / ofNat m) = piHalf := by
              change ofNat m * (piHalf * R.inv (ofNat m)) = piHalf
              rw [R.mul_comm piHalf, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by omega : 0 < m))), R.one_mul]
            rw [h2] at h1
            have h3 : piHalf < ofNat 2 * piHalf := by
              rw [ofNat_two_eq, R.add_mul, R.one_mul]
              have := add_lt_add_left piHalf_pos piHalf; rwa [R.add_zero] at this
            exact lt_of_le_of_lt h1 h3
          exact lt_irrefl 0 (him ▸ mul_pos hF_re_pos (rsin_pos_on_zero_pi hmθ_pos hmθ_lt))
  obtain ⟨a', ha'_ne, ha'_dist, ha'_notpos⟩ := ha'_exists
  let z' : Nat → C := fun i => if i = m - 1 then b' else if i = m - 2 then a' else z i
  refine ⟨z', ?_, ?_⟩
  · have h1 : z' (m - 1) = b' := by simp [z']
    have h2 : z' (m - 2) = a' := by
      have hne : m - 2 ≠ m - 1 := by omega
      simp [z', hne]
    unfold InUm; rw [h1, h2]
    exact ⟨hm, hb'_ne, ha'_ne, fun hex => ha'_notpos ((InUm_cond_iff hb'_ne).mp hex)⟩
  · intro i hi
    by_cases h1 : i = m - 1
    · subst h1; simp only [z', ↓reduceIte]; exact hb'_dist
    · by_cases h2 : i = m - 2
      · subst h2; simp only [z', h1, ↓reduceIte]; exact ha'_dist
      · simp only [z', h1, h2, ↓reduceIte, C.sub_eq_add_neg, C.add_neg_cancel, cabs_zero]; exact hε

/-- Positive-phase locus is in the complement of W (with C(z) = 1)!
    If z i = α^(i+1) * r_i with r_i >= 0, then |sum h(x)| = sum |h(x)| for all n! -/
theorem positive_phase_exact {m n : Nat} (α : C) (r : Nat → R) (hr : ∀ i, 0 ≤ r i) :
    let z : Nat → C := fun i => cpow α (i + 1) * ofR (r i)
    listRSum ((allWalks m n).map (hAbsWeight z n)) =
      cabs (listCSum ((allWalks m n).map (hWeight z n))) := by
  intro z
  -- For every walk w with w.sum = n, vProd z w = α^n * ofR (vAbsProd_r r w)!
  have hvProd_eq : ∀ w : List Nat, (∀ s ∈ w, 1 ≤ s) →
      ∃ t : R, 0 ≤ t ∧ vProd z w = cpow α w.sum * ofR t ∧ vAbsProd z w = rpow (cabs α) w.sum * t := by
    intro w hw
    induction w with
    | nil =>
      refine ⟨1, le_of_lt zero_lt_one, ?_, ?_⟩
      · simp [vProd, cpow]; exact (C.one_mul 1).symm
      · simp [vAbsProd, rpow_zero, R.one_mul]
    | cons s ws ih =>
      obtain ⟨t, ht0, hvp, hvap⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem s hx))
      have hs1 : 1 ≤ s := hw s List.mem_cons_self
      have hsr : s - 1 + 1 = s := by omega
      refine ⟨r (s - 1) * t, mul_nonneg (hr (s - 1)) ht0, ?_, ?_⟩
      · unfold vProd; rw [hvp, List.sum_cons, cpow_add, ofR_mul_eq]
        show (cpow α (s - 1 + 1) * ofR (r (s - 1))) * (cpow α ws.sum * ofR t) = _
        rw [hsr]
        rw [C.mul_assoc (cpow α s), ← C.mul_assoc (ofR (r (s - 1))) (cpow α ws.sum) (ofR t),
            C.mul_comm (ofR (r (s - 1))) (cpow α ws.sum), C.mul_assoc (cpow α ws.sum), ← C.mul_assoc]
      · unfold vAbsProd; rw [hvap, List.sum_cons, rpow_add]
        show cabs (cpow α (s - 1 + 1) * ofR (r (s - 1))) * (rpow (cabs α) ws.sum * t) = _
        rw [hsr, cabs_mul, cabs_cpow, cabs_ofR_nonneg (hr (s - 1))]
        rw [R.mul_assoc (rpow (cabs α) s), ← R.mul_assoc (r (s - 1)) (rpow (cabs α) ws.sum) t,
            R.mul_comm (r (s - 1)) (rpow (cabs α) ws.sum), R.mul_assoc (rpow (cabs α) ws.sum), ← R.mul_assoc]
  -- For every walk w in allWalks m n, hWeight z n w = cpow α n * ofR (t_w) and hAbsWeight z n w = rpow (cabs α) n * t_w!
  have hwalk_eq : ∀ l : List (List Nat), (∀ w ∈ l, (∀ s ∈ w, 1 ≤ s) ∧ w.sum = n) →
      ∃ T : R, 0 ≤ T ∧ listCSum (l.map (hWeight z n)) = cpow α n * ofR T ∧
        listRSum (l.map (hAbsWeight z n)) = rpow (cabs α) n * T := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨0, R.le_refl 0, ?_, ?_⟩
      · simp [listCSum]; exact (C.mul_zero _).symm
      · simp [listRSum]; exact (R.mul_zero _).symm
    | cons w ws ih =>
      obtain ⟨T, hT0, hcs, hrs⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem w hx))
      have hw := hl w List.mem_cons_self
      obtain ⟨t, ht0, hvp, hvap⟩ := hvProd_eq w hw.1
      rw [hw.2] at hvp hvap
      have hh1_nn : 0 ≤ h1Weight n w := h1Aux_nonneg n 0 w hw.1 (by omega)
      refine ⟨h1Weight n w * t + T, by have := R.add_le_add (mul_nonneg hh1_nn ht0) hT0; rwa [R.add_zero] at this, ?_, ?_⟩
      · simp only [List.map_cons, listCSum]
        rw [hcs, ofR_add_eq, C.mul_add]
        congr 1
        unfold hWeight; rw [hvp, ofR_mul_eq, ← C.mul_assoc, C.mul_comm (ofR (h1Weight n w)) (cpow α n), C.mul_assoc]
      · simp only [List.map_cons, listRSum]
        rw [hrs, R.mul_add]
        congr 1
        rw [hAbsWeight_eq z n w hw.1 (Nat.le_of_eq hw.2), hvap, ← R.mul_assoc, R.mul_comm (h1Weight n w) (rpow (cabs α) n), R.mul_assoc]
  obtain ⟨T, hT0, hcs, hrs⟩ := hwalk_eq (allWalks m n) (fun w hw => by
    unfold allWalks at hw
    have h := (mem_walksTo_iff m n w).mp hw
    exact ⟨fun s hs => (h.1 s hs).1, h.2⟩)
  rw [hcs, hrs, cabs_mul, cabs_cpow, cabs_ofR_nonneg hT0]

/-- Corollary: Every positive-phase point z_i = α^{i+1} * r_i (r_i >= 0) is NOT in W (C(z) = 1)! -/
theorem positive_phase_not_in_W {m : Nat} (α : C) (r : Nat → R) (hr : ∀ i, 0 ≤ r i) :
    ¬ exceptionalSet m (fun i => cpow α (i + 1) * ofR (r i)) := by
  intro hW
  apply hW
  refine ⟨1, fun n _ => ?_⟩
  rw [R.one_mul, positive_phase_exact α r hr]
  exact R.le_refl _

/-- For m = 1, (9.5) holds for EVERY z : Nat → C with C(z) = 1 (so W = ∅ for m = 1)! -/
theorem m1_always_holds (z : Nat → C) : ¬ exceptionalSet 1 z := by
  intro hW
  apply hW
  refine ⟨1, fun n _ => ?_⟩
  rw [R.one_mul, sum_hWeight_eq_Pmn, sum_hAbsWeight_eq_PmnAbs]
  -- For m = 1, dpAbs 1 n z k = cabs (dpVal 1 n z k) for all k <= n!
  have hdp_eq : ∀ k : Nat, k ≤ n → dpAbs 1 n z k = cabs (dpVal 1 n z k) := by
    intro k
    induction k with
    | zero => intro _; unfold dpAbs dpVal; rw [cabs_one]
    | succ k ih =>
      intro hkn
      unfold dpAbs dpVal
      simp only [rsum, csum, R.zero_add, C.zero_add]
      have hle : 0 + 1 ≤ k + 1 := by omega
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hlt : k + 1 < n
      · simp only [hlt, ↓reduceIte, cabs_mul, cabs_ofR_nonneg (le_of_lt (inv_pos (ofNat_pos (denomNat_pos (by omega : 1 ≤ k + 1) hlt))))]
        rw [ih (by omega)]
      · simp only [hlt, ↓reduceIte, cabs_mul]
        rw [ih (by omega)]
  unfold P_mn P_mn_abs
  rw [hdp_eq n (Nat.le_refl n)]
  exact R.le_refl _


/-! ## Section 8: Finite-Box Cover (Jordan / Lebesgue Measure Zero) of C^m \ W -/

/-- A 2D axis-aligned rectangle [x1, x2] x [y1, y2] in C. -/
structure Rect2D where
  x1 : R
  x2 : R
  y1 : R
  y2 : R

def Rect2D.mem (Q : Rect2D) (z : C) : Prop :=
  Q.x1 ≤ z.re ∧ z.re ≤ Q.x2 ∧ Q.y1 ≤ z.im ∧ z.im ≤ Q.y2

noncomputable def Rect2D.area (Q : Rect2D) : R :=
  (Q.x2 - Q.x1) * (Q.y2 - Q.y1)

/-- A 2m-dimensional axis-aligned box in C^m: for each coordinate i < m, a Rect2D. -/
abbrev BoxCm := Nat → Rect2D

def BoxCm.mem (m : Nat) (B : BoxCm) (z : Nat → C) : Prop :=
  ∀ i, i < m → (B i).mem (z i)

noncomputable def BoxCm.vol (m : Nat) (B : BoxCm) : R :=
  rprod (fun i => (B i).area) 0 m

/-- Total 2m-dimensional volume of a finite list of boxes in C^m. -/
noncomputable def totalVol (m : Nat) : List BoxCm → R
  | [] => 0
  | B :: Bs => B.vol m + totalVol m Bs

/-- Polynomial evaluation (list of coefficients, lowest degree first). -/
noncomputable def polyEval (cs : List C) (x : C) : C :=
  match cs with
  | [] => 0
  | c :: rest => c + x * polyEval rest x

/-- Helper: synthetic division of a polynomial by (x - r):
    polyEval cs x - polyEval cs r = (x - r) * polyEval (polyDiv cs r) x. -/
noncomputable def polyDiv (cs : List C) (r : C) : List C :=
  match cs with
  | [] => []
  | [_] => []
  | _ :: rest => (polyEval rest r) :: polyDiv rest r

theorem polyEval_sub_eq_mul_polyDiv (cs : List C) (r x : C) :
    polyEval cs x - polyEval cs r = (x - r) * polyEval (polyDiv cs r) x := by
  induction cs with
  | nil =>
    simp [polyEval, polyDiv, C.sub_eq_add_neg, c_neg_zero, C.add_zero, C.mul_zero]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp [polyEval, polyDiv, C.mul_zero, C.add_zero, C.sub_eq_add_neg, C.add_neg_cancel]
    | cons d rest' =>
      show (c + x * polyEval (d :: rest') x) - (c + r * polyEval (d :: rest') r) =
        (x - r) * (polyEval (d :: rest') r + x * polyEval (polyDiv (d :: rest') r) x)
      rw [C.mul_add, ← C.mul_assoc (x - r) x, C.mul_comm (x - r) x, C.mul_assoc x (x - r), ← ih]
      let Px := polyEval (d :: rest') x
      let Pr := polyEval (d :: rest') r
      show (c + x * Px) - (c + r * Pr) = (x - r) * Pr + x * (Px - Pr)
      rw [C.sub_eq_add_neg, c_neg_add, C.sub_eq_add_neg x r, C.add_mul, c_neg_mul,
          C.sub_eq_add_neg Px Pr, C.mul_add, c_mul_neg]
      calc c + x * Px + (-c + -(r * Pr))
          = (c + -c) + (x * Px + -(r * Pr)) := by
            rw [C.add_assoc c (x * Px), ← C.add_assoc (x * Px) (-c), C.add_comm (x * Px) (-c),
                C.add_assoc (-c) (x * Px), ← C.add_assoc c (-c)]
        _ = x * Px + -(r * Pr) := by rw [C.add_neg_cancel, C.zero_add]
        _ = (x * Pr + -(r * Pr)) + (x * Px + -(x * Pr)) := by
            rw [C.add_assoc (x * Pr) (-(r * Pr)), C.add_comm (x * Px) (-(x * Pr)),
                ← C.add_assoc (-(r * Pr)) (-(x * Pr)), C.add_comm (-(r * Pr)) (-(x * Pr)),
                C.add_assoc (-(x * Pr)) (-(r * Pr)), ← C.add_assoc (x * Pr) (-(x * Pr)),
                C.add_neg_cancel, C.zero_add, C.add_comm (-(r * Pr))]

theorem polyDiv_length (cs : List C) (r : C) : (polyDiv cs r).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons _ rest ih =>
    cases rest with
    | nil => rfl
    | cons d rest' => simp [polyDiv, ih]

/-- A polynomial of length <= d vanishing at d distinct roots is identically zero! -/
theorem polyEval_eq_zero_of_roots (d : Nat) :
    ∀ (cs : List C) (rs : List C),
      cs.length ≤ d → rs.length = d → rs.Nodup →
      (∀ r ∈ rs, polyEval cs r = 0) →
      ∀ x : C, polyEval cs x = 0 := by
  induction d with
  | zero =>
    intro cs rs hlen _ _ _ x
    cases cs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ d ih =>
    intro cs rs hlen hrs hnd hroots x
    cases rs with
    | nil => simp at hrs
    | cons r rs' =>
      rw [List.nodup_cons] at hnd
      have hr0 : polyEval cs r = 0 := hroots r List.mem_cons_self
      have hdiv := polyEval_sub_eq_mul_polyDiv cs r x
      rw [hr0, C.sub_eq_add_neg, c_neg_zero, C.add_zero] at hdiv
      rw [hdiv]
      have hq0 : polyEval (polyDiv cs r) x = 0 := by
        apply ih (polyDiv cs r) rs' (by rw [polyDiv_length]; omega) (by simp at hrs; omega) hnd.2
        · intro r' hr'
          have h1 := polyEval_sub_eq_mul_polyDiv cs r r'
          rw [hr0, hroots r' (List.mem_cons_of_mem r hr'), C.sub_eq_add_neg, c_neg_zero, C.add_zero] at h1
          have hne : r' - r ≠ 0 := fun hc => by
            have heq : r' = r := by
              calc r' = (r' - r) + r := by rw [C.sub_eq_add_neg, C.add_assoc, c_neg_add_cancel, C.add_zero]
                _ = 0 + r := by rw [hc]
                _ = r := C.zero_add r
            exact hnd.1 (heq ▸ hr')
          have hmul := congrArg (fun u => C.inv (r' - r) * u) h1.symm
          rw [← C.mul_assoc, C.mul_comm (C.inv (r' - r)) (r' - r), C.mul_inv_cancel hne, C.one_mul, C.mul_zero] at hmul
          exact hmul
      rw [hq0, C.mul_zero]

/-- Helper: multiply a polynomial by (x - a) at the coefficient level. -/
noncomputable def polyMulLin (cs : List C) (a : C) : List C :=
  match cs with
  | [] => []
  | c :: rest => (-a * c) :: (polyMulLinAux c rest a)
where
  polyMulLinAux (prev : C) (rest : List C) (a : C) : List C :=
    match rest with
    | [] => [prev]
    | c :: rest' => (prev - a * c) :: polyMulLinAux c rest' a

theorem polyEval_polyMulLinAux (prev : C) (rest : List C) (a x : C) :
    polyEval (polyMulLin.polyMulLinAux prev rest a) x = prev + (x - a) * polyEval rest x := by
  induction rest generalizing prev with
  | nil =>
    simp [polyMulLin.polyMulLinAux, polyEval, C.mul_zero, C.add_zero]
  | cons c rest' ih =>
    simp only [polyMulLin.polyMulLinAux, polyEval]
    rw [ih c, C.mul_add, C.mul_add, C.sub_eq_add_neg prev (a * c), C.sub_eq_add_neg x a,
        C.add_mul x (-a) c, c_neg_mul]
    let t := (x + -a) * (x * polyEval rest' x)
    have ht : x * ((x + -a) * polyEval rest' x) = t := by
      show x * ((x + -a) * polyEval rest' x) = (x + -a) * (x * polyEval rest' x)
      rw [← C.mul_assoc, C.mul_comm x (x + -a), C.mul_assoc]
    rw [ht]
    calc prev + -(a * c) + (x * c + t)
        = prev + (-(a * c) + (x * c + t)) := C.add_assoc _ _ _
      _ = prev + ((x * c + -(a * c)) + t) := by
          congr 1; rw [← C.add_assoc (-(a * c)) (x * c) t, C.add_comm (-(a * c)) (x * c)]
      _ = prev + ((x * c + -(a * c)) + t) := rfl

theorem polyEval_polyMulLin (cs : List C) (a x : C) :
    polyEval (polyMulLin cs a) x = (x - a) * polyEval cs x := by
  cases cs with
  | nil => simp [polyMulLin, polyEval, C.mul_zero]
  | cons c rest =>
    simp only [polyMulLin, polyEval]
    rw [polyEval_polyMulLinAux, C.mul_add, C.mul_add, C.sub_eq_add_neg x a, C.add_mul x (-a) c,
        c_neg_mul, ← C.add_assoc]
    congr 1
    · rw [C.add_comm]
    · rw [← C.mul_assoc, C.mul_comm x (x + -a), C.mul_assoc]

theorem polyMulLinAux_length (prev : C) (rest : List C) (a : C) :
    (polyMulLin.polyMulLinAux prev rest a).length = rest.length + 1 := by
  induction rest generalizing prev with
  | nil => rfl
  | cons c rest' ih => simp [polyMulLin.polyMulLinAux, ih]

theorem polyMulLin_length (cs : List C) (a : C) (hne : cs ≠ []) :
    (polyMulLin cs a).length = cs.length + 1 := by
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest => simp [polyMulLin, polyMulLinAux_length]

/-- Helper: leading coefficient of polyMulLin is preserved! -/
theorem polyMulLin_last (cs : List C) (a : C) (hne : cs ≠ []) :
    (polyMulLin cs a).getLast (by intro h; cases cs <;> simp [polyMulLin] at h hne) =
    cs.getLast hne := by
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
    have haux_ne : ∀ (prev : C) (l : List C), polyMulLin.polyMulLinAux prev l a ≠ [] := by
      intro prev l; cases l <;> simp [polyMulLin.polyMulLinAux]
    have haux : ∀ (prev : C) (l : List C),
        (polyMulLin.polyMulLinAux prev l a).getLast (haux_ne prev l) =
        (prev :: l).getLast (List.cons_ne_nil prev l) := by
      intro prev l; induction l generalizing prev with
      | nil => rfl
      | cons d l' ih =>
        unfold polyMulLin.polyMulLinAux
        rw [List.getLast_cons (haux_ne d l'), List.getLast_cons (List.cons_ne_nil d l')]
        exact ih d
    unfold polyMulLin
    rw [List.getLast_cons (haux_ne c rest)]
    exact haux c rest

/-- Build the polynomial prod_{k=0}^{L-1} (x - f k). -/
noncomputable def polyProdLin (f : Nat → C) : Nat → List C
  | 0 => [1]
  | L + 1 => polyMulLin (polyProdLin f L) (f L)

theorem polyEval_polyProdLin (f : Nat → C) (L : Nat) (x : C) :
    polyEval (polyProdLin f L) x = cprod (fun k => x - f k) 0 L := by
  induction L with
  | zero => simp [polyProdLin, polyEval, cprod, C.mul_zero, C.add_zero]
  | succ L ih =>
    simp only [polyProdLin, polyEval_polyMulLin, ih, cprod, Nat.zero_add, C.mul_comm]

theorem polyProdLin_ne_nil (f : Nat → C) (L : Nat) : polyProdLin f L ≠ [] := by
  induction L with
  | zero => simp [polyProdLin]
  | succ L ih =>
    unfold polyProdLin
    cases h : polyProdLin f L with
    | nil => exact False.elim (ih h)
    | cons _ _ => simp [polyMulLin]

theorem polyProdLin_length (f : Nat → C) (L : Nat) : (polyProdLin f L).length = L + 1 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [polyProdLin, polyMulLin_length _ _ (polyProdLin_ne_nil f L), ih]

theorem polyProdLin_last (f : Nat → C) (L : Nat) :
    (polyProdLin f L).getLast (polyProdLin_ne_nil f L) = 1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold polyProdLin
    rw [polyMulLin_last _ _ (polyProdLin_ne_nil f L), ih]

/-- Build the polynomial x^m - 1 of length m + 1. -/
noncomputable def polyXmSub1 (m : Nat) : List C :=
  match m with
  | 0 => [0]
  | m' + 1 => (-1 : C) :: (List.replicate m' (0 : C) ++ [1])

theorem polyEval_replicate_zero (k : Nat) (x : C) :
    polyEval (List.replicate k (0 : C) ++ [1]) x = cpow x k := by
  induction k with
  | zero => simp [polyEval, cpow, C.mul_zero, C.add_zero]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, polyEval, ih, C.zero_add, cpow, C.mul_comm]

theorem polyEval_polyXmSub1 {m : Nat} (hm : 1 ≤ m) (x : C) :
    polyEval (polyXmSub1 m) x = cpow x m - 1 := by
  cases m with
  | zero => omega
  | succ m' =>
    simp only [polyXmSub1, polyEval, polyEval_replicate_zero]
    rw [cpow, C.mul_comm x (cpow x m'), C.sub_eq_add_neg, C.add_comm]

/-- Polynomial difference of two lists of the same length L + 1 whose last entries are equal
    has length <= L (the leading terms cancel)! -/
noncomputable def polySub : List C → List C → List C
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a - b) :: polySub as bs

theorem polyEval_polySub (as bs : List C) (hlen : as.length = bs.length) (x : C) :
    polyEval (polySub as bs) x = polyEval as x - polyEval bs x := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [polySub, polyEval, C.sub_eq_add_neg, c_neg_zero, C.add_zero]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [polySub, polyEval, ih bs (by simp at hlen; omega)]
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, c_neg_add, C.mul_add, c_mul_neg]
      let p1 := x * polyEval as x
      let p2 := -(x * polyEval bs x)
      calc a + -b + (p1 + p2)
          = a + (-b + (p1 + p2)) := C.add_assoc _ _ _
        _ = a + ((p1 + -b) + p2) := by rw [← C.add_assoc (-b) p1 p2, C.add_comm (-b) p1]
        _ = a + (p1 + (-b + p2)) := by rw [C.add_assoc p1 (-b) p2]
        _ = (a + p1) + (-b + p2) := (C.add_assoc _ _ _).symm

/-- Exact cyclotomic factorization: Z^m - 1 = prod_{k=0}^{m-1} (Z - (omega m)^k)! -/
theorem cpow_sub_one_eq_cprod {m : Nat} (hm : 1 ≤ m) (Z : C) :
    cpow Z m - 1 = cprod (fun k => Z - cpow (omega m) k) 0 m := by
  -- Both sides are monic polynomials of degree m; their difference has length <= m (after dropping last 0)
  -- and vanishes at all m distinct roots 1, omega, ..., omega^{m-1}!
  let p1 := polyXmSub1 m
  let p2 := polyProdLin (fun k => cpow (omega m) k) m
  have hp1_len : p1.length = m + 1 := by
    cases m with | zero => omega | succ m' => simp [p1, polyXmSub1]
  have hp2_len : p2.length = m + 1 := polyProdLin_length _ m
  have hp1_last : p1.getLast (by intro h; rw [h] at hp1_len; simp at hp1_len) = 1 := by
    cases m with
    | zero => omega
    | succ m' =>
      show ((-1 : C) :: (List.replicate m' (0 : C) ++ [1])).getLast _ = 1
      rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (by simp)]
      rfl
  have hp2_last : p2.getLast (polyProdLin_ne_nil _ m) = 1 := polyProdLin_last _ m
  let diff := polySub p1 p2
  have hdiff_eval : ∀ x : C, polyEval diff x = (cpow x m - 1) - cprod (fun k => x - cpow (omega m) k) 0 m := by
    intro x
    rw [polyEval_polySub p1 p2 (hp1_len.trans hp2_len.symm), polyEval_polyXmSub1 hm, polyEval_polyProdLin]
  -- Drop the trailing 0 from diff: polyEval (diff.dropLast) x = polyEval diff x!
  have hdrop : ∀ (l : List C) (hne : l ≠ []), l.getLast hne = 0 → ∀ x : C, polyEval l.dropLast x = polyEval l x := by
    intro l
    induction l with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons a as ih =>
      intro hne hlast x
      cases as with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        simp [List.dropLast, polyEval, hlast, C.mul_zero, C.add_zero]
      | cons b bs =>
        simp only [List.dropLast]
        show a + x * polyEval (b :: bs).dropLast x = a + x * polyEval (b :: bs) x
        rw [List.getLast_cons (List.cons_ne_nil b bs)] at hlast
        rw [ih (List.cons_ne_nil b bs) hlast x]
  have hdiff_len : diff.length = m + 1 := by
    have aux : ∀ as bs : List C, as.length = bs.length → (polySub as bs).length = as.length := by
      intro as; induction as with
      | nil => intro bs h; cases bs <;> simp [polySub] at h ⊢
      | cons a as iha => intro bs h; cases bs with | nil => simp at h | cons b bs => simp [polySub, iha bs (by simp at h; omega)]
    rw [aux p1 p2 (hp1_len.trans hp2_len.symm), hp1_len]
  have hdiff_ne : diff ≠ [] := by intro h; rw [h] at hdiff_len; simp at hdiff_len
  have hdiff_last : diff.getLast hdiff_ne = 0 := by
    have aux : ∀ (as bs : List C) (hlen : as.length = bs.length) (ha : as ≠ []) (hb : bs ≠ []),
        (polySub as bs).getLast (by cases as <;> cases bs <;> simp [polySub] at hlen ha hb ⊢) =
        as.getLast ha - bs.getLast hb := by
      intro as; induction as with
      | nil => intro _ _ ha; exact False.elim (ha rfl)
      | cons a as iha =>
        intro bs hlen _ hb
        cases bs with
        | nil => exact False.elim (hb rfl)
        | cons b bs =>
          cases as with
          | nil => cases bs with | nil => rfl | cons _ _ => simp at hlen
          | cons a' as' =>
            cases bs with
            | nil => simp at hlen
            | cons b' bs' =>
              have hsub_ne : polySub (a' :: as') (b' :: bs') ≠ [] := by simp [polySub]
              unfold polySub
              rw [List.getLast_cons hsub_ne, List.getLast_cons (List.cons_ne_nil a' as'),
                  List.getLast_cons (List.cons_ne_nil b' bs')]
              exact iha (b' :: bs') (by simp at hlen ⊢; exact hlen) (List.cons_ne_nil a' as') (List.cons_ne_nil b' bs')
    rw [aux p1 p2 (hp1_len.trans hp2_len.symm) (by intro h; rw [h] at hp1_len; simp at hp1_len) (polyProdLin_ne_nil _ m),
        hp1_last, hp2_last, C.sub_eq_add_neg, C.add_neg_cancel]
  -- Apply polyEval_eq_zero_of_roots to diff.dropLast with roots rs = (List.range m).map (fun k => cpow (omega m) k)!
  let rs := (List.range m).map (fun k => cpow (omega m) k)
  have hrs_len : rs.length = m := by simp [rs]
  have hrs_nd : rs.Nodup := by
    have hnd_range : (List.range m).Nodup := List.nodup_range
    have hinj : ∀ a ∈ List.range m, ∀ b ∈ List.range m, cpow (omega m) a = cpow (omega m) b → a = b := by
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      apply Classical.byContradiction; intro hne
      exact omega_pow_ne ha hb hne heq
    -- Prove Nodup of map on a list where f is injective on elements of the list
    have aux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, cpow (omega m) a = cpow (omega m) b → a = b) →
        (l.map (fun k => cpow (omega m) k)).Nodup := by
      intro l hl hf; induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hc => ?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
        rw [List.mem_map] at hc
        rcases hc with ⟨b, hb, hfb⟩
        have hba := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
        exact hl.1 (hba ▸ hb)
    exact aux (List.range m) hnd_range hinj
  have hroots : ∀ r ∈ rs, polyEval diff.dropLast r = 0 := by
    intro r hr
    rw [hdrop diff hdiff_ne hdiff_last r, hdiff_eval r]
    rw [List.mem_map] at hr
    rcases hr with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    -- (omega^k)^m = 1
    have hpow1 : cpow (cpow (omega m) k) m = 1 := by
      have aux : ∀ p : Nat, cpow (cpow (omega m) k) p = cpow (omega m) (k * p) := fun p => by
        induction p with
        | zero => simp [cpow]
        | succ p ihp => rw [cpow, ihp, ← cpow_add, Nat.mul_succ]
      rw [aux m, Nat.mul_comm]
      have aux2 : ∀ p : Nat, cpow (omega m) (m * p) = 1 := fun p => by
        induction p with
        | zero => simp [cpow]
        | succ p ihp => rw [Nat.mul_succ, cpow_add, ihp, C.one_mul, omega_pow_m hm]
      exact aux2 k
    -- cprod has a zero factor at index k!
    have hprod0 : cprod (fun j => cpow (omega m) k - cpow (omega m) j) 0 m = 0 := by
      have aux : ∀ L : Nat, k < L → cprod (fun j => cpow (omega m) k - cpow (omega m) j) 0 L = 0 := fun L hL => by
        induction L with
        | zero => omega
        | succ L ihL =>
          unfold cprod
          by_cases hEq : k = L
          · subst hEq; rw [Nat.zero_add, C.sub_eq_add_neg, C.add_neg_cancel, C.mul_zero]
          · rw [ihL (by omega), C.zero_mul]
      exact aux m hk
    rw [hpow1, hprod0, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_neg_cancel, c_neg_zero, C.add_zero]
  have hzero := polyEval_eq_zero_of_roots m diff.dropLast rs (by rw [List.length_dropLast, hdiff_len]; omega) hrs_len hrs_nd hroots Z
  rw [hdrop diff hdiff_ne hdiff_last Z, hdiff_eval Z] at hzero
  let A := cpow Z m - 1
  let B := cprod (fun k => Z - cpow (omega m) k) 0 m
  show A = B
  calc A = (A - B) + B := by rw [C.sub_eq_add_neg, C.add_assoc, c_neg_add_cancel, C.add_zero]
    _ = 0 + B := by rw [hzero]
    _ = B := C.zero_add _

/-- Homogeneous factorization: X^m - Y^m = prod_{k=0}^{m-1} (X - (omega m)^k * Y)! -/
theorem cpow_sub_cpow_eq_cprod {m : Nat} (hm : 1 ≤ m) (X Y : C) :
    cpow X m - cpow Y m = cprod (fun k => X - cpow (omega m) k * Y) 0 m := by
  by_cases hY : Y = 0
  · subst hY
    have h0m : cpow (0 : C) m = 0 := by
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1, cpow, C.mul_zero]
    rw [h0m, C.sub_eq_add_neg, c_neg_zero, C.add_zero]
    have haux : ∀ L : Nat, cprod (fun k => X - cpow (omega m) k * 0) 0 L = cpow X L := fun L => by
      induction L with
      | zero => rfl
      | succ L ihL =>
        unfold cprod; rw [ihL, C.mul_zero, C.sub_eq_add_neg, c_neg_zero, C.add_zero, cpow]
    exact (haux m).symm
  · have hZ := cpow_sub_one_eq_cprod hm (X * C.inv Y)
    have hYm : cpow (X * C.inv Y) m * cpow Y m = cpow X m := by
      have aux : ∀ p : Nat, cpow (X * C.inv Y) p * cpow Y p = cpow X p := fun p => by
        induction p with
        | zero => simp [cpow, C.one_mul]
        | succ p ihp =>
          rw [cpow, cpow, cpow]
          calc (cpow (X * C.inv Y) p * (X * C.inv Y)) * (cpow Y p * Y)
              = (cpow (X * C.inv Y) p * cpow Y p) * (X * (C.inv Y * Y)) := by
                rw [C.mul_assoc, ← C.mul_assoc (X * C.inv Y) (cpow Y p) Y, C.mul_comm (X * C.inv Y) (cpow Y p),
                    C.mul_assoc (cpow Y p) (X * C.inv Y) Y, C.mul_assoc X (C.inv Y) Y, ← C.mul_assoc]
            _ = cpow X p * X := by rw [ihp, C.mul_comm (C.inv Y) Y, C.mul_inv_cancel hY, C.mul_one]
      exact aux m
    have hprod_mul : cprod (fun k => X * C.inv Y - cpow (omega m) k) 0 m * cpow Y m =
        cprod (fun k => X - cpow (omega m) k * Y) 0 m := by
      have aux : ∀ L : Nat, cprod (fun k => X * C.inv Y - cpow (omega m) k) 0 L * cpow Y L =
          cprod (fun k => X - cpow (omega m) k * Y) 0 L := fun L => by
        induction L with
        | zero => simp [cprod, cpow, C.one_mul]
        | succ L ihL =>
          unfold cprod; rw [cpow]
          calc (cprod (fun k => X * C.inv Y - cpow (omega m) k) 0 L * (X * C.inv Y - cpow (omega m) (0 + L))) * (cpow Y L * Y)
              = (cprod (fun k => X * C.inv Y - cpow (omega m) k) 0 L * cpow Y L) * ((X * C.inv Y - cpow (omega m) (0 + L)) * Y) := by
                rw [C.mul_assoc, ← C.mul_assoc (X * C.inv Y - cpow (omega m) (0 + L)) (cpow Y L) Y,
                    C.mul_comm (X * C.inv Y - cpow (omega m) (0 + L)) (cpow Y L),
                    C.mul_assoc (cpow Y L), ← C.mul_assoc]
            _ = cprod (fun k => X - cpow (omega m) k * Y) 0 L * (X - cpow (omega m) (0 + L) * Y) := by
                rw [ihL]; congr 1
                rw [C.sub_eq_add_neg, C.add_mul, c_neg_mul, C.mul_assoc, C.mul_comm (C.inv Y) Y,
                    C.mul_inv_cancel hY, C.mul_one]; rfl
      exact aux m
    have hmul := congrArg (fun u => u * cpow Y m) hZ
    rw [C.sub_eq_add_neg, C.add_mul, c_neg_mul, C.one_mul, hYm, hprod_mul] at hmul
    exact hmul

/-- Key strip lemma: for any unit vector e (|e| = 1), R > 0, ρ > 0, and K >= 1,
    the strip {a in [-R, R]^2 : |Im(a * conj e)| <= ρ} can be covered by K rectangles
    in C of total area <= 8 * R * ρ + 16 * R^2 / K! -/
theorem cover_strip_2D (e : C) (he : cabs e = 1) {R_box ρ : R} (hR : 0 < R_box) (hρ : 0 < ρ)
    (K : Nat) (hK : 1 ≤ K) :
    ∃ rects : List Rect2D,
      (∀ a : C, -R_box ≤ a.re → a.re ≤ R_box → -R_box ≤ a.im → a.im ≤ R_box →
        rabs (a * conj e).im ≤ ρ → ∃ Q ∈ rects, Q.mem a) ∧
      listRSum (rects.map Rect2D.area) ≤ ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K := by
  -- Since e.re^2 + e.im^2 = 1, either |e.re| >= 1/2 or |e.im| >= 1/2!
  have hsq1 : e.re * e.re + e.im * e.im = 1 := by
    have h1 := cabs_sq e; rw [he, R.mul_one] at h1; exact h1.symm
  have hmax_half : R.inv (ofNat 2) ≤ rabs e.re ∨ R.inv (ofNat 2) ≤ rabs e.im := by
    apply Classical.byContradiction; intro hboth
    have h1 : rabs e.re < R.inv (ofNat 2) := not_le.mp (fun h => hboth (Or.inl h))
    have h2 : rabs e.im < R.inv (ofNat 2) := not_le.mp (fun h => hboth (Or.inr h))
    have hsq_lt : ∀ x : R, rabs x < R.inv (ofNat 2) → x * x < R.inv (ofNat 4) := fun x hx => by
      have h1' : x * x = rabs x * rabs x := by
        by_cases h : x < 0
        · rw [rabs_of_neg h, R.neg_mul, R.mul_neg, R.neg_neg]
        · rw [rabs_of_nonneg (not_lt.mp h)]
      rw [h1']
      have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
      have hmul1 := mul_le_mul_of_nonneg_left (le_of_lt hx) (rabs_nonneg x)
      have hmul2 := mul_lt_mul_of_pos_left hx (inv_pos h2_pos)
      rw [R.mul_comm (R.inv (ofNat 2)) (rabs x)] at hmul2
      have h4 : R.inv (ofNat 2) * R.inv (ofNat 2) = R.inv (ofNat 4) := by
        have h4eq : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        rw [h4eq, inv_mul_eq (ne_zero_of_pos h2_pos) (ne_zero_of_pos h2_pos)]
      rw [h4] at hmul2
      exact lt_of_le_of_lt hmul1 hmul2
    have hsum := R.add_lt_add (hsq_lt e.re h1) (hsq_lt e.im h2)
    rw [hsq1] at hsum
    have h24 : R.inv (ofNat 4) + R.inv (ofNat 4) < 1 := by
      have h1' : R.inv (ofNat 4) + R.inv (ofNat 4) = ofNat 2 * R.inv (ofNat 4) := by
        rw [ofNat_two_eq, R.add_mul, R.one_mul]
      rw [h1']
      have h2lt4 : ofNat 2 < ofNat 4 := ofRat_lt_iff.mpr (by exact_mod_cast (by decide : 2 < 4))
      have h4pos : (0 : R) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
      have := mul_lt_mul_of_pos_left h2lt4 (inv_pos h4pos)
      rwa [R.mul_comm (R.inv (ofNat 4)) (ofNat 2), R.mul_comm (R.inv (ofNat 4)) (ofNat 4),
           R.mul_inv_cancel (ne_zero_of_pos h4pos)] at this
    exact lt_irrefl 1 (lt_trans hsum h24)
  -- Helper: given a slope s with |s| <= 2, cover { (u, v) in [-R, R]^2 : |v - s * u| <= 2 * ρ } by K rectangles!
  have hcover_graph : ∀ (s : R), rabs s ≤ ofNat 2 →
      ∃ rects : List (R × R × R × R),
        (∀ u v : R, -R_box ≤ u → u ≤ R_box → rabs (v - s * u) ≤ ofNat 2 * ρ →
          ∃ q ∈ rects, q.1 ≤ u ∧ u ≤ q.2.1 ∧ q.2.2.1 ≤ v ∧ v ≤ q.2.2.2) ∧
        listRSum (rects.map (fun q => (q.2.1 - q.1) * (q.2.2.2 - q.2.2.1))) ≤
          ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K := by
    intro s hs
    let h := ofNat 2 * R_box / ofNat K
    have hK_pos : (0 : R) < ofNat K := ofNat_pos (by omega)
    have hh_pos : 0 < h := div_pos (mul_pos (ofNat_pos (by decide : 0 < 2)) hR) hK_pos
    let mkRect : Nat → (R × R × R × R) := fun j =>
      let u1 := -R_box + ofNat j * h
      let u2 := -R_box + ofNat (j + 1) * h
      let v0 := s * u1
      let halfH := ofNat 2 * ρ + ofNat 2 * h
      (u1, u2, v0 - halfH, v0 + halfH)
    refine ⟨(List.range K).map mkRect, ?_, ?_⟩
    · intro u v hu1 hu2 hv
      -- Find j < K such that -R + j*h <= u <= -R + (j+1)*h!
      have hfind : ∃ j : Nat, j < K ∧ -R_box + ofNat j * h ≤ u ∧ u ≤ -R_box + ofNat (j + 1) * h := by
        -- Prove by induction on L <= K that if -R <= u <= -R + L * h, there is j < L!
        have aux : ∀ L : Nat, 1 ≤ L → -R_box ≤ u → u ≤ -R_box + ofNat L * h →
            ∃ j : Nat, j < L ∧ -R_box + ofNat j * h ≤ u ∧ u ≤ -R_box + ofNat (j + 1) * h := by
          intro L hL; induction L with
          | zero => omega
          | succ L ih =>
            intro hlo hhi
            cases L with
            | zero =>
              refine ⟨0, by omega, ?_, hhi⟩
              show -R_box + 0 * h ≤ u; rw [R.zero_mul, R.add_zero]; exact hlo
            | succ L' =>
              by_cases hle : u ≤ -R_box + ofNat (L' + 1) * h
              · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hlo hle
                exact ⟨j, by omega, h1, h2⟩
              · exact ⟨L' + 1, by omega, le_of_lt (not_le.mp hle), hhi⟩
        have hKh : -R_box + ofNat K * h = R_box := by
          show -R_box + ofNat K * (ofNat 2 * R_box * R.inv (ofNat K)) = R_box
          rw [R.mul_comm (ofNat 2 * R_box), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hK_pos), R.one_mul,
              ofNat_two_eq, R.add_mul, R.one_mul, ← R.add_assoc, R.neg_add_cancel, R.zero_add]
        exact aux K hK hu1 (hKh.symm ▸ hu2)
      obtain ⟨j, hj, hju1, hju2⟩ := hfind
      refine ⟨mkRect j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, hju1, hju2, ?_, ?_⟩
      · -- Show s * u1 - (2*ρ + 2*h) <= v and v <= s * u1 + (2*ρ + 2*h)!
        have hdiff_u : rabs (u - (-R_box + ofNat j * h)) ≤ h := by
          rw [rabs_of_nonneg (by
            have := R.add_le_add hju1 (R.le_refl (-(-R_box + ofNat j * h))); rwa [R.add_neg_cancel] at this)]
          have h1 := R.add_le_add hju2 (R.le_refl (-(-R_box + ofNat j * h)))
          have hR_eq : -R_box + ofNat (j + 1) * h + -(-R_box + ofNat j * h) = h := by
            rw [ofNat_succ, R.add_mul, R.one_mul, ← R.add_assoc (-R_box),
                R.add_comm (-R_box + ofNat j * h) h, R.add_assoc h, R.add_neg_cancel, R.add_zero]
          rwa [hR_eq] at h1
        have hsu_diff : rabs (v - s * (-R_box + ofNat j * h)) ≤ ofNat 2 * ρ + ofNat 2 * h := by
          have hsplit : ∀ x1 : R, v - s * x1 = (v - s * u) + s * (u - x1) := fun x1 => by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_neg,
                R.add_assoc v (-(s * u)), ← R.add_assoc (-(s * u)) (s * u), R.neg_add_cancel, R.zero_add]
          rw [hsplit (-R_box + ofNat j * h)]
          have htri := rabs_add_le (v - s * u) (s * (u - (-R_box + ofNat j * h)))
          rw [rabs_mul] at htri
          have hs_bd := le_trans (mul_le_mul_of_nonneg_right hs (rabs_nonneg _))
            (mul_le_mul_of_nonneg_left hdiff_u (le_of_lt (ofNat_pos (by decide : 0 < 2))))
          exact le_trans htri (R.add_le_add hv hs_bd)
        have hlo := (rabs_le_iff.mp hsu_diff).1
        have h1 := add_le_add_left hlo (s * (-R_box + ofNat j * h))
        have hR' : s * (-R_box + ofNat j * h) + (v - s * (-R_box + ofNat j * h)) = v := by
          rw [R.sub_eq_add_neg, R.add_comm v, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hR'] at h1
      · have hdiff_u : rabs (u - (-R_box + ofNat j * h)) ≤ h := by
          rw [rabs_of_nonneg (by
            have := R.add_le_add hju1 (R.le_refl (-(-R_box + ofNat j * h))); rwa [R.add_neg_cancel] at this)]
          have h1 := R.add_le_add hju2 (R.le_refl (-(-R_box + ofNat j * h)))
          have hR_eq : -R_box + ofNat (j + 1) * h + -(-R_box + ofNat j * h) = h := by
            rw [ofNat_succ, R.add_mul, R.one_mul, ← R.add_assoc (-R_box),
                R.add_comm (-R_box + ofNat j * h) h, R.add_assoc h, R.add_neg_cancel, R.add_zero]
          rwa [hR_eq] at h1
        have hsu_diff : rabs (v - s * (-R_box + ofNat j * h)) ≤ ofNat 2 * ρ + ofNat 2 * h := by
          have hsplit : ∀ x1 : R, v - s * x1 = (v - s * u) + s * (u - x1) := fun x1 => by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_neg,
                R.add_assoc v (-(s * u)), ← R.add_assoc (-(s * u)) (s * u), R.neg_add_cancel, R.zero_add]
          rw [hsplit (-R_box + ofNat j * h)]
          have htri := rabs_add_le (v - s * u) (s * (u - (-R_box + ofNat j * h)))
          rw [rabs_mul] at htri
          have hs_bd := le_trans (mul_le_mul_of_nonneg_right hs (rabs_nonneg _))
            (mul_le_mul_of_nonneg_left hdiff_u (le_of_lt (ofNat_pos (by decide : 0 < 2))))
          exact le_trans htri (R.add_le_add hv hs_bd)
        have hhi := (rabs_le_iff.mp hsu_diff).2
        have h1 := add_le_add_left hhi (s * (-R_box + ofNat j * h))
        have hL' : s * (-R_box + ofNat j * h) + (v - s * (-R_box + ofNat j * h)) = v := by
          rw [R.sub_eq_add_neg, R.add_comm v, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hL'] at h1
    · -- Total area: K * h * (2 * (2*ρ + 2*h)) = (2*R) * (4*ρ + 4*h) = 8*R*ρ + 16*R^2/K!
      have harea_each : ∀ j : Nat, ((mkRect j).2.1 - (mkRect j).1) * ((mkRect j).2.2.2 - (mkRect j).2.2.1) =
          h * (ofNat 4 * ρ + ofNat 4 * h) := fun j => by
        show ((-R_box + ofNat (j + 1) * h) - (-R_box + ofNat j * h)) *
             ((s * (-R_box + ofNat j * h) + (ofNat 2 * ρ + ofNat 2 * h)) -
              (s * (-R_box + ofNat j * h) - (ofNat 2 * ρ + ofNat 2 * h))) = _
        have hdx : (-R_box + ofNat (j + 1) * h) - (-R_box + ofNat j * h) = h := by
          rw [ofNat_succ, R.add_mul, R.one_mul, R.sub_eq_add_neg, ← R.add_assoc (-R_box),
              R.add_comm (-R_box + ofNat j * h) h, R.add_assoc h, R.add_neg_cancel, R.add_zero]
        have hdy : (s * (-R_box + ofNat j * h) + (ofNat 2 * ρ + ofNat 2 * h)) -
            (s * (-R_box + ofNat j * h) - (ofNat 2 * ρ + ofNat 2 * h)) = ofNat 4 * ρ + ofNat 4 * h := by
          let v0 := s * (-R_box + ofNat j * h)
          let hh := ofNat 2 * ρ + ofNat 2 * h
          show (v0 + hh) - (v0 - hh) = ofNat 4 * ρ + ofNat 4 * h
          have h1 : (v0 + hh) - (v0 - hh) = hh + hh := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
                R.add_assoc v0 hh, R.add_comm (-v0) hh, ← R.add_assoc hh hh (-v0),
                R.add_comm (hh + hh) (-v0), ← R.add_assoc v0 (-v0), R.add_neg_cancel, R.zero_add]
          rw [h1]
          have h42 : ofNat 4 = ofNat 2 + ofNat 2 := by rw [← ofNat_add]
          rw [h42, R.add_mul, R.add_mul]
          show (ofNat 2 * ρ + ofNat 2 * h) + (ofNat 2 * ρ + ofNat 2 * h) =
            (ofNat 2 * ρ + ofNat 2 * ρ) + (ofNat 2 * h + ofNat 2 * h)
          rw [R.add_assoc (ofNat 2 * ρ), ← R.add_assoc (ofNat 2 * h) (ofNat 2 * ρ),
              R.add_comm (ofNat 2 * h) (ofNat 2 * ρ), R.add_assoc (ofNat 2 * ρ) (ofNat 2 * h),
              ← R.add_assoc (ofNat 2 * ρ)]
        rw [hdx, hdy]
      have hsum_const : ∀ l : List Nat,
          listRSum ((l.map mkRect).map (fun q => (q.2.1 - q.1) * (q.2.2.2 - q.2.2.1))) =
          ofNat l.length * (h * (ofNat 4 * ρ + ofNat 4 * h)) := fun l => by
        induction l with
        | nil => simp [listRSum]; show (0 : R) = 0 * _; rw [R.zero_mul]
        | cons j js ih =>
          simp only [List.map_cons, listRSum, List.length_cons, harea_each j, ih, ofNat_succ, R.add_mul, R.one_mul, R.add_comm]
      rw [hsum_const, List.length_range]
      have hKh : ofNat K * h = ofNat 2 * R_box := by
        show ofNat K * (ofNat 2 * R_box * R.inv (ofNat K)) = ofNat 2 * R_box
        rw [R.mul_comm (ofNat 2 * R_box), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hK_pos), R.one_mul]
      rw [← R.mul_assoc, hKh, R.mul_add]
      have ht1 : ofNat 2 * R_box * (ofNat 4 * ρ) = ofNat 8 * R_box * ρ := by
        have h8 : ofNat 8 = ofNat 2 * ofNat 4 := by rw [← ofNat_mul]
        rw [h8, ← R.mul_assoc, R.mul_assoc (ofNat 2) R_box (ofNat 4), R.mul_comm R_box (ofNat 4), ← R.mul_assoc]
      have ht2 : ofNat 2 * R_box * (ofNat 4 * h) = ofNat 16 * (R_box * R_box) / ofNat K := by
        have h16 : ofNat 16 = ofNat 2 * ofNat 4 * ofNat 2 := by rw [← ofNat_mul, ← ofNat_mul]
        change ofNat 2 * R_box * (ofNat 4 * (ofNat 2 * R_box * R.inv (ofNat K))) = ofNat 16 * (R_box * R_box) * R.inv (ofNat K)
        rw [h16]
        let a := ofNat 2; let b := ofNat 4; let ik := R.inv (ofNat K)
        calc a * R_box * (b * (a * R_box * ik))
            = (a * R_box) * ((b * a) * (R_box * ik)) := by congr 1; rw [← R.mul_assoc b (a * R_box) ik, ← R.mul_assoc b a R_box, R.mul_assoc (b * a) R_box ik]
          _ = ((a * (b * a)) * (R_box * R_box)) * ik := by
              rw [← R.mul_assoc (a * R_box) (b * a) (R_box * ik), ← R.mul_assoc (a * R_box * (b * a)) R_box ik]
              congr 1; rw [R.mul_assoc a R_box (b * a), R.mul_comm R_box (b * a),
                ← R.mul_assoc a (b * a) R_box, R.mul_assoc (a * (b * a)) R_box R_box]
          _ = a * b * a * (R_box * R_box) * ik := by rw [← R.mul_assoc a b a]
      rw [ht1, ht2]; exact R.le_refl _
  -- Now split on |e.re| >= 1/2 vs |e.im| >= 1/2!
  rcases hmax_half with hre_ge | him_ge
  · -- |e.re| >= 1/2: Im(a * conj e) = e.re * a.im - e.im * a.re = e.re * (a.im - (e.im / e.re) * a.re)
    have hre_pos : 0 < rabs e.re := lt_of_lt_of_le (inv_pos (ofNat_pos (by decide : 0 < 2))) hre_ge
    have hre_ne : e.re ≠ 0 := fun hc => lt_irrefl 0 (by rw [hc, rabs_of_nonneg (R.le_refl 0)] at hre_pos; exact hre_pos)
    have hinv_le2 : R.inv (rabs e.re) ≤ ofNat 2 := by
      have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
      have hmul := mul_le_mul_of_nonneg_right hre_ge (mul_nonneg (le_of_lt h2_pos) (le_of_lt (inv_pos hre_pos)))
      have p1 : R.inv (ofNat 2) * (ofNat 2 * R.inv (rabs e.re)) = R.inv (rabs e.re) := by
        rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h2_pos), R.one_mul]
      have p2 : rabs e.re * (ofNat 2 * R.inv (rabs e.re)) = ofNat 2 := by
        rw [R.mul_comm (ofNat 2), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hre_pos), R.one_mul]
      rwa [p1, p2] at hmul
    have hs_le2 : rabs (e.im * R.inv e.re) ≤ ofNat 2 := by
      rw [rabs_mul]
      have him_le1 : rabs e.im ≤ 1 := by
        have := rabs_im_le_cabs e; rwa [he] at this
      have hinv_rabs : rabs (R.inv e.re) = R.inv (rabs e.re) := by
        have h1 : rabs e.re * rabs (R.inv e.re) = 1 := by
          rw [← rabs_mul, R.mul_inv_cancel hre_ne, rabs_of_nonneg (le_of_lt zero_lt_one)]
        calc rabs (R.inv e.re) = (R.inv (rabs e.re) * rabs e.re) * rabs (R.inv e.re) := by
              rw [R.inv_mul_cancel (ne_zero_of_pos hre_pos), R.one_mul]
          _ = R.inv (rabs e.re) := by rw [R.mul_assoc, h1, R.mul_one]
      rw [hinv_rabs]
      have h1 := mul_le_mul_of_nonneg_right him_le1 (le_of_lt (inv_pos hre_pos))
      rw [R.one_mul] at h1; exact le_trans h1 hinv_le2
    obtain ⟨qs, hcov, harea⟩ := hcover_graph (e.im * R.inv e.re) hs_le2
    refine ⟨qs.map (fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩), ?_, ?_⟩
    · intro a hax1 hax2 _ _ him_bd
      have hv : rabs (a.im - (e.im * R.inv e.re) * a.re) ≤ ofNat 2 * ρ := by
        have heq : a.im - (e.im * R.inv e.re) * a.re = (a * conj e).im * R.inv e.re := by
          show a.im - (e.im * R.inv e.re) * a.re = (a.re * (-e.im) + a.im * e.re) * R.inv e.re
          rw [R.add_mul, R.mul_assoc a.im e.re (R.inv e.re), R.mul_inv_cancel hre_ne, R.mul_one,
              R.mul_neg, R.neg_mul, R.add_comm, R.sub_eq_add_neg]
          congr 1; congr 1
          rw [R.mul_comm (e.im * R.inv e.re) a.re, ← R.mul_assoc]
        rw [heq, rabs_mul]
        have hinv_rabs : rabs (R.inv e.re) = R.inv (rabs e.re) := by
          have h1 : rabs e.re * rabs (R.inv e.re) = 1 := by
            rw [← rabs_mul, R.mul_inv_cancel hre_ne, rabs_of_nonneg (le_of_lt zero_lt_one)]
          calc rabs (R.inv e.re) = (R.inv (rabs e.re) * rabs e.re) * rabs (R.inv e.re) := by
                rw [R.inv_mul_cancel (ne_zero_of_pos hre_pos), R.one_mul]
            _ = R.inv (rabs e.re) := by rw [R.mul_assoc, h1, R.mul_one]
        rw [hinv_rabs]
        exact le_trans (mul_le_mul_of_nonneg_right him_bd (le_of_lt (inv_pos hre_pos)))
          (by rw [R.mul_comm ρ]; exact mul_le_mul_of_nonneg_right hinv_le2 (le_of_lt hρ))
      obtain ⟨q, hq, h1, h2, h3, h4⟩ := hcov a.re a.im hax1 hax2 hv
      exact ⟨⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩, List.mem_map.mpr ⟨q, hq, rfl⟩, h1, h2, h3, h4⟩
    · rw [List.map_map]; exact harea
  · -- |e.im| >= 1/2: swap x and y! Im(a * conj e) = -e.im * (a.re - (e.re / e.im) * a.im)
    have him_pos : 0 < rabs e.im := lt_of_lt_of_le (inv_pos (ofNat_pos (by decide : 0 < 2))) him_ge
    have him_ne : e.im ≠ 0 := fun hc => lt_irrefl 0 (by rw [hc, rabs_of_nonneg (R.le_refl 0)] at him_pos; exact him_pos)
    have hinv_le2 : R.inv (rabs e.im) ≤ ofNat 2 := by
      have h2_pos : (0 : R) < ofNat 2 := ofNat_pos (by decide : 0 < 2)
      have hmul := mul_le_mul_of_nonneg_right him_ge (mul_nonneg (le_of_lt h2_pos) (le_of_lt (inv_pos him_pos)))
      have p1 : R.inv (ofNat 2) * (ofNat 2 * R.inv (rabs e.im)) = R.inv (rabs e.im) := by
        rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h2_pos), R.one_mul]
      have p2 : rabs e.im * (ofNat 2 * R.inv (rabs e.im)) = ofNat 2 := by
        rw [R.mul_comm (ofNat 2), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos him_pos), R.one_mul]
      rwa [p1, p2] at hmul
    have hs_le2 : rabs (e.re * R.inv e.im) ≤ ofNat 2 := by
      rw [rabs_mul]
      have hre_le1 : rabs e.re ≤ 1 := by
        have := rabs_re_le_cabs e; rwa [he] at this
      have hinv_rabs : rabs (R.inv e.im) = R.inv (rabs e.im) := by
        have h1 : rabs e.im * rabs (R.inv e.im) = 1 := by
          rw [← rabs_mul, R.mul_inv_cancel him_ne, rabs_of_nonneg (le_of_lt zero_lt_one)]
        calc rabs (R.inv e.im) = (R.inv (rabs e.im) * rabs e.im) * rabs (R.inv e.im) := by
              rw [R.inv_mul_cancel (ne_zero_of_pos him_pos), R.one_mul]
          _ = R.inv (rabs e.im) := by rw [R.mul_assoc, h1, R.mul_one]
      rw [hinv_rabs]
      have h1 := mul_le_mul_of_nonneg_right hre_le1 (le_of_lt (inv_pos him_pos))
      rw [R.one_mul] at h1; exact le_trans h1 hinv_le2
    obtain ⟨qs, hcov, harea⟩ := hcover_graph (e.re * R.inv e.im) hs_le2
    refine ⟨qs.map (fun q => ⟨q.2.2.1, q.2.2.2, q.1, q.2.1⟩), ?_, ?_⟩
    · intro a _ _ hay1 hay2 him_bd
      have hv : rabs (a.re - (e.re * R.inv e.im) * a.im) ≤ ofNat 2 * ρ := by
        have heq : a.re - (e.re * R.inv e.im) * a.im = -((a * conj e).im * R.inv e.im) := by
          show a.re - (e.re * R.inv e.im) * a.im = -((a.re * (-e.im) + a.im * e.re) * R.inv e.im)
          rw [R.add_mul, R.mul_neg, R.neg_mul, R.mul_assoc a.re e.im (R.inv e.im),
              R.mul_inv_cancel him_ne, R.mul_one, R.neg_add, R.neg_neg, R.sub_eq_add_neg]
          congr 1; congr 1
          rw [R.mul_comm (e.re * R.inv e.im) a.im, ← R.mul_assoc]
        rw [heq, rabs_neg, rabs_mul]
        have hinv_rabs : rabs (R.inv e.im) = R.inv (rabs e.im) := by
          have h1 : rabs e.im * rabs (R.inv e.im) = 1 := by
            rw [← rabs_mul, R.mul_inv_cancel him_ne, rabs_of_nonneg (le_of_lt zero_lt_one)]
          calc rabs (R.inv e.im) = (R.inv (rabs e.im) * rabs e.im) * rabs (R.inv e.im) := by
                rw [R.inv_mul_cancel (ne_zero_of_pos him_pos), R.one_mul]
            _ = R.inv (rabs e.im) := by rw [R.mul_assoc, h1, R.mul_one]
        rw [hinv_rabs]
        exact le_trans (mul_le_mul_of_nonneg_right him_bd (le_of_lt (inv_pos him_pos)))
          (by rw [R.mul_comm ρ]; exact mul_le_mul_of_nonneg_right hinv_le2 (le_of_lt hρ))
      obtain ⟨q, hq, h1, h2, h3, h4⟩ := hcov a.im a.re hay1 hay2 hv
      exact ⟨⟨q.2.2.1, q.2.2.2, q.1, q.2.1⟩, List.mem_map.mpr ⟨q, hq, rfl⟩, h3, h4, h1, h2⟩
    · rw [List.map_map]
      have hcomm : (qs.map (Rect2D.area ∘ fun q => ⟨q.2.2.1, q.2.2.2, q.1, q.2.1⟩)) =
          qs.map (fun q => (q.2.1 - q.1) * (q.2.2.2 - q.2.2.1)) := by
        apply List.map_congr_left; intro q _; simp [Function.comp, Rect2D.area, R.mul_comm]
      rw [hcomm]; exact harea


/-! ## Section 8b: Proof of complement_measure_zero (C^m \ W has 2m-dimensional outer measure zero) -/

theorem omega_two_mul_sq {m : Nat} (hm : 1 ≤ m) :
    cpow (omega (2 * m)) 2 = omega m := by
  unfold omega
  rw [cexpI_cpow]
  congr 1
  have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
  have hmne : ofNat m ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by omega))
  change ofNat 2 * (ofNat 4 * piHalf * R.inv (ofNat (2 * m))) = ofNat 4 * piHalf * R.inv (ofNat m)
  rw [ofNat_mul, inv_mul_eq h2ne hmne, R.mul_comm (ofNat 4 * piHalf), ← R.mul_assoc,
      R.mul_comm (R.inv (ofNat m)) (R.inv (ofNat 2)), ← R.mul_assoc (ofNat 2) (R.inv (ofNat 2)),
      R.mul_inv_cancel h2ne, R.one_mul, R.mul_comm]

theorem cabs_cprod (f : Nat → C) (a len : Nat) :
    cabs (cprod f a len) = rprod (fun j => cabs (f j)) a len := by
  induction len with
  | zero => exact cabs_one
  | succ len ih => unfold cprod rprod; rw [cabs_mul, ih]

theorem cabs_sub_conj (z : C) : cabs (z - conj z) = ofNat 2 * rabs z.im := by
  have h1 : z - conj z = I * ofR (ofNat 2 * z.im) := by
    apply C.ext
    · show z.re - z.re = 0 * (ofNat 2 * z.im) - 1 * 0
      rw [R.sub_self, R.zero_mul, R.mul_zero, R.sub_self]
    · show z.im - (-z.im) = 0 * 0 + 1 * (ofNat 2 * z.im)
      rw [R.sub_eq_add_neg, R.neg_neg, R.mul_zero, R.one_mul, R.zero_add, ofNat_two_eq, R.add_mul, R.one_mul]
  rw [h1, cabs_mul, cabs_I, R.one_mul, cabs_ofR, rabs_mul, rabs_of_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2)))]

/-- Algebraic root-strip lemma: if |Im((a * conj v0)^m)| <= ρ^m with |v0| = 1,
    then ∃ k < m such that |Im(a * conj(v0 * omega(2m)^k))| <= ρ! -/
theorem im_cpow_factor_le {m : Nat} (hm : 1 ≤ m) (a v0 : C) (hv0 : cabs v0 = 1) {ρ : R} (hρ : 0 < ρ)
    (hbd : rabs (cpow (a * conj v0) m).im ≤ rpow ρ m) :
    ∃ k : Nat, k < m ∧ rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im ≤ ρ := by
  let w := a * conj v0
  have hconj_pow : ∀ (x : C) (p : Nat), conj (cpow x p) = cpow (conj x) p := fun x p => by
    induction p with
    | zero => apply C.ext; rfl; exact R.neg_zero
    | succ p ihp =>
      rw [cpow, cpow, ← ihp]
      apply C.ext
      · show (cpow x p).re * x.re - (cpow x p).im * x.im = (cpow x p).re * x.re - (-(cpow x p).im) * (-x.im)
        rw [R.neg_mul, R.mul_neg, R.neg_neg]
      · show -((cpow x p).re * x.im + (cpow x p).im * x.re) = (cpow x p).re * (-x.im) + (-(cpow x p).im) * x.re
        rw [R.neg_add, R.mul_neg, R.neg_mul]
  have hprod_eq : ofNat 2 * rabs (cpow w m).im =
      rprod (fun k => ofNat 2 * rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im) 0 m := by
    rw [← cabs_sub_conj (cpow w m), hconj_pow, cpow_sub_cpow_eq_cprod hm w (conj w), cabs_cprod]
    have hcong : ∀ (f g : Nat → R) (L : Nat), (∀ k, k < L → f k = g k) → rprod f 0 L = rprod g 0 L := by
      intro f g L hfg; induction L with
      | zero => rfl
      | succ L ihL => unfold rprod; rw [ihL (fun k hk => hfg k (by omega)), Nat.zero_add, hfg L (by omega)]
    apply hcong; intro k _
    -- Show |w - (omega m)^k * conj w| = 2 * |Im(a * conj(v0 * (omega (2m))^k))|!
    let u := cpow (omega (2 * m)) k
    have hu_abs : cabs u = 1 := by
      rw [cabs_cpow, cabs_omega]
      have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
        induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
      exact h1p k
    have hu_sq : u * u = cpow (omega m) k := by
      rw [← omega_two_mul_sq hm]
      have aux : ∀ (x : C) (p : Nat), cpow x p * cpow x p = cpow (cpow x 2) p := fun x p => by
        induction p with
        | zero => simp [cpow, C.one_mul]
        | succ p ihp =>
          rw [cpow, cpow, ← ihp]
          have h2 : cpow x 2 = x * x := by rw [cpow, cpow, cpow, C.one_mul]
          rw [h2, C.mul_assoc, ← C.mul_assoc x (cpow x p) x, C.mul_comm x (cpow x p),
              C.mul_assoc (cpow x p) x x, ← C.mul_assoc]
      exact aux (omega (2 * m)) k
    have hu_conj : u * conj u = 1 := by
      apply C.ext
      · show u.re * u.re - u.im * (-u.im) = 1
        rw [R.mul_neg, R.sub_eq_add_neg, R.neg_neg]
        show normSq u = 1; rw [← cabs_sq, hu_abs, R.mul_one]
      · show u.re * (-u.im) + u.im * u.re = 0
        rw [R.mul_neg, R.mul_comm u.im u.re, R.add_comm, R.add_neg_cancel]
    have hmul_u : (w - cpow (omega m) k * conj w) * conj u = w * conj u - conj (w * conj u) := by
      rw [← hu_sq, C.sub_eq_add_neg, C.add_mul, c_neg_mul]
      have hconj_mul : ∀ x y : C, conj (x * y) = conj x * conj y := fun x y => by
        apply C.ext
        · show x.re * y.re - x.im * y.im = x.re * y.re - (-x.im) * (-y.im); rw [R.neg_mul, R.mul_neg, R.neg_neg]
        · show -(x.re * y.im + x.im * y.re) = x.re * (-y.im) + (-x.im) * y.re; rw [R.neg_add, R.mul_neg, R.neg_mul]
      have hconj_conj : ∀ x : C, conj (conj x) = x := fun x => by apply C.ext; rfl; exact R.neg_neg _
      rw [hconj_mul w (conj u), hconj_conj u, C.sub_eq_add_neg]
      congr 1; congr 1
      calc u * u * conj w * conj u
          = u * ((u * conj u) * conj w) := by
            rw [C.mul_assoc (u * u), C.mul_comm (conj w) (conj u), ← C.mul_assoc (u * u),
                C.mul_assoc u u (conj u), C.mul_assoc u (u * conj u)]
        _ = conj w * u := by rw [hu_conj, C.one_mul, C.mul_comm]
    have hconj_mul : ∀ x y : C, conj (x * y) = conj x * conj y := fun x y => by
      apply C.ext
      · show x.re * y.re - x.im * y.im = x.re * y.re - (-x.im) * (-y.im); rw [R.neg_mul, R.mul_neg, R.neg_neg]
      · show -(x.re * y.im + x.im * y.re) = x.re * (-y.im) + (-x.im) * y.re; rw [R.neg_add, R.mul_neg, R.neg_mul]
    have hw_eq : w * conj u = a * conj (v0 * u) := by
      show (a * conj v0) * conj u = _; rw [C.mul_assoc, hconj_mul]
    calc cabs (w - cpow (omega m) k * conj w)
        = cabs (w - cpow (omega m) k * conj w) * cabs (conj u) := by rw [cabs_conj, hu_abs, R.mul_one]
      _ = cabs ((w - cpow (omega m) k * conj w) * conj u) := (cabs_mul _ _).symm
      _ = cabs (w * conj u - conj (w * conj u)) := by rw [hmul_u]
      _ = ofNat 2 * rabs (w * conj u).im := cabs_sub_conj _
      _ = ofNat 2 * rabs (a * conj (v0 * u)).im := by rw [hw_eq]
  -- Now by contradiction: if every factor > 2 * ρ, then product > (2 * ρ)^m >= 2 * ρ^m!
  apply Classical.byContradiction; intro hnone
  have hall_gt : ∀ k : Nat, k < m → ofNat 2 * ρ < ofNat 2 * rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im := by
    intro k hk
    have hgt : ρ < rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im := not_le.mp (fun h => hnone ⟨k, hk, h⟩)
    exact mul_lt_mul_of_pos_left hgt (ofNat_pos (by decide : 0 < 2))
  have hprod_gt : rpow (ofNat 2 * ρ) m <
      rprod (fun k => ofNat 2 * rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im) 0 m := by
    have aux : ∀ L : Nat, 1 ≤ L → L ≤ m →
        rpow (ofNat 2 * ρ) L < rprod (fun k => ofNat 2 * rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im) 0 L := by
      intro L hL hLm
      cases L with
      | zero => omega
      | succ L =>
        induction L with
        | zero =>
          show rpow (ofNat 2 * ρ) 1 < 1 * (ofNat 2 * rabs (a * conj (v0 * cpow (omega (2 * m)) (0 + 0))).im)
          rw [Nat.add_zero, R.one_mul, rpow_succ, rpow_zero, R.one_mul]
          exact hall_gt 0 (by omega)
        | succ L ih =>
          unfold rprod; rw [rpow_succ, Nat.zero_add]
          have h1 := ih (by omega) (by omega)
          have h2 := hall_gt (L + 1) (by omega)
          have h2ρ_pos : 0 < ofNat 2 * ρ := mul_pos (ofNat_pos (by decide : 0 < 2)) hρ
          have hmul1 := mul_lt_mul_of_pos_left h1 h2ρ_pos
          rw [R.mul_comm (ofNat 2 * ρ) (rpow (ofNat 2 * ρ) (L + 1)), R.mul_comm (ofNat 2 * ρ)] at hmul1
          have hmul2 := mul_lt_mul_of_pos_left h2 (lt_trans (rpow_pos h2ρ_pos (L + 1)) h1)
          exact lt_trans hmul1 hmul2
    exact aux m hm (Nat.le_refl m)
  rw [← hprod_eq] at hprod_gt
  have h2m_ge2 : ofNat 2 * rpow ρ m ≤ rpow (ofNat 2 * ρ) m := by
    rw [rpow_mul_base]
    have h2ge : ofNat 2 ≤ rpow (ofNat 2) m := by
      cases m with
      | zero => omega
      | succ m' =>
        have h2ge1 : (1 : R) ≤ ofNat 2 := ofRat_le_iff.mpr (by exact_mod_cast (by decide : 1 ≤ 2))
        have aux : ∀ p : Nat, ofNat 2 ≤ rpow (ofNat 2) (p + 1) := fun p => by
          induction p with
          | zero => rw [rpow_succ, rpow_zero, R.one_mul]; exact R.le_refl _
          | succ p ihp =>
            rw [rpow_succ]; have := mul_le_mul_of_nonneg_left h2ge1 (rpow_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))) (p + 1))
            rw [R.mul_one] at this; exact le_trans ihp this
        exact aux m'
    exact mul_le_mul_of_nonneg_right h2ge (rpow_nonneg (le_of_lt hρ) m)
  have hle2 := mul_le_mul_of_nonneg_left hbd (le_of_lt (ofNat_pos (by decide : 0 < 2)))
  exact lt_irrefl _ (lt_of_le_of_lt hle2 (lt_of_le_of_lt h2m_ge2 hprod_gt))

theorem listRSum_le_mul_len {α : Type} (l : List α) (f : α → R) (B : R) (h : ∀ x ∈ l, f x ≤ B) :
    listRSum (l.map f) ≤ ofNat l.length * B := by
  induction l with
  | nil => simp [listRSum]; show (0 : R) ≤ 0 * B; rw [R.zero_mul]; exact R.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listRSum, List.length_cons, ofNat_succ, R.add_mul, R.one_mul]
    rw [R.add_comm (ofNat as.length * B) B]
    exact R.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- **MAIN STRUCTURAL THEOREM (Measure Zero of C^m \ W)**:
    For every m >= 3, every bounding cube [-R_box, R_box]^{2m} (R_box > 0), and every ε > 0,
    there exists a finite list of 2m-dimensional axis-aligned boxes in C^m that covers
    { z in [-R_box, R_box]^{2m} : ¬ exceptionalSet m z } with total 2m-dimensional volume < ε! -/
theorem complement_measure_zero {m : Nat} (hm : 3 ≤ m) {R_box ε : R} (hR : 0 < R_box) (hε : 0 < ε) :
    ∃ boxes : List BoxCm,
      (∀ z : Nat → C, (∀ i, i < m → -R_box ≤ (z i).re ∧ (z i).re ≤ R_box ∧ -R_box ≤ (z i).im ∧ (z i).im ≤ R_box) →
        ¬ exceptionalSet m z → ∃ B ∈ boxes, B.mem m z) ∧
      totalVol m boxes < ε := by
  -- Lift 4D boxes (Qa, Qb) for (z(m-2), z(m-1)) to 2m-dimensional boxes using [-R, R]^2 in all other coordinates!
  let Qfull : Rect2D := ⟨-R_box, R_box, -R_box, R_box⟩
  have hQfull_area : Qfull.area = ofNat 4 * (R_box * R_box) := by
    unfold Rect2D.area
    have h2R : R_box - (-R_box) = ofNat 2 * R_box := by
      rw [R.sub_eq_add_neg, R.neg_neg, ofNat_two_eq, R.add_mul, R.one_mul]
    rw [h2R]
    have h4 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
    rw [h4, R.mul_assoc (ofNat 2) R_box (ofNat 2 * R_box), ← R.mul_assoc R_box (ofNat 2) R_box,
        R.mul_comm R_box (ofNat 2), R.mul_assoc (ofNat 2) R_box R_box, ← R.mul_assoc]
  have hQfull_pos : 0 < Qfull.area := by
    rw [hQfull_area]; exact mul_pos (ofNat_pos (by decide : 0 < 4)) (mul_pos hR hR)
  let otherVol : R := rpow Qfull.area (m - 2)
  have hother_pos : 0 < otherVol := rpow_pos hQfull_pos (m - 2)
  let liftBox : Rect2D × Rect2D → BoxCm := fun p i =>
    if i = m - 2 then p.1 else if i = m - 1 then p.2 else Qfull
  have hlift_vol : ∀ p : Rect2D × Rect2D, (liftBox p).vol m = otherVol * (p.1.area * p.2.area) := by
    intro p; unfold BoxCm.vol
    have hm1 : m = (m - 1) + 1 := by omega
    have hm2 : m - 1 = (m - 2) + 1 := by omega
    have hsplit : ∀ f : Nat → R, rprod f 0 m = rprod f 0 (m - 2) * f (m - 2) * f (m - 1) := fun f => by
      have hstep : ∀ L : Nat, rprod f 0 (L + 1) = rprod f 0 L * f L := fun L => by
        change rprod f 0 L * f (0 + L) = rprod f 0 L * f L; rw [Nat.zero_add]
      calc rprod f 0 m = rprod f 0 ((m - 1) + 1) := by rw [← hm1]
        _ = rprod f 0 (m - 1) * f (m - 1) := hstep (m - 1)
        _ = rprod f 0 ((m - 2) + 1) * f (m - 1) := by rw [← hm2]
        _ = rprod f 0 (m - 2) * f (m - 2) * f (m - 1) := by rw [hstep (m - 2)]
    rw [hsplit]
    have hpref : rprod (fun i => (liftBox p i).area) 0 (m - 2) = otherVol := by
      have hcong : ∀ L : Nat, L ≤ m - 2 → rprod (fun i => (liftBox p i).area) 0 L = rprod (fun _ => Qfull.area) 0 L := by
        intro L hL; induction L with
        | zero => rfl
        | succ L ihL =>
          unfold rprod; rw [ihL (by omega), Nat.zero_add]
          have hne1 : L ≠ m - 2 := by omega
          have hne2 : L ≠ m - 1 := by omega
          simp [liftBox, hne1, hne2]
      rw [hcong (m - 2) (Nat.le_refl _), rprod_const]
    have hm2_eq : (liftBox p (m - 2)).area = p.1.area := by simp [liftBox]
    have hm1_eq : (liftBox p (m - 1)).area = p.2.area := by
      have hne : m - 1 ≠ m - 2 := by omega
      simp [liftBox, hne]
    rw [hpref, hm2_eq, hm1_eq, R.mul_assoc]
  -- Reduce to 4D cover of {(a, b) in [-R, R]^4 : Im(a^m * conj(b)^{m-1}) = 0} with 4D volume < η := ε / otherVol!
  let η : R := ε * R.inv otherVol
  have hη_pos : 0 < η := mul_pos hε (inv_pos hother_pos)
  -- Step 1: Choose δ > 0 with 16 * R^2 * δ^2 < η / 2 (to cover |b| <= δ in 4D)!
  -- Specifically, pick δ = rmin 1 (η / (ofNat 64 * R_box * R_box + 1))!
  let δ : R := rmin 1 (η * R.inv (ofNat 64 * (R_box * R_box) + 1))
  have h64_pos : 0 < ofNat 64 * (R_box * R_box) + 1 := lt_of_lt_of_le zero_lt_one (by
    have hnn := mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 64))) (mul_nonneg (le_of_lt hR) (le_of_lt hR))
    have := add_le_add_left hnn 1; rw [R.add_zero] at this; rwa [R.add_comm] at this)
  have hδ_pos : 0 < δ := lt_rmin zero_lt_one (mul_pos hη_pos (inv_pos h64_pos))
  have hδ_le1 : δ ≤ 1 := rmin_le_left _ _
  have hbox0_vol : Qfull.area * (⟨-δ, δ, -δ, δ⟩ : Rect2D).area < η / ofNat 2 := by
    have hδ_area : (⟨-δ, δ, -δ, δ⟩ : Rect2D).area = ofNat 4 * (δ * δ) := by
      unfold Rect2D.area
      have h2δ : δ - (-δ) = ofNat 2 * δ := by rw [R.sub_eq_add_neg, R.neg_neg, ofNat_two_eq, R.add_mul, R.one_mul]
      rw [h2δ]
      have h4 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      rw [h4, R.mul_assoc (ofNat 2) δ (ofNat 2 * δ), ← R.mul_assoc δ (ofNat 2) δ,
          R.mul_comm δ (ofNat 2), R.mul_assoc (ofNat 2) δ δ, ← R.mul_assoc]
    rw [hQfull_area, hδ_area]
    have hδ2_le : δ * δ ≤ δ := by have := mul_le_mul_of_nonneg_left hδ_le1 (le_of_lt hδ_pos); rwa [R.mul_one] at this
    have h16 : ofNat 4 * (R_box * R_box) * (ofNat 4 * (δ * δ)) ≤ ofNat 16 * (R_box * R_box) * δ := by
      have h16eq : ofNat 16 = ofNat 4 * ofNat 4 := by rw [← ofNat_mul]
      have heq : ofNat 4 * (R_box * R_box) * (ofNat 4 * (δ * δ)) = ofNat 16 * (R_box * R_box) * (δ * δ) := by
        rw [h16eq, ← R.mul_assoc (ofNat 4 * (R_box * R_box)), R.mul_assoc (ofNat 4) (R_box * R_box) (ofNat 4),
            R.mul_comm (R_box * R_box) (ofNat 4), ← R.mul_assoc (ofNat 4) (ofNat 4)]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hδ2_le (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 16))) (mul_nonneg (le_of_lt hR) (le_of_lt hR)))
    have h16_lt : ofNat 16 * (R_box * R_box) * δ < η / ofNat 2 := by
      have hδ_le := rmin_le_right 1 (η * R.inv (ofNat 64 * (R_box * R_box) + 1))
      have h1 := mul_le_mul_of_nonneg_left hδ_le (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 16))) (mul_nonneg (le_of_lt hR) (le_of_lt hR)))
      -- 16 * R^2 * 2 = 32 * R^2 < 64 * R^2 + 1!
      have hlt32 : ofNat 2 * (ofNat 16 * (R_box * R_box)) < ofNat 64 * (R_box * R_box) + 1 := by
        have h32 : ofNat 2 * ofNat 16 = ofNat 32 := by rw [← ofNat_mul]
        rw [← R.mul_assoc, h32]
        have h32_64 : ofNat 32 * (R_box * R_box) ≤ ofNat 64 * (R_box * R_box) :=
          mul_le_mul_of_nonneg_right (ofRat_le_iff.mpr (by exact_mod_cast (by decide : 32 ≤ 64))) (mul_nonneg (le_of_lt hR) (le_of_lt hR))
        have hplus1 : ofNat 64 * (R_box * R_box) < ofNat 64 * (R_box * R_box) + 1 := by
          have := add_lt_add_left zero_lt_one (ofNat 64 * (R_box * R_box)); rwa [R.add_zero] at this
        exact lt_of_le_of_lt h32_64 hplus1
      have h2 := mul_lt_mul_of_pos_left hlt32 (mul_pos hη_pos (inv_pos h64_pos))
      have hL_eq : η * R.inv (ofNat 64 * (R_box * R_box) + 1) * (ofNat 2 * (ofNat 16 * (R_box * R_box))) =
          ofNat 2 * (ofNat 16 * (R_box * R_box) * (η * R.inv (ofNat 64 * (R_box * R_box) + 1))) := by
        rw [R.mul_comm (η * R.inv (ofNat 64 * (R_box * R_box) + 1)), R.mul_assoc (ofNat 2)]
      have hR_eq : η * R.inv (ofNat 64 * (R_box * R_box) + 1) * (ofNat 64 * (R_box * R_box) + 1) = η := by
        rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos h64_pos), R.mul_one]
      rw [hL_eq, hR_eq] at h2
      have h3 := mul_lt_mul_of_pos_left h2 (inv_pos (ofNat_pos (by decide : 0 < 2)))
      rw [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))), R.one_mul, R.mul_comm (R.inv (ofNat 2)) η] at h3
      exact lt_of_le_of_lt h1 h3
    exact lt_of_le_of_lt h16 h16_lt
  -- Step 2: Choose K and N for the grid in b (N x N squares) and strips in a (K rectangles per strip)!
  -- We want: (4 * R^2) * m * (8 * R * ρ + 16 * R^2 / K) < η / 2!
  -- Split into: (4 * R^2) * m * (16 * R^2 / K) < η / 4  AND  (4 * R^2) * m * (8 * R * ρ) < η / 4!
  let C_K : R := ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 16 * (R_box * R_box)) * (ofNat 4 * R.inv η) + 1
  obtain ⟨K0, hK0⟩ := exists_nat_gt C_K
  let K : Nat := max 1 K0
  have hK1 : 1 ≤ K := Nat.le_max_left 1 K0
  have hK_pos : (0 : R) < ofNat K := ofNat_pos (by omega)
  have hK_term : ofNat 4 * (R_box * R_box) * (ofNat m * (ofNat 16 * (R_box * R_box) / ofNat K)) < η / ofNat 4 := by
    have hgt : ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 16 * (R_box * R_box)) * (ofNat 4 * R.inv η) < ofNat K := by
      have h1 : ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 16 * (R_box * R_box)) * (ofNat 4 * R.inv η) < C_K := by
        show _ < _ + 1; have := add_lt_add_left zero_lt_one (ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 16 * (R_box * R_box)) * (ofNat 4 * R.inv η))
        rwa [R.add_zero] at this
      exact lt_of_lt_of_le (lt_trans h1 hK0) (ofRat_le_iff.mpr (by exact_mod_cast Nat.le_max_right 1 K0))
    have hmul := mul_lt_mul_of_pos_left hgt (mul_pos (div_pos hη_pos (ofNat_pos (by decide : 0 < 4))) (inv_pos hK_pos))
    have h4η : (ofNat 4 * R.inv η) * (η / ofNat 4) = 1 := by
      change (ofNat 4 * R.inv η) * (η * R.inv (ofNat 4)) = 1
      rw [R.mul_assoc, ← R.mul_assoc (R.inv η) η, R.inv_mul_cancel (ne_zero_of_pos hη_pos), R.one_mul,
          R.mul_inv_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 4)))]
    have hL : η / ofNat 4 * R.inv (ofNat K) * (ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 16 * (R_box * R_box)) * (ofNat 4 * R.inv η)) =
        ofNat 4 * (R_box * R_box) * (ofNat m * (ofNat 16 * (R_box * R_box) / ofNat K)) := by
      let A := ofNat 4 * (R_box * R_box)
      let B := ofNat 16 * (R_box * R_box)
      show (η / ofNat 4 * R.inv (ofNat K)) * (A * ofNat m * B * (ofNat 4 * R.inv η)) = A * (ofNat m * (B * R.inv (ofNat K)))
      calc (η / ofNat 4 * R.inv (ofNat K)) * (A * ofNat m * B * (ofNat 4 * R.inv η))
          = ((ofNat 4 * R.inv η) * (η / ofNat 4)) * (A * (ofNat m * (B * R.inv (ofNat K)))) := by
            rw [R.mul_comm (η / ofNat 4) (R.inv (ofNat K)), R.mul_assoc (R.inv (ofNat K)),
                R.mul_comm (η / ofNat 4), R.mul_assoc (A * ofNat m * B) (ofNat 4 * R.inv η) (η / ofNat 4),
                R.mul_comm (A * ofNat m * B), ← R.mul_assoc (R.inv (ofNat K)), R.mul_comm (R.inv (ofNat K)),
                R.mul_assoc ((ofNat 4 * R.inv η) * (η / ofNat 4))]
            congr 1
            rw [R.mul_comm (R.inv (ofNat K)), R.mul_assoc A (ofNat m) B, R.mul_assoc A (ofNat m * B),
                R.mul_assoc (ofNat m) B (R.inv (ofNat K))]
        _ = A * (ofNat m * (B * R.inv (ofNat K))) := by rw [h4η, R.one_mul]
    have hR' : η / ofNat 4 * R.inv (ofNat K) * ofNat K = η / ofNat 4 := by
      rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hK_pos), R.mul_one]
    rwa [hL, hR'] at hmul
  -- Choose ρ > 0 so that (4 * R^2) * m * (8 * R * ρ) < η / 4!
  let denom_ρ : R := ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 8 * R_box) * ofNat 4 + 1
  have hdenρ_pos : 0 < denom_ρ := lt_of_lt_of_le zero_lt_one (by
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4)))
      (mul_nonneg (le_of_lt hR) (le_of_lt hR))) (le_of_lt (ofNat_pos (by omega : 0 < m))))
      (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 8))) (le_of_lt hR)))
      (le_of_lt (ofNat_pos (by decide : 0 < 4)))
    have := add_le_add_left hnn 1; rw [R.add_zero] at this; rwa [R.add_comm] at this)
  let ρ : R := η * R.inv denom_ρ
  have hρ_pos : 0 < ρ := mul_pos hη_pos (inv_pos hdenρ_pos)
  have hρ_term : ofNat 4 * (R_box * R_box) * (ofNat m * (ofNat 8 * R_box * ρ)) < η / ofNat 4 := by
    have hlt : ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 8 * R_box) * ofNat 4 < denom_ρ := by
      show _ < _ + 1; have := add_lt_add_left zero_lt_one (ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 8 * R_box) * ofNat 4)
      rwa [R.add_zero] at this
    have h1 := mul_lt_mul_of_pos_left hlt (mul_pos (div_pos hη_pos (ofNat_pos (by decide : 0 < 4))) (inv_pos hdenρ_pos))
    have hL : η / ofNat 4 * R.inv denom_ρ * (ofNat 4 * (R_box * R_box) * ofNat m * (ofNat 8 * R_box) * ofNat 4) =
        ofNat 4 * (R_box * R_box) * (ofNat m * (ofNat 8 * R_box * ρ)) := by
      let A := ofNat 4 * (R_box * R_box)
      let B := ofNat 8 * R_box
      have h44 : R.inv (ofNat 4) * ofNat 4 = 1 := R.inv_mul_cancel (ne_zero_of_pos (ofNat_pos (by decide : 0 < 4)))
      show (η * R.inv (ofNat 4) * R.inv denom_ρ) * (A * ofNat m * B * ofNat 4) = A * (ofNat m * (B * (η * R.inv denom_ρ)))
      calc (η * R.inv (ofNat 4) * R.inv denom_ρ) * (A * ofNat m * B * ofNat 4)
          = (R.inv (ofNat 4) * ofNat 4) * ((A * ofNat m * B) * (η * R.inv denom_ρ)) := by
            rw [R.mul_assoc η (R.inv (ofNat 4)) (R.inv denom_ρ), R.mul_comm (R.inv (ofNat 4)) (R.inv denom_ρ),
                ← R.mul_assoc η (R.inv denom_ρ) (R.inv (ofNat 4)),
                R.mul_assoc (η * R.inv denom_ρ) (R.inv (ofNat 4)),
                ← R.mul_assoc (R.inv (ofNat 4)) (A * ofNat m * B) (ofNat 4),
                R.mul_comm (R.inv (ofNat 4)) (A * ofNat m * B),
                R.mul_assoc (A * ofNat m * B) (R.inv (ofNat 4)) (ofNat 4),
                R.mul_comm (A * ofNat m * B) (R.inv (ofNat 4) * ofNat 4),
                ← R.mul_assoc (η * R.inv denom_ρ) (R.inv (ofNat 4) * ofNat 4),
                R.mul_comm (η * R.inv denom_ρ) (R.inv (ofNat 4) * ofNat 4),
                R.mul_assoc (R.inv (ofNat 4) * ofNat 4) (η * R.inv denom_ρ),
                R.mul_comm (η * R.inv denom_ρ) (A * ofNat m * B)]
        _ = A * (ofNat m * (B * (η * R.inv denom_ρ))) := by
            rw [h44, R.one_mul, R.mul_assoc A (ofNat m) B, R.mul_assoc A (ofNat m * B), R.mul_assoc (ofNat m) B]
    have hR' : η / ofNat 4 * R.inv denom_ρ * denom_ρ = η / ofNat 4 := by
      rw [R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hdenρ_pos), R.mul_one]
    rwa [hL, hR'] at h1
  -- Step 3: Choose N >= 1 so that for any b, b0 in the same grid square of side 2R/N with |b0| >= δ,
  -- and any a in [-R, R]^2 with Im(a^m * conj(b)^{m-1}) = 0:
  -- |Im(a^m * conj(b0)^{m-1})| / |b0|^{m-1} <= ρ^m!
  -- Since |a| <= 2R, |b|, |b0| <= 2R, |b - b0| <= 4R / N,
  -- |a^m * (conj(b0)^{m-1} - conj(b)^{m-1})| <= (2R)^m * (m - 1) * (2R)^{m-2} * (4R / N) = C_lip / N!
  let M2 : R := ofNat 2 * R_box
  let C_lip : R := rpow M2 m * ofNat (m - 1) * rpow M2 (m - 2) * (ofNat 4 * R_box)
  have hM2_pos : 0 < M2 := mul_pos (ofNat_pos (by decide : 0 < 2)) hR
  have hρm_pos : 0 < rpow ρ m := rpow_pos hρ_pos m
  have hδm1_pos : 0 < rpow δ (m - 1) := rpow_pos hδ_pos (m - 1)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C_lip * R.inv (rpow δ (m - 1) * rpow ρ m) + 1)
  let N : Nat := max 1 N0
  have hN1 : 1 ≤ N := Nat.le_max_left 1 N0
  have hN_pos : (0 : R) < ofNat N := ofNat_pos (by omega)
  have hN_bd : C_lip * R.inv (ofNat N) ≤ rpow δ (m - 1) * rpow ρ m := by
    have hgt : C_lip * R.inv (rpow δ (m - 1) * rpow ρ m) < ofNat N := by
      have h1 : C_lip * R.inv (rpow δ (m - 1) * rpow ρ m) < C_lip * R.inv (rpow δ (m - 1) * rpow ρ m) + 1 := by
        have := add_lt_add_left zero_lt_one (C_lip * R.inv (rpow δ (m - 1) * rpow ρ m)); rwa [R.add_zero] at this
      exact lt_of_lt_of_le (lt_trans h1 hN0) (ofRat_le_iff.mpr (by exact_mod_cast Nat.le_max_right 1 N0))
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hgt) (mul_nonneg (le_of_lt (mul_pos hδm1_pos hρm_pos)) (le_of_lt (inv_pos hN_pos)))
    have hL : C_lip * R.inv (rpow δ (m - 1) * rpow ρ m) * (rpow δ (m - 1) * rpow ρ m * R.inv (ofNat N)) =
        C_lip * R.inv (ofNat N) := by
      rw [← R.mul_assoc (C_lip * R.inv (rpow δ (m - 1) * rpow ρ m)), R.mul_assoc C_lip,
          R.inv_mul_cancel (ne_zero_of_pos (mul_pos hδm1_pos hρm_pos)), R.mul_one]
    have hR' : ofNat N * (rpow δ (m - 1) * rpow ρ m * R.inv (ofNat N)) = rpow δ (m - 1) * rpow ρ m := by
      rw [R.mul_comm (rpow δ (m - 1) * rpow ρ m), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hN_pos), R.one_mul]
    rwa [hL, hR'] at hmul
  -- Build the N x N grid of squares in [-R, R]^2 for b!
  let step : R := ofNat 2 * R_box / ofNat N
  have hstep_pos : 0 < step := div_pos (mul_pos (ofNat_pos (by decide : 0 < 2)) hR) hN_pos
  let gridSq : Nat × Nat → Rect2D := fun pq =>
    ⟨-R_box + ofNat pq.1 * step, -R_box + ofNat (pq.1 + 1) * step,
     -R_box + ofNat pq.2 * step, -R_box + ofNat (pq.2 + 1) * step⟩
  have hgrid_area : ∀ pq : Nat × Nat, (gridSq pq).area = step * step := fun pq => by
    unfold Rect2D.area gridSq
    have hdiff : ∀ j : Nat, (-R_box + ofNat (j + 1) * step) - (-R_box + ofNat j * step) = step := fun j => by
      rw [ofNat_succ, R.add_mul, R.one_mul, R.sub_eq_add_neg, ← R.add_assoc (-R_box),
          R.add_comm (-R_box + ofNat j * step) step, R.add_assoc step, R.add_neg_cancel, R.add_zero]
    rw [hdiff pq.1, hdiff pq.2]
  -- For each grid square Qb, construct a list of 2D rectangles in a of total area <= m * (8*R*ρ + 16*R^2/K)
  -- covering all a in [-R, R]^2 such that ∃ b in Qb with |b| >= δ and Im(a^m * conj(b)^{m-1}) = 0!
  have hcover_sq : ∀ pq : Nat × Nat, pq.1 < N → pq.2 < N →
      ∃ aRects : List Rect2D,
        (∀ a b : C, Qfull.mem a → (gridSq pq).mem b → δ ≤ cabs b →
          (cpow a m * cpow (conj b) (m - 1)).im = 0 → ∃ Qa ∈ aRects, Qa.mem a) ∧
        listRSum (aRects.map Rect2D.area) ≤ ofNat m * (ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K) := by
    intro pq hp hq
    by_cases hex : ∃ b0 : C, (gridSq pq).mem b0 ∧ δ ≤ cabs b0
    · obtain ⟨b0, hb0_mem, hb0_ge⟩ := hex
      have hb0_pos : 0 < cabs b0 := lt_of_lt_of_le hδ_pos hb0_ge
      have hb0_ne : b0 ≠ 0 := fun hc => lt_irrefl 0 (by rw [hc, cabs_zero] at hb0_pos; exact hb0_pos)
      -- u0 = conj(b0)^{m-1} / |b0|^{m-1} has |u0| = 1; pick v0 with v0^m = conj(u0), so conj(v0)^m = u0 and |v0| = 1!
      let u0 : C := ofR (R.inv (rpow (cabs b0) (m - 1))) * cpow (conj b0) (m - 1)
      have hu0_abs : cabs u0 = 1 := by
        rw [cabs_mul, cabs_ofR_nonneg (le_of_lt (inv_pos (rpow_pos hb0_pos (m - 1)))), cabs_cpow, cabs_conj,
            R.inv_mul_cancel (ne_zero_of_pos (rpow_pos hb0_pos (m - 1)))]
      have hcu0_ne : conj u0 ≠ 0 := fun hc => by
        have h1 : cabs (conj u0) = 0 := by rw [hc, cabs_zero]
        rw [cabs_conj, hu0_abs] at h1; exact lt_irrefl 0 (h1 ▸ zero_lt_one)
      obtain ⟨v0, hv0_pow⟩ := exists_cmplx_nthRoot m (by omega : 1 ≤ m) (conj u0) hcu0_ne
      have hv0_abs : cabs v0 = 1 := by
        have h1 : rpow (cabs v0) m = 1 := by rw [← cabs_cpow, hv0_pow, cabs_conj, hu0_abs]
        have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
          induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
        exact nthRoot_unique (m := m) (by omega) (cabs_nonneg v0) (le_of_lt zero_lt_one) (h1.trans (h1p m).symm)
      -- For each k < m, get a strip cover for e_k = v0 * (omega (2*m))^k!
      have hstrip_k : ∀ k : Nat, ∃ rects : List Rect2D,
          (∀ a : C, -R_box ≤ a.re → a.re ≤ R_box → -R_box ≤ a.im → a.im ≤ R_box →
            rabs (a * conj (v0 * cpow (omega (2 * m)) k)).im ≤ ρ → ∃ Q ∈ rects, Q.mem a) ∧
          listRSum (rects.map Rect2D.area) ≤ ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K := by
        intro k
        have hek : cabs (v0 * cpow (omega (2 * m)) k) = 1 := by
          rw [cabs_mul, hv0_abs, R.one_mul, cabs_cpow, cabs_omega]
          have h1p : ∀ p : Nat, rpow (1 : R) p = 1 := fun p => by
            induction p with | zero => rfl | succ p ihp => rw [rpow_succ, ihp, R.mul_one]
          exact h1p k
        exact cover_strip_2D (v0 * cpow (omega (2 * m)) k) hek hR hρ_pos K hK1
      let stripOf : Nat → List Rect2D := fun k => Classical.choose (hstrip_k k)
      let allRects : List Rect2D := (List.range m).flatMap stripOf
      refine ⟨allRects, ?_, ?_⟩
      · intro a b ha_mem hb_mem _ him0
        -- Show |Im((a * conj v0)^m)| <= ρ^m!
        have hsq_in_full : ∀ c : C, (gridSq pq).mem c → Qfull.mem c := fun c hc => by
          have hlo : ∀ j : Nat, -R_box ≤ -R_box + ofNat j * step := fun j => by
            have hj_nn : (0 : R) ≤ ofNat j := ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le j)
            have := add_le_add_left (mul_nonneg hj_nn (le_of_lt hstep_pos)) (-R_box)
            rwa [R.add_zero] at this
          have hhi : ∀ j : Nat, j < N → -R_box + ofNat (j + 1) * step ≤ R_box := fun j hj => by
            have h1 : ofNat (j + 1) * step ≤ ofNat N * step :=
              mul_le_mul_of_nonneg_right (ofRat_le_iff.mpr (by exact_mod_cast (by omega : j + 1 ≤ N))) (le_of_lt hstep_pos)
            have h2 := add_le_add_left h1 (-R_box)
            have hNstep : -R_box + ofNat N * step = R_box := by
              show -R_box + ofNat N * (ofNat 2 * R_box * R.inv (ofNat N)) = R_box
              rw [R.mul_comm (ofNat 2 * R_box), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hN_pos), R.one_mul,
                  ofNat_two_eq, R.add_mul, R.one_mul, ← R.add_assoc, R.neg_add_cancel, R.zero_add]
            rwa [hNstep] at h2
          exact ⟨le_trans (hlo pq.1) hc.1, le_trans hc.2.1 (hhi pq.1 hp),
                 le_trans (hlo pq.2) hc.2.2.1, le_trans hc.2.2.2 (hhi pq.2 hq)⟩
        have hcabs_full : ∀ c : C, Qfull.mem c → cabs c ≤ M2 := fun c hc => by
          have h1 : cabs c ≤ rabs c.re + rabs c.im := by
            have hre := rabs_nonneg c.re; have him := rabs_nonneg c.im
            have hsq : cabs c * cabs c ≤ (rabs c.re + rabs c.im) * (rabs c.re + rabs c.im) := by
              rw [cabs_sq]; unfold normSq
              have hre2 : c.re * c.re = rabs c.re * rabs c.re := by
                by_cases h : c.re < 0
                · rw [rabs_of_neg h, R.neg_mul, R.mul_neg, R.neg_neg]
                · rw [rabs_of_nonneg (not_lt.mp h)]
              have him2 : c.im * c.im = rabs c.im * rabs c.im := by
                by_cases h : c.im < 0
                · rw [rabs_of_neg h, R.neg_mul, R.mul_neg, R.neg_neg]
                · rw [rabs_of_nonneg (not_lt.mp h)]
              rw [hre2, him2, R.add_mul, R.mul_add, R.mul_add]
              have hcross : 0 ≤ rabs c.re * rabs c.im + rabs c.im * rabs c.re := by
                have := R.add_le_add (mul_nonneg hre him) (mul_nonneg him hre); rwa [R.add_zero] at this
              have hrearr : rabs c.re * rabs c.re + rabs c.re * rabs c.im + (rabs c.im * rabs c.re + rabs c.im * rabs c.im) =
                  (rabs c.re * rabs c.re + rabs c.im * rabs c.im) + (rabs c.re * rabs c.im + rabs c.im * rabs c.re) := by
                let x1 := rabs c.re * rabs c.re; let x2 := rabs c.re * rabs c.im
                let x3 := rabs c.im * rabs c.re; let x4 := rabs c.im * rabs c.im
                calc x1 + x2 + (x3 + x4) = x1 + (x2 + (x3 + x4)) := R.add_assoc _ _ _
                  _ = x1 + ((x2 + x3) + x4) := by rw [← R.add_assoc x2 x3 x4]
                  _ = x1 + (x4 + (x2 + x3)) := by rw [R.add_comm (x2 + x3) x4]
                  _ = (x1 + x4) + (x2 + x3) := (R.add_assoc _ _ _).symm
              rw [hrearr]; have := add_le_add_left hcross (rabs c.re * rabs c.re + rabs c.im * rabs c.im); rwa [R.add_zero] at this
            rw [← not_lt]; intro hlt
            have hnn := R.add_le_add hre him; rw [R.add_zero] at hnn
            have h2 := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt hnn hlt)
            rw [R.mul_comm _ (rabs c.re + rabs c.im)] at h2
            have h3 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hnn
            exact lt_irrefl _ (lt_of_le_of_lt hsq (lt_of_le_of_lt h3 h2))
          have hre_le : rabs c.re ≤ R_box := rabs_le_iff.mpr ⟨hc.1, hc.2.1⟩
          have him_le : rabs c.im ≤ R_box := rabs_le_iff.mpr ⟨hc.2.2.1, hc.2.2.2⟩
          have h2R : R_box + R_box = M2 := by show R_box + R_box = ofNat 2 * R_box; rw [ofNat_two_eq, R.add_mul, R.one_mul]
          exact le_trans h1 (by rw [← h2R]; exact R.add_le_add hre_le him_le)
        have hdiff_b : cabs (conj b0 - conj b) ≤ ofNat 4 * R_box * R.inv (ofNat N) := by
          have h1 : conj b0 - conj b = conj (b0 - b) := by
            apply C.ext; rfl
            show -b0.im - (-b.im) = -(b0.im - b.im); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
          rw [h1, cabs_conj]
          have hdx : rabs (b0.re - b.re) ≤ step := by
            have hdiff_s : (-R_box + ofNat (pq.1 + 1) * step) - (-R_box + ofNat pq.1 * step) = step := by
              rw [ofNat_succ, R.add_mul, R.one_mul, R.sub_eq_add_neg, ← R.add_assoc (-R_box),
                  R.add_comm (-R_box + ofNat pq.1 * step) step, R.add_assoc step, R.add_neg_cancel, R.add_zero]
            rw [rabs_le_iff]; constructor
            · have ha := R.add_le_add hb0_mem.1 (neg_le_neg hb_mem.2.1)
              have hL : (-R_box + ofNat pq.1 * step) + -(-R_box + ofNat (pq.1 + 1) * step) = -step := by
                rw [← R.neg_neg (-R_box + ofNat pq.1 * step + -(-R_box + ofNat (pq.1 + 1) * step)),
                    R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg, hdiff_s]
              rwa [hL] at ha
            · have hb' := R.add_le_add hb0_mem.2.1 (neg_le_neg hb_mem.1)
              show b0.re - b.re ≤ step
              have hR : (gridSq pq).x2 + -(gridSq pq).x1 = step := hdiff_s
              rwa [hR] at hb'
          have hdy : rabs (b0.im - b.im) ≤ step := by
            have hdiff_s : (-R_box + ofNat (pq.2 + 1) * step) - (-R_box + ofNat pq.2 * step) = step := by
              rw [ofNat_succ, R.add_mul, R.one_mul, R.sub_eq_add_neg, ← R.add_assoc (-R_box),
                  R.add_comm (-R_box + ofNat pq.2 * step) step, R.add_assoc step, R.add_neg_cancel, R.add_zero]
            rw [rabs_le_iff]; constructor
            · have ha := R.add_le_add hb0_mem.2.2.1 (neg_le_neg hb_mem.2.2.2)
              have hL : (-R_box + ofNat pq.2 * step) + -(-R_box + ofNat (pq.2 + 1) * step) = -step := by
                rw [← R.neg_neg (-R_box + ofNat pq.2 * step + -(-R_box + ofNat (pq.2 + 1) * step)),
                    R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg, hdiff_s]
              rwa [hL] at ha
            · have hb' := R.add_le_add hb0_mem.2.2.2 (neg_le_neg hb_mem.2.2.1)
              show b0.im - b.im ≤ step
              have hR : (gridSq pq).y2 + -(gridSq pq).y1 = step := hdiff_s
              rwa [hR] at hb'
          have htri : cabs (b0 - b) ≤ rabs (b0.re - b.re) + rabs (b0.im - b.im) := by
            have hre := rabs_nonneg (b0.re - b.re); have him := rabs_nonneg (b0.im - b.im)
            have hsq : cabs (b0 - b) * cabs (b0 - b) ≤ (rabs (b0.re - b.re) + rabs (b0.im - b.im)) * (rabs (b0.re - b.re) + rabs (b0.im - b.im)) := by
              rw [cabs_sq]; unfold normSq
              have hre2 : (b0 - b).re * (b0 - b).re = rabs (b0.re - b.re) * rabs (b0.re - b.re) := by
                show (b0.re - b.re) * (b0.re - b.re) = _
                by_cases h : b0.re - b.re < 0
                · rw [rabs_of_neg h, R.neg_mul, R.mul_neg, R.neg_neg]
                · rw [rabs_of_nonneg (not_lt.mp h)]
              have him2 : (b0 - b).im * (b0 - b).im = rabs (b0.im - b.im) * rabs (b0.im - b.im) := by
                show (b0.im - b.im) * (b0.im - b.im) = _
                by_cases h : b0.im - b.im < 0
                · rw [rabs_of_neg h, R.neg_mul, R.mul_neg, R.neg_neg]
                · rw [rabs_of_nonneg (not_lt.mp h)]
              rw [hre2, him2, R.add_mul, R.mul_add, R.mul_add]
              have hcross : 0 ≤ rabs (b0.re - b.re) * rabs (b0.im - b.im) + rabs (b0.im - b.im) * rabs (b0.re - b.re) := by
                have := R.add_le_add (mul_nonneg hre him) (mul_nonneg him hre); rwa [R.add_zero] at this
              let x1 := rabs (b0.re - b.re) * rabs (b0.re - b.re); let x2 := rabs (b0.re - b.re) * rabs (b0.im - b.im)
              let x3 := rabs (b0.im - b.im) * rabs (b0.re - b.re); let x4 := rabs (b0.im - b.im) * rabs (b0.im - b.im)
              have hrearr : x1 + x2 + (x3 + x4) = (x1 + x4) + (x2 + x3) := by
                calc x1 + x2 + (x3 + x4) = x1 + (x2 + (x3 + x4)) := R.add_assoc _ _ _
                  _ = x1 + ((x2 + x3) + x4) := by rw [← R.add_assoc x2 x3 x4]
                  _ = x1 + (x4 + (x2 + x3)) := by rw [R.add_comm (x2 + x3) x4]
                  _ = (x1 + x4) + (x2 + x3) := (R.add_assoc _ _ _).symm
              rw [hrearr]; have := add_le_add_left hcross (x1 + x4); rwa [R.add_zero] at this
            rw [← not_lt]; intro hlt
            have hnn := R.add_le_add hre him; rw [R.add_zero] at hnn
            have h2 := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt hnn hlt)
            rw [R.mul_comm _ (rabs (b0.re - b.re) + rabs (b0.im - b.im))] at h2
            have h3 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hnn
            exact lt_irrefl _ (lt_of_le_of_lt hsq (lt_of_le_of_lt h3 h2))
          have h2step : step + step = ofNat 4 * R_box * R.inv (ofNat N) := by
            show ofNat 2 * R_box * R.inv (ofNat N) + ofNat 2 * R_box * R.inv (ofNat N) = _
            have h4 : ofNat 4 = ofNat 2 + ofNat 2 := by rw [← ofNat_add]
            rw [h4, R.add_mul, R.add_mul]
          exact le_trans htri (by rw [← h2step]; exact R.add_le_add hdx hdy)
        -- Bound |Im(a^m * conj(b0)^{m-1})| <= C_lip / N <= δ^{m-1} * ρ^m!
        have him_b0 : rabs (cpow a m * cpow (conj b0) (m - 1)).im ≤ rpow δ (m - 1) * rpow ρ m := by
          have hsub : (cpow a m * cpow (conj b0) (m - 1)).im =
              (cpow a m * (cpow (conj b0) (m - 1) - cpow (conj b) (m - 1))).im := by
            rw [C.sub_eq_add_neg, C.mul_add, c_mul_neg]
            show (cpow a m * cpow (conj b0) (m - 1)).im =
              (cpow a m * cpow (conj b0) (m - 1)).im + -(cpow a m * cpow (conj b) (m - 1)).im
            rw [him0, R.neg_zero, R.add_zero]
          rw [hsub]
          have h1 := rabs_im_le_cabs (cpow a m * (cpow (conj b0) (m - 1) - cpow (conj b) (m - 1)))
          rw [cabs_mul, cabs_cpow] at h1
          have haM := rpow_le_rpow (cabs_nonneg a) (hcabs_full a ha_mem) m
          have hcb0 : cabs (conj b0) ≤ M2 := by rw [cabs_conj]; exact hcabs_full b0 (hsq_in_full b0 hb0_mem)
          have hcb : cabs (conj b) ≤ M2 := by rw [cabs_conj]; exact hcabs_full b (hsq_in_full b hb_mem)
          have hpow_diff := cabs_cpow_sub_le (conj b0) (conj b) hcb0 hcb (m - 1)
          have h2 : cabs (cpow (conj b0) (m - 1) - cpow (conj b) (m - 1)) ≤
              ofNat (m - 1) * rpow M2 (m - 2) * (ofNat 4 * R_box * R.inv (ofNat N)) := by
            have hm2 : m - 1 - 1 = m - 2 := by omega
            rw [hm2] at hpow_diff
            exact le_trans hpow_diff (mul_le_mul_of_nonneg_left hdiff_b
              (mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le _)) (rpow_nonneg (le_of_lt hM2_pos) _)))
          have h3 := le_trans (mul_le_mul_of_nonneg_right haM (cabs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (rpow_nonneg (le_of_lt hM2_pos) m))
          have heq : rpow M2 m * (ofNat (m - 1) * rpow M2 (m - 2) * (ofNat 4 * R_box * R.inv (ofNat N))) =
              C_lip * R.inv (ofNat N) := by
            show _ = rpow M2 m * ofNat (m - 1) * rpow M2 (m - 2) * (ofNat 4 * R_box) * R.inv (ofNat N)
            rw [← R.mul_assoc (ofNat (m - 1) * rpow M2 (m - 2)), ← R.mul_assoc (rpow M2 m), ← R.mul_assoc (rpow M2 m), ← R.mul_assoc (rpow M2 m)]
          rw [heq] at h3
          exact le_trans h1 (le_trans h3 hN_bd)
        -- Now (a * conj v0)^m = a^m * u0 = (1 / |b0|^{m-1}) * (a^m * conj(b0)^{m-1}), so |Im((a * conj v0)^m)| <= ρ^m!
        have him_av0 : rabs (cpow (a * conj v0) m).im ≤ rpow ρ m := by
          have hpow_eq : cpow (a * conj v0) m = ofR (R.inv (rpow (cabs b0) (m - 1))) * (cpow a m * cpow (conj b0) (m - 1)) := by
            have h1 : ∀ (x y : C) (p : Nat), cpow (x * y) p = cpow x p * cpow y p := fun x y p => by
              induction p with
              | zero => simp [cpow, C.one_mul]
              | succ p ihp =>
                rw [cpow, cpow, cpow, ihp, C.mul_assoc, ← C.mul_assoc (cpow y p) x y, C.mul_comm (cpow y p) x,
                    C.mul_assoc x (cpow y p) y, ← C.mul_assoc]
            have hconj_pow : ∀ (x : C) (p : Nat), conj (cpow x p) = cpow (conj x) p := fun x p => by
              induction p with
              | zero => apply C.ext; rfl; exact R.neg_zero
              | succ p ihp =>
                rw [cpow, cpow, ← ihp]
                apply C.ext
                · show (cpow x p).re * x.re - (cpow x p).im * x.im = (cpow x p).re * x.re - (-(cpow x p).im) * (-x.im)
                  rw [R.neg_mul, R.mul_neg, R.neg_neg]
                · show -((cpow x p).re * x.im + (cpow x p).im * x.re) = (cpow x p).re * (-x.im) + (-(cpow x p).im) * x.re
                  rw [R.neg_add, R.mul_neg, R.neg_mul]
            have hconj_conj : ∀ x : C, conj (conj x) = x := fun x => by apply C.ext; rfl; exact R.neg_neg _
            rw [h1 a (conj v0) m, ← hconj_pow v0 m, hv0_pow, hconj_conj u0]
            show cpow a m * (ofR (R.inv (rpow (cabs b0) (m - 1))) * cpow (conj b0) (m - 1)) = _
            rw [← C.mul_assoc, C.mul_comm (cpow a m), C.mul_assoc]
          rw [hpow_eq]
          have him_mul : (ofR (R.inv (rpow (cabs b0) (m - 1))) * (cpow a m * cpow (conj b0) (m - 1))).im =
              R.inv (rpow (cabs b0) (m - 1)) * (cpow a m * cpow (conj b0) (m - 1)).im := by
            show R.inv (rpow (cabs b0) (m - 1)) * (cpow a m * cpow (conj b0) (m - 1)).im + 0 * _ = _
            rw [R.zero_mul, R.add_zero]
          rw [him_mul, rabs_mul, rabs_of_nonneg (le_of_lt (inv_pos (rpow_pos hb0_pos (m - 1))))]
          have hinv_le : R.inv (rpow (cabs b0) (m - 1)) ≤ R.inv (rpow δ (m - 1)) := by
            have hp_le := rpow_le_rpow (le_of_lt hδ_pos) hb0_ge (m - 1)
            have hmul := mul_le_mul_of_nonneg_right hp_le (mul_nonneg (le_of_lt (inv_pos hδm1_pos)) (le_of_lt (inv_pos (rpow_pos hb0_pos (m - 1)))))
            have p1 : rpow δ (m - 1) * (R.inv (rpow δ (m - 1)) * R.inv (rpow (cabs b0) (m - 1))) = R.inv (rpow (cabs b0) (m - 1)) := by
              rw [← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hδm1_pos), R.one_mul]
            have p2 : rpow (cabs b0) (m - 1) * (R.inv (rpow δ (m - 1)) * R.inv (rpow (cabs b0) (m - 1))) = R.inv (rpow δ (m - 1)) := by
              rw [R.mul_comm (R.inv (rpow δ (m - 1))), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos (rpow_pos hb0_pos (m - 1))), R.one_mul]
            rwa [p1, p2] at hmul
          have h1 := le_trans (mul_le_mul_of_nonneg_right hinv_le (rabs_nonneg _))
            (mul_le_mul_of_nonneg_left him_b0 (le_of_lt (inv_pos hδm1_pos)))
          rwa [← R.mul_assoc, R.inv_mul_cancel (ne_zero_of_pos hδm1_pos), R.one_mul] at h1
        -- Apply im_cpow_factor_le!
        obtain ⟨k, hk, hk_bd⟩ := im_cpow_factor_le (by omega : 1 ≤ m) a v0 hv0_abs hρ_pos him_av0
        have hspec := Classical.choose_spec (hstrip_k k)
        obtain ⟨Qa, hQa_mem, hQa_a⟩ := hspec.1 a ha_mem.1 ha_mem.2.1 ha_mem.2.2.1 ha_mem.2.2.2 hk_bd
        refine ⟨Qa, ?_, hQa_a⟩
        rw [List.mem_flatMap]
        exact ⟨k, List.mem_range.mpr hk, hQa_mem⟩
      · -- Area bound: sum over k < m of area(stripOf k) <= m * (8*R*ρ + 16*R^2/K)!
        have hmap_fm : allRects.map Rect2D.area = (List.range m).flatMap (fun k => (stripOf k).map Rect2D.area) := by
          simp [allRects, List.map_flatMap]
        have hfm_sum : ∀ {α : Type} (l : List α) (f : α → List R),
            listRSum (l.flatMap f) = listRSum (l.map (fun x => listRSum (f x))) := by
          intro α l f; induction l with
          | nil => rfl
          | cons a as ih => simp [List.flatMap_cons, listRSum_append, listRSum, ih]
        rw [hmap_fm, hfm_sum]
        have h1 := listRSum_le_mul_len (List.range m) (fun k => listRSum ((stripOf k).map Rect2D.area))
          (ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K) (fun k _ => (Classical.choose_spec (hstrip_k k)).2)
        rwa [List.length_range] at h1
    · -- No b0 in gridSq pq has |b0| >= δ: empty list suffices!
      refine ⟨[], fun a b _ hb_mem hb_ge _ => False.elim (hex ⟨b, hb_mem, hb_ge⟩), ?_⟩
      simp only [List.map_nil, listRSum]
      exact mul_nonneg (ofRat_le_iff.mpr (by exact_mod_cast Nat.zero_le m))
        (by have h1 := mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 8))) (le_of_lt hR)) (le_of_lt hρ_pos)
            have h2 := div_pos (mul_pos (ofNat_pos (by decide : 0 < 16)) (mul_pos hR hR)) hK_pos
            have := R.add_le_add h1 (le_of_lt h2); rwa [R.add_zero] at this)
  -- Assemble all 4D pairs: the |b| <= δ box plus all N^2 grid squares!
  let gridPairs : List (Nat × Nat) := (List.range N).flatMap (fun p => (List.range N).map (fun q => (p, q)))
  let sqBoxes : Nat × Nat → List (Rect2D × Rect2D) := fun pq =>
    if h : pq.1 < N ∧ pq.2 < N then
      (Classical.choose (hcover_sq pq h.1 h.2)).map (fun Qa => (Qa, gridSq pq))
    else []
  let all4D : List (Rect2D × Rect2D) := (Qfull, ⟨-δ, δ, -δ, δ⟩) :: gridPairs.flatMap sqBoxes
  let boxes : List BoxCm := all4D.map liftBox
  refine ⟨boxes, ?_, ?_⟩
  · -- Covering proof!
    intro z hz_box hnotW
    have him0 := complement_in_hypersurface hm hnotW
    let a := z (m - 2)
    let b := z (m - 1)
    have ha_mem : Qfull.mem a := hz_box (m - 2) (by omega)
    have hb_mem : Qfull.mem b := hz_box (m - 1) (by omega)
    -- Helper: liftBox (Qa, Qb) covers z whenever Qa.mem a and Qb.mem b!
    have hlift_mem : ∀ (Qa Qb : Rect2D), Qa.mem a → Qb.mem b → (liftBox (Qa, Qb)).mem m z := by
      intro Qa Qb hQa hQb i hi
      by_cases h1 : i = m - 2
      · subst h1; simp [liftBox]; exact hQa
      · by_cases h2 : i = m - 1
        · subst h2; simp [liftBox, h1]; exact hQb
        · simp [liftBox, h1, h2]; exact hz_box i hi
    by_cases hb_small : cabs b < δ
    · -- Covered by the first box (Qfull, [-δ, δ]^2)!
      have hre : -δ ≤ b.re ∧ b.re ≤ δ := rabs_le_iff.mp (le_trans (rabs_re_le_cabs b) (le_of_lt hb_small))
      have him : -δ ≤ b.im ∧ b.im ≤ δ := rabs_le_iff.mp (le_trans (rabs_im_le_cabs b) (le_of_lt hb_small))
      refine ⟨liftBox (Qfull, ⟨-δ, δ, -δ, δ⟩), List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩,
        hlift_mem Qfull ⟨-δ, δ, -δ, δ⟩ ha_mem ⟨hre.1, hre.2, him.1, him.2⟩⟩
    · -- |b| >= δ: locate b in some grid square (p, q)!
      have hb_ge : δ ≤ cabs b := not_lt.mp hb_small
      have hfind_coord : ∀ x : R, -R_box ≤ x → x ≤ R_box →
          ∃ j : Nat, j < N ∧ -R_box + ofNat j * step ≤ x ∧ x ≤ -R_box + ofNat (j + 1) * step := by
        intro x hx1 hx2
        have aux : ∀ L : Nat, 1 ≤ L → -R_box ≤ x → x ≤ -R_box + ofNat L * step →
            ∃ j : Nat, j < L ∧ -R_box + ofNat j * step ≤ x ∧ x ≤ -R_box + ofNat (j + 1) * step := by
          intro L hL; induction L with
          | zero => omega
          | succ L ih =>
            intro hlo hhi
            cases L with
            | zero =>
              refine ⟨0, by omega, ?_, hhi⟩
              show -R_box + 0 * step ≤ x; rw [R.zero_mul, R.add_zero]; exact hlo
            | succ L' =>
              by_cases hle : x ≤ -R_box + ofNat (L' + 1) * step
              · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hlo hle
                exact ⟨j, by omega, h1, h2⟩
              · exact ⟨L' + 1, by omega, le_of_lt (not_le.mp hle), hhi⟩
        have hNstep : -R_box + ofNat N * step = R_box := by
          show -R_box + ofNat N * (ofNat 2 * R_box * R.inv (ofNat N)) = R_box
          rw [R.mul_comm (ofNat 2 * R_box), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hN_pos), R.one_mul,
              ofNat_two_eq, R.add_mul, R.one_mul, ← R.add_assoc, R.neg_add_cancel, R.zero_add]
        exact aux N hN1 hx1 (hNstep.symm ▸ hx2)
      obtain ⟨p, hp, hp1, hp2⟩ := hfind_coord b.re hb_mem.1 hb_mem.2.1
      obtain ⟨q, hq, hq1, hq2⟩ := hfind_coord b.im hb_mem.2.2.1 hb_mem.2.2.2
      have hspec := Classical.choose_spec (hcover_sq (p, q) hp hq)
      obtain ⟨Qa, hQa_mem, hQa_a⟩ := hspec.1 a b ha_mem ⟨hp1, hp2, hq1, hq2⟩ hb_ge him0
      refine ⟨liftBox (Qa, gridSq (p, q)), ?_, hlift_mem Qa (gridSq (p, q)) hQa_a ⟨hp1, hp2, hq1, hq2⟩⟩
      apply List.mem_map.mpr
      refine ⟨(Qa, gridSq (p, q)), List.mem_cons_of_mem _ ?_, rfl⟩
      rw [List.mem_flatMap]
      refine ⟨(p, q), ?_, ?_⟩
      · rw [List.mem_flatMap]
        exact ⟨p, List.mem_range.mpr hp, List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩⟩
      · simp only [sqBoxes, hp, hq, and_self, ↓reduceDIte]
        exact List.mem_map.mpr ⟨Qa, hQa_mem, rfl⟩
  · -- Total volume bound: totalVol m boxes = otherVol * (4D vol) < otherVol * η = ε!
    have hvol_eq : ∀ l : List (Rect2D × Rect2D),
        totalVol m (l.map liftBox) = otherVol * listRSum (l.map (fun p => p.1.area * p.2.area)) := fun l => by
      induction l with
      | nil => simp [totalVol, listRSum, R.mul_zero]
      | cons p ps ih =>
        simp only [List.map_cons, totalVol, listRSum, ih, hlift_vol p, R.mul_add]
    rw [hvol_eq]
    have h4D_lt : listRSum (all4D.map (fun p => p.1.area * p.2.area)) < η := by
      have hfm_sum : ∀ {α : Type} (l : List α) (f : α → List R),
          listRSum (l.flatMap f) = listRSum (l.map (fun x => listRSum (f x))) := by
        intro α l f; induction l with
        | nil => rfl
        | cons a as ih => simp [List.flatMap_cons, listRSum_append, listRSum, ih]
      simp only [all4D, List.map_cons, listRSum, List.map_flatMap]
      rw [hfm_sum]
      -- Bound each sqBoxes pq by step * step * (m * (8*R*ρ + 16*R^2/K))!
      have hsq_bd : ∀ pq ∈ gridPairs,
          listRSum ((sqBoxes pq).map (fun p => p.1.area * p.2.area)) ≤
          step * step * (ofNat m * (ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K)) := by
        intro pq hpq
        rw [List.mem_flatMap] at hpq
        rcases hpq with ⟨p, hp, hq'⟩
        rw [List.mem_map] at hq'
        rcases hq' with ⟨q, hq, rfl⟩
        rw [List.mem_range] at hp hq
        simp only [sqBoxes, hp, hq, and_self, ↓reduceDIte, List.map_map]
        have hmap_eq : (Classical.choose (hcover_sq (p, q) hp hq)).map ((fun r : Rect2D × Rect2D => r.1.area * r.2.area) ∘ fun Qa => (Qa, gridSq (p, q))) =
            ((Classical.choose (hcover_sq (p, q) hp hq)).map Rect2D.area).map (fun a => a * (step * step)) := by
          rw [List.map_map]
          apply List.map_congr_left; intro Qa _; simp [Function.comp, hgrid_area]
        rw [hmap_eq]
        have hpull : ∀ (l : List R) (c : R), listRSum (l.map (fun a => a * c)) = listRSum l * c := fun l c => by
          induction l with | nil => simp [listRSum, R.zero_mul] | cons a as ih => simp [listRSum, ih, R.add_mul]
        rw [hpull, R.mul_comm _ (step * step)]
        exact mul_le_mul_of_nonneg_left (Classical.choose_spec (hcover_sq (p, q) hp hq)).2 (mul_nonneg (le_of_lt hstep_pos) (le_of_lt hstep_pos))
      have hgrid_len : gridPairs.length = N * N := by
        have haux : ∀ l : List Nat, (l.flatMap (fun p => (List.range N).map (fun q => (p, q)))).length = l.length * N := fun l => by
          induction l with
          | nil => simp
          | cons a as ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
        rw [haux, List.length_range]
      have hsum_grid := listRSum_le_mul_len gridPairs
        (fun pq => listRSum ((sqBoxes pq).map (fun p => p.1.area * p.2.area)))
        (step * step * (ofNat m * (ofNat 8 * R_box * ρ + ofNat 16 * (R_box * R_box) / ofNat K))) hsq_bd
      rw [hgrid_len] at hsum_grid
      have hNNstep : ofNat (N * N) * (step * step) = ofNat 4 * (R_box * R_box) := by
        rw [ofNat_mul]
        have hNstep : ofNat N * step = ofNat 2 * R_box := by
          show ofNat N * (ofNat 2 * R_box * R.inv (ofNat N)) = ofNat 2 * R_box
          rw [R.mul_comm (ofNat 2 * R_box), ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hN_pos), R.one_mul]
        have h4 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        calc ofNat N * ofNat N * (step * step)
            = (ofNat N * step) * (ofNat N * step) := by
              rw [R.mul_assoc, ← R.mul_assoc (ofNat N) step step, R.mul_comm (ofNat N) step,
                  R.mul_assoc step (ofNat N) step, ← R.mul_assoc, R.mul_comm (ofNat N) step]
          _ = (ofNat 2 * R_box) * (ofNat 2 * R_box) := by rw [hNstep]
          _ = ofNat 4 * (R_box * R_box) := by
              rw [h4, R.mul_assoc (ofNat 2) R_box (ofNat 2 * R_box), ← R.mul_assoc R_box (ofNat 2) R_box,
                  R.mul_comm R_box (ofNat 2), R.mul_assoc (ofNat 2) R_box R_box, ← R.mul_assoc]
      rw [← R.mul_assoc, hNNstep, R.mul_add (ofNat m), R.mul_add (ofNat 4 * (R_box * R_box))] at hsum_grid
      have hgrid_lt : listRSum (gridPairs.map (fun pq => listRSum ((sqBoxes pq).map (fun p => p.1.area * p.2.area)))) < η / ofNat 2 := by
        have hsum2 := R.add_lt_add hρ_term hK_term
        have hq4 : η / ofNat 4 + η / ofNat 4 = η / ofNat 2 := by
          have h42 : ofNat 4 = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
          have h2ne : ofNat 2 ≠ (0 : R) := ne_zero_of_pos (ofNat_pos (by decide : 0 < 2))
          change η * R.inv (ofNat 4) + η * R.inv (ofNat 4) = η * R.inv (ofNat 2)
          rw [← R.mul_add, h42, inv_mul_eq h2ne h2ne, ← R.mul_add]
          have h1 : R.inv (ofNat 2) + R.inv (ofNat 2) = 1 := by
            calc R.inv (ofNat 2) + R.inv (ofNat 2) = (1 + 1) * R.inv (ofNat 2) := by rw [R.add_mul, R.one_mul]
              _ = ofNat 2 * R.inv (ofNat 2) := by rw [← ofNat_two_eq]
              _ = 1 := R.mul_inv_cancel h2ne
          rw [h1, R.mul_one]
        rw [hq4] at hsum2
        exact lt_of_le_of_lt hsum_grid hsum2
      have htot := R.add_lt_add hbox0_vol hgrid_lt
      rwa [half_add_half η] at htot
    have hfin := mul_lt_mul_of_pos_left h4D_lt hother_pos
    have hR_eq : otherVol * η = ε := by
      show otherVol * (ε * R.inv otherVol) = ε
      rw [R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel (ne_zero_of_pos hother_pos), R.one_mul]
    rwa [hR_eq] at hfin

end DjakovMityaginQ5

/-! ## Axiom Verification -/
#print axioms DjakovMityaginQ5.question5_disproof_all_m_ge_3
#print axioms DjakovMityaginQ5.question5_no_finite_C
#print axioms DjakovMityaginQ5.Um_subset_W
#print axioms DjakovMityaginQ5.Um_is_open
#print axioms DjakovMityaginQ5.Um_is_dense
#print axioms DjakovMityaginQ5.complement_in_hypersurface
#print axioms DjakovMityaginQ5.complement_measure_zero
#print axioms DjakovMityaginQ5.positive_phase_not_in_W
#print axioms DjakovMityaginQ5.m1_always_holds
