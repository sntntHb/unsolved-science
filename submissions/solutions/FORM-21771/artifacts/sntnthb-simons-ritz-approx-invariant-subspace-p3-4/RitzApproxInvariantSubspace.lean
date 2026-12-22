/-!
# Ritz Values and Approximate Invariant Subspaces (Simons Workshop Problem 3.4)

Complete, self-contained formalization in pure `Init`-only Lean 4 (`v4.36.0`)
resolving Problem 3.4 of *Linear Systems and Eigenvalue Problems: Open Questions
from a Simons Workshop* (`arXiv:2602.05394`).
-/

namespace SimonsRitz

/-! ## Section 1: Concrete Construction of the Complete Ordered Field `R` -/

section RatAux

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) (Rat.le_of_lt h2)
  refine (Rat.lt_iff_le_and_ne).mpr ⟨hle, ?_⟩
  intro heq; subst heq
  exact (Rat.lt_iff_le_and_ne.mp h1).2 (Rat.le_antisymm (Rat.le_of_lt h1) (Rat.le_of_lt h2))

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans h1 (Rat.le_of_lt h2)
  refine (Rat.lt_iff_le_and_ne).mpr ⟨hle, ?_⟩
  intro heq; subst heq
  exact (Rat.lt_iff_le_and_ne.mp h2).2 (Rat.le_antisymm (Rat.le_of_lt h2) h1)

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) h2
  refine (Rat.lt_iff_le_and_ne).mpr ⟨hle, ?_⟩
  intro heq; subst heq
  exact (Rat.lt_iff_le_and_ne.mp h1).2 (Rat.le_antisymm (Rat.le_of_lt h1) h2)

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

theorem rat_add_lt_add {a b c d : Rat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  rat_lt_trans ((Rat.add_lt_add_right (c := c)).mpr h1) ((Rat.add_lt_add_left (c := b)).mpr h2)

theorem rat_add_lt_add_of_le_of_lt {a b c d : Rat} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  rat_lt_of_le_of_lt ((Rat.add_le_add_right (c := c)).mpr h1) ((Rat.add_lt_add_left (c := b)).mpr h2)

theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  rat_lt_of_lt_of_le ((Rat.add_lt_add_right (c := c)).mpr h1) ((Rat.add_le_add_left (c := b)).mpr h2)

theorem rat_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

def rabs (x : Rat) : Rat := if x < 0 then -x else x

theorem rabs_one : rabs 1 = 1 := by
  unfold rabs
  rw [ite_eq_right (fun h => absurd h (by decide))]

theorem rat_lt_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b < a := by
  cases @Rat.le_total a b with
  | inl h1 => exact False.elim (h h1)
  | inr h1 =>
    exact (Rat.lt_iff_le_and_ne).mpr ⟨h1, fun heq => h (heq ▸ Rat.le_refl)⟩

theorem rat_le_of_not_lt {a b : Rat} (h : ¬ a < b) : b ≤ a := by
  cases @Rat.le_total b a with
  | inl h1 => exact h1
  | inr h1 =>
    by_cases heq : a = b
    · rw [heq]; exact Rat.le_refl
    · exact False.elim (h ((Rat.lt_iff_le_and_ne).mpr ⟨h1, heq⟩))

theorem rat_neg_nonneg_of_nonpos {x : Rat} (h : x ≤ 0) : 0 ≤ -x := by
  have h1 := (Rat.add_le_add_left (c := -x)).mpr h
  rw [Rat.neg_add_cancel, Rat.add_zero] at h1
  exact h1

theorem rat_neg_pos_of_neg {x : Rat} (h : x < 0) : 0 < -x := by
  have h1 := (Rat.add_lt_add_left (c := -x)).mpr h
  rw [Rat.neg_add_cancel, Rat.add_zero] at h1
  exact h1

theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := (Rat.add_le_add_left (c := -a + -b)).mpr h
  have hl : -a + -b + a = -b := by
    rw [Rat.add_comm (-a) (-b), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  have hr : -a + -b + b = -a := by
    rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [hl, hr] at h1
  exact h1

theorem rat_sub_nonneg {a b : Rat} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := (Rat.add_le_add_right (c := b)).mpr h
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
    exact h1
  · intro h
    have h1 := (Rat.add_le_add_right (c := -b)).mpr h
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1

theorem rat_sub_pos {a b : Rat} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := (Rat.add_lt_add_right (c := b)).mpr h
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
    exact h1
  · intro h
    have h1 := (Rat.add_lt_add_right (c := -b)).mpr h
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1

theorem rabs_nonneg (x : Rat) : (0 : Rat) ≤ rabs x := by
  unfold rabs
  split
  · rename_i h; exact rat_neg_nonneg_of_nonpos (Rat.le_of_lt h)
  · rename_i h; exact rat_le_of_not_lt h

theorem rabs_zero : rabs 0 = 0 := by
  unfold rabs; simp

theorem rabs_neg (x : Rat) : rabs (-x) = rabs x := by
  unfold rabs
  by_cases h : x < 0
  · have hpos : 0 < -x := rat_neg_pos_of_neg h
    have hnot : ¬ (-x < 0) := fun h2 => Rat.lt_irrefl (rat_lt_trans hpos h2)
    simp [h, hnot]
  · have hge : 0 ≤ x := rat_le_of_not_lt h
    by_cases h0 : x = 0
    · subst h0; simp
    · have hpos : 0 < x := (Rat.lt_iff_le_and_ne).mpr ⟨hge, fun he => h0 he.symm⟩
      have hneg : -x < 0 := by
        have h1 := (Rat.add_lt_add_left (c := -x)).mpr hpos
        rw [Rat.add_zero, Rat.neg_add_cancel] at h1
        exact h1
      simp [h, hneg, Rat.neg_neg]

theorem le_rabs_self (x : Rat) : x ≤ rabs x := by
  unfold rabs
  split
  · rename_i h; exact Rat.le_trans (Rat.le_of_lt h) (rat_neg_nonneg_of_nonpos (Rat.le_of_lt h))
  · exact Rat.le_refl

theorem neg_le_rabs_self (x : Rat) : -x ≤ rabs x := by
  rw [← rabs_neg]
  exact le_rabs_self (-x)

theorem rabs_le_iff {x b : Rat} : rabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := rat_neg_le_neg (Rat.le_trans (neg_le_rabs_self x) h)
      rw [Rat.neg_neg] at h1; exact h1
    · exact Rat.le_trans (le_rabs_self x) h
  · intro ⟨h1, h2⟩
    unfold rabs
    split
    · have h3 := rat_neg_le_neg h1
      rw [Rat.neg_neg] at h3; exact h3
    · exact h2

theorem rabs_lt_iff {x b : Rat} : rabs x < b ↔ -b < x ∧ x < b := by
  unfold rabs
  split
  · rename_i h
    constructor
    · intro h1
      constructor
      · have := (Rat.add_lt_add_left (c := x - b)).mpr h1
        have hl : x - b + -x = -b := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm x (-b), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hr : x - b + b = x := by
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [hl, hr] at this; exact this
      · exact rat_lt_trans h (rat_lt_trans (rat_neg_pos_of_neg h) h1)
    · intro ⟨h1, _⟩
      have := (Rat.add_lt_add_left (c := b - x)).mpr h1
      have hl : b - x + -b = -x := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm b (-x), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hr : b - x + x = b := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      rw [hl, hr] at this; exact this
  · rename_i h
    have hge : 0 ≤ x := rat_le_of_not_lt h
    constructor
    · intro h1
      have hb : 0 < b := rat_lt_of_le_of_lt hge h1
      have hnb : -b < 0 := by
        have := (Rat.add_lt_add_left (c := -b)).mpr hb
        rw [Rat.add_zero, Rat.neg_add_cancel] at this; exact this
      exact ⟨rat_lt_of_lt_of_le hnb hge, h1⟩
    · intro ⟨_, h2⟩; exact h2

theorem rabs_add_le (a b : Rat) : rabs (a + b) ≤ rabs a + rabs b := by
  apply rabs_le_iff.mpr
  constructor
  · have h1 := rat_add_le_add (neg_le_rabs_self a) (neg_le_rabs_self b)
    have h2 := rat_neg_le_neg h1
    rw [@Rat.neg_add (-a) (-b), Rat.neg_neg, Rat.neg_neg] at h2
    exact h2
  · exact rat_add_le_add (le_rabs_self a) (le_rabs_self b)

theorem rabs_sub_comm (a b : Rat) : rabs (a - b) = rabs (b - a) := by
  rw [← rabs_neg]
  congr 1
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

theorem rabs_mul (a b : Rat) : rabs (a * b) = rabs a * rabs b := by
  unfold rabs
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hab : ¬ (a * b < 0) := by
      have h1 : 0 < (-a) * (-b) := Rat.mul_pos (rat_neg_pos_of_neg ha) (rat_neg_pos_of_neg hb)
      rw [rat_neg_mul_neg] at h1
      exact fun h2 => Rat.lt_irrefl (rat_lt_trans h1 h2)
    simp [ha, hb, hab, rat_neg_mul_neg]
  · have hge : 0 ≤ b := rat_le_of_not_lt hb
    by_cases hb0 : b = 0
    · subst hb0; simp [ha]
    · have hbpos : 0 < b := (Rat.lt_iff_le_and_ne).mpr ⟨hge, fun h => hb0 h.symm⟩
      have hab : a * b < 0 := by
        have h1 : 0 < (-a) * b := Rat.mul_pos (rat_neg_pos_of_neg ha) hbpos
        rw [Rat.neg_mul] at h1
        have := (Rat.add_lt_add_left (c := a * b)).mpr h1
        rw [Rat.add_zero, Rat.add_neg_cancel] at this; exact this
      simp [ha, hb, hab, Rat.neg_mul]
  · have hge : 0 ≤ a := rat_le_of_not_lt ha
    by_cases ha0 : a = 0
    · subst ha0; simp [hb]
    · have hapos : 0 < a := (Rat.lt_iff_le_and_ne).mpr ⟨hge, fun h => ha0 h.symm⟩
      have hab : a * b < 0 := by
        have h1 : 0 < a * (-b) := Rat.mul_pos hapos (rat_neg_pos_of_neg hb)
        rw [Rat.mul_neg] at h1
        have := (Rat.add_lt_add_left (c := a * b)).mpr h1
        rw [Rat.add_zero, Rat.add_neg_cancel] at this; exact this
      simp [ha, hb, hab, Rat.mul_neg]
  · have ha0 : 0 ≤ a := rat_le_of_not_lt ha
    have hb0 : 0 ≤ b := rat_le_of_not_lt hb
    have hab : ¬ (a * b < 0) := by
      have h1 : 0 ≤ a * b := Rat.mul_nonneg ha0 hb0
      exact fun h2 => Rat.lt_irrefl (rat_lt_of_le_of_lt h1 h2)
    simp [ha, hb, hab]

theorem rabs_sub_triangle (a b c : Rat) : rabs (a - c) ≤ rabs (a - b) + rabs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]
  rw [h]
  exact rabs_add_le (a - b) (b - c)

theorem rabs_eq_zero_iff (a : Rat) : rabs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle : rabs a ≤ 0 := h ▸ Rat.le_refl
    have h1 := rabs_le_iff.mp hle
    rw [Rat.neg_zero] at h1
    exact Rat.le_antisymm h1.2 h1.1
  · intro h; subst h; exact rabs_zero

theorem rat_inv_pos {a : Rat} (h : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := fun he => Rat.lt_irrefl (he ▸ h)
  cases @Rat.le_total a⁻¹ 0 with
  | inl hle =>
    have h1 : a * a⁻¹ ≤ a * 0 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt h)
    rw [Rat.mul_inv_cancel a hne, Rat.mul_zero] at h1
    exact False.elim (Rat.lt_irrefl (rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) h1))
  | inr hge =>
    have hne' : a⁻¹ ≠ 0 := by
      intro he
      have h1 := Rat.mul_inv_cancel a hne
      rw [he, Rat.mul_zero] at h1
      exact absurd h1 (by decide)
    exact (Rat.lt_iff_le_and_ne).mpr ⟨hge, fun he => hne' he.symm⟩

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (rat_inv_pos hb)

theorem rat_half_pos {ε : Rat} (h : 0 < ε) : 0 < ε / 2 :=
  rat_div_pos h (by decide)

theorem rat_mul_left_cancel {a b c : Rat} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun x => a⁻¹ * x) h
  simp only [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul] at h1
  exact h1

theorem rat_add_halves (ε : Rat) : ε / 2 + ε / 2 = ε := by
  apply rat_mul_left_cancel (a := 2) (by decide)
  rw [Rat.mul_add, Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
      Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
    rw [← Rat.intCast_add]
    rfl
  rw [h2, Rat.add_mul, Rat.one_mul]

theorem rat_exists_nat_gt (x : Rat) : ∃ n : Nat, x < (n : Rat) := by
  refine ⟨x.num.natAbs + 1, ?_⟩
  have hden_ge1 : (1 : Int) ≤ (x.den : Int) := by
    have hd : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
    omega
  have h1 : x.num < ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
    have hnum_le : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
    have hpos : (0 : Int) < ((x.num.natAbs + 1 : Nat) : Int) := by omega
    have hmul : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hden_ge1 (Int.le_of_lt hpos)
    omega
  rw [Rat.lt_iff]
  change x.num * ((x.num.natAbs + 1 : Nat) : Rat).den < ((x.num.natAbs + 1 : Nat) : Rat).num * (x.den : Int)
  have hden1 : ((x.num.natAbs + 1 : Nat) : Rat).den = 1 := rfl
  have hnum1 : ((x.num.natAbs + 1 : Nat) : Rat).num = ((x.num.natAbs + 1 : Nat) : Int) := rfl
  rw [hden1, hnum1]
  omega

theorem rat_exists_pos_inv_lt {ε : Rat} (hε : 0 < ε) : ∃ k : Nat, (1 : Rat) / ((k + 1 : Nat) : Rat) < ε := by
  obtain ⟨n, hn⟩ := rat_exists_nat_gt (1 / ε)
  refine ⟨n, ?_⟩
  have hpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
    rw [Rat.lt_iff]
    change (0 : Int) * 1 < ((n + 1 : Nat) : Int) * 1
    omega
  have hlt : 1 / ε < ((n + 1 : Nat) : Rat) := by
    have hle : (n : Rat) < ((n + 1 : Nat) : Rat) := by
      rw [Rat.lt_iff]
      change (n : Int) * 1 < ((n + 1 : Nat) : Int) * 1
      omega
    exact rat_lt_trans hn hle
  have hmul : (1 / ε) * ε < ((n + 1 : Nat) : Rat) * ε :=
    Rat.mul_lt_mul_of_pos_right hlt hε
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel ε (fun h => Rat.lt_irrefl (h ▸ hε))] at hmul
  have hmul2 : ((n + 1 : Nat) : Rat)⁻¹ * 1 < ((n + 1 : Nat) : Rat)⁻¹ * (((n + 1 : Nat) : Rat) * ε) :=
    Rat.mul_lt_mul_of_pos_left hmul (rat_inv_pos hpos)
  rw [Rat.mul_one, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (fun h => Rat.lt_irrefl (h ▸ hpos)),
      Rat.one_mul] at hmul2
  rw [Rat.div_def, Rat.one_mul]
  exact hmul2

end RatAux

/-! ### Cauchy Reals `R` -/

structure CSeq where
  val : Nat → Rat
  cauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → rabs (val m - val n) < ε

def CSeq.equiv (a b : CSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → rabs (a.val n - b.val n) < ε

theorem CSeq.equiv_refl (a : CSeq) : CSeq.equiv a a := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [Rat.sub_self, rabs_zero]; exact hε

theorem CSeq.equiv_symm {a b : CSeq} (h : CSeq.equiv a b) : CSeq.equiv b a := by
  intro ε hε; obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [rabs_sub_comm]; exact hN n hn

theorem CSeq.equiv_trans {a b c : CSeq} (h1 : CSeq.equiv a b) (h2 : CSeq.equiv b c) :
    CSeq.equiv a c := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (rat_half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (rat_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hle1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hle2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have htri := rabs_sub_triangle (a.val n) (b.val n) (c.val n)
  have hsum := rat_add_lt_add (hN1 n hle1) (hN2 n hle2)
  rw [rat_add_halves] at hsum
  exact rat_lt_of_le_of_lt htri hsum

instance CSeq.instSetoid : Setoid CSeq where
  r := CSeq.equiv
  iseqv := ⟨CSeq.equiv_refl, CSeq.equiv_symm, CSeq.equiv_trans⟩

def R : Type := Quotient CSeq.instSetoid

theorem CSeq.bounded (a : CSeq) : ∃ B : Rat, 0 < B ∧ ∀ n : Nat, rabs (a.val n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 (by decide)
  -- Bound the finite prefix 0..N
  have hpref : ∀ k : Nat, ∃ M : Rat, 0 ≤ M ∧ ∀ i : Nat, i ≤ k → rabs (a.val i) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨rabs (a.val 0), rabs_nonneg _, fun i hi => ?_⟩
      have : i = 0 := Nat.le_zero.mp hi
      subst this; exact Rat.le_refl
    | succ k ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      have hnonneg : (0 : Rat) ≤ M + rabs (a.val (k + 1)) := by
        have h := rat_add_le_add hM0 (rabs_nonneg (a.val (k + 1)))
        rw [Rat.add_zero] at h; exact h
      refine ⟨M + rabs (a.val (k + 1)), hnonneg, fun i hi => ?_⟩
      cases Nat.eq_or_lt_of_le hi with
      | inl heq =>
        subst heq
        have h0 := (Rat.add_le_add_right (c := rabs (a.val (k + 1)))).mpr hM0
        rw [Rat.zero_add] at h0; exact h0
      | inr hlt =>
        have h1 := hM i (Nat.le_of_lt_succ hlt)
        have h2 := (Rat.add_le_add_left (c := M)).mpr (rabs_nonneg (a.val (k + 1)))
        rw [Rat.add_zero] at h2
        exact Rat.le_trans h1 h2
  obtain ⟨M, hM0, hM⟩ := hpref N
  refine ⟨M + 1, rat_lt_of_le_of_lt hM0 (by
    have h := (Rat.add_lt_add_left (c := M)).mpr (by decide : (0 : Rat) < 1)
    rw [Rat.add_zero] at h; exact h), fun n => ?_⟩
  by_cases hn : n ≤ N
  · have h1 := hM n hn
    have h2 := (Rat.add_le_add_left (c := M)).mpr (by decide : (0 : Rat) ≤ 1)
    rw [Rat.add_zero] at h2
    exact Rat.le_trans h1 h2
  · have hge : N ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hn)
    have hdiff := Rat.le_of_lt (hN n N hge (Nat.le_refl N))
    have htri := rabs_add_le (a.val n - a.val N) (a.val N)
    have heq : (a.val n - a.val N) + a.val N = a.val n := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [heq] at htri
    exact Rat.le_trans htri (by
      rw [Rat.add_comm M 1]
      exact rat_add_le_add hdiff (hM N (Nat.le_refl N)))

def CSeq.const (q : Rat) : CSeq where
  val := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Rat.sub_self, rabs_zero]; exact hε⟩

def CSeq.neg (a : CSeq) : CSeq where
  val := fun n => -(a.val n)
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have h : -a.val m - -a.val n = -(a.val m - a.val n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, @Rat.neg_add (a.val m) (-a.val n)]
    rw [h, rabs_neg]; exact hN m n hm hn

def CSeq.add (a b : CSeq) : CSeq where
  val := fun n => a.val n + b.val n
  cauchy := fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) (rat_half_pos hε)
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 2) (rat_half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h : (a.val m + b.val m) - (a.val n + b.val n) = (a.val m - a.val n) + (b.val m - b.val n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, @Rat.neg_add (a.val n) (b.val n),
          Rat.add_assoc, ← Rat.add_assoc (b.val m), Rat.add_comm (b.val m) (-a.val n),
          Rat.add_assoc, ← Rat.add_assoc (a.val m)]
    rw [h]
    have htri := rabs_add_le (a.val m - a.val n) (b.val m - b.val n)
    have hsum := rat_add_lt_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [rat_add_halves] at hsum
    exact rat_lt_of_le_of_lt htri hsum

def CSeq.mul (a b : CSeq) : CSeq where
  val := fun n => a.val n * b.val n
  cauchy := fun ε hε => by
    obtain ⟨Ba, hBa0, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb0, hBb⟩ := b.bounded
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / (2 * Bb)) (rat_div_pos hε (Rat.mul_pos (by decide) hBb0))
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / (2 * Ba)) (rat_div_pos hε (Rat.mul_pos (by decide) hBa0))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h : a.val m * b.val m - a.val n * b.val n =
        (a.val m - a.val n) * b.val m + a.val n * (b.val m - b.val n) := by
      rw [rat_sub_mul, rat_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-(a.val n * b.val m)), Rat.neg_add_cancel, Rat.zero_add]
    rw [h]
    have htri := rabs_add_le ((a.val m - a.val n) * b.val m) (a.val n * (b.val m - b.val n))
    rw [rabs_mul, rabs_mul] at htri
    have ht1 : rabs (a.val m - a.val n) * rabs (b.val m) < ε / 2 := by
      have hlt := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h1 : rabs (a.val m - a.val n) * rabs (b.val m) ≤ rabs (a.val m - a.val n) * Bb :=
        Rat.mul_le_mul_of_nonneg_left (hBb m) (rabs_nonneg _)
      have h2 : rabs (a.val m - a.val n) * Bb < (ε / (2 * Bb)) * Bb :=
        Rat.mul_lt_mul_of_pos_right hlt hBb0
      have h3 : (ε / (2 * Bb)) * Bb = ε / 2 := by
        apply rat_mul_left_cancel (a := 2) (by decide)
        rw [← Rat.mul_assoc, Rat.mul_comm 2 (ε / (2 * Bb)), Rat.mul_assoc,
            Rat.div_def, Rat.mul_assoc,
            Rat.inv_mul_cancel (2 * Bb) (fun h0 => Rat.lt_irrefl (h0 ▸ Rat.mul_pos (by decide) hBb0)),
            Rat.mul_one, Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      rw [h3] at h2
      exact rat_lt_of_le_of_lt h1 h2
    have ht2 : rabs (a.val n) * rabs (b.val m - b.val n) < ε / 2 := by
      have hlt := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have h1 : rabs (a.val n) * rabs (b.val m - b.val n) ≤ Ba * rabs (b.val m - b.val n) :=
        Rat.mul_le_mul_of_nonneg_right (hBa n) (rabs_nonneg _)
      have h2 : Ba * rabs (b.val m - b.val n) < Ba * (ε / (2 * Ba)) :=
        Rat.mul_lt_mul_of_pos_left hlt hBa0
      have h3 : Ba * (ε / (2 * Ba)) = ε / 2 := by
        rw [Rat.mul_comm]
        apply rat_mul_left_cancel (a := 2) (by decide)
        rw [← Rat.mul_assoc, Rat.mul_comm 2 (ε / (2 * Ba)), Rat.mul_assoc,
            Rat.div_def, Rat.mul_assoc,
            Rat.inv_mul_cancel (2 * Ba) (fun h0 => Rat.lt_irrefl (h0 ▸ Rat.mul_pos (by decide) hBa0)),
            Rat.mul_one, Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      rw [h3] at h2
      exact rat_lt_of_le_of_lt h1 h2
    have hsum := rat_add_lt_add ht1 ht2
    rw [rat_add_halves] at hsum
    exact rat_lt_of_le_of_lt htri hsum

def R.ofRat (q : Rat) : R := Quotient.mk CSeq.instSetoid (CSeq.const q)

instance : Zero R := ⟨R.ofRat 0⟩
instance : One R := ⟨R.ofRat 1⟩
instance (n : Nat) : OfNat R n := ⟨R.ofRat (n : Rat)⟩

def R.neg : R → R :=
  Quotient.lift (fun a => Quotient.mk CSeq.instSetoid (CSeq.neg a)) (by
    intro a b hab
    apply Quotient.sound
    intro ε hε
    obtain ⟨N, hN⟩ := hab ε hε
    refine ⟨N, fun n hn => ?_⟩
    change rabs (-a.val n - -b.val n) < ε
    have h : -a.val n - -b.val n = -(a.val n - b.val n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, @Rat.neg_add (a.val n) (-b.val n)]
    rw [h, rabs_neg]; exact hN n hn)

def R.add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk CSeq.instSetoid (CSeq.add a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    intro ε hε
    obtain ⟨N1, hN1⟩ := ha (ε / 2) (rat_half_pos hε)
    obtain ⟨N2, hN2⟩ := hb (ε / 2) (rat_half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    change rabs ((a1.val n + b1.val n) - (a2.val n + b2.val n)) < ε
    have h : (a1.val n + b1.val n) - (a2.val n + b2.val n) =
        (a1.val n - a2.val n) + (b1.val n - b2.val n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, @Rat.neg_add (a2.val n) (b2.val n),
          Rat.add_assoc, ← Rat.add_assoc (b1.val n), Rat.add_comm (b1.val n) (-a2.val n),
          Rat.add_assoc, ← Rat.add_assoc (a1.val n)]
    rw [h]
    have htri := rabs_add_le (a1.val n - a2.val n) (b1.val n - b2.val n)
    have hsum := rat_add_lt_add
      (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [rat_add_halves] at hsum
    exact rat_lt_of_le_of_lt htri hsum)

def R.mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk CSeq.instSetoid (CSeq.mul a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    intro ε hε
    obtain ⟨Ba, hBa0, hBa⟩ := a2.bounded
    obtain ⟨Bb, hBb0, hBb⟩ := b1.bounded
    obtain ⟨N1, hN1⟩ := ha (ε / (2 * Bb)) (rat_div_pos hε (Rat.mul_pos (by decide) hBb0))
    obtain ⟨N2, hN2⟩ := hb (ε / (2 * Ba)) (rat_div_pos hε (Rat.mul_pos (by decide) hBa0))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    change rabs (a1.val n * b1.val n - a2.val n * b2.val n) < ε
    have h : a1.val n * b1.val n - a2.val n * b2.val n =
        (a1.val n - a2.val n) * b1.val n + a2.val n * (b1.val n - b2.val n) := by
      rw [rat_sub_mul, rat_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-(a2.val n * b1.val n)), Rat.neg_add_cancel, Rat.zero_add]
    rw [h]
    have htri := rabs_add_le ((a1.val n - a2.val n) * b1.val n) (a2.val n * (b1.val n - b2.val n))
    rw [rabs_mul, rabs_mul] at htri
    have ht1 : rabs (a1.val n - a2.val n) * rabs (b1.val n) < ε / 2 := by
      have hlt := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h1 : rabs (a1.val n - a2.val n) * rabs (b1.val n) ≤ rabs (a1.val n - a2.val n) * Bb :=
        Rat.mul_le_mul_of_nonneg_left (hBb n) (rabs_nonneg _)
      have h2 : rabs (a1.val n - a2.val n) * Bb < (ε / (2 * Bb)) * Bb :=
        Rat.mul_lt_mul_of_pos_right hlt hBb0
      have h3 : (ε / (2 * Bb)) * Bb = ε / 2 := by
        apply rat_mul_left_cancel (a := 2) (by decide)
        rw [← Rat.mul_assoc, Rat.mul_comm 2 (ε / (2 * Bb)), Rat.mul_assoc,
            Rat.div_def, Rat.mul_assoc,
            Rat.inv_mul_cancel (2 * Bb) (fun h0 => Rat.lt_irrefl (h0 ▸ Rat.mul_pos (by decide) hBb0)),
            Rat.mul_one, Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      rw [h3] at h2
      exact rat_lt_of_le_of_lt h1 h2
    have ht2 : rabs (a2.val n) * rabs (b1.val n - b2.val n) < ε / 2 := by
      have hlt := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have h1 : rabs (a2.val n) * rabs (b1.val n - b2.val n) ≤ Ba * rabs (b1.val n - b2.val n) :=
        Rat.mul_le_mul_of_nonneg_right (hBa n) (rabs_nonneg _)
      have h2 : Ba * rabs (b1.val n - b2.val n) < Ba * (ε / (2 * Ba)) :=
        Rat.mul_lt_mul_of_pos_left hlt hBa0
      have h3 : Ba * (ε / (2 * Ba)) = ε / 2 := by
        rw [Rat.mul_comm]
        apply rat_mul_left_cancel (a := 2) (by decide)
        rw [← Rat.mul_assoc, Rat.mul_comm 2 (ε / (2 * Ba)), Rat.mul_assoc,
            Rat.div_def, Rat.mul_assoc,
            Rat.inv_mul_cancel (2 * Ba) (fun h0 => Rat.lt_irrefl (h0 ▸ Rat.mul_pos (by decide) hBa0)),
            Rat.mul_one, Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      rw [h3] at h2
      exact rat_lt_of_le_of_lt h1 h2
    have hsum := rat_add_lt_add ht1 ht2
    rw [rat_add_halves] at hsum
    exact rat_lt_of_le_of_lt htri hsum)

instance : Neg R := ⟨R.neg⟩
instance : Add R := ⟨R.add⟩
instance : Sub R := ⟨fun a b => R.add a (R.neg b)⟩
instance : Mul R := ⟨R.mul⟩

theorem R.add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((a.val n + b.val n) - (b.val n + a.val n)) < ε
  rw [Rat.add_comm (a.val n) (b.val n), Rat.sub_self, rabs_zero]; exact hε

theorem R.add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((a.val n + b.val n + c.val n) - (a.val n + (b.val n + c.val n))) < ε
  rw [Rat.add_assoc, Rat.sub_self, rabs_zero]; exact hε

theorem R.zero_add (a : R) : (0 : R) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((0 + a.val n) - a.val n) < ε
  rw [Rat.zero_add, Rat.sub_self, rabs_zero]; exact hε

theorem R.add_zero (a : R) : a + (0 : R) = a := by
  rw [R.add_comm, R.zero_add]

theorem R.neg_add_cancel (a : R) : -a + a = (0 : R) := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((-a.val n + a.val n) - 0) < ε
  rw [Rat.neg_add_cancel, Rat.sub_self, rabs_zero]; exact hε

theorem R.add_neg_cancel (a : R) : a + -a = (0 : R) := by
  rw [R.add_comm, R.neg_add_cancel]

theorem R.sub_eq_add_neg (a b : R) : a - b = a + -b := rfl

theorem R.sub_self (a : R) : a - a = (0 : R) := R.add_neg_cancel a

theorem R.mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((a.val n * b.val n) - (b.val n * a.val n)) < ε
  rw [Rat.mul_comm (a.val n) (b.val n), Rat.sub_self, rabs_zero]; exact hε

theorem R.mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((a.val n * b.val n * c.val n) - (a.val n * (b.val n * c.val n))) < ε
  rw [Rat.mul_assoc, Rat.sub_self, rabs_zero]; exact hε

theorem R.one_mul (a : R) : (1 : R) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((1 * a.val n) - a.val n) < ε
  rw [Rat.one_mul, Rat.sub_self, rabs_zero]; exact hε

theorem R.mul_one (a : R) : a * (1 : R) = a := by
  rw [R.mul_comm, R.one_mul]

theorem R.mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change rabs ((a.val n * (b.val n + c.val n)) - (a.val n * b.val n + a.val n * c.val n)) < ε
  rw [Rat.mul_add, Rat.sub_self, rabs_zero]; exact hε

theorem R.add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem R.zero_mul (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + (0 : R) * a = (0 : R) * a := by
    rw [← R.add_mul, R.zero_add]
  have h2 := congrArg (fun x => x + -((0 : R) * a)) h
  simp only [R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
  exact h2

theorem R.mul_zero (a : R) : a * (0 : R) = 0 := by
  rw [R.mul_comm, R.zero_mul]

theorem R.neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + -a = 0 := R.neg_add_cancel (-a)
  have h2 := congrArg (fun x => x + a) h
  rw [R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at h2
  exact h2

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [R.add_assoc, ← R.add_assoc b (-a) (-b), R.add_comm b (-a),
        R.add_assoc (-a) b (-b), R.add_neg_cancel, R.add_zero, R.add_neg_cancel]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, R.add_zero] at h2
  exact h2.symm

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← R.add_mul, R.neg_add_cancel, R.zero_mul]
  have h2 := congrArg (fun x => x + -(a * b)) h
  rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.zero_add] at h2
  exact h2

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [R.sub_eq_add_neg, R.add_mul, R.neg_mul, ← R.sub_eq_add_neg]

theorem R.mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, ← R.sub_eq_add_neg]

theorem R.ofRat_add (p q : Rat) : R.ofRat (p + q) = R.ofRat p + R.ofRat q := rfl
theorem R.ofRat_mul (p q : Rat) : R.ofRat (p * q) = R.ofRat p * R.ofRat q := rfl
theorem R.ofRat_neg (p : Rat) : R.ofRat (-p) = -(R.ofRat p) := rfl
theorem R.ofRat_sub (p q : Rat) : R.ofRat (p - q) = R.ofRat p - R.ofRat q := by
  rw [Rat.sub_eq_add_neg, R.ofRat_add, R.ofRat_neg, ← R.sub_eq_add_neg]

theorem R.zero_ne_one : (0 : R) ≠ (1 : R) := by
  intro h
  have heq : CSeq.equiv (CSeq.const 0) (CSeq.const 1) := Quotient.exact h
  have hhalf : (0 : Rat) < 1 / 2 := rat_half_pos (by decide : (0 : Rat) < 1)
  obtain ⟨N, hN⟩ := heq (1 / 2) hhalf
  have hlt := hN N (Nat.le_refl N)
  change rabs ((0 : Rat) - 1) < 1 / 2 at hlt
  have h1 : rabs ((0 : Rat) - 1) = 1 := by
    rw [Rat.sub_eq_add_neg, Rat.zero_add, rabs_neg, rabs_one]
  rw [h1] at hlt
  have hlt2 : (1 : Rat) / 2 < 1 := by
    have h2 := (Rat.add_lt_add_left (c := (1 : Rat) / 2)).mpr hhalf
    rw [Rat.add_zero, rat_add_halves] at h2; exact h2
  exact Rat.lt_irrefl (rat_lt_trans hlt hlt2)

/-! ### Multiplicative Inverse on `R` -/

noncomputable def R.rep (x : R) : CSeq := Classical.choose (Quotient.exists_rep x)
theorem R.rep_eq (x : R) : Quotient.mk CSeq.instSetoid (R.rep x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

theorem CSeq.bounded_away_of_not_equiv_zero {a : CSeq} (h : ¬ CSeq.equiv a (CSeq.const 0)) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ rabs (a.val n) := by
  have hnot : ∃ ε : Rat, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ rabs (a.val n - 0) < ε := by
    apply Classical.byContradiction
    intro hall
    apply h
    intro ε hε
    apply Classical.byContradiction
    intro hno
    apply hall
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hno2
    apply hno
    refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact hno2 ⟨n, hn, hlt⟩
  obtain ⟨ε, hε, hbig⟩ := hnot
  obtain ⟨N0, hN0⟩ := a.cauchy (ε / 2) (rat_half_pos hε)
  obtain ⟨m, hm, hmbig⟩ := hbig N0
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at hmbig
  have hmge : ε ≤ rabs (a.val m) := rat_le_of_not_lt hmbig
  refine ⟨ε / 2, rat_half_pos hε, N0, fun n hn => ?_⟩
  have hdiff := Rat.le_of_lt (hN0 m n hm hn)
  have htri := rabs_add_le (a.val m - a.val n) (a.val n)
  have heq : (a.val m - a.val n) + a.val n = a.val m := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [heq] at htri
  have hle := Rat.le_trans hmge htri
  have h2 := Rat.le_trans hle ((Rat.add_le_add_right (c := rabs (a.val n))).mpr hdiff)
  have h2' : ε / 2 + ε / 2 ≤ ε / 2 + rabs (a.val n) := by
    rw [rat_add_halves]; exact h2
  exact (Rat.add_le_add_left (c := ε / 2)).mp h2'

noncomputable def CSeq.inv_aux (a : CSeq) (h : ¬ CSeq.equiv a (CSeq.const 0)) : CSeq := by
  have hbd := CSeq.bounded_away_of_not_equiv_zero h
  let δ := Classical.choose hbd
  have hδ : 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ rabs (a.val n) := Classical.choose_spec hbd
  let N0 := Classical.choose hδ.2
  have hN0 : ∀ n : Nat, N0 ≤ n → δ ≤ rabs (a.val n) := Classical.choose_spec hδ.2
  refine ⟨fun n => if N0 ≤ n then (a.val n)⁻¹ else 0, ?_⟩
  intro ε hε
  obtain ⟨N1, hN1⟩ := a.cauchy (ε * (δ * δ)) (Rat.mul_pos hε (Rat.mul_pos hδ.1 hδ.1))
  refine ⟨max N0 N1, fun m n hm hn => ?_⟩
  have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  simp only [hm0, hn0, ↓reduceIte]
  have ham : a.val m ≠ 0 := by
    intro h0; have := hN0 m hm0; rw [h0, rabs_zero] at this
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hδ.1 this)
  have han : a.val n ≠ 0 := by
    intro h0; have := hN0 n hn0; rw [h0, rabs_zero] at this
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hδ.1 this)
  have hdiff_eq : (a.val m)⁻¹ - (a.val n)⁻¹ = (a.val n - a.val m) * ((a.val m)⁻¹ * (a.val n)⁻¹) := by
    rw [rat_sub_mul, ← Rat.mul_assoc, Rat.mul_comm (a.val n) (a.val m)⁻¹, Rat.mul_assoc,
        Rat.mul_inv_cancel (a.val n) han, Rat.mul_one, ← Rat.mul_assoc,
        Rat.mul_inv_cancel (a.val m) ham, Rat.one_mul]
  rw [hdiff_eq, rabs_mul, rabs_mul]
  have hinv_le : ∀ x : Rat, δ ≤ rabs x → rabs x⁻¹ ≤ δ⁻¹ := by
    intro x hx
    have hxne : x ≠ 0 := by
      intro h0; rw [h0, rabs_zero] at hx
      exact Rat.lt_irrefl (rat_lt_of_lt_of_le hδ.1 hx)
    have hrabs_inv : rabs x * rabs x⁻¹ = 1 := by
      rw [← rabs_mul, Rat.mul_inv_cancel x hxne, rabs_one]
    have h1 : δ * rabs x⁻¹ ≤ rabs x * rabs x⁻¹ :=
      Rat.mul_le_mul_of_nonneg_right hx (rabs_nonneg _)
    rw [hrabs_inv] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (rat_inv_pos hδ.1))
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel δ (fun h0 => Rat.lt_irrefl (h0 ▸ hδ.1)),
        Rat.one_mul, Rat.mul_one] at h2
    exact h2
  have him : rabs (a.val m)⁻¹ ≤ δ⁻¹ := hinv_le _ (hN0 m hm0)
  have hin : rabs (a.val n)⁻¹ ≤ δ⁻¹ := hinv_le _ (hN0 n hn0)
  have hprod : rabs (a.val m)⁻¹ * rabs (a.val n)⁻¹ ≤ δ⁻¹ * δ⁻¹ :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hin (rabs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_right him (Rat.le_of_lt (rat_inv_pos hδ.1)))
  have h1 : rabs (a.val n - a.val m) * (rabs (a.val m)⁻¹ * rabs (a.val n)⁻¹) ≤
      rabs (a.val n - a.val m) * (δ⁻¹ * δ⁻¹) :=
    Rat.mul_le_mul_of_nonneg_left hprod (rabs_nonneg _)
  have h2 : rabs (a.val n - a.val m) * (δ⁻¹ * δ⁻¹) < (ε * (δ * δ)) * (δ⁻¹ * δ⁻¹) :=
    Rat.mul_lt_mul_of_pos_right (hN1 n m hn1 hm1) (Rat.mul_pos (rat_inv_pos hδ.1) (rat_inv_pos hδ.1))
  have h3 : (ε * (δ * δ)) * (δ⁻¹ * δ⁻¹) = ε := by
    have hδne : δ ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hδ.1)
    rw [Rat.mul_assoc, Rat.mul_assoc δ δ, ← Rat.mul_assoc δ δ⁻¹ δ⁻¹,
        Rat.mul_inv_cancel δ hδne, Rat.one_mul, Rat.mul_inv_cancel δ hδne, Rat.mul_one]
  rw [h3] at h2
  exact rat_lt_of_le_of_lt h1 h2

noncomputable def R.inv (x : R) : R :=
  @dite _ (x = 0) (Classical.propDecidable _)
    (fun _ => 0)
    (fun hx =>
      let a := R.rep x
      have ha : ¬ CSeq.equiv a (CSeq.const 0) := by
        intro heq; apply hx; rw [← R.rep_eq x]; exact Quotient.sound heq
      Quotient.mk CSeq.instSetoid (CSeq.inv_aux a ha))

noncomputable instance : Inv R := ⟨R.inv⟩
noncomputable instance : Div R := ⟨fun a b => a * b⁻¹⟩

theorem R.mul_inv_cancel {x : R} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  have hinv_eq : x⁻¹ =
      let a := R.rep x
      have ha : ¬ CSeq.equiv a (CSeq.const 0) := by
        intro heq; apply hx; rw [← R.rep_eq x]; exact Quotient.sound heq
      (Quotient.mk CSeq.instSetoid (CSeq.inv_aux a ha) : R) := by
    change R.inv x = _
    unfold R.inv
    exact dite_eq_right (fun h => False.elim (hx h))
  rw [hinv_eq]
  let a := R.rep x
  have ha : ¬ CSeq.equiv a (CSeq.const 0) := by
    intro heq; apply hx; rw [← R.rep_eq x]; exact Quotient.sound heq
  have hx_eq : x = Quotient.mk CSeq.instSetoid a := (R.rep_eq x).symm
  let y : R := Quotient.mk CSeq.instSetoid (CSeq.inv_aux a ha)
  have hmul_eq : x * y =
      Quotient.mk CSeq.instSetoid (CSeq.mul a (CSeq.inv_aux a ha)) := by
    rw [hx_eq]; rfl
  rw [hmul_eq]
  apply Quotient.sound
  intro ε hε
  have hbd := CSeq.bounded_away_of_not_equiv_zero ha
  let δ := Classical.choose hbd
  have hδ : 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ rabs (a.val n) := Classical.choose_spec hbd
  let N0 := Classical.choose hδ.2
  have hN0 : ∀ n : Nat, N0 ≤ n → δ ≤ rabs (a.val n) := Classical.choose_spec hδ.2
  refine ⟨N0, fun n hn => ?_⟩
  change rabs (a.val n * (if N0 ≤ n then (a.val n)⁻¹ else 0) - 1) < ε
  simp only [hn, ↓reduceIte]
  have han : a.val n ≠ 0 := by
    intro h0; have := hN0 n hn; rw [h0, rabs_zero] at this
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hδ.1 this)
  rw [Rat.mul_inv_cancel (a.val n) han, Rat.sub_self, rabs_zero]
  exact hε

theorem R.inv_mul_cancel {x : R} (hx : x ≠ 0) : x⁻¹ * x = 1 := by
  rw [R.mul_comm, R.mul_inv_cancel hx]

theorem R.div_def (a b : R) : a / b = a * b⁻¹ := rfl

/-! ### Order on `R` -/

def CSeq.le (a b : CSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.val n ≤ b.val n + ε

theorem CSeq.le_respect {a1 b1 a2 b2 : CSeq} (ha : CSeq.equiv a1 a2) (hb : CSeq.equiv b1 b2) :
    CSeq.le a1 b1 = CSeq.le a2 b2 := by
  apply propext
  have imp : ∀ {x1 y1 x2 y2 : CSeq}, CSeq.equiv x1 x2 → CSeq.equiv y1 y2 →
      CSeq.le x1 y1 → CSeq.le x2 y2 := by
    intro x1 y1 x2 y2 hx hy hle ε hε
    have h3 : (0 : Rat) < ε / 3 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := hx (ε / 3) h3
    obtain ⟨N2, hN2⟩ := hy (ε / 3) h3
    obtain ⟨N3, hN3⟩ := hle (ε / 3) h3
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have h1 := (rabs_lt_iff.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))).1
    have h2 := (rabs_lt_iff.mp (hN2 n (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) hn)))).2
    have h3' := hN3 n (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) hn))
    -- x2 ≤ x1 + ε/3, x1 ≤ y1 + ε/3, y1 ≤ y2 + ε/3
    have hx2 : x2.val n ≤ x1.val n + ε / 3 := by
      have := (Rat.add_lt_add_left (c := x2.val n + ε / 3)).mpr h1
      have hl : x2.val n + ε / 3 + -(ε / 3) = x2.val n := by
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hr : x2.val n + ε / 3 + (x1.val n - x2.val n) = x1.val n + ε / 3 := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm (x1.val n) (-x2.val n), Rat.add_comm (x2.val n) (ε / 3),
            Rat.add_assoc (ε / 3), ← Rat.add_assoc (x2.val n), Rat.add_neg_cancel, Rat.zero_add,
            Rat.add_comm]
      rw [hl, hr] at this; exact Rat.le_of_lt this
    have hy1 : y1.val n ≤ y2.val n + ε / 3 := by
      have := (Rat.add_lt_add_left (c := y2.val n)).mpr h2
      have hl : y2.val n + (y1.val n - y2.val n) = y1.val n := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm (y1.val n), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hl] at this; exact Rat.le_of_lt this
    have hsum1 : x2.val n ≤ (y1.val n + ε / 3) + ε / 3 :=
      Rat.le_trans hx2 ((Rat.add_le_add_right (c := ε / 3)).mpr h3')
    have hsum2 : x2.val n ≤ ((y2.val n + ε / 3) + ε / 3) + ε / 3 :=
      Rat.le_trans hsum1 ((Rat.add_le_add_right (c := ε / 3)).mpr
        ((Rat.add_le_add_right (c := ε / 3)).mpr hy1))
    have hthirds : ε / 3 + ε / 3 + ε / 3 = ε := by
      apply rat_mul_left_cancel (a := 3) (by decide)
      rw [Rat.mul_add, Rat.mul_add, Rat.div_def, Rat.mul_comm ε 3⁻¹, ← Rat.mul_assoc,
          Rat.mul_inv_cancel 3 (by decide), Rat.one_mul]
      have h3eq : (3 : Rat) = 1 + 1 + 1 := by
        change ((3 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add, ← Rat.intCast_add]; rfl
      rw [h3eq, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc (ε / 3) (ε / 3) (ε / 3), hthirds] at hsum2
    exact hsum2
  exact ⟨imp ha hb, imp (CSeq.equiv_symm ha) (CSeq.equiv_symm hb)⟩

def R.le : R → R → Prop :=
  Quotient.lift₂ CSeq.le (fun _ _ _ _ ha hb => CSeq.le_respect ha hb)

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem R.le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  have h := (Rat.add_le_add_left (c := a.val n)).mpr (Rat.le_of_lt hε)
  rw [Rat.add_zero] at h; exact h

theorem R.le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (rat_half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (rat_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h := Rat.le_trans ha ((Rat.add_le_add_right (c := ε / 2)).mpr hb)
  rw [Rat.add_assoc, rat_add_halves] at h; exact h

theorem R.le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (rat_half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (rat_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hhalf_lt : ε / 2 < ε := by
    have h := (Rat.add_lt_add_left (c := ε / 2)).mpr (rat_half_pos hε)
    rw [Rat.add_zero, rat_add_halves] at h; exact h
  apply rabs_lt_iff.mpr
  constructor
  · have hsub : -(ε / 2) ≤ a.val n - b.val n := by
      have h' := (Rat.add_le_add_right (c := -(b.val n) + -(ε / 2))).mpr hb
      have hl : b.val n + (-b.val n + -(ε / 2)) = -(ε / 2) := by
        rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hr : a.val n + ε / 2 + (-b.val n + -(ε / 2)) = a.val n - b.val n := by
        rw [Rat.add_comm (-b.val n) (-(ε / 2)), ← Rat.add_assoc, Rat.add_assoc (a.val n),
            Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
      rw [hl, hr] at h'; exact h'
    have hneg : -ε < -(ε / 2) := by
      have h' := (Rat.add_lt_add_left (c := -ε + -(ε / 2))).mpr hhalf_lt
      have hl : -ε + -(ε / 2) + ε / 2 = -ε := by
        rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      have hr : -ε + -(ε / 2) + ε = -(ε / 2) := by
        rw [Rat.add_comm (-ε) (-(ε / 2)), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      rw [hl, hr] at h'; exact h'
    exact rat_lt_of_lt_of_le hneg hsub
  · have hsub : a.val n - b.val n ≤ ε / 2 := by
      have h' := (Rat.add_le_add_right (c := -b.val n)).mpr ha
      have hr : b.val n + ε / 2 + -b.val n = ε / 2 := by
        rw [Rat.add_comm (b.val n) (ε / 2), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [← Rat.sub_eq_add_neg, hr] at h'; exact h'
    exact rat_lt_of_le_of_lt hsub hhalf_lt

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  by_cases h : CSeq.le a b
  · exact Or.inl h
  · right
    have hnot : ∃ ε0 : Rat, 0 < ε0 ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (a.val n ≤ b.val n + ε0) := by
      apply Classical.byContradiction; intro hall; apply h; intro ε hε
      apply Classical.byContradiction; intro hno; apply hall
      refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro hno2; apply hno
      refine ⟨N, fun n hn => Classical.byContradiction fun hlt => hno2 ⟨n, hn, hlt⟩⟩
    obtain ⟨ε0, hε0, hbig⟩ := hnot
    intro ε hε
    obtain ⟨Na, hNa⟩ := a.cauchy (ε0 / 2) (rat_half_pos hε0)
    obtain ⟨Nb, hNb⟩ := b.cauchy (ε0 / 2) (rat_half_pos hε0)
    let N := max Na Nb
    obtain ⟨m, hm, hmbig⟩ := hbig N
    have hmlt : b.val m + ε0 < a.val m := rat_lt_of_not_le hmbig
    refine ⟨N, fun n hn => ?_⟩
    have ha := (rabs_lt_iff.mp (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm)
      (Nat.le_trans (Nat.le_max_left _ _) hn))).2
    have hb := (rabs_lt_iff.mp (hNb n m (Nat.le_trans (Nat.le_max_right _ _) hn)
      (Nat.le_trans (Nat.le_max_right _ _) hm))).2
    -- b_n < b_m + ε0/2, a_m < a_n + ε0/2, b_m + ε0 < a_m => b_n < a_n < a_n + ε
    have hbn : b.val n < b.val m + ε0 / 2 := by
      have := (Rat.add_lt_add_left (c := b.val m)).mpr hb
      have hl : b.val m + (b.val n - b.val m) = b.val n := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm (b.val n), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hl] at this; exact this
    have ham : a.val m < a.val n + ε0 / 2 := by
      have := (Rat.add_lt_add_left (c := a.val n)).mpr ha
      have hl : a.val n + (a.val m - a.val n) = a.val m := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm (a.val m), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hl] at this; exact this
    have hchain : b.val n + ε0 / 2 < a.val n + ε0 / 2 := by
      have h1 : b.val n + ε0 / 2 < (b.val m + ε0 / 2) + ε0 / 2 :=
        (Rat.add_lt_add_right (c := ε0 / 2)).mpr hbn
      rw [Rat.add_assoc, rat_add_halves] at h1
      exact rat_lt_trans h1 (rat_lt_trans hmlt ham)
    have hba : b.val n < a.val n := (Rat.add_lt_add_right (c := ε0 / 2)).mp hchain
    have hane : a.val n < a.val n + ε := by
      have := (Rat.add_lt_add_left (c := a.val n)).mpr hε
      rw [Rat.add_zero] at this; exact this
    exact Rat.le_of_lt (rat_lt_trans hba hane)

theorem R.le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1
theorem R.ne_of_lt {a b : R} (h : a < b) : a ≠ b := h.2
theorem R.lt_irrefl (a : R) : ¬ (a < a) := fun h => h.2 rfl

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨R.le_trans h1.1 h2.1, fun heq => h1.2 (R.le_antisymm h1.1 (heq ▸ h2.1))⟩

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨R.le_trans h1 h2.1, fun heq => h2.2 (R.le_antisymm h2.1 (heq ▸ h1))⟩

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨R.le_trans h1.1 h2, fun heq => h1.2 (R.le_antisymm h1.1 (heq ▸ h2))⟩

theorem R.not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => h.2 (R.le_antisymm h.1 hba)

theorem R.lt_of_not_le {a b : R} (h : ¬ (a ≤ b)) : b < a :=
  match R.le_total a b with
  | Or.inl hab => False.elim (h hab)
  | Or.inr hba => ⟨hba, fun heq => h (heq ▸ R.le_refl a)⟩

theorem R.le_of_not_lt {a b : R} (h : ¬ (a < b)) : b ≤ a := by
  cases R.le_total b a with
  | inl hba => exact hba
  | inr hab =>
    by_cases heq : a = b
    · exact heq ▸ R.le_refl b
    · exact False.elim (h ⟨hab, heq⟩)

theorem R.add_le_add_left {a b : R} (c : R) (h : a ≤ b) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  change c.val n + a.val n ≤ c.val n + b.val n + ε
  rw [Rat.add_assoc]
  exact (Rat.add_le_add_left (c := c.val n)).mpr (hN n hn)

theorem R.add_le_add_right {a b : R} (c : R) (h : a ≤ b) : a + c ≤ b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_le_add_left c h

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right c h1) (R.add_le_add_left b h2)

theorem R.add_lt_add_left {a b : R} (c : R) (h : a < b) : c + a < c + b := by
  refine ⟨R.add_le_add_left c h.1, fun heq => h.2 ?_⟩
  have := congrArg (fun x => -c + x) heq
  simp only [← R.add_assoc, R.neg_add_cancel, R.zero_add] at this
  exact this

theorem R.add_lt_add_right {a b : R} (c : R) (h : a < b) : a + c < b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_lt_add_left c h

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  R.lt_trans (R.add_lt_add_right c h1) (R.add_lt_add_left b h2)

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_left (-a + -b) h
  have hl : -a + -b + a = -b := by
    rw [R.add_comm (-a) (-b), R.add_assoc, R.neg_add_cancel, R.add_zero]
  have hr : -a + -b + b = -a := by
    rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [hl, hr] at h1; exact h1

theorem R.sub_nonneg {a b : R} : (0 : R) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := R.add_le_add_right b h
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
    exact h1
  · intro h
    have h1 := R.add_le_add_right (-b) h
    rw [R.add_neg_cancel, ← R.sub_eq_add_neg] at h1
    exact h1

theorem R.sub_pos {a b : R} : (0 : R) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := R.add_lt_add_right b h
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
    exact h1
  · intro h
    have h1 := R.add_lt_add_right (-b) h
    rw [R.add_neg_cancel, ← R.sub_eq_add_neg] at h1
    exact h1

theorem R.mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  intro ε hε
  obtain ⟨Ba, hBa0, hBa⟩ := a.bounded
  obtain ⟨Bb, hBb0, hBb⟩ := b.bounded
  let B := Ba + Bb + 1
  have hB0 : (0 : Rat) < B := by
    have h1 : (0 : Rat) < Ba + Bb := by
      have h := rat_add_lt_add hBa0 hBb0; rw [Rat.add_zero] at h; exact h
    have h2 : (0 : Rat) < 1 := by decide
    have h3 := rat_add_lt_add h1 h2; rw [Rat.add_zero] at h3; exact h3
  have hBa_le : Ba ≤ B := by
    have h1 : Ba ≤ Ba + Bb := by
      have := (Rat.add_le_add_left (c := Ba)).mpr (Rat.le_of_lt hBb0)
      rw [Rat.add_zero] at this; exact this
    have h2 : Ba + Bb ≤ Ba + Bb + 1 := by
      have := (Rat.add_le_add_left (c := Ba + Bb)).mpr (by decide : (0 : Rat) ≤ 1)
      rw [Rat.add_zero] at this; exact this
    exact Rat.le_trans h1 h2
  have hBb_le : Bb ≤ B := by
    have h1 : Bb ≤ Ba + Bb := by
      have := (Rat.add_le_add_right (c := Bb)).mpr (Rat.le_of_lt hBa0)
      rw [Rat.zero_add] at this; exact this
    have h2 : Ba + Bb ≤ Ba + Bb + 1 := by
      have := (Rat.add_le_add_left (c := Ba + Bb)).mpr (by decide : (0 : Rat) ≤ 1)
      rw [Rat.add_zero] at this; exact this
    exact Rat.le_trans h1 h2
  let δ := ε / (2 * B)
  have hδ : 0 < δ := rat_div_pos hε (Rat.mul_pos (by decide) hB0)
  obtain ⟨N1, hN1⟩ := ha δ hδ
  obtain ⟨N2, hN2⟩ := hb δ hδ
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change (0 : Rat) ≤ a.val n * b.val n + ε
  have ha' : -δ ≤ a.val n := by
    have h := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    change 0 ≤ a.val n + δ at h
    have h2 := (Rat.add_le_add_right (c := -δ)).mpr h
    rw [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact h2
  have hb' : -δ ≤ b.val n := by
    have h := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change 0 ≤ b.val n + δ at h
    have h2 := (Rat.add_le_add_right (c := -δ)).mpr h
    rw [Rat.zero_add, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    exact h2
  by_cases ha0 : 0 ≤ a.val n
  · by_cases hb0 : 0 ≤ b.val n
    · exact Rat.le_trans (Rat.mul_nonneg ha0 hb0) (by
        have := (Rat.add_le_add_left (c := a.val n * b.val n)).mpr (Rat.le_of_lt hε)
        rw [Rat.add_zero] at this; exact this)
    · -- a_n ≥ 0, -δ ≤ b_n < 0 => a_n * b_n ≥ a_n * (-δ) ≥ -Ba * δ ≥ -B * δ = -ε/2 ≥ -ε
      have h1 : a.val n * (-δ) ≤ a.val n * b.val n :=
        Rat.mul_le_mul_of_nonneg_left hb' ha0
      have haB : a.val n ≤ B := Rat.le_trans (le_rabs_self _) (Rat.le_trans (hBa n) hBa_le)
      have h2 : B * (-δ) ≤ a.val n * (-δ) := by
        rw [Rat.mul_neg, Rat.mul_neg]
        exact rat_neg_le_neg (Rat.mul_le_mul_of_nonneg_right haB (Rat.le_of_lt hδ))
      have hBδ : B * δ = ε / 2 := by
        dsimp only [δ]
        have h2Bne : (2 * B : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ Rat.mul_pos (by decide) hB0)
        apply rat_mul_left_cancel (a := 2) (by decide)
        rw [← Rat.mul_assoc, Rat.div_def, Rat.mul_comm ε (2 * B)⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel (2 * B) h2Bne, Rat.one_mul,
            Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      have h3 : -ε ≤ B * (-δ) := by
        rw [Rat.mul_neg, hBδ]
        apply rat_neg_le_neg
        have := (Rat.add_le_add_left (c := ε / 2)).mpr (Rat.le_of_lt (rat_half_pos hε))
        rw [Rat.add_zero, rat_add_halves] at this; exact this
      have hfin := Rat.le_trans h3 (Rat.le_trans h2 h1)
      have hfin2 := (Rat.add_le_add_right (c := ε)).mpr hfin
      rw [Rat.neg_add_cancel] at hfin2; exact hfin2
  · have haneg : a.val n < 0 := rat_lt_of_not_le ha0
    by_cases hb0 : 0 ≤ b.val n
    · have h1 : (-δ) * b.val n ≤ a.val n * b.val n :=
        Rat.mul_le_mul_of_nonneg_right ha' hb0
      have hbB : b.val n ≤ B := Rat.le_trans (le_rabs_self _) (Rat.le_trans (hBb n) hBb_le)
      have h2 : (-δ) * B ≤ (-δ) * b.val n := by
        rw [Rat.neg_mul, Rat.neg_mul]
        exact rat_neg_le_neg (Rat.mul_le_mul_of_nonneg_left hbB (Rat.le_of_lt hδ))
      have hBδ : δ * B = ε / 2 := by
        dsimp only [δ]
        rw [Rat.mul_comm]
        have h2Bne : (2 * B : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ Rat.mul_pos (by decide) hB0)
        apply rat_mul_left_cancel (a := 2) (by decide)
        rw [← Rat.mul_assoc, Rat.div_def, Rat.mul_comm ε (2 * B)⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel (2 * B) h2Bne, Rat.one_mul,
            Rat.div_def, Rat.mul_comm ε 2⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      have h3 : -ε ≤ (-δ) * B := by
        rw [Rat.neg_mul, hBδ]
        apply rat_neg_le_neg
        have := (Rat.add_le_add_left (c := ε / 2)).mpr (Rat.le_of_lt (rat_half_pos hε))
        rw [Rat.add_zero, rat_add_halves] at this; exact this
      have hfin := Rat.le_trans h3 (Rat.le_trans h2 h1)
      have hfin2 := (Rat.add_le_add_right (c := ε)).mpr hfin
      rw [Rat.neg_add_cancel] at hfin2; exact hfin2
    · have hbneg : b.val n < 0 := rat_lt_of_not_le hb0
      have hprod : 0 ≤ a.val n * b.val n := by
        rw [← rat_neg_mul_neg]
        exact Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt haneg))
          (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hbneg))
      exact Rat.le_trans hprod (by
        have := (Rat.add_le_add_left (c := a.val n * b.val n)).mpr (Rat.le_of_lt hε)
        rw [Rat.add_zero] at this; exact this)

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) :
    c * a ≤ c * b := by
  apply R.sub_nonneg.mp
  rw [← R.mul_sub]
  exact R.mul_nonneg hc (R.sub_nonneg.mpr h)

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) :
    a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

theorem R.mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 := congrArg (fun x => a⁻¹ * x) h0.symm
  rw [← R.mul_assoc, R.inv_mul_cancel ha.2.symm, R.one_mul, R.mul_zero] at h1
  exact hb.2 h1.symm

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) :
    c * a < c * b := by
  apply R.sub_pos.mp
  rw [← R.mul_sub]
  exact R.mul_pos hc (R.sub_pos.mpr h)

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) :
    a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_lt_mul_of_pos_left h hc

theorem R.zero_lt_one : (0 : R) < (1 : R) := by
  refine ⟨?_, R.zero_ne_one⟩
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change (0 : Rat) ≤ 1 + ε
  have h := rat_add_lt_add (by decide : (0 : Rat) < 1) hε
  rw [Rat.add_zero] at h
  exact Rat.le_of_lt h

theorem R.inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < a⁻¹ := by
  apply R.lt_of_not_le
  intro hle
  have h1 := R.mul_le_mul_of_nonneg_left hle ha.1
  rw [R.mul_inv_cancel ha.2.symm, R.mul_zero] at h1
  exact R.not_le_of_lt R.zero_lt_one h1

theorem R.div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  R.mul_pos ha (R.inv_pos hb)

theorem R.div_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b :=
  R.mul_nonneg ha (R.inv_pos hb).1

theorem R.ofRat_le_ofRat {p q : Rat} : R.ofRat p ≤ R.ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    apply rat_le_of_not_lt
    intro hlt
    have hdiff : 0 < p - q := rat_sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := h ((p - q) / 2) (rat_half_pos hdiff)
    have hle := hN N (Nat.le_refl N)
    change p ≤ q + (p - q) / 2 at hle
    have hsub : p - q ≤ (p - q) / 2 := by
      have := (Rat.add_le_add_right (c := -q)).mpr hle
      rw [← Rat.sub_eq_add_neg, Rat.add_comm q, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at this
      exact this
    have hlt2 : (p - q) / 2 < p - q := by
      have := (Rat.add_lt_add_left (c := (p - q) / 2)).mpr (rat_half_pos hdiff)
      rw [Rat.add_zero, rat_add_halves] at this; exact this
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le hlt2 hsub)
  · intro h ε hε; refine ⟨0, fun _ _ => ?_⟩
    change p ≤ q + ε
    exact Rat.le_trans h (by
      have := (Rat.add_le_add_left (c := q)).mpr (Rat.le_of_lt hε)
      rw [Rat.add_zero] at this; exact this)

theorem R.ofRat_lt_ofRat {p q : Rat} : R.ofRat p < R.ofRat q ↔ p < q := by
  constructor
  · intro h
    refine (Rat.lt_iff_le_and_ne).mpr ⟨R.ofRat_le_ofRat.mp h.1, fun heq => h.2 (congrArg R.ofRat heq)⟩
  · intro h
    refine ⟨R.ofRat_le_ofRat.mpr (Rat.le_of_lt h), fun heq => ?_⟩
    have hqp : q ≤ p := R.ofRat_le_ofRat.mp (heq ▸ R.le_refl (R.ofRat q))
    exact Rat.lt_irrefl (rat_lt_of_lt_of_le h hqp)

theorem R.sq_nonneg (x : R) : (0 : R) ≤ x * x := by
  cases R.le_total 0 x with
  | inl h => exact R.mul_nonneg h h
  | inr h =>
    have hneg : (0 : R) ≤ -x := by
      have := R.neg_le_neg h
      have hz : -(0 : R) = 0 := by
        have h0 := R.add_neg_cancel (0 : R)
        rw [R.zero_add] at h0; exact h0
      rw [hz] at this; exact this
    have hprod := R.mul_nonneg hneg hneg
    rw [R.neg_mul, R.mul_neg, R.neg_neg] at hprod
    exact hprod

theorem R.exists_rat_between {x y : R} (h : x < y) : ∃ q : Rat, x < R.ofRat q ∧ R.ofRat q < y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  have hnot : ¬ CSeq.le b a := fun hba => h.2 (R.le_antisymm h.1 hba)
  have hex' : ∃ ε0 : Rat, 0 < ε0 ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ a.val n + ε0 < b.val n := by
    apply Classical.byContradiction; intro hall; apply hnot; intro ε hε
    apply Classical.byContradiction; intro hno; apply hall
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hno2; apply hno
    refine ⟨N, fun n hn => Classical.byContradiction fun hle => hno2 ⟨n, hn, rat_lt_of_not_le hle⟩⟩
  obtain ⟨ε0, hε0, hbig⟩ := hex'
  have h4 : (0 : Rat) < ε0 / 4 := rat_div_pos hε0 (by decide)
  obtain ⟨Na, hNa⟩ := a.cauchy (ε0 / 4) h4
  obtain ⟨Nb, hNb⟩ := b.cauchy (ε0 / 4) h4
  obtain ⟨m, hm, hmbig⟩ := hbig (max Na Nb)
  let q : Rat := (a.val m + b.val m) / 2
  have h4add : ε0 / 4 + ε0 / 4 = ε0 / 2 := by
    apply rat_mul_left_cancel (a := 4) (by decide)
    rw [Rat.mul_add, Rat.div_def, Rat.mul_comm ε0 4⁻¹, ← Rat.mul_assoc,
        Rat.mul_inv_cancel 4 (by decide), Rat.one_mul, Rat.div_def, Rat.mul_comm ε0 2⁻¹,
        ← Rat.mul_assoc]
    have h42 : (4 : Rat) * 2⁻¹ = 2 := by
      apply rat_mul_left_cancel (a := 2) (by decide)
      rw [Rat.mul_comm 2 (4 * 2⁻¹), Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]
      change ((4 : Int) : Rat) = ((2 : Int) : Rat) * ((2 : Int) : Rat)
      rw [← Rat.intCast_mul]; rfl
    rw [h42]
    have h2eq : (2 : Rat) = 1 + 1 := by
      change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
      rw [← Rat.intCast_add]; rfl
    rw [h2eq, Rat.add_mul, Rat.one_mul]
  have h4le2 : ε0 / 4 < ε0 / 2 := by
    have := (Rat.add_lt_add_left (c := ε0 / 4)).mpr h4
    rw [Rat.add_zero, h4add] at this; exact this
  have hqm : a.val m + ε0 / 2 < q := by
    have hsum : (a.val m + a.val m) + ε0 < a.val m + b.val m := by
      rw [Rat.add_assoc]; exact (Rat.add_lt_add_left (c := a.val m)).mpr hmbig
    have h2a : (a.val m + ε0 / 2) * 2 = (a.val m + a.val m) + ε0 := by
      rw [Rat.add_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]
      have h2 : (2 : Rat) = 1 + 1 := by
        change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add]; rfl
      rw [h2, Rat.mul_add, Rat.mul_one]
    have h2q : q * 2 = a.val m + b.val m := by
      change ((a.val m + b.val m) / 2) * 2 = a.val m + b.val m
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]
    have hmul := Rat.mul_lt_mul_of_pos_right
      (by rw [h2a, h2q]; exact hsum : (a.val m + ε0 / 2) * 2 < q * 2)
      (rat_inv_pos (by decide : (0 : Rat) < 2))
    simp only [Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one] at hmul
    exact hmul
  have hqb : q + ε0 / 2 < b.val m := by
    have hsum : a.val m + b.val m + ε0 < b.val m + b.val m := by
      rw [Rat.add_assoc, Rat.add_comm (b.val m) ε0, ← Rat.add_assoc]
      exact (Rat.add_lt_add_right (c := b.val m)).mpr hmbig
    have h2q : (q + ε0 / 2) * 2 = a.val m + b.val m + ε0 := by
      rw [Rat.add_mul]
      have hq2 : q * 2 = a.val m + b.val m := by
        change ((a.val m + b.val m) / 2) * 2 = a.val m + b.val m
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]
      rw [hq2, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one]
    have h2b : b.val m * 2 = b.val m + b.val m := by
      have h2 : (2 : Rat) = 1 + 1 := by
        change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add]; rfl
      rw [h2, Rat.mul_add, Rat.mul_one]
    have hmul := Rat.mul_lt_mul_of_pos_right
      (by rw [h2q, h2b]; exact hsum : (q + ε0 / 2) * 2 < b.val m * 2)
      (rat_inv_pos (by decide : (0 : Rat) < 2))
    simp only [Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one] at hmul
    exact hmul
  refine ⟨q, ?_, ?_⟩
  · let xa : R := Quotient.mk CSeq.instSetoid a
    have hle : xa ≤ R.ofRat q := by
      intro ε hε; refine ⟨max Na Nb, fun n hn => ?_⟩
      change a.val n ≤ q + ε
      have ha := (rabs_lt_iff.mp (hNa n m (Nat.le_trans (Nat.le_max_left _ _) hn)
        (Nat.le_trans (Nat.le_max_left _ _) hm))).2
      have han : a.val n < a.val m + ε0 / 4 := by
        have := (Rat.add_lt_add_left (c := a.val m)).mpr ha
        have hl : a.val m + (a.val n - a.val m) = a.val n := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm (a.val n), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [hl] at this; exact this
      have hltq : a.val n < q :=
        rat_lt_trans han (rat_lt_trans ((Rat.add_lt_add_left (c := a.val m)).mpr h4le2) hqm)
      exact Rat.le_of_lt (rat_lt_trans hltq (by
        have := (Rat.add_lt_add_left (c := q)).mpr hε
        rw [Rat.add_zero] at this; exact this))
    refine ⟨hle, fun heq => ?_⟩
    have heqv := Quotient.exact heq
    obtain ⟨N1, hN1⟩ := heqv (ε0 / 4) h4
    let n := max N1 (max Na Nb)
    have hdiff := (rabs_lt_iff.mp (hN1 n (Nat.le_max_left _ _))).1
    change -(ε0 / 4) < a.val n - q at hdiff
    have ha := (rabs_lt_iff.mp (hNa n m (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) hm))).2
    have hqsub : q - a.val n < ε0 / 4 := by
      have := (Rat.add_lt_add_left (c := q - a.val n + ε0 / 4)).mpr hdiff
      have hl : q - a.val n + ε0 / 4 + -(ε0 / 4) = q - a.val n := by
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hr : q - a.val n + ε0 / 4 + (a.val n - q) = ε0 / 4 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm (q + -a.val n) (ε0 / 4),
            Rat.add_assoc, Rat.add_assoc q (-a.val n) (a.val n + -q),
            ← Rat.add_assoc (-a.val n) (a.val n) (-q), Rat.neg_add_cancel, Rat.zero_add,
            Rat.add_neg_cancel, Rat.add_zero]
      rw [hl, hr] at this; exact this
    have hsum : q - a.val m < ε0 / 2 := by
      have h2 := rat_add_lt_add hqsub ha
      have hl : (q - a.val n) + (a.val n - a.val m) = q - a.val m := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, ← Rat.add_assoc (-a.val n), Rat.neg_add_cancel, Rat.zero_add]
      rw [hl, h4add] at h2; exact h2
    have hqm' : ε0 / 2 < q - a.val m := by
      have hsub := (Rat.add_lt_add_right (c := -a.val m)).mpr hqm
      rw [Rat.add_comm (a.val m), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
          ← Rat.sub_eq_add_neg] at hsub
      exact hsub
    exact Rat.lt_irrefl (rat_lt_trans hqm' hsum)
  · have hle : R.ofRat q ≤ (Quotient.mk CSeq.instSetoid b : R) := by
      intro ε hε; refine ⟨max Na Nb, fun n hn => ?_⟩
      change q ≤ b.val n + ε
      have hb := (rabs_lt_iff.mp (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm)
        (Nat.le_trans (Nat.le_max_right _ _) hn))).2
      have hbm : b.val m < b.val n + ε0 / 4 := by
        have := (Rat.add_lt_add_left (c := b.val n)).mpr hb
        have hl : b.val n + (b.val m - b.val n) = b.val m := by
          rw [Rat.sub_eq_add_neg, Rat.add_comm (b.val m), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [hl] at this; exact this
      have hlt : q + ε0 / 4 < b.val n + ε0 / 4 :=
        rat_lt_trans (rat_lt_trans ((Rat.add_lt_add_left (c := q)).mpr h4le2) hqb) hbm
      have hqbn : q < b.val n := (Rat.add_lt_add_right (c := ε0 / 4)).mp hlt
      exact Rat.le_of_lt (rat_lt_trans hqbn (by
        have := (Rat.add_lt_add_left (c := b.val n)).mpr hε
        rw [Rat.add_zero] at this; exact this))
    refine ⟨hle, fun heq => ?_⟩
    have heqv := Quotient.exact heq
    obtain ⟨N1, hN1⟩ := heqv (ε0 / 4) h4
    let n := max N1 (max Na Nb)
    have hdiff := (rabs_lt_iff.mp (hN1 n (Nat.le_max_left _ _))).1
    change -(ε0 / 4) < q - b.val n at hdiff
    have hb := (rabs_lt_iff.mp (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))).2
    have hbnq : b.val n - q < ε0 / 4 := by
      have := (Rat.add_lt_add_left (c := b.val n - q + ε0 / 4)).mpr hdiff
      have hl : b.val n - q + ε0 / 4 + -(ε0 / 4) = b.val n - q := by
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      have hr : b.val n - q + ε0 / 4 + (q - b.val n) = ε0 / 4 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm (b.val n + -q) (ε0 / 4),
            Rat.add_assoc, Rat.add_assoc (b.val n) (-q) (q + -b.val n),
            ← Rat.add_assoc (-q) q (-b.val n), Rat.neg_add_cancel, Rat.zero_add,
            Rat.add_neg_cancel, Rat.add_zero]
      rw [hl, hr] at this; exact this
    have hsum := rat_add_lt_add hb hbnq
    have hl : (b.val m - b.val n) + (b.val n - q) = b.val m - q := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-b.val n), Rat.neg_add_cancel, Rat.zero_add]
    rw [hl, h4add] at hsum
    have hqb' : ε0 / 2 < b.val m - q := by
      have := (Rat.add_lt_add_right (c := -q)).mpr hqb
      rw [Rat.add_comm q, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
      exact this
    exact Rat.lt_irrefl (rat_lt_trans hqb' hsum)

/-! ### Absolute Value, Completeness, and Square Root on `R` -/

noncomputable def R.abs (x : R) : R :=
  @ite _ (x < 0) (Classical.propDecidable _) (-x) x

theorem R.abs_nonneg (x : R) : (0 : R) ≤ R.abs x := by
  unfold R.abs; split
  · rename_i h
    have h1 := R.neg_le_neg h.1
    have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
    rw [hz] at h1; exact h1
  · rename_i h; exact R.le_of_not_lt h

theorem R.abs_zero : R.abs 0 = 0 := by
  unfold R.abs; rw [ite_eq_right (fun h => False.elim (R.lt_irrefl 0 h))]

theorem R.abs_neg (x : R) : R.abs (-x) = R.abs x := by
  unfold R.abs
  have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
  split
  · rename_i h1
    split
    · rename_i h2
      have h3 := R.add_lt_add_left x h1
      rw [R.add_neg_cancel, R.add_zero] at h3
      exact False.elim (R.lt_irrefl 0 (R.lt_trans h3 h2))
    · rw [R.neg_neg]
  · rename_i h1
    split
    · rfl
    · rename_i h2
      have hge1 : 0 ≤ -x := R.le_of_not_lt h1
      have hge2 : 0 ≤ x := R.le_of_not_lt h2
      have hle : x ≤ 0 := by
        have := R.neg_le_neg hge1; rw [R.neg_neg, hz] at this; exact this
      have hx0 : x = 0 := R.le_antisymm hle hge2
      rw [hx0, hz]

theorem R.le_abs_self (x : R) : x ≤ R.abs x := by
  unfold R.abs; split
  · rename_i h
    have h1 := R.neg_le_neg h.1
    have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
    rw [hz] at h1; exact R.le_trans h.1 h1
  · exact R.le_refl x

theorem R.neg_le_abs_self (x : R) : -x ≤ R.abs x := by
  rw [← R.abs_neg]; exact R.le_abs_self (-x)

theorem R.abs_le_iff {x b : R} : R.abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs_self x) h⟩
    have h1 := R.neg_le_neg (R.le_trans (R.neg_le_abs_self x) h)
    rw [R.neg_neg] at h1; exact h1
  · intro ⟨h1, h2⟩
    unfold R.abs; split
    · have h3 := R.neg_le_neg h1; rw [R.neg_neg] at h3; exact h3
    · exact h2

theorem R.abs_add_le (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  apply R.abs_le_iff.mpr
  refine ⟨?_, R.add_le_add (R.le_abs_self a) (R.le_abs_self b)⟩
  have h1 := R.add_le_add (R.neg_le_abs_self a) (R.neg_le_abs_self b)
  have h2 := R.neg_le_neg h1
  rw [R.neg_add (-a) (-b), R.neg_neg, R.neg_neg] at h2; exact h2

theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  rw [← R.abs_neg]; congr 1
  rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]

theorem R.abs_sub_triangle (a b c : R) : R.abs (a - c) ≤ R.abs (a - b) + R.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc, ← R.add_assoc (-b) b (-c), R.neg_add_cancel, R.zero_add]
  rw [h]; exact R.abs_add_le (a - b) (b - c)

theorem R.abs_of_nonneg {x : R} (h : (0 : R) ≤ x) : R.abs x = x := by
  unfold R.abs; rw [ite_eq_right (fun hlt => R.not_le_of_lt hlt h)]

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  cases R.le_total 0 a with
  | inl ha =>
    cases R.le_total 0 b with
    | inl hb => rw [R.abs_of_nonneg (R.mul_nonneg ha hb), R.abs_of_nonneg ha, R.abs_of_nonneg hb]
    | inr hb =>
      have hnb : 0 ≤ -b := by
        have := R.neg_le_neg hb
        have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
        rw [hz] at this; exact this
      rw [← R.abs_neg (a * b), ← R.mul_neg, R.abs_of_nonneg (R.mul_nonneg ha hnb),
          R.abs_of_nonneg ha, ← R.abs_neg b, R.abs_of_nonneg hnb]
  | inr ha =>
    have hna : 0 ≤ -a := by
      have := R.neg_le_neg ha
      have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
      rw [hz] at this; exact this
    cases R.le_total 0 b with
    | inl hb =>
      rw [← R.abs_neg (a * b), ← R.neg_mul, R.abs_of_nonneg (R.mul_nonneg hna hb),
          ← R.abs_neg a, R.abs_of_nonneg hna, R.abs_of_nonneg hb]
    | inr hb =>
      have hnb : 0 ≤ -b := by
        have := R.neg_le_neg hb
        have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
        rw [hz] at this; exact this
      have hab : a * b = (-a) * (-b) := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
      rw [hab, R.abs_of_nonneg (R.mul_nonneg hna hnb), ← R.abs_neg a, R.abs_of_nonneg hna,
          ← R.abs_neg b, R.abs_of_nonneg hnb]

theorem R.abs_eq_zero_iff (x : R) : R.abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := R.abs_le_iff.mp (R.le_refl (R.abs x))
    rw [h] at h1
    have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
    rw [hz] at h1
    exact R.le_antisymm h1.2 h1.1
  · intro h; subst h; exact R.abs_zero

theorem R.cauchy_converges (x : Nat → R)
    (hx : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs (x m - x n) < ε) :
    ∃ L : R, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (x n - L) < ε := by
  -- For each k : Nat, choose a rational q_k with |x k - ofRat q_k| < 1 / (k + 1)
  have happrox : ∀ k : Nat, ∃ q : Rat, R.abs (x k - R.ofRat q) < R.ofRat (1 / ((k + 1 : Nat) : Rat)) := by
    intro k
    have hpos : (0 : Rat) < 1 / ((k + 1 : Nat) : Rat) := by
      apply rat_div_pos (by decide)
      rw [Rat.lt_iff]; change (0 : Int) * 1 < ((k + 1 : Nat) : Int) * 1; omega
    have hlt : x k - R.ofRat (1 / ((k + 1 : Nat) : Rat)) < x k + R.ofRat (1 / ((k + 1 : Nat) : Rat)) := by
      have h0 : (0 : R) < R.ofRat (1 / ((k + 1 : Nat) : Rat)) := R.ofRat_lt_ofRat.mpr hpos
      have h1 : x k - R.ofRat (1 / ((k + 1 : Nat) : Rat)) < x k := by
        have := R.add_lt_add_left (x k - R.ofRat (1 / ((k + 1 : Nat) : Rat))) h0
        rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
        exact this
      have h2 : x k < x k + R.ofRat (1 / ((k + 1 : Nat) : Rat)) := by
        have := R.add_lt_add_left (x k) h0
        rw [R.add_zero] at this; exact this
      exact R.lt_trans h1 h2
    obtain ⟨q, hq1, hq2⟩ := R.exists_rat_between hlt
    refine ⟨q, ?_⟩
    let d := R.ofRat (1 / ((k + 1 : Nat) : Rat))
    change R.abs (x k - R.ofRat q) < d
    change x k - d < R.ofRat q at hq1
    change R.ofRat q < x k + d at hq2
    have hle : R.abs (x k - R.ofRat q) ≤ d := by
      apply R.abs_le_iff.mpr
      constructor
      · have := R.add_le_add_right (-R.ofRat q + -d) hq2.1
        have hl : R.ofRat q + (-R.ofRat q + -d) = -d := by
          rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have hr : x k + d + (-R.ofRat q + -d) = x k - R.ofRat q := by
          rw [R.add_comm (-R.ofRat q) (-d), ← R.add_assoc, R.add_assoc (x k), R.add_neg_cancel,
              R.add_zero, ← R.sub_eq_add_neg]
        rw [hl, hr] at this; exact this
      · have := R.add_le_add_right (-R.ofRat q + d) hq1.1
        have hl : x k - d + (-R.ofRat q + d) = x k - R.ofRat q := by
          rw [R.sub_eq_add_neg, R.add_comm (-R.ofRat q) d, ← R.add_assoc, R.add_assoc (x k),
              R.neg_add_cancel, R.add_zero, ← R.sub_eq_add_neg]
        have hr : R.ofRat q + (-R.ofRat q + d) = d := by
          rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rw [hl, hr] at this; exact this
    refine ⟨hle, fun heq => ?_⟩
    -- Either x k - q = d or x k - q = -d, contradicting strict inequalities hq1, hq2
    unfold R.abs at heq
    split at heq
    · have : R.ofRat q = x k + d := by
        have hsub : R.ofRat q - x k = d := by
          rw [← heq, R.sub_eq_add_neg (x k), R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
        have h2 := congrArg (fun z => x k + z) hsub
        rw [R.sub_eq_add_neg, R.add_comm (R.ofRat q), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h2
        exact h2
      exact hq2.2 this
    · have : x k - d = R.ofRat q := by
        have h2 := congrArg (fun z => z + R.ofRat q - d) heq
        have hl : x k - R.ofRat q + R.ofRat q - d = x k - d := by
          rw [R.sub_eq_add_neg (x k), R.add_assoc, R.neg_add_cancel, R.add_zero]
        have hr : d + R.ofRat q - d = R.ofRat q := by
          rw [R.add_comm d (R.ofRat q), R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rw [hl, hr] at h2; exact h2
      exact hq1.2 this
  let q : Nat → Rat := fun k => Classical.choose (happrox k)
  have hq : ∀ k : Nat, R.abs (x k - R.ofRat (q k)) < R.ofRat (1 / ((k + 1 : Nat) : Rat)) :=
    fun k => Classical.choose_spec (happrox k)
  have hqcauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → rabs (q m - q n) < ε := by
    intro ε hε
    have h3 : (0 : Rat) < ε / 3 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := hx (R.ofRat (ε / 3)) (R.ofRat_lt_ofRat.mpr h3)
    obtain ⟨N2, hN2⟩ := rat_exists_pos_inv_lt h3
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv_le : ∀ k : Nat, N2 ≤ k → (1 : Rat) / ((k + 1 : Nat) : Rat) < ε / 3 := by
      intro k hk
      have hpos_N2 : (0 : Rat) < ((N2 + 1 : Nat) : Rat) := by
        rw [Rat.lt_iff]; change (0 : Int) * 1 < ((N2 + 1 : Nat) : Int) * 1; omega
      have hpos_k : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
        rw [Rat.lt_iff]; change (0 : Int) * 1 < ((k + 1 : Nat) : Int) * 1; omega
      have hle_k : ((N2 + 1 : Nat) : Rat) ≤ ((k + 1 : Nat) : Rat) := by
        rw [Rat.le_iff]; change ((N2 + 1 : Nat) : Int) * 1 ≤ ((k + 1 : Nat) : Int) * 1; omega
      have h1 : (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ 1 / ((N2 + 1 : Nat) : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
        have ha := Rat.mul_le_mul_of_nonneg_left hle_k (Rat.le_of_lt (rat_inv_pos hpos_k))
        rw [Rat.inv_mul_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hpos_k))] at ha
        have hb := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt (rat_inv_pos hpos_N2))
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hpos_N2)),
            Rat.mul_one, Rat.one_mul] at hb
        exact hb
      exact rat_lt_of_le_of_lt h1 hN2
    have hlt_R : R.abs (R.ofRat (q m) - R.ofRat (q n)) < R.ofRat ε := by
      have ht1 := R.abs_sub_triangle (R.ofRat (q m)) (x m) (R.ofRat (q n))
      have ht2 := R.abs_sub_triangle (x m) (x n) (R.ofRat (q n))
      have htri := R.le_trans ht1 (R.add_le_add_left _ ht2)
      rw [R.abs_sub_comm (R.ofRat (q m)) (x m)] at htri
      have ha : R.abs (x m - R.ofRat (q m)) < R.ofRat (ε / 3) :=
        R.lt_trans (hq m) (R.ofRat_lt_ofRat.mpr (hinv_le m hm2))
      have hb : R.abs (x m - x n) < R.ofRat (ε / 3) := hN1 m n hm1 hn1
      have hc : R.abs (x n - R.ofRat (q n)) < R.ofRat (ε / 3) :=
        R.lt_trans (hq n) (R.ofRat_lt_ofRat.mpr (hinv_le n hn2))
      have hsum := R.add_lt_add ha (R.add_lt_add hb hc)
      have hthirds : R.ofRat (ε / 3) + (R.ofRat (ε / 3) + R.ofRat (ε / 3)) = R.ofRat ε := by
        rw [← R.ofRat_add, ← R.ofRat_add]; congr 1
        apply rat_mul_left_cancel (a := 3) (by decide)
        rw [Rat.mul_add, Rat.mul_add, Rat.div_def, Rat.mul_comm ε 3⁻¹, ← Rat.mul_assoc,
            Rat.mul_inv_cancel 3 (by decide), Rat.one_mul]
        have h3eq : (3 : Rat) = 1 + (1 + 1) := by
          change ((3 : Int) : Rat) = ((1 : Int) : Rat) + (((1 : Int) : Rat) + ((1 : Int) : Rat))
          rw [← Rat.intCast_add, ← Rat.intCast_add]; rfl
        rw [h3eq, Rat.add_mul, Rat.add_mul, Rat.one_mul]
      rw [hthirds] at hsum
      exact R.lt_of_le_of_lt htri hsum
    rw [← R.ofRat_sub] at hlt_R
    have habs_rat : R.abs (R.ofRat (q m - q n)) = R.ofRat (rabs (q m - q n)) := by
      unfold R.abs rabs
      by_cases hneg : q m - q n < 0
      · have hnegR : R.ofRat (q m - q n) < 0 := R.ofRat_lt_ofRat.mpr hneg
        simp only [hnegR, hneg, ↓reduceIte, R.ofRat_neg]
      · have hnegR : ¬ (R.ofRat (q m - q n) < 0) := fun h => hneg (R.ofRat_lt_ofRat.mp h)
        simp only [hnegR, hneg, ↓reduceIte]
    rw [habs_rat] at hlt_R
    exact R.ofRat_lt_ofRat.mp hlt_R
  let L : R := Quotient.mk CSeq.instSetoid ⟨q, hqcauchy⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨r, hr0, hrε⟩ := R.exists_rat_between hε
  have hrpos : 0 < r := R.ofRat_lt_ofRat.mp hr0
  have h3 : (0 : Rat) < r / 3 := rat_div_pos hrpos (by decide)
  obtain ⟨N1, hN1⟩ := hqcauchy (r / 3) h3
  obtain ⟨N2, hN2⟩ := rat_exists_pos_inv_lt h3
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
  -- |x n - L| ≤ |x n - q n| + |q n - L| < r/3 + r/3 < r < ε
  have ht1 : R.abs (x n - R.ofRat (q n)) < R.ofRat (r / 3) := by
    have hpos_N2 : (0 : Rat) < ((N2 + 1 : Nat) : Rat) := by
      rw [Rat.lt_iff]; change (0 : Int) * 1 < ((N2 + 1 : Nat) : Int) * 1; omega
    have hpos_n : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
      rw [Rat.lt_iff]; change (0 : Int) * 1 < ((n + 1 : Nat) : Int) * 1; omega
    have hle_n : ((N2 + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := by
      rw [Rat.le_iff]; change ((N2 + 1 : Nat) : Int) * 1 ≤ ((n + 1 : Nat) : Int) * 1; omega
    have h1 : (1 : Rat) / ((n + 1 : Nat) : Rat) ≤ 1 / ((N2 + 1 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      have ha := Rat.mul_le_mul_of_nonneg_left hle_n (Rat.le_of_lt (rat_inv_pos hpos_n))
      rw [Rat.inv_mul_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hpos_n))] at ha
      have hb := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt (rat_inv_pos hpos_N2))
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (fun h0 => Rat.lt_irrefl (h0 ▸ hpos_N2)),
          Rat.mul_one, Rat.one_mul] at hb
      exact hb
    exact R.lt_trans (hq n) (R.ofRat_lt_ofRat.mpr (rat_lt_of_le_of_lt h1 hN2))
  have ht2 : R.abs (R.ofRat (q n) - L) ≤ R.ofRat (r / 3) := by
    apply R.abs_le_iff.mpr
    constructor
    · intro δ hδ; refine ⟨N1, fun k hk => ?_⟩
      change -(r / 3) ≤ (q n + -(q k)) + δ
      rw [← Rat.sub_eq_add_neg]
      have hlt := (rabs_lt_iff.mp (hN1 n k hn1 hk)).1
      exact Rat.le_of_lt (rat_lt_trans hlt (by
        have := (Rat.add_lt_add_left (c := q n - q k)).mpr hδ
        rw [Rat.add_zero] at this; exact this))
    · intro δ hδ; refine ⟨N1, fun k hk => ?_⟩
      change q n + -(q k) ≤ r / 3 + δ
      rw [← Rat.sub_eq_add_neg]
      have hlt := (rabs_lt_iff.mp (hN1 n k hn1 hk)).2
      exact Rat.le_of_lt (rat_lt_trans hlt (by
        have := (Rat.add_lt_add_left (c := r / 3)).mpr hδ
        rw [Rat.add_zero] at this; exact this))
  have hsum : R.abs (x n - L) < R.ofRat (r / 3) + R.ofRat (r / 3) :=
    R.lt_of_le_of_lt (R.abs_sub_triangle (x n) (R.ofRat (q n)) L)
      (R.lt_of_lt_of_le (R.add_lt_add_right _ ht1) (R.add_le_add_left _ ht2))
  have h23 : R.ofRat (r / 3) + R.ofRat (r / 3) < R.ofRat r := by
    rw [← R.ofRat_add]
    apply R.ofRat_lt_ofRat.mpr
    have hthirds : r / 3 + r / 3 + r / 3 = r := by
      apply rat_mul_left_cancel (a := 3) (by decide)
      rw [Rat.mul_add, Rat.mul_add, Rat.div_def, Rat.mul_comm r 3⁻¹, ← Rat.mul_assoc,
          Rat.mul_inv_cancel 3 (by decide), Rat.one_mul]
      have h3eq : (3 : Rat) = 1 + 1 + 1 := by
        change ((3 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add, ← Rat.intCast_add]; rfl
      rw [h3eq, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    have := (Rat.add_lt_add_left (c := r / 3 + r / 3)).mpr h3
    rw [Rat.add_zero, hthirds] at this; exact this
  exact R.lt_trans (R.lt_trans hsum h23) hrε

/-! ### Square Root on `R` via Bisection and Completeness -/

theorem R.half_pos {x : R} (hx : (0 : R) < x) : (0 : R) < x / 2 :=
  R.div_pos hx (R.ofRat_lt_ofRat.mpr (by decide))

theorem R.two_pos : (0 : R) < (2 : R) := R.ofRat_lt_ofRat.mpr (by decide)
theorem R.two_ne_zero : (2 : R) ≠ (0 : R) := R.two_pos.2.symm

theorem R.add_halves (x : R) : x / 2 + x / 2 = x := by
  have h2 : (2 : R) = 1 + 1 := by
    change R.ofRat 2 = R.ofRat 1 + R.ofRat 1
    rw [← R.ofRat_add]; congr 1
    change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
    rw [← Rat.intCast_add]; rfl
  have h1 : (x / 2 + x / 2) * 2 = x * 2 := by
    rw [R.add_mul, R.div_def, R.mul_assoc, R.inv_mul_cancel R.two_ne_zero, R.mul_one,
        h2, R.mul_add, R.mul_one]
  have h3 := congrArg (fun z => z * (2 : R)⁻¹) h1
  simp only [R.mul_assoc, R.mul_inv_cancel R.two_ne_zero, R.mul_one] at h3
  exact h3

def R.pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => x * R.pow x n

theorem R.pow_nonneg {x : R} (hx : (0 : R) ≤ x) : ∀ n : Nat, (0 : R) ≤ R.pow x n
  | 0 => R.zero_lt_one.1
  | n + 1 => R.mul_nonneg hx (R.pow_nonneg hx n)

theorem R.pow_pos {x : R} (hx : (0 : R) < x) : ∀ n : Nat, (0 : R) < R.pow x n
  | 0 => R.zero_lt_one
  | n + 1 => R.mul_pos hx (R.pow_pos hx n)

def R.ofNat (n : Nat) : R := R.ofRat (n : Rat)

theorem R.pow_half_lt (ε : R) (hε : (0 : R) < ε) : ∃ N : Nat, R.pow (1 / 2 : R) N < ε := by
  have h2n : ∀ n : Nat, R.ofNat (n + 1) ≤ R.pow (2 : R) n := by
    intro n
    induction n with
    | zero =>
      change R.ofRat 1 ≤ 1
      exact R.le_refl 1
    | succ k ih =>
      have hk1 : (1 : R) ≤ R.ofNat (k + 1) := by
        apply R.ofRat_le_ofRat.mpr
        rw [Rat.le_iff]; change (1 : Int) * 1 ≤ ((k + 1 : Nat) : Int) * 1; omega
      have hsucc : R.ofNat (k + 2) = R.ofNat (k + 1) + 1 := by
        change R.ofRat ((k + 2 : Nat) : Rat) = R.ofRat ((k + 1 : Nat) : Rat) + R.ofRat 1
        rw [← R.ofRat_add]; congr 1
        change ((k + 2 : Int) : Rat) = ((k + 1 : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add]; rfl
      have h2eq : (2 : R) * R.pow 2 k = R.pow 2 k + R.pow 2 k := by
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1
          rw [← R.ofRat_add]; congr 1
          change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat)
          rw [← Rat.intCast_add]; rfl
        rw [h2, R.add_mul, R.one_mul]
      change R.ofNat (k + 2) ≤ (2 : R) * R.pow 2 k
      rw [hsucc, h2eq]
      exact R.add_le_add ih (R.le_trans hk1 ih)
  obtain ⟨r, hr0, hrε⟩ := R.exists_rat_between hε
  obtain ⟨N, hN⟩ := rat_exists_pos_inv_lt (R.ofRat_lt_ofRat.mp hr0)
  refine ⟨N, ?_⟩
  have hprod : ∀ n : Nat, R.pow (1 / 2 : R) n * R.pow (2 : R) n = 1 := by
    intro n
    induction n with
    | zero => exact R.one_mul 1
    | succ k ih =>
      change ((1 / 2 : R) * R.pow (1 / 2 : R) k) * ((2 : R) * R.pow (2 : R) k) = 1
      have h12 : (1 / 2 : R) * 2 = 1 := by
        rw [R.div_def, R.one_mul, R.inv_mul_cancel R.two_ne_zero]
      rw [R.mul_assoc, ← R.mul_assoc (R.pow (1 / 2 : R) k) 2, R.mul_comm (R.pow (1 / 2 : R) k) 2,
          R.mul_assoc 2, ← R.mul_assoc (1 / 2 : R) 2, h12, R.one_mul, ih]
  have hle : R.pow (1 / 2 : R) N ≤ R.ofRat (1 / ((N + 1 : Nat) : Rat)) := by
    have hposN : (0 : R) < R.ofNat (N + 1) := by
      apply R.ofRat_lt_ofRat.mpr
      rw [Rat.lt_iff]; change (0 : Int) * 1 < ((N + 1 : Nat) : Int) * 1; omega
    have h1 := R.mul_le_mul_of_nonneg_left (h2n N) (R.pow_nonneg (R.half_pos R.zero_lt_one).1 N)
    rw [hprod N] at h1
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos hposN).1
    rw [R.mul_assoc, R.mul_inv_cancel hposN.2.symm, R.mul_one, R.one_mul] at h2
    have hinv_eq : (R.ofNat (N + 1))⁻¹ = R.ofRat (1 / ((N + 1 : Nat) : Rat)) := by
      have hne : R.ofNat (N + 1) ≠ 0 := hposN.2.symm
      have hmul : R.ofNat (N + 1) * R.ofRat (1 / ((N + 1 : Nat) : Rat)) = 1 := by
        change R.ofRat ((N + 1 : Nat) : Rat) * R.ofRat (1 / ((N + 1 : Nat) : Rat)) = R.ofRat 1
        rw [← R.ofRat_mul]; congr 1
        rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (by
          intro h0; have : (0 : Rat) < ((N + 1 : Nat) : Rat) := by
            rw [Rat.lt_iff]; change (0 : Int) * 1 < ((N + 1 : Nat) : Int) * 1; omega
          exact Rat.lt_irrefl (h0 ▸ this))]
      have h3 := congrArg (fun z => (R.ofNat (N + 1))⁻¹ * z) hmul
      rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_one] at h3
      exact h3.symm
    rw [← hinv_eq]; exact h2
  exact R.lt_of_le_of_lt hle (R.lt_trans (R.ofRat_lt_ofRat.mpr hN) hrε)

theorem R.pow_half_mul_lt {C ε : R} (hC : (0 : R) ≤ C) (hε : (0 : R) < ε) :
    ∃ N : Nat, C * R.pow (1 / 2 : R) N < ε := by
  have hC1 : (0 : R) < C + 1 := R.lt_of_le_of_lt hC (by
    have := R.add_lt_add_left C R.zero_lt_one; rw [R.add_zero] at this; exact this)
  obtain ⟨N, hN⟩ := R.pow_half_lt (ε / (C + 1)) (R.div_pos hε hC1)
  refine ⟨N, ?_⟩
  have h1 : C * R.pow (1 / 2 : R) N ≤ (C + 1) * R.pow (1 / 2 : R) N := by
    apply R.mul_le_mul_of_nonneg_right _ (R.pow_nonneg (R.half_pos R.zero_lt_one).1 N)
    have := R.add_le_add_left C R.zero_lt_one.1; rw [R.add_zero] at this; exact this
  have h2 := R.mul_lt_mul_of_pos_left hN hC1
  have hrhs : (C + 1) * (ε / (C + 1)) = ε := by
    rw [R.div_def, R.mul_comm ε (C + 1)⁻¹, ← R.mul_assoc, R.mul_inv_cancel hC1.2.symm, R.one_mul]
  rw [hrhs] at h2
  exact R.lt_of_le_of_lt h1 h2

noncomputable def R.bisect (x : R) : Nat → R × R
  | 0 => (0, x + 1)
  | n + 1 =>
    let p := R.bisect x n
    let m := (p.1 + p.2) / 2
    @ite _ (m * m ≤ x) (Classical.propDecidable _) (m, p.2) (p.1, m)

theorem R.bisect_props {x : R} (hx : (0 : R) ≤ x) :
    ∀ n : Nat,
      (0 : R) ≤ (R.bisect x n).1 ∧
      (R.bisect x n).1 ≤ (R.bisect x n).2 ∧
      (R.bisect x n).1 * (R.bisect x n).1 ≤ x ∧
      x ≤ (R.bisect x n).2 * (R.bisect x n).2 ∧
      (R.bisect x n).2 - (R.bisect x n).1 = (x + 1) * R.pow (1 / 2 : R) n := by
  intro n
  induction n with
  | zero =>
    refine ⟨R.le_refl 0, ?_, ?_, ?_, ?_⟩
    · exact R.le_trans hx (by have := R.add_le_add_left x R.zero_lt_one.1; rw [R.add_zero] at this; exact this)
    · change (0 : R) * 0 ≤ x; rw [R.zero_mul]; exact hx
    · change x ≤ (x + 1) * (x + 1)
      have h1 : (x + 1) * (x + 1) = x * x + x + x + 1 := by
        rw [R.add_mul, R.mul_add, R.mul_add, R.one_mul, R.mul_one, R.mul_one, ← R.add_assoc (x * x + x) x 1]
      have hnn1 : (0 : R) ≤ x * x + x := by
        have h := R.add_le_add (R.sq_nonneg x) hx; rw [R.add_zero] at h; exact h
      have hnn : (0 : R) ≤ x * x + x + 1 := by
        have h := R.add_le_add hnn1 R.zero_lt_one.1; rw [R.add_zero] at h; exact h
      have h2 := R.add_le_add_left x hnn
      rw [R.add_zero] at h2
      have heq : x + (x * x + x + 1) = (x + 1) * (x + 1) := by
        rw [h1, R.add_comm x (x * x + x + 1), R.add_assoc (x * x + x) 1 x,
            R.add_comm 1 x, ← R.add_assoc (x * x + x) x 1]
      rw [heq] at h2; exact h2
    · change (x + 1) - 0 = (x + 1) * 1
      have hz : -(0 : R) = 0 := by have h0 := R.add_neg_cancel (0 : R); rw [R.zero_add] at h0; exact h0
      rw [R.sub_eq_add_neg, hz, R.add_zero, R.mul_one]
  | succ k ih =>
    obtain ⟨h0, hle, hl2, hr2, hlen⟩ := ih
    change let p := R.bisect x k; let m := (p.1 + p.2) / 2;
      let q := @ite _ (m * m ≤ x) (Classical.propDecidable _) (m, p.2) (p.1, m);
      0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 * q.1 ≤ x ∧ x ≤ q.2 * q.2 ∧ q.2 - q.1 = (x + 1) * R.pow (1 / 2 : R) (k + 1)
    dsimp only
    let a := (R.bisect x k).1
    let b := (R.bisect x k).2
    let m := (a + b) / 2
    have ham : a ≤ m := by
      have h1 := R.add_le_add_left a hle
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
      rw [R.add_mul, ← R.div_def, ← R.div_def, R.add_halves] at h2
      exact h2
    have hmb : m ≤ b := by
      have h1 : a + b ≤ b + b := R.add_le_add_right b hle
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
      rw [R.add_mul (a := b), ← R.div_def, ← R.div_def, R.add_halves] at h2
      exact h2
    have hdiff_r : b - m = (b - a) * (1 / 2 : R) := by
      have h1 : (b - m) * 2 = b - a := by
        dsimp only [m]
        rw [R.sub_mul, R.div_def, R.mul_assoc, R.inv_mul_cancel R.two_ne_zero, R.mul_one]
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
          change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
        rw [h2, R.mul_add, R.mul_one, R.sub_eq_add_neg, R.neg_add, R.add_assoc,
            R.add_comm b (-a + -b), R.add_assoc (-a) (-b) b, R.neg_add_cancel, R.add_zero]
        rw [R.sub_eq_add_neg]
      have h2 := congrArg (fun z => z * (1 / 2 : R)) h1
      rw [R.div_def, R.one_mul, R.mul_assoc, R.mul_inv_cancel R.two_ne_zero, R.mul_one] at h2
      rw [R.div_def, R.one_mul]; exact h2
    have hdiff_l : m - a = (b - a) * (1 / 2 : R) := by
      have h1 : (m - a) * 2 = b - a := by
        dsimp only [m]
        rw [R.sub_mul, R.div_def, R.mul_assoc, R.inv_mul_cancel R.two_ne_zero, R.mul_one]
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
          change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
        rw [h2, R.mul_add, R.mul_one, R.sub_eq_add_neg, R.neg_add, R.add_comm a b,
            R.add_assoc, ← R.add_assoc a (-a) (-a), R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
      have h2 := congrArg (fun z => z * (1 / 2 : R)) h1
      rw [R.div_def, R.one_mul, R.mul_assoc, R.mul_inv_cancel R.two_ne_zero, R.mul_one] at h2
      rw [R.div_def, R.one_mul]; exact h2
    have hpow_step : (b - a) * (1 / 2 : R) = (x + 1) * R.pow (1 / 2 : R) (k + 1) := by
      change (b - a) * (1 / 2 : R) = (x + 1) * ((1 / 2 : R) * R.pow (1 / 2 : R) k)
      rw [hlen, R.mul_assoc, R.mul_comm (R.pow (1 / 2 : R) k) (1 / 2 : R)]
    by_cases hm : m * m ≤ x
    · have hite : @ite _ (m * m ≤ x) (Classical.propDecidable _) (m, b) (a, m) = (m, b) := by
        simp only [hm, ↓reduceIte]
      rw [hite]
      exact ⟨R.le_trans h0 ham, hmb, hm, hr2, by rw [hdiff_r, hpow_step]⟩
    · have hite : @ite _ (m * m ≤ x) (Classical.propDecidable _) (m, b) (a, m) = (a, m) := by
        simp only [hm, ↓reduceIte]
      rw [hite]
      exact ⟨h0, ham, hl2, (R.lt_of_not_le hm).1, by rw [hdiff_l, hpow_step]⟩

theorem R.bisect_mono {x : R} (hx : (0 : R) ≤ x) :
    ∀ k n : Nat, k ≤ n → (R.bisect x k).1 ≤ (R.bisect x n).1 ∧ (R.bisect x n).2 ≤ (R.bisect x k).2 := by
  intro k n hkn
  induction hkn with
  | refl => exact ⟨R.le_refl _, R.le_refl _⟩
  | @step m _ ih =>
    obtain ⟨_, hle, _, _, _⟩ := R.bisect_props hx m
    let a := (R.bisect x m).1
    let b := (R.bisect x m).2
    let mid := (a + b) / 2
    have ham : a ≤ mid := by
      have h1 := R.add_le_add_left a hle
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
      rw [R.add_mul, ← R.div_def, ← R.div_def, R.add_halves] at h2; exact h2
    have hmb : mid ≤ b := by
      have h1 : a + b ≤ b + b := R.add_le_add_right b hle
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
      rw [R.add_mul (a := b), ← R.div_def, ← R.div_def, R.add_halves] at h2; exact h2
    change (R.bisect x k).1 ≤ (@ite _ (mid * mid ≤ x) (Classical.propDecidable _) (mid, b) (a, mid)).1 ∧
           (@ite _ (mid * mid ≤ x) (Classical.propDecidable _) (mid, b) (a, mid)).2 ≤ (R.bisect x k).2
    by_cases hm : mid * mid ≤ x
    · simp only [hm, ↓reduceIte]; exact ⟨R.le_trans ih.1 ham, ih.2⟩
    · simp only [hm, ↓reduceIte]; exact ⟨ih.1, R.le_trans hmb ih.2⟩

theorem R.exists_sqrt {x : R} (hx : (0 : R) ≤ x) : ∃ s : R, (0 : R) ≤ s ∧ s * s = x := by
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      R.abs ((R.bisect x m).1 - (R.bisect x n).1) < ε := by
    intro ε hε
    have hx1 : (0 : R) ≤ x + 1 :=
      R.le_trans hx (by have := R.add_le_add_left x R.zero_lt_one.1; rw [R.add_zero] at this; exact this)
    obtain ⟨N, hN⟩ := R.pow_half_mul_lt hx1 hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbd : ∀ k : Nat, N ≤ k → (R.bisect x N).1 ≤ (R.bisect x k).1 ∧ (R.bisect x k).1 ≤ (R.bisect x N).2 := by
      intro k hk
      exact ⟨(R.bisect_mono hx N k hk).1,
             R.le_trans (R.bisect_props hx k).2.1 (R.bisect_mono hx N k hk).2⟩
    have hm' := hbd m hm
    have hn' := hbd n hn
    have hdiff_le : R.abs ((R.bisect x m).1 - (R.bisect x n).1) ≤ (R.bisect x N).2 - (R.bisect x N).1 := by
      apply R.abs_le_iff.mpr
      constructor
      · have h1 := R.add_le_add hm'.1 (R.neg_le_neg hn'.2)
        have hl : -((R.bisect x N).2 - (R.bisect x N).1) = (R.bisect x N).1 + -(R.bisect x N).2 := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        rw [hl]; exact h1
      · exact R.add_le_add hm'.2 (R.neg_le_neg hn'.1)
    rw [(R.bisect_props hx N).2.2.2.2] at hdiff_le
    exact R.lt_of_le_of_lt hdiff_le hN
  obtain ⟨L, hL⟩ := R.cauchy_converges (fun n => (R.bisect x n).1) hcauchy
  have hL_nonneg : (0 : R) ≤ L := by
    apply R.le_of_not_lt; intro hneg
    have hpos : 0 < -L := by
      have := R.add_lt_add_left (-L) hneg; rw [R.neg_add_cancel, R.add_zero] at this; exact this
    obtain ⟨N, hN⟩ := hL (-L) hpos
    have hlt := hN N (Nat.le_refl N)
    have hge := (R.bisect_props hx N).1
    have h1 := (R.abs_le_iff.mp hlt.1).2
    -- a_N - L ≤ -L => a_N ≤ 0; actually |a_N - L| < -L with a_N ≥ 0, L < 0 => a_N - L ≥ -L, contradiction!
    have h2 : -L ≤ (R.bisect x N).1 - L := by
      have := R.add_le_add_right (-L) hge; rw [R.zero_add] at this; exact this
    have h3 : (R.bisect x N).1 - L ≤ R.abs ((R.bisect x N).1 - L) := R.le_abs_self _
    exact R.not_le_of_lt hlt (R.le_trans h2 h3)
  -- Show L * L = x by squeezing between a_n^2 ≤ x ≤ b_n^2
  have hL_sq : L * L = x := by
    apply R.le_antisymm
    · -- L * L ≤ x: if x < L * L, pick N large so a_N is close to L and b_N - a_N is tiny
      apply R.le_of_not_lt; intro hgt
      have hgap : 0 < L * L - x := R.sub_pos.mpr hgt
      have h2L1 : 0 < L + L + 1 := by
        have h1 : 0 ≤ L + L := by have := R.add_le_add hL_nonneg hL_nonneg; rw [R.add_zero] at this; exact this
        exact R.lt_of_le_of_lt h1 (by have := R.add_lt_add_left (L + L) R.zero_lt_one; rw [R.add_zero] at this; exact this)
      let δ := (L * L - x) / (L + L + 1)
      have hδ : 0 < δ := R.div_pos hgap h2L1
      have hδ' : 0 < R.abs δ := by rw [R.abs_of_nonneg hδ.1]; exact hδ
      -- Pick N with |a_N - L| < min(δ, 1/2)? Even simpler: pick ε = (L*L - x) / (2*(L + 1) + 1)
      have hden : 0 < (L + L + 1) := h2L1
      -- Actually a_n ≤ L for all n! Wait: is a_n ≤ L? YES, because a_n is nondecreasing!
      have ha_le_L : ∀ n : Nat, (R.bisect x n).1 ≤ L := by
        intro n
        apply R.le_of_not_lt; intro hlt
        obtain ⟨N, hN⟩ := hL ((R.bisect x n).1 - L) (R.sub_pos.mpr hlt)
        let m := max n N
        have hm1 := (R.bisect_mono hx n m (Nat.le_max_left _ _)).1
        have hm2 := hN m (Nat.le_max_right _ _)
        have h3 : (R.bisect x n).1 - L ≤ (R.bisect x m).1 - L := R.add_le_add_right (-L) hm1
        exact R.not_le_of_lt hm2 (R.le_trans h3 (R.le_abs_self _))
      obtain ⟨N, hN⟩ := hL δ hδ
      have hlt := hN N (Nat.le_refl N)
      have hdiff : L - (R.bisect x N).1 < δ := by
        have h1 : L - (R.bisect x N).1 ≤ R.abs ((R.bisect x N).1 - L) := by
          rw [R.abs_sub_comm]; exact R.le_abs_self _
        exact R.lt_of_le_of_lt h1 hlt
      -- L*L - a_N*a_N = (L - a_N) * (L + a_N) ≤ (L - a_N) * (L + L) < δ * (L + L + 1) = L*L - x
      have hfact : L * L - (R.bisect x N).1 * (R.bisect x N).1 =
          (L - (R.bisect x N).1) * (L + (R.bisect x N).1) := by
        rw [R.sub_mul, R.mul_add, R.mul_add, R.mul_comm ((R.bisect x N).1) L,
            R.sub_eq_add_neg (L * L + _), R.neg_add, R.add_assoc, ← R.add_assoc (L * (R.bisect x N).1),
            R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
      have hsum_le : L + (R.bisect x N).1 ≤ L + L + 1 := by
        have h1 := R.add_le_add_left L (ha_le_L N)
        exact R.le_trans h1 (by have := R.add_le_add_left (L + L) R.zero_lt_one.1; rw [R.add_zero] at this; exact this)
      have hLa_nn : 0 ≤ L - (R.bisect x N).1 := R.sub_nonneg.mpr (ha_le_L N)
      have hbound : L * L - (R.bisect x N).1 * (R.bisect x N).1 < L * L - x := by
        rw [hfact]
        have h1 := R.mul_le_mul_of_nonneg_left hsum_le hLa_nn
        have h2 := R.mul_lt_mul_of_pos_right hdiff h2L1
        dsimp only [δ] at h2
        rw [R.div_def, R.mul_assoc, R.inv_mul_cancel h2L1.2.symm, R.mul_one] at h2
        exact R.lt_of_le_of_lt h1 h2
      have hcontr := (R.bisect_props hx N).2.2.1
      have hle_sub : L * L - x ≤ L * L - (R.bisect x N).1 * (R.bisect x N).1 :=
        R.add_le_add_left (L * L) (R.neg_le_neg hcontr)
      exact R.not_le_of_lt hbound hle_sub
    · -- x ≤ L * L: similarly, b_N ≥ L for all N, and b_N - L ≤ b_N - a_N → 0
      apply R.le_of_not_lt; intro hlt
      have hgap : 0 < x - L * L := R.sub_pos.mpr hlt
      have hx1 : (0 : R) ≤ x + 1 :=
        R.le_trans hx (by have := R.add_le_add_left x R.zero_lt_one.1; rw [R.add_zero] at this; exact this)
      have hL_le_b : ∀ n : Nat, L ≤ (R.bisect x n).2 := by
        intro n
        apply R.le_of_not_lt; intro hgt
        obtain ⟨N, hN⟩ := hL (L - (R.bisect x n).2) (R.sub_pos.mpr hgt)
        let m := max n N
        have hm1 : (R.bisect x m).1 ≤ (R.bisect x n).2 :=
          R.le_trans (R.bisect_props hx m).2.1 (R.bisect_mono hx n m (Nat.le_max_left _ _)).2
        have hm2 := hN m (Nat.le_max_right _ _)
        have h3 : L - (R.bisect x n).2 ≤ L - (R.bisect x m).1 :=
          R.add_le_add_left L (R.neg_le_neg hm1)
        have h4 : L - (R.bisect x m).1 ≤ R.abs ((R.bisect x m).1 - L) := by
          rw [R.abs_sub_comm]; exact R.le_abs_self _
        exact R.not_le_of_lt hm2 (R.le_trans h3 h4)
      have hMpos : 0 < L + (x + 1) + 1 := by
        have h1 : 0 ≤ L + (x + 1) := by have := R.add_le_add hL_nonneg hx1; rw [R.add_zero] at this; exact this
        have h2 := R.add_lt_add_left (L + (x + 1)) R.zero_lt_one; rw [R.add_zero] at h2
        exact R.lt_of_le_of_lt h1 h2
      obtain ⟨N, hN⟩ := R.pow_half_mul_lt hx1 (R.div_pos hgap hMpos)
      have hb_le : (R.bisect x N).2 ≤ x + 1 := (R.bisect_mono hx 0 N (Nat.zero_le N)).2
      have hba : (R.bisect x N).2 - L ≤ (R.bisect x N).2 - (R.bisect x N).1 := by
        have ha_le_L : (R.bisect x N).1 ≤ L := by
          apply R.le_of_not_lt; intro hgt
          obtain ⟨M, hM⟩ := hL ((R.bisect x N).1 - L) (R.sub_pos.mpr hgt)
          let m := max N M
          have hm1 := (R.bisect_mono hx N m (Nat.le_max_left _ _)).1
          have hm2 := hM m (Nat.le_max_right _ _)
          exact R.not_le_of_lt hm2 (R.le_trans (R.add_le_add_right (-L) hm1) (R.le_abs_self _))
        exact R.add_le_add_left _ (R.neg_le_neg ha_le_L)
      rw [(R.bisect_props hx N).2.2.2.2] at hba
      have hbL_lt : (R.bisect x N).2 - L < (x - L * L) / (L + (x + 1) + 1) :=
        R.lt_of_le_of_lt hba hN
      have hfact : (R.bisect x N).2 * (R.bisect x N).2 - L * L =
          ((R.bisect x N).2 - L) * ((R.bisect x N).2 + L) := by
        rw [R.sub_mul, R.mul_add, R.mul_add, R.mul_comm L (R.bisect x N).2,
            R.sub_eq_add_neg ((R.bisect x N).2 * (R.bisect x N).2 + _), R.neg_add, R.add_assoc,
            ← R.add_assoc ((R.bisect x N).2 * L), R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
      have hsum_le : (R.bisect x N).2 + L ≤ L + (x + 1) + 1 := by
        rw [R.add_comm (R.bisect x N).2 L]
        have h1 := R.add_le_add_left L hb_le
        have h2 := R.add_le_add_left (L + (x + 1)) R.zero_lt_one.1; rw [R.add_zero] at h2
        exact R.le_trans h1 h2
      have hbound : (R.bisect x N).2 * (R.bisect x N).2 - L * L < x - L * L := by
        rw [hfact]
        have h1 := R.mul_le_mul_of_nonneg_left hsum_le (R.sub_nonneg.mpr (hL_le_b N))
        have h2 := R.mul_lt_mul_of_pos_right hbL_lt hMpos
        rw [R.div_def, R.mul_assoc, R.inv_mul_cancel hMpos.2.symm, R.mul_one] at h2
        exact R.lt_of_le_of_lt h1 h2
      have hcontr := (R.bisect_props hx N).2.2.2.1
      have hle_sub : x - L * L ≤ (R.bisect x N).2 * (R.bisect x N).2 - L * L :=
        R.add_le_add_right (-(L * L)) hcontr
      exact R.not_le_of_lt hbound hle_sub
  exact ⟨L, hL_nonneg, hL_sq⟩

noncomputable def R.sqrt (x : R) : R :=
  @dite _ ((0 : R) ≤ x) (Classical.propDecidable _)
    (fun hx => Classical.choose (R.exists_sqrt hx))
    (fun _ => 0)

theorem R.sqrt_nonneg (x : R) : (0 : R) ≤ R.sqrt x := by
  unfold R.sqrt; split
  · rename_i hx; exact (Classical.choose_spec (R.exists_sqrt hx)).1
  · exact R.le_refl 0

theorem R.sqrt_sq {x : R} (hx : (0 : R) ≤ x) : R.sqrt x * R.sqrt x = x := by
  unfold R.sqrt; simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec (R.exists_sqrt hx)).2

theorem R.sqrt_le_sqrt {x y : R} (hx : (0 : R) ≤ x) (hxy : x ≤ y) : R.sqrt x ≤ R.sqrt y := by
  have hy : (0 : R) ≤ y := R.le_trans hx hxy
  apply R.le_of_not_lt; intro hgt
  have h1 := R.mul_lt_mul_of_pos_right hgt (R.lt_of_le_of_lt (R.sqrt_nonneg y) hgt)
  have h2 := R.mul_le_mul_of_nonneg_left hgt.1 (R.sqrt_nonneg y)
  have hlt := R.lt_of_le_of_lt h2 h1
  rw [R.sqrt_sq hx, R.sqrt_sq hy] at hlt
  exact R.not_le_of_lt hlt hxy

theorem R.sqrt_mul {x y : R} (hx : (0 : R) ≤ x) (hy : (0 : R) ≤ y) :
    R.sqrt (x * y) = R.sqrt x * R.sqrt y := by
  have hsq1 : R.sqrt (x * y) * R.sqrt (x * y) = x * y := R.sqrt_sq (R.mul_nonneg hx hy)
  have hsq2 : (R.sqrt x * R.sqrt y) * (R.sqrt x * R.sqrt y) = x * y := by
    rw [R.mul_assoc, ← R.mul_assoc (R.sqrt y) (R.sqrt x), R.mul_comm (R.sqrt y) (R.sqrt x),
        R.mul_assoc (R.sqrt x), ← R.mul_assoc (R.sqrt x) (R.sqrt x), R.sqrt_sq hx, R.sqrt_sq hy]
  have hnn1 := R.sqrt_nonneg (x * y)
  have hnn2 := R.mul_nonneg (R.sqrt_nonneg x) (R.sqrt_nonneg y)
  cases R.le_total (R.sqrt (x * y)) (R.sqrt x * R.sqrt y) with
  | inl hle =>
    by_cases heq : R.sqrt (x * y) = R.sqrt x * R.sqrt y
    · exact heq
    · have hlt : R.sqrt (x * y) < R.sqrt x * R.sqrt y := ⟨hle, heq⟩
      have h1 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hnn1 hlt)
      have h2 := R.mul_le_mul_of_nonneg_left hle hnn1
      have h3 := R.lt_of_le_of_lt h2 h1
      rw [hsq1, hsq2] at h3; exact False.elim (R.lt_irrefl _ h3)
  | inr hle =>
    by_cases heq : R.sqrt x * R.sqrt y = R.sqrt (x * y)
    · exact heq.symm
    · have hlt : R.sqrt x * R.sqrt y < R.sqrt (x * y) := ⟨hle, heq⟩
      have h1 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hnn2 hlt)
      have h2 := R.mul_le_mul_of_nonneg_left hle hnn2
      have h3 := R.lt_of_le_of_lt h2 h1
      rw [hsq1, hsq2] at h3; exact False.elim (R.lt_irrefl _ h3)

theorem R.sqrt_sq_self {x : R} (hx : (0 : R) ≤ x) : R.sqrt (x * x) = x := by
  have hsq : R.sqrt (x * x) * R.sqrt (x * x) = x * x := R.sqrt_sq (R.sq_nonneg x)
  have hnn := R.sqrt_nonneg (x * x)
  cases R.le_total (R.sqrt (x * x)) x with
  | inl hle =>
    by_cases heq : R.sqrt (x * x) = x
    · exact heq
    · have hlt : R.sqrt (x * x) < x := ⟨hle, heq⟩
      have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hle hnn)
        (R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hnn hlt))
      rw [hsq] at h3; exact False.elim (R.lt_irrefl _ h3)
  | inr hle =>
    by_cases heq : x = R.sqrt (x * x)
    · exact heq.symm
    · have hlt : x < R.sqrt (x * x) := ⟨hle, heq⟩
      have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hle hx)
        (R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hx hlt))
      rw [hsq] at h3; exact False.elim (R.lt_irrefl _ h3)

theorem R.sqrt_zero : R.sqrt 0 = 0 := by
  have h := R.sqrt_sq_self (R.le_refl 0); rw [R.zero_mul] at h; exact h

theorem R.le_sqrt_of_sq_le {a b : R} (h : a * a ≤ b) : a ≤ R.sqrt b := by
  cases R.le_total 0 a with
  | inl ha =>
    rw [← R.sqrt_sq_self ha]
    exact R.sqrt_le_sqrt (R.sq_nonneg a) h
  | inr ha => exact R.le_trans ha (R.sqrt_nonneg b)

theorem R.sqrt_le_of_le_sq {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) (h : a ≤ b * b) :
    R.sqrt a ≤ b := by
  rw [← R.sqrt_sq_self hb]
  exact R.sqrt_le_sqrt ha h

/-! ## Section 2: Complex Numbers `C`, Finite Sums, Vectors, Matrices, and Norms -/

structure C where
  re : R
  im : R

def C.ofR (x : R) : C := ⟨x, 0⟩
instance : Zero C := ⟨⟨0, 0⟩⟩
instance : One C := ⟨⟨1, 0⟩⟩

def C.neg (z : C) : C := ⟨-z.re, -z.im⟩
def C.add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def C.sub (z w : C) : C := ⟨z.re - w.re, z.im - w.im⟩
def C.mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def C.conj (z : C) : C := ⟨z.re, -z.im⟩
def C.normSq (z : C) : R := z.re * z.re + z.im * z.im
noncomputable def C.abs (z : C) : R := R.sqrt (C.normSq z)
noncomputable def C.inv (z : C) : C :=
  let d := C.normSq z
  ⟨z.re / d, (-z.im) / d⟩

instance : Neg C := ⟨C.neg⟩
instance : Add C := ⟨C.add⟩
instance : Sub C := ⟨C.sub⟩
instance : Mul C := ⟨C.mul⟩
noncomputable instance : Inv C := ⟨C.inv⟩
noncomputable instance : Div C := ⟨fun z w => z * w⁻¹⟩

theorem C.ext {z w : C} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; congr

theorem R.neg_zero : -(0 : R) = 0 := by
  have h := R.add_neg_cancel (0 : R); rw [R.zero_add] at h; exact h

theorem C.add_comm (z w : C) : z + w = w + z :=
  C.ext (R.add_comm _ _) (R.add_comm _ _)

theorem C.add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  C.ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem C.zero_add (z : C) : (0 : C) + z = z :=
  C.ext (R.zero_add _) (R.zero_add _)

theorem C.add_zero (z : C) : z + (0 : C) = z :=
  C.ext (R.add_zero _) (R.add_zero _)

theorem C.neg_add_cancel (z : C) : -z + z = 0 :=
  C.ext (R.neg_add_cancel _) (R.neg_add_cancel _)

theorem C.add_neg_cancel (z : C) : z + -z = 0 :=
  C.ext (R.add_neg_cancel _) (R.add_neg_cancel _)

theorem C.sub_eq_add_neg (z w : C) : z - w = z + -w :=
  C.ext rfl rfl

theorem C.sub_self (z : C) : z - z = 0 := C.add_neg_cancel z

theorem C.mul_comm (z w : C) : z * w = w * z := by
  apply C.ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [R.mul_comm z.re w.re, R.mul_comm z.im w.im]
  · change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [R.mul_comm z.re w.im, R.mul_comm z.im w.re, R.add_comm]

theorem C.mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  apply C.ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [R.sub_mul, R.add_mul, R.mul_sub, R.mul_add]
    simp only [R.mul_assoc, R.sub_eq_add_neg, R.neg_add, R.add_assoc]
    congr 1
    rw [R.add_comm (-(a.im * (b.im * c.re))), R.add_assoc]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [R.sub_mul, R.add_mul, R.mul_add, R.mul_sub]
    simp only [R.mul_assoc, R.sub_eq_add_neg, R.add_assoc]
    congr 1
    rw [R.add_comm (-(a.im * (b.im * c.im))), R.add_assoc]

theorem C.one_mul (z : C) : (1 : C) * z = z := by
  apply C.ext
  · change 1 * z.re - 0 * z.im = z.re
    rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · change 1 * z.im + 0 * z.re = z.im
    rw [R.one_mul, R.zero_mul, R.add_zero]

theorem C.mul_one (z : C) : z * (1 : C) = z := by rw [C.mul_comm, C.one_mul]
theorem C.zero_mul (z : C) : (0 : C) * z = 0 := by
  apply C.ext
  · change 0 * z.re - 0 * z.im = 0; rw [R.zero_mul, R.zero_mul, R.sub_self]
  · change 0 * z.im + 0 * z.re = 0; rw [R.zero_mul, R.zero_mul, R.add_zero]
theorem C.mul_zero (z : C) : z * (0 : C) = 0 := by rw [C.mul_comm, C.zero_mul]

theorem C.mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  apply C.ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [R.mul_add, R.mul_add, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
        R.add_assoc, R.add_assoc, R.add_comm (a.re * c.re), R.add_assoc, R.add_comm (-(a.im * c.im))]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [R.mul_add, R.mul_add, R.add_assoc, R.add_assoc, R.add_comm (a.re * c.im), R.add_assoc,
        R.add_comm (a.im * c.re)]

theorem C.add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem C.neg_mul (a b : C) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← C.add_mul, C.neg_add_cancel, C.zero_mul]
  have h2 := congrArg (fun x => x + -(a * b)) h
  rw [C.add_assoc, C.add_neg_cancel, C.add_zero, C.zero_add] at h2; exact h2

theorem C.mul_neg (a b : C) : a * (-b) = -(a * b) := by
  rw [C.mul_comm, C.neg_mul, C.mul_comm]

theorem C.sub_mul (a b c : C) : (a - b) * c = a * c - b * c := by
  rw [C.sub_eq_add_neg, C.add_mul, C.neg_mul, ← C.sub_eq_add_neg]

theorem C.mul_sub (a b c : C) : a * (b - c) = a * b - a * c := by
  rw [C.sub_eq_add_neg, C.mul_add, C.mul_neg, ← C.sub_eq_add_neg]

theorem C.neg_neg (a : C) : -(-a) = a := C.ext (R.neg_neg _) (R.neg_neg _)
theorem C.neg_add (a b : C) : -(a + b) = -a + -b := C.ext (R.neg_add _ _) (R.neg_add _ _)

theorem C.conj_conj (z : C) : C.conj (C.conj z) = z := C.ext rfl (R.neg_neg _)
theorem C.conj_add (z w : C) : C.conj (z + w) = C.conj z + C.conj w := C.ext rfl (R.neg_add _ _)
theorem C.conj_neg (z : C) : C.conj (-z) = -(C.conj z) := C.ext rfl rfl
theorem C.conj_sub (z w : C) : C.conj (z - w) = C.conj z - C.conj w := by
  rw [C.sub_eq_add_neg, C.conj_add, C.conj_neg, ← C.sub_eq_add_neg]
theorem C.conj_mul (z w : C) : C.conj (z * w) = C.conj z * C.conj w := by
  apply C.ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [R.neg_mul, R.mul_neg, R.neg_neg]
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [R.neg_add, R.mul_neg, R.neg_mul]
theorem C.conj_zero : C.conj 0 = 0 := C.ext rfl R.neg_zero
theorem C.conj_one : C.conj 1 = 1 := C.ext rfl R.neg_zero

theorem C.conj_mul_self (z : C) : C.conj z * z = C.ofR (C.normSq z) := by
  apply C.ext
  · change z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im
    rw [R.neg_mul, R.sub_eq_add_neg, R.neg_neg]
  · change z.re * z.im + (-z.im) * z.re = 0
    rw [R.neg_mul, R.mul_comm z.im z.re, R.add_neg_cancel]

theorem C.normSq_nonneg (z : C) : (0 : R) ≤ C.normSq z := by
  have h := R.add_le_add (R.sq_nonneg z.re) (R.sq_nonneg z.im)
  rw [R.add_zero] at h; exact h

theorem C.normSq_eq_zero_iff (z : C) : C.normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : z.re * z.re = 0 := by
      apply R.le_antisymm _ (R.sq_nonneg z.re)
      have h1 := R.add_le_add_left (z.re * z.re) (R.sq_nonneg z.im)
      rw [R.add_zero] at h1; exact h ▸ h1
    have him : z.im * z.im = 0 := by
      apply R.le_antisymm _ (R.sq_nonneg z.im)
      have h1 := R.add_le_add_right (z.im * z.im) (R.sq_nonneg z.re)
      rw [R.zero_add] at h1; exact h ▸ h1
    have hre0 : z.re = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := congrArg (fun x => z.re⁻¹ * x) hre
      rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_zero] at h1; exact hne h1
    have him0 : z.im = 0 := by
      apply Classical.byContradiction; intro hne
      have h1 := congrArg (fun x => z.im⁻¹ * x) him
      rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_zero] at h1; exact hne h1
    exact C.ext hre0 him0
  · intro h; subst h; unfold C.normSq; change (0 : R) * 0 + 0 * 0 = 0
    rw [R.zero_mul, R.add_zero]

theorem C.mul_inv_cancel {z : C} (hz : z ≠ 0) : z * z⁻¹ = 1 := by
  have hd : C.normSq z ≠ 0 := fun h0 => hz ((C.normSq_eq_zero_iff z).mp h0)
  apply C.ext
  · change z.re * (z.re / C.normSq z) - z.im * ((-z.im) / C.normSq z) = 1
    rw [R.div_def, R.div_def, ← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.neg_mul,
        R.sub_eq_add_neg, R.neg_neg, ← R.add_mul]
    exact R.mul_inv_cancel hd
  · change z.re * ((-z.im) / C.normSq z) + z.im * (z.re / C.normSq z) = 0
    rw [R.div_def, R.div_def, ← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.mul_comm z.im z.re,
        R.neg_mul, R.neg_add_cancel]

theorem C.inv_mul_cancel {z : C} (hz : z ≠ 0) : z⁻¹ * z = 1 := by
  rw [C.mul_comm, C.mul_inv_cancel hz]

theorem C.normSq_conj (z : C) : C.normSq (C.conj z) = C.normSq z := by
  unfold C.normSq C.conj; dsimp only; rw [R.neg_mul, R.mul_neg, R.neg_neg]

theorem C.normSq_mul (z w : C) : C.normSq (z * w) = C.normSq z * C.normSq w := by
  have h := congrArg C.re (show C.conj (z * w) * (z * w) = C.ofR (C.normSq z * C.normSq w) by
    rw [C.conj_mul, C.mul_assoc, ← C.mul_assoc (C.conj w) z, C.mul_comm (C.conj w) z,
        C.mul_assoc z (C.conj w) w, C.conj_mul_self w, ← C.mul_assoc, C.conj_mul_self z]
    apply C.ext
    · change C.normSq z * C.normSq w - 0 * 0 = C.normSq z * C.normSq w
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    · change C.normSq z * 0 + 0 * C.normSq w = 0
      rw [R.mul_zero, R.zero_mul, R.add_zero])
  rw [C.conj_mul_self] at h; exact h

theorem C.abs_nonneg (z : C) : (0 : R) ≤ C.abs z := R.sqrt_nonneg _
theorem C.abs_sq (z : C) : C.abs z * C.abs z = C.normSq z := R.sqrt_sq (C.normSq_nonneg z)
theorem C.abs_zero : C.abs 0 = 0 := by
  unfold C.abs; rw [(C.normSq_eq_zero_iff 0).mpr rfl]; exact R.sqrt_zero
theorem C.abs_eq_zero_iff (z : C) : C.abs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq : C.normSq z = 0 := by rw [← C.abs_sq z, h, R.zero_mul]
    exact (C.normSq_eq_zero_iff z).mp hsq
  · intro h; subst h; exact C.abs_zero

theorem C.abs_mul (z w : C) : C.abs (z * w) = C.abs z * C.abs w := by
  unfold C.abs; rw [C.normSq_mul, R.sqrt_mul (C.normSq_nonneg z) (C.normSq_nonneg w)]

theorem C.abs_conj (z : C) : C.abs (C.conj z) = C.abs z := by
  unfold C.abs; rw [C.normSq_conj]

theorem C.re_le_abs (z : C) : z.re ≤ C.abs z := by
  apply R.le_sqrt_of_sq_le
  have h := R.add_le_add_left (z.re * z.re) (R.sq_nonneg z.im)
  rw [R.add_zero] at h; exact h

theorem C.im_le_abs (z : C) : z.im ≤ C.abs z := by
  apply R.le_sqrt_of_sq_le
  have h := R.add_le_add_right (z.im * z.im) (R.sq_nonneg z.re)
  rw [R.zero_add] at h; exact h

theorem C.abs_re_le_abs (z : C) : R.abs z.re ≤ C.abs z := by
  apply R.abs_le_iff.mpr
  refine ⟨?_, C.re_le_abs z⟩
  have h := C.re_le_abs (-z)
  have habs : C.abs (-z) = C.abs z := by
    unfold C.abs C.normSq; congr 1
    change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
    rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]
  rw [habs] at h
  have h2 := R.neg_le_neg h
  change -(C.abs z) ≤ -(-z.re) at h2
  rw [R.neg_neg] at h2; exact h2

theorem C.abs_im_le_abs (z : C) : R.abs z.im ≤ C.abs z := by
  apply R.abs_le_iff.mpr
  refine ⟨?_, C.im_le_abs z⟩
  have h := C.im_le_abs (-z)
  have habs : C.abs (-z) = C.abs z := by
    unfold C.abs C.normSq; congr 1
    change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
    rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]
  rw [habs] at h
  have h2 := R.neg_le_neg h
  change -(C.abs z) ≤ -(-z.im) at h2
  rw [R.neg_neg] at h2; exact h2

theorem C.abs_add_le (z w : C) : C.abs (z + w) ≤ C.abs z + C.abs w := by
  apply R.sqrt_le_of_le_sq (C.normSq_nonneg _) (by
    have h := R.add_le_add (C.abs_nonneg z) (C.abs_nonneg w); rw [R.add_zero] at h; exact h)
  have hexp : C.normSq (z + w) = C.normSq z + C.normSq w + ((C.conj z * w).re + (C.conj z * w).re) := by
    have h := congrArg C.re (show C.conj (z + w) * (z + w) =
        C.conj z * z + C.conj w * w + (C.conj z * w + C.conj w * z) by
      rw [C.conj_add, C.add_mul, C.mul_add, C.mul_add]
      rw [C.add_assoc, C.add_assoc, ← C.add_assoc (C.conj z * w),
          C.add_comm (C.conj z * w + C.conj w * z) (C.conj w * w), ← C.add_assoc])
    rw [C.conj_mul_self, C.conj_mul_self, C.conj_mul_self] at h
    have hre_sym : (C.conj w * z).re = (C.conj z * w).re := by
      have hc : C.conj (C.conj z * w) = C.conj w * z := by
        rw [C.conj_mul, C.conj_conj, C.mul_comm]
      rw [← hc]; rfl
    change C.normSq (z + w) = (C.normSq z + C.normSq w) + ((C.conj z * w).re + (C.conj w * z).re) at h
    rw [hre_sym] at h; exact h
  have hre_le : (C.conj z * w).re ≤ C.abs z * C.abs w := by
    have h1 := C.re_le_abs (C.conj z * w)
    rw [C.abs_mul, C.abs_conj] at h1; exact h1
  have hrhs : (C.abs z + C.abs w) * (C.abs z + C.abs w) =
      C.normSq z + C.normSq w + (C.abs z * C.abs w + C.abs z * C.abs w) := by
    rw [R.add_mul, R.mul_add, R.mul_add, C.abs_sq, C.abs_sq, R.mul_comm (C.abs w) (C.abs z)]
    rw [R.add_assoc, ← R.add_assoc (C.abs z * C.abs w), R.add_comm (C.abs z * C.abs w + C.abs z * C.abs w),
        ← R.add_assoc]
  rw [hexp, hrhs]
  exact R.add_le_add_left _ (R.add_le_add hre_le hre_le)

/-! ### Finite Sums over `Fin n` -/

def finSumR : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSumR n (fun i => f i.castSucc) + f (Fin.last n)

def finSumC : (n : Nat) → (Fin n → C) → C
  | 0, _ => 0
  | n + 1, f => finSumC n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSumR_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSumR n f = finSumR n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumR
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumC_congr {n : Nat} {f g : Fin n → C} (h : ∀ i, f i = g i) :
    finSumC n f = finSumC n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumC
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumR_zero (n : Nat) : finSumR n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSumR; rw [ih, R.add_zero]

theorem finSumC_zero (n : Nat) : finSumC n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSumC; rw [ih, C.add_zero]

theorem finSumR_add {n : Nat} (f g : Fin n → R) :
    finSumR n (fun i => f i + g i) = finSumR n f + finSumR n g := by
  induction n with
  | zero => exact (R.add_zero 0).symm
  | succ k ih =>
    change finSumR k (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last k) + g (Fin.last k)) =
      (finSumR k (fun i => f i.castSucc) + f (Fin.last k)) + (finSumR k (fun i => g i.castSucc) + g (Fin.last k))
    rw [ih]
    rw [R.add_assoc, R.add_assoc, ← R.add_assoc (finSumR k (fun i => g i.castSucc)),
        R.add_comm (finSumR k (fun i => g i.castSucc)) (f (Fin.last k)), R.add_assoc]

theorem finSumC_add {n : Nat} (f g : Fin n → C) :
    finSumC n (fun i => f i + g i) = finSumC n f + finSumC n g := by
  induction n with
  | zero => exact (C.add_zero 0).symm
  | succ k ih =>
    change finSumC k (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last k) + g (Fin.last k)) =
      (finSumC k (fun i => f i.castSucc) + f (Fin.last k)) + (finSumC k (fun i => g i.castSucc) + g (Fin.last k))
    rw [ih]
    rw [C.add_assoc, C.add_assoc, ← C.add_assoc (finSumC k (fun i => g i.castSucc)),
        C.add_comm (finSumC k (fun i => g i.castSucc)) (f (Fin.last k)), C.add_assoc]

theorem finSumC_neg {n : Nat} (f : Fin n → C) :
    finSumC n (fun i => -(f i)) = -(finSumC n f) := by
  induction n with
  | zero => exact (C.ext R.neg_zero R.neg_zero).symm
  | succ k ih => unfold finSumC; rw [ih, C.neg_add]

theorem finSumC_sub {n : Nat} (f g : Fin n → C) :
    finSumC n (fun i => f i - g i) = finSumC n f - finSumC n g := by
  have h1 : finSumC n (fun i => f i - g i) = finSumC n (fun i => f i + -(g i)) :=
    finSumC_congr (fun i => C.sub_eq_add_neg _ _)
  rw [h1, finSumC_add, finSumC_neg, ← C.sub_eq_add_neg]

theorem finSumR_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSumR n (fun i => c * f i) = c * finSumR n f := by
  induction n with
  | zero => exact (R.mul_zero c).symm
  | succ k ih => unfold finSumR; rw [ih, R.mul_add]

theorem finSumC_mul_left {n : Nat} (c : C) (f : Fin n → C) :
    finSumC n (fun i => c * f i) = c * finSumC n f := by
  induction n with
  | zero => exact (C.mul_zero c).symm
  | succ k ih => unfold finSumC; rw [ih, C.mul_add]

theorem finSumC_mul_right {n : Nat} (f : Fin n → C) (c : C) :
    finSumC n (fun i => f i * c) = finSumC n f * c := by
  induction n with
  | zero => exact (C.zero_mul c).symm
  | succ k ih => unfold finSumC; rw [ih, C.add_mul]

theorem finSumC_conj {n : Nat} (f : Fin n → C) :
    C.conj (finSumC n f) = finSumC n (fun i => C.conj (f i)) := by
  induction n with
  | zero => exact C.conj_zero
  | succ k ih => unfold finSumC; rw [C.conj_add, ih]

theorem finSumC_re {n : Nat} (f : Fin n → C) :
    (finSumC n f).re = finSumR n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSumC finSumR; change (finSumC k _).re + (f _).re = _; rw [ih]

theorem finSumR_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, (0 : R) ≤ f i) :
    (0 : R) ≤ finSumR n f := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    unfold finSumR
    have h1 := R.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))
    rw [R.add_zero] at h1; exact h1

theorem finSumR_le {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    finSumR n f ≤ finSumR n g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    unfold finSumR
    exact R.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSumR_sub {n : Nat} (f g : Fin n → R) :
    finSumR n (fun i => f i - g i) = finSumR n f - finSumR n g := by
  induction n with
  | zero =>
    unfold finSumR; rw [R.sub_self]
  | succ k ih =>
    change finSumR k (fun i => f i.castSucc - g i.castSucc) + (f (Fin.last k) - g (Fin.last k)) =
      (finSumR k (fun i => f i.castSucc) + f (Fin.last k)) - (finSumR k (fun i => g i.castSucc) + g (Fin.last k))
    rw [ih, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
        R.add_assoc, R.add_assoc, ← R.add_assoc (-finSumR k (fun i => g i.castSucc)),
        R.add_comm (-finSumR k (fun i => g i.castSucc)) (f (Fin.last k)), R.add_assoc]

theorem finSumR_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSumR m (fun i => finSumR n (fun j => f i j)) =
    finSumR n (fun j => finSumR m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : R) = finSumR n (fun _ => 0)
    exact (finSumR_zero n).symm
  | succ k ih =>
    change finSumR k (fun i => finSumR n (fun j => f i.castSucc j)) + finSumR n (fun j => f (Fin.last k) j) =
      finSumR n (fun j => finSumR k (fun i => f i.castSucc j) + f (Fin.last k) j)
    rw [ih, ← finSumR_add]

theorem finSumC_swap {m n : Nat} (f : Fin m → Fin n → C) :
    finSumC m (fun i => finSumC n (fun j => f i j)) =
    finSumC n (fun j => finSumC m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : C) = finSumC n (fun _ => 0)
    exact (finSumC_zero n).symm
  | succ k ih =>
    change finSumC k (fun i => finSumC n (fun j => f i.castSucc j)) + finSumC n (fun j => f (Fin.last k) j) =
      finSumC n (fun j => finSumC k (fun i => f i.castSucc j) + f (Fin.last k) j)
    rw [ih, ← finSumC_add]

theorem finSumR_single_le {n : Nat} {f : Fin n → R} (h : ∀ i, (0 : R) ≤ f i) (j : Fin n) :
    f j ≤ finSumR n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold finSumR
    cases j using Fin.lastCases with
    | last =>
      have h1 := R.add_le_add_right (f (Fin.last k)) (finSumR_nonneg (fun i => h i.castSucc))
      rw [R.zero_add] at h1; exact h1
    | cast i =>
      have h1 := ih (fun t => h t.castSucc) i
      have h2 := R.add_le_add_left (finSumR k (fun t => f t.castSucc)) (h (Fin.last k))
      rw [R.add_zero] at h2
      exact R.le_trans h1 h2

theorem finSumC_delta {n : Nat} (j : Fin n) (c : C) :
    finSumC n (fun i => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.lastCases with
    | last =>
      change finSumC k (fun i : Fin k => if i.castSucc = Fin.last k then c else 0) +
        (if Fin.last k = Fin.last k then c else 0) = c
      have h0 : finSumC k (fun i : Fin k => if i.castSucc = Fin.last k then c else 0) = 0 := by
        have hne : ∀ i : Fin k, i.castSucc ≠ Fin.last k :=
          fun i h => Nat.ne_of_lt (Fin.castSucc_lt_last i) (congrArg Fin.val h)
        have hc : finSumC k (fun i : Fin k => if i.castSucc = Fin.last k then c else 0) =
            finSumC k (fun _ : Fin k => (0 : C)) :=
          finSumC_congr (fun i => by simp only [hne i, ↓reduceIte])
        rw [hc]; exact finSumC_zero k
      rw [h0, C.zero_add]; simp
    | cast j0 =>
      change finSumC k (fun i : Fin k => if i.castSucc = j0.castSucc then c else 0) +
        (if Fin.last k = j0.castSucc then c else 0) = c
      have h1 : finSumC k (fun i : Fin k => if i.castSucc = j0.castSucc then c else 0) =
          finSumC k (fun i : Fin k => if i = j0 then c else 0) :=
        finSumC_congr (fun i => by
          by_cases h : i = j0
          · subst h; simp
          · have h' : i.castSucc ≠ j0.castSucc := fun he => h (Fin.castSucc_inj.mp he)
            simp only [h, h', ↓reduceIte])
      have hlast : (Fin.last k : Fin (k + 1)) ≠ j0.castSucc :=
        fun h => Nat.ne_of_lt (Fin.castSucc_lt_last j0) (congrArg Fin.val h.symm)
      rw [h1, ih j0]; simp only [hlast, ↓reduceIte, C.add_zero]

/-! ### Vectors, Matrices, Inner Products, and Norms -/

abbrev Vec (n : Nat) := Fin n → C
abbrev Mat (m n : Nat) := Fin m → Fin n → C

def vzero {n : Nat} : Vec n := fun _ => 0
def vadd {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i
def vsub {n : Nat} (x y : Vec n) : Vec n := fun i => x i - y i
def vneg {n : Nat} (x : Vec n) : Vec n := fun i => -(x i)
def vsmul {n : Nat} (c : C) (x : Vec n) : Vec n := fun i => c * x i
def vbasis {n : Nat} (j : Fin n) : Vec n := fun i => if i = j then 1 else 0

def vdot {n : Nat} (x y : Vec n) : C := finSumC n (fun i => C.conj (x i) * y i)
def vnormSq {n : Nat} (x : Vec n) : R := finSumR n (fun i => C.normSq (x i))
noncomputable def vnorm {n : Nat} (x : Vec n) : R := R.sqrt (vnormSq x)

def mzero {m n : Nat} : Mat m n := fun _ _ => 0
def mid {n : Nat} : Mat n n := fun i j => if i = j then 1 else 0
def madd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j
def msub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j
def mneg {m n : Nat} (A : Mat m n) : Mat m n := fun i j => -(A i j)
def madj {m n : Nat} (A : Mat m n) : Mat n m := fun i j => C.conj (A j i)
def mmul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSumC k (fun t => A i t * B t j)
def mvmul {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m :=
  fun i => finSumC n (fun j => A i j * x j)

def fdot {m n : Nat} (A B : Mat m n) : C :=
  finSumC m (fun i => finSumC n (fun j => C.conj (A i j) * B i j))
def fnormSq {m n : Nat} (A : Mat m n) : R :=
  finSumR m (fun i => finSumR n (fun j => C.normSq (A i j)))
noncomputable def fnorm {m n : Nat} (A : Mat m n) : R := R.sqrt (fnormSq A)

theorem vnormSq_nonneg {n : Nat} (x : Vec n) : (0 : R) ≤ vnormSq x :=
  finSumR_nonneg (fun i => C.normSq_nonneg (x i))

theorem vnorm_nonneg {n : Nat} (x : Vec n) : (0 : R) ≤ vnorm x := R.sqrt_nonneg _
theorem vnorm_sq {n : Nat} (x : Vec n) : vnorm x * vnorm x = vnormSq x :=
  R.sqrt_sq (vnormSq_nonneg x)

theorem vdot_self {n : Nat} (x : Vec n) : vdot x x = C.ofR (vnormSq x) := by
  unfold vdot vnormSq
  induction n with
  | zero => rfl
  | succ k ih =>
    change finSumC k (fun i => C.conj (x i.castSucc) * x i.castSucc) + C.conj (x (Fin.last k)) * x (Fin.last k) =
      C.ofR (finSumR k (fun i => C.normSq (x i.castSucc)) + C.normSq (x (Fin.last k)))
    rw [ih (fun i => x i.castSucc), C.conj_mul_self]
    exact C.ext rfl (R.add_zero 0)

theorem vdot_conj_symm {n : Nat} (x y : Vec n) : C.conj (vdot x y) = vdot y x := by
  unfold vdot
  rw [finSumC_conj]
  apply finSumC_congr; intro i
  rw [C.conj_mul, C.conj_conj, C.mul_comm]

theorem vdot_add_right {n : Nat} (x y z : Vec n) : vdot x (vadd y z) = vdot x y + vdot x z := by
  unfold vdot vadd
  rw [← finSumC_add]
  exact finSumC_congr (fun i => C.mul_add _ _ _)

theorem vdot_add_left {n : Nat} (x y z : Vec n) : vdot (vadd x y) z = vdot x z + vdot y z := by
  unfold vdot vadd
  rw [← finSumC_add]
  exact finSumC_congr (fun i => by rw [C.conj_add, C.add_mul])

theorem vdot_smul_right {n : Nat} (c : C) (x y : Vec n) : vdot x (vsmul c y) = c * vdot x y := by
  unfold vdot vsmul
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun i => by rw [← C.mul_assoc, C.mul_comm (C.conj (x i)) c, C.mul_assoc])

theorem vdot_smul_left {n : Nat} (c : C) (x y : Vec n) :
    vdot (vsmul c x) y = C.conj c * vdot x y := by
  unfold vdot vsmul
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun i => by rw [C.conj_mul, C.mul_assoc])

theorem vdot_neg_right {n : Nat} (x y : Vec n) : vdot x (vneg y) = -(vdot x y) := by
  unfold vdot vneg
  rw [← finSumC_neg]
  exact finSumC_congr (fun i => C.mul_neg _ _)

theorem vdot_sub_right {n : Nat} (x y z : Vec n) : vdot x (vsub y z) = vdot x y - vdot x z := by
  unfold vdot vsub
  rw [← finSumC_sub]
  exact finSumC_congr (fun i => C.mul_sub _ _ _)

theorem vdot_sub_left {n : Nat} (x y z : Vec n) : vdot (vsub x y) z = vdot x z - vdot y z := by
  unfold vdot vsub
  rw [← finSumC_sub]
  exact finSumC_congr (fun i => by rw [C.conj_sub, C.sub_mul])

theorem vnormSq_eq_zero_iff {n : Nat} (x : Vec n) : vnormSq x = 0 ↔ x = vzero := by
  constructor
  · intro h
    funext i
    have hle : C.normSq (x i) ≤ vnormSq x := finSumR_single_le (fun j => C.normSq_nonneg (x j)) i
    rw [h] at hle
    exact (C.normSq_eq_zero_iff (x i)).mp (R.le_antisymm hle (C.normSq_nonneg (x i)))
  · intro h; subst h; unfold vnormSq vzero
    rw [finSumR_congr (fun _ => (C.normSq_eq_zero_iff 0).mpr rfl)]
    exact finSumR_zero n

theorem vnorm_eq_zero_iff {n : Nat} (x : Vec n) : vnorm x = 0 ↔ x = vzero := by
  constructor
  · intro h
    have hsq : vnormSq x = 0 := by rw [← vnorm_sq x, h, R.zero_mul]
    exact (vnormSq_eq_zero_iff x).mp hsq
  · intro h; subst h; unfold vnorm
    rw [(vnormSq_eq_zero_iff vzero).mpr rfl]; exact R.sqrt_zero

theorem vnormSq_smul {n : Nat} (c : C) (x : Vec n) : vnormSq (vsmul c x) = C.normSq c * vnormSq x := by
  unfold vnormSq vsmul
  rw [← finSumR_mul_left]
  exact finSumR_congr (fun i => C.normSq_mul c (x i))

theorem vnorm_smul {n : Nat} (c : C) (x : Vec n) : vnorm (vsmul c x) = C.abs c * vnorm x := by
  unfold vnorm C.abs
  rw [vnormSq_smul, R.sqrt_mul (C.normSq_nonneg c) (vnormSq_nonneg x)]

theorem vdot_cauchy_schwarz_sq {n : Nat} (x y : Vec n) :
    C.normSq (vdot x y) ≤ vnormSq x * vnormSq y := by
  by_cases hy : vnormSq y = 0
  · have hy0 : y = vzero := (vnormSq_eq_zero_iff y).mp hy
    subst hy0
    have hdot : vdot x vzero = 0 := by
      unfold vdot vzero
      rw [finSumC_congr (fun i => C.mul_zero _)]
      exact finSumC_zero n
    rw [hdot, (C.normSq_eq_zero_iff 0).mpr rfl, hy, R.mul_zero]
    exact R.le_refl 0
  · have hypos : (0 : R) < vnormSq y := ⟨vnormSq_nonneg y, fun h => hy h.symm⟩
    -- Expand 0 ≤ vnormSq (vsub (vsmul (C.ofR (vnormSq y)) x) (vsmul (vdot y x) y))
    let w := vsub (vsmul (C.ofR (vnormSq y)) x) (vsmul (vdot y x) y)
    have hnn : (0 : R) ≤ vnormSq w := vnormSq_nonneg w
    have hconj_ofR : ∀ r : R, C.conj (C.ofR r) = C.ofR r := fun r => C.ext rfl R.neg_zero
    have hofR_mul : ∀ a b : R, C.ofR a * C.ofR b = C.ofR (a * b) := fun a b => by
      apply C.ext
      · change a * b - 0 * 0 = a * b; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      · change a * 0 + 0 * b = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
    have hofR_sub : ∀ a b : R, C.ofR a - C.ofR b = C.ofR (a - b) := fun a b => by
      apply C.ext
      · rfl
      · change (0 : R) - 0 = 0; exact R.sub_self 0
    have hexp : vdot w w = C.ofR (vnormSq y * (vnormSq x * vnormSq y - C.normSq (vdot x y))) := by
      dsimp only [w]
      rw [vdot_sub_left, vdot_sub_right, vdot_sub_right,
          vdot_smul_left, vdot_smul_right, vdot_smul_left, vdot_smul_right,
          vdot_smul_left, vdot_smul_right, vdot_smul_left, vdot_smul_right,
          vdot_self x, vdot_self y, hconj_ofR, ← vdot_conj_symm x y]
      -- Simplify the four terms:
      -- T1 = |y|^2 * (|y|^2 * |x|^2)
      -- T2 = <y,x> * (|y|^2 * <x,y>) = |y|^2 * |<x,y>|^2
      -- T3 = <x,y> * (|y|^2 * <y,x>) = |y|^2 * |<x,y>|^2
      -- T4 = <x,y> * (<y,x> * |y|^2) = |y|^2 * |<x,y>|^2
      have hT1 : C.ofR (vnormSq y) * (C.ofR (vnormSq y) * C.ofR (vnormSq x)) =
          C.ofR (vnormSq y * (vnormSq x * vnormSq y)) := by
        rw [hofR_mul, hofR_mul, R.mul_comm (vnormSq y) (vnormSq x)]
      have hT2 : C.ofR (vnormSq y) * (C.conj (vdot x y) * vdot x y) =
          C.ofR (vnormSq y * C.normSq (vdot x y)) := by
        rw [C.conj_mul_self, hofR_mul]
      have hT3 : C.conj (C.conj (vdot x y)) * (C.ofR (vnormSq y) * C.conj (vdot x y)) =
          C.ofR (vnormSq y * C.normSq (vdot x y)) := by
        rw [C.conj_conj, C.mul_comm (C.ofR (vnormSq y)), ← C.mul_assoc,
            C.mul_comm (vdot x y) (C.conj (vdot x y)), C.conj_mul_self, C.mul_comm, hofR_mul]
      have hT4 : C.conj (C.conj (vdot x y)) * (C.conj (vdot x y) * C.ofR (vnormSq y)) =
          C.ofR (vnormSq y * C.normSq (vdot x y)) := by
        rw [C.conj_conj, ← C.mul_assoc, C.mul_comm (vdot x y) (C.conj (vdot x y)),
            C.conj_mul_self, C.mul_comm, hofR_mul]
      rw [hT1, hT2, hT3, hT4, C.sub_self, C.sub_eq_add_neg _ 0]
      have hneg0 : -(0 : C) = 0 := C.ext R.neg_zero R.neg_zero
      rw [hneg0, C.add_zero, hofR_sub, R.mul_sub]
    have hre := congrArg C.re hexp
    rw [vdot_self w] at hre
    change vnormSq w = vnormSq y * (vnormSq x * vnormSq y - C.normSq (vdot x y)) at hre
    rw [hre] at hnn
    have hsub_nn : (0 : R) ≤ vnormSq x * vnormSq y - C.normSq (vdot x y) := by
      have h1 := R.mul_le_mul_of_nonneg_left hnn (R.inv_pos hypos).1
      rw [R.mul_zero, ← R.mul_assoc, R.inv_mul_cancel hy, R.one_mul] at h1
      exact h1
    exact R.sub_nonneg.mp hsub_nn

theorem vdot_cauchy_schwarz {n : Nat} (x y : Vec n) :
    C.abs (vdot x y) ≤ vnorm x * vnorm y := by
  unfold C.abs vnorm
  rw [← R.sqrt_mul (vnormSq_nonneg x) (vnormSq_nonneg y)]
  exact R.sqrt_le_sqrt (C.normSq_nonneg _) (vdot_cauchy_schwarz_sq x y)

theorem vnorm_add_le {n : Nat} (x y : Vec n) : vnorm (vadd x y) ≤ vnorm x + vnorm y := by
  apply R.sqrt_le_of_le_sq (vnormSq_nonneg _) (by
    have h := R.add_le_add (vnorm_nonneg x) (vnorm_nonneg y); rw [R.add_zero] at h; exact h)
  have hexp : vnormSq (vadd x y) = vnormSq x + vnormSq y + ((vdot x y).re + (vdot x y).re) := by
    have h := congrArg C.re (show vdot (vadd x y) (vadd x y) =
        vdot x x + vdot y y + (vdot x y + vdot y x) by
      rw [vdot_add_left, vdot_add_right, vdot_add_right]
      rw [C.add_assoc, C.add_assoc, ← C.add_assoc (vdot x y),
          C.add_comm (vdot x y + vdot y x) (vdot y y), ← C.add_assoc])
    rw [vdot_self, vdot_self, vdot_self] at h
    have hsym : (vdot y x).re = (vdot x y).re := by
      rw [← vdot_conj_symm x y]; rfl
    change vnormSq (vadd x y) = (vnormSq x + vnormSq y) + ((vdot x y).re + (vdot y x).re) at h
    rw [hsym] at h; exact h
  have hre : (vdot x y).re ≤ vnorm x * vnorm y :=
    R.le_trans (C.re_le_abs (vdot x y)) (vdot_cauchy_schwarz x y)
  have hrhs : (vnorm x + vnorm y) * (vnorm x + vnorm y) =
      vnormSq x + vnormSq y + (vnorm x * vnorm y + vnorm x * vnorm y) := by
    rw [R.add_mul, R.mul_add, R.mul_add, vnorm_sq, vnorm_sq, R.mul_comm (vnorm y) (vnorm x),
        R.add_assoc, ← R.add_assoc (vnorm x * vnorm y), R.add_comm (vnorm x * vnorm y + vnorm x * vnorm y),
        ← R.add_assoc]
  rw [hexp, hrhs]
  exact R.add_le_add_left _ (R.add_le_add hre hre)

theorem vnorm_neg {n : Nat} (x : Vec n) : vnorm (vneg x) = vnorm x := by
  unfold vnorm vnormSq vneg
  congr 1; apply finSumR_congr; intro i
  unfold C.normSq
  change (- (x i).re) * (- (x i).re) + (- (x i).im) * (- (x i).im) = _
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]

theorem vnorm_sub_le {n : Nat} (x y : Vec n) : vnorm (vsub x y) ≤ vnorm x + vnorm y := by
  have h : vsub x y = vadd x (vneg y) := funext (fun i => C.sub_eq_add_neg _ _)
  rw [h, ← vnorm_neg y]; exact vnorm_add_le x (vneg y)

/-! ### Matrix Algebra & Frobenius / Operator Norm Bounds -/

theorem mmul_assoc {m k l n : Nat} (A : Mat m k) (B : Mat k l) (D : Mat l n) :
    mmul (mmul A B) D = mmul A (mmul B D) := by
  funext i j; unfold mmul
  rw [finSumC_congr (fun t => (finSumC_mul_right _ _).symm)]
  rw [finSumC_swap]
  apply finSumC_congr; intro s
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun t => C.mul_assoc _ _ _)

theorem mvmul_mmul {m k n : Nat} (A : Mat m k) (B : Mat k n) (x : Vec n) :
    mvmul (mmul A B) x = mvmul A (mvmul B x) := by
  funext i; unfold mvmul mmul
  rw [finSumC_congr (fun j => (finSumC_mul_right _ _).symm)]
  rw [finSumC_swap]
  apply finSumC_congr; intro t
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun j => C.mul_assoc _ _ _)

theorem mvmul_add {m n : Nat} (A : Mat m n) (x y : Vec n) :
    mvmul A (vadd x y) = vadd (mvmul A x) (mvmul A y) := by
  funext i; unfold mvmul vadd
  rw [← finSumC_add]
  exact finSumC_congr (fun j => C.mul_add _ _ _)

theorem mvmul_sub {m n : Nat} (A : Mat m n) (x y : Vec n) :
    mvmul A (vsub x y) = vsub (mvmul A x) (mvmul A y) := by
  funext i; unfold mvmul vsub
  rw [← finSumC_sub]
  exact finSumC_congr (fun j => C.mul_sub _ _ _)

theorem mvmul_smul {m n : Nat} (A : Mat m n) (c : C) (x : Vec n) :
    mvmul A (vsmul c x) = vsmul c (mvmul A x) := by
  funext i; unfold mvmul vsmul
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun j => by rw [← C.mul_assoc, C.mul_comm (A i j) c, C.mul_assoc])

theorem add_mvmul {m n : Nat} (A B : Mat m n) (x : Vec n) :
    mvmul (madd A B) x = vadd (mvmul A x) (mvmul B x) := by
  funext i; unfold mvmul madd vadd
  rw [← finSumC_add]
  exact finSumC_congr (fun j => C.add_mul _ _ _)

theorem sub_mvmul {m n : Nat} (A B : Mat m n) (x : Vec n) :
    mvmul (msub A B) x = vsub (mvmul A x) (mvmul B x) := by
  funext i; unfold mvmul msub vsub
  rw [← finSumC_sub]
  exact finSumC_congr (fun j => C.sub_mul _ _ _)

theorem mmul_add {m k n : Nat} (A : Mat m k) (B D : Mat k n) :
    mmul A (madd B D) = madd (mmul A B) (mmul A D) := by
  funext i j; unfold mmul madd; rw [← finSumC_add]
  exact finSumC_congr (fun t => C.mul_add _ _ _)

theorem add_mmul {m k n : Nat} (A B : Mat m k) (D : Mat k n) :
    mmul (madd A B) D = madd (mmul A D) (mmul B D) := by
  funext i j; unfold mmul madd; rw [← finSumC_add]
  exact finSumC_congr (fun t => C.add_mul _ _ _)

theorem mmul_sub {m k n : Nat} (A : Mat m k) (B D : Mat k n) :
    mmul A (msub B D) = msub (mmul A B) (mmul A D) := by
  funext i j; unfold mmul msub; rw [← finSumC_sub]
  exact finSumC_congr (fun t => C.mul_sub _ _ _)

theorem sub_mmul {m k n : Nat} (A B : Mat m k) (D : Mat k n) :
    mmul (msub A B) D = msub (mmul A D) (mmul B D) := by
  funext i j; unfold mmul msub; rw [← finSumC_sub]
  exact finSumC_congr (fun t => C.sub_mul _ _ _)

theorem mid_mmul {m n : Nat} (A : Mat m n) : mmul mid A = A := by
  funext i j; unfold mmul mid
  have h : finSumC m (fun t => (if i = t then (1 : C) else 0) * A t j) =
      finSumC m (fun t => if t = i then A i j else 0) :=
    finSumC_congr (fun t => by
      by_cases ht : t = i
      · subst ht; simp [C.one_mul]
      · have ht' : i ≠ t := fun he => ht he.symm
        simp only [ht, ht', ↓reduceIte, C.zero_mul])
  rw [h]; exact finSumC_delta i (A i j)

theorem mmul_mid {m n : Nat} (A : Mat m n) : mmul A mid = A := by
  funext i j; unfold mmul mid
  have h : finSumC n (fun t => A i t * (if t = j then (1 : C) else 0)) =
      finSumC n (fun t => if t = j then A i j else 0) :=
    finSumC_congr (fun t => by
      by_cases ht : t = j
      · subst ht; simp [C.mul_one]
      · simp only [ht, ↓reduceIte, C.mul_zero])
  rw [h]; exact finSumC_delta j (A i j)

theorem mvmul_mid {n : Nat} (x : Vec n) : mvmul mid x = x := by
  funext i; unfold mvmul mid
  have h : finSumC n (fun j => (if i = j then (1 : C) else 0) * x j) =
      finSumC n (fun j => if j = i then x i else 0) :=
    finSumC_congr (fun j => by
      by_cases hj : j = i
      · subst hj; simp [C.one_mul]
      · have hj' : i ≠ j := fun he => hj he.symm
        simp only [hj, hj', ↓reduceIte, C.zero_mul])
  rw [h]; exact finSumC_delta i (x i)

theorem madj_madj {m n : Nat} (A : Mat m n) : madj (madj A) = A := by
  funext i j; unfold madj; exact C.conj_conj _

theorem madj_mmul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    madj (mmul A B) = mmul (madj B) (madj A) := by
  funext i j; unfold madj mmul
  rw [finSumC_conj]
  exact finSumC_congr (fun t => by rw [C.conj_mul, C.mul_comm])

theorem vdot_mvmul {m n : Nat} (x : Vec m) (A : Mat m n) (y : Vec n) :
    vdot x (mvmul A y) = vdot (mvmul (madj A) x) y := by
  unfold vdot mvmul madj
  rw [finSumC_congr (fun i => (finSumC_mul_left _ _).symm)]
  rw [finSumC_swap]
  apply finSumC_congr; intro j
  rw [finSumC_conj, ← finSumC_mul_right]
  exact finSumC_congr (fun i => by
    rw [C.conj_mul, C.conj_conj, C.mul_comm (A i j) (C.conj (x i)), C.mul_assoc])

def OpNormLe {m n : Nat} (A : Mat m n) (M : R) : Prop :=
  (0 : R) ≤ M ∧ ∀ x : Vec n, vnorm (mvmul A x) ≤ M * vnorm x

theorem opNormLe_mmul {m k n : Nat} {A : Mat m k} {B : Mat k n} {Ma Mb : R}
    (hA : OpNormLe A Ma) (hB : OpNormLe B Mb) : OpNormLe (mmul A B) (Ma * Mb) := by
  refine ⟨R.mul_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [mvmul_mmul, R.mul_assoc]
  exact R.le_trans (hA.2 (mvmul B x)) (R.mul_le_mul_of_nonneg_left (hB.2 x) hA.1)

theorem opNormLe_add {m n : Nat} {A B : Mat m n} {Ma Mb : R}
    (hA : OpNormLe A Ma) (hB : OpNormLe B Mb) : OpNormLe (madd A B) (Ma + Mb) := by
  refine ⟨by have h := R.add_le_add hA.1 hB.1; rw [R.add_zero] at h; exact h, fun x => ?_⟩
  rw [add_mvmul, R.add_mul]
  exact R.le_trans (vnorm_add_le _ _) (R.add_le_add (hA.2 x) (hB.2 x))

theorem opNormLe_sub {m n : Nat} {A B : Mat m n} {Ma Mb : R}
    (hA : OpNormLe A Ma) (hB : OpNormLe B Mb) : OpNormLe (msub A B) (Ma + Mb) := by
  refine ⟨by have h := R.add_le_add hA.1 hB.1; rw [R.add_zero] at h; exact h, fun x => ?_⟩
  rw [sub_mvmul, R.add_mul]
  exact R.le_trans (vnorm_sub_le _ _) (R.add_le_add (hA.2 x) (hB.2 x))

theorem opNormLe_isometry {m n : Nat} {Q : Mat m n} (hQ : mmul (madj Q) Q = mid) :
    OpNormLe Q 1 := by
  refine ⟨R.zero_lt_one.1, fun x => ?_⟩
  rw [R.one_mul]
  have hsq : vnormSq (mvmul Q x) = vnormSq x := by
    have h := congrArg C.re (show vdot (mvmul Q x) (mvmul Q x) = vdot x x by
      rw [vdot_mvmul, ← mvmul_mmul, hQ, mvmul_mid])
    rw [vdot_self, vdot_self] at h; exact h
  unfold vnorm; rw [hsq]; exact R.le_refl _

theorem opNormLe_madj {m n : Nat} {A : Mat m n} {M : R} (hA : OpNormLe A M) :
    OpNormLe (madj A) M := by
  refine ⟨hA.1, fun x => ?_⟩
  let y := mvmul (madj A) x
  by_cases hy : vnorm y = 0
  · rw [hy]; exact R.mul_nonneg hA.1 (vnorm_nonneg x)
  · have hypos : (0 : R) < vnorm y := ⟨vnorm_nonneg y, fun h => hy h.symm⟩
    have hsq : vnorm y * vnorm y ≤ M * vnorm x * vnorm y := by
      have h1 : vnorm y * vnorm y = (vdot y y).re := by
        rw [vnorm_sq, vdot_self]; rfl
      rw [h1]
      have hdot : vdot y y = vdot x (mvmul A y) := by
        have h1 : vdot x (mvmul A y) = vdot (mvmul (madj A) x) y := vdot_mvmul x A y
        exact h1.symm
      rw [hdot]
      have h2 := R.le_trans (C.re_le_abs _) (vdot_cauchy_schwarz x (mvmul A y))
      have h3 := R.mul_le_mul_of_nonneg_left (hA.2 y) (vnorm_nonneg x)
      rw [← R.mul_assoc, R.mul_comm (vnorm x) M] at h3
      exact R.le_trans h2 h3
    have hmul := R.mul_le_mul_of_nonneg_right hsq (R.inv_pos hypos).1
    simp only [R.mul_assoc, R.mul_inv_cancel hy, R.mul_one] at hmul
    exact hmul

theorem fnormSq_nonneg {m n : Nat} (A : Mat m n) : (0 : R) ≤ fnormSq A :=
  finSumR_nonneg (fun _ => finSumR_nonneg (fun _ => C.normSq_nonneg _))

theorem fnorm_nonneg {m n : Nat} (A : Mat m n) : (0 : R) ≤ fnorm A := R.sqrt_nonneg _
theorem fnorm_sq {m n : Nat} (A : Mat m n) : fnorm A * fnorm A = fnormSq A :=
  R.sqrt_sq (fnormSq_nonneg A)

theorem fnormSq_madj {m n : Nat} (A : Mat m n) : fnormSq (madj A) = fnormSq A := by
  unfold fnormSq madj
  rw [finSumR_swap]
  exact finSumR_congr (fun i => finSumR_congr (fun j => C.normSq_conj _))

theorem fnorm_madj {m n : Nat} (A : Mat m n) : fnorm (madj A) = fnorm A := by
  unfold fnorm; rw [fnormSq_madj]

theorem fnormSq_eq_zero_iff {m n : Nat} (A : Mat m n) : fnormSq A = 0 ↔ A = mzero := by
  constructor
  · intro h
    funext i j
    have h1 : finSumR n (fun c => C.normSq (A i c)) ≤ fnormSq A :=
      finSumR_single_le (fun r => finSumR_nonneg (fun c => C.normSq_nonneg (A r c))) i
    rw [h] at h1
    have hrow : finSumR n (fun c => C.normSq (A i c)) = 0 :=
      R.le_antisymm h1 (finSumR_nonneg (fun c => C.normSq_nonneg (A i c)))
    have h2 := finSumR_single_le (fun c => C.normSq_nonneg (A i c)) j
    rw [hrow] at h2
    exact (C.normSq_eq_zero_iff (A i j)).mp (R.le_antisymm h2 (C.normSq_nonneg (A i j)))
  · intro h; subst h; unfold fnormSq mzero
    have hinner : ∀ _ : Fin m, finSumR n (fun _ : Fin n => C.normSq 0) = 0 := fun _ => by
      have hc : finSumR n (fun _ : Fin n => C.normSq 0) = finSumR n (fun _ : Fin n => (0 : R)) :=
        finSumR_congr (fun _ => (C.normSq_eq_zero_iff 0).mpr rfl)
      rw [hc]; exact finSumR_zero n
    rw [finSumR_congr hinner]; exact finSumR_zero m

theorem fnorm_eq_zero_iff {m n : Nat} (A : Mat m n) : fnorm A = 0 ↔ A = mzero := by
  constructor
  · intro h
    have hsq : fnormSq A = 0 := by rw [← fnorm_sq A, h, R.zero_mul]
    exact (fnormSq_eq_zero_iff A).mp hsq
  · intro h; subst h; unfold fnorm
    rw [(fnormSq_eq_zero_iff mzero).mpr rfl]; exact R.sqrt_zero

theorem fnorm_mmul_le_left {m k n : Nat} {A : Mat m k} {M : R} (hA : OpNormLe A M) (X : Mat k n) :
    fnorm (mmul A X) ≤ M * fnorm X := by
  apply R.sqrt_le_of_le_sq (fnormSq_nonneg _) (R.mul_nonneg hA.1 (fnorm_nonneg X))
  have hrhs : (M * fnorm X) * (M * fnorm X) = (M * M) * fnormSq X := by
    rw [R.mul_assoc, ← R.mul_assoc (fnorm X) M, R.mul_comm (fnorm X) M,
        R.mul_assoc M, ← R.mul_assoc M M, fnorm_sq]
  rw [hrhs]
  unfold fnormSq
  rw [finSumR_swap, finSumR_swap (fun i j => C.normSq (X i j)), ← finSumR_mul_left]
  apply finSumR_le; intro j
  let xj : Vec k := fun t => X t j
  have hcol : finSumR m (fun i => C.normSq (mmul A X i j)) = vnormSq (mvmul A xj) := rfl
  have hcolX : finSumR k (fun t => C.normSq (X t j)) = vnormSq xj := rfl
  rw [hcol, hcolX, ← vnorm_sq (mvmul A xj), ← vnorm_sq xj]
  have h1 := hA.2 xj
  have h2 := R.mul_le_mul_of_nonneg_left h1 (vnorm_nonneg (mvmul A xj))
  have h3 := R.mul_le_mul_of_nonneg_right h1 (R.mul_nonneg hA.1 (vnorm_nonneg xj))
  have h4 := R.le_trans h2 h3
  rw [R.mul_assoc, ← R.mul_assoc (vnorm xj) M, R.mul_comm (vnorm xj) M,
      R.mul_assoc M, ← R.mul_assoc M M] at h4
  exact h4

theorem fnorm_mmul_le_right {m k n : Nat} (X : Mat m k) {B : Mat k n} {M : R} (hB : OpNormLe B M) :
    fnorm (mmul X B) ≤ fnorm X * M := by
  rw [← fnorm_madj (mmul X B), madj_mmul, R.mul_comm (fnorm X) M, ← fnorm_madj X]
  exact fnorm_mmul_le_left (opNormLe_madj hB) (madj X)

theorem opNormLe_of_fnorm {m n : Nat} (A : Mat m n) : OpNormLe A (fnorm A) := by
  refine ⟨fnorm_nonneg A, fun x => ?_⟩
  apply R.sqrt_le_of_le_sq (vnormSq_nonneg _) (R.mul_nonneg (fnorm_nonneg A) (vnorm_nonneg x))
  have hrhs : (fnorm A * vnorm x) * (fnorm A * vnorm x) = fnormSq A * vnormSq x := by
    rw [R.mul_assoc, ← R.mul_assoc (vnorm x) (fnorm A), R.mul_comm (vnorm x) (fnorm A),
        R.mul_assoc (fnorm A), ← R.mul_assoc (fnorm A) (fnorm A), fnorm_sq, vnorm_sq]
  rw [hrhs]
  unfold vnormSq fnormSq
  rw [R.mul_comm _ (finSumR n _), ← finSumR_mul_left]
  apply finSumR_le; intro i
  let rowi : Vec n := fun j => C.conj (A i j)
  have hrow : mvmul A x i = vdot rowi x := by
    unfold mvmul vdot rowi; exact finSumC_congr (fun j => by rw [C.conj_conj])
  rw [hrow, R.mul_comm (finSumR n (fun i => C.normSq (x i)))]
  have hcs := vdot_cauchy_schwarz_sq rowi x
  have hrowSq : vnormSq rowi = finSumR n (fun j => C.normSq (A i j)) := by
    unfold vnormSq rowi; exact finSumR_congr (fun j => C.normSq_conj _)
  rw [hrowSq] at hcs; exact hcs

theorem fnorm_le_sqrt_mul_op {m n : Nat} {A : Mat m n} {M : R} (hA : OpNormLe A M) :
    fnorm A ≤ R.sqrt (R.ofNat n) * M := by
  have hnn_n : (0 : R) ≤ R.ofNat n := by
    apply R.ofRat_le_ofRat.mpr
    rw [Rat.le_iff]; change (0 : Int) * 1 ≤ (n : Int) * 1; omega
  apply R.sqrt_le_of_le_sq (fnormSq_nonneg A) (R.mul_nonneg (R.sqrt_nonneg _) hA.1)
  have hrhs : (R.sqrt (R.ofNat n) * M) * (R.sqrt (R.ofNat n) * M) = R.ofNat n * (M * M) := by
    rw [R.mul_assoc, ← R.mul_assoc M (R.sqrt (R.ofNat n)), R.mul_comm M (R.sqrt (R.ofNat n)),
        R.mul_assoc (R.sqrt (R.ofNat n)), ← R.mul_assoc (R.sqrt (R.ofNat n)), R.sqrt_sq hnn_n]
  rw [hrhs]
  unfold fnormSq
  rw [finSumR_swap]
  have hconst_gen : ∀ (k : Nat) (c : R), finSumR k (fun _ : Fin k => c) = R.ofNat k * c := by
    intro k c
    induction k with
    | zero => unfold finSumR; exact (R.zero_mul _).symm
    | succ l ih =>
      unfold finSumR; rw [ih]
      have hsucc : R.ofNat (l + 1) = R.ofNat l + 1 := by
        change R.ofRat ((l + 1 : Nat) : Rat) = R.ofRat (l : Rat) + R.ofRat 1
        rw [← R.ofRat_add]; congr 1
        change ((l + 1 : Int) : Rat) = ((l : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add]
      rw [hsucc, R.add_mul, R.one_mul]
  rw [← hconst_gen n (M * M)]
  apply finSumR_le; intro j
  have hcol : finSumR m (fun i => C.normSq (A i j)) = vnormSq (mvmul A (vbasis j)) := by
    unfold vnormSq; apply finSumR_congr; intro i; congr 1
    unfold mvmul vbasis
    have h : finSumC n (fun t => A i t * (if t = j then (1 : C) else 0)) =
        finSumC n (fun t => if t = j then A i j else 0) :=
      finSumC_congr (fun t => by
        by_cases ht : t = j
        · subst ht; simp [C.mul_one]
        · simp only [ht, ↓reduceIte, C.mul_zero])
    rw [h]; exact (finSumC_delta j (A i j)).symm
  have hbasis_norm : vnorm (vbasis j) = 1 := by
    have hsq : vnormSq (vbasis j) = 1 := by
      have h := congrArg C.re (show vdot (vbasis j) (vbasis j) = 1 by
        unfold vdot vbasis
        have hc : finSumC n (fun t => C.conj (if t = j then (1 : C) else 0) * (if t = j then (1 : C) else 0)) =
            finSumC n (fun t => if t = j then (1 : C) else 0) :=
          finSumC_congr (fun t => by
            by_cases ht : t = j
            · subst ht; simp [C.conj_one, C.one_mul]
            · simp only [ht, ↓reduceIte, C.conj_zero, C.zero_mul])
        rw [hc]; exact finSumC_delta j 1)
      rw [vdot_self] at h; exact h
    unfold vnorm; rw [hsq]
    have h1 := R.sqrt_sq_self R.zero_lt_one.1; rw [R.one_mul] at h1; exact h1
  rw [hcol, ← vnorm_sq]
  have h1 := hA.2 (vbasis j); rw [hbasis_norm, R.mul_one] at h1
  exact R.le_trans (R.mul_le_mul_of_nonneg_left h1 (vnorm_nonneg _))
    (R.mul_le_mul_of_nonneg_right h1 hA.1)

/-! ### Frobenius Cauchy-Schwarz and Triangle Inequality -/

theorem fdot_cauchy_schwarz {m n : Nat} (A B : Mat m n) :
    C.abs (fdot A B) ≤ fnorm A * fnorm B := by
  have htri : ∀ (k : Nat) (f : Fin k → C), C.abs (finSumC k f) ≤ finSumR k (fun i => C.abs (f i)) := by
    intro k f
    induction k with
    | zero => unfold finSumC finSumR; exact C.abs_zero ▸ R.le_refl 0
    | succ k ih =>
      unfold finSumC finSumR
      exact R.le_trans (C.abs_add_le _ _) (R.add_le_add (ih _) (R.le_refl _))
  have hvdot_real : ∀ (k : Nat) (a b : Fin k → R),
      vdot (fun i => C.ofR (a i)) (fun i => C.ofR (b i)) = C.ofR (finSumR k (fun i => a i * b i)) := by
    intro k a b
    induction k with
    | zero => rfl
    | succ l ih =>
      unfold vdot
      change finSumC l (fun i => C.conj (C.ofR (a i.castSucc)) * C.ofR (b i.castSucc)) +
        C.conj (C.ofR (a (Fin.last l))) * C.ofR (b (Fin.last l)) =
        C.ofR (finSumR l (fun i => a i.castSucc * b i.castSucc) + a (Fin.last l) * b (Fin.last l))
      have ih' := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      unfold vdot at ih'
      rw [ih']
      apply C.ext
      · change finSumR l (fun i => a i.castSucc * b i.castSucc) +
          (a (Fin.last l) * b (Fin.last l) - (-0) * 0) =
          finSumR l (fun i => a i.castSucc * b i.castSucc) + a (Fin.last l) * b (Fin.last l)
        rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      · change (0 : R) + (a (Fin.last l) * 0 + (-0) * b (Fin.last l)) = 0
        rw [R.mul_zero, R.neg_zero, R.zero_mul, R.add_zero, R.add_zero]
  have hreal_cs : ∀ (k : Nat) (a b : Fin k → R),
      (finSumR k (fun i => a i * b i)) * (finSumR k (fun i => a i * b i)) ≤
      (finSumR k (fun i => a i * a i)) * (finSumR k (fun i => b i * b i)) := by
    intro k a b
    let va : Vec k := fun i => C.ofR (a i)
    let vb : Vec k := fun i => C.ofR (b i)
    have hcs := vdot_cauchy_schwarz_sq va vb
    have hvdot : vdot va vb = C.ofR (finSumR k (fun i => a i * b i)) := hvdot_real k a b
    have hva : vnormSq va = finSumR k (fun i => a i * a i) := by
      unfold vnormSq va C.normSq
      exact finSumR_congr (fun i => by change a i * a i + 0 * 0 = a i * a i; rw [R.zero_mul, R.add_zero])
    have hvb : vnormSq vb = finSumR k (fun i => b i * b i) := by
      unfold vnormSq vb C.normSq
      exact finSumR_congr (fun i => by change b i * b i + 0 * 0 = b i * b i; rw [R.zero_mul, R.add_zero])
    rw [hvdot, hva, hvb] at hcs
    unfold C.normSq at hcs
    change finSumR k (fun i => a i * b i) * finSumR k (fun i => a i * b i) + 0 * 0 ≤ _ at hcs
    rw [R.zero_mul, R.add_zero] at hcs; exact hcs
  have h1 : C.abs (fdot A B) ≤ finSumR m (fun i => vnorm (A i) * vnorm (B i)) := by
    unfold fdot
    exact R.le_trans (htri m _) (finSumR_le (fun i => vdot_cauchy_schwarz (A i) (B i)))
  have h2 : finSumR m (fun i => vnorm (A i) * vnorm (B i)) ≤ fnorm A * fnorm B := by
    have hnn := finSumR_nonneg (fun i => R.mul_nonneg (vnorm_nonneg (A i)) (vnorm_nonneg (B i)))
    rw [← R.sqrt_sq_self hnn]
    apply R.sqrt_le_of_le_sq (R.sq_nonneg _) (R.mul_nonneg (fnorm_nonneg A) (fnorm_nonneg B))
    have hcs := hreal_cs m (fun i => vnorm (A i)) (fun i => vnorm (B i))
    have hA_eq : finSumR m (fun i => vnorm (A i) * vnorm (A i)) = fnormSq A := by
      unfold fnormSq; exact finSumR_congr (fun i => vnorm_sq (A i))
    have hB_eq : finSumR m (fun i => vnorm (B i) * vnorm (B i)) = fnormSq B := by
      unfold fnormSq; exact finSumR_congr (fun i => vnorm_sq (B i))
    rw [hA_eq, hB_eq] at hcs
    have hrhs : (fnorm A * fnorm B) * (fnorm A * fnorm B) = fnormSq A * fnormSq B := by
      rw [R.mul_assoc, ← R.mul_assoc (fnorm B) (fnorm A), R.mul_comm (fnorm B) (fnorm A),
          R.mul_assoc (fnorm A), ← R.mul_assoc (fnorm A), fnorm_sq, fnorm_sq]
    rw [hrhs]; exact hcs
  exact R.le_trans h1 h2

theorem fnorm_add_le {m n : Nat} (A B : Mat m n) : fnorm (madd A B) ≤ fnorm A + fnorm B := by
  apply R.sqrt_le_of_le_sq (fnormSq_nonneg _) (by
    have h := R.add_le_add (fnorm_nonneg A) (fnorm_nonneg B); rw [R.add_zero] at h; exact h)
  have h1 : fnormSq (madd A B) ≤ fnormSq A + fnormSq B + (fnorm A * fnorm B + fnorm A * fnorm B) := by
    have hexp : fnormSq (madd A B) = fnormSq A + fnormSq B + ((fdot A B).re + (fdot A B).re) := by
      have hrow : ∀ i : Fin m, vnormSq (vadd (A i) (B i)) =
          vnormSq (A i) + vnormSq (B i) + ((vdot (A i) (B i)).re + (vdot (A i) (B i)).re) := by
        intro i
        have h := congrArg C.re (show vdot (vadd (A i) (B i)) (vadd (A i) (B i)) =
            vdot (A i) (A i) + vdot (B i) (B i) + (vdot (A i) (B i) + vdot (B i) (A i)) by
          rw [vdot_add_left, vdot_add_right, vdot_add_right]
          rw [C.add_assoc, C.add_assoc, ← C.add_assoc (vdot (A i) (B i)),
              C.add_comm (vdot (A i) (B i) + vdot (B i) (A i)) (vdot (B i) (B i)), ← C.add_assoc])
        rw [vdot_self, vdot_self, vdot_self] at h
        have hsym : (vdot (B i) (A i)).re = (vdot (A i) (B i)).re := by
          rw [← vdot_conj_symm (A i) (B i)]; rfl
        change vnormSq (vadd (A i) (B i)) = _ + ((vdot (A i) (B i)).re + (vdot (B i) (A i)).re) at h
        rw [hsym] at h; exact h
      unfold fnormSq madd fdot
      change finSumR m (fun i => vnormSq (vadd (A i) (B i))) = _
      rw [finSumR_congr hrow, finSumR_add, finSumR_add, finSumR_add, finSumC_re]
      rfl
    rw [hexp]
    have hre : (fdot A B).re ≤ fnorm A * fnorm B :=
      R.le_trans (C.re_le_abs _) (fdot_cauchy_schwarz A B)
    exact R.add_le_add_left _ (R.add_le_add hre hre)
  have hrhs : (fnorm A + fnorm B) * (fnorm A + fnorm B) =
      fnormSq A + fnormSq B + (fnorm A * fnorm B + fnorm A * fnorm B) := by
    rw [R.add_mul, R.mul_add, R.mul_add, fnorm_sq, fnorm_sq, R.mul_comm (fnorm B) (fnorm A),
        R.add_assoc, ← R.add_assoc (fnorm A * fnorm B), R.add_comm (fnorm A * fnorm B + fnorm A * fnorm B),
        ← R.add_assoc]
  rw [hrhs]; exact h1

theorem fnorm_neg {m n : Nat} (A : Mat m n) : fnorm (mneg A) = fnorm A := by
  unfold fnorm fnormSq mneg
  congr 1; apply finSumR_congr; intro i; apply finSumR_congr; intro j
  unfold C.normSq
  change (-(A i j).re) * (-(A i j).re) + (-(A i j).im) * (-(A i j).im) = _
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]

theorem fnorm_sub_le {m n : Nat} (A B : Mat m n) : fnorm (msub A B) ≤ fnorm A + fnorm B := by
  have h : msub A B = madd A (mneg B) := funext (fun i => funext (fun j => C.sub_eq_add_neg _ _))
  rw [h, ← fnorm_neg B]; exact fnorm_add_le A (mneg B)

/-! ## Section 3: Inductive Gaussian Elimination over `C` -/

theorem finSumC_succ_head {k : Nat} (f : Fin (k + 1) → C) :
    finSumC (k + 1) f = f 0 + finSumC k (fun i => f i.succ) := by
  induction k with
  | zero =>
    change (0 + f 0) = f 0 + 0
    rw [C.zero_add, C.add_zero]
  | succ l ih =>
    change finSumC (l + 1) (fun i => f i.castSucc) + f (Fin.last (l + 1)) =
      f 0 + (finSumC l (fun i => f i.castSucc.succ) + f (Fin.last (l + 1)))
    rw [ih (fun i => f i.castSucc), C.add_assoc]
    rfl

theorem finSumC_swap_perm {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → C) :
    finSumC (k + 1) (fun i => f (if i = 0 then p else if i = p then 0 else i)) =
    finSumC (k + 1) f := by
  by_cases hp : p = 0
  · subst hp
    exact finSumC_congr (fun i => by by_cases h : i = 0 <;> simp [h])
  · -- Prove by comparing termwise with a delta decomposition:
    -- g(i) - f(i) is nonzero only at i = 0 (value f p - f 0) and i = p (value f 0 - f p), whose sum is 0!
    let swap : Fin (k + 1) → Fin (k + 1) := fun i => if i = 0 then p else if i = p then 0 else i
    have hdiff : ∀ i : Fin (k + 1),
        f (swap i) - f i = (if i = 0 then f p - f 0 else 0) + (if i = p then f 0 - f p else 0) := by
      intro i
      by_cases h0 : i = 0
      · subst h0
        have h0p : (0 : Fin (k + 1)) ≠ p := fun h => hp h.symm
        simp only [swap, ↓reduceIte, h0p, C.add_zero]
      · by_cases hip : i = p
        · subst hip
          simp only [swap, h0, ↓reduceIte, C.zero_add]
        · simp only [swap, h0, hip, ↓reduceIte, C.sub_self, C.add_zero]
    have hsum : finSumC (k + 1) (fun i => f (swap i)) - finSumC (k + 1) f = 0 := by
      rw [← finSumC_sub, finSumC_congr hdiff, finSumC_add, finSumC_delta, finSumC_delta]
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, ← C.add_assoc (-f 0) (f 0),
          C.neg_add_cancel, C.zero_add, C.add_neg_cancel]
    have h2 := congrArg (fun z => z + finSumC (k + 1) f) hsum
    rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero, C.zero_add] at h2
    exact h2

theorem mat_injective_imp_surjective {N : Nat} (A : Mat N N)
    (hinj : ∀ x : Vec N, mvmul A x = vzero → x = vzero) :
    ∀ b : Vec N, ∃ x : Vec N, mvmul A x = b := by
  induction N with
  | zero =>
    intro b; refine ⟨Fin.elim0, funext (fun i => Fin.elim0 i)⟩
  | succ k ih =>
    intro b
    -- Step 1: Find a nonzero entry A p 0 in column 0
    have hex_piv : ∃ p : Fin (k + 1), A p 0 ≠ 0 := by
      apply Classical.byContradiction; intro hno
      have hcol0 : mvmul A (vbasis 0) = vzero := by
        funext i; unfold mvmul vbasis vzero
        have h1 : finSumC (k + 1) (fun j => A i j * (if j = 0 then (1 : C) else 0)) =
            finSumC (k + 1) (fun j => if j = 0 then A i 0 else 0) :=
          finSumC_congr (fun j => by
            by_cases hj : j = 0
            · subst hj; simp [C.mul_one]
            · simp only [hj, ↓reduceIte, C.mul_zero])
        rw [h1, finSumC_delta]
        exact Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
      have hv0 := congrFun (hinj (vbasis 0) hcol0) 0
      unfold vbasis vzero at hv0
      simp only [↓reduceIte] at hv0
      exact R.zero_ne_one (congrArg C.re hv0).symm
    obtain ⟨p, hp⟩ := hex_piv
    -- Step 2: Swap row 0 and row p
    let sw : Fin (k + 1) → Fin (k + 1) := fun i => if i = 0 then p else if i = p then 0 else i
    have hsw_inv : ∀ i, sw (sw i) = i := by
      intro i; dsimp only [sw]
      by_cases h0 : i = 0
      · subst h0; by_cases hp0 : p = 0
        · subst hp0; simp
        · simp [hp0]
      · by_cases hip : i = p
        · subst hip; simp
        · simp [h0, hip]
    let A' : Mat (k + 1) (k + 1) := fun i j => A (sw i) j
    let b' : Vec (k + 1) := fun i => b (sw i)
    have hA'00 : A' 0 0 ≠ 0 := by
      change A (sw 0) 0 ≠ 0; dsimp only [sw]; simp only [↓reduceIte]; exact hp
    have hA'inj : ∀ x : Vec (k + 1), mvmul A' x = vzero → x = vzero := by
      intro x hx; apply hinj x; funext i
      have h1 := congrFun hx (sw i)
      change mvmul A x (sw (sw i)) = 0 at h1
      rw [hsw_inv i] at h1; exact h1
    -- Step 3: Form k × k Schur complement S
    let pivInv : C := (A' 0 0)⁻¹
    let S : Mat k k := fun i j => A' i.succ j.succ - A' i.succ 0 * pivInv * A' 0 j.succ
    have hS_row : ∀ (y : Vec k) (x0 : C) (i : Fin k),
        mvmul S y i =
          finSumC k (fun j => A' i.succ j.succ * y j) -
          A' i.succ 0 * pivInv * finSumC k (fun j => A' 0 j.succ * y j) := by
      intro y _ i; unfold mvmul S
      rw [finSumC_congr (fun j => C.sub_mul _ _ _), finSumC_sub, ← finSumC_mul_left]
      congr 1; exact finSumC_congr (fun j => C.mul_assoc _ _ _)
    have hSinj : ∀ y : Vec k, mvmul S y = vzero → y = vzero := by
      intro y hy
      let x0 : C := -(pivInv * finSumC k (fun j => A' 0 j.succ * y j))
      let x : Vec (k + 1) := Fin.cases x0 y
      have hAx : mvmul A' x = vzero := by
        funext i
        cases i using Fin.cases with
        | zero =>
          unfold mvmul vzero; rw [finSumC_succ_head]
          change A' 0 0 * x0 + finSumC k (fun j => A' 0 j.succ * y j) = 0
          dsimp only [x0, pivInv]
          rw [C.mul_neg, ← C.mul_assoc, C.mul_inv_cancel hA'00, C.one_mul, C.neg_add_cancel]
        | succ i0 =>
          unfold mvmul vzero; rw [finSumC_succ_head]
          change A' i0.succ 0 * x0 + finSumC k (fun j => A' i0.succ j.succ * y j) = 0
          have hSi := congrFun hy i0
          rw [hS_row y x0 i0] at hSi
          dsimp only [x0]
          rw [C.mul_neg, ← C.mul_assoc, C.add_comm, ← C.sub_eq_add_neg]
          exact hSi
      have hx0 := hA'inj x hAx
      funext j
      exact congrFun hx0 j.succ
    -- Step 4: Solve S y = rhs by IH, then back-substitute x0
    let rhs : Vec k := fun i => b' i.succ - A' i.succ 0 * pivInv * b' 0
    obtain ⟨y, hy⟩ := ih S hSinj rhs
    let x0 : C := pivInv * (b' 0 - finSumC k (fun j => A' 0 j.succ * y j))
    let x : Vec (k + 1) := Fin.cases x0 y
    refine ⟨x, ?_⟩
    have hA'x : mvmul A' x = b' := by
      funext i
      cases i using Fin.cases with
      | zero =>
        unfold mvmul; rw [finSumC_succ_head]
        change A' 0 0 * x0 + finSumC k (fun j => A' 0 j.succ * y j) = b' 0
        dsimp only [x0, pivInv]
        rw [← C.mul_assoc, C.mul_inv_cancel hA'00, C.one_mul, C.sub_eq_add_neg,
            C.add_assoc, C.neg_add_cancel, C.add_zero]
      | succ i0 =>
        unfold mvmul; rw [finSumC_succ_head]
        change A' i0.succ 0 * x0 + finSumC k (fun j => A' i0.succ j.succ * y j) = b' i0.succ
        have hSi := congrFun hy i0
        rw [hS_row y x0 i0] at hSi
        dsimp only [rhs] at hSi
        dsimp only [x0]
        rw [C.mul_sub, C.mul_sub, ← C.mul_assoc, ← C.mul_assoc, C.sub_eq_add_neg,
            C.add_assoc, C.add_comm (-(A' i0.succ 0 * pivInv * finSumC k (fun j => A' 0 j.succ * y j))),
            ← C.sub_eq_add_neg, hSi, C.sub_eq_add_neg, C.add_comm (b' i0.succ),
            ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    funext i
    have h1 := congrFun hA'x (sw i)
    change mvmul A x (sw (sw i)) = b (sw (sw i)) at h1
    rw [hsw_inv i] at h1; exact h1

/-! ## Section 4: Sylvester Operator Separation & Invertibility -/

def sylvester {r d : Nat} (M2 : Mat r r) (M1 : Mat d d) (X : Mat r d) : Mat r d :=
  msub (mmul M2 X) (mmul X M1)

theorem sylvester_add {r d : Nat} (M2 : Mat r r) (M1 : Mat d d) (X Y : Mat r d) :
    sylvester M2 M1 (madd X Y) = madd (sylvester M2 M1 X) (sylvester M2 M1 Y) := by
  unfold sylvester; rw [mmul_add, add_mmul]
  funext i j; unfold madd msub
  rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add,
      C.add_assoc, C.add_assoc, ← C.add_assoc (mmul M2 Y i j),
      C.add_comm (mmul M2 Y i j) (-(mmul X M1 i j)), C.add_assoc]

theorem sylvester_sub {r d : Nat} (M2 : Mat r r) (M1 : Mat d d) (X Y : Mat r d) :
    sylvester M2 M1 (msub X Y) = msub (sylvester M2 M1 X) (sylvester M2 M1 Y) := by
  unfold sylvester; rw [mmul_sub, sub_mmul]
  funext i j; unfold msub
  simp only [C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_assoc]
  congr 1
  rw [C.add_comm (-(mmul M2 Y i j)), C.add_assoc, C.add_comm (-(mmul M2 Y i j)), ← C.add_assoc]

/-! ### Flatten `Mat r d ↔ Vec (r * d)` to Transfer Surjectivity to Sylvester -/

theorem sylvester_surjective {r d : Nat} (M2 : Mat r r) (M1 : Mat d d)
    (hinj : ∀ X : Mat r d, sylvester M2 M1 X = mzero → X = mzero) :
    ∀ RHS : Mat r d, ∃ X : Mat r d, sylvester M2 M1 X = RHS := by
  by_cases hd : d = 0
  · subst hd; intro RHS
    refine ⟨mzero, funext (fun _ => funext (fun j => Fin.elim0 j))⟩
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let finDiv : Fin (r * d) → Fin r := fun k =>
      ⟨k.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm r d ▸ k.isLt)⟩
    let finMod : Fin (r * d) → Fin d := fun k =>
      ⟨k.val % d, Nat.mod_lt k.val hdpos⟩
    let finPair : Fin r → Fin d → Fin (r * d) := fun i j =>
      ⟨i.val * d + j.val, by
        have hi : i.val + 1 ≤ r := i.isLt
        have hmul : (i.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d hi
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
    let toVec : Mat r d → Vec (r * d) := fun X k => X (finDiv k) (finMod k)
    let toMat : Vec (r * d) → Mat r d := fun v i j => v (finPair i j)
    have hdiv_pair : ∀ (i : Fin r) (j : Fin d), finDiv (finPair i j) = i := by
      intro i j; apply Fin.ext
      change (i.val * d + j.val) / d = i.val
      rw [Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod_pair : ∀ (i : Fin r) (j : Fin d), finMod (finPair i j) = j := by
      intro i j; apply Fin.ext
      change (i.val * d + j.val) % d = j.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have htoMat_toVec : ∀ X : Mat r d, toMat (toVec X) = X := by
      intro X; funext i j; dsimp only [toMat, toVec]; rw [hdiv_pair, hmod_pair]
    have htoVec_toMat : ∀ v : Vec (r * d), toVec (toMat v) = v := by
      intro v; funext k; dsimp only [toVec, toMat]
      congr 1; apply Fin.ext
      change (k.val / d) * d + k.val % d = k.val
      rw [Nat.mul_comm]; exact Nat.div_add_mod k.val d
    let K : Mat (r * d) (r * d) := fun row col =>
      let i := finDiv row
      let j := finMod row
      let p := finDiv col
      let q := finMod col
      (if q = j then M2 i p else 0) - (if p = i then M1 q j else 0)
    have hK_apply : ∀ X : Mat r d, mvmul K (toVec X) = toVec (sylvester M2 M1 X) := by
      intro X; funext row
      let i := finDiv row
      let j := finMod row
      have hfinSumC_cast : ∀ {a b : Nat} (h : a = b) (g : Fin a → C),
          finSumC a g = finSumC b (fun t => g ⟨t.val, h ▸ t.isLt⟩) := by
        intro a b h g; subst h; rfl
      have hsum_prod : ∀ (r' : Nat) (f : Fin (r' * d) → C),
          finSumC (r' * d) f = finSumC r' (fun p => finSumC d (fun q =>
            f ⟨p.val * d + q.val, by
              have hp : p.val + 1 ≤ r' := p.isLt
              have hmul : (p.val + 1) * d ≤ r' * d := Nat.mul_le_mul_right d hp
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩)) := by
        intro r' f
        induction r' with
        | zero =>
          rw [hfinSumC_cast (Nat.zero_mul d) f]; rfl
        | succ r0 ih =>
          have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → C),
              finSumC (a + b) g =
              finSumC a (fun u => g ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right a b)⟩) +
              finSumC b (fun v => g ⟨a + v.val, Nat.add_lt_add_left v.isLt a⟩) := by
            intro a b g
            induction b with
            | zero =>
              change finSumC a g = finSumC a (fun u => g ⟨u.val, _⟩) + 0
              rw [C.add_zero]; exact finSumC_congr (fun u => rfl)
            | succ b0 ihb =>
              change finSumC (a + b0) (fun t => g t.castSucc) + g (Fin.last (a + b0)) =
                finSumC a (fun u => g ⟨u.val, _⟩) +
                (finSumC b0 (fun v => g ⟨a + v.val, _⟩) + g ⟨a + b0, _⟩)
              rw [ihb (fun t => g t.castSucc), C.add_assoc]
              rfl
          have hmul_eq : (r0 + 1) * d = r0 * d + d := by rw [Nat.add_mul, Nat.one_mul]
          rw [hfinSumC_cast hmul_eq f, hsplit (r0 * d) d]
          have ih' := ih (fun u => f ⟨u.val, by
            have := Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right (r0 * d) d); omega⟩)
          change finSumC (r0 * d) _ + finSumC d _ =
            finSumC r0 (fun p => finSumC d (fun q => f ⟨p.val * d + q.val, _⟩)) +
            finSumC d (fun q => f ⟨r0 * d + q.val, _⟩)
          rw [ih']
      unfold mvmul
      rw [hsum_prod r]
      have hsimp_pq : ∀ (p : Fin r) (q : Fin d),
          K row (finPair p q) * toVec X (finPair p q) =
          (if q = j then M2 i p * X p j else 0) - (if p = i then X i q * M1 q j else 0) := by
        intro p q
        dsimp only [K, toVec, i, j]
        rw [hdiv_pair p q, hmod_pair p q, C.sub_mul]
        congr 1
        · by_cases hqj : q = finMod row
          · subst hqj; simp
          · simp only [hqj, ↓reduceIte, C.zero_mul]
        · by_cases hpi : p = finDiv row
          · subst hpi; simp [C.mul_comm]
          · simp only [hpi, ↓reduceIte, C.zero_mul]
      change finSumC r (fun p => finSumC d (fun q => K row (finPair p q) * toVec X (finPair p q))) = _
      rw [finSumC_congr (fun p => finSumC_congr (fun q => hsimp_pq p q))]
      rw [finSumC_congr (fun p => finSumC_sub _ _), finSumC_sub]
      dsimp only [toVec, sylvester, msub, mmul, i, j]
      congr 1
      · exact finSumC_congr (fun p => finSumC_delta (finMod row) (M2 (finDiv row) p * X p (finMod row)))
      · rw [finSumC_swap]
        exact finSumC_congr (fun q => finSumC_delta (finDiv row) (X (finDiv row) q * M1 q (finMod row)))
    have hKinj : ∀ v : Vec (r * d), mvmul K v = vzero → v = vzero := by
      intro v hv
      have h1 : toVec (sylvester M2 M1 (toMat v)) = vzero := by
        rw [← hK_apply, htoVec_toMat]; exact hv
      have h2 : sylvester M2 M1 (toMat v) = mzero := by
        rw [← htoMat_toVec (sylvester M2 M1 (toMat v)), h1]; rfl
      have h3 := hinj (toMat v) h2
      rw [← htoVec_toMat v, h3]; rfl
    intro RHS
    obtain ⟨v, hv⟩ := mat_injective_imp_surjective K hKinj (toVec RHS)
    refine ⟨toMat v, ?_⟩
    have h1 : toVec (sylvester M2 M1 (toMat v)) = toVec RHS := by
      rw [← hK_apply, htoVec_toMat]; exact hv
    rw [← htoMat_toVec (sylvester M2 M1 (toMat v)), h1, htoMat_toVec]

/-! ### Regime I: Numerical-Range Strip Separation Lower Bound -/

def NumRangeSeparated {d r : Nat} (M1 : Mat d d) (M2 : Mat r r) (δ : R) : Prop :=
  (0 : R) < δ ∧ ∃ (u : C) (c : R), C.abs u = 1 ∧
    (∀ x : Vec d, (c + δ) * vnormSq x ≤ (u * vdot x (mvmul M1 x)).re) ∧
    (∀ y : Vec r, (u * vdot y (mvmul M2 y)).re ≤ c * vnormSq y)

theorem sylvester_lower_bound_numRange {d r : Nat} {M1 : Mat d d} {M2 : Mat r r} {δ : R}
    (hsep : NumRangeSeparated M1 M2 δ) (X : Mat r d) :
    δ * fnorm X ≤ fnorm (sylvester M2 M1 X) := by
  obtain ⟨hδ, u, c, hu, hM1, hM2⟩ := hsep
  -- Step 1: Compute Re(u * fdot X (X M1 - M2 X)) ≥ δ * fnormSq X
  have hterm1 : fdot X (mmul X M1) = finSumC r (fun i =>
      let vi : Vec d := fun k => C.conj (X i k)
      vdot vi (mvmul M1 vi)) := by
    unfold fdot mmul vdot mvmul
    apply finSumC_congr; intro i
    rw [finSumC_congr (fun j => (finSumC_mul_left _ _).symm)]
    rw [finSumC_swap]
    apply finSumC_congr; intro k
    rw [← finSumC_mul_left]
    apply finSumC_congr; intro j
    rw [C.conj_conj, C.mul_comm (C.conj (X i j)) (X i k * M1 k j),
        C.mul_assoc (X i k) (M1 k j) (C.conj (X i j))]
  have hterm2 : fdot X (mmul M2 X) = finSumC d (fun j =>
      let wj : Vec r := fun l => X l j
      vdot wj (mvmul M2 wj)) := by
    unfold fdot mmul vdot mvmul
    rw [finSumC_swap]
  have hdiff : fdot X (mneg (sylvester M2 M1 X)) =
      fdot X (mmul X M1) - fdot X (mmul M2 X) := by
    unfold fdot sylvester mneg msub
    rw [← finSumC_sub]
    apply finSumC_congr; intro i
    rw [← finSumC_sub]
    apply finSumC_congr; intro j
    rw [C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm, ← C.sub_eq_add_neg, C.mul_sub]
  have hre_ge : δ * fnormSq X ≤ (u * fdot X (mneg (sylvester M2 M1 X))).re := by
    rw [hdiff, C.mul_sub, hterm1, hterm2, ← finSumC_mul_left, ← finSumC_mul_left]
    change δ * fnormSq X ≤ (finSumC r _).re - (finSumC d _).re
    rw [finSumC_re, finSumC_re]
    have h1 : (c + δ) * fnormSq X ≤ finSumR r (fun i =>
        let vi : Vec d := fun k => C.conj (X i k)
        (u * vdot vi (mvmul M1 vi)).re) := by
      have hfn : fnormSq X = finSumR r (fun i => vnormSq (fun k => C.conj (X i k))) := by
        unfold fnormSq vnormSq
        exact finSumR_congr (fun i => finSumR_congr (fun k => (C.normSq_conj _).symm))
      rw [hfn, ← finSumR_mul_left]
      exact finSumR_le (fun i => hM1 (fun k => C.conj (X i k)))
    have h2 : finSumR d (fun j => (u * vdot (fun l => X l j) (mvmul M2 (fun l => X l j))).re) ≤
        c * fnormSq X := by
      have hfn : fnormSq X = finSumR d (fun j => vnormSq (fun l => X l j)) := by
        unfold fnormSq vnormSq; rw [finSumR_swap]
      rw [hfn, ← finSumR_mul_left]
      exact finSumR_le (fun j => hM2 (fun l => X l j))
    have hsub := R.add_le_add h1 (R.neg_le_neg h2)
    have hlhs : (c + δ) * fnormSq X + -(c * fnormSq X) = δ * fnormSq X := by
      rw [R.add_mul, R.add_comm (c * fnormSq X), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hlhs] at hsub
    exact hsub
  -- Step 2: By Cauchy-Schwarz, (u * fdot X (-T X)).re ≤ |u| * ‖X‖_F * ‖T X‖_F = ‖X‖_F * ‖T X‖_F
  have hcs : (u * fdot X (mneg (sylvester M2 M1 X))).re ≤ fnorm X * fnorm (sylvester M2 M1 X) := by
    have h1 := C.re_le_abs (u * fdot X (mneg (sylvester M2 M1 X)))
    rw [C.abs_mul, hu, R.one_mul] at h1
    have h2 := fdot_cauchy_schwarz X (mneg (sylvester M2 M1 X))
    rw [fnorm_neg] at h2
    exact R.le_trans h1 h2
  have hcomb : δ * (fnorm X * fnorm X) ≤ fnorm X * fnorm (sylvester M2 M1 X) := by
    rw [fnorm_sq]; exact R.le_trans hre_ge hcs
  by_cases hX : fnorm X = 0
  · rw [hX, R.mul_zero]; exact fnorm_nonneg _
  · have hXpos : (0 : R) < fnorm X := ⟨fnorm_nonneg X, fun h => hX h.symm⟩
    have hmul := R.mul_le_mul_of_nonneg_right hcomb (R.inv_pos hXpos).1
    rw [R.mul_comm (fnorm X) (fnorm (sylvester M2 M1 X)),
        R.mul_assoc (fnorm (sylvester M2 M1 X)), R.mul_inv_cancel hX, R.mul_one,
        R.mul_assoc δ, R.mul_assoc (fnorm X), R.mul_inv_cancel hX, R.mul_one] at hmul
    exact hmul

/-! ### Regime II: Spectral-vs-Numerical-Range Separation for Diagonalizable `M1` -/

def mdiag {d : Nat} (lams : Fin d → C) : Mat d d :=
  fun i j => if i = j then lams i else 0

def SpecDistFromNumRange {d r : Nat} (lams : Fin d → C) (M2 : Mat r r) (δ : R) : Prop :=
  (0 : R) < δ ∧ ∀ (j : Fin d) (y : Vec r),
    δ * vnormSq y ≤ C.abs (vdot y (mvmul M2 y) - lams j * C.ofR (vnormSq y))

theorem sylvester_lower_bound_diag {d r : Nat} {M1 P Pinv : Mat d d} {lams : Fin d → C}
    {M2 : Mat r r} {Mp Mpinv δ : R}
    (hdiag : mmul M1 P = mmul P (mdiag lams))
    (hPinv : mmul P Pinv = mid)
    (hMp : OpNormLe P Mp) (hMpinv : OpNormLe Pinv Mpinv)
    (hspec : SpecDistFromNumRange lams M2 δ) (X : Mat r d) :
    δ * fnorm X ≤ (Mp * Mpinv) * fnorm (sylvester M2 M1 X) := by
  let Y : Mat r d := mmul X P
  have hY : δ * fnorm Y ≤ fnorm (sylvester M2 (mdiag lams) Y) := by
    have hsq : (δ * fnorm Y) * (δ * fnorm Y) ≤ fnormSq (sylvester M2 (mdiag lams) Y) := by
      have hlhs : (δ * fnorm Y) * (δ * fnorm Y) = (δ * δ) * fnormSq Y := by
        rw [R.mul_assoc, ← R.mul_assoc (fnorm Y) δ, R.mul_comm (fnorm Y) δ,
            R.mul_assoc δ, ← R.mul_assoc δ δ, fnorm_sq]
      rw [hlhs]
      unfold fnormSq
      rw [finSumR_swap (fun i j => C.normSq (Y i j)),
          finSumR_swap (fun i j => C.normSq (sylvester M2 (mdiag lams) Y i j)),
          ← finSumR_mul_left]
      apply finSumR_le; intro j
      let yj : Vec r := fun i => Y i j
      let zj : Vec r := fun i => sylvester M2 (mdiag lams) Y i j
      have hcol : zj = vsub (mvmul M2 yj) (vsmul (lams j) yj) := by
        funext i; unfold zj sylvester msub mmul mdiag mvmul vsub vsmul yj
        congr 1
        have h : finSumC d (fun t => Y i t * (if t = j then lams t else 0)) =
            finSumC d (fun t => if t = j then lams j * Y i j else 0) :=
          finSumC_congr (fun t => by
            by_cases ht : t = j
            · subst ht; simp [C.mul_comm]
            · simp only [ht, ↓reduceIte, C.mul_zero])
        rw [h]; exact finSumC_delta j (lams j * Y i j)
      have hdot : vdot yj zj = vdot yj (mvmul M2 yj) - lams j * C.ofR (vnormSq yj) := by
        rw [hcol, vdot_sub_right, vdot_smul_right, vdot_self]
      have hbound : δ * vnorm yj ≤ vnorm zj := by
        have h1 := hspec.2 j yj
        rw [← hdot] at h1
        have h2 := R.le_trans h1 (vdot_cauchy_schwarz yj zj)
        rw [← vnorm_sq yj] at h2
        by_cases hy : vnorm yj = 0
        · rw [hy, R.mul_zero]; exact vnorm_nonneg zj
        · have hypos : (0 : R) < vnorm yj := ⟨vnorm_nonneg yj, fun h => hy h.symm⟩
          have hmul := R.mul_le_mul_of_nonneg_right h2 (R.inv_pos hypos).1
          rw [R.mul_comm (vnorm yj) (vnorm zj), R.mul_assoc (vnorm zj), R.mul_inv_cancel hy, R.mul_one,
              R.mul_assoc δ, R.mul_assoc (vnorm yj), R.mul_inv_cancel hy, R.mul_one] at hmul
          exact hmul
      change (δ * δ) * vnormSq yj ≤ vnormSq zj
      rw [← vnorm_sq yj, ← vnorm_sq zj]
      have hsq' := R.le_trans
        (R.mul_le_mul_of_nonneg_left hbound (R.mul_nonneg hspec.1.1 (vnorm_nonneg yj)))
        (R.mul_le_mul_of_nonneg_right hbound (vnorm_nonneg zj))
      rw [R.mul_assoc, ← R.mul_assoc (vnorm yj) δ, R.mul_comm (vnorm yj) δ,
          R.mul_assoc δ, ← R.mul_assoc δ δ] at hsq'
      exact hsq'
    rw [← R.sqrt_sq_self (R.mul_nonneg hspec.1.1 (fnorm_nonneg Y))]
    exact R.sqrt_le_sqrt (R.sq_nonneg _) hsq
  have hY_eq : sylvester M2 (mdiag lams) Y = mmul (sylvester M2 M1 X) P := by
    unfold sylvester Y
    rw [sub_mmul, mmul_assoc M2 X P, mmul_assoc X M1 P, hdiag, ← mmul_assoc X P (mdiag lams)]
  -- Step 3: ‖X‖_F = ‖Y Pinv‖_F ≤ ‖Y‖_F * Mpinv
  have hX_le : fnorm X ≤ fnorm Y * Mpinv := by
    have hXeq : X = mmul Y Pinv := by dsimp only [Y]; rw [mmul_assoc, hPinv, mmul_mid]
    have h := fnorm_mmul_le_right Y hMpinv
    rw [← hXeq] at h; exact h
  have h1 : δ * fnorm X ≤ (δ * fnorm Y) * Mpinv := by
    rw [R.mul_assoc]
    exact R.mul_le_mul_of_nonneg_left hX_le hspec.1.1
  have h2 : (δ * fnorm Y) * Mpinv ≤ fnorm (mmul (sylvester M2 M1 X) P) * Mpinv := by
    rw [← hY_eq]
    exact R.mul_le_mul_of_nonneg_right hY hMpinv.1
  have h3 : fnorm (mmul (sylvester M2 M1 X) P) * Mpinv ≤ (fnorm (sylvester M2 M1 X) * Mp) * Mpinv :=
    R.mul_le_mul_of_nonneg_right (fnorm_mmul_le_right _ hMp) hMpinv.1
  have h4 := R.le_trans h1 (R.le_trans h2 h3)
  rw [R.mul_assoc, R.mul_comm (fnorm (sylvester M2 M1 X)) (Mp * Mpinv)] at h4
  exact h4

/-! ## Section 5: Banach Fixed-Point Theorem for the Algebraic Riccati Equation -/

theorem R.bernoulli {h : R} (hh : (0 : R) ≤ h) :
    ∀ n : Nat, (1 : R) + R.ofNat n * h ≤ R.pow (1 + h) n := by
  intro n
  induction n with
  | zero =>
    change 1 + (0 : R) * h ≤ 1
    rw [R.zero_mul, R.add_zero]; exact R.le_refl 1
  | succ k ih =>
    have h1h : (0 : R) ≤ 1 + h := by
      have h' := R.add_le_add R.zero_lt_one.1 hh; rw [R.add_zero] at h'; exact h'
    have hmul := R.mul_le_mul_of_nonneg_left ih h1h
    have hexp : (1 + h) * (1 + R.ofNat k * h) = 1 + R.ofNat (k + 1) * h + R.ofNat k * (h * h) := by
      have hsucc : R.ofNat (k + 1) = R.ofNat k + 1 := by
        change R.ofRat ((k + 1 : Nat) : Rat) = R.ofRat (k : Rat) + R.ofRat 1
        rw [← R.ofRat_add]; congr 1
        change ((k + 1 : Int) : Rat) = ((k : Int) : Rat) + ((1 : Int) : Rat)
        rw [← Rat.intCast_add]
      rw [hsucc, R.add_mul, R.one_mul, R.add_mul, R.mul_add, R.one_mul, R.mul_one,
          R.mul_comm h (R.ofNat k * h), R.mul_assoc (R.ofNat k) h h,
          R.add_assoc 1 (R.ofNat k * h), ← R.add_assoc (R.ofNat k * h) h,
          ← R.add_assoc 1 (R.ofNat k * h + h)]
    have hnn_k : (0 : R) ≤ R.ofNat k := by
      apply R.ofRat_le_ofRat.mpr
      rw [Rat.le_iff]; change (0 : Int) * 1 ≤ (k : Int) * 1; omega
    have hterm : (0 : R) ≤ R.ofNat k * (h * h) := R.mul_nonneg hnn_k (R.sq_nonneg h)
    have hle : 1 + R.ofNat (k + 1) * h ≤ (1 + h) * (1 + R.ofNat k * h) := by
      rw [hexp]
      have h' := R.add_le_add_left (1 + R.ofNat (k + 1) * h) hterm
      rw [R.add_zero] at h'; exact h'
    exact R.le_trans hle hmul

theorem R.pow_lt_of_lt_one {q ε : R} (hq0 : (0 : R) ≤ q) (hq1 : q < 1) (hε : (0 : R) < ε) :
    ∃ N : Nat, R.pow q N < ε := by
  by_cases hqz : q = 0
  · subst hqz; refine ⟨1, ?_⟩; change (0 : R) * 1 < ε; rw [R.zero_mul]; exact hε
  · have hqpos : (0 : R) < q := ⟨hq0, fun h => hqz h.symm⟩
    have hinv_gt1 : (1 : R) < q⁻¹ := by
      have h1 := R.mul_lt_mul_of_pos_right hq1 (R.inv_pos hqpos)
      rw [R.mul_inv_cancel hqz, R.one_mul] at h1; exact h1
    let h : R := q⁻¹ - 1
    have hhpos : (0 : R) < h := R.sub_pos.mpr hinv_gt1
    have h1h : 1 + h = q⁻¹ := by
      dsimp only [h]; rw [R.sub_eq_add_neg, R.add_comm q⁻¹ (-1), ← R.add_assoc,
        R.add_neg_cancel, R.zero_add]
    obtain ⟨r, _, hr⟩ := R.exists_rat_between (R.lt_of_le_of_lt (R.le_refl _) (R.add_lt_add_left (1 / (ε * h)) R.zero_lt_one))
    -- Actually simpler: use rat_exists_nat_gt on a rational above 1 / (ε * h)!
    obtain ⟨r0, hr0_gt, _⟩ := R.exists_rat_between (show 1 / (ε * h) < 1 / (ε * h) + 1 by
      have := R.add_lt_add_left (1 / (ε * h)) R.zero_lt_one; rw [R.add_zero] at this; exact this)
    obtain ⟨N, hN⟩ := rat_exists_nat_gt r0
    have hN_gt : 1 / (ε * h) < R.ofNat N := R.lt_trans hr0_gt (R.ofRat_lt_ofRat.mpr hN)
    refine ⟨N, ?_⟩
    have hprod : ∀ n : Nat, R.pow q n * R.pow q⁻¹ n = 1 := by
      intro n; induction n with
      | zero => exact R.one_mul 1
      | succ k ih =>
        change (q * R.pow q k) * (q⁻¹ * R.pow q⁻¹ k) = 1
        rw [R.mul_assoc, ← R.mul_assoc (R.pow q k) q⁻¹, R.mul_comm (R.pow q k) q⁻¹,
            R.mul_assoc q⁻¹, ← R.mul_assoc q q⁻¹, R.mul_inv_cancel hqz, R.one_mul, ih]
    have hinv_ge : 1 / ε < R.pow q⁻¹ N := by
      have h1 := R.mul_lt_mul_of_pos_right hN_gt hhpos
      have h2 : (1 / (ε * h)) * h = 1 / ε := by
        rw [R.div_def, R.div_def, R.one_mul, R.one_mul]
        have hεh_ne : ε * h ≠ 0 := (R.mul_pos hε hhpos).2.symm
        have hmul : (ε * h)⁻¹ * h * ε = 1 := by
          rw [R.mul_assoc, R.mul_comm h ε, R.inv_mul_cancel hεh_ne]
        have h3 := congrArg (fun z => z * ε⁻¹) hmul
        rw [R.mul_assoc, R.mul_inv_cancel hε.2.symm, R.mul_one, R.one_mul] at h3
        exact h3
      rw [h2] at h1
      have hlt : R.ofNat N * h < 1 + R.ofNat N * h := by
        have := R.add_lt_add_right (R.ofNat N * h) R.zero_lt_one; rw [R.zero_add] at this; exact this
      have hbern := R.bernoulli hhpos.1 N
      rw [h1h] at hbern
      exact R.lt_of_lt_of_le (R.lt_trans h1 hlt) hbern
    have hpow_pos : (0 : R) < R.pow q N := R.pow_pos hqpos N
    have h1 := R.mul_lt_mul_of_pos_left hinv_ge hpow_pos
    rw [hprod N] at h1
    have h2 := R.mul_lt_mul_of_pos_right h1 hε
    rw [R.div_def, R.one_mul, R.mul_assoc, R.inv_mul_cancel hε.2.symm, R.mul_one, R.one_mul] at h2
    exact h2

theorem R.geom_sum_bound {q : R} (hq0 : (0 : R) ≤ q) (hq1 : q < 1) :
    ∀ (k : Nat), (0 : R) ≤ (1 - q)⁻¹ ∧
      finSumR k (fun i => R.pow q i.val) ≤ (1 - q)⁻¹ := by
  intro k
  have h1q : (0 : R) < 1 - q := R.sub_pos.mpr hq1
  refine ⟨(R.inv_pos h1q).1, ?_⟩
  have hmul : (1 - q) * finSumR k (fun i => R.pow q i.val) = 1 - R.pow q k := by
    induction k with
    | zero =>
      change (1 - q) * 0 = 1 - 1
      rw [R.mul_zero, R.sub_self]
    | succ l ih =>
      change (1 - q) * (finSumR l (fun i => R.pow q i.val) + R.pow q l) = 1 - q * R.pow q l
      rw [R.mul_add, ih, R.sub_mul, R.one_mul,
          R.sub_eq_add_neg 1 (R.pow q l), R.sub_eq_add_neg (R.pow q l),
          R.add_assoc, ← R.add_assoc (-R.pow q l) (R.pow q l), R.neg_add_cancel, R.zero_add,
          ← R.sub_eq_add_neg]
  have hle : (1 - q) * finSumR k (fun i => R.pow q i.val) ≤ 1 := by
    rw [hmul]
    have h := R.add_le_add_left (1 : R) (R.neg_le_neg (R.pow_nonneg hq0 k))
    rw [R.neg_zero, R.add_zero] at h; exact h
  have hfin := R.mul_le_mul_of_nonneg_left hle (R.inv_pos h1q).1
  rw [← R.mul_assoc, R.inv_mul_cancel h1q.2.symm, R.one_mul, R.mul_one] at hfin
  exact hfin

theorem riccati_exists {d r : Nat}
    (H11 : Mat d d) (H12 : Mat d r) (H21 : Mat r d) (H22 : Mat r r)
    {sep M12 : R}
    (hsep_pos : (0 : R) < sep)
    (hsep : ∀ X : Mat r d, sep * fnorm X ≤ fnorm (sylvester H22 H11 X))
    (hH12 : OpNormLe H12 M12)
    (hsmall : (4 : R) * M12 * fnorm H21 < sep * sep) :
    ∃ X : Mat r d,
      sylvester H22 H11 X = madd (mneg H21) (mmul (mmul X H12) X) ∧
      fnorm X ≤ (2 : R) * fnorm H21 / sep := by
  -- Step 1: Invert Sylvester operator T(X) = H22 X - X H11
  have hinj : ∀ X : Mat r d, sylvester H22 H11 X = mzero → X = mzero := by
    intro X hX
    have h1 := hsep X
    rw [hX, (fnorm_eq_zero_iff mzero).mpr rfl] at h1
    have h2 := R.mul_le_mul_of_nonneg_left h1 (R.inv_pos hsep_pos).1
    rw [← R.mul_assoc, R.inv_mul_cancel hsep_pos.2.symm, R.one_mul, R.mul_zero] at h2
    exact (fnorm_eq_zero_iff X).mp (R.le_antisymm h2 (fnorm_nonneg X))
  have hsurj := sylvester_surjective H22 H11 hinj
  let Tinv : Mat r d → Mat r d := fun Y => Classical.choose (hsurj Y)
  have hTinv_spec : ∀ Y : Mat r d, sylvester H22 H11 (Tinv Y) = Y :=
    fun Y => Classical.choose_spec (hsurj Y)
  have hTinv_norm : ∀ Y : Mat r d, fnorm (Tinv Y) ≤ fnorm Y / sep := by
    intro Y
    have h1 := hsep (Tinv Y)
    rw [hTinv_spec Y] at h1
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos hsep_pos).1
    rw [R.mul_comm sep (fnorm (Tinv Y)), R.mul_assoc, R.mul_inv_cancel hsep_pos.2.symm, R.mul_one] at h2
    exact h2
  have hTinv_sub : ∀ Y Z : Mat r d, fnorm (msub (Tinv Y) (Tinv Z)) ≤ fnorm (msub Y Z) / sep := by
    intro Y Z
    have h1 := hsep (msub (Tinv Y) (Tinv Z))
    rw [sylvester_sub, hTinv_spec Y, hTinv_spec Z] at h1
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos hsep_pos).1
    rw [R.mul_comm sep, R.mul_assoc, R.mul_inv_cancel hsep_pos.2.symm, R.mul_one] at h2
    exact h2
  -- Step 2: Define Riccati operator Φ and contraction parameters
  let Phi : Mat r d → Mat r d := fun X => Tinv (madd (mneg H21) (mmul (mmul X H12) X))
  let rho : R := (2 : R) * fnorm H21 / sep
  let q : R := (4 : R) * M12 * fnorm H21 / (sep * sep)
  have h4pos : (0 : R) < (4 : R) := R.ofRat_lt_ofRat.mpr (by decide)
  have hq0 : (0 : R) ≤ q :=
    R.div_nonneg (R.mul_nonneg (R.mul_nonneg h4pos.1 hH12.1) (fnorm_nonneg H21))
      (R.mul_pos hsep_pos hsep_pos)
  have hq1 : q < 1 := by
    have h1 := R.mul_lt_mul_of_pos_right hsmall (R.inv_pos (R.mul_pos hsep_pos hsep_pos))
    rw [R.mul_inv_cancel (R.mul_pos hsep_pos hsep_pos).2.symm] at h1
    exact h1
  have hquad_norm : ∀ X Y : Mat r d, fnorm (mmul (mmul X H12) Y) ≤ M12 * fnorm X * fnorm Y := by
    intro X Y
    have h1 : fnorm (mmul (mmul X H12) Y) ≤ fnorm (mmul X H12) * fnorm Y :=
      fnorm_mmul_le_right (mmul X H12) (opNormLe_of_fnorm Y)
    -- Wait: fnorm_mmul_le_left gives fnorm (mmul (mmul X H12) Y) ≤ fnorm (mmul X H12) * fnorm Y!
    have h2 : fnorm (mmul X H12) ≤ fnorm X * M12 := fnorm_mmul_le_right X hH12
    have h3 := R.le_trans h1 (R.mul_le_mul_of_nonneg_right h2 (fnorm_nonneg Y))
    rw [R.mul_comm (fnorm X) M12] at h3; exact h3
  have hPhi_ball : ∀ X : Mat r d, fnorm X ≤ rho → fnorm (Phi X) ≤ rho := by
    intro X hX
    have h1 := hTinv_norm (madd (mneg H21) (mmul (mmul X H12) X))
    have h2 : fnorm (madd (mneg H21) (mmul (mmul X H12) X)) ≤
        fnorm H21 + M12 * fnorm X * fnorm X := by
      have ha := fnorm_add_le (mneg H21) (mmul (mmul X H12) X)
      rw [fnorm_neg] at ha
      exact R.le_trans ha (R.add_le_add_left _ (hquad_norm X X))
    have h3 : M12 * fnorm X * fnorm X ≤ M12 * rho * rho := by
      have ha := R.mul_le_mul_of_nonneg_left hX hH12.1
      have hb := R.mul_le_mul_of_nonneg_right ha (fnorm_nonneg X)
      have hc := R.mul_le_mul_of_nonneg_left hX (R.mul_nonneg hH12.1 (R.le_trans (fnorm_nonneg X) hX))
      exact R.le_trans hb hc
    have h4 : M12 * rho * rho ≤ fnorm H21 := by
      have heq : M12 * rho * rho = q * fnorm H21 := by
        dsimp only [rho, q]
        have h4eq : (4 : R) = (2 : R) * (2 : R) := by
          change R.ofRat 4 = R.ofRat 2 * R.ofRat 2; rw [← R.ofRat_mul]; congr 1
          change ((4 : Int) : Rat) = ((2 : Int) : Rat) * ((2 : Int) : Rat); rw [← Rat.intCast_mul]; rfl
        have hinv_mul : (sep * sep)⁻¹ = sep⁻¹ * sep⁻¹ := by
          have hne : sep * sep ≠ 0 := (R.mul_pos hsep_pos hsep_pos).2.symm
          have hmul : (sep * sep) * (sep⁻¹ * sep⁻¹) = 1 := by
            rw [R.mul_assoc, ← R.mul_assoc sep sep⁻¹, R.mul_inv_cancel hsep_pos.2.symm,
                R.one_mul, R.mul_inv_cancel hsep_pos.2.symm]
          have h' := congrArg (fun z => (sep * sep)⁻¹ * z) hmul
          rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_one] at h'; exact h'.symm
        rw [h4eq, R.div_def, R.div_def, hinv_mul]
        -- Normalize both sides to (2 * 2) * (M12 * (fnorm H21 * (fnorm H21 * (sep⁻¹ * sep⁻¹))))
        have hstep1 : M12 * (2 * fnorm H21 * sep⁻¹) * (2 * fnorm H21 * sep⁻¹) =
            (2 * 2) * (M12 * (fnorm H21 * fnorm H21) * (sep⁻¹ * sep⁻¹)) := by
          simp only [R.mul_assoc]
          have hc : ∀ a b c : R, a * (b * c) = b * (a * c) := fun a b c => by
            rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
          -- Goal: M12 * (2 * (fnorm H21 * (sep⁻¹ * (2 * (fnorm H21 * sep⁻¹))))) =
          --       2 * (2 * (M12 * (fnorm H21 * (fnorm H21 * (sep⁻¹ * sep⁻¹)))))
          rw [hc M12 2, hc sep⁻¹ 2, hc (fnorm H21) 2, hc M12 2, hc sep⁻¹ (fnorm H21)]
        have hstep2 : 2 * 2 * M12 * fnorm H21 * (sep⁻¹ * sep⁻¹) * fnorm H21 =
            (2 * 2) * (M12 * (fnorm H21 * fnorm H21) * (sep⁻¹ * sep⁻¹)) := by
          simp only [R.mul_assoc]
          congr 1; congr 1; congr 1; congr 1
          rw [← R.mul_assoc sep⁻¹ sep⁻¹, R.mul_comm (sep⁻¹ * sep⁻¹) (fnorm H21)]
        rw [hstep1, hstep2]
      rw [heq]
      have h' := R.mul_le_mul_of_nonneg_right hq1.1 (fnorm_nonneg H21)
      rw [R.one_mul] at h'; exact h'
    have h5 : fnorm (madd (mneg H21) (mmul (mmul X H12) X)) ≤ (2 : R) * fnorm H21 := by
      have h2eq : (2 : R) * fnorm H21 = fnorm H21 + fnorm H21 := by
        have h2' : (2 : R) = 1 + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
          change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
        rw [h2', R.add_mul, R.one_mul]
      rw [h2eq]
      exact R.le_trans h2 (R.add_le_add_left _ (R.le_trans h3 h4))
    exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right h5 (R.inv_pos hsep_pos).1)
  have hPhi_lip : ∀ X Y : Mat r d, fnorm X ≤ rho → fnorm Y ≤ rho →
      fnorm (msub (Phi X) (Phi Y)) ≤ q * fnorm (msub X Y) := by
    intro X Y hX hY
    have h1 := hTinv_sub (madd (mneg H21) (mmul (mmul X H12) X))
                         (madd (mneg H21) (mmul (mmul Y H12) Y))
    have hdiff_eq : msub (madd (mneg H21) (mmul (mmul X H12) X))
                         (madd (mneg H21) (mmul (mmul Y H12) Y)) =
        madd (mmul (mmul (msub X Y) H12) X) (mmul (mmul Y H12) (msub X Y)) := by
      have hsub1 : msub (madd (mneg H21) (mmul (mmul X H12) X))
                        (madd (mneg H21) (mmul (mmul Y H12) Y)) =
          msub (mmul (mmul X H12) X) (mmul (mmul Y H12) Y) := by
        funext i j; unfold madd msub mneg
        rw [C.sub_eq_add_neg, C.neg_add, C.add_assoc, C.add_comm (mmul (mmul X H12) X i j),
            ← C.add_assoc (-H21 i j), ← C.add_assoc (-H21 i j), C.add_neg_cancel, C.zero_add,
            C.add_comm, ← C.sub_eq_add_neg]
      rw [hsub1, sub_mmul, sub_mmul, mmul_sub]
      funext i j; unfold madd msub
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
          C.add_assoc, ← C.add_assoc (-(mmul (mmul Y H12) X i j)), C.neg_add_cancel, C.zero_add]
    rw [hdiff_eq] at h1
    have h2 : fnorm (madd (mmul (mmul (msub X Y) H12) X) (mmul (mmul Y H12) (msub X Y))) ≤
        (M12 * rho + M12 * rho) * fnorm (msub X Y) := by
      have ha := fnorm_add_le (mmul (mmul (msub X Y) H12) X) (mmul (mmul Y H12) (msub X Y))
      have hb := hquad_norm (msub X Y) X
      have hc := hquad_norm Y (msub X Y)
      have hb' : M12 * fnorm (msub X Y) * fnorm X ≤ M12 * rho * fnorm (msub X Y) := by
        rw [R.mul_assoc, R.mul_comm (fnorm (msub X Y)) (fnorm X), ← R.mul_assoc]
        exact R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hX hH12.1) (fnorm_nonneg _)
      have hc' : M12 * fnorm Y * fnorm (msub X Y) ≤ M12 * rho * fnorm (msub X Y) :=
        R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hY hH12.1) (fnorm_nonneg _)
      rw [R.add_mul]
      exact R.le_trans ha (R.add_le_add (R.le_trans hb hb') (R.le_trans hc hc'))
    have h3 : (M12 * rho + M12 * rho) / sep = q := by
      dsimp only [rho, q]
      have h2' : (2 : R) = 1 + 1 := by
        change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
        change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
      have h4eq : (4 : R) = (2 : R) * (2 : R) := by
        change R.ofRat 4 = R.ofRat 2 * R.ofRat 2; rw [← R.ofRat_mul]; congr 1
        change ((4 : Int) : Rat) = ((2 : Int) : Rat) * ((2 : Int) : Rat); rw [← Rat.intCast_mul]; rfl
      have hinv_mul : (sep * sep)⁻¹ = sep⁻¹ * sep⁻¹ := by
        have hne : sep * sep ≠ 0 := (R.mul_pos hsep_pos hsep_pos).2.symm
        have hmul : (sep * sep) * (sep⁻¹ * sep⁻¹) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc sep sep⁻¹, R.mul_inv_cancel hsep_pos.2.symm,
              R.one_mul, R.mul_inv_cancel hsep_pos.2.symm]
        have h' := congrArg (fun z => (sep * sep)⁻¹ * z) hmul
        rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_one] at h'; exact h'.symm
      have hsum2 : M12 * (2 * fnorm H21 / sep) + M12 * (2 * fnorm H21 / sep) =
          2 * (M12 * (2 * fnorm H21 / sep)) := by
        have h := R.add_mul (1 : R) (1 : R) (M12 * (2 * fnorm H21 / sep))
        rw [R.one_mul, ← h2'] at h; exact h.symm
      rw [hsum2, h4eq, R.div_def, R.div_def, R.div_def, hinv_mul]
      simp only [R.mul_assoc]
      congr 1
      have hc : ∀ a b c : R, a * (b * c) = b * (a * c) := fun a b c => by
        rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
      rw [hc M12 2]
    have hfin := R.le_trans h1 (R.mul_le_mul_of_nonneg_right h2 (R.inv_pos hsep_pos).1)
    rw [R.mul_comm ((M12 * rho + M12 * rho) * fnorm (msub X Y)) sep⁻¹,
        ← R.mul_assoc, R.mul_comm sep⁻¹ (M12 * rho + M12 * rho), ← R.div_def, h3] at hfin
    exact hfin
  -- Step 3: Picard iteration X_{k+1} = Phi(X_k), X_0 = 0
  let seq : Nat → Mat r d := fun k => Nat.rec mzero (fun _ X => Phi X) k
  have hseq_ball : ∀ k : Nat, fnorm (seq k) ≤ rho := by
    intro k; induction k with
    | zero =>
      change fnorm mzero ≤ rho
      rw [(fnorm_eq_zero_iff mzero).mpr rfl]
      exact R.div_nonneg (R.mul_nonneg R.two_pos.1 (fnorm_nonneg H21)) hsep_pos
    | succ l ih => exact hPhi_ball (seq l) ih
  have hseq_step : ∀ k : Nat, fnorm (msub (seq (k + 1)) (seq k)) ≤ R.pow q k * (fnorm H21 / sep) := by
    intro k; induction k with
    | zero =>
      change fnorm (msub (Phi mzero) mzero) ≤ 1 * (fnorm H21 / sep)
      rw [R.one_mul]
      have hsub0 : msub (Phi mzero) mzero = Phi mzero := by
        funext i j; unfold msub mzero
        rw [C.sub_eq_add_neg]; have hz : -(0 : C) = 0 := C.ext R.neg_zero R.neg_zero
        rw [hz, C.add_zero]
      rw [hsub0]
      have hquad0 : mmul (mmul (mzero : Mat r d) H12) (mzero : Mat r d) = (mzero : Mat r d) := by
        funext i j; unfold mmul mzero
        rw [finSumC_congr (fun _ => C.mul_zero _)]; exact finSumC_zero r
      have hadd0 : madd (mneg H21) (mmul (mmul (mzero : Mat r d) H12) mzero) = mneg H21 := by
        rw [hquad0]; funext i j; unfold madd mzero; exact C.add_zero _
      dsimp only [Phi]; rw [hadd0]
      have h1 := hTinv_norm (mneg H21); rw [fnorm_neg] at h1; exact h1
    | succ l ih =>
      change fnorm (msub (Phi (seq (l + 1))) (Phi (seq l))) ≤ (q * R.pow q l) * (fnorm H21 / sep)
      rw [R.mul_assoc]
      exact R.le_trans (hPhi_lip (seq (l + 1)) (seq l) (hseq_ball (l + 1)) (hseq_ball l))
        (R.mul_le_mul_of_nonneg_left ih hq0)
  -- Step 4: Cauchy bound fnorm (seq m - seq n) ≤ q^N * (fnorm H21 / sep) / (1 - q)
  have hseq_cauchy_fnorm : ∀ m n : Nat, n ≤ m →
      fnorm (msub (seq m) (seq n)) ≤ R.pow q n * (fnorm H21 / sep) * (1 - q)⁻¹ := by
    intro m n hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have htri : ∀ t : Nat, fnorm (msub (seq (n + t)) (seq n)) ≤
        finSumR t (fun i => fnorm (msub (seq (n + i.val + 1)) (seq (n + i.val)))) := by
      intro t; induction t with
      | zero =>
        change fnorm (msub (seq n) (seq n)) ≤ 0
        have h0 : msub (seq n) (seq n) = mzero := funext (fun i => funext (fun j => C.sub_self _))
        rw [h0, (fnorm_eq_zero_iff mzero).mpr rfl]; exact R.le_refl 0
      | succ l ih =>
        have hdecomp : msub (seq (n + (l + 1))) (seq n) =
            madd (msub (seq (n + l)) (seq n)) (msub (seq (n + l + 1)) (seq (n + l))) := by
          rw [← Nat.add_assoc n l 1]
          funext i j; unfold madd msub
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
              C.add_comm (seq (n + l) i j + -(seq n i j)), C.add_assoc,
              ← C.add_assoc (-(seq (n + l) i j)), C.neg_add_cancel, C.zero_add]
        rw [hdecomp]
        change fnorm (madd (msub (seq (n + l)) (seq n)) (msub (seq (n + l + 1)) (seq (n + l)))) ≤
          finSumR l (fun i => fnorm (msub (seq (n + i.val + 1)) (seq (n + i.val)))) +
          fnorm (msub (seq (n + l + 1)) (seq (n + l)))
        exact R.le_trans (fnorm_add_le _ _) (R.add_le_add ih (R.le_refl _))
    have hpow_add : ∀ a b : Nat, R.pow q (a + b) = R.pow q a * R.pow q b := by
      intro a b; induction a with
      | zero => rw [Nat.zero_add]; change R.pow q b = 1 * R.pow q b; rw [R.one_mul]
      | succ a0 iha =>
        rw [Nat.succ_add]
        change q * R.pow q (a0 + b) = (q * R.pow q a0) * R.pow q b
        rw [iha, R.mul_assoc]
    have hsum_le : finSumR k (fun i => fnorm (msub (seq (n + i.val + 1)) (seq (n + i.val)))) ≤
        (R.pow q n * (fnorm H21 / sep)) * finSumR k (fun i => R.pow q i.val) := by
      rw [← finSumR_mul_left]
      apply finSumR_le; intro i
      have hs := hseq_step (n + i.val)
      rw [hpow_add n i.val, R.mul_assoc, R.mul_comm (R.pow q i.val) (fnorm H21 / sep),
          ← R.mul_assoc] at hs
      exact hs
    have hgeom := (R.geom_sum_bound hq0 hq1 k).2
    have hnn := R.mul_nonneg (R.pow_nonneg hq0 n) (R.div_nonneg (fnorm_nonneg H21) hsep_pos)
    exact R.le_trans (htri k) (R.le_trans hsum_le (R.mul_le_mul_of_nonneg_left hgeom hnn))
  -- Step 5: Entrywise convergence by completeness of R
  have hentry_le : ∀ (A : Mat r d) (i : Fin r) (j : Fin d), C.abs (A i j) ≤ fnorm A := by
    intro A i j
    apply R.sqrt_le_sqrt (C.normSq_nonneg _)
    have hrow := finSumR_single_le (fun c => C.normSq_nonneg (A i c)) j
    have hmat := finSumR_single_le (fun row => finSumR_nonneg (fun c => C.normSq_nonneg (A row c))) i
    exact R.le_trans hrow hmat
  have hentry_cauchy : ∀ (i : Fin r) (j : Fin d),
      (∃ Lre : R, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs ((seq n i j).re - Lre) < ε) ∧
      (∃ Lim : R, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs ((seq n i j).im - Lim) < ε) := by
    intro i j
    have hbd_all : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        fnorm (msub (seq m) (seq n)) < ε := by
      intro ε hε
      let C0 := (fnorm H21 / sep) * (1 - q)⁻¹
      have hC0 : (0 : R) ≤ C0 :=
        R.mul_nonneg (R.div_nonneg (fnorm_nonneg H21) hsep_pos) (R.geom_sum_bound hq0 hq1 0).1
      have hC1 : (0 : R) < C0 + 1 := R.lt_of_le_of_lt hC0 (by
        have := R.add_lt_add_left C0 R.zero_lt_one; rw [R.add_zero] at this; exact this)
      obtain ⟨N, hN⟩ := R.pow_lt_of_lt_one hq0 hq1 (R.div_pos hε hC1)
      refine ⟨N, fun m n hm hn => ?_⟩
      have hpow_mono : ∀ a b : Nat, a ≤ b → R.pow q b ≤ R.pow q a := by
        intro a b hab; induction hab with
        | refl => exact R.le_refl _
        | @step t _ iht =>
          have h1 : q * R.pow q t ≤ 1 * R.pow q t :=
            R.mul_le_mul_of_nonneg_right hq1.1 (R.pow_nonneg hq0 t)
          rw [R.one_mul] at h1; exact R.le_trans h1 iht
      have hle_C0 : ∀ k : Nat, N ≤ k → R.pow q k * C0 < ε := by
        intro k hk
        have h1 : R.pow q k * C0 ≤ R.pow q N * (C0 + 1) := by
          have ha := R.mul_le_mul_of_nonneg_right (hpow_mono N k hk) hC0
          have hb := R.mul_le_mul_of_nonneg_left (by
            have := R.add_le_add_left C0 R.zero_lt_one.1; rw [R.add_zero] at this; exact this)
            (R.pow_nonneg hq0 N)
          exact R.le_trans ha hb
        have h2 := R.mul_lt_mul_of_pos_right hN hC1
        rw [R.div_def, R.mul_assoc, R.inv_mul_cancel hC1.2.symm, R.mul_one] at h2
        exact R.lt_of_le_of_lt h1 h2
      cases Nat.le_total n m with
      | inl hnm =>
        have h1 := hseq_cauchy_fnorm m n hnm
        rw [R.mul_assoc] at h1
        exact R.lt_of_le_of_lt h1 (hle_C0 n hn)
      | inr hmn =>
        have hsym : fnorm (msub (seq m) (seq n)) = fnorm (msub (seq n) (seq m)) := by
          rw [← fnorm_neg]; congr 1; funext a b; unfold mneg msub
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
        rw [hsym]
        have h1 := hseq_cauchy_fnorm n m hmn
        rw [R.mul_assoc] at h1
        exact R.lt_of_le_of_lt h1 (hle_C0 m hm)
    constructor
    · apply R.cauchy_converges; intro ε hε
      obtain ⟨N, hN⟩ := hbd_all ε hε
      refine ⟨N, fun m n hm hn => ?_⟩
      exact R.lt_of_le_of_lt (R.le_trans (C.abs_re_le_abs (msub (seq m) (seq n) i j))
        (hentry_le _ i j)) (hN m n hm hn)
    · apply R.cauchy_converges; intro ε hε
      obtain ⟨N, hN⟩ := hbd_all ε hε
      refine ⟨N, fun m n hm hn => ?_⟩
      exact R.lt_of_le_of_lt (R.le_trans (C.abs_im_le_abs (msub (seq m) (seq n) i j))
        (hentry_le _ i j)) (hN m n hm hn)
  let Xstar : Mat r d := fun i j =>
    ⟨Classical.choose (hentry_cauchy i j).1, Classical.choose (hentry_cauchy i j).2⟩
  -- Step 6: Show fnorm (seq n - Xstar) → 0
  have hconv : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → fnorm (msub (seq n) Xstar) < ε := by
    intro ε hε
    let M : R := R.ofNat (r * d) + 1
    have hMpos : (0 : R) < M := by
      have hnn : (0 : R) ≤ R.ofNat (r * d) := by
        apply R.ofRat_le_ofRat.mpr; rw [Rat.le_iff]; change (0 : Int) * 1 ≤ ((r * d : Nat) : Int) * 1; omega
      exact R.lt_of_le_of_lt hnn (by have := R.add_lt_add_left (R.ofNat (r * d)) R.zero_lt_one; rw [R.add_zero] at this; exact this)
    let δ : R := R.sqrt (ε * ε / ((2 : R) * M))
    have hδpos : (0 : R) < δ := by
      have harg : (0 : R) < ε * ε / ((2 : R) * M) :=
        R.div_pos (R.mul_pos hε hε) (R.mul_pos R.two_pos hMpos)
      refine ⟨R.sqrt_nonneg _, fun h0 => ?_⟩
      have hsq : δ * δ = ε * ε / ((2 : R) * M) := R.sqrt_sq harg.1
      rw [← h0, R.zero_mul] at hsq
      exact harg.2 hsq
    -- Take max over all (i, j) of the convergence thresholds for δ
    have hall_N : ∀ (i : Fin r) (j : Fin d), ∃ Nij : Nat, ∀ n : Nat, Nij ≤ n →
        C.normSq (msub (seq n) Xstar i j) < ε * ε / M := by
      intro i j
      obtain ⟨N1, hN1⟩ := Classical.choose_spec (hentry_cauchy i j).1 δ hδpos
      obtain ⟨N2, hN2⟩ := Classical.choose_spec (hentry_cauchy i j).2 δ hδpos
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hsq_le : ∀ a : R, R.abs a < δ → a * a < δ * δ := by
        intro a ha
        have hsq : a * a = R.abs a * R.abs a := by
          rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg a)]
        rw [hsq]
        exact R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left ha.1 (R.abs_nonneg a))
          (R.mul_lt_mul_of_pos_right ha hδpos)
      have hre_sq := hsq_le _ h1
      have him_sq := hsq_le _ h2
      have hsum := R.add_lt_add hre_sq him_sq
      have hδsq : δ * δ + δ * δ = ε * ε / M := by
        have harg : (0 : R) ≤ ε * ε / ((2 : R) * M) :=
          (R.div_pos (R.mul_pos hε hε) (R.mul_pos R.two_pos hMpos)).1
        rw [R.sqrt_sq harg]
        have h2eq : (2 : R) = 1 + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
          change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
        have hinv2M : ((2 : R) * M)⁻¹ = (2 : R)⁻¹ * M⁻¹ := by
          have hne : (2 : R) * M ≠ 0 := (R.mul_pos R.two_pos hMpos).2.symm
          have hmul : ((2 : R) * M) * ((2 : R)⁻¹ * M⁻¹) = 1 := by
            rw [R.mul_assoc, ← R.mul_assoc M (2 : R)⁻¹, R.mul_comm M (2 : R)⁻¹,
                R.mul_assoc (2 : R)⁻¹, ← R.mul_assoc 2 (2 : R)⁻¹, R.mul_inv_cancel R.two_ne_zero,
                R.one_mul, R.mul_inv_cancel hMpos.2.symm]
          have h' := congrArg (fun z => ((2 : R) * M)⁻¹ * z) hmul
          rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_one] at h'; exact h'.symm
        rw [R.div_def, hinv2M, ← R.mul_assoc, ← R.add_mul, ← R.add_mul,
            R.mul_comm (ε * ε + ε * ε) (2 : R)⁻¹, ← R.div_def]
        have hadd : (2 : R)⁻¹ * (ε * ε + ε * ε) = ε * ε := by
          rw [R.mul_add, R.mul_comm (2 : R)⁻¹ (ε * ε), ← R.div_def, R.add_halves]
        rw [hadd]
      rw [hδsq] at hsum
      exact hsum
    -- Max over Fin r × Fin d
    have hmax_fin : ∀ (k : Nat) (f : Fin k → Nat), ∃ N : Nat, ∀ i : Fin k, f i ≤ N := by
      intro k f; induction k with
      | zero => exact ⟨0, fun i => Fin.elim0 i⟩
      | succ l ih =>
        obtain ⟨N0, hN0⟩ := ih (fun i => f i.castSucc)
        refine ⟨max N0 (f (Fin.last l)), fun i => ?_⟩
        cases i using Fin.lastCases with
        | last => exact Nat.le_max_right _ _
        | cast i0 => exact Nat.le_trans (hN0 i0) (Nat.le_max_left _ _)
    have hrow_N : ∀ i : Fin r, ∃ Ni : Nat, ∀ (j : Fin d) (n : Nat), Ni ≤ n →
        C.normSq (msub (seq n) Xstar i j) < ε * ε / M := by
      intro i
      obtain ⟨Ni, hNi⟩ := hmax_fin d (fun j => Classical.choose (hall_N i j))
      exact ⟨Ni, fun j n hn => Classical.choose_spec (hall_N i j) n (Nat.le_trans (hNi j) hn)⟩
    obtain ⟨N, hN⟩ := hmax_fin r (fun i => Classical.choose (hrow_N i))
    refine ⟨N, fun n hn => ?_⟩
    -- fnormSq (seq n - Xstar) ≤ (r * d) * (ε^2 / M) < M * (ε^2 / M) = ε^2
    have hsq_lt : fnormSq (msub (seq n) Xstar) < ε * ε := by
      have hconst : ∀ (k : Nat) (c : R), finSumR k (fun _ : Fin k => c) = R.ofNat k * c := by
        intro k c; induction k with
        | zero => unfold finSumR; exact (R.zero_mul _).symm
        | succ l ih =>
          unfold finSumR; rw [ih]
          have hsucc : R.ofNat (l + 1) = R.ofNat l + 1 := by
            change R.ofRat ((l + 1 : Nat) : Rat) = R.ofRat (l : Rat) + R.ofRat 1
            rw [← R.ofRat_add]; congr 1
            change ((l + 1 : Int) : Rat) = ((l : Int) : Rat) + ((1 : Int) : Rat)
            rw [← Rat.intCast_add]
          rw [hsucc, R.add_mul, R.one_mul]
      have hle : fnormSq (msub (seq n) Xstar) ≤ R.ofNat (r * d) * (ε * ε / M) := by
        have hofNat_mul : R.ofNat (r * d) = R.ofNat r * R.ofNat d := by
          change R.ofRat ((r * d : Nat) : Rat) = R.ofRat (r : Rat) * R.ofRat (d : Rat)
          rw [← R.ofRat_mul]; congr 1
          change (((r * d : Nat) : Int) : Rat) = ((r : Int) : Rat) * ((d : Int) : Rat)
          rw [← Rat.intCast_mul]; rfl
        rw [hofNat_mul, R.mul_assoc, ← hconst d, ← hconst r]
        unfold fnormSq
        exact finSumR_le (fun i => finSumR_le (fun j =>
          (Classical.choose_spec (hrow_N i) j n (Nat.le_trans (hN i) hn)).1))
      have hlt : R.ofNat (r * d) * (ε * ε / M) < M * (ε * ε / M) := by
        apply R.mul_lt_mul_of_pos_right _ (R.div_pos (R.mul_pos hε hε) hMpos)
        dsimp only [M]
        have := R.add_lt_add_left (R.ofNat (r * d)) R.zero_lt_one; rw [R.add_zero] at this; exact this
      have hM_cancel : M * (ε * ε / M) = ε * ε := by
        rw [R.div_def, R.mul_comm (ε * ε) M⁻¹, ← R.mul_assoc, R.mul_inv_cancel hMpos.2.symm, R.one_mul]
      rw [hM_cancel] at hlt
      exact R.lt_of_le_of_lt hle hlt
    apply R.lt_of_not_le; intro hge
    have hsq_ge : ε * ε ≤ fnorm (msub (seq n) Xstar) * fnorm (msub (seq n) Xstar) :=
      R.le_trans (R.mul_le_mul_of_nonneg_left hge hε.1) (R.mul_le_mul_of_nonneg_right hge (fnorm_nonneg _))
    rw [fnorm_sq] at hsq_ge
    exact R.not_le_of_lt hsq_lt hsq_ge
  -- Step 7: Show fnorm Xstar ≤ rho and Phi Xstar = Xstar
  have hXstar_ball : fnorm Xstar ≤ rho := by
    apply R.le_of_not_lt; intro hgt
    obtain ⟨N, hN⟩ := hconv (fnorm Xstar - rho) (R.sub_pos.mpr hgt)
    have hlt := hN N (Nat.le_refl N)
    have htri : fnorm Xstar ≤ fnorm (seq N) + fnorm (msub (seq N) Xstar) := by
      have heq : Xstar = madd (seq N) (msub Xstar (seq N)) := by
        funext i j; unfold madd msub
        rw [C.sub_eq_add_neg, C.add_comm (Xstar i j), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
      have hsym : fnorm (msub Xstar (seq N)) = fnorm (msub (seq N) Xstar) := by
        rw [← fnorm_neg]; congr 1; funext i j; unfold mneg msub
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
      have hadd := fnorm_add_le (seq N) (msub Xstar (seq N))
      rw [← heq, hsym] at hadd; exact hadd
    have h2 : fnorm Xstar < rho + (fnorm Xstar - rho) :=
      R.lt_of_le_of_lt htri (R.lt_of_le_of_lt (R.add_le_add_right _ (hseq_ball N)) (R.add_lt_add_left rho hlt))
    rw [R.sub_eq_add_neg, R.add_comm (fnorm Xstar) (-rho), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h2
    exact R.lt_irrefl _ h2
  have hfixed : Phi Xstar = Xstar := by
    apply (fnorm_eq_zero_iff (msub (Phi Xstar) Xstar)).mp |> fun h => by
      have h0 : msub (Phi Xstar) Xstar = mzero := h (by
        apply R.le_antisymm _ (fnorm_nonneg _)
        apply R.le_of_not_lt; intro hpos
        obtain ⟨N, hN⟩ := hconv (fnorm (msub (Phi Xstar) Xstar) / 2) (R.half_pos hpos)
        have h1 := hN N (Nat.le_refl N)
        have h2 := hN (N + 1) (Nat.le_succ N)
        -- ‖Phi X* - X*‖ ≤ ‖Phi X* - Phi(X_N)‖ + ‖X_{N+1} - X*‖ ≤ q ‖X* - X_N‖ + ‖X_{N+1} - X*‖
        have hdecomp : msub (Phi Xstar) Xstar =
            madd (msub (Phi Xstar) (Phi (seq N))) (msub (seq (N + 1)) Xstar) := by
          funext i j; unfold madd msub
          change Phi Xstar i j - Xstar i j = (Phi Xstar i j - Phi (seq N) i j) + (Phi (seq N) i j - Xstar i j)
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
              C.add_assoc, ← C.add_assoc (-Phi (seq N) i j), C.neg_add_cancel, C.zero_add]
        have hlip := hPhi_lip Xstar (seq N) hXstar_ball (hseq_ball N)
        have hsym : fnorm (msub Xstar (seq N)) = fnorm (msub (seq N) Xstar) := by
          rw [← fnorm_neg]; congr 1; funext i j; unfold mneg msub
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
        rw [hsym] at hlip
        have hqle : q * fnorm (msub (seq N) Xstar) ≤ fnorm (msub (seq N) Xstar) := by
          have := R.mul_le_mul_of_nonneg_right hq1.1 (fnorm_nonneg (msub (seq N) Xstar))
          rw [R.one_mul] at this; exact this
        have htri : fnorm (msub (Phi Xstar) Xstar) ≤
            fnorm (msub (seq N) Xstar) + fnorm (msub (seq (N + 1)) Xstar) := by
          rw [hdecomp]
          exact R.le_trans (fnorm_add_le _ _) (R.add_le_add (R.le_trans hlip hqle) (R.le_refl _))
        have hlt := R.lt_of_le_of_lt htri (R.add_lt_add h1 h2)
        rw [R.add_halves] at hlt
        exact R.lt_irrefl _ hlt)
      funext i j
      have hij := congrFun (congrFun h0 i) j
      unfold msub mzero at hij
      have h2 := congrArg (fun z => z + Xstar i j) hij
      rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero, C.zero_add] at h2
      exact h2
  refine ⟨Xstar, ?_, hXstar_ball⟩
  have h1 := hTinv_spec (madd (mneg H21) (mmul (mmul Xstar H12) Xstar))
  change sylvester H22 H11 (Phi Xstar) = _ at h1
  rw [hfixed] at h1
  exact h1

/-! ### Block Matrices & Exact Block-Triangular Similarity -/

def blockVec {d r : Nat} (u : Vec d) (v : Vec r) : Vec (d + r) :=
  fun i => if h : i.val < d then u ⟨i.val, h⟩ else v ⟨i.val - d, by omega⟩

def blockMat {d r : Nat} (M11 : Mat d d) (M12 : Mat d r) (M21 : Mat r d) (M22 : Mat r r) :
    Mat (d + r) (d + r) :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then M11 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else M12 ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩
    else
      if hj : j.val < d then M21 ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩
      else M22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

theorem finSumC_split {d r : Nat} (f : Fin (d + r) → C) :
    finSumC (d + r) f =
    finSumC d (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩) +
    finSumC r (fun j => f ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩) := by
  induction r with
  | zero =>
    change finSumC d f = finSumC d (fun i => f ⟨i.val, _⟩) + 0
    rw [C.add_zero]; exact finSumC_congr (fun _ => rfl)
  | succ r0 ih =>
    change finSumC (d + r0) (fun t => f t.castSucc) + f (Fin.last (d + r0)) =
      finSumC d (fun i => f ⟨i.val, _⟩) +
      (finSumC r0 (fun j => f ⟨d + j.val, _⟩) + f ⟨d + r0, _⟩)
    rw [ih (fun t => f t.castSucc), C.add_assoc]; rfl

theorem blockMat_mvmul {d r : Nat} (M11 : Mat d d) (M12 : Mat d r) (M21 : Mat r d) (M22 : Mat r r)
    (u : Vec d) (v : Vec r) :
    mvmul (blockMat M11 M12 M21 M22) (blockVec u v) =
    blockVec (vadd (mvmul M11 u) (mvmul M12 v)) (vadd (mvmul M21 u) (mvmul M22 v)) := by
  funext i; unfold mvmul blockMat blockVec vadd
  rw [finSumC_split]
  by_cases hi : i.val < d
  · simp only [hi, ↓reduceDIte]
    congr 1
    · apply finSumC_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSumC_congr; intro t
      have hnot : ¬ (d + t.val < d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : d + t.val - d = t.val := by omega
      congr 1 <;> congr 1 <;> exact Fin.ext hsub
  · simp only [hi, ↓reduceDIte]
    congr 1
    · apply finSumC_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSumC_congr; intro t
      have hnot : ¬ (d + t.val < d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : d + t.val - d = t.val := by omega
      congr 1 <;> congr 1 <;> exact Fin.ext hsub

theorem blockMat_mmul {d r : Nat}
    (A11 : Mat d d) (A12 : Mat d r) (A21 : Mat r d) (A22 : Mat r r)
    (B11 : Mat d d) (B12 : Mat d r) (B21 : Mat r d) (B22 : Mat r r) :
    mmul (blockMat A11 A12 A21 A22) (blockMat B11 B12 B21 B22) =
    blockMat (madd (mmul A11 B11) (mmul A12 B21)) (madd (mmul A11 B12) (mmul A12 B22))
             (madd (mmul A21 B11) (mmul A22 B21)) (madd (mmul A21 B12) (mmul A22 B22)) := by
  funext i j; unfold mmul blockMat madd
  rw [finSumC_split]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp only [hi, hj, ↓reduceDIte]
    congr 1
    · apply finSumC_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSumC_congr; intro t
      have hnot : ¬ (d + t.val < d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : d + t.val - d = t.val := by omega
      congr 1 <;> congr 1 <;> exact Fin.ext hsub
  · simp only [hi, hj, ↓reduceDIte]
    congr 1
    · apply finSumC_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSumC_congr; intro t
      have hnot : ¬ (d + t.val < d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : d + t.val - d = t.val := by omega
      congr 1 <;> congr 1 <;> exact Fin.ext hsub
  · simp only [hi, hj, ↓reduceDIte]
    congr 1
    · apply finSumC_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSumC_congr; intro t
      have hnot : ¬ (d + t.val < d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : d + t.val - d = t.val := by omega
      congr 1 <;> congr 1 <;> exact Fin.ext hsub
  · simp only [hi, hj, ↓reduceDIte]
    congr 1
    · apply finSumC_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSumC_congr; intro t
      have hnot : ¬ (d + t.val < d) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : d + t.val - d = t.val := by omega
      congr 1 <;> congr 1 <;> exact Fin.ext hsub

theorem block_triangular_similarity {d r : Nat}
    (H11 : Mat d d) (H12 : Mat d r) (H21 : Mat r d) (H22 : Mat r r) (X : Mat r d)
    (hric : sylvester H22 H11 X = madd (mneg H21) (mmul (mmul X H12) X)) :
    let H := blockMat H11 H12 H21 H22
    let S := blockMat mid mzero X mid
    let Sinv := blockMat mid mzero (mneg X) mid
    mmul Sinv S = mid ∧ mmul S Sinv = mid ∧
    mmul (mmul Sinv H) S =
      blockMat (madd H11 (mmul H12 X)) H12 mzero (msub H22 (mmul X H12)) := by
  have hmmul_zero_r : ∀ {a b c : Nat} (A : Mat a b), mmul A (mzero : Mat b c) = mzero := by
    intro a b c A; funext i j; unfold mmul mzero
    rw [finSumC_congr (fun _ => C.mul_zero _)]; exact finSumC_zero b
  have hmmul_zero_l : ∀ {a b c : Nat} (B : Mat b c), mmul (mzero : Mat a b) B = mzero := by
    intro a b c B; funext i j; unfold mmul mzero
    rw [finSumC_congr (fun _ => C.zero_mul _)]; exact finSumC_zero b
  have hmadd_zero_r : ∀ {a b : Nat} (A : Mat a b), madd A mzero = A := by
    intro a b A; funext i j; exact C.add_zero _
  have hmadd_zero_l : ∀ {a b : Nat} (A : Mat a b), madd mzero A = A := by
    intro a b A; funext i j; exact C.zero_add _
  have hblock_mid : blockMat (mid : Mat d d) mzero mzero (mid : Mat r r) = mid := by
    funext i j; unfold blockMat mid mzero
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin d) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (congrArg (fun x : Fin d => x.val) h))
        simp only [hij, hne, ↓reduceIte]
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
    · simp only [hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hij, ↓reduceIte]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - d, by omega⟩ : Fin r) ≠ ⟨j.val - d, by omega⟩ := by
          intro h; apply hij; apply Fin.ext
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp only [hij, hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [blockMat_mmul]
    simp only [mid_mmul, mmul_mid, hmmul_zero_l, hmmul_zero_r, hmadd_zero_r, hmadd_zero_l]
    have hneg_add : madd (mneg X) X = mzero := funext (fun i => funext (fun j => C.neg_add_cancel _))
    rw [hneg_add, hblock_mid]
  · rw [blockMat_mmul]
    simp only [mid_mmul, mmul_mid, hmmul_zero_l, hmmul_zero_r, hmadd_zero_r, hmadd_zero_l]
    have hadd_neg : madd X (mneg X) = mzero := funext (fun i => funext (fun j => C.add_neg_cancel _))
    rw [hadd_neg, hblock_mid]
  · rw [blockMat_mmul, blockMat_mmul]
    simp only [mid_mmul, mmul_mid, hmmul_zero_l, hmmul_zero_r, hmadd_zero_r, hmadd_zero_l]
    congr 1
    · -- Bottom-left block: (-X H11 + H21) + (-X H12 + H22) X = 0
      rw [add_mmul, mmul_assoc]
      have hneg_mul_l : ∀ {a b c : Nat} (A : Mat a b) (B : Mat b c),
          mmul (mneg A) B = mneg (mmul A B) := by
        intro a b c A B; funext i j; unfold mmul mneg
        rw [← finSumC_neg]; exact finSumC_congr (fun _ => C.neg_mul _ _)
      rw [hneg_mul_l, hneg_mul_l, ← mmul_assoc X H12 X]
      funext i j
      have hrij := congrFun (congrFun hric i) j
      unfold sylvester madd msub mneg at hrij
      unfold madd mneg mzero
      -- hrij : H22 X - X H11 = -H21 + X H12 X
      -- Goal: (-X H11 + H21) + (-X H12 X + H22 X) = 0
      have h1 : mmul H22 X i j + -(mmul X H11 i j) = -(H21 i j) + mmul (mmul X H12) X i j := by
        rw [← C.sub_eq_add_neg]; exact hrij
      have h2 := congrArg (fun z => z + H21 i j + -(mmul (mmul X H12) X i j)) h1
      -- Simplify RHS of h2 to 0
      have hrhs : -(H21 i j) + mmul (mmul X H12) X i j + H21 i j + -(mmul (mmul X H12) X i j) = 0 := by
        rw [C.add_comm (-(H21 i j)), C.add_assoc (mmul (mmul X H12) X i j) (-(H21 i j)) (H21 i j),
            C.neg_add_cancel, C.add_zero, C.add_neg_cancel]
      rw [hrhs] at h2
      rw [← h2]
      simp only [C.add_assoc]
      have hcommC : ∀ a b c : C, a + (b + c) = b + (a + c) := fun a b c => by
        rw [← C.add_assoc, C.add_comm a b, C.add_assoc]
      rw [C.add_comm (-(mmul (mmul X H12) X i j)) (mmul H22 X i j),
          hcommC (H21 i j) (mmul H22 X i j),
          hcommC (-(mmul X H11 i j)) (mmul H22 X i j)]
    · funext i j
      have hneg_mul_l : mmul (mneg X) H12 i j = -(mmul X H12 i j) := by
        unfold mmul mneg; rw [← finSumC_neg]; exact finSumC_congr (fun _ => C.neg_mul _ _)
      unfold madd msub
      rw [hneg_mul_l, C.add_comm, ← C.sub_eq_add_neg]

theorem eigenpair_lift {d r : Nat}
    (H11 : Mat d d) (H12 : Mat d r) (H21 : Mat r d) (H22 : Mat r r) (X : Mat r d)
    (hric : sylvester H22 H11 X = madd (mneg H21) (mmul (mmul X H12) X))
    {mu : C} {v : Vec d} (hv_ne : v ≠ vzero)
    (heig : mvmul (madd H11 (mmul H12 X)) v = vsmul mu v) :
    let v_lift := blockVec v (mvmul X v)
    v_lift ≠ vzero ∧ mvmul (blockMat H11 H12 H21 H22) v_lift = vsmul mu v_lift := by
  refine ⟨?_, ?_⟩
  · intro h0; apply hv_ne; funext i
    have hi := congrFun h0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
    unfold blockVec vzero at hi
    simp only [i.isLt, ↓reduceDIte] at hi
    exact hi
  · rw [blockMat_mvmul]
    have htop : vadd (mvmul H11 v) (mvmul H12 (mvmul X v)) = vsmul mu v := by
      rw [← mvmul_mmul, ← add_mvmul]; exact heig
    have hbot : vadd (mvmul H21 v) (mvmul H22 (mvmul X v)) = vsmul mu (mvmul X v) := by
      -- H21 v + H22 X v = X (H11 + H12 X) v = X (mu v) = mu (X v)!
      have h1 : madd H21 (mmul H22 X) = mmul X (madd H11 (mmul H12 X)) := by
        rw [mmul_add, ← mmul_assoc X H12 X]
        funext i j
        have hrij := congrFun (congrFun hric i) j
        unfold sylvester madd msub mneg at hrij
        unfold madd
        have h2 := congrArg (fun z => z + H21 i j + mmul X H11 i j) hrij
        rw [C.sub_eq_add_neg, C.add_assoc (mmul H22 X i j), C.add_comm (-(mmul X H11 i j)) (H21 i j),
            ← C.add_assoc (mmul H22 X i j), C.add_assoc (mmul H22 X i j + H21 i j),
            C.neg_add_cancel, C.add_zero, C.add_comm (mmul H22 X i j) (H21 i j)] at h2
        rw [C.add_comm (-(H21 i j)), C.add_assoc (mmul (mmul X H12) X i j),
            C.neg_add_cancel, C.add_zero, C.add_comm] at h2
        rw [C.add_comm (mmul H22 X i j) (H21 i j), C.add_comm (mmul (mmul X H12) X i j) (mmul X H11 i j)] at h2
        exact h2
      rw [← mvmul_mmul, ← add_mvmul, h1, mvmul_mmul, heig, mvmul_smul]
    rw [htop, hbot]
    funext i; unfold blockVec vsmul
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte]

/-! ## Section 6: Complete Resolution of Simons Workshop Problem 3.4 -/

/-! ### Part 6.1: Block Perturbation Bounds for `Q* A Q` Irrespective of `W` -/

theorem block_perturbation_H21 {n d r : Nat}
    {A : Mat n n} {V : Mat n d} {Q1 : Mat n d} {Q2 : Mat n r} {normA tau : R}
    (hA : OpNormLe A normA)
    (hV_iso : mmul (madj V) V = mid)
    (hV_inv : mmul A V = mmul V (mmul (madj V) (mmul A V)))
    (hQ2_iso : mmul (madj Q2) Q2 = mid)
    (hQ2_orth : mmul (madj Q2) Q1 = mzero)
    (hprox : OpNormLe (msub Q1 V) tau) :
    OpNormLe (mmul (madj Q2) (mmul A Q1)) ((2 : R) * normA * tau) := by
  -- H21 = Q2* A Q1 = Q2* A V + Q2* A (Q1 - V) = Q2* (V - Q1) A11 + Q2* A (Q1 - V)
  let A11 : Mat d d := mmul (madj V) (mmul A V)
  have hQ2V : mmul (madj Q2) V = mneg (mmul (madj Q2) (msub Q1 V)) := by
    rw [mmul_sub, hQ2_orth]
    funext i j; unfold mneg msub mzero
    rw [C.sub_eq_add_neg, C.zero_add, C.neg_neg]
  have hdecomp : mmul (madj Q2) (mmul A Q1) =
      madd (mmul (mneg (mmul (madj Q2) (msub Q1 V))) A11)
           (mmul (madj Q2) (mmul A (msub Q1 V))) := by
    have hQ1 : Q1 = madd V (msub Q1 V) := by
      funext i j; unfold madd msub
      rw [C.sub_eq_add_neg, C.add_comm (Q1 i j), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have h1 : mmul (madj Q2) (mmul A Q1) =
        madd (mmul (madj Q2) (mmul A V)) (mmul (madj Q2) (mmul A (msub Q1 V))) := by
      have h2 := congrArg (fun M => mmul (madj Q2) (mmul A M)) hQ1
      rw [mmul_add, mmul_add] at h2; exact h2
    rw [h1, hV_inv, ← mmul_assoc (madj Q2) V A11, hQ2V]
  have hA11_norm : OpNormLe A11 normA := by
    have h1 := opNormLe_mmul (opNormLe_madj (opNormLe_isometry hV_iso))
      (opNormLe_mmul hA (opNormLe_isometry hV_iso))
    rw [R.one_mul, R.mul_one] at h1; exact h1
  have hQ2_norm : OpNormLe (madj Q2) 1 := opNormLe_madj (opNormLe_isometry hQ2_iso)
  have hneg_op : ∀ {a b : Nat} {M : Mat a b} {c : R}, OpNormLe M c → OpNormLe (mneg M) c := by
    intro a b M c hM; refine ⟨hM.1, fun x => ?_⟩
    have hmv : mvmul (mneg M) x = vneg (mvmul M x) := by
      funext i; unfold mvmul mneg vneg; rw [← finSumC_neg]; exact finSumC_congr (fun _ => C.neg_mul _ _)
    rw [hmv, vnorm_neg]; exact hM.2 x
  have ht1 : OpNormLe (mmul (mneg (mmul (madj Q2) (msub Q1 V))) A11) (tau * normA) := by
    have h1 := opNormLe_mmul (hneg_op (opNormLe_mmul hQ2_norm hprox)) hA11_norm
    rw [R.one_mul] at h1; exact h1
  have ht2 : OpNormLe (mmul (madj Q2) (mmul A (msub Q1 V))) (normA * tau) := by
    have h1 := opNormLe_mmul hQ2_norm (opNormLe_mmul hA hprox)
    rw [R.one_mul] at h1; exact h1
  have hsum := opNormLe_add ht1 ht2
  rw [← hdecomp, R.mul_comm tau normA] at hsum
  have h2eq : normA * tau + normA * tau = (2 : R) * normA * tau := by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
      change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
    rw [R.mul_assoc 2, h2, R.add_mul, R.one_mul]
  rw [h2eq] at hsum; exact hsum

theorem block_perturbation_H11 {n d : Nat}
    {A : Mat n n} {V Q1 : Mat n d} {normA tau : R}
    (hA : OpNormLe A normA)
    (hV_iso : mmul (madj V) V = mid)
    (hQ1_iso : mmul (madj Q1) Q1 = mid)
    (hprox : OpNormLe (msub Q1 V) tau) :
    OpNormLe (msub (mmul (madj Q1) (mmul A Q1)) (mmul (madj V) (mmul A V))) ((2 : R) * normA * tau) := by
  -- Q1* A Q1 - V* A V = (Q1 - V)* A Q1 + V* A (Q1 - V)
  have hdecomp : msub (mmul (madj Q1) (mmul A Q1)) (mmul (madj V) (mmul A V)) =
      madd (mmul (madj (msub Q1 V)) (mmul A Q1)) (mmul (madj V) (mmul A (msub Q1 V))) := by
    have hmadj_sub : madj (msub Q1 V) = msub (madj Q1) (madj V) := by
      funext i j; unfold madj msub; exact C.conj_sub _ _
    rw [hmadj_sub, sub_mmul, mmul_sub, mmul_sub]
    funext i j; unfold madd msub
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
        C.add_assoc, ← C.add_assoc (-(mmul (madj V) (mmul A Q1) i j)),
        C.neg_add_cancel, C.zero_add]
  have ht1 : OpNormLe (mmul (madj (msub Q1 V)) (mmul A Q1)) (tau * normA) := by
    have h1 := opNormLe_mmul (opNormLe_madj hprox) (opNormLe_mmul hA (opNormLe_isometry hQ1_iso))
    rw [R.mul_one] at h1; exact h1
  have ht2 : OpNormLe (mmul (madj V) (mmul A (msub Q1 V))) (normA * tau) := by
    have h1 := opNormLe_mmul (opNormLe_madj (opNormLe_isometry hV_iso)) (opNormLe_mmul hA hprox)
    rw [R.one_mul] at h1; exact h1
  have hsum := opNormLe_add ht1 ht2
  rw [← hdecomp, R.mul_comm tau normA] at hsum
  have h2eq : normA * tau + normA * tau = (2 : R) * normA * tau := by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
      change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
    rw [R.mul_assoc 2, h2, R.add_mul, R.one_mul]
  rw [h2eq] at hsum; exact hsum

theorem block_perturbation_H12 {n d r : Nat}
    {A : Mat n n} {Q1 : Mat n d} {Q2 : Mat n r} {normA : R}
    (hA : OpNormLe A normA)
    (hQ1_iso : mmul (madj Q1) Q1 = mid)
    (hQ2_iso : mmul (madj Q2) Q2 = mid) :
    OpNormLe (mmul (madj Q1) (mmul A Q2)) normA := by
  have h := opNormLe_mmul (opNormLe_madj (opNormLe_isometry hQ1_iso))
    (opNormLe_mmul hA (opNormLe_isometry hQ2_iso))
  rw [R.one_mul, R.mul_one] at h; exact h

/-! ### Numerical Range Proximity of `H22 = Q2* A Q2` to `W(A22)` Irrespective of `W` -/

theorem rayleigh_H22_prox {n d m r : Nat}
    {A : Mat n n} {V : Mat n d} {Vperp : Mat n m} {Q1 : Mat n d} {Q2 : Mat n r} {normA tau : R}
    (hA : OpNormLe A normA)
    (hV_iso : mmul (madj V) V = mid)
    (hcomplete : madd (mmul V (madj V)) (mmul Vperp (madj Vperp)) = mid)
    (hV_inv : mmul (madj Vperp) (mmul A V) = mzero)
    (hQ2_iso : mmul (madj Q2) Q2 = mid)
    (hQ2_orth : mmul (madj Q2) Q1 = mzero)
    (hprox : OpNormLe (msub Q1 V) tau) (y : Vec r) :
    let u := mvmul Q2 y
    let a := mvmul (madj V) u
    let b := mvmul (madj Vperp) u
    let H22 := mmul (madj Q2) (mmul A Q2)
    let A22 := mmul (madj Vperp) (mmul A Vperp)
    vnorm a ≤ tau * vnorm y ∧
    vnormSq a + vnormSq b = vnormSq y ∧
    C.abs (vdot y (mvmul H22 y) - vdot b (mvmul A22 b)) ≤ normA * tau * vnormSq y := by
  intro u a b H22 A22
  have hu_norm : vnorm u = vnorm y := by
    have hsq : vnormSq u = vnormSq y := by
      have h := congrArg C.re (show vdot u u = vdot y y by
        dsimp only [u]; rw [vdot_mvmul, ← mvmul_mmul, hQ2_iso, mvmul_mid])
      rw [vdot_self, vdot_self] at h; exact h
    unfold vnorm; rw [hsq]
  have ha_le : vnorm a ≤ tau * vnorm y := by
    have hVQ2 : mmul (madj V) Q2 = mneg (mmul (madj (msub Q1 V)) Q2) := by
      have h1 : mmul (madj Q1) Q2 = mzero := by
        rw [← madj_madj (mmul (madj Q1) Q2), madj_mmul, madj_madj, hQ2_orth]
        funext i j; exact C.conj_zero
      have hmadj_sub : madj (msub Q1 V) = msub (madj Q1) (madj V) := by
        funext i j; unfold madj msub; exact C.conj_sub _ _
      rw [hmadj_sub, sub_mmul, h1]
      funext i j; unfold mneg msub mzero
      rw [C.sub_eq_add_neg, C.zero_add, C.neg_neg]
    have ha_eq : a = vneg (mvmul (mmul (madj (msub Q1 V)) Q2) y) := by
      dsimp only [a, u]; rw [← mvmul_mmul, hVQ2]
      funext i; unfold mvmul mneg vneg; rw [← finSumC_neg]; exact finSumC_congr (fun _ => C.neg_mul _ _)
    rw [ha_eq, vnorm_neg]
    have hop := opNormLe_mmul (opNormLe_madj hprox) (opNormLe_isometry hQ2_iso)
    rw [R.mul_one] at hop; exact hop.2 y
  have hpyth : vnormSq a + vnormSq b = vnormSq y := by
    have h1 := congrArg C.re (show vdot a a + vdot b b = vdot u u by
      have ha1 : vdot a a = vdot u (mvmul (mmul V (madj V)) u) := by
        dsimp only [a]
        have h := vdot_mvmul u V (mvmul (madj V) u)
        rw [mvmul_mmul]; exact h.symm
      have hb1 : vdot b b = vdot u (mvmul (mmul Vperp (madj Vperp)) u) := by
        dsimp only [b]
        have h := vdot_mvmul u Vperp (mvmul (madj Vperp) u)
        rw [mvmul_mmul]; exact h.symm
      rw [ha1, hb1, ← vdot_add_right, ← add_mvmul, hcomplete, mvmul_mid])
    rw [vdot_self, vdot_self, vdot_self] at h1
    change vnormSq a + vnormSq b = vnormSq u at h1
    have hu_sq : vnormSq u = vnormSq y := by rw [← vnorm_sq u, hu_norm, vnorm_sq y]
    rw [hu_sq] at h1; exact h1
  have hdiff : C.abs (vdot y (mvmul H22 y) - vdot b (mvmul A22 b)) ≤ normA * tau * vnormSq y := by
    have hu_decomp : u = vadd (mvmul V a) (mvmul Vperp b) := by
      have h1 : mvmul V a = mvmul (mmul V (madj V)) u := by dsimp only [a]; rw [mvmul_mmul]
      have h2 : mvmul Vperp b = mvmul (mmul Vperp (madj Vperp)) u := by dsimp only [b]; rw [mvmul_mmul]
      rw [h1, h2, ← add_mvmul, hcomplete, mvmul_mid]
    have hHy : vdot y (mvmul H22 y) = vdot u (mvmul A u) := by
      dsimp only [H22, u]
      rw [mvmul_mmul, mvmul_mmul, vdot_mvmul, madj_madj]
    have hbu : vdot (mvmul Vperp b) (mvmul A u) = vdot b (mvmul A22 b) := by
      have hAu : mvmul A u = vadd (mvmul (mmul A V) a) (mvmul (mmul A Vperp) b) := by
        have h := congrArg (fun w => mvmul A w) hu_decomp
        rw [mvmul_add, ← mvmul_mmul A V a, ← mvmul_mmul A Vperp b] at h; exact h
      rw [hAu, vdot_add_right]
      have hterm1 : vdot (mvmul Vperp b) (mvmul (mmul A V) a) = 0 := by
        have h1 := vdot_mvmul b (madj Vperp) (mvmul (mmul A V) a)
        rw [madj_madj] at h1
        rw [← h1, ← mvmul_mmul, hV_inv]
        have hz : mvmul (mzero : Mat m d) a = vzero := by
          funext i; unfold mvmul mzero vzero
          rw [finSumC_congr (fun _ => C.zero_mul _)]; exact finSumC_zero d
        rw [hz]; unfold vdot vzero; rw [finSumC_congr (fun _ => C.mul_zero _)]; exact finSumC_zero m
      have hterm2 : vdot (mvmul Vperp b) (mvmul (mmul A Vperp) b) = vdot b (mvmul A22 b) := by
        have h1 := vdot_mvmul b (madj Vperp) (mvmul (mmul A Vperp) b)
        rw [madj_madj] at h1
        rw [← h1, ← mvmul_mmul]
      rw [hterm1, hterm2, C.zero_add]
    have hsub_eq : vdot y (mvmul H22 y) - vdot b (mvmul A22 b) = vdot a (mvmul (madj V) (mvmul A u)) := by
      rw [hHy, ← hbu]
      have h1 : vdot u (mvmul A u) = vdot (mvmul V a) (mvmul A u) + vdot (mvmul Vperp b) (mvmul A u) := by
        have h := congrArg (fun w => vdot w (mvmul A u)) hu_decomp
        rw [vdot_add_left] at h; exact h
      rw [h1, C.sub_eq_add_neg, C.add_assoc, C.add_neg_cancel, C.add_zero]
      have h2 := vdot_mvmul a (madj V) (mvmul A u)
      rw [madj_madj] at h2; exact h2.symm
    rw [hsub_eq]
    have hcs := vdot_cauchy_schwarz a (mvmul (madj V) (mvmul A u))
    have hVAu : vnorm (mvmul (madj V) (mvmul A u)) ≤ normA * vnorm y := by
      have h1 := (opNormLe_mmul (opNormLe_madj (opNormLe_isometry hV_iso)) hA).2 u
      rw [R.one_mul, hu_norm, mvmul_mmul] at h1; exact h1
    have hprod := R.le_trans
      (R.mul_le_mul_of_nonneg_left hVAu (vnorm_nonneg a))
      (R.mul_le_mul_of_nonneg_right ha_le (R.mul_nonneg hA.1 (vnorm_nonneg y)))
    have hrhs : tau * vnorm y * (normA * vnorm y) = normA * tau * vnormSq y := by
      rw [← vnorm_sq y, R.mul_assoc, ← R.mul_assoc (vnorm y) normA, R.mul_comm (vnorm y) normA,
          R.mul_assoc normA, ← R.mul_assoc tau normA, R.mul_comm tau normA, R.mul_assoc]
    rw [hrhs] at hprod
    exact R.le_trans hcs hprod
  exact ⟨ha_le, hpyth, hdiff⟩

/-! ### Part 6.2: Bauer-Fike Eigenvalue Perturbation Bound -/

theorem bauer_fike {d : Nat} {A11 A11_tilde P Pinv : Mat d d} {lams : Fin d → C}
    {Mp Mpinv err : R}
    (hdiag : mmul A11 P = mmul P (mdiag lams))
    (hPinv_l : mmul Pinv P = mid)
    (hPinv_r : mmul P Pinv = mid)
    (hMp : OpNormLe P Mp) (hMpinv : OpNormLe Pinv Mpinv)
    (herr : OpNormLe (msub A11_tilde A11) err)
    {mu : C} {v : Vec d} (hv_ne : v ≠ vzero)
    (heig : mvmul A11_tilde v = vsmul mu v) :
    ∃ j : Fin d, C.abs (mu - lams j) ≤ Mp * Mpinv * err := by
  -- Let y = Pinv v ≠ 0. Then (mu I - Λ) y = Pinv (A11_tilde - A11) P y.
  let y : Vec d := mvmul Pinv v
  have hy_ne : y ≠ vzero := by
    intro h0; apply hv_ne
    have h1 : mvmul P y = v := by dsimp only [y]; rw [← mvmul_mmul, hPinv_r, mvmul_mid]
    rw [h0] at h1
    have h2 : mvmul P vzero = vzero := by
      funext i; unfold mvmul vzero; rw [finSumC_congr (fun _ => C.mul_zero _)]; exact finSumC_zero d
    rw [h2] at h1; exact h1.symm
  have hy_pos : (0 : R) < vnorm y := ⟨vnorm_nonneg y, fun h => hy_ne ((vnorm_eq_zero_iff y).mp h.symm)⟩
  have hPy : mvmul P y = v := by dsimp only [y]; rw [← mvmul_mmul, hPinv_r, mvmul_mid]
  have hdiff_eq : vsub (vsmul mu y) (mvmul (mdiag lams) y) =
      mvmul Pinv (mvmul (msub A11_tilde A11) (mvmul P y)) := by
    rw [hPy, sub_mvmul, heig, mvmul_sub, mvmul_smul]
    congr 1
    have h1 : mvmul Pinv (mvmul A11 v) = mvmul (mdiag lams) y := by
      rw [← hPy, ← mvmul_mmul, ← mvmul_mmul, mmul_assoc Pinv A11 P, hdiag, ← mmul_assoc Pinv P, hPinv_l, mid_mmul]
    exact h1.symm
  have hnorm_rhs : vnorm (vsub (vsmul mu y) (mvmul (mdiag lams) y)) ≤ Mp * Mpinv * err * vnorm y := by
    rw [hdiff_eq]
    have h1 := hMpinv.2 (mvmul (msub A11_tilde A11) (mvmul P y))
    have h2 := R.mul_le_mul_of_nonneg_left (herr.2 (mvmul P y)) hMpinv.1
    have h3 := R.mul_le_mul_of_nonneg_left (hMp.2 y) (R.mul_nonneg hMpinv.1 herr.1)
    rw [R.mul_assoc Mpinv err] at h3
    have h4 := R.le_trans h1 (R.le_trans h2 h3)
    have hcomm : Mpinv * err * (Mp * vnorm y) = Mp * Mpinv * err * vnorm y := by
      rw [← R.mul_assoc (Mpinv * err) Mp (vnorm y), R.mul_comm (Mpinv * err) Mp,
          ← R.mul_assoc Mp Mpinv err]
    rw [hcomm] at h4; exact h4
  -- If ∀ j, |mu - lams j| > Mp * Mpinv * err, then ‖(mu I - Λ) y‖ > Mp * Mpinv * err * ‖y‖, contradiction!
  apply Classical.byContradiction; intro hno
  have hall : ∀ j : Fin d, Mp * Mpinv * err < C.abs (mu - lams j) := fun j =>
    R.lt_of_not_le (fun hle => hno ⟨j, hle⟩)
  let B : R := Mp * Mpinv * err
  have hBnn : (0 : R) ≤ B := R.mul_nonneg (R.mul_nonneg hMp.1 hMpinv.1) herr.1
  -- Show B^2 * vnormSq y < vnormSq (vsub (vsmul mu y) (mvmul (mdiag lams) y))
  have hcoord : ∀ j : Fin d,
      vsub (vsmul mu y) (mvmul (mdiag lams) y) j = (mu - lams j) * y j := by
    intro j; unfold vsub vsmul mvmul mdiag
    have h : finSumC d (fun t => (if j = t then lams j else 0) * y t) =
        finSumC d (fun t => if t = j then lams j * y j else 0) :=
      finSumC_congr (fun t => by
        by_cases ht : t = j
        · subst ht; simp
        · have ht' : j ≠ t := fun he => ht he.symm
          simp only [ht, ht', ↓reduceIte, C.zero_mul])
    rw [h, finSumC_delta, C.sub_mul]
  -- Pick j0 where y j0 ≠ 0 (exists since y ≠ vzero)
  have hex_j0 : ∃ j0 : Fin d, y j0 ≠ 0 := by
    apply Classical.byContradiction; intro hno0; apply hy_ne
    funext j; exact Classical.byContradiction (fun hne => hno0 ⟨j, hne⟩)
  obtain ⟨j0, hj0⟩ := hex_j0
  have hterm_le : ∀ j : Fin d, (B * B) * C.normSq (y j) ≤ C.normSq ((mu - lams j) * y j) := by
    intro j
    rw [C.normSq_mul, ← C.abs_sq (mu - lams j)]
    have hle := (hall j).1
    have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hle hBnn)
      (R.mul_le_mul_of_nonneg_right hle (C.abs_nonneg _))
    exact R.mul_le_mul_of_nonneg_right hsq (C.normSq_nonneg _)
  have hterm_lt : (B * B) * C.normSq (y j0) < C.normSq ((mu - lams j0) * y j0) := by
    rw [C.normSq_mul, ← C.abs_sq (mu - lams j0)]
    have hlt := hall j0
    have hsq := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt.1 hBnn)
      (R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hBnn hlt))
    have hy0pos : (0 : R) < C.normSq (y j0) :=
      ⟨C.normSq_nonneg _, fun h => hj0 ((C.normSq_eq_zero_iff _).mp h.symm)⟩
    exact R.mul_lt_mul_of_pos_right hsq hy0pos
  have hsum_lt : (B * B) * vnormSq y < vnormSq (vsub (vsmul mu y) (mvmul (mdiag lams) y)) := by
    unfold vnormSq
    have hrhs_eq : finSumR d (fun j => C.normSq (vsub (vsmul mu y) (mvmul (mdiag lams) y) j)) =
        finSumR d (fun j => C.normSq ((mu - lams j) * y j)) :=
      finSumR_congr (fun j => by rw [hcoord j])
    rw [← finSumR_mul_left, hrhs_eq]
    have hfin_lt : ∀ (k : Nat) (f g : Fin k → R) (idx : Fin k),
        (∀ i, f i ≤ g i) → f idx < g idx → finSumR k f < finSumR k g := by
      intro k f g idx hle hlt
      induction k with
      | zero => exact Fin.elim0 idx
      | succ l ih =>
        unfold finSumR
        cases idx using Fin.lastCases with
        | last =>
          exact R.lt_of_le_of_lt (R.add_le_add_right _ (finSumR_le (fun i => hle i.castSucc)))
            (R.add_lt_add_left _ hlt)
        | cast i0 =>
          exact R.lt_of_lt_of_le
            (R.add_lt_add_right _ (ih (fun i => f i.castSucc) (fun i => g i.castSucc) i0
              (fun i => hle i.castSucc) hlt))
            (R.add_le_add_left _ (hle (Fin.last l)))
    exact hfin_lt d _ _ j0 hterm_le hterm_lt
  have hsq_le : vnormSq (vsub (vsmul mu y) (mvmul (mdiag lams) y)) ≤ (B * B) * vnormSq y := by
    rw [← vnorm_sq, ← vnorm_sq y]
    have h1 := R.le_trans
      (R.mul_le_mul_of_nonneg_left hnorm_rhs (vnorm_nonneg _))
      (R.mul_le_mul_of_nonneg_right hnorm_rhs (R.mul_nonneg hBnn (vnorm_nonneg y)))
    have hrhs : B * vnorm y * (B * vnorm y) = (B * B) * (vnorm y * vnorm y) := by
      rw [R.mul_assoc, ← R.mul_assoc (vnorm y) B, R.mul_comm (vnorm y) B,
          R.mul_assoc B, ← R.mul_assoc B B]
    rw [hrhs] at h1; exact h1
  exact R.not_le_of_lt hsum_lt hsq_le

/-! ### Part 6.3: Main Theorem A (General Non-Hermitian `A`, Numerical-Range Separation) -/

theorem problem3_4_numRange_separation {n d m r : Nat}
    (A : Mat n n) (V : Mat n d) (Vperp : Mat n m) (Q1 : Mat n d) (Q2 : Mat n r)
    {normA tau delta : R}
    (hA : OpNormLe A normA)
    (hV_iso : mmul (madj V) V = mid)
    (hVp_iso : mmul (madj Vperp) Vperp = mid)
    (hcomplete : madd (mmul V (madj V)) (mmul Vperp (madj Vperp)) = mid)
    (hV_inv : mmul (madj Vperp) (mmul A V) = mzero)
    (hQ1_iso : mmul (madj Q1) Q1 = mid)
    (hQ2_iso : mmul (madj Q2) Q2 = mid)
    (hQ2_orth : mmul (madj Q2) Q1 = mzero)
    (hprox : OpNormLe (msub Q1 V) tau)
    (htau_lt1 : tau < 1)
    (hsepA : NumRangeSeparated (mmul (madj V) (mmul A V)) (mmul (madj Vperp) (mmul A Vperp)) delta)
    (hdelta_tilde_pos : (0 : R) < delta - (4 : R) * normA * tau)
    (hsmall : (8 : R) * R.sqrt (R.ofNat d) * normA * normA * tau <
      (delta - (4 : R) * normA * tau) * (delta - (4 : R) * normA * tau)) :
    let A11 := mmul (madj V) (mmul A V)
    let H11 := mmul (madj Q1) (mmul A Q1)
    let H12 := mmul (madj Q1) (mmul A Q2)
    let H21 := mmul (madj Q2) (mmul A Q1)
    let H22 := mmul (madj Q2) (mmul A Q2)
    let H := blockMat H11 H12 H21 H22
    let delta_tilde := delta - (4 : R) * normA * tau
    ∃ (X : Mat r d),
      let A11_tilde := madd H11 (mmul H12 X)
      let S := blockMat mid mzero X mid
      let Sinv := blockMat mid mzero (mneg X) mid
      mmul Sinv S = mid ∧
      mmul S Sinv = mid ∧
      mmul (mmul Sinv H) S = blockMat A11_tilde H12 mzero (msub H22 (mmul X H12)) ∧
      OpNormLe (msub A11_tilde A11)
        ((2 : R) * normA * tau + (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / delta_tilde) ∧
      (∀ (mu : C) (v : Vec d), v ≠ vzero → mvmul A11_tilde v = vsmul mu v →
        ∃ v_lift : Vec (d + r), v_lift ≠ vzero ∧ mvmul H v_lift = vsmul mu v_lift) := by
  intro A11 H11 H12 H21 H22 H delta_tilde
  -- Step 1: Derive A V = V A11 from Vperp* A V = 0 and completeness
  have hAV : mmul A V = mmul V A11 := by
    have h1 : mmul A V = mmul (madd (mmul V (madj V)) (mmul Vperp (madj Vperp))) (mmul A V) := by
      rw [hcomplete, mid_mmul]
    rw [h1, add_mmul, mmul_assoc V (madj V), mmul_assoc Vperp (madj Vperp), hV_inv]
    have hz : mmul Vperp (mzero : Mat m d) = mzero := by
      funext i j; unfold mmul mzero; rw [finSumC_congr (fun _ => C.mul_zero _)]; exact finSumC_zero m
    rw [hz]; funext i j; exact C.add_zero _
  -- Step 2: Block bounds
  have hH21_op : OpNormLe H21 ((2 : R) * normA * tau) :=
    block_perturbation_H21 hA hV_iso hAV hQ2_iso hQ2_orth hprox
  have hH11_op : OpNormLe (msub H11 A11) ((2 : R) * normA * tau) :=
    block_perturbation_H11 hA hV_iso hQ1_iso hprox
  have hH12_op : OpNormLe H12 normA :=
    block_perturbation_H12 hA hQ1_iso hQ2_iso
  have hH21_f : fnorm H21 ≤ R.sqrt (R.ofNat d) * ((2 : R) * normA * tau) :=
    fnorm_le_sqrt_mul_op hH21_op
  -- Step 3: Show NumRangeSeparated H11 H22 delta_tilde
  have hsepH : NumRangeSeparated H11 H22 delta_tilde := by
    obtain ⟨_, u0, c, hu0, hA11_nr, hA22_nr⟩ := hsepA
    refine ⟨hdelta_tilde_pos, u0, c + (2 : R) * normA * tau, hu0, ?_, ?_⟩
    · -- Lower bound on H11: Re(u0 x* H11 x) ≥ (c + delta - 2*normA*tau) ‖x‖^2
      intro x
      have hdiff : vdot x (mvmul H11 x) = vdot x (mvmul A11 x) + vdot x (mvmul (msub H11 A11) x) := by
        rw [sub_mvmul, vdot_sub_right, C.sub_eq_add_neg, C.add_comm (vdot x (mvmul H11 x)),
            ← C.add_assoc, C.add_neg_cancel, C.zero_add]
      rw [hdiff, C.mul_add]
      change (c + (2 : R) * normA * tau + (delta - (4 : R) * normA * tau)) * vnormSq x ≤
        (u0 * vdot x (mvmul A11 x)).re + (u0 * vdot x (mvmul (msub H11 A11) x)).re
      have herr_re : -((2 : R) * normA * tau * vnormSq x) ≤ (u0 * vdot x (mvmul (msub H11 A11) x)).re := by
        have h1 : C.abs (u0 * vdot x (mvmul (msub H11 A11) x)) ≤ (2 : R) * normA * tau * vnormSq x := by
          rw [C.abs_mul, hu0, R.one_mul, ← vnorm_sq x]
          have hcs := vdot_cauchy_schwarz x (mvmul (msub H11 A11) x)
          have h2 := R.mul_le_mul_of_nonneg_left (hH11_op.2 x) (vnorm_nonneg x)
          rw [← R.mul_assoc, R.mul_comm (vnorm x) ((2 : R) * normA * tau), R.mul_assoc] at h2
          exact R.le_trans hcs h2
        have h2 := (R.abs_le_iff.mp (R.le_trans (C.abs_re_le_abs _) h1)).1
        exact h2
      have hsum := R.add_le_add (hA11_nr x) herr_re
      have hlhs : (c + (2 : R) * normA * tau + (delta - (4 : R) * normA * tau)) * vnormSq x =
          (c + delta) * vnormSq x + -((2 : R) * normA * tau * vnormSq x) := by
        rw [← R.neg_mul, ← R.add_mul]
        congr 1
        have h4 : (4 : R) * normA * tau = (2 : R) * normA * tau + (2 : R) * normA * tau := by
          have h42 : (4 : R) = 2 + 2 := by
            change R.ofRat 4 = R.ofRat 2 + R.ofRat 2; rw [← R.ofRat_add]; congr 1
            change ((4 : Int) : Rat) = ((2 : Int) : Rat) + ((2 : Int) : Rat); rw [← Rat.intCast_add]; rfl
          rw [h42, R.add_mul, R.add_mul]
        rw [R.sub_eq_add_neg, h4, R.neg_add]
        simp only [R.add_assoc]
        have hc : ∀ x1 x2 x3 : R, x1 + (x2 + x3) = x2 + (x1 + x3) := fun x1 x2 x3 => by
          rw [← R.add_assoc, R.add_comm x1 x2, R.add_assoc]
        rw [hc ((2 : R) * normA * tau) delta,
            ← R.add_assoc ((2 : R) * normA * tau) (-((2 : R) * normA * tau)),
            R.add_neg_cancel, R.zero_add]
      rw [hlhs]; exact hsum
    · -- Upper bound on H22: Re(u0 y* H22 y) ≤ (c + 2*normA*tau) ‖y‖^2
      intro y
      by_cases hy0 : vnormSq y = 0
      · have hyz : y = vzero := (vnormSq_eq_zero_iff y).mp hy0
        subst hyz
        have hz : vdot vzero (mvmul H22 vzero) = 0 := by
          unfold vdot vzero; rw [finSumC_congr (fun _ => by rw [C.conj_zero, C.zero_mul])]; exact finSumC_zero r
        rw [hz, C.mul_zero, hy0, R.mul_zero]; exact R.le_refl 0
      · have hypos : (0 : R) < vnormSq y := ⟨vnormSq_nonneg y, fun h => hy0 h.symm⟩
        have hprox22 := rayleigh_H22_prox hA hV_iso hcomplete hV_inv
          hQ2_iso hQ2_orth hprox y
        obtain ⟨ha_le, hpyth, hdiff22⟩ := hprox22
        let u := mvmul Q2 y
        let a := mvmul (madj V) u
        let b := mvmul (madj Vperp) u
        let A22 := mmul (madj Vperp) (mmul A Vperp)
        have ha_sq_le : vnormSq a ≤ tau * tau * vnormSq y := by
          rw [← vnorm_sq a, ← vnorm_sq y]
          have h1 := R.le_trans (R.mul_le_mul_of_nonneg_left ha_le (vnorm_nonneg a))
            (R.mul_le_mul_of_nonneg_right ha_le (R.mul_nonneg hprox.1 (vnorm_nonneg y)))
          have hrhs : tau * vnorm y * (tau * vnorm y) = tau * tau * (vnorm y * vnorm y) := by
            rw [R.mul_assoc, ← R.mul_assoc (vnorm y) tau, R.mul_comm (vnorm y) tau,
                R.mul_assoc tau, ← R.mul_assoc tau tau]
          rw [hrhs] at h1; exact h1
        have hb_pos : (0 : R) < vnormSq b := by
          have htau_sq : tau * tau < 1 := by
            have h1 := R.mul_le_mul_of_nonneg_left htau_lt1.1 hprox.1
            rw [R.mul_one] at h1; exact R.lt_of_le_of_lt h1 htau_lt1
          have ha_lt : vnormSq a < vnormSq y := by
            have h1 := R.mul_lt_mul_of_pos_right htau_sq hypos
            rw [R.one_mul] at h1; exact R.lt_of_le_of_lt ha_sq_le h1
          have hb_eq : vnormSq b = vnormSq y - vnormSq a := by
            have h1 := congrArg (fun z => z - vnormSq a) hpyth
            rw [R.sub_eq_add_neg, R.add_comm (vnormSq a), R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
            exact h1
          rw [hb_eq]; exact R.sub_pos.mpr ha_lt
        -- Re(u0 y* H22 y) = (‖y‖^2/‖b‖^2) Re(u0 b* A22 b) + Re(u0 (y* H22 y - b* A22 b)) - (‖a‖^2/‖b‖^2) Re(u0 b* A22 b)
        have hdecomp_re : (u0 * vdot y (mvmul H22 y)).re =
            (vnormSq y / vnormSq b) * (u0 * vdot b (mvmul A22 b)).re +
            (u0 * (vdot y (mvmul H22 y) - vdot b (mvmul A22 b))).re -
            (vnormSq a / vnormSq b) * (u0 * vdot b (mvmul A22 b)).re := by
          have hcoeff : vnormSq y / vnormSq b - vnormSq a / vnormSq b = 1 := by
            rw [R.div_def, R.div_def, ← R.sub_mul]
            have hb_eq : vnormSq y - vnormSq a = vnormSq b := by
              rw [← hpyth, R.sub_eq_add_neg, R.add_comm (vnormSq a), R.add_assoc, R.add_neg_cancel, R.add_zero]
            rw [hb_eq]; exact R.mul_inv_cancel hb_pos.2.symm
          have h1 : (vnormSq y / vnormSq b) * (u0 * vdot b (mvmul A22 b)).re -
              (vnormSq a / vnormSq b) * (u0 * vdot b (mvmul A22 b)).re = (u0 * vdot b (mvmul A22 b)).re := by
            rw [← R.sub_mul, hcoeff, R.one_mul]
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (u0 * (vdot y (mvmul H22 y) - vdot b (mvmul A22 b))).re,
              ← R.add_assoc, ← R.sub_eq_add_neg, h1]
          rw [C.mul_sub]
          change (u0 * vdot y (mvmul H22 y)).re =
            (u0 * vdot b (mvmul A22 b)).re + ((u0 * vdot y (mvmul H22 y)).re - (u0 * vdot b (mvmul A22 b)).re)
          rw [R.sub_eq_add_neg, R.add_comm (u0 * vdot y (mvmul H22 y)).re, ← R.add_assoc,
              R.add_neg_cancel, R.zero_add]
        rw [hdecomp_re]
        -- Term 1: (‖y‖^2/‖b‖^2) Re(u0 b* A22 b) ≤ c * ‖y‖^2
        have ht1 : (vnormSq y / vnormSq b) * (u0 * vdot b (mvmul A22 b)).re ≤ c * vnormSq y := by
          have h1 := R.mul_le_mul_of_nonneg_left (hA22_nr b) (R.div_nonneg hypos.1 hb_pos)
          have hrhs : (vnormSq y / vnormSq b) * (c * vnormSq b) = c * vnormSq y := by
            rw [R.div_def, R.mul_comm c (vnormSq b), ← R.mul_assoc, R.mul_assoc (vnormSq y),
                R.inv_mul_cancel hb_pos.2.symm, R.mul_one, R.mul_comm]
          rw [hrhs] at h1; exact h1
        -- Term 2: Re(u0 (y* H22 y - b* A22 b)) ≤ normA * tau * ‖y‖^2
        have ht2 : (u0 * (vdot y (mvmul H22 y) - vdot b (mvmul A22 b))).re ≤ normA * tau * vnormSq y := by
          have h1 := C.re_le_abs (u0 * (vdot y (mvmul H22 y) - vdot b (mvmul A22 b)))
          rw [C.abs_mul, hu0, R.one_mul] at h1
          exact R.le_trans h1 hdiff22
        -- Term 3: -(‖a‖^2/‖b‖^2) Re(u0 b* A22 b) ≤ normA * ‖a‖^2 ≤ normA * tau * ‖y‖^2
        have ht3 : -((vnormSq a / vnormSq b) * (u0 * vdot b (mvmul A22 b)).re) ≤ normA * tau * vnormSq y := by
          have hA22_op : OpNormLe A22 normA := by
            have h := opNormLe_mmul (opNormLe_madj (opNormLe_isometry hVp_iso))
              (opNormLe_mmul hA (opNormLe_isometry hVp_iso))
            rw [R.one_mul, R.mul_one] at h; exact h
          have hbA22 : -((u0 * vdot b (mvmul A22 b)).re) ≤ normA * vnormSq b := by
            have h1 : C.abs (u0 * vdot b (mvmul A22 b)) ≤ normA * vnormSq b := by
              rw [C.abs_mul, hu0, R.one_mul, ← vnorm_sq b]
              have hcs := vdot_cauchy_schwarz b (mvmul A22 b)
              have h2 := R.mul_le_mul_of_nonneg_left (hA22_op.2 b) (vnorm_nonneg b)
              rw [← R.mul_assoc, R.mul_comm (vnorm b) normA, R.mul_assoc] at h2
              exact R.le_trans hcs h2
            have h2 := (R.abs_le_iff.mp (R.le_trans (C.abs_re_le_abs _) h1)).1
            have h3 := R.neg_le_neg h2; rw [R.neg_neg] at h3; exact h3
          rw [← R.mul_neg]
          have h1 := R.mul_le_mul_of_nonneg_left hbA22 (R.div_nonneg (vnormSq_nonneg a) hb_pos)
          have hrhs : (vnormSq a / vnormSq b) * (normA * vnormSq b) = normA * vnormSq a := by
            rw [R.div_def, R.mul_comm normA (vnormSq b), ← R.mul_assoc, R.mul_assoc (vnormSq a),
                R.inv_mul_cancel hb_pos.2.symm, R.mul_one, R.mul_comm]
          rw [hrhs] at h1
          have h2 : normA * vnormSq a ≤ normA * (tau * tau * vnormSq y) :=
            R.mul_le_mul_of_nonneg_left ha_sq_le hA.1
          have h3 : normA * (tau * tau * vnormSq y) ≤ normA * tau * vnormSq y := by
            rw [R.mul_assoc normA tau (vnormSq y)]
            apply R.mul_le_mul_of_nonneg_left _ hA.1
            apply R.mul_le_mul_of_nonneg_right _ hypos.1
            have h' := R.mul_le_mul_of_nonneg_left htau_lt1.1 hprox.1
            rw [R.mul_one] at h'; exact h'
          exact R.le_trans h1 (R.le_trans h2 h3)
        have htot := R.add_le_add (R.add_le_add ht1 ht2) ht3
        have hrhs : c * vnormSq y + normA * tau * vnormSq y + normA * tau * vnormSq y =
            (c + (2 : R) * normA * tau) * vnormSq y := by
          have h2eq : (2 : R) = 1 + 1 := by
            change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
            change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
          rw [R.add_mul, R.add_assoc, ← R.add_mul (normA * tau) (normA * tau)]
          congr 1; congr 1
          rw [R.mul_assoc 2, h2eq, R.add_mul, R.one_mul]
        rw [R.sub_eq_add_neg]
        exact R.le_trans htot (hrhs ▸ R.le_refl _)
  -- Step 4: Apply Riccati Contraction Theorem!
  have hsmall_ric : (4 : R) * normA * fnorm H21 < delta_tilde * delta_tilde := by
    have h1 : (4 : R) * normA * fnorm H21 ≤ (4 : R) * normA * (R.sqrt (R.ofNat d) * ((2 : R) * normA * tau)) :=
      R.mul_le_mul_of_nonneg_left hH21_f (R.mul_nonneg (R.ofRat_lt_ofRat.mpr (by decide : (0 : Rat) < 4)).1 hA.1)
    have h8eq : (4 : R) * normA * (R.sqrt (R.ofNat d) * ((2 : R) * normA * tau)) =
        (8 : R) * R.sqrt (R.ofNat d) * normA * normA * tau := by
      have h42 : (4 : R) * (2 : R) = (8 : R) := by
        change R.ofRat 4 * R.ofRat 2 = R.ofRat 8; rw [← R.ofRat_mul]; congr 1
        change ((4 : Int) : Rat) * ((2 : Int) : Rat) = ((8 : Int) : Rat); rw [← Rat.intCast_mul]; rfl
      rw [← h42]; simp only [R.mul_assoc]
      have hc : ∀ a b c : R, a * (b * c) = b * (a * c) := fun a b c => by
        rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
      rw [hc normA (R.sqrt (R.ofNat d)), hc normA 2, hc (R.sqrt (R.ofNat d)) 2]
    rw [h8eq] at h1
    exact R.lt_of_le_of_lt h1 hsmall
  obtain ⟨X, hX_ric, hX_norm⟩ := riccati_exists H11 H12 H21 H22 hdelta_tilde_pos
    (sylvester_lower_bound_numRange hsepH) hH12_op hsmall_ric
  obtain ⟨hS1, hS2, hSt⟩ := block_triangular_similarity H11 H12 H21 H22 X hX_ric
  refine ⟨X, hS1, hS2, hSt, ?_, ?_⟩
  · -- OpNormLe (msub (madd H11 (mmul H12 X)) A11) (...)
    have hdecomp : msub (madd H11 (mmul H12 X)) A11 = madd (msub H11 A11) (mmul H12 X) := by
      funext i j; unfold madd msub
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, C.add_comm (mmul H12 X i j), ← C.add_assoc]
    rw [hdecomp]
    have hH12X_op : OpNormLe (mmul H12 X)
        ((4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / delta_tilde) := by
      have h1 := opNormLe_mmul hH12_op (opNormLe_of_fnorm X)
      have hbd : normA * fnorm X ≤ (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / delta_tilde := by
        have ha := R.mul_le_mul_of_nonneg_left hX_norm hA.1
        have hb := R.mul_le_mul_of_nonneg_left
          (R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hH21_f R.two_pos.1)
            (R.inv_pos hdelta_tilde_pos).1) hA.1
        have hcomb := R.le_trans ha hb
        have heq : normA * (2 * (R.sqrt (R.ofNat d) * (2 * normA * tau)) * delta_tilde⁻¹) =
            (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / delta_tilde := by
          have h42 : (2 : R) * (2 : R) = (4 : R) := by
            change R.ofRat 2 * R.ofRat 2 = R.ofRat 4; rw [← R.ofRat_mul]; congr 1
            change ((2 : Int) : Rat) * ((2 : Int) : Rat) = ((4 : Int) : Rat); rw [← Rat.intCast_mul]; rfl
          rw [← h42, R.div_def]; simp only [R.mul_assoc]
          have hc : ∀ a b c : R, a * (b * c) = b * (a * c) := fun a b c => by
            rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
          rw [hc normA 2, hc normA (R.sqrt (R.ofNat d)), hc normA 2, hc (R.sqrt (R.ofNat d)) 2]
        rw [heq] at hcomb; exact hcomb
      refine ⟨R.le_trans h1.1 hbd, fun v => R.le_trans (h1.2 v) (R.mul_le_mul_of_nonneg_right hbd (vnorm_nonneg v))⟩
    exact opNormLe_add hH11_op hH12X_op
  · intro mu v hv heig
    obtain ⟨hne, heq⟩ := eigenpair_lift H11 H12 H21 H22 X hX_ric hv heig
    exact ⟨blockVec v (mvmul X v), hne, heq⟩

/-! ### Part 6.4: Exact Scalar Corollary (`d = 1`) -/

theorem problem3_4_scalar_ritz {n m r : Nat}
    (A : Mat n n) (V : Mat n 1) (Vperp : Mat n m) (Q1 : Mat n 1) (Q2 : Mat n r)
    {normA tau delta : R}
    (hA : OpNormLe A normA)
    (hV_iso : mmul (madj V) V = mid)
    (hVp_iso : mmul (madj Vperp) Vperp = mid)
    (hcomplete : madd (mmul V (madj V)) (mmul Vperp (madj Vperp)) = mid)
    (hV_inv : mmul (madj Vperp) (mmul A V) = mzero)
    (hQ1_iso : mmul (madj Q1) Q1 = mid)
    (hQ2_iso : mmul (madj Q2) Q2 = mid)
    (hQ2_orth : mmul (madj Q2) Q1 = mzero)
    (hprox : OpNormLe (msub Q1 V) tau)
    (htau_lt1 : tau < 1)
    (hsepA : NumRangeSeparated (mmul (madj V) (mmul A V)) (mmul (madj Vperp) (mmul A Vperp)) delta)
    (hdelta_tilde_pos : (0 : R) < delta - (4 : R) * normA * tau)
    (hsmall : (8 : R) * normA * normA * tau <
      (delta - (4 : R) * normA * tau) * (delta - (4 : R) * normA * tau)) :
    let lam1 : C := mmul (madj V) (mmul A V) 0 0
    let H := blockMat (mmul (madj Q1) (mmul A Q1)) (mmul (madj Q1) (mmul A Q2))
                      (mmul (madj Q2) (mmul A Q1)) (mmul (madj Q2) (mmul A Q2))
    let delta_tilde := delta - (4 : R) * normA * tau
    ∃ (mu : C) (v_lift : Vec (1 + r)),
      v_lift ≠ vzero ∧
      mvmul H v_lift = vsmul mu v_lift ∧
      C.abs (mu - lam1) ≤ (2 : R) * normA * tau + (4 : R) * normA * normA * tau / delta_tilde := by
  have hsqrt1 : R.sqrt (R.ofNat 1) = 1 := by
    have h1 := R.sqrt_sq_self R.zero_lt_one.1; rw [R.one_mul] at h1; exact h1
  have hsmall' : (8 : R) * R.sqrt (R.ofNat 1) * normA * normA * tau <
      (delta - (4 : R) * normA * tau) * (delta - (4 : R) * normA * tau) := by
    rw [hsqrt1, R.mul_one]; exact hsmall
  obtain ⟨X, _, _, _, herr_op, hlift⟩ := problem3_4_numRange_separation A V Vperp Q1 Q2
    hA hV_iso hVp_iso hcomplete hV_inv hQ1_iso hQ2_iso hQ2_orth hprox htau_lt1
    hsepA hdelta_tilde_pos hsmall'
  let A11_tilde := madd (mmul (madj Q1) (mmul A Q1)) (mmul (mmul (madj Q1) (mmul A Q2)) X)
  let mu : C := A11_tilde 0 0
  let e0 : Vec 1 := fun _ => 1
  have he0_ne : e0 ≠ vzero := fun h => R.zero_ne_one (congrArg C.re (congrFun h 0)).symm
  have heig1 : mvmul A11_tilde e0 = vsmul mu e0 := by
    funext i; have hi : i = 0 := Fin.ext (by omega); subst hi
    unfold mvmul e0 vsmul; change 0 + A11_tilde 0 0 * 1 = mu * 1
    rw [C.zero_add]
  obtain ⟨v_lift, hne, heq⟩ := hlift mu e0 he0_ne heig1
  refine ⟨mu, v_lift, hne, heq, ?_⟩
  rw [hsqrt1, R.mul_one] at herr_op
  have h1 := herr_op.2 e0
  have he0_norm : vnorm e0 = 1 := by
    have hsq : vnormSq e0 = 1 := by
      unfold vnormSq e0; change (0 : R) + (1 * 1 + 0 * 0) = 1
      rw [R.zero_add, R.one_mul, R.zero_mul, R.add_zero]
    unfold vnorm; rw [hsq]; exact hsqrt1
  rw [he0_norm, R.mul_one] at h1
  have hdiff_norm : vnorm (mvmul (msub A11_tilde (mmul (madj V) (mmul A V))) e0) =
      C.abs (mu - mmul (madj V) (mmul A V) 0 0) := by
    unfold vnorm vnormSq C.abs
    congr 1
    change (0 : R) + C.normSq (0 + (mu - mmul (madj V) (mmul A V) 0 0) * 1) = _
    rw [R.zero_add, C.zero_add, C.mul_one]
  rw [hdiff_norm] at h1; exact h1

/-! ### Part 6.5: Main Theorem B (Diagonalizable `A11`, Spectral-vs-Numerical-Range Separation) -/

theorem problem3_4_spectral_separation {n d m r : Nat}
    (A : Mat n n) (V : Mat n d) (Vperp : Mat n m) (Q1 : Mat n d) (Q2 : Mat n r)
    (P Pinv : Mat d d) (lams : Fin d → C)
    {normA tau delta Mp Mpinv : R}
    (hA : OpNormLe A normA)
    (hV_iso : mmul (madj V) V = mid)
    (hVp_iso : mmul (madj Vperp) Vperp = mid)
    (hcomplete : madd (mmul V (madj V)) (mmul Vperp (madj Vperp)) = mid)
    (hV_inv : mmul (madj Vperp) (mmul A V) = mzero)
    (hQ1_iso : mmul (madj Q1) Q1 = mid)
    (hQ2_iso : mmul (madj Q2) Q2 = mid)
    (hQ2_orth : mmul (madj Q2) Q1 = mzero)
    (hprox : OpNormLe (msub Q1 V) tau)
    (htau_lt1 : tau < 1)
    (hdiag : mmul (mmul (madj V) (mmul A V)) P = mmul P (mdiag lams))
    (hPinv_l : mmul Pinv P = mid)
    (hPinv_r : mmul P Pinv = mid)
    (hMp : OpNormLe P Mp) (hMpinv : OpNormLe Pinv Mpinv)
    (hMp_pos : (0 : R) < Mp) (hMpinv_pos : (0 : R) < Mpinv)
    (hspecA : SpecDistFromNumRange lams (mmul (madj Vperp) (mmul A Vperp)) delta)
    (hdelta2_pos : (0 : R) < delta - (2 : R) * normA * tau)
    (hsep_pos : (0 : R) < (delta - (2 : R) * normA * tau) / (Mp * Mpinv) - (2 : R) * normA * tau)
    (hsmall : (8 : R) * R.sqrt (R.ofNat d) * normA * normA * tau <
      ((delta - (2 : R) * normA * tau) / (Mp * Mpinv) - (2 : R) * normA * tau) *
      ((delta - (2 : R) * normA * tau) / (Mp * Mpinv) - (2 : R) * normA * tau)) :
    let A11 := mmul (madj V) (mmul A V)
    let H11 := mmul (madj Q1) (mmul A Q1)
    let H12 := mmul (madj Q1) (mmul A Q2)
    let H21 := mmul (madj Q2) (mmul A Q1)
    let H22 := mmul (madj Q2) (mmul A Q2)
    let H := blockMat H11 H12 H21 H22
    let sep := (delta - (2 : R) * normA * tau) / (Mp * Mpinv) - (2 : R) * normA * tau
    ∃ (X : Mat r d),
      let A11_tilde := madd H11 (mmul H12 X)
      let err := (2 : R) * normA * tau + (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / sep
      OpNormLe (msub A11_tilde A11) err ∧
      (∀ (mu : C) (v : Vec d), v ≠ vzero → mvmul A11_tilde v = vsmul mu v →
        (∃ v_lift : Vec (d + r), v_lift ≠ vzero ∧ mvmul H v_lift = vsmul mu v_lift) ∧
        (∃ j : Fin d, C.abs (mu - lams j) ≤ Mp * Mpinv * err)) := by
  intro A11 H11 H12 H21 H22 H sep
  have hAV : mmul A V = mmul V A11 := by
    have h1 : mmul A V = mmul (madd (mmul V (madj V)) (mmul Vperp (madj Vperp))) (mmul A V) := by
      rw [hcomplete, mid_mmul]
    rw [h1, add_mmul, mmul_assoc V (madj V), mmul_assoc Vperp (madj Vperp), hV_inv]
    have hz : mmul Vperp (mzero : Mat m d) = mzero := by
      funext i j; unfold mmul mzero; rw [finSumC_congr (fun _ => C.mul_zero _)]; exact finSumC_zero m
    rw [hz]; funext i j; exact C.add_zero _
  have hH21_op : OpNormLe H21 ((2 : R) * normA * tau) :=
    block_perturbation_H21 hA hV_iso hAV hQ2_iso hQ2_orth hprox
  have hH11_op : OpNormLe (msub H11 A11) ((2 : R) * normA * tau) :=
    block_perturbation_H11 hA hV_iso hQ1_iso hprox
  have hH12_op : OpNormLe H12 normA := block_perturbation_H12 hA hQ1_iso hQ2_iso
  have hH21_f : fnorm H21 ≤ R.sqrt (R.ofNat d) * ((2 : R) * normA * tau) :=
    fnorm_le_sqrt_mul_op hH21_op
  -- Step 1: SpecDistFromNumRange lams H22 (delta - 2*normA*tau)
  have hspecH : SpecDistFromNumRange lams H22 (delta - (2 : R) * normA * tau) := by
    refine ⟨hdelta2_pos, fun j y => ?_⟩
    by_cases hy0 : vnormSq y = 0
    · have hyz : y = vzero := (vnormSq_eq_zero_iff y).mp hy0
      subst hyz; rw [hy0, R.mul_zero]; exact C.abs_nonneg _
    · have hypos : (0 : R) < vnormSq y := ⟨vnormSq_nonneg y, fun h => hy0 h.symm⟩
      obtain ⟨ha_le, hpyth, hdiff22⟩ := rayleigh_H22_prox hA hV_iso hcomplete hV_inv
        hQ2_iso hQ2_orth hprox y
      let u := mvmul Q2 y
      let a := mvmul (madj V) u
      let b := mvmul (madj Vperp) u
      let A22 := mmul (madj Vperp) (mmul A Vperp)
      have ha_sq_le : vnormSq a ≤ tau * tau * vnormSq y := by
        rw [← vnorm_sq a, ← vnorm_sq y]
        have h1 := R.le_trans (R.mul_le_mul_of_nonneg_left ha_le (vnorm_nonneg a))
          (R.mul_le_mul_of_nonneg_right ha_le (R.mul_nonneg hprox.1 (vnorm_nonneg y)))
        have hrhs : tau * vnorm y * (tau * vnorm y) = tau * tau * (vnorm y * vnorm y) := by
          rw [R.mul_assoc, ← R.mul_assoc (vnorm y) tau, R.mul_comm (vnorm y) tau,
              R.mul_assoc tau, ← R.mul_assoc tau tau]
        rw [hrhs] at h1; exact h1
      have hb_pos : (0 : R) < vnormSq b := by
        have htau_sq : tau * tau < 1 := by
          have h1 := R.mul_le_mul_of_nonneg_left htau_lt1.1 hprox.1
          rw [R.mul_one] at h1; exact R.lt_of_le_of_lt h1 htau_lt1
        have ha_lt : vnormSq a < vnormSq y := by
          have h1 := R.mul_lt_mul_of_pos_right htau_sq hypos
          rw [R.one_mul] at h1; exact R.lt_of_le_of_lt ha_sq_le h1
        have hb_eq : vnormSq b = vnormSq y - vnormSq a := by
          have h1 := congrArg (fun z => z - vnormSq a) hpyth
          rw [R.sub_eq_add_neg, R.add_comm (vnormSq a), R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
          exact h1
        rw [hb_eq]; exact R.sub_pos.mpr ha_lt
      -- Write (‖y‖^2/‖b‖^2)(b* A22 b - λ_j ‖b‖^2) = (y* H22 y - λ_j ‖y‖^2) - (y* H22 y - b* A22 b) + (‖a‖^2/‖b‖^2)(b* A22 b)
      have hofR_mul : ∀ x z : R, C.ofR x * C.ofR z = C.ofR (x * z) := fun x z => by
        apply C.ext
        · change x * z - 0 * 0 = x * z; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        · change x * 0 + 0 * z = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
      have hofR_sub : ∀ x z : R, C.ofR x - C.ofR z = C.ofR (x - z) := fun x z => by
        apply C.ext; rfl; change (0 : R) - 0 = 0; exact R.sub_self 0
      have hofR_abs : ∀ x : R, (0 : R) ≤ x → C.abs (C.ofR x) = x := fun x hx => by
        unfold C.abs C.normSq; change R.sqrt (x * x + 0 * 0) = x
        rw [R.zero_mul, R.add_zero]; exact R.sqrt_sq_self hx
      have hdecomp : C.ofR (vnormSq y / vnormSq b) * (vdot b (mvmul A22 b) - lams j * C.ofR (vnormSq b)) =
          (vdot y (mvmul H22 y) - lams j * C.ofR (vnormSq y)) +
          ((vdot b (mvmul A22 b) - vdot y (mvmul H22 y)) +
           C.ofR (vnormSq a / vnormSq b) * vdot b (mvmul A22 b)) := by
        have hcoeff : C.ofR (vnormSq y / vnormSq b) - C.ofR (vnormSq a / vnormSq b) = 1 := by
          rw [hofR_sub, R.div_def, R.div_def, ← R.sub_mul]
          have hb_eq : vnormSq y - vnormSq a = vnormSq b := by
            rw [← hpyth, R.sub_eq_add_neg, R.add_comm (vnormSq a), R.add_assoc, R.add_neg_cancel, R.add_zero]
          rw [hb_eq, R.mul_inv_cancel hb_pos.2.symm]; rfl
        have hlam_eq : C.ofR (vnormSq y / vnormSq b) * (lams j * C.ofR (vnormSq b)) =
            lams j * C.ofR (vnormSq y) := by
          rw [C.mul_comm (lams j), ← C.mul_assoc, hofR_mul, R.div_def, R.mul_assoc,
              R.inv_mul_cancel hb_pos.2.symm, R.mul_one, C.mul_comm]
        rw [C.mul_sub, hlam_eq]
        have h1 : C.ofR (vnormSq y / vnormSq b) * vdot b (mvmul A22 b) =
            vdot b (mvmul A22 b) + C.ofR (vnormSq a / vnormSq b) * vdot b (mvmul A22 b) := by
          have h := congrArg (fun z => z * vdot b (mvmul A22 b)) hcoeff
          rw [C.sub_mul, C.one_mul] at h
          have h2 := congrArg (fun z => z + C.ofR (vnormSq a / vnormSq b) * vdot b (mvmul A22 b)) h
          rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero] at h2; exact h2
        rw [h1]
        simp only [C.sub_eq_add_neg, C.add_assoc]
        have hc : ∀ x1 x2 x3 : C, x1 + (x2 + x3) = x2 + (x1 + x3) := fun x1 x2 x3 => by
          rw [← C.add_assoc, C.add_comm x1 x2, C.add_assoc]
        rw [hc (-(lams j * C.ofR (vnormSq y))) (vdot b (mvmul A22 b)),
            hc (-(lams j * C.ofR (vnormSq y))) (-(vdot y (mvmul H22 y))),
            hc (vdot b (mvmul A22 b)) (-(vdot y (mvmul H22 y))),
            ← C.add_assoc (vdot y (mvmul H22 y)) (-(vdot y (mvmul H22 y))),
            C.add_neg_cancel, C.zero_add,
            C.add_comm (-(lams j * C.ofR (vnormSq y))) (C.ofR (vnormSq a / vnormSq b) * vdot b (mvmul A22 b))]
      have hlhs_ge : delta * vnormSq y ≤
          C.abs (C.ofR (vnormSq y / vnormSq b) * (vdot b (mvmul A22 b) - lams j * C.ofR (vnormSq b))) := by
        rw [C.abs_mul, hofR_abs _ (R.div_nonneg hypos.1 hb_pos)]
        have h1 := R.mul_le_mul_of_nonneg_left (hspecA.2 j b) (R.div_nonneg hypos.1 hb_pos)
        have heq : (vnormSq y / vnormSq b) * (delta * vnormSq b) = delta * vnormSq y := by
          rw [R.div_def, R.mul_comm delta (vnormSq b), ← R.mul_assoc, R.mul_assoc (vnormSq y),
              R.inv_mul_cancel hb_pos.2.symm, R.mul_one, R.mul_comm]
        rw [heq] at h1; exact h1
      have htri : C.abs (C.ofR (vnormSq y / vnormSq b) * (vdot b (mvmul A22 b) - lams j * C.ofR (vnormSq b))) ≤
          C.abs (vdot y (mvmul H22 y) - lams j * C.ofR (vnormSq y)) +
          (C.abs (vdot b (mvmul A22 b) - vdot y (mvmul H22 y)) +
           C.abs (C.ofR (vnormSq a / vnormSq b) * vdot b (mvmul A22 b))) := by
        rw [hdecomp]
        exact R.le_trans (C.abs_add_le _ _) (R.add_le_add_left _ (C.abs_add_le _ _))
      have ht2 : C.abs (vdot b (mvmul A22 b) - vdot y (mvmul H22 y)) ≤ normA * tau * vnormSq y := by
        have hneg : vdot b (mvmul A22 b) - vdot y (mvmul H22 y) = -(vdot y (mvmul H22 y) - vdot b (mvmul A22 b)) := by
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg, C.add_comm]
        have habs_neg : ∀ z : C, C.abs (-z) = C.abs z := fun z => by
          unfold C.abs C.normSq; congr 1
          change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
          rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]
        rw [hneg, habs_neg]; exact hdiff22
      have ht3 : C.abs (C.ofR (vnormSq a / vnormSq b) * vdot b (mvmul A22 b)) ≤ normA * tau * vnormSq y := by
        rw [C.abs_mul, hofR_abs _ (R.div_nonneg (vnormSq_nonneg a) hb_pos)]
        have hA22_op : OpNormLe A22 normA := by
          have h := opNormLe_mmul (opNormLe_madj (opNormLe_isometry hVp_iso))
            (opNormLe_mmul hA (opNormLe_isometry hVp_iso))
          rw [R.one_mul, R.mul_one] at h; exact h
        have hbA22 : C.abs (vdot b (mvmul A22 b)) ≤ normA * vnormSq b := by
          rw [← vnorm_sq b]
          have hcs := vdot_cauchy_schwarz b (mvmul A22 b)
          have h2 := R.mul_le_mul_of_nonneg_left (hA22_op.2 b) (vnorm_nonneg b)
          rw [← R.mul_assoc, R.mul_comm (vnorm b) normA, R.mul_assoc] at h2
          exact R.le_trans hcs h2
        have h1 := R.mul_le_mul_of_nonneg_left hbA22 (R.div_nonneg (vnormSq_nonneg a) hb_pos)
        have hrhs : (vnormSq a / vnormSq b) * (normA * vnormSq b) = normA * vnormSq a := by
          rw [R.div_def, R.mul_comm normA (vnormSq b), ← R.mul_assoc, R.mul_assoc (vnormSq a),
              R.inv_mul_cancel hb_pos.2.symm, R.mul_one, R.mul_comm]
        rw [hrhs] at h1
        have h2 : normA * vnormSq a ≤ normA * (tau * tau * vnormSq y) :=
          R.mul_le_mul_of_nonneg_left ha_sq_le hA.1
        have h3 : normA * (tau * tau * vnormSq y) ≤ normA * tau * vnormSq y := by
          rw [R.mul_assoc normA tau (vnormSq y)]
          apply R.mul_le_mul_of_nonneg_left _ hA.1
          apply R.mul_le_mul_of_nonneg_right _ hypos.1
          have h' := R.mul_le_mul_of_nonneg_left htau_lt1.1 hprox.1
          rw [R.mul_one] at h'; exact h'
        exact R.le_trans h1 (R.le_trans h2 h3)
      have hcomb := R.le_trans hlhs_ge (R.le_trans htri (R.add_le_add_left _ (R.add_le_add ht2 ht3)))
      have h2eq : normA * tau * vnormSq y + normA * tau * vnormSq y = (2 : R) * normA * tau * vnormSq y := by
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
          change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
        rw [R.mul_assoc 2, h2, R.add_mul (1 : R) (1 : R) (normA * tau), R.one_mul, R.add_mul]
      rw [h2eq] at hcomb
      have hsub := R.add_le_add_right (-((2 : R) * normA * tau * vnormSq y)) hcomb
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero, ← R.sub_eq_add_neg, ← R.sub_mul] at hsub
      exact hsub
  -- Step 2: Sylvester lower bound for (H11, H22) via perturbation from (A11, H22)
  have hsep_sylv : ∀ X : Mat r d, sep * fnorm X ≤ fnorm (sylvester H22 H11 X) := by
    intro X
    have hA11_sylv := sylvester_lower_bound_diag hdiag hPinv_r hMp hMpinv hspecH X
    have hdiv := R.mul_le_mul_of_nonneg_right hA11_sylv (R.inv_pos (R.mul_pos hMp_pos hMpinv_pos)).1
    rw [R.mul_comm (Mp * Mpinv), R.mul_assoc (fnorm (sylvester H22 A11 X)),
        R.mul_inv_cancel (R.mul_pos hMp_pos hMpinv_pos).2.symm, R.mul_one,
        R.mul_comm (delta - (2 : R) * normA * tau) (fnorm X), R.mul_assoc,
        R.mul_comm (fnorm X) ((delta - (2 : R) * normA * tau) * (Mp * Mpinv)⁻¹)] at hdiv
    -- sylvester H22 A11 X = sylvester H22 H11 X + X (H11 - A11)
    have hpert : sylvester H22 A11 X = madd (sylvester H22 H11 X) (mmul X (msub H11 A11)) := by
      unfold sylvester; rw [mmul_sub]
      funext i j; unfold madd msub
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc,
          ← C.add_assoc (-(mmul X H11 i j)), C.neg_add_cancel, C.zero_add]
    have htri : fnorm (sylvester H22 A11 X) ≤
        fnorm (sylvester H22 H11 X) + fnorm X * ((2 : R) * normA * tau) := by
      rw [hpert]
      exact R.le_trans (fnorm_add_le _ _) (R.add_le_add_left _ (fnorm_mmul_le_right X hH11_op))
    have hcomb := R.le_trans hdiv htri
    have hsub := R.add_le_add_right (-(fnorm X * ((2 : R) * normA * tau))) hcomb
    rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.mul_comm (fnorm X) ((2 : R) * normA * tau),
        ← R.sub_eq_add_neg, ← R.sub_mul] at hsub
    exact hsub
  -- Step 3: Riccati + Bauer-Fike!
  have hsmall_ric : (4 : R) * normA * fnorm H21 < sep * sep := by
    have h1 : (4 : R) * normA * fnorm H21 ≤ (4 : R) * normA * (R.sqrt (R.ofNat d) * ((2 : R) * normA * tau)) :=
      R.mul_le_mul_of_nonneg_left hH21_f (R.mul_nonneg (R.ofRat_lt_ofRat.mpr (by decide : (0 : Rat) < 4)).1 hA.1)
    have h8eq : (4 : R) * normA * (R.sqrt (R.ofNat d) * ((2 : R) * normA * tau)) =
        (8 : R) * R.sqrt (R.ofNat d) * normA * normA * tau := by
      have h42 : (4 : R) * (2 : R) = (8 : R) := by
        change R.ofRat 4 * R.ofRat 2 = R.ofRat 8; rw [← R.ofRat_mul]; congr 1
        change ((4 : Int) : Rat) * ((2 : Int) : Rat) = ((8 : Int) : Rat); rw [← Rat.intCast_mul]; rfl
      rw [← h42]; simp only [R.mul_assoc]
      have hc : ∀ a b c : R, a * (b * c) = b * (a * c) := fun a b c => by
        rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
      rw [hc normA (R.sqrt (R.ofNat d)), hc normA 2, hc (R.sqrt (R.ofNat d)) 2]
    rw [h8eq] at h1
    exact R.lt_of_le_of_lt h1 hsmall
  obtain ⟨X, hX_ric, hX_norm⟩ := riccati_exists H11 H12 H21 H22 hsep_pos hsep_sylv hH12_op hsmall_ric
  have herr_op : OpNormLe (msub (madd H11 (mmul H12 X)) A11)
      ((2 : R) * normA * tau + (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / sep) := by
    have hdecomp : msub (madd H11 (mmul H12 X)) A11 = madd (msub H11 A11) (mmul H12 X) := by
      funext i j; unfold madd msub
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, C.add_comm (mmul H12 X i j), ← C.add_assoc]
    rw [hdecomp]
    have hH12X_op : OpNormLe (mmul H12 X)
        ((4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / sep) := by
      have h1 := opNormLe_mmul hH12_op (opNormLe_of_fnorm X)
      have hbd : normA * fnorm X ≤ (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / sep := by
        have ha := R.mul_le_mul_of_nonneg_left hX_norm hA.1
        have hb := R.mul_le_mul_of_nonneg_left
          (R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hH21_f R.two_pos.1)
            (R.inv_pos hsep_pos).1) hA.1
        have hcomb := R.le_trans ha hb
        have heq : normA * (2 * (R.sqrt (R.ofNat d) * (2 * normA * tau)) * sep⁻¹) =
            (4 : R) * R.sqrt (R.ofNat d) * normA * normA * tau / sep := by
          have h42 : (2 : R) * (2 : R) = (4 : R) := by
            change R.ofRat 2 * R.ofRat 2 = R.ofRat 4; rw [← R.ofRat_mul]; congr 1
            change ((2 : Int) : Rat) * ((2 : Int) : Rat) = ((4 : Int) : Rat); rw [← Rat.intCast_mul]; rfl
          rw [← h42, R.div_def]; simp only [R.mul_assoc]
          have hc : ∀ a b c : R, a * (b * c) = b * (a * c) := fun a b c => by
            rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
          rw [hc normA 2, hc normA (R.sqrt (R.ofNat d)), hc normA 2, hc (R.sqrt (R.ofNat d)) 2]
        rw [heq] at hcomb; exact hcomb
      refine ⟨R.le_trans h1.1 hbd, fun v => R.le_trans (h1.2 v) (R.mul_le_mul_of_nonneg_right hbd (vnorm_nonneg v))⟩
    exact opNormLe_add hH11_op hH12X_op
  refine ⟨X, herr_op, fun mu v hv heig => ?_⟩
  refine ⟨?_, bauer_fike hdiag hPinv_l hPinv_r hMp hMpinv herr_op hv heig⟩
  obtain ⟨hne, heq⟩ := eigenpair_lift H11 H12 H21 H22 X hX_ric hv heig
  exact ⟨blockVec v (mvmul X v), hne, heq⟩

/-! ### Part 6.6: Theorem C (Sharpness / Necessity Counterexample) -/

/-- Explicit 3×3 diagonalizable matrix `A(α)` with eigenvalues `{0, 1, -1}`
    (so `dist(λ₁, Λ(A₂₂)) = 1`), where `λ₁ = 0 ∈ W(A₂₂) = [-1, 1]`. -/
def counterexA (alpha : R) : Mat 3 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => C.ofR alpha
    | 0, 2 => C.ofR alpha
    | 1, 1 => 1
    | 2, 2 => -(1 : C)
    | _, _ => 0

noncomputable def counterexQ (c s : R) : Mat 3 2 :=
  let invR2 : R := (R.sqrt 2)⁻¹
  fun i j =>
    match i.val, j.val with
    | 0, 0 => C.ofR c
    | 1, 0 => C.ofR (s * invR2)
    | 2, 0 => C.ofR (-(s * invR2))
    | 1, 1 => C.ofR invR2
    | 2, 1 => C.ofR invR2
    | _, _ => 0

theorem problem3_4_sharpness_counterexample (alpha c s : R)
    (halpha : (0 : R) < alpha) (hc : (0 : R) ≤ c) (hs : (0 : R) < s)
    (hunit : c * c + s * s = 1) :
    let A := counterexA alpha
    let Q := counterexQ c s
    let H := mmul (madj Q) (mmul A Q)
    mmul (madj Q) Q = mid ∧
    H 0 0 = 0 ∧
    H 1 1 = 0 ∧
    H 1 0 = C.ofR s ∧
    H 0 1 = C.ofR (R.sqrt 2 * alpha * c + s) ∧
    (∀ (mu : C) (v : Vec 2), v ≠ vzero → mvmul H v = vsmul mu v →
      C.normSq mu = s * (R.sqrt 2 * alpha * c + s)) := by
  intro A Q H
  have h2pos : (0 : R) < 2 := R.two_pos
  have hr2_pos : (0 : R) < R.sqrt 2 := by
    refine ⟨R.sqrt_nonneg 2, fun h0 => ?_⟩
    have hsq := R.sqrt_sq h2pos.1
    rw [← h0, R.zero_mul] at hsq
    exact h2pos.2 hsq
  have hr2_sq : R.sqrt 2 * R.sqrt 2 = 2 := R.sqrt_sq h2pos.1
  let invR2 : R := (R.sqrt 2)⁻¹
  have hinv_sq : invR2 * invR2 = (2 : R)⁻¹ := by
    have hmul : (invR2 * invR2) * 2 = 1 := by
      dsimp only [invR2]
      have h1 : (R.sqrt 2)⁻¹ * (R.sqrt 2)⁻¹ * (R.sqrt 2 * R.sqrt 2) = 1 := by
        rw [R.mul_assoc, ← R.mul_assoc (R.sqrt 2)⁻¹ (R.sqrt 2),
            R.inv_mul_cancel hr2_pos.2.symm, R.one_mul, R.inv_mul_cancel hr2_pos.2.symm]
      rw [hr2_sq] at h1; exact h1
    have h2 := congrArg (fun z => z * (2 : R)⁻¹) hmul
    rw [R.mul_assoc, R.mul_inv_cancel R.two_ne_zero, R.mul_one, R.one_mul] at h2
    exact h2
  have hinv_add : invR2 * invR2 + invR2 * invR2 = 1 := by
    rw [hinv_sq, ← R.one_mul (2 : R)⁻¹, ← R.div_def, R.add_halves]
  have h2inv : invR2 + invR2 = R.sqrt 2 := by
    have h2eq : (2 : R) = 1 + 1 := by
      change R.ofRat 2 = R.ofRat 1 + R.ofRat 1; rw [← R.ofRat_add]; congr 1
      change ((2 : Int) : Rat) = ((1 : Int) : Rat) + ((1 : Int) : Rat); rw [← Rat.intCast_add]; rfl
    have h1 : (invR2 + invR2) * R.sqrt 2 = 2 := by
      rw [R.add_mul]; dsimp only [invR2]
      rw [R.inv_mul_cancel hr2_pos.2.symm, ← h2eq]
    have h2 := congrArg (fun z => z * invR2) h1
    rw [R.mul_assoc, R.mul_inv_cancel hr2_pos.2.symm, R.mul_one] at h2
    have hrhs : (2 : R) * invR2 = R.sqrt 2 := by
      have h' : (R.sqrt 2 * R.sqrt 2) * (R.sqrt 2)⁻¹ = R.sqrt 2 := by
        rw [R.mul_assoc, R.mul_inv_cancel hr2_pos.2.symm, R.mul_one]
      rw [hr2_sq] at h'; exact h'
    rw [hrhs] at h2; exact h2
  have hofR_mul : ∀ x y : R, C.ofR x * C.ofR y = C.ofR (x * y) := fun x y => by
    apply C.ext
    · change x * y - 0 * 0 = x * y; rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    · change x * 0 + 0 * y = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
  have hofR_add : ∀ x y : R, C.ofR x + C.ofR y = C.ofR (x + y) := fun x y =>
    C.ext rfl (R.add_zero 0)
  have hofR_conj : ∀ x : R, C.conj (C.ofR x) = C.ofR x := fun x => C.ext rfl R.neg_zero
  -- Expand 3-element sums cleanly
  have hsum3 : ∀ f : Fin 3 → C, finSumC 3 f = f 0 + f 1 + f 2 := by
    intro f; change ((0 + f 0) + f 1) + f 2 = f 0 + f 1 + f 2; rw [C.zero_add]
  -- 1. Verify Q* Q = I_2
  have hQtQ : mmul (madj Q) Q = mid := by
    funext i j; unfold mmul madj mid
    rw [hsum3]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change C.conj (C.ofR c) * C.ofR c + C.conj (C.ofR (s * invR2)) * C.ofR (s * invR2) +
        C.conj (C.ofR (-(s * invR2))) * C.ofR (-(s * invR2)) = C.ofR 1
      rw [hofR_conj, hofR_conj, hofR_conj, hofR_mul, hofR_mul, hofR_mul, hofR_add, hofR_add]
      congr 1
      rw [R.neg_mul, R.mul_neg, R.neg_neg, R.add_assoc]
      have hs2 : s * invR2 * (s * invR2) + s * invR2 * (s * invR2) = s * s := by
        have heq : s * invR2 * (s * invR2) = (s * s) * (invR2 * invR2) := by
          rw [R.mul_assoc, ← R.mul_assoc invR2 s, R.mul_comm invR2 s, R.mul_assoc s, ← R.mul_assoc s s]
        rw [heq, ← R.mul_add, hinv_add, R.mul_one]
      rw [hs2, hunit]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change C.conj (C.ofR c) * 0 + C.conj (C.ofR (s * invR2)) * C.ofR invR2 +
        C.conj (C.ofR (-(s * invR2))) * C.ofR invR2 = 0
      rw [C.mul_zero, C.zero_add, hofR_conj, hofR_conj, hofR_mul, hofR_mul, hofR_add,
          R.neg_mul, R.add_neg_cancel]; rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change C.conj 0 * C.ofR c + C.conj (C.ofR invR2) * C.ofR (s * invR2) +
        C.conj (C.ofR invR2) * C.ofR (-(s * invR2)) = 0
      rw [C.conj_zero, C.zero_mul, C.zero_add, hofR_conj, hofR_mul, hofR_mul, hofR_add,
          R.mul_neg, R.add_neg_cancel]; rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change C.conj 0 * 0 + C.conj (C.ofR invR2) * C.ofR invR2 +
        C.conj (C.ofR invR2) * C.ofR invR2 = C.ofR 1
      rw [C.conj_zero, C.zero_mul, C.zero_add, hofR_conj, hofR_mul, hofR_add, hinv_add]
  -- 2. Compute A * Q explicitly
  have hAQ00 : mmul A Q 0 0 = 0 := by
    unfold mmul; rw [hsum3]
    change 0 * C.ofR c + C.ofR alpha * C.ofR (s * invR2) + C.ofR alpha * C.ofR (-(s * invR2)) = 0
    rw [C.zero_mul, C.zero_add, hofR_mul, hofR_mul, hofR_add, R.mul_neg, R.add_neg_cancel]; rfl
  have hAQ10 : mmul A Q 1 0 = C.ofR (s * invR2) := by
    unfold mmul; rw [hsum3]
    change 0 * C.ofR c + 1 * C.ofR (s * invR2) + 0 * C.ofR (-(s * invR2)) = C.ofR (s * invR2)
    rw [C.zero_mul, C.zero_mul, C.zero_add, C.add_zero, C.one_mul]
  have hAQ20 : mmul A Q 2 0 = C.ofR (s * invR2) := by
    unfold mmul; rw [hsum3]
    change 0 * C.ofR c + 0 * C.ofR (s * invR2) + -(1 : C) * C.ofR (-(s * invR2)) = C.ofR (s * invR2)
    rw [C.zero_mul, C.zero_mul, C.zero_add, C.zero_add, C.neg_mul, C.one_mul]
    exact C.ext (R.neg_neg _) R.neg_zero
  have hAQ01 : mmul A Q 0 1 = C.ofR (R.sqrt 2 * alpha) := by
    unfold mmul; rw [hsum3]
    change 0 * 0 + C.ofR alpha * C.ofR invR2 + C.ofR alpha * C.ofR invR2 = C.ofR (R.sqrt 2 * alpha)
    rw [C.zero_mul, C.zero_add, hofR_mul, hofR_add, ← R.mul_add, h2inv, R.mul_comm]
  have hAQ11 : mmul A Q 1 1 = C.ofR invR2 := by
    unfold mmul; rw [hsum3]
    change 0 * 0 + 1 * C.ofR invR2 + 0 * C.ofR invR2 = C.ofR invR2
    rw [C.zero_mul, C.zero_mul, C.zero_add, C.add_zero, C.one_mul]
  have hAQ21 : mmul A Q 2 1 = C.ofR (-invR2) := by
    unfold mmul; rw [hsum3]
    change 0 * 0 + 0 * C.ofR invR2 + -(1 : C) * C.ofR invR2 = C.ofR (-invR2)
    rw [C.zero_mul, C.zero_mul, C.zero_add, C.zero_add, C.neg_mul, C.one_mul]
    exact C.ext rfl R.neg_zero
  -- 3. Compute the 4 entries of H = Q* (A Q)
  have hH00 : H 0 0 = 0 := by
    change finSumC 3 (fun t => madj Q 0 t * mmul A Q t 0) = 0
    rw [hsum3, hAQ00, hAQ10, hAQ20]
    change C.conj (C.ofR c) * 0 + C.conj (C.ofR (s * invR2)) * C.ofR (s * invR2) +
      C.conj (C.ofR (-(s * invR2))) * C.ofR (s * invR2) = 0
    rw [C.mul_zero, C.zero_add, hofR_conj, hofR_conj, hofR_mul, hofR_mul, hofR_add,
        R.neg_mul, R.add_neg_cancel]; rfl
  have hH11 : H 1 1 = 0 := by
    change finSumC 3 (fun t => madj Q 1 t * mmul A Q t 1) = 0
    rw [hsum3, hAQ01, hAQ11, hAQ21]
    change C.conj 0 * C.ofR (R.sqrt 2 * alpha) + C.conj (C.ofR invR2) * C.ofR invR2 +
      C.conj (C.ofR invR2) * C.ofR (-invR2) = 0
    rw [C.conj_zero, C.zero_mul, C.zero_add, hofR_conj, hofR_mul, hofR_mul, hofR_add,
        R.mul_neg, R.add_neg_cancel]; rfl
  have hH10 : H 1 0 = C.ofR s := by
    change finSumC 3 (fun t => madj Q 1 t * mmul A Q t 0) = C.ofR s
    rw [hsum3, hAQ00, hAQ10, hAQ20]
    change C.conj 0 * 0 + C.conj (C.ofR invR2) * C.ofR (s * invR2) +
      C.conj (C.ofR invR2) * C.ofR (s * invR2) = C.ofR s
    rw [C.conj_zero, C.zero_mul, C.zero_add, hofR_conj, hofR_mul, hofR_add]
    congr 1
    have heq : invR2 * (s * invR2) = s * (invR2 * invR2) := by
      rw [← R.mul_assoc, R.mul_comm invR2 s, R.mul_assoc]
    rw [heq, ← R.mul_add, hinv_add, R.mul_one]
  have hH01 : H 0 1 = C.ofR (R.sqrt 2 * alpha * c + s) := by
    change finSumC 3 (fun t => madj Q 0 t * mmul A Q t 1) = C.ofR (R.sqrt 2 * alpha * c + s)
    rw [hsum3, hAQ01, hAQ11, hAQ21]
    change C.conj (C.ofR c) * C.ofR (R.sqrt 2 * alpha) +
      C.conj (C.ofR (s * invR2)) * C.ofR invR2 +
      C.conj (C.ofR (-(s * invR2))) * C.ofR (-invR2) = C.ofR (R.sqrt 2 * alpha * c + s)
    rw [hofR_conj, hofR_conj, hofR_conj, hofR_mul, hofR_mul, hofR_mul, hofR_add, hofR_add]
    congr 1
    rw [R.neg_mul, R.mul_neg, R.neg_neg, R.add_assoc, R.mul_comm c (R.sqrt 2 * alpha)]
    congr 1
    rw [R.mul_assoc s invR2 invR2, ← R.mul_add, hinv_add, R.mul_one]
  refine ⟨hQtQ, hH00, hH11, hH10, hH01, ?_⟩
  -- 4. Prove every eigenvalue mu of H satisfies |mu|^2 = s * (sqrt 2 * alpha * c + s)
  intro mu v hv heig
  have hsum2 : ∀ f : Fin 2 → C, finSumC 2 f = f 0 + f 1 := by
    intro f; change (0 + f 0) + f 1 = f 0 + f 1; rw [C.zero_add]
  have hr0 := congrFun heig 0
  have hr1 := congrFun heig 1
  unfold mvmul vsmul at hr0 hr1
  rw [hsum2, hH00, hH01, C.zero_mul, C.zero_add] at hr0
  rw [hsum2, hH10, hH11, C.zero_mul, C.add_zero] at hr1
  -- hr0 : C.ofR (sqrt 2 * alpha * c + s) * v 1 = mu * v 0
  -- hr1 : C.ofR s * v 0 = mu * v 1
  -- Hence mu * (mu * v 0) = C.ofR (s * (sqrt 2 * alpha * c + s)) * v 0, and similarly for v 1!
  have hmu2_0 : (mu * mu) * v 0 = C.ofR (s * (R.sqrt 2 * alpha * c + s)) * v 0 := by
    rw [C.mul_assoc, ← hr0, C.mul_comm mu (C.ofR (R.sqrt 2 * alpha * c + s) * v 1),
        C.mul_assoc, C.mul_comm (v 1) mu, ← hr1, ← C.mul_assoc,
        hofR_mul, R.mul_comm (R.sqrt 2 * alpha * c + s) s]
  have hmu2_1 : (mu * mu) * v 1 = C.ofR (s * (R.sqrt 2 * alpha * c + s)) * v 1 := by
    rw [C.mul_assoc, ← hr1, C.mul_comm mu (C.ofR s * v 0),
        C.mul_assoc, C.mul_comm (v 0) mu, ← hr0, ← C.mul_assoc, hofR_mul]
  have hmu2 : mu * mu = C.ofR (s * (R.sqrt 2 * alpha * c + s)) := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1; apply hv; funext i
        match i with
        | ⟨0, _⟩ => exact hv0
        | ⟨1, _⟩ => exact h1
      have h := congrArg (fun z => z * (v 1)⁻¹) hmu2_1
      simp only [C.mul_assoc, C.mul_inv_cancel hv1, C.mul_one] at h; exact h
    · have h := congrArg (fun z => z * (v 0)⁻¹) hmu2_0
      simp only [C.mul_assoc, C.mul_inv_cancel hv0, C.mul_one] at h; exact h
  have hpos_prod : (0 : R) ≤ s * (R.sqrt 2 * alpha * c + s) := by
    have h1 : (0 : R) ≤ R.sqrt 2 * alpha * c := R.mul_nonneg (R.mul_nonneg hr2_pos.1 halpha.1) hc
    have h2 : (0 : R) ≤ R.sqrt 2 * alpha * c + s := by
      have h := R.add_le_add h1 hs.1; rw [R.add_zero] at h; exact h
    exact R.mul_nonneg hs.1 h2
  have habs_sq : C.abs (mu * mu) = s * (R.sqrt 2 * alpha * c + s) := by
    rw [hmu2]; unfold C.abs C.normSq
    change R.sqrt ((s * (R.sqrt 2 * alpha * c + s)) * (s * (R.sqrt 2 * alpha * c + s)) + 0 * 0) = _
    rw [R.zero_mul, R.add_zero]; exact R.sqrt_sq_self hpos_prod
  rw [C.abs_mul, C.abs_sq] at habs_sq
  exact habs_sq

end SimonsRitz

#print axioms SimonsRitz.problem3_4_numRange_separation
#print axioms SimonsRitz.problem3_4_scalar_ritz
#print axioms SimonsRitz.problem3_4_spectral_separation
#print axioms SimonsRitz.problem3_4_sharpness_counterexample


