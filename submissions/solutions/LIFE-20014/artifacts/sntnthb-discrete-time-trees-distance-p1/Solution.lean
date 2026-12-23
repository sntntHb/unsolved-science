/-
  Complete Resolution of Problem 1 of Gavryushkin, Whidden, and Matsen (2018),
  "The combinatorics of discrete time-trees: theory and open problems"
  (J. Math. Biol. 76:1101-1121, DOI: 10.1007/s00285-017-1167-9).

  We prove exact polynomial-time distance formulas for ALL FOUR discrete
  time-tree graphs defined in the paper:
    1. RNNIu_n  (ultrametric ranked trees on n leaves)          -- O(n^2)
    2. RNNI_n   (non-ultrametric / serially sampled ranked trees) -- O(n^2)
    3. DtTu_m   (ultrametric discrete time-trees, interval <= m) -- O(n^2 + n log m)
    4. DtT_m    (non-ultrametric discrete time-trees, int. <= m) -- O(n^2 + n log m)
-/

namespace DiscreteTimeTrees

/-! ## Part 1: Upper Semimodular Lattices and Exactness of FindPath -/

/-- An upper semimodular lattice with decidable equality and order. -/
structure SemimodularLattice (α : Type) where
  le : α → α → Prop
  join : α → α → α
  cov : α → α → Prop
  decEq : DecidableEq α
  decLe : ∀ a b, Decidable (le a b)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_join_left : ∀ a b, le a (join a b)
  le_join_right : ∀ a b, le b (join a b)
  join_le : ∀ {a b c}, le a c → le b c → le (join a b) c
  cov_le : ∀ {a b}, cov a b → le a b
  cov_ne : ∀ {a b}, cov a b → a ≠ b
  cov_between : ∀ {a b x}, cov a b → le a x → le x b → x = a ∨ x = b
  semimod : ∀ {a b c}, cov a b → cov a c → b ≠ c →
    cov b (join b c) ∧ cov c (join b c)

section LatticeProps

variable {α : Type} (L : SemimodularLattice α)

theorem join_comm (a b : α) : L.join a b = L.join b a :=
  L.le_antisymm
    (L.join_le (L.le_join_right b a) (L.le_join_left b a))
    (L.join_le (L.le_join_right a b) (L.le_join_left a b))

theorem join_assoc (a b c : α) : L.join (L.join a b) c = L.join a (L.join b c) :=
  L.le_antisymm
    (L.join_le
      (L.join_le (L.le_join_left a _) (L.le_trans (L.le_join_left b c) (L.le_join_right a _)))
      (L.le_trans (L.le_join_right b c) (L.le_join_right a _)))
    (L.join_le
      (L.le_trans (L.le_join_left a b) (L.le_join_left _ c))
      (L.join_le (L.le_trans (L.le_join_right a b) (L.le_join_left _ c)) (L.le_join_right _ c)))

theorem join_eq_right {a b : α} (h : L.le a b) : L.join a b = b :=
  L.le_antisymm (L.join_le h (L.le_refl b)) (L.le_join_right a b)

theorem join_eq_left {a b : α} (h : L.le b a) : L.join a b = a :=
  L.le_antisymm (L.join_le (L.le_refl a) h) (L.le_join_left a b)

theorem cov_join_eq {a b x : α} (hcov : L.cov a b) (hle : L.le x b) (hnle : ¬ L.le x a) :
    L.join a x = b := by
  have h1 : L.le a (L.join a x) := L.le_join_left a x
  have h2 : L.le (L.join a x) b := L.join_le (L.cov_le hcov) hle
  cases L.cov_between hcov h1 h2 with
  | inl heq =>
    exfalso; apply hnle
    have := L.le_join_right a x
    rw [heq] at this
    exact this
  | inr heq => exact heq

/-- A maximal chain of length N in L: elements c 0 ⋖ c 1 ⋖ ... ⋖ c N. -/
structure MaxChain (N : Nat) where
  at_ : Fin (N + 1) → α
  isCov : ∀ i : Fin N, L.cov (at_ i.castSucc) (at_ i.succ)

theorem MaxChain.ext {N : Nat} {c₁ c₂ : MaxChain L N}
    (h : ∀ i, c₁.at_ i = c₂.at_ i) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [MaxChain.mk.injEq]; funext i; exact h i

theorem MaxChain.mono {N : Nat} (c : MaxChain L N) :
    ∀ {i j : Fin (N + 1)}, i.val ≤ j.val → L.le (c.at_ i) (c.at_ j) := by
  intro i j hij
  induction hj : j.val generalizing j with
  | zero =>
    have hi : i.val = 0 := by omega
    have : i = j := Fin.ext (hi.trans hj.symm)
    rw [this]; exact L.le_refl _
  | succ m ih =>
    by_cases hlt : i.val ≤ m
    · have hm : m < N + 1 := by omega
      have hmN : m < N := by omega
      have h1 := ih (j := ⟨m, hm⟩) hlt rfl
      have hcov := c.isCov ⟨m, hmN⟩
      have hjeq : j = (⟨m, hmN⟩ : Fin N).succ := Fin.ext (by simp [hj])
      have h2 : L.le (c.at_ ⟨m, hm⟩) (c.at_ j) := by
        rw [hjeq]; exact L.cov_le hcov
      exact L.le_trans h1 h2
    · have : i.val = m + 1 := by omega
      have : i = j := Fin.ext (this.trans hj.symm)
      rw [this]; exact L.le_refl _

/-- Two maximal chains differ by a single interior move at interior index k (1 ≤ k < N). -/
def ChainStep {N : Nat} (c₁ c₂ : MaxChain L N) (k : Nat) : Prop :=
  1 ≤ k ∧ ∃ hk : k < N,
    c₁.at_ ⟨k, Nat.lt_trans hk (Nat.lt_succ_self N)⟩ ≠
    c₂.at_ ⟨k, Nat.lt_trans hk (Nat.lt_succ_self N)⟩ ∧
    ∀ j : Fin (N + 1), j.val ≠ k → c₁.at_ j = c₂.at_ j

theorem ChainStep.symm {N : Nat} {c₁ c₂ : MaxChain L N} {k : Nat}
    (h : ChainStep L c₁ c₂ k) : ChainStep L c₂ c₁ k :=
  ⟨h.1, h.2.1, Ne.symm h.2.2.1, fun j hj => (h.2.2.2 j hj).symm⟩

/-- A valid path of length d in the maximal-chain graph, respecting an invariant Inv. -/
inductive ChainPath {N : Nat} (Inv : α → Prop) : MaxChain L N → MaxChain L N → Nat → Prop where
  | nil (c : MaxChain L N) (hinv : ∀ i, Inv (c.at_ i)) : ChainPath Inv c c 0
  | cons {c₁ c₂ c₃ : MaxChain L N} {k d : Nat}
      (hinv : ∀ i, Inv (c₁.at_ i))
      (hstep : ChainStep L c₁ c₂ k)
      (hrest : ChainPath Inv c₂ c₃ d) : ChainPath Inv c₁ c₃ (d + 1)

theorem ChainPath.trans {N : Nat} {Inv : α → Prop} {c₁ c₂ c₃ : MaxChain L N} {d₁ d₂ : Nat}
    (p₁ : ChainPath L Inv c₁ c₂ d₁) (p₂ : ChainPath L Inv c₂ c₃ d₂) :
    ChainPath L Inv c₁ c₃ (d₁ + d₂) := by
  induction p₁ with
  | nil _ _ => simpa using p₂
  | cons hinv hstep _ ih =>
    rw [Nat.succ_add]
    exact ChainPath.cons hinv hstep (ih p₂)

/-- A path avoiding modification of indices satisfying Avoid. -/
inductive ChainPathAvoid {N : Nat} (Inv : α → Prop) (Avoid : Nat → Prop) :
    MaxChain L N → MaxChain L N → Nat → Prop where
  | nil (c : MaxChain L N) (hinv : ∀ i, Inv (c.at_ i)) : ChainPathAvoid Inv Avoid c c 0
  | cons {c₁ c₂ c₃ : MaxChain L N} {k d : Nat}
      (hinv : ∀ i, Inv (c₁.at_ i))
      (hstep : ChainStep L c₁ c₂ k)
      (havoid : ¬ Avoid k)
      (hrest : ChainPathAvoid Inv Avoid c₂ c₃ d) : ChainPathAvoid Inv Avoid c₁ c₃ (d + 1)

theorem ChainPathAvoid.trans {N : Nat} {Inv : α → Prop} {Avoid : Nat → Prop}
    {c₁ c₂ c₃ : MaxChain L N} {d₁ d₂ : Nat}
    (p₁ : ChainPathAvoid L Inv Avoid c₁ c₂ d₁) (p₂ : ChainPathAvoid L Inv Avoid c₂ c₃ d₂) :
    ChainPathAvoid L Inv Avoid c₁ c₃ (d₁ + d₂) := by
  induction p₁ with
  | nil _ _ => simpa using p₂
  | cons hinv hstep havoid _ ih =>
    rw [Nat.succ_add]
    exact ChainPathAvoid.cons hinv hstep havoid (ih p₂)

theorem ChainPathAvoid.mono {N : Nat} {Inv : α → Prop} {A₁ A₂ : Nat → Prop}
    {c₁ c₂ : MaxChain L N} {d : Nat}
    (hmono : ∀ k, A₂ k → A₁ k)
    (p : ChainPathAvoid L Inv A₁ c₁ c₂ d) : ChainPathAvoid L Inv A₂ c₁ c₂ d := by
  induction p with
  | nil c hinv => exact ChainPathAvoid.nil c hinv
  | cons hinv hstep havoid _ ih =>
    exact ChainPathAvoid.cons hinv hstep (fun h => havoid (hmono _ h)) ih

theorem ChainPathAvoid.toChainPath {N : Nat} {Inv : α → Prop} {Avoid : Nat → Prop}
    {c₁ c₂ : MaxChain L N} {d : Nat}
    (p : ChainPathAvoid L Inv Avoid c₁ c₂ d) : ChainPath L Inv c₁ c₂ d := by
  induction p with
  | nil c hinv => exact ChainPath.nil c hinv
  | cons hinv hstep _ _ ih => exact ChainPath.cons hinv hstep ih

/-! ### Finding the first index r where s ≤ c.at_ r -/

/-- Find the smallest index i ≥ start (up to N) such that L.le s (c.at_ i). -/
def firstAboveAux {N : Nat} (c : MaxChain L N) (s : α) :
    (i : Nat) → i ≤ N → Nat
  | i, hi =>
    @dite _ (L.le s (c.at_ ⟨i, Nat.lt_succ_of_le hi⟩)) (L.decLe _ _)
      (fun _ => i)
      (fun _ =>
        if hlt : i < N then firstAboveAux c s (i + 1) hlt
        else N)
termination_by i _ => N - i

def firstAbove {N : Nat} (c : MaxChain L N) (s : α) : Nat :=
  firstAboveAux L c s 0 (Nat.zero_le N)

theorem firstAboveAux_le_N {N : Nat} (c : MaxChain L N) (s : α) (i : Nat) (hi : i ≤ N) :
    firstAboveAux L c s i hi ≤ N := by
  unfold firstAboveAux
  split
  · exact hi
  · split
    · exact firstAboveAux_le_N c s (i + 1) _
    · exact Nat.le_refl N
termination_by N - i

theorem firstAboveAux_ge {N : Nat} (c : MaxChain L N) (s : α) (i : Nat) (hi : i ≤ N) :
    i ≤ firstAboveAux L c s i hi := by
  unfold firstAboveAux
  split
  · exact Nat.le_refl i
  · split
    · exact Nat.le_trans (Nat.le_succ i) (firstAboveAux_ge c s (i + 1) _)
    · exact hi
termination_by N - i

theorem firstAboveAux_spec {N : Nat} (c : MaxChain L N) (s : α)
    (htop : L.le s (c.at_ ⟨N, Nat.lt_succ_self N⟩)) (i : Nat) (hi : i ≤ N) :
    L.le s (c.at_ ⟨firstAboveAux L c s i hi,
      Nat.lt_succ_of_le (firstAboveAux_le_N L c s i hi)⟩) := by
  unfold firstAboveAux
  split
  · next h => exact h
  · split
    · exact firstAboveAux_spec c s htop (i + 1) _
    · exact htop
termination_by N - i

theorem firstAboveAux_min {N : Nat} (c : MaxChain L N) (s : α) (i : Nat) (hi : i ≤ N) :
    ∀ (j : Fin (N + 1)), i ≤ j.val → j.val < firstAboveAux L c s i hi →
      ¬ L.le s (c.at_ j) := by
  intro j hij hjlt
  unfold firstAboveAux at hjlt
  split at hjlt
  · omega
  · next hnle =>
    split at hjlt
    · next hlt =>
      by_cases heq : j.val = i
      · have : j = ⟨i, Nat.lt_succ_of_le hi⟩ := Fin.ext heq
        rw [this]; exact hnle
      · exact firstAboveAux_min c s (i + 1) hlt j (by omega) hjlt
    · omega
termination_by N - i

theorem firstAbove_le_N {N : Nat} (c : MaxChain L N) (s : α) :
    firstAbove L c s ≤ N :=
  firstAboveAux_le_N L c s 0 (Nat.zero_le N)

theorem firstAbove_spec {N : Nat} (c : MaxChain L N) (s : α)
    (htop : L.le s (c.at_ ⟨N, Nat.lt_succ_self N⟩)) :
    L.le s (c.at_ ⟨firstAbove L c s, Nat.lt_succ_of_le (firstAbove_le_N L c s)⟩) :=
  firstAboveAux_spec L c s htop 0 (Nat.zero_le N)

theorem firstAbove_min {N : Nat} (c : MaxChain L N) (s : α) :
    ∀ (j : Fin (N + 1)), j.val < firstAbove L c s → ¬ L.le s (c.at_ j) := by
  intro j hj
  exact firstAboveAux_min L c s 0 (Nat.zero_le N) j (Nat.zero_le _) hj

theorem firstAbove_pos {N : Nat} (c : MaxChain L N) (s : α)
    (hcov : L.cov (c.at_ ⟨0, Nat.zero_lt_succ N⟩) s)
    (htop : L.le s (c.at_ ⟨N, Nat.lt_succ_self N⟩)) :
    1 ≤ firstAbove L c s := by
  cases h : firstAbove L c s with
  | zero =>
    exfalso
    have hle : L.le s (c.at_ ⟨0, Nat.zero_lt_succ N⟩) := by
      have := firstAbove_spec L c s htop
      simpa [h] using this
    exact L.cov_ne hcov (L.le_antisymm (L.cov_le hcov) hle)
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem firstAbove_eq_of_spec {N : Nat} (c : MaxChain L N) (s : α) (r : Nat) (hr : r ≤ N)
    (hle : L.le s (c.at_ ⟨r, Nat.lt_succ_of_le hr⟩))
    (hmin : ∀ (j : Fin (N + 1)), j.val < r → ¬ L.le s (c.at_ j)) :
    firstAbove L c s = r := by
  have htop : L.le s (c.at_ ⟨N, Nat.lt_succ_self N⟩) :=
    L.le_trans hle (c.mono L hr)
  have h1 : ¬ firstAbove L c s < r := by
    intro hlt
    exact hmin ⟨firstAbove L c s, Nat.lt_succ_of_le (firstAbove_le_N L c s)⟩ hlt
      (firstAbove_spec L c s htop)
  have h2 : ¬ r < firstAbove L c s := by
    intro hlt
    exact firstAbove_min L c s ⟨r, Nat.lt_succ_of_le hr⟩ hlt hle
  omega

/-! ### The Push-Down Operator P_s on Maximal Chains -/

/-- Key upper semimodularity induction along a chain prefix below r = firstAbove c s. -/
theorem cov_join_along_chain {N : Nat} (c : MaxChain L N) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ N⟩) s)
    (j : Nat) (hj : j < firstAbove L c s) :
    L.cov (c.at_ ⟨j, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hj) (firstAbove_le_N L c s))⟩)
          (L.join (c.at_ ⟨j, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hj) (firstAbove_le_N L c s))⟩) s) := by
  induction j with
  | zero =>
    rw [join_eq_right L (L.cov_le hcov0)]
    exact hcov0
  | succ m ih =>
    have hm : m < firstAbove L c s := Nat.lt_of_succ_lt hj
    have hrN := firstAbove_le_N L c s
    have hmN : m < N := by omega
    have hcov_m := ih hm
    have hstep : L.cov (c.at_ ⟨m, by omega⟩) (c.at_ ⟨m + 1, by omega⟩) := c.isCov ⟨m, hmN⟩
    have hne : c.at_ ⟨m + 1, by omega⟩ ≠ L.join (c.at_ ⟨m, by omega⟩) s := by
      intro heq
      have hle : L.le s (c.at_ ⟨m + 1, by omega⟩) := by
        rw [heq]; exact L.le_join_right _ _
      exact firstAbove_min L c s ⟨m + 1, by omega⟩ hj hle
    have hsm := L.semimod hstep hcov_m hne
    have hjoin_eq : L.join (c.at_ ⟨m + 1, by omega⟩) (L.join (c.at_ ⟨m, by omega⟩) s) =
                    L.join (c.at_ ⟨m + 1, by omega⟩) s := by
      rw [← join_assoc L, join_eq_left L (L.cov_le hstep)]
    rw [hjoin_eq] at hsm
    exact hsm.1

theorem cov_join_step {N : Nat} (c : MaxChain L N) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ N⟩) s)
    (j : Nat) (hj : j + 1 < firstAbove L c s) :
    L.cov (L.join (c.at_ ⟨j, by have := firstAbove_le_N L c s; omega⟩) s)
          (L.join (c.at_ ⟨j + 1, by have := firstAbove_le_N L c s; omega⟩) s) := by
  have hrN := firstAbove_le_N L c s
  have hjN : j < N := by omega
  have hcov_j := cov_join_along_chain L c s hcov0 j (Nat.lt_of_succ_lt hj)
  have hstep : L.cov (c.at_ ⟨j, by omega⟩) (c.at_ ⟨j + 1, by omega⟩) := c.isCov ⟨j, hjN⟩
  have hne : c.at_ ⟨j + 1, by omega⟩ ≠ L.join (c.at_ ⟨j, by omega⟩) s := by
    intro heq
    have hle : L.le s (c.at_ ⟨j + 1, by omega⟩) := by
      rw [heq]; exact L.le_join_right _ _
    exact firstAbove_min L c s ⟨j + 1, by omega⟩ hj hle
  have hsm := L.semimod hstep hcov_j hne
  have hjoin_eq : L.join (c.at_ ⟨j + 1, by omega⟩) (L.join (c.at_ ⟨j, by omega⟩) s) =
                  L.join (c.at_ ⟨j + 1, by omega⟩) s := by
    rw [← join_assoc L, join_eq_left L (L.cov_le hstep)]
  rw [hjoin_eq] at hsm
  exact hsm.2

theorem join_at_pred_r {N : Nat} (c : MaxChain L N) (s : α)
    (htop : L.le s (c.at_ ⟨N, Nat.lt_succ_self N⟩))
    (hr : 1 ≤ firstAbove L c s) :
    L.join (c.at_ ⟨firstAbove L c s - 1, by have := firstAbove_le_N L c s; omega⟩) s =
    c.at_ ⟨firstAbove L c s, Nat.lt_succ_of_le (firstAbove_le_N L c s)⟩ := by
  have hrN := firstAbove_le_N L c s
  have hstep : L.cov (c.at_ ⟨firstAbove L c s - 1, by omega⟩)
                     (c.at_ ⟨firstAbove L c s, by omega⟩) := by
    have := c.isCov ⟨firstAbove L c s - 1, by omega⟩
    have heq : (⟨firstAbove L c s - 1, by omega⟩ : Fin N).succ =
               ⟨firstAbove L c s, by omega⟩ := Fin.ext (by simp; omega)
    rw [heq] at this; exact this
  exact cov_join_eq L hstep (firstAbove_spec L c s htop)
    (firstAbove_min L c s ⟨firstAbove L c s - 1, by omega⟩ (by dsimp; omega))

/-- Push-down operator P_s : MaxChain L (N + 1) -> MaxChain L N. -/
def pushDown {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩)) : MaxChain L N where
  at_ i :=
    if i.val + 1 < firstAbove L c s then
      L.join (c.at_ ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩) s
    else
      c.at_ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  isCov i := by
    have hr := firstAbove_pos L c s hcov0 htop
    have hrN := firstAbove_le_N L c s
    simp only [Fin.val_castSucc, Fin.val_succ]
    split
    · next h1 =>
      split
      · next h2 =>
        exact cov_join_step L c s hcov0 i.val (by omega)
      · next h2 =>
        have hcov_i := cov_join_along_chain L c s hcov0 i.val (by omega)
        have hstep_i : L.cov (c.at_ ⟨i.val, by omega⟩) (c.at_ ⟨i.val + 1, by omega⟩) :=
          c.isCov ⟨i.val, by omega⟩
        have hne_i : c.at_ ⟨i.val + 1, by omega⟩ ≠ L.join (c.at_ ⟨i.val, by omega⟩) s := by
          intro h; apply firstAbove_min L c s ⟨i.val + 1, by omega⟩ h1
          rw [h]; exact L.le_join_right _ _
        have hsm := (L.semimod hstep_i hcov_i hne_i).2
        have hjeq : L.join (c.at_ ⟨i.val + 1, by omega⟩) (L.join (c.at_ ⟨i.val, by omega⟩) s) =
                    L.join (c.at_ ⟨i.val + 1, by omega⟩) s := by
          rw [← join_assoc L, join_eq_left L (L.cov_le hstep_i)]
        rw [hjeq] at hsm
        have hr_eq : L.join (c.at_ ⟨i.val + 1, by omega⟩) s = c.at_ ⟨i.val + 2, by omega⟩ := by
          have := join_at_pred_r L c s htop hr
          have hi1 : i.val + 1 = firstAbove L c s - 1 := by omega
          have hi2 : i.val + 2 = firstAbove L c s := by omega
          simpa [hi1, hi2] using this
        rw [hr_eq] at hsm
        exact hsm
    · next h1 =>
      have h2 : ¬ (i.val + 1 + 1 < firstAbove L c s) := by omega
      simp only [h2, ite_false]
      exact c.isCov ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem pushDown_at_zero {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩)) :
    (pushDown L c s hcov0 htop).at_ ⟨0, Nat.zero_lt_succ N⟩ = s := by
  simp only [pushDown]
  split
  · exact join_eq_right L (L.cov_le hcov0)
  · next h =>
    have hr := firstAbove_pos L c s hcov0 htop
    have hr1 : firstAbove L c s = 1 := by omega
    have hle : L.le s (c.at_ ⟨1, by omega⟩) := by
      have := firstAbove_spec L c s htop
      simpa [hr1] using this
    have hcov1 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) (c.at_ ⟨1, by omega⟩) :=
      c.isCov ⟨0, Nat.zero_lt_succ N⟩
    cases L.cov_between hcov1 (L.cov_le hcov0) hle with
    | inl h0 => exact absurd h0.symm (L.cov_ne hcov0)
    | inr h1 => exact h1.symm

theorem pushDown_at_top {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩)) :
    (pushDown L c s hcov0 htop).at_ ⟨N, Nat.lt_succ_self N⟩ =
    c.at_ ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by
  simp only [pushDown]
  have hrN := firstAbove_le_N L c s
  have hnot : ¬ (N + 1 < firstAbove L c s) := by omega
  simp only [hnot, ite_false]

/-- Tail of a maximal chain of length N + 1 (dropping index 0). -/
def tailChain {N : Nat} (c : MaxChain L (N + 1)) : MaxChain L N where
  at_ i := c.at_ i.succ
  isCov i := c.isCov i.succ

/-- Prepending a bottom element a with a ⋖ c.at_ 0 to a chain of length N. -/
def consChain {N : Nat} (a : α) (c : MaxChain L N)
    (hcov : L.cov a (c.at_ ⟨0, Nat.zero_lt_succ N⟩)) : MaxChain L (N + 1) where
  at_ i :=
    match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, hk⟩ => c.at_ ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  isCov i := by
    cases i with
    | mk k hk =>
      cases k with
      | zero => exact hcov
      | succ m => exact c.isCov ⟨m, Nat.lt_of_succ_lt_succ hk⟩

/-! ### Exact Lattice FindPath Length -/

/-- Exact FindPath distance between two maximal chains with the same bottom and top. -/
def findPathLen : ∀ {N : Nat} (c₁ c₂ : MaxChain L N),
    c₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩ →
    c₁.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩ → Nat
  | 0, _, _, _, _ => 0
  | N + 1, c₁, c₂, hbot, htop =>
    let s := c₂.at_ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩
    have hcov0 : L.cov (c₁.at_ ⟨0, Nat.zero_lt_succ _⟩) s := by
      rw [hbot]; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩
    have hs_top : L.le s (c₁.at_ ⟨N + 1, Nat.lt_succ_self _⟩) := by
      rw [htop]; exact c₂.mono L (Nat.succ_le_succ (Nat.zero_le N))
    (firstAbove L c₁ s - 1) +
      findPathLen (pushDown L c₁ s hcov0 hs_top) (tailChain L c₂)
        (pushDown_at_zero L c₁ s hcov0 hs_top)
        (by rw [pushDown_at_top]; exact htop)

theorem findPathLen_congr {N : Nat} {a₁ a₂ b : MaxChain L N} (h : a₁ = a₂)
    (hb1 : a₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = b.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (ht1 : a₁.at_ ⟨N, Nat.lt_succ_self N⟩ = b.at_ ⟨N, Nat.lt_succ_self N⟩)
    (hb2 : a₂.at_ ⟨0, Nat.zero_lt_succ N⟩ = b.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (ht2 : a₂.at_ ⟨N, Nat.lt_succ_self N⟩ = b.at_ ⟨N, Nat.lt_succ_self N⟩) :
    findPathLen L a₁ b hb1 ht1 = findPathLen L a₂ b hb2 ht2 := by
  subst h; rfl

theorem findPathLen_self : ∀ {N : Nat} (c : MaxChain L N),
    findPathLen L c c rfl rfl = 0
  | 0, _ => rfl
  | N + 1, c => by
    unfold findPathLen
    dsimp only
    let s := c.at_ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩
    have hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s := c.isCov ⟨0, Nat.zero_lt_succ N⟩
    have hs_top : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩) := c.mono L (Nat.succ_le_succ (Nat.zero_le N))
    have hr1 : firstAbove L c s = 1 := by
      apply firstAbove_eq_of_spec L c s 1 (Nat.succ_le_succ (Nat.zero_le N)) (L.le_refl s)
      intro j hj
      have hj0 : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp; omega)
      rw [hj0]
      intro hle
      exact L.cov_ne hcov0 (L.le_antisymm (L.cov_le hcov0) hle)
    have hpd : pushDown L c s hcov0 hs_top = tailChain L c := by
      apply MaxChain.ext; intro i
      simp only [pushDown, tailChain, hr1]
      have hnot : ¬ (i.val + 1 < 1) := by omega
      simp only [hnot, ite_false]
      rfl
    have hstep1 : firstAbove L c s - 1 = 0 := by omega
    change (firstAbove L c s - 1) + findPathLen L (pushDown L c s hcov0 hs_top) (tailChain L c) _ _ = 0
    rw [hstep1, Nat.zero_add]
    exact (findPathLen_congr L hpd _ _ rfl rfl).trans (findPathLen_self (tailChain L c))

theorem findPathLen_le_quad : ∀ {N : Nat} (c₁ c₂ : MaxChain L N)
    (hbot : c₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : c₁.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩),
    2 * findPathLen L c₁ c₂ hbot htop ≤ N * (N - 1)
  | 0, _, _, _, _ => by simp [findPathLen]
  | N + 1, c₁, c₂, hbot, htop => by
    unfold findPathLen
    dsimp only
    let s := c₂.at_ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩
    have hcov0 : L.cov (c₁.at_ ⟨0, Nat.zero_lt_succ _⟩) s := by
      rw [hbot]; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩
    have hs_top : L.le s (c₁.at_ ⟨N + 1, Nat.lt_succ_self _⟩) := by
      rw [htop]; exact c₂.mono L (Nat.succ_le_succ (Nat.zero_le N))
    change 2 * ((firstAbove L c₁ s - 1) +
      findPathLen L (pushDown L c₁ s hcov0 hs_top) (tailChain L c₂)
        (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)) ≤
      (N + 1) * (N + 1 - 1)
    have hrN := firstAbove_le_N L c₁ s
    have ih := findPathLen_le_quad (pushDown L c₁ s hcov0 hs_top) (tailChain L c₂)
      (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
    cases N with
    | zero =>
      simp only [findPathLen] at ih ⊢
      omega
    | succ M =>
      have h1 : firstAbove L c₁ s - 1 ≤ M + 1 := by omega
      have hmul : (M + 2) * (M + 1) = 2 * (M + 1) + (M + 1) * M := by
        calc (M + 2) * (M + 1) = (M + 1) * (M + 2) := Nat.mul_comm _ _
          _ = (M + 1) * M + (M + 1) * 2 := Nat.mul_add _ _ _
          _ = 2 * (M + 1) + (M + 1) * M := by rw [Nat.mul_comm (M + 1) 2, Nat.add_comm]
      have hsub1 : M + 1 + 1 - 1 = M + 1 := Nat.add_sub_cancel _ 1
      have hsub2 : M + 1 - 1 = M := Nat.add_sub_cancel _ 1
      rw [hsub1]
      rw [hsub2] at ih
      change 2 * ((firstAbove L c₁ s - 1) + _) ≤ (M + 2) * (M + 1)
      rw [hmul]
      omega

/-! ### The 1-Step Lipschitz Theorem (4-Case Proof: Cases A, B, C, D) -/

theorem findPathLen_lipschitz :
    ∀ {N : Nat} (c₁ c₁' c₂ : MaxChain L N)
      (hbot : c₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩)
      (htop : c₁.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩)
      (hbot' : c₁'.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩)
      (htop' : c₁'.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩)
      {t : Nat},
      ChainStep L c₁ c₁' t →
      findPathLen L c₁ c₂ hbot htop ≤ findPathLen L c₁' c₂ hbot' htop' + 1
  | 0, _, _, _, _, _, _, _, _, hstep => by
    rcases hstep with ⟨h1, h2, _⟩; omega
  | N + 1, c₁, c₁', c₂, hbot, htop, hbot', htop', t, hstep => by
    rcases hstep with ⟨ht1, htN, hne_t, heq_other⟩
    unfold findPathLen
    dsimp only
    let s := c₂.at_ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩
    have hcov0 : L.cov (c₁.at_ ⟨0, Nat.zero_lt_succ _⟩) s := by
      rw [hbot]; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩
    have hs_top : L.le s (c₁.at_ ⟨N + 1, Nat.lt_succ_self _⟩) := by
      rw [htop]; exact c₂.mono L (Nat.succ_le_succ (Nat.zero_le N))
    have hcov0' : L.cov (c₁'.at_ ⟨0, Nat.zero_lt_succ _⟩) s := by
      rw [hbot']; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩
    have hs_top' : L.le s (c₁'.at_ ⟨N + 1, Nat.lt_succ_self _⟩) := by
      rw [htop']; exact c₂.mono L (Nat.succ_le_succ (Nat.zero_le N))
    let r := firstAbove L c₁ s
    let r' := firstAbove L c₁' s
    have hr_pos : 1 ≤ r := firstAbove_pos L c₁ s hcov0 hs_top
    have hr_le : r ≤ N + 1 := firstAbove_le_N L c₁ s
    have hr'_pos : 1 ≤ r' := firstAbove_pos L c₁' s hcov0' hs_top'
    have hr'_le : r' ≤ N + 1 := firstAbove_le_N L c₁' s
    let pd := pushDown L c₁ s hcov0 hs_top
    let pd' := pushDown L c₁' s hcov0' hs_top'
    let R' := tailChain L c₂
    by_cases hA : r < t
    · -- Case A: t > r
      have hreq : r' = r := by
        apply firstAbove_eq_of_spec L c₁' s r hr_le
        · rw [← heq_other ⟨r, by omega⟩ (by dsimp; omega)]
          exact firstAbove_spec L c₁ s hs_top
        · intro j hj
          rw [← heq_other j (by omega)]
          exact firstAbove_min L c₁ s j hj
      have hstep_pd : ChainStep L pd pd' (t - 1) := by
        refine ⟨by omega, by omega, ?_, ?_⟩
        · simp only [pd, pd', pushDown]
          have hnot1 : ¬ (t - 1 + 1 < firstAbove L c₁ s) := by dsimp [r] at hA; omega
          have hnot2 : ¬ (t - 1 + 1 < firstAbove L c₁' s) := by dsimp [r, r'] at hreq hA; omega
          simp only [hnot1, hnot2, ite_false]
          have hidx : (⟨t - 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hne_t
        · intro j hj
          simp only [pd, pd', pushDown]
          have hreq' : firstAbove L c₁' s = firstAbove L c₁ s := hreq
          rw [hreq']
          split
          · rw [heq_other ⟨j.val, by omega⟩ (by dsimp; omega)]
          · rw [heq_other ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
      have ih := findPathLen_lipschitz pd pd' R'
        (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
        (pushDown_at_zero L c₁' s hcov0' hs_top') (by rw [pushDown_at_top]; exact htop')
        hstep_pd
      change (r - 1) + findPathLen L pd R' _ _ ≤ (r' - 1) + findPathLen L pd' R' _ _ + 1
      rw [hreq]; omega
    · by_cases hB : t + 1 < r
      · -- Case B: t < r - 1
        have hreq : r' = r := by
          apply firstAbove_eq_of_spec L c₁' s r hr_le
          · rw [← heq_other ⟨r, by omega⟩ (by dsimp; omega)]
            exact firstAbove_spec L c₁ s hs_top
          · intro j hj
            by_cases hjt : j.val = t
            · intro hle
              have hle_t1 : L.le s (c₁'.at_ ⟨t + 1, by omega⟩) :=
                L.le_trans hle (c₁'.mono L (by dsimp; omega))
              rw [← heq_other ⟨t + 1, by omega⟩ (by dsimp; omega)] at hle_t1
              exact firstAbove_min L c₁ s ⟨t + 1, by omega⟩ (by dsimp; exact hB) hle_t1
            · rw [← heq_other j hjt]
              exact firstAbove_min L c₁ s j hj
        by_cases hjeq : L.join (c₁.at_ ⟨t, by omega⟩) s = L.join (c₁'.at_ ⟨t, by omega⟩) s
        · have hpdeq : pd = pd' := by
            apply MaxChain.ext; intro j
            simp only [pd, pd', pushDown]
            have hreq' : firstAbove L c₁' s = firstAbove L c₁ s := hreq
            rw [hreq']
            split
            · by_cases hjt : j.val = t
              · have : (⟨j.val, by omega⟩ : Fin (N + 2)) = ⟨t, by omega⟩ := Fin.ext hjt
                rw [this, hjeq]
              · rw [heq_other ⟨j.val, by omega⟩ (by dsimp; exact hjt)]
            · rw [heq_other ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          change (r - 1) + findPathLen L pd R' _ _ ≤ (r' - 1) + findPathLen L pd' R' _ _ + 1
          have hfp_eq := findPathLen_congr L (b := R') hpdeq
            (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
            (pushDown_at_zero L c₁' s hcov0' hs_top') (by rw [pushDown_at_top]; exact htop')
          rw [hreq, hfp_eq]; omega
        · have hstep_pd : ChainStep L pd pd' t := by
            refine ⟨ht1, by omega, ?_, ?_⟩
            · simp only [pd, pd', pushDown]
              have hlt1 : t + 1 < firstAbove L c₁ s := hB
              have hlt2 : t + 1 < firstAbove L c₁' s := by dsimp [r, r'] at hreq hB; omega
              simp only [hlt1, hlt2, ite_true]
              exact hjeq
            · intro j hj
              simp only [pd, pd', pushDown]
              have hreq' : firstAbove L c₁' s = firstAbove L c₁ s := hreq
              rw [hreq']
              split
              · rw [heq_other ⟨j.val, by omega⟩ (by dsimp; exact hj)]
              · rw [heq_other ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          have ih := findPathLen_lipschitz pd pd' R'
            (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
            (pushDown_at_zero L c₁' s hcov0' hs_top') (by rw [pushDown_at_top]; exact htop')
            hstep_pd
          change (r - 1) + findPathLen L pd R' _ _ ≤ (r' - 1) + findPathLen L pd' R' _ _ + 1
          rw [hreq]; omega
      · by_cases hC : t + 1 = r
        · -- Case C: t = r - 1
          by_cases hs_in : L.le s (c₁'.at_ ⟨t, by omega⟩)
          · -- Subcase C2: s ≤ c₁' t => r' = r - 1, pd' = pd!
            have hreq : r' = r - 1 := by
              apply firstAbove_eq_of_spec L c₁' s (r - 1) (by omega)
              · have hidx : (⟨r - 1, by omega⟩ : Fin (N + 2)) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact hs_in
              · intro j hj
                rw [← heq_other j (by omega)]
                exact firstAbove_min L c₁ s j (by omega)
            have ht_eq : c₁'.at_ ⟨t, by omega⟩ = L.join (c₁.at_ ⟨t - 1, by omega⟩) s := by
              have hcov_t : L.cov (c₁'.at_ ⟨t - 1, by omega⟩) (c₁'.at_ ⟨t, by omega⟩) := by
                have := c₁'.isCov ⟨t - 1, by omega⟩
                have hi : (⟨t - 1, by omega⟩ : Fin (N + 1)).succ = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
                rw [hi] at this; exact this
              rw [← heq_other ⟨t - 1, by omega⟩ (by dsimp; omega)] at hcov_t
              exact (cov_join_eq L hcov_t hs_in
                (firstAbove_min L c₁ s ⟨t - 1, by omega⟩ (by dsimp; omega))).symm
            have hpdeq : pd = pd' := by
              apply MaxChain.ext; intro j
              simp only [pd, pd', pushDown]
              have hreq' : firstAbove L c₁' s = r - 1 := hreq
              have hr' : firstAbove L c₁ s = r := rfl
              rw [hreq', hr']
              by_cases hj1 : j.val + 1 < r - 1
              · have hj2 : j.val + 1 < r := by omega
                simp only [hj1, hj2, ite_true]
                rw [heq_other ⟨j.val, by omega⟩ (by dsimp; omega)]
              · by_cases hj2 : j.val + 1 < r
                · simp only [hj1, hj2, ite_true, ite_false]
                  have hj_val : j.val = t - 1 := by omega
                  have h1 : (⟨j.val, by omega⟩ : Fin (N + 2)) = ⟨t - 1, by omega⟩ := Fin.ext hj_val
                  have h2 : (⟨j.val + 1, by omega⟩ : Fin (N + 2)) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [h1, h2, ht_eq]
                · simp only [hj1, hj2, ite_false]
                  rw [heq_other ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
            change (r - 1) + findPathLen L pd R' _ _ ≤ (r' - 1) + findPathLen L pd' R' _ _ + 1
            have hfp_eq := findPathLen_congr L (b := R') hpdeq
              (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
              (pushDown_at_zero L c₁' s hcov0' hs_top') (by rw [pushDown_at_top]; exact htop')
            rw [hreq, hfp_eq]; omega
          · -- Subcase C1: ¬ s ≤ c₁' t => r' = r, pd' = pd!
            have hreq : r' = r := by
              apply firstAbove_eq_of_spec L c₁' s r hr_le
              · rw [← heq_other ⟨r, by omega⟩ (by dsimp; omega)]
                exact firstAbove_spec L c₁ s hs_top
              · intro j hj
                by_cases hjt : j.val = t
                · have : j = ⟨t, by omega⟩ := Fin.ext hjt
                  rw [this]; exact hs_in
                · rw [← heq_other j hjt]
                  exact firstAbove_min L c₁ s j hj
            have hpdeq : pd = pd' := by
              apply MaxChain.ext; intro j
              simp only [pd, pd', pushDown]
              have hreq' : firstAbove L c₁' s = firstAbove L c₁ s := hreq
              rw [hreq']
              split
              · rw [heq_other ⟨j.val, by omega⟩ (by dsimp; omega)]
              · rw [heq_other ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
            change (r - 1) + findPathLen L pd R' _ _ ≤ (r' - 1) + findPathLen L pd' R' _ _ + 1
            have hfp_eq := findPathLen_congr L (b := R') hpdeq
              (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
              (pushDown_at_zero L c₁' s hcov0' hs_top') (by rw [pushDown_at_top]; exact htop')
            rw [hreq, hfp_eq]; omega
        · -- Case D: t = r
          have htr : t = r := by omega
          have hnot_s : ¬ L.le s (c₁'.at_ ⟨t, by omega⟩) := by
            intro hs_in
            have hcov_r : L.cov (c₁.at_ ⟨t - 1, by omega⟩) (c₁.at_ ⟨t, by omega⟩) := by
              have := c₁.isCov ⟨t - 1, by omega⟩
              have hi : (⟨t - 1, by omega⟩ : Fin (N + 1)).succ = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
              rw [hi] at this; exact this
            have hcov_r' : L.cov (c₁.at_ ⟨t - 1, by omega⟩) (c₁'.at_ ⟨t, by omega⟩) := by
              have := c₁'.isCov ⟨t - 1, by omega⟩
              have hi : (⟨t - 1, by omega⟩ : Fin (N + 1)).succ = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
              have hi0 : (⟨t - 1, by omega⟩ : Fin (N + 1)).castSucc = ⟨t - 1, by omega⟩ := rfl
              rw [hi, hi0] at this
              rw [← heq_other ⟨t - 1, by omega⟩ (by dsimp; omega)] at this
              exact this
            have hmin_tm1 := firstAbove_min L c₁ s ⟨t - 1, by omega⟩ (by dsimp; omega)
            have hspec_t : L.le s (c₁.at_ ⟨t, by omega⟩) := by
              have := firstAbove_spec L c₁ s hs_top
              simpa [htr] using this
            have e1 := cov_join_eq L hcov_r hspec_t hmin_tm1
            have e2 := cov_join_eq L hcov_r' hs_in hmin_tm1
            exact hne_t (e1.symm.trans e2)
          have hreq : r' = r + 1 := by
            apply firstAbove_eq_of_spec L c₁' s (r + 1) (by omega)
            · rw [← heq_other ⟨r + 1, by omega⟩ (by dsimp; omega)]
              exact L.le_trans (firstAbove_spec L c₁ s hs_top) (c₁.mono L (by dsimp; omega))
            · intro j hj
              by_cases hjt : j.val = t
              · have : j = ⟨t, by omega⟩ := Fin.ext hjt
                rw [this]; exact hnot_s
              · rw [← heq_other j hjt]
                exact firstAbove_min L c₁ s j (by omega)
          have hr_join : c₁.at_ ⟨r, by omega⟩ = L.join (c₁'.at_ ⟨r - 1, by omega⟩) s := by
            rw [← heq_other ⟨r - 1, by omega⟩ (by dsimp; omega)]
            exact (join_at_pred_r L c₁ s hs_top hr_pos).symm
          have hpdeq : pd = pd' := by
            apply MaxChain.ext; intro j
            simp only [pd, pd', pushDown]
            have hreq' : firstAbove L c₁' s = r + 1 := hreq
            have hr' : firstAbove L c₁ s = r := rfl
            rw [hreq', hr']
            by_cases hj1 : j.val + 1 < r
            · have hj2 : j.val + 1 < r + 1 := by omega
              simp only [hj1, hj2, ite_true]
              rw [heq_other ⟨j.val, by omega⟩ (by dsimp; omega)]
            · by_cases hj2 : j.val + 1 < r + 1
              · simp only [hj1, hj2, ite_true, ite_false]
                have hj_val : j.val = r - 1 := by omega
                have h1 : (⟨j.val + 1, by omega⟩ : Fin (N + 2)) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
                have h2 : (⟨j.val, by omega⟩ : Fin (N + 2)) = ⟨r - 1, by omega⟩ := Fin.ext hj_val
                rw [h1, h2, hr_join]
              · simp only [hj1, hj2, ite_false]
                rw [heq_other ⟨j.val + 1, by omega⟩ (by dsimp; omega)]
          change (r - 1) + findPathLen L pd R' _ _ ≤ (r' - 1) + findPathLen L pd' R' _ _ + 1
          have hfp_eq := findPathLen_congr L (b := R') hpdeq
            (pushDown_at_zero L c₁ s hcov0 hs_top) (by rw [pushDown_at_top]; exact htop)
            (pushDown_at_zero L c₁' s hcov0' hs_top') (by rw [pushDown_at_top]; exact htop')
          rw [hreq, hfp_eq]; omega

/-- Lower bound: EVERY valid path of length d in the maximal-chain graph has length ≥ findPathLen. -/
theorem findPathLen_lower_bound {N : Nat} {Inv : α → Prop} {c₁ c₂ : MaxChain L N} {d : Nat}
    (p : ChainPath L Inv c₁ c₂ d)
    (hbot : c₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : c₁.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩) :
    findPathLen L c₁ c₂ hbot htop ≤ d := by
  induction p with
  | nil c _ =>
    rw [findPathLen_self]; exact Nat.zero_le 0
  | cons _ hstep hrest ih =>
    rcases hstep with ⟨hk1, hkN, hne, heq_other⟩
    have hbot' : _ = _ := (heq_other ⟨0, Nat.zero_lt_succ N⟩ (by dsimp; omega)).symm.trans hbot
    have htop' : _ = _ := (heq_other ⟨N, Nat.lt_succ_self N⟩ (by dsimp; omega)).symm.trans htop
    have hlip := findPathLen_lipschitz L _ _ _ hbot htop hbot' htop' ⟨hk1, hkN, hne, heq_other⟩
    have hih := ih hbot' htop'
    omega

/-! ### Explicit Achievability of FindPath, Preserving Join-Closed Invariants and Fixed Indices -/

/-- Intermediate chain at step m (0 ≤ m < r) during push-down of s from r down to 1. -/
def pushStage {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩))
    (m : Nat) (_hm : m < firstAbove L c s) : MaxChain L (N + 1) where
  at_ i :=
    if i.val ≤ m then c.at_ i
    else if i.val < firstAbove L c s then
      L.join (c.at_ ⟨i.val - 1, by omega⟩) s
    else c.at_ i
  isCov i := by
    have hr := firstAbove_pos L c s hcov0 htop
    have hrN := firstAbove_le_N L c s
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : i.val + 1 ≤ m
    · have h0 : i.val ≤ m := by omega
      simp only [h0, h1, ite_true]
      exact c.isCov i
    · by_cases h0 : i.val ≤ m
      · by_cases hlt : i.val + 1 < firstAbove L c s
        · simp only [h0, h1, hlt, ite_true, ite_false]
          have hsub : i.val + 1 - 1 = i.val := by omega
          have hfin : i.castSucc = ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ := rfl
          rw [hfin]
          have := cov_join_along_chain L c s hcov0 i.val (by omega)
          simpa [hsub] using this
        · simp only [h0, h1, hlt, ite_true, ite_false]
          exact c.isCov i
      · by_cases hlt1 : i.val + 1 < firstAbove L c s
        · have hlt0 : i.val < firstAbove L c s := by omega
          simp only [h0, h1, hlt0, hlt1, ite_false, ite_true]
          have hsub : i.val - 1 + 1 = i.val := by omega
          have := cov_join_step L c s hcov0 (i.val - 1) (by omega)
          simpa [hsub] using this
        · by_cases hlt0 : i.val < firstAbove L c s
          · simp only [h0, h1, hlt0, hlt1, ite_false, ite_true]
            have hi_eq : i.val = firstAbove L c s - 1 := by omega
            have hhi : i.val + 1 = firstAbove L c s := by omega
            have hstep := cov_join_step L c s hcov0 (i.val - 1) (by omega)
            have hjoin := join_at_pred_r L c s htop hr
            have h1' : (⟨i.val - 1 + 1, by omega⟩ : Fin (N + 2)) = ⟨firstAbove L c s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2' : (⟨firstAbove L c s, by omega⟩ : Fin (N + 2)) = i.succ := Fin.ext (by simp [hhi])
            rw [h1', hjoin, h2'] at hstep
            exact hstep
          · simp only [h0, h1, hlt0, hlt1, ite_false]
            exact c.isCov i

theorem pushStage_inv {N : Nat} {Inv : α → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y))
    (c : MaxChain L (N + 1)) (s : α)
    (hinv_c : ∀ i, Inv (c.at_ i)) (hinv_s : Inv s)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩))
    (m : Nat) (hm : m < firstAbove L c s) :
    ∀ i, Inv ((pushStage L c s hcov0 htop m hm).at_ i) := by
  intro i
  simp only [pushStage]
  split
  · exact hinv_c i
  · split
    · exact hjoin _ _ (hinv_c _) hinv_s
    · exact hinv_c i

theorem pushStage_top {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩))
    (hr : 1 ≤ firstAbove L c s) :
    pushStage L c s hcov0 htop (firstAbove L c s - 1) (by omega) = c := by
  apply MaxChain.ext; intro i
  simp only [pushStage]
  by_cases h1 : i.val ≤ firstAbove L c s - 1
  · simp [h1]
  · have h2 : ¬ (i.val < firstAbove L c s) := by omega
    simp [h1, h2]

theorem pushStage_zero {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩))
    (hr : 1 ≤ firstAbove L c s) :
    pushStage L c s hcov0 htop 0 (by omega) =
    consChain L (c.at_ ⟨0, Nat.zero_lt_succ _⟩) (pushDown L c s hcov0 htop)
      (by rw [pushDown_at_zero]; exact hcov0) := by
  apply MaxChain.ext; intro i
  cases i with
  | mk k hk =>
    cases k with
    | zero =>
      simp only [pushStage, consChain]
      simp
    | succ m =>
      simp only [pushStage, consChain, pushDown]
      have h0 : ¬ (m + 1 ≤ 0) := by omega
      simp only [h0, ite_false, Nat.add_sub_cancel]

theorem pushStage_step {N : Nat} (c : MaxChain L (N + 1)) (s : α)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩))
    (m : Nat) (hm : m + 1 < firstAbove L c s) :
    ChainStep L (pushStage L c s hcov0 htop (m + 1) hm)
                (pushStage L c s hcov0 htop m (Nat.lt_of_succ_lt hm)) (m + 1) := by
  have hrN := firstAbove_le_N L c s
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [pushStage]
    have h1 : m + 1 ≤ m + 1 := Nat.le_refl _
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, hm, ite_true, ite_false]
    intro heq
    have hle : L.le s (c.at_ ⟨m + 1, by omega⟩) := by
      rw [heq]; exact L.le_join_right _ _
    exact firstAbove_min L c s ⟨m + 1, by omega⟩ hm hle
  · intro j hj
    simp only [pushStage]
    by_cases hjm : j.val ≤ m
    · have hjm1 : j.val ≤ m + 1 := by omega
      simp [hjm, hjm1]
    · have hjm1 : ¬ (j.val ≤ m + 1) := by omega
      simp [hjm, hjm1]

/-- Explicit path of length m from pushStage m down to pushStage 0, touching ONLY indices 1 .. m. -/
theorem pushStage_path {N : Nat} {Inv : α → Prop} {Avoid : Nat → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y))
    (c : MaxChain L (N + 1)) (s : α)
    (hinv_c : ∀ i, Inv (c.at_ i)) (hinv_s : Inv s)
    (hcov0 : L.cov (c.at_ ⟨0, Nat.zero_lt_succ _⟩) s)
    (htop : L.le s (c.at_ ⟨N + 1, Nat.lt_succ_self _⟩))
    (m : Nat) (hm : m < firstAbove L c s)
    (havoid : ∀ k, 1 ≤ k → k ≤ m → ¬ Avoid k) :
    ChainPathAvoid L Inv Avoid
      (pushStage L c s hcov0 htop m hm)
      (pushStage L c s hcov0 htop 0 (Nat.lt_of_le_of_lt (Nat.zero_le m) hm)) m := by
  induction m with
  | zero =>
    exact ChainPathAvoid.nil _ (pushStage_inv L hjoin c s hinv_c hinv_s hcov0 htop 0 hm)
  | succ m' ih =>
    exact ChainPathAvoid.cons
      (pushStage_inv L hjoin c s hinv_c hinv_s hcov0 htop (m' + 1) hm)
      (pushStage_step L c s hcov0 htop m' hm)
      (havoid (m' + 1) (by omega) (by omega))
      (ih (Nat.lt_of_succ_lt hm) (fun k hk1 hk2 => havoid k hk1 (by omega)))

/-- Lifting a path in [s, top] (length N) to a path in [bot, top] (length N + 1) by prepending bot. -/
theorem consChain_path {N : Nat} {Inv : α → Prop} {Avoid : Nat → Prop}
    (a : α) (hinv_a : Inv a) {c₁ c₂ : MaxChain L N} {d : Nat}
    (hcov₁ : L.cov a (c₁.at_ ⟨0, Nat.zero_lt_succ N⟩))
    (hcov₂ : L.cov a (c₂.at_ ⟨0, Nat.zero_lt_succ N⟩))
    (p : ChainPathAvoid L Inv (fun k => Avoid (k + 1)) c₁ c₂ d) :
    ChainPathAvoid L Inv Avoid (consChain L a c₁ hcov₁) (consChain L a c₂ hcov₂) d := by
  induction p with
  | nil c hinv =>
    exact ChainPathAvoid.nil _ (fun i => by
      cases i with | mk k hk => cases k with
        | zero => exact hinv_a
        | succ m => exact hinv ⟨m, Nat.lt_of_succ_lt_succ hk⟩)
  | cons hinv hstep havoid hrest ih =>
    rename_i x y z k d'
    rcases hstep with ⟨hk1, hkN, hne, heq_other⟩
    have hy0 : y.at_ ⟨0, Nat.zero_lt_succ N⟩ = x.at_ ⟨0, Nat.zero_lt_succ N⟩ :=
      (heq_other ⟨0, Nat.zero_lt_succ N⟩ (by dsimp; omega)).symm
    have hcov_y : L.cov a (y.at_ ⟨0, Nat.zero_lt_succ N⟩) := by rw [hy0]; exact hcov₁
    have hstep' : ChainStep L (consChain L a x hcov₁) (consChain L a y hcov_y) (k + 1) := by
      refine ⟨by omega, by omega, ?_, ?_⟩
      · exact hne
      · intro j hj
        cases j with | mk m hm => cases m with
          | zero => rfl
          | succ m' => exact heq_other ⟨m', Nat.lt_of_succ_lt_succ hm⟩ (by simp at hj; omega)
    exact ChainPathAvoid.cons
      (fun i => by
        cases i with | mk m hm => cases m with
          | zero => exact hinv_a
          | succ m' => exact hinv ⟨m', Nat.lt_of_succ_lt_succ hm⟩)
      hstep' havoid (ih hcov_y hcov₂)

/-- Main Achievability Theorem:
    For ANY two maximal chains c₁, c₂ with the same bottom and top, satisfying a join-closed
    invariant Inv, there is an explicit valid path of length findPathLen c₁ c₂ that stays
    entirely inside Inv AND NEVER modifies any index k where c₁.at_ k = c₂.at_ k! -/
theorem findPath_achievable {Inv : α → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y)) :
    ∀ {N : Nat} (c₁ c₂ : MaxChain L N)
      (hbot : c₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩)
      (htop : c₁.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩)
      (_hinv₁ : ∀ i, Inv (c₁.at_ i)) (_hinv₂ : ∀ i, Inv (c₂.at_ i)),
      ChainPathAvoid L Inv
        (fun k => ∃ hk : k < N + 1, c₁.at_ ⟨k, hk⟩ = c₂.at_ ⟨k, hk⟩)
        c₁ c₂ (findPathLen L c₁ c₂ hbot htop)
  | 0, c₁, c₂, hbot, _, hinv₁, _ => by
    have heq : c₁ = c₂ := MaxChain.ext L (fun i => by
      have : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [this]; exact hbot)
    subst heq
    exact ChainPathAvoid.nil c₁ hinv₁
  | N + 1, c₁, c₂, hbot, htop, hinv₁, hinv₂ => by
    unfold findPathLen
    dsimp only
    let s := c₂.at_ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ N)⟩
    have hcov0 : L.cov (c₁.at_ ⟨0, Nat.zero_lt_succ _⟩) s := by
      rw [hbot]; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩
    have hs_top : L.le s (c₁.at_ ⟨N + 1, Nat.lt_succ_self _⟩) := by
      rw [htop]; exact c₂.mono L (Nat.succ_le_succ (Nat.zero_le N))
    have hr_pos : 1 ≤ firstAbove L c₁ s := firstAbove_pos L c₁ s hcov0 hs_top
    have hinv_s : Inv s := hinv₂ ⟨1, by omega⟩
    have hp1 := pushStage_path L (Avoid := fun k => ∃ hk : k < N + 2, c₁.at_ ⟨k, hk⟩ = c₂.at_ ⟨k, hk⟩)
      hjoin c₁ s hinv₁ hinv_s hcov0 hs_top (firstAbove L c₁ s - 1) (by omega) (by
        intro k hk1 hk2 ⟨hklt, hkeq⟩
        have hs_le : L.le s (c₁.at_ ⟨k, hklt⟩) := by
          rw [hkeq]; exact c₂.mono L hk1
        exact firstAbove_min L c₁ s ⟨k, hklt⟩ (by dsimp; omega) hs_le)
    rw [pushStage_top L c₁ s hcov0 hs_top hr_pos,
        pushStage_zero L c₁ s hcov0 hs_top hr_pos] at hp1
    let pd := pushDown L c₁ s hcov0 hs_top
    let R' := tailChain L c₂
    have hinv_pd : ∀ i, Inv (pd.at_ i) := by
      intro i; simp only [pd, pushDown]
      split
      · exact hjoin _ _ (hinv₁ _) hinv_s
      · exact hinv₁ _
    have hinv_R' : ∀ i, Inv (R'.at_ i) := fun i => hinv₂ i.succ
    have hp2 := findPath_achievable hjoin pd R'
      (pushDown_at_zero L c₁ s hcov0 hs_top)
      (by rw [pushDown_at_top]; exact htop)
      hinv_pd hinv_R'
    have hp2_avoid : ChainPathAvoid L Inv
        (fun k => ∃ hk : k + 1 < N + 2, c₁.at_ ⟨k + 1, hk⟩ = c₂.at_ ⟨k + 1, hk⟩)
        pd R' (findPathLen L pd R' (pushDown_at_zero L c₁ s hcov0 hs_top)
          (by rw [pushDown_at_top]; exact htop)) := by
      have hmono : ∀ k, (∃ hk : k + 1 < N + 2, c₁.at_ ⟨k + 1, hk⟩ = c₂.at_ ⟨k + 1, hk⟩) →
                        (∃ hk' : k < N + 1, pd.at_ ⟨k, hk'⟩ = R'.at_ ⟨k, hk'⟩) := by
        intro k ⟨hklt, hkeq⟩
        refine ⟨Nat.lt_of_succ_lt_succ hklt, ?_⟩
        have hs_le : L.le s (c₁.at_ ⟨k + 1, hklt⟩) := by
          rw [hkeq]; exact c₂.mono L (Nat.succ_le_succ (Nat.zero_le k))
        have hnotlt : ¬ (k + 1 < firstAbove L c₁ s) := fun hlt =>
          firstAbove_min L c₁ s ⟨k + 1, hklt⟩ hlt hs_le
        simp only [pd, R', pushDown, tailChain, hnotlt, ite_false]
        exact hkeq
      exact hp2.mono L hmono
    have hcons_c2 : consChain L (c₁.at_ ⟨0, Nat.zero_lt_succ _⟩) R'
        (by rw [hbot]; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩) = c₂ := by
      apply MaxChain.ext; intro i
      cases i with | mk k hk => cases k with
        | zero => exact hbot
        | succ m => rfl
    have hp2_lifted := consChain_path L
      (Avoid := fun k => ∃ hk : k < N + 2, c₁.at_ ⟨k, hk⟩ = c₂.at_ ⟨k, hk⟩)
      (c₁ := pd) (c₂ := R')
      (c₁.at_ ⟨0, Nat.zero_lt_succ _⟩) (hinv₁ _)
      (by rw [pushDown_at_zero L c₁ s hcov0 hs_top]; exact hcov0)
      (by rw [hbot]; exact c₂.isCov ⟨0, Nat.zero_lt_succ N⟩)
      hp2_avoid
    rw [hcons_c2] at hp2_lifted
    exact hp1.trans L hp2_lifted

/-- Summary Theorem for Part 1:
    In ANY upper semimodular lattice L, and ANY join-closed sublattice Inv,
    findPathLen is the EXACT graph distance on maximal chains in Inv. -/
theorem semimodular_findpath_exact {N : Nat} {Inv : α → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y))
    (c₁ c₂ : MaxChain L N)
    (hbot : c₁.at_ ⟨0, Nat.zero_lt_succ N⟩ = c₂.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : c₁.at_ ⟨N, Nat.lt_succ_self N⟩ = c₂.at_ ⟨N, Nat.lt_succ_self N⟩)
    (hinv₁ : ∀ i, Inv (c₁.at_ i)) (hinv₂ : ∀ i, Inv (c₂.at_ i)) :
    ChainPath L Inv c₁ c₂ (findPathLen L c₁ c₂ hbot htop) ∧
    ∀ d, ChainPath L Inv c₁ c₂ d → findPathLen L c₁ c₂ hbot htop ≤ d :=
  ⟨(findPath_achievable L hjoin c₁ c₂ hbot htop hinv₁ hinv₂).toChainPath L,
   fun _ p => findPathLen_lower_bound L p hbot htop⟩

end LatticeProps

/-! ## Part 2: The Partition Lattice Π_n is an Upper Semimodular Lattice -/

namespace PartLatticeMod

/-- Decidable universal quantifier on Fin n. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

theorem allFin_true_iff : ∀ {n : Nat} {f : Fin n → Bool},
    allFin n f = true ↔ ∀ i : Fin n, f i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
    simp only [allFin, Bool.and_eq_true, allFin_true_iff]
    constructor
    · intro ⟨hn, hrest⟩ i
      by_cases hi : i.val = n
      · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [this]; exact hn
      · exact hrest ⟨i.val, by omega⟩
    · intro h
      exact ⟨h ⟨n, Nat.lt_succ_self n⟩, fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩⟩

/-- Decidable existential quantifier on Fin n. -/
def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

theorem anyFin_true_iff : ∀ {n : Nat} {f : Fin n → Bool},
    anyFin n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, f => by
    simp only [anyFin, Bool.or_eq_true, anyFin_true_iff]
    constructor
    · intro h
      cases h with
      | inl hn => exact ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩
      | inr hrest =>
        rcases hrest with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩, hi⟩
    · intro ⟨i, hi⟩
      by_cases h : i.val = n
      · left; have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h; rw [← this]; exact hi
      · right; exact ⟨⟨i.val, by omega⟩, hi⟩

/-- Pigeonhole principle on Fin: any map Fin (n + 1) -> Fin n has a collision. -/
theorem pigeonhole : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    by_cases hex : ∃ i : Fin (n + 1), f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ = f ⟨n + 1, Nat.lt_succ_self _⟩
    · rcases hex with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩, ⟨n + 1, Nat.lt_succ_self _⟩, i.isLt, hi⟩
    · -- All f(0)..f(n) avoid f(n+1); compress codomain Fin (n+1) \ {f(n+1)} to Fin n
      let c := f ⟨n + 1, Nat.lt_succ_self _⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let y := f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
        if hlt : y.val < c.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by
          have hne : y ≠ c := fun heq => hex ⟨i, heq⟩
          have hne_val : y.val ≠ c.val := fun hv => hne (Fin.ext hv)
          omega⟩
      rcases pigeonhole g with ⟨i, j, hij, hge⟩
      refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩,
              ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩, hij, ?_⟩
      have hni : f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ≠ c := fun h => hex ⟨i, h⟩
      have hnj : f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩ ≠ c := fun h => hex ⟨j, h⟩
      have hni_v : (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).val ≠ c.val := fun h => hni (Fin.ext h)
      have hnj_v : (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩).val ≠ c.val := fun h => hnj (Fin.ext h)
      have hval := congrArg Fin.val hge
      dsimp only [g] at hval
      apply Fin.ext
      split at hval <;> split at hval <;> dsimp only at hval <;> omega

/-- A set partition of Fin n, represented canonically by its Boolean equivalence relation. -/
structure Part (n : Nat) where
  rel : Fin n → Fin n → Bool
  refl : ∀ x, rel x x = true
  symm : ∀ x y, rel x y = true → rel y x = true
  trans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true

theorem Part.ext {n : Nat} {p q : Part n} (h : ∀ x y, p.rel x y = q.rel x y) : p = q := by
  cases p; cases q; simp only [Part.mk.injEq]; funext x y; exact h x y

def Part.decEq {n : Nat} : DecidableEq (Part n) := fun p q =>
  if h : allFin n (fun x => allFin n (fun y => p.rel x y == q.rel x y)) = true then
    isTrue (Part.ext (fun x y => by
      have h1 := (allFin_true_iff.mp h) x
      have h2 := (allFin_true_iff.mp h1) y
      exact beq_iff_eq.mp h2))
  else
    isFalse (fun heq => by
      subst heq; apply h
      exact allFin_true_iff.mpr (fun x => allFin_true_iff.mpr (fun y => beq_self_eq_true _)))

def Part.le {n : Nat} (p q : Part n) : Prop :=
  ∀ x y : Fin n, p.rel x y = true → q.rel x y = true

def Part.decLe {n : Nat} (p q : Part n) : Decidable (Part.le p q) :=
  if h : allFin n (fun x => allFin n (fun y => !p.rel x y || q.rel x y)) = true then
    isTrue (fun x y hpxy => by
      have h1 := (allFin_true_iff.mp h) x
      have h2 := (allFin_true_iff.mp h1) y
      rw [hpxy] at h2; simpa using h2)
  else
    isFalse (fun hle => by
      apply h
      refine allFin_true_iff.mpr (fun x => allFin_true_iff.mpr (fun y => ?_))
      cases hp : p.rel x y
      · simp
      · simp [hle x y hp])

/-- k-step reachability in a reflexive Boolean relation r on Fin n. -/
def reach {n : Nat} (r : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, x, y => r x y
  | k + 1, x, y => reach r k x y || anyFin n (fun z => reach r k x z && r z y)

theorem reach_mono {n : Nat} (r : Fin n → Fin n → Bool) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ x y, reach r k₁ x y = true → reach r k₂ x y = true := by
  intro k₁ k₂ hle x y h
  induction hle with
  | refl => exact h
  | step _ ih =>
    simp only [reach, Bool.or_eq_true]
    exact Or.inl ih

theorem reach_step_iff {n : Nat} (r : Fin n → Fin n → Bool) (k : Nat) (x y : Fin n) :
    reach r (k + 1) x y = true ↔
    reach r k x y = true ∨ ∃ z : Fin n, reach r k x z = true ∧ r z y = true := by
  simp only [reach, Bool.or_eq_true, anyFin_true_iff, Bool.and_eq_true]

/-- A witness path of length ≤ k+1 in r. -/
theorem reach_iff_path {n : Nat} (r : Fin n → Fin n → Bool) (hrefl : ∀ x, r x x = true) :
    ∀ (k : Nat) (x y : Fin n),
      reach r k x y = true ↔
      ∃ f : Fin (k + 2) → Fin n,
        f ⟨0, Nat.zero_lt_succ _⟩ = x ∧
        f ⟨k + 1, Nat.lt_succ_self _⟩ = y ∧
        ∀ i : Fin (k + 1), r (f i.castSucc) (f i.succ) = true := by
  intro k
  induction k with
  | zero =>
    intro x y
    constructor
    · intro h
      refine ⟨fun i => if i.val = 0 then x else y, rfl, rfl, fun i => ?_⟩
      have hi : i.val = 0 := by omega
      simp [Fin.val_castSucc, Fin.val_succ, reach] at h ⊢
      exact h
    · intro ⟨f, h0, h1, hstep⟩
      have := hstep ⟨0, Nat.zero_lt_succ 0⟩
      have h0' : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_succ 1⟩ := rfl
      have h1' : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
      rw [h0', h1', h0, h1] at this
      exact this
  | succ m ih =>
    intro x y
    rw [reach_step_iff]
    constructor
    · intro h
      cases h with
      | inl hprev =>
        rcases (ih x y).mp hprev with ⟨f, h0, h1, hstep⟩
        refine ⟨fun i => if hi : i.val ≤ m + 1 then f ⟨i.val, by omega⟩ else y,
                by simpa using h0, by simp; omega, fun i => ?_⟩
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hlt : i.val + 1 ≤ m + 1
        · have hle0 : i.val ≤ m + 1 := by omega
          simp only [hlt, hle0, dite_true]
          exact hstep ⟨i.val, by omega⟩
        · have hle0 : i.val ≤ m + 1 := by omega
          have hi_eq : i.val = m + 1 := by omega
          simp only [hlt, hle0, dite_true, dite_false]
          have : (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext hi_eq
          rw [this, h1]; exact hrefl y
      | inr hstep1 =>
        rcases hstep1 with ⟨z, hz, hzy⟩
        rcases (ih x z).mp hz with ⟨f, h0, h1, hstep⟩
        refine ⟨fun i => if hi : i.val ≤ m + 1 then f ⟨i.val, by omega⟩ else y,
                by simpa using h0, by simp; omega, fun i => ?_⟩
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hlt : i.val + 1 ≤ m + 1
        · have hle0 : i.val ≤ m + 1 := by omega
          simp only [hlt, hle0, dite_true]
          exact hstep ⟨i.val, by omega⟩
        · have hle0 : i.val ≤ m + 1 := by omega
          have hi_eq : i.val = m + 1 := by omega
          simp only [hlt, hle0, dite_true, dite_false]
          have : (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext hi_eq
          rw [this, h1]; exact hzy
    · intro ⟨f, h0, h1, hstep⟩
      right
      refine ⟨f ⟨m + 1, by omega⟩, (ih x _).mpr ?_, ?_⟩
      · refine ⟨fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩, h0, rfl, fun i => ?_⟩
        exact hstep ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
      · have := hstep ⟨m + 1, Nat.lt_succ_self _⟩
        have h0' : (⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)).castSucc = ⟨m + 1, by omega⟩ := rfl
        have h1' : (⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)).succ = ⟨m + 2, Nat.lt_succ_self _⟩ := rfl
        rw [h0', h1', h1] at this
        exact this

/-- Shortcut any path of length ≥ n on Fin n using pigeonhole. -/
theorem reach_compress {n : Nat} (r : Fin n → Fin n → Bool) (hrefl : ∀ x, r x x = true) :
    ∀ {k : Nat} (x y : Fin n), reach r k x y = true → reach r n x y = true := by
  intro k
  induction k with
  | zero => intro x y h; exact reach_mono r (Nat.zero_le n) x y h
  | succ m ih =>
    intro x y h
    by_cases hle : m + 1 ≤ n
    · exact reach_mono r hle x y h
    · -- m + 1 > n, so m + 2 ≥ n + 2 > n; first n+1 vertices of path have a collision!
      rcases (reach_iff_path r hrefl (m + 1) x y).mp h with ⟨f, h0, h1, hstep⟩
      let f0 : Fin (n + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
      rcases pigeonhole f0 with ⟨a, b, hab, hfab⟩
      -- Shortcut from a to b, reducing path length from m+1 to m+1-(b-a) ≤ m!
      let gap := b.val - a.val
      have hgap_pos : 1 ≤ gap := by omega
      have hgap_le : gap ≤ m + 1 := by omega
      let m' := m + 1 - gap
      have hm'_le : m' ≤ m := by omega
      have hreach_m' : reach r m' x y = true := by
        apply (reach_iff_path r hrefl m' x y).mpr
        refine ⟨fun i => if hi : i.val ≤ a.val then f ⟨i.val, by omega⟩
                         else f ⟨i.val + gap, by omega⟩, ?_, ?_, ?_⟩
        · simpa using h0
        · by_cases hle_a : m' + 1 ≤ a.val
          · omega
          · simp only [hle_a, dite_false]
            have : (⟨m' + 1 + gap, by omega⟩ : Fin (m + 3)) = ⟨m + 2, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact h1
        · intro i
          simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases h1' : i.val + 1 ≤ a.val
          · have h0' : i.val ≤ a.val := by omega
            simp only [h0', h1', dite_true]
            exact hstep ⟨i.val, by omega⟩
          · by_cases h0' : i.val ≤ a.val
            · -- i.val = a.val; f(a) = f(b) = f(a + gap) -> step from b to b + 1!
              have hia : i.val = a.val := by omega
              simp only [h0', h1', dite_true, dite_false]
              have hfa : f ⟨i.val, by omega⟩ = f ⟨b.val, by omega⟩ := by
                have e1 : (⟨i.val, by omega⟩ : Fin (m + 3)) = ⟨a.val, by omega⟩ := Fin.ext hia
                rw [e1]; exact hfab
              rw [hfa]
              have heq1 : (⟨b.val, by omega⟩ : Fin (m + 3)) = (⟨b.val, by omega⟩ : Fin (m + 2)).castSucc := rfl
              have heq2 : (⟨i.val + 1 + gap, by omega⟩ : Fin (m + 3)) = (⟨b.val, by omega⟩ : Fin (m + 2)).succ :=
                Fin.ext (by simp [hia, gap]; omega)
              rw [heq1, heq2]
              exact hstep ⟨b.val, by omega⟩
            · simp only [h0', h1', dite_false]
              have heq1 : (⟨i.val + gap, by omega⟩ : Fin (m + 3)) = (⟨i.val + gap, by omega⟩ : Fin (m + 2)).castSucc := rfl
              have heq2 : (⟨i.val + 1 + gap, by omega⟩ : Fin (m + 3)) = (⟨i.val + gap, by omega⟩ : Fin (m + 2)).succ :=
                Fin.ext (by simp; omega)
              rw [heq1, heq2]
              exact hstep ⟨i.val + gap, by omega⟩
      exact ih x y (reach_mono r hm'_le x y hreach_m')

theorem reach_trans {n : Nat} (r : Fin n → Fin n → Bool) (hrefl : ∀ x, r x x = true)
    (x y z : Fin n) (hxy : reach r n x y = true) (hyz : reach r n y z = true) :
    reach r n x z = true := by
  rcases (reach_iff_path r hrefl n x y).mp hxy with ⟨f, hf0, hf1, hfstep⟩
  rcases (reach_iff_path r hrefl n y z).mp hyz with ⟨g, hg0, hg1, hgstep⟩
  have h2n : reach r (2 * n + 1) x z = true := by
    apply (reach_iff_path r hrefl (2 * n + 1) x z).mpr
    refine ⟨fun i => if hi : i.val ≤ n + 1 then f ⟨i.val, by omega⟩
                     else g ⟨i.val - (n + 1), by omega⟩, ?_, ?_, ?_⟩
    · simpa using hf0
    · have hnot : ¬ (2 * n + 2 ≤ n + 1) := by omega
      simp only [hnot, dite_false]
      have : (⟨2 * n + 2 - (n + 1), by omega⟩ : Fin (n + 2)) = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hg1
    · intro i
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : i.val + 1 ≤ n + 1
      · have h0 : i.val ≤ n + 1 := by omega
        simp only [h0, h1, dite_true]
        exact hfstep ⟨i.val, by omega⟩
      · by_cases h0 : i.val ≤ n + 1
        · have hi_eq : i.val = n + 1 := by omega
          simp only [h0, h1, dite_true, dite_false]
          have hfeq : f ⟨i.val, by omega⟩ = g ⟨0, Nat.zero_lt_succ _⟩ := by
            have : (⟨i.val, by omega⟩ : Fin (n + 2)) = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext hi_eq
            rw [this, hf1, hg0]
          rw [hfeq]
          have heq1 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc := rfl
          have heq2 : (⟨i.val + 1 - (n + 1), by omega⟩ : Fin (n + 2)) = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).succ :=
            Fin.ext (by simp [hi_eq])
          rw [heq1, heq2]
          exact hgstep ⟨0, Nat.zero_lt_succ n⟩
        · simp only [h0, h1, dite_false]
          have heq1 : (⟨i.val - (n + 1), by omega⟩ : Fin (n + 2)) = (⟨i.val - (n + 1), by omega⟩ : Fin (n + 1)).castSucc := rfl
          have heq2 : (⟨i.val + 1 - (n + 1), by omega⟩ : Fin (n + 2)) = (⟨i.val - (n + 1), by omega⟩ : Fin (n + 1)).succ :=
            Fin.ext (by simp; omega)
          rw [heq1, heq2]
          exact hgstep ⟨i.val - (n + 1), by omega⟩
  exact reach_compress r hrefl x z h2n

theorem reach_symm {n : Nat} (r : Fin n → Fin n → Bool) (hrefl : ∀ x, r x x = true)
    (hsymm : ∀ x y, r x y = true → r y x = true) :
    ∀ (k : Nat) (x y : Fin n), reach r k x y = true → reach r k y x = true := by
  intro k x y h
  rcases (reach_iff_path r hrefl k x y).mp h with ⟨f, h0, h1, hstep⟩
  apply (reach_iff_path r hrefl k y x).mpr
  refine ⟨fun i => f ⟨k + 1 - i.val, by omega⟩, ?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h0
  · intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    apply hsymm
    have heq1 : (⟨k + 1 - (i.val + 1), by omega⟩ : Fin (k + 2)) = (⟨k - i.val, by omega⟩ : Fin (k + 1)).castSucc :=
      Fin.ext (by simp)
    have heq2 : (⟨k + 1 - i.val, by omega⟩ : Fin (k + 2)) = (⟨k - i.val, by omega⟩ : Fin (k + 1)).succ :=
      Fin.ext (by simp; omega)
    rw [heq1, heq2]
    exact hstep ⟨k - i.val, by omega⟩

/-- Computable join of two partitions in Π_n via n-step transitive closure. -/
def Part.join {n : Nat} (p q : Part n) : Part n where
  rel := reach (fun x y => p.rel x y || q.rel x y) n
  refl x := reach_mono _ (Nat.zero_le n) x x (by simp [reach, p.refl x])
  symm x y h := reach_symm _ (fun a => by simp [p.refl a])
    (fun a b hab => by
      simp only [Bool.or_eq_true] at hab ⊢
      cases hab with
      | inl hp => exact Or.inl (p.symm a b hp)
      | inr hq => exact Or.inr (q.symm a b hq)) n x y h
  trans x y z hxy hyz := reach_trans _ (fun a => by simp [p.refl a]) x y z hxy hyz

theorem Part.le_join_left {n : Nat} (p q : Part n) : Part.le p (Part.join p q) :=
  fun x y h => reach_mono _ (Nat.zero_le n) x y (by simp [reach, h])

theorem Part.le_join_right {n : Nat} (p q : Part n) : Part.le q (Part.join p q) :=
  fun x y h => reach_mono _ (Nat.zero_le n) x y (by simp [reach, h])

theorem Part.join_le {n : Nat} {p q r : Part n} (hp : Part.le p r) (hq : Part.le q r) :
    Part.le (Part.join p q) r := by
  intro x y h
  have hgen : ∀ k x y, reach (fun a b => p.rel a b || q.rel a b) k x y = true → r.rel x y = true := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      simp only [reach, Bool.or_eq_true] at hab
      cases hab with
      | inl hpa => exact hp a b hpa
      | inr hqa => exact hq a b hqa
    | succ m ih =>
      intro a b hab
      rw [reach_step_iff] at hab
      cases hab with
      | inl hm => exact ih a b hm
      | inr hz =>
        rcases hz with ⟨z, haz, hzb⟩
        have h1 := ih a z haz
        simp only [Bool.or_eq_true] at hzb
        have h2 := hzb.elim (hp z b) (hq z b)
        exact r.trans a z b h1 h2
  exact hgen n x y h

/-- Merging two equivalence classes [a]_p and [b]_p in partition p. -/
def Part.merge {n : Nat} (p : Part n) (a b : Fin n) : Part n where
  rel x y := p.rel x y || (p.rel x a && p.rel y b) || (p.rel x b && p.rel y a)
  refl x := by simp [p.refl x]
  symm x y h := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (p.symm x y h1))
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
  trans x y z hxy hyz := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hxy hyz ⊢
    rcases hxy with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> rcases hyz with (h3 | ⟨h3, h4⟩) | ⟨h3, h4⟩
    · exact Or.inl (Or.inl (p.trans x y z h1 h3))
    · exact Or.inl (Or.inr ⟨p.trans x y a h1 h3, h4⟩)
    · exact Or.inr ⟨p.trans x y b h1 h3, h4⟩
    · exact Or.inl (Or.inr ⟨h1, p.trans z y b (p.symm y z h3) h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h4⟩)
    · exact Or.inl (Or.inl (p.trans x a z h1 (p.symm z a h4)))
    · exact Or.inr ⟨h1, p.trans z y a (p.symm y z h3) h2⟩
    · exact Or.inl (Or.inl (p.trans x b z h1 (p.symm z b h4)))
    · exact Or.inr ⟨h1, h4⟩

/-- Covering relation in Π_n: q is obtained from p by merging two distinct classes [a]_p and [b]_p. -/
def Part.cov {n : Nat} (p q : Part n) : Prop :=
  ∃ a b : Fin n, p.rel a b = false ∧ q = Part.merge p a b

theorem Part.cov_le {n : Nat} {p q : Part n} (h : Part.cov p q) : Part.le p q := by
  rcases h with ⟨a, b, _, rfl⟩
  intro x y hxy; simp [Part.merge, hxy]

theorem Part.cov_ne {n : Nat} {p q : Part n} (h : Part.cov p q) : p ≠ q := by
  rcases h with ⟨a, b, hab, rfl⟩
  intro heq
  have : (Part.merge p a b).rel a b = true := by simp [Part.merge, p.refl]
  rw [← heq, hab] at this
  exact Bool.noConfusion this

theorem Part.merge_le_of_rel {n : Nat} {p r : Part n} {a b : Fin n}
    (hpr : Part.le p r) (hab : r.rel a b = true) : Part.le (Part.merge p a b) r := by
  intro x y hxy
  simp only [Part.merge, Bool.or_eq_true, Bool.and_eq_true] at hxy
  rcases hxy with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact hpr x y h1
  · exact r.trans x a y (hpr x a h1) (r.trans a b y hab (r.symm y b (hpr y b h2)))
  · exact r.trans x b y (hpr x b h1) (r.trans b a y (r.symm a b hab) (r.symm y a (hpr y a h2)))

theorem Part.cov_between {n : Nat} {p q x : Part n}
    (hcov : Part.cov p q) (hpx : Part.le p x) (hxq : Part.le x q) : x = p ∨ x = q := by
  rcases hcov with ⟨a, b, _, rfl⟩
  cases hab : x.rel a b with
  | true =>
    right
    apply Part.ext; intro u v
    cases hxu : x.rel u v with
    | true => exact (hxq u v hxu).symm
    | false =>
      cases hqu : (Part.merge p a b).rel u v with
      | false => rfl
      | true =>
        have := Part.merge_le_of_rel hpx hab u v hqu
        rw [hxu] at this; exact Bool.noConfusion this
  | false =>
    left
    apply Part.ext; intro u v
    cases hxu : x.rel u v with
    | false =>
      cases hpu : p.rel u v with
      | false => rfl
      | true =>
        have := hpx u v hpu
        rw [hxu] at this; exact Bool.noConfusion this
    | true =>
      have hq := hxq u v hxu
      simp only [Part.merge, Bool.or_eq_true, Bool.and_eq_true] at hq
      rcases hq with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact h1.symm
      · exfalso
        have hax : x.rel a b = true :=
          x.trans a u b (x.symm u a (hpx u a h1)) (x.trans u v b hxu (hpx v b h2))
        rw [hab] at hax; exact Bool.noConfusion hax
      · exfalso
        have hax : x.rel a b = true :=
          x.trans a v b (x.symm v a (hpx v a h2)) (x.trans v u b (x.symm u v hxu) (hpx u b h1))
        rw [hab] at hax; exact Bool.noConfusion hax

/-- Upper semimodularity of the partition lattice Π_n (12-line direct proof!). -/
theorem Part.semimod_left {n : Nat} {p q₁ q₂ : Part n}
    (h₁ : Part.cov p q₁) (h₂ : Part.cov p q₂) (hne : q₁ ≠ q₂) :
    Part.cov q₁ (Part.join q₁ q₂) := by
  rcases h₂ with ⟨a, b, hab_p, rfl⟩
  have hab_q1 : q₁.rel a b = false := by
    cases h : q₁.rel a b with
    | false => rfl
    | true =>
      exfalso
      have hle : Part.le (Part.merge p a b) q₁ := Part.merge_le_of_rel (Part.cov_le h₁) h
      cases Part.cov_between h₁ (Part.cov_le ⟨a, b, hab_p, rfl⟩) hle with
      | inl heq => exact Part.cov_ne ⟨a, b, hab_p, rfl⟩ heq.symm
      | inr heq => exact hne heq.symm
  refine ⟨a, b, hab_q1, ?_⟩
  apply Part.ext; intro x y
  have h1 : Part.le (Part.join q₁ (Part.merge p a b)) (Part.merge q₁ a b) :=
    Part.join_le
      (fun u v huv => by simp [Part.merge, huv])
      (Part.merge_le_of_rel (fun u v huv => by simp [Part.merge, Part.cov_le h₁ u v huv])
        (by simp [Part.merge, q₁.refl]))
  have h2 : Part.le (Part.merge q₁ a b) (Part.join q₁ (Part.merge p a b)) :=
    Part.merge_le_of_rel (Part.le_join_left q₁ _)
      (Part.le_join_right q₁ _ a b (by simp [Part.merge, p.refl]))
  cases hj : (Part.join q₁ (Part.merge p a b)).rel x y with
  | true => exact (h1 x y hj).symm
  | false =>
    cases hm : (Part.merge q₁ a b).rel x y with
    | false => rfl
    | true =>
      have := h2 x y hm
      rw [hj] at this; exact Bool.noConfusion this

/-- The partition lattice Π_n as an instance of SemimodularLattice. -/
def PartLattice (n : Nat) : SemimodularLattice (Part n) where
  le := Part.le
  join := Part.join
  cov := Part.cov
  decEq := Part.decEq
  decLe := Part.decLe
  le_refl p x y h := h
  le_trans h1 h2 x y h := h2 x y (h1 x y h)
  le_antisymm := fun {p q} h1 h2 => Part.ext (fun x y => by
    cases hp : p.rel x y <;> cases hq : q.rel x y
    · rfl
    · have := h2 x y hq; rw [hp] at this; exact Bool.noConfusion this
    · have := h1 x y hp; rw [hq] at this; exact Bool.noConfusion this
    · rfl)
  le_join_left := Part.le_join_left
  le_join_right := Part.le_join_right
  join_le := Part.join_le
  cov_le := Part.cov_le
  cov_ne := Part.cov_ne
  cov_between := Part.cov_between
  semimod := fun {p q₁ q₂} h1 h2 hne => by
    refine ⟨Part.semimod_left h1 h2 hne, ?_⟩
    have hcomm : Part.join q₁ q₂ = Part.join q₂ q₁ :=
      Part.ext (fun x y => by
        have h1' : Part.le (Part.join q₁ q₂) (Part.join q₂ q₁) :=
          Part.join_le (Part.le_join_right q₂ q₁) (Part.le_join_left q₂ q₁)
        have h2' : Part.le (Part.join q₂ q₁) (Part.join q₁ q₂) :=
          Part.join_le (Part.le_join_right q₁ q₂) (Part.le_join_left q₁ q₂)
        cases ha : (Part.join q₁ q₂).rel x y <;> cases hb : (Part.join q₂ q₁).rel x y
        · rfl
        · have := h2' x y hb; rw [ha] at this; exact Bool.noConfusion this
        · have := h1' x y ha; rw [hb] at this; exact Bool.noConfusion this
        · rfl)
    rw [hcomm]
    exact Part.semimod_left h2 h1 (Ne.symm hne)

/-- Bottom (discrete) partition of Fin n: every element is a singleton. -/
def Part.bot (n : Nat) : Part n where
  rel x y := x == y
  refl x := beq_self_eq_true x
  symm x y h := by rw [beq_iff_eq] at h ⊢; exact h.symm
  trans x y z h1 h2 := by rw [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2

/-- Top (indiscrete) partition of Fin n: all elements in one block. -/
def Part.top (n : Nat) : Part n where
  rel _ _ := true
  refl _ := rfl
  symm _ _ _ := rfl
  trans _ _ _ _ _ := rfl

end PartLatticeMod

/-! ## Part 3: Non-Ultrametric RNNI_n via Join-Closed Cherry-Pair Invariant on Π_{2n} -/

open PartLatticeMod in
/-- The cherry-pair invariant on Π_{2n} characterizing the image Φ(RNNI_n) ⊆ RNNIu_{2n}.
    For every taxon i ∈ Fin n, either its two sentinel leaves (2i, 2i+1) are merged
    (meaning taxon i has already been sampled), or BOTH 2i and 2i+1 are isolated singletons
    (meaning taxon i has not yet been sampled). -/
def CherryInv (n : Nat) (p : Part (2 * n)) : Prop :=
  ∀ i : Fin n,
    p.rel ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = true ∨
    ((∀ x : Fin (2 * n), p.rel ⟨2 * i.val, by omega⟩ x = true → x.val = 2 * i.val) ∧
     (∀ x : Fin (2 * n), p.rel ⟨2 * i.val + 1, by omega⟩ x = true → x.val = 2 * i.val + 1))

open PartLatticeMod in
/-- Key Lemma: CherryInv n is CLOSED under lattice join in Π_{2n}! -/
theorem cherryInv_join (n : Nat) (p q : Part (2 * n))
    (hp : CherryInv n p) (hq : CherryInv n q) :
    CherryInv n (Part.join p q) := by
  intro i
  cases hp i with
  | inl hp_ab =>
    exact Or.inl (Part.le_join_left p q _ _ hp_ab)
  | inr hp_iso =>
    cases hq i with
    | inl hq_ab =>
      exact Or.inl (Part.le_join_right p q _ _ hq_ab)
    | inr hq_iso =>
      right
      -- Both 2i and 2i+1 are isolated in both p and q, hence isolated in p ∨ q!
      have hiso : ∀ (a : Fin (2 * n)),
          (∀ x, p.rel a x = true → x.val = a.val) →
          (∀ x, q.rel a x = true → x.val = a.val) →
          ∀ k x, reach (fun u v => p.rel u v || q.rel u v) k a x = true → x.val = a.val := by
        intro a hpa hqa k
        induction k with
        | zero =>
          intro x h
          simp only [reach, Bool.or_eq_true] at h
          exact h.elim (hpa x) (hqa x)
        | succ m ih =>
          intro x h
          rw [reach_step_iff] at h
          cases h with
          | inl hm => exact ih x hm
          | inr hz =>
            rcases hz with ⟨z, haz, hzx⟩
            have hza : z = a := Fin.ext (ih z haz)
            rw [hza] at hzx
            simp only [Bool.or_eq_true] at hzx
            exact hzx.elim (hpa x) (hqa x)
      exact ⟨hiso _ hp_iso.1 hq_iso.1 (2 * n), hiso _ hp_iso.2 hq_iso.2 (2 * n)⟩

/-! ## Part 4: Exact Distance Decomposition for DtT_m and DtTu_m -/

/-- Absolute difference |a - b| on Nat. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  simp [natDist]

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist; split <;> split <;> omega

theorem natDist_one (a : Nat) (ha : 1 ≤ a) : natDist a 1 = a - 1 := by
  unfold natDist; split <;> omega

theorem natDist_one_left (a : Nat) (ha : 1 ≤ a) : natDist 1 a = a - 1 := by
  rw [natDist_symm]; exact natDist_one a ha

theorem natDist_step (a b c : Nat) (h : b = a + 1 ∨ a = b + 1) :
    natDist a c ≤ natDist b c + 1 := by
  unfold natDist
  rcases h with rfl | rfl <;> split <;> split <;> omega

/-- Finite sum over Fin M. -/
def sumFin : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => f ⟨M, Nat.lt_succ_self M⟩ + sumFin M (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩)

theorem sumFin_le_sumFin : ∀ {M : Nat} {f g : Fin M → Nat},
    (∀ i, f i ≤ g i) → sumFin M f ≤ sumFin M g
  | 0, _, _, _ => Nat.zero_le 0
  | M + 1, f, g, h => by
    simp only [sumFin]
    have h1 := h ⟨M, Nat.lt_succ_self M⟩
    have h2 := sumFin_le_sumFin (M := M) (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩)
    omega

theorem sumFin_add : ∀ {M : Nat} (f g : Fin M → Nat),
    sumFin M (fun i => f i + g i) = sumFin M f + sumFin M g
  | 0, _, _ => rfl
  | M + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (M := M)]
    omega

theorem sumFin_zero : ∀ {M : Nat}, sumFin M (fun _ => 0) = 0
  | 0 => rfl
  | M + 1 => by simp [sumFin, sumFin_zero]

theorem sumFin_update_inc : ∀ {M : Nat} (f : Fin M → Nat) (k : Fin M),
    sumFin M (fun i => if i = k then f i + 1 else f i) = sumFin M f + 1
  | 0, _, k => Fin.elim0 k
  | M + 1, f, k => by
    simp only [sumFin]
    by_cases hk : k.val = M
    · have hkeq : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hk
      subst hkeq
      simp only [ite_true]
      have hrest : (fun i : Fin M => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩
          then f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ + 1
          else f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩) =
          (fun i : Fin M => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩) := by
        funext i
        have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ : Fin (M + 1)) ≠ ⟨M, Nat.lt_succ_self M⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      rw [hrest]; omega
    · have hne : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ k := fun h => hk (congrArg Fin.val h).symm
      simp only [hne, ite_false]
      let k' : Fin M := ⟨k.val, by omega⟩
      have hrest : (fun i : Fin M => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ : Fin (M + 1)) = k
          then f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ + 1
          else f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩) =
          (fun i : Fin M => if i = k' then f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ + 1
                            else f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩) := by
        funext i
        by_cases hi : i = k'
        · subst hi
          have heq : (⟨k'.val, Nat.lt_trans k'.isLt (Nat.lt_succ_self M)⟩ : Fin (M + 1)) = k := Fin.ext rfl
          simp [heq]
        · have hne' : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self M)⟩ : Fin (M + 1)) ≠ k := by
            intro h; apply hi
            have hv : i.val = k.val := congrArg Fin.val h
            exact Fin.ext hv
          simp [hi, hne']
      rw [hrest, sumFin_update_inc (M := M) _ k']
      omega

section DtTTheory

variable {α : Type} (L : SemimodularLattice α)

/-- A discrete time-tree state over a maximal chain of length N in L with interval lengths in [1, m]. -/
structure DtTState (N m : Nat) where
  chain : MaxChain L N
  lens : Fin (N - 1) → Nat
  len_ge : ∀ k : Fin (N - 1), 1 ≤ lens k
  len_le : ∀ k : Fin (N - 1), lens k ≤ m

theorem DtTState.ext {N m : Nat} {s₁ s₂ : DtTState L N m}
    (hc : s₁.chain = s₂.chain) (hl : ∀ k, s₁.lens k = s₂.lens k) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [DtTState.mk.injEq]
  exact ⟨hc, funext hl⟩

/-- A single move in DtT_m: either a length move on interval k (changing lens k by ±1),
    or a chain move (NNI or rank swap) on interval k (ONLY permitted when lens k = 1). -/
inductive DtTStep (Inv : α → Prop) {N m : Nat} : DtTState L N m → DtTState L N m → Prop where
  | lengthMove {s₁ s₂ : DtTState L N m} (k : Fin (N - 1))
      (hinv : ∀ i, Inv (s₁.chain.at_ i))
      (hchain : s₁.chain = s₂.chain)
      (hpm : s₂.lens k = s₁.lens k + 1 ∨ s₁.lens k = s₂.lens k + 1)
      (hother : ∀ j : Fin (N - 1), j ≠ k → s₁.lens j = s₂.lens j) :
      DtTStep Inv s₁ s₂
  | chainMove {s₁ s₂ : DtTState L N m} (k : Fin (N - 1))
      (hinv₁ : ∀ i, Inv (s₁.chain.at_ i))
      (hinv₂ : ∀ i, Inv (s₂.chain.at_ i))
      (hlen1 : s₁.lens k = 1)
      (hlens : s₁.lens = s₂.lens)
      (hstep : ChainStep L s₁.chain s₂.chain (k.val + 1)) :
      DtTStep Inv s₁ s₂

/-- A valid path of length d in DtT_m. -/
inductive DtTPath (Inv : α → Prop) {N m : Nat} : DtTState L N m → DtTState L N m → Nat → Prop where
  | nil (s : DtTState L N m) (hinv : ∀ i, Inv (s.chain.at_ i)) : DtTPath Inv s s 0
  | cons {s₁ s₂ s₃ : DtTState L N m} {d : Nat}
      (hstep : DtTStep L Inv s₁ s₂)
      (hrest : DtTPath Inv s₂ s₃ d) : DtTPath Inv s₁ s₃ (d + 1)

theorem DtTPath.trans {Inv : α → Prop} {N m : Nat} {s₁ s₂ s₃ : DtTState L N m} {d₁ d₂ : Nat}
    (p₁ : DtTPath L Inv s₁ s₂ d₁) (p₂ : DtTPath L Inv s₂ s₃ d₂) :
    DtTPath L Inv s₁ s₃ (d₁ + d₂) := by
  induction p₁ with
  | nil _ _ => simpa using p₂
  | cons hstep _ ih =>
    rw [Nat.succ_add]
    exact DtTPath.cons hstep (ih p₂)

/-- Exact per-interval length contribution L_k in the DtT_m distance formula. -/
def intervalCost {N m : Nat} (s₁ s₂ : DtTState L N m) (k : Fin (N - 1)) : Nat :=
  @ite _ (s₁.chain.at_ ⟨k.val + 1, by omega⟩ = s₂.chain.at_ ⟨k.val + 1, by omega⟩) (L.decEq _ _)
    (natDist (s₁.lens k) (s₂.lens k))
    ((s₁.lens k - 1) + (s₂.lens k - 1))

/-- Exact closed-form distance in DtT_m. -/
def dttExactDist {N m : Nat} (s₁ s₂ : DtTState L N m)
    (hbot : s₁.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = s₂.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : s₁.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = s₂.chain.at_ ⟨N, Nat.lt_succ_self N⟩) : Nat :=
  findPathLen L s₁.chain s₂.chain hbot htop + sumFin (N - 1) (intervalCost L s₁ s₂)

/-- Decompose any DtTPath of length d into its chain moves and per-interval length moves. -/
theorem dttPath_decompose {Inv : α → Prop} {N m : Nat} {s₁ s₂ : DtTState L N m} {d : Nat}
    (p : DtTPath L Inv s₁ s₂ d) :
    ∃ (cMoves : Nat) (lMoves : Fin (N - 1) → Nat),
      d = cMoves + sumFin (N - 1) lMoves ∧
      ChainPath L Inv s₁.chain s₂.chain cMoves ∧
      (∀ k : Fin (N - 1), natDist (s₁.lens k) (s₂.lens k) ≤ lMoves k) ∧
      (∀ k : Fin (N - 1),
        s₁.chain.at_ ⟨k.val + 1, by omega⟩ ≠ s₂.chain.at_ ⟨k.val + 1, by omega⟩ →
        (s₁.lens k - 1) + (s₂.lens k - 1) ≤ lMoves k) := by
  induction p with
  | nil s hinv =>
    refine ⟨0, fun _ => 0, by simp [sumFin_zero], ChainPath.nil s.chain hinv, ?_, ?_⟩
    · intro k; rw [natDist_self]; exact Nat.zero_le 0
    · intro k hne; exact absurd rfl hne
  | cons hstep hrest ih =>
    rename_i u₁ u₂ u₃ d'
    rcases ih with ⟨cM, lM, hd, hcp, hdist, hdiff⟩
    cases hstep with
    | lengthMove k0 hinv hchain hpm hother =>
      refine ⟨cM, fun j => if j = k0 then lM j + 1 else lM j, ?_, ?_, ?_, ?_⟩
      · rw [sumFin_update_inc]; omega
      · rw [hchain]; exact hcp
      · intro j
        by_cases hjk : j = k0
        · subst hjk
          simp only [ite_true]
          have h1 := natDist_step (u₁.lens j) (u₂.lens j) (u₃.lens j) hpm
          have h2 := hdist j
          omega
        · simp only [hjk, ite_false]
          rw [hother j hjk]
          exact hdist j
      · intro j hne
        rw [hchain] at hne
        by_cases hjk : j = k0
        · subst hjk
          simp only [ite_true]
          have h2 := hdiff j hne
          have hge1 := u₁.len_ge j
          have hge2 := u₂.len_ge j
          rcases hpm with hpm | hpm <;> omega
        · simp only [hjk, ite_false]
          rw [hother j hjk]
          exact hdiff j hne
    | chainMove k0 hinv₁ _ hlen1 hlens hcs =>
      refine ⟨cM + 1, lM, by omega, ChainPath.cons hinv₁ hcs hcp, ?_, ?_⟩
      · intro j; rw [hlens]; exact hdist j
      · intro j hne
        by_cases hjk : j = k0
        · subst hjk
          have h2 := hdist j
          rw [← hlens, hlen1, natDist_one_left _ (u₃.len_ge j)] at h2
          omega
        · have heq_j : u₁.chain.at_ ⟨j.val + 1, by omega⟩ = u₂.chain.at_ ⟨j.val + 1, by omega⟩ :=
            hcs.2.2.2 ⟨j.val + 1, by omega⟩ (by
              intro heq; apply hjk; exact Fin.ext (by dsimp at heq; omega))
          rw [heq_j] at hne
          rw [hlens]
          exact hdiff j hne

/-- Lower Bound Theorem for DtT_m: EVERY valid path of length d has d ≥ dttExactDist. -/
theorem dtt_lower_bound {Inv : α → Prop} {N m : Nat} {s₁ s₂ : DtTState L N m} {d : Nat}
    (p : DtTPath L Inv s₁ s₂ d)
    (hbot : s₁.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = s₂.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : s₁.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = s₂.chain.at_ ⟨N, Nat.lt_succ_self N⟩) :
    dttExactDist L s₁ s₂ hbot htop ≤ d := by
  rcases dttPath_decompose L p with ⟨cM, lM, hd, hcp, hdist, hdiff⟩
  have hc := findPathLen_lower_bound L hcp hbot htop
  have hl : sumFin (N - 1) (intervalCost L s₁ s₂) ≤ sumFin (N - 1) lM := by
    apply sumFin_le_sumFin
    intro k
    unfold intervalCost
    split
    · exact hdist k
    · next hne => exact hdiff k hne
  unfold dttExactDist
  omega

/-- Helper: update a single interval length k0 to target value v (1 ≤ v ≤ m) in natDist (lens k0) v steps. -/
def updateLen {N m : Nat} (s : DtTState L N m) (k0 : Fin (N - 1)) (v : Nat)
    (hv1 : 1 ≤ v) (hvm : v ≤ m) : DtTState L N m where
  chain := s.chain
  lens j := if j = k0 then v else s.lens j
  len_ge j := by split; exact hv1; exact s.len_ge j
  len_le j := by split; exact hvm; exact s.len_le j

theorem dttPath_adjust_single {Inv : α → Prop} {N m : Nat} (s : DtTState L N m)
    (hinv : ∀ i, Inv (s.chain.at_ i)) (k0 : Fin (N - 1)) (v : Nat)
    (hv1 : 1 ≤ v) (hvm : v ≤ m) :
    DtTPath L Inv s (updateLen L s k0 v hv1 hvm) (natDist (s.lens k0) v) := by
  -- Induction on d = natDist (s.lens k0) v
  generalize hd : natDist (s.lens k0) v = d
  induction d generalizing s with
  | zero =>
    have heq : s.lens k0 = v := by unfold natDist at hd; split at hd <;> omega
    have hst : s = updateLen L s k0 v hv1 hvm :=
      DtTState.ext L rfl (fun j => by
        simp only [updateLen]
        by_cases hj : j = k0
        · subst hj; simp [heq]
        · simp [hj])
    rw [← hst]
    exact DtTPath.nil s hinv
  | succ d' ih =>
    by_cases hlt : s.lens k0 < v
    · let s' := updateLen L s k0 (s.lens k0 + 1) (by have := s.len_ge k0; omega) (by omega)
      have hstep : DtTStep L Inv s s' :=
        DtTStep.lengthMove k0 hinv rfl (Or.inl (by simp [s', updateLen]))
          (fun j hj => by simp [s', updateLen, hj])
      have hd' : natDist (s'.lens k0) v = d' := by
        simp only [s', updateLen, ite_true, natDist] at hd ⊢
        split at hd <;> split <;> omega
      have hupd : updateLen L s' k0 v hv1 hvm = updateLen L s k0 v hv1 hvm :=
        DtTState.ext L rfl (fun j => by
          simp only [s', updateLen]; split <;> rfl)
      have hrest := ih s' hinv hd'
      rw [hupd] at hrest
      exact DtTPath.cons hstep hrest
    · have hgt : v < s.lens k0 := by unfold natDist at hd; split at hd <;> omega
      let s' := updateLen L s k0 (s.lens k0 - 1) (by omega) (by have := s.len_le k0; omega)
      have hstep : DtTStep L Inv s s' :=
        DtTStep.lengthMove k0 hinv rfl (Or.inr (by simp [s', updateLen]; omega))
          (fun j hj => by simp [s', updateLen, hj])
      have hd' : natDist (s'.lens k0) v = d' := by
        simp only [s', updateLen, ite_true, natDist] at hd ⊢
        split at hd <;> split <;> omega
      have hupd : updateLen L s' k0 v hv1 hvm = updateLen L s k0 v hv1 hvm :=
        DtTState.ext L rfl (fun j => by
          simp only [s', updateLen]; split <;> rfl)
      have hrest := ih s' hinv hd'
      rw [hupd] at hrest
      exact DtTPath.cons hstep hrest

/-- Adjust ALL interval lengths from s.lens to target lens f in sumFin (N - 1) (fun k => natDist (s.lens k) (f k)) steps. -/
theorem dttPath_adjust_all {Inv : α → Prop} {N m : Nat}
    (c : MaxChain L N) (hinv : ∀ i, Inv (c.at_ i))
    (f₁ f₂ : Fin (N - 1) → Nat)
    (hf1_ge : ∀ k, 1 ≤ f₁ k) (hf1_le : ∀ k, f₁ k ≤ m)
    (hf2_ge : ∀ k, 1 ≤ f₂ k) (hf2_le : ∀ k, f₂ k ≤ m) :
    DtTPath L Inv ⟨c, f₁, hf1_ge, hf1_le⟩ ⟨c, f₂, hf2_ge, hf2_le⟩
      (sumFin (N - 1) (fun k => natDist (f₁ k) (f₂ k))) := by
  -- Adjust prefix 0 .. r - 1 by induction on r ≤ N - 1
  have haux : ∀ (r : Nat) (hr : r ≤ N - 1),
      DtTPath L Inv
        ⟨c, fun k => if k.val < r then f₁ k else f₂ k,
            fun k => by split; exact hf1_ge k; exact hf2_ge k,
            fun k => by split; exact hf1_le k; exact hf2_le k⟩
        ⟨c, f₂, hf2_ge, hf2_le⟩
        (sumFin r (fun k => natDist (f₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩)
                                    (f₂ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩))) := by
    intro r
    induction r with
    | zero =>
      intro _
      have heq : (⟨c, fun k => if k.val < 0 then f₁ k else f₂ k, _, _⟩ : DtTState L N m) =
                 ⟨c, f₂, hf2_ge, hf2_le⟩ :=
        DtTState.ext L rfl (fun k => by simp)
      rw [heq]; exact DtTPath.nil _ hinv
    | succ r' ih =>
      intro hr
      let k0 : Fin (N - 1) := ⟨r', by omega⟩
      let s0 : DtTState L N m :=
        ⟨c, fun k => if k.val < r' + 1 then f₁ k else f₂ k,
            fun k => by split; exact hf1_ge k; exact hf2_ge k,
            fun k => by split; exact hf1_le k; exact hf2_le k⟩
      have hp1 := dttPath_adjust_single L s0 hinv k0 (f₂ k0) (hf2_ge k0) (hf2_le k0)
      have hmid : updateLen L s0 k0 (f₂ k0) (hf2_ge k0) (hf2_le k0) =
                  ⟨c, fun k => if k.val < r' then f₁ k else f₂ k,
                      fun k => by split; exact hf1_ge k; exact hf2_ge k,
                      fun k => by split; exact hf1_le k; exact hf2_le k⟩ := by
        refine DtTState.ext L rfl (fun j => ?_)
        simp only [updateLen, s0]
        by_cases hj : j = k0
        · subst hj; simp [k0]
        · have hne : j.val ≠ r' := fun h => hj (Fin.ext h)
          simp only [hj, ite_false]
          by_cases hlt : j.val < r'
          · have hlt1 : j.val < r' + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ (j.val < r' + 1) := by omega
            simp [hlt, hlt1]
      have hd1 : natDist (s0.lens k0) (f₂ k0) = natDist (f₁ k0) (f₂ k0) := by
        simp [s0, k0]
      rw [hmid, hd1] at hp1
      have hp2 := ih (by omega)
      exact hp1.trans L hp2
  have hfull := haux (N - 1) (Nat.le_refl _)
  have hstart : (⟨c, fun k => if k.val < N - 1 then f₁ k else f₂ k,
                    fun k => by split; exact hf1_ge k; exact hf2_ge k,
                    fun k => by split; exact hf1_le k; exact hf2_le k⟩ : DtTState L N m) =
                ⟨c, f₁, hf1_ge, hf1_le⟩ :=
    DtTState.ext L rfl (fun k => by simp [k.isLt])
  rw [hstart] at hfull
  exact hfull

/-- Lift a ChainPathAvoid into DtTPath when every non-avoided interval has length 1. -/
theorem lift_chainPathAvoid {Inv : α → Prop} {Avoid : Nat → Prop} {N m : Nat}
    {c₁ c₂ : MaxChain L N} {d : Nat}
    (p : ChainPathAvoid L Inv Avoid c₁ c₂ d)
    (hinv₂ : ∀ i, Inv (c₂.at_ i))
    (f : Fin (N - 1) → Nat) (hf_ge : ∀ k, 1 ≤ f k) (hf_le : ∀ k, f k ≤ m)
    (hlen1 : ∀ k : Fin (N - 1), ¬ Avoid (k.val + 1) → f k = 1) :
    DtTPath L Inv ⟨c₁, f, hf_ge, hf_le⟩ ⟨c₂, f, hf_ge, hf_le⟩ d := by
  induction p with
  | nil c hinv => exact DtTPath.nil _ hinv
  | cons hinv hstep havoid hrest ih =>
    rename_i x y z k d'
    have hinv_y : ∀ i, Inv (y.at_ i) := by
      cases hrest with
      | nil _ h => exact h
      | cons h _ _ _ => exact h
    let k0 : Fin (N - 1) := ⟨k - 1, by have := hstep.1; have := hstep.2.1; omega⟩
    have hk0_eq : k0.val + 1 = k := by dsimp [k0]; have := hstep.1; omega
    have hstep' : DtTStep L Inv ⟨x, f, hf_ge, hf_le⟩ ⟨y, f, hf_ge, hf_le⟩ :=
      DtTStep.chainMove k0 hinv hinv_y
        (hlen1 k0 (by rw [hk0_eq]; exact havoid))
        rfl
        (by rw [hk0_eq]; exact hstep)
    exact DtTPath.cons hstep' (ih hinv₂)

/-- Achievability Theorem for DtT_m:
    For ANY join-closed invariant Inv and ANY two states s₁, s₂ in DtT_m (with same bot/top),
    there exists an explicit valid DtTPath of length EXACTLY dttExactDist L s₁ s₂! -/
theorem dtt_achievable {Inv : α → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y))
    {N m : Nat} (s₁ s₂ : DtTState L N m)
    (hbot : s₁.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = s₂.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : s₁.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = s₂.chain.at_ ⟨N, Nat.lt_succ_self N⟩)
    (hinv₁ : ∀ i, Inv (s₁.chain.at_ i)) (hinv₂ : ∀ i, Inv (s₂.chain.at_ i)) :
    DtTPath L Inv s₁ s₂ (dttExactDist L s₁ s₂ hbot htop) := by
  -- Define intermediate length vector fMid: 1 where s₁.chain (k+1) ≠ s₂.chain (k+1), else s₁.lens k
  let fMid : Fin (N - 1) → Nat := fun k =>
    @ite _ (s₁.chain.at_ ⟨k.val + 1, by omega⟩ = s₂.chain.at_ ⟨k.val + 1, by omega⟩) (L.decEq _ _)
      (s₁.lens k) 1
  have hfMid_ge : ∀ k, 1 ≤ fMid k := fun k => by
    dsimp [fMid]; split; exact s₁.len_ge k; exact Nat.le_refl 1
  have hfMid_le : ∀ k, fMid k ≤ m := fun k => by
    dsimp [fMid]; split; exact s₁.len_le k; exact Nat.le_trans (s₁.len_ge k) (s₁.len_le k)
  -- Phase 1: s₁ -> (s₁.chain, fMid)
  have hp1 := dttPath_adjust_all L s₁.chain hinv₁ s₁.lens fMid s₁.len_ge s₁.len_le hfMid_ge hfMid_le
  -- Phase 2: (s₁.chain, fMid) -> (s₂.chain, fMid) via FindPath avoiding fixed indices
  have hfp := findPath_achievable L hjoin s₁.chain s₂.chain hbot htop hinv₁ hinv₂
  have hp2 := lift_chainPathAvoid L hfp hinv₂ fMid hfMid_ge hfMid_le (by
    intro k hnot
    dsimp [fMid]
    split
    · next heq => exact absurd ⟨by omega, heq⟩ hnot
    · rfl)
  -- Phase 3: (s₂.chain, fMid) -> s₂
  have hp3 := dttPath_adjust_all L s₂.chain hinv₂ fMid s₂.lens hfMid_ge hfMid_le s₂.len_ge s₂.len_le
  have hcomb := (hp1.trans L hp2).trans L hp3
  -- Show total length = dttExactDist L s₁ s₂ hbot htop
  have hlen_eq :
      sumFin (N - 1) (fun k => natDist (s₁.lens k) (fMid k)) +
      findPathLen L s₁.chain s₂.chain hbot htop +
      sumFin (N - 1) (fun k => natDist (fMid k) (s₂.lens k)) =
      dttExactDist L s₁ s₂ hbot htop := by
    unfold dttExactDist
    have hsum :
        sumFin (N - 1) (fun k => natDist (s₁.lens k) (fMid k)) +
        sumFin (N - 1) (fun k => natDist (fMid k) (s₂.lens k)) =
        sumFin (N - 1) (intervalCost L s₁ s₂) := by
      rw [← sumFin_add]
      congr 1; funext k
      dsimp only [fMid, intervalCost]
      split
      · rw [natDist_self, Nat.zero_add]
      · rw [natDist_one _ (s₁.len_ge k), natDist_one_left _ (s₂.len_ge k)]
    omega
  rw [hlen_eq] at hcomb
  exact hcomb

/-- Exact Distance Theorem for DtT_m over ANY join-closed sublattice of ANY upper semimodular lattice! -/
theorem dtt_exact_distance {Inv : α → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y))
    {N m : Nat} (s₁ s₂ : DtTState L N m)
    (hbot : s₁.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = s₂.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : s₁.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = s₂.chain.at_ ⟨N, Nat.lt_succ_self N⟩)
    (hinv₁ : ∀ i, Inv (s₁.chain.at_ i)) (hinv₂ : ∀ i, Inv (s₂.chain.at_ i)) :
    DtTPath L Inv s₁ s₂ (dttExactDist L s₁ s₂ hbot htop) ∧
    ∀ d, DtTPath L Inv s₁ s₂ d → dttExactDist L s₁ s₂ hbot htop ≤ d :=
  ⟨dtt_achievable L hjoin s₁ s₂ hbot htop hinv₁ hinv₂,
   fun _ p => dtt_lower_bound L p hbot htop⟩

/-! ### Ultrametric DtTu_m with Extra Bottom Event Interval (Leaf Time 0 to Rank 1) -/

/-- A discrete ultrametric time-tree state in DtTu_m:
    a DtTState over Π_n plus the bottom event interval length len0 ∈ [1, m]
    between the contemporaneous leaves (time 0) and the rank-1 internal node. -/
structure DtTuState (N m : Nat) where
  core : DtTState L N m
  len0 : Nat
  len0_ge : 1 ≤ len0
  len0_le : len0 ≤ m

inductive DtTuStep (Inv : α → Prop) {N m : Nat} : DtTuState L N m → DtTuState L N m → Prop where
  | coreMove {u₁ u₂ : DtTuState L N m}
      (hcore : DtTStep L Inv u₁.core u₂.core)
      (hlen0 : u₁.len0 = u₂.len0) : DtTuStep Inv u₁ u₂
  | bottomMove {u₁ u₂ : DtTuState L N m}
      (hinv : ∀ i, Inv (u₁.core.chain.at_ i))
      (hcore : u₁.core = u₂.core)
      (hpm : u₂.len0 = u₁.len0 + 1 ∨ u₁.len0 = u₂.len0 + 1) : DtTuStep Inv u₁ u₂

inductive DtTuPath (Inv : α → Prop) {N m : Nat} : DtTuState L N m → DtTuState L N m → Nat → Prop where
  | nil (u : DtTuState L N m) (hinv : ∀ i, Inv (u.core.chain.at_ i)) : DtTuPath Inv u u 0
  | cons {u₁ u₂ u₃ : DtTuState L N m} {d : Nat}
      (hstep : DtTuStep L Inv u₁ u₂)
      (hrest : DtTuPath Inv u₂ u₃ d) : DtTuPath Inv u₁ u₃ (d + 1)

theorem DtTuPath.trans {Inv : α → Prop} {N m : Nat} {u₁ u₂ u₃ : DtTuState L N m} {d₁ d₂ : Nat}
    (p₁ : DtTuPath L Inv u₁ u₂ d₁) (p₂ : DtTuPath L Inv u₂ u₃ d₂) :
    DtTuPath L Inv u₁ u₃ (d₁ + d₂) := by
  induction p₁ with
  | nil _ _ => simpa using p₂
  | cons hstep _ ih => rw [Nat.succ_add]; exact DtTuPath.cons hstep (ih p₂)

def dttuExactDist {N m : Nat} (u₁ u₂ : DtTuState L N m)
    (hbot : u₁.core.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = u₂.core.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : u₁.core.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = u₂.core.chain.at_ ⟨N, Nat.lt_succ_self N⟩) : Nat :=
  dttExactDist L u₁.core u₂.core hbot htop + natDist u₁.len0 u₂.len0

theorem dttu_decompose {Inv : α → Prop} {N m : Nat} {u₁ u₂ : DtTuState L N m} {d : Nat}
    (p : DtTuPath L Inv u₁ u₂ d) :
    ∃ d1 d2, d = d1 + d2 ∧ DtTPath L Inv u₁.core u₂.core d1 ∧ natDist u₁.len0 u₂.len0 ≤ d2 := by
  induction p with
  | nil u hinv => exact ⟨0, 0, rfl, DtTPath.nil u.core hinv, by rw [natDist_self]; exact Nat.zero_le 0⟩
  | cons hstep hrest ih =>
    rename_i v₁ v₂ v₃ d'
    rcases ih with ⟨d1, d2, hd, hp, h0⟩
    cases hstep with
    | coreMove hcore hlen0 =>
      exact ⟨d1 + 1, d2, by omega, DtTPath.cons hcore hp, by rw [hlen0]; exact h0⟩
    | bottomMove _ hcore hpm =>
      have hstep0 := natDist_step v₁.len0 v₂.len0 v₃.len0 hpm
      exact ⟨d1, d2 + 1, by omega, by rw [hcore]; exact hp, by omega⟩

theorem dttu_lower_bound {Inv : α → Prop} {N m : Nat} {u₁ u₂ : DtTuState L N m} {d : Nat}
    (p : DtTuPath L Inv u₁ u₂ d)
    (hbot : u₁.core.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = u₂.core.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : u₁.core.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = u₂.core.chain.at_ ⟨N, Nat.lt_succ_self N⟩) :
    dttuExactDist L u₁ u₂ hbot htop ≤ d := by
  rcases dttu_decompose L p with ⟨d1, d2, hd, hp, h0⟩
  have hc := dtt_lower_bound L hp hbot htop
  unfold dttuExactDist
  omega

theorem dttu_adjust_bottom {Inv : α → Prop} {N m : Nat}
    (s : DtTState L N m) (hinv : ∀ i, Inv (s.chain.at_ i))
    (a b : Nat) (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    DtTuPath L Inv ⟨s, a, ha1, ham⟩ ⟨s, b, hb1, hbm⟩ (natDist a b) := by
  generalize hd : natDist a b = d
  induction d generalizing a with
  | zero =>
    have heq : a = b := by unfold natDist at hd; split at hd <;> omega
    subst heq; exact DtTuPath.nil _ hinv
  | succ d' ih =>
    by_cases hlt : a < b
    · have hstep : DtTuStep L Inv ⟨s, a, ha1, ham⟩ ⟨s, a + 1, by omega, by omega⟩ :=
        DtTuStep.bottomMove hinv rfl (Or.inl rfl)
      have hd' : natDist (a + 1) b = d' := by
        unfold natDist at hd ⊢; split at hd <;> split <;> omega
      exact DtTuPath.cons hstep (ih (a + 1) (by omega) (by omega) hd')
    · have hgt : b < a := by unfold natDist at hd; split at hd <;> omega
      have hstep : DtTuStep L Inv ⟨s, a, ha1, ham⟩ ⟨s, a - 1, by omega, by omega⟩ :=
        DtTuStep.bottomMove hinv rfl (Or.inr (by dsimp; omega))
      have hd' : natDist (a - 1) b = d' := by
        unfold natDist at hd ⊢; split at hd <;> split <;> omega
      exact DtTuPath.cons hstep (ih (a - 1) (by omega) (by omega) hd')

theorem dttu_lift_core {Inv : α → Prop} {N m : Nat}
    {s₁ s₂ : DtTState L N m} {d : Nat} (p : DtTPath L Inv s₁ s₂ d)
    (a : Nat) (ha1 : 1 ≤ a) (ham : a ≤ m) :
    DtTuPath L Inv ⟨s₁, a, ha1, ham⟩ ⟨s₂, a, ha1, ham⟩ d := by
  induction p with
  | nil s hinv => exact DtTuPath.nil _ hinv
  | cons hstep _ ih =>
    exact DtTuPath.cons
      (DtTuStep.coreMove (u₁ := ⟨_, a, ha1, ham⟩) (u₂ := ⟨_, a, ha1, ham⟩) hstep rfl) ih

theorem dttu_exact_distance {Inv : α → Prop}
    (hjoin : ∀ x y, Inv x → Inv y → Inv (L.join x y))
    {N m : Nat} (u₁ u₂ : DtTuState L N m)
    (hbot : u₁.core.chain.at_ ⟨0, Nat.zero_lt_succ N⟩ = u₂.core.chain.at_ ⟨0, Nat.zero_lt_succ N⟩)
    (htop : u₁.core.chain.at_ ⟨N, Nat.lt_succ_self N⟩ = u₂.core.chain.at_ ⟨N, Nat.lt_succ_self N⟩)
    (hinv₁ : ∀ i, Inv (u₁.core.chain.at_ i)) (hinv₂ : ∀ i, Inv (u₂.core.chain.at_ i)) :
    DtTuPath L Inv u₁ u₂ (dttuExactDist L u₁ u₂ hbot htop) ∧
    ∀ d, DtTuPath L Inv u₁ u₂ d → dttuExactDist L u₁ u₂ hbot htop ≤ d := by
  refine ⟨?_, fun _ p => dttu_lower_bound L p hbot htop⟩
  have hp1 := dttu_lift_core L (dtt_achievable L hjoin u₁.core u₂.core hbot htop hinv₁ hinv₂)
    u₁.len0 u₁.len0_ge u₁.len0_le
  have hp2 := dttu_adjust_bottom L u₂.core hinv₂ u₁.len0 u₂.len0 u₁.len0_ge u₁.len0_le u₂.len0_ge u₂.len0_le
  exact hp1.trans L hp2

end DtTTheory

/-! ## Part 5: Complete Resolution of Problem 1 for All Four Graphs of Gavryushkin-Whidden-Matsen (2018) -/

open PartLatticeMod

/-- 1. RNNIu_n (ultrametric ranked trees on n leaves, maximal chains of length n - 1 in Π_n):
       Exact distance equals lattice FindPath length, bounded by (n-1)(n-2)/2 = O(n^2). -/
theorem rnniu_exact_distance (n : Nat) (T R : MaxChain (PartLattice n) (n - 1))
    (hbot : T.at_ ⟨0, Nat.zero_lt_succ _⟩ = R.at_ ⟨0, Nat.zero_lt_succ _⟩)
    (htop : T.at_ ⟨n - 1, Nat.lt_succ_self _⟩ = R.at_ ⟨n - 1, Nat.lt_succ_self _⟩) :
    ChainPath (PartLattice n) (fun _ => True) T R (findPathLen (PartLattice n) T R hbot htop) ∧
    (∀ d, ChainPath (PartLattice n) (fun _ => True) T R d →
      findPathLen (PartLattice n) T R hbot htop ≤ d) ∧
    2 * findPathLen (PartLattice n) T R hbot htop ≤ (n - 1) * (n - 1 - 1) :=
  let h := semimodular_findpath_exact (PartLattice n) (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) T R hbot htop (fun _ => trivial) (fun _ => trivial)
  ⟨h.1, h.2, findPathLen_le_quad (PartLattice n) T R hbot htop⟩

/-- 2. RNNI_n (non-ultrametric / serially sampled ranked trees on n leaves):
       Embedded isometrically into RNNIu_{2n} via the join-closed CherryInv n sublattice of Π_{2n}.
       Exact distance equals lattice FindPath length on Π_{2n}, bounded by (2n-1)(2n-2)/2 = O(n^2). -/
theorem rnni_nonultrametric_exact_distance (n : Nat)
    (T R : MaxChain (PartLattice (2 * n)) (2 * n - 1))
    (hbot : T.at_ ⟨0, Nat.zero_lt_succ _⟩ = R.at_ ⟨0, Nat.zero_lt_succ _⟩)
    (htop : T.at_ ⟨2 * n - 1, Nat.lt_succ_self _⟩ = R.at_ ⟨2 * n - 1, Nat.lt_succ_self _⟩)
    (hT : ∀ i, CherryInv n (T.at_ i)) (hR : ∀ i, CherryInv n (R.at_ i)) :
    ChainPath (PartLattice (2 * n)) (CherryInv n) T R
      (findPathLen (PartLattice (2 * n)) T R hbot htop) ∧
    (∀ d, ChainPath (PartLattice (2 * n)) (CherryInv n) T R d →
      findPathLen (PartLattice (2 * n)) T R hbot htop ≤ d) ∧
    2 * findPathLen (PartLattice (2 * n)) T R hbot htop ≤ (2 * n - 1) * (2 * n - 1 - 1) :=
  let h := semimodular_findpath_exact (PartLattice (2 * n)) (Inv := CherryInv n)
    (cherryInv_join n) T R hbot htop hT hR
  ⟨h.1, h.2, findPathLen_le_quad (PartLattice (2 * n)) T R hbot htop⟩

/-- 3. DtTu_m (ultrametric discrete time-trees on n leaves with event interval lengths in [1, m]):
       Exact closed-form polynomial-time distance formula d_{RNNIu}(T, R) + |l_0 - l'_0| + ∑ L_k. -/
theorem dttu_exact_distance_thm (n m : Nat)
    (u₁ u₂ : DtTuState (PartLattice n) (n - 1) m)
    (hbot : u₁.core.chain.at_ ⟨0, Nat.zero_lt_succ _⟩ = u₂.core.chain.at_ ⟨0, Nat.zero_lt_succ _⟩)
    (htop : u₁.core.chain.at_ ⟨n - 1, Nat.lt_succ_self _⟩ = u₂.core.chain.at_ ⟨n - 1, Nat.lt_succ_self _⟩) :
    DtTuPath (PartLattice n) (fun _ => True) u₁ u₂
      (dttuExactDist (PartLattice n) u₁ u₂ hbot htop) ∧
    ∀ d, DtTuPath (PartLattice n) (fun _ => True) u₁ u₂ d →
      dttuExactDist (PartLattice n) u₁ u₂ hbot htop ≤ d :=
  dttu_exact_distance (PartLattice n) (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) u₁ u₂ hbot htop (fun _ => trivial) (fun _ => trivial)

/-- 4. DtT_m (non-ultrametric discrete time-trees on n leaves with event interval lengths in [1, m]):
       Exact closed-form polynomial-time distance formula d_{RNNI}(T, R) + ∑_{k=1}^{2n-2} L_k. -/
theorem dtt_exact_distance_thm (n m : Nat)
    (s₁ s₂ : DtTState (PartLattice (2 * n)) (2 * n - 1) m)
    (hbot : s₁.chain.at_ ⟨0, Nat.zero_lt_succ _⟩ = s₂.chain.at_ ⟨0, Nat.zero_lt_succ _⟩)
    (htop : s₁.chain.at_ ⟨2 * n - 1, Nat.lt_succ_self _⟩ = s₂.chain.at_ ⟨2 * n - 1, Nat.lt_succ_self _⟩)
    (h₁ : ∀ i, CherryInv n (s₁.chain.at_ i)) (h₂ : ∀ i, CherryInv n (s₂.chain.at_ i)) :
    DtTPath (PartLattice (2 * n)) (CherryInv n) s₁ s₂
      (dttExactDist (PartLattice (2 * n)) s₁ s₂ hbot htop) ∧
    ∀ d, DtTPath (PartLattice (2 * n)) (CherryInv n) s₁ s₂ d →
      dttExactDist (PartLattice (2 * n)) s₁ s₂ hbot htop ≤ d :=
  dtt_exact_distance (PartLattice (2 * n)) (Inv := CherryInv n)
    (cherryInv_join n) s₁ s₂ hbot htop h₁ h₂

end DiscreteTimeTrees

#print axioms DiscreteTimeTrees.semimodular_findpath_exact
#print axioms DiscreteTimeTrees.rnniu_exact_distance
#print axioms DiscreteTimeTrees.rnni_nonultrametric_exact_distance
#print axioms DiscreteTimeTrees.dttu_exact_distance_thm
#print axioms DiscreteTimeTrees.dtt_exact_distance_thm

