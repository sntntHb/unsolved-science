/-
  Resolution of Open Question 18 (10th Open Question) of arXiv:2008.11168
  (Arno Pauly, "An update on Weihrauch complexity, and some open questions", 2020),
  originally posed by Hugo Nobrega and Arno Pauly (LMCS 15(3):11, 2019, Section 4.1).

  Main Result:
  There exist two explicit total Baire-class-1 (finite-mind-change) functions
  f1, f2 : Baire -> Baire and a single computable Player I strategy tau in the
  (id_Baire, id_Baire)-Wadge game such that:
    1. tau is a winning strategy for Player I in the Wadge game for f1,
    2. tau is a winning strategy for Player I in the Wadge game for f2,
    3. Disc(f1) = {0^n 1 0^infty | n >= 1} and Disc(f2) = {0^n 2 0^infty | n >= 1},
       which are completely disjoint.

  Consequently, no function (computable, continuous, or arbitrary set-theoretic)
  can extract a point of discontinuity (or a Nobrega-Pauly discontinuity witness)
  of f from a Player I winning strategy alone, even restricted to Baire-class-1
  functions. In the Weihrauch lattice (W; 0, 1, top), DiscPoint is unrealizable
  (Weihrauch degree top) and in particular not computable.

  Standalone pure Lean 4.36.0 (Init-only, zero external imports, standard axioms only).
-/

namespace DiscPointResolution

/-! ## 1. Baire Space, Continuity, and Discontinuity Witnesses -/

abbrev Baire := Nat -> Nat

def AgreesBefore (k : Nat) (x z : Baire) : Prop :=
  ∀ i, i < k -> z i = x i

def ContinuousAt (f : Baire -> Baire) (x : Baire) : Prop :=
  ∀ m, ∃ k, ∀ z, AgreesBefore k x z -> ∀ j, j < m -> f z j = f x j

def DiscontinuousAt (f : Baire -> Baire) (x : Baire) : Prop :=
  ¬ ContinuousAt f x

/-- Nobrega-Pauly discontinuity witness: a sequence (x_n), a point x, and a
    finite prefix pref of f(x) such that for all n, x_n agrees with x on < n
    and pref is not a prefix of f(x_n). -/
structure DiscWitness where
  seq  : Nat -> Baire
  pt   : Baire
  pref : List Nat

def IsPrefix (pref : List Nat) (y : Baire) : Prop :=
  ∀ i (h : i < pref.length), pref[i] = y i

def IsDiscWitness (f : Baire -> Baire) (w : DiscWitness) : Prop :=
  IsPrefix w.pref (f w.pt) ∧
  ∀ n, AgreesBefore n w.pt (w.seq n) ∧ ¬ IsPrefix w.pref (f (w.seq n))

theorem isDiscWitness_implies_discontinuousAt (f : Baire -> Baire) (w : DiscWitness)
    (hw : IsDiscWitness f w) : DiscontinuousAt f w.pt := by
  intro hcont
  rcases hcont w.pref.length with ⟨k, hk⟩
  rcases hw with ⟨hpref, hseq⟩
  rcases hseq k with ⟨hagree, hnotpref⟩
  apply hnotpref
  intro i hi
  rw [hpref i hi]
  exact (hk (w.seq k) hagree i hi).symm

/-! ## 2. The (id_Baire, id_Baire)-Wadge Game -/

abbrev P2Move := Option Nat

abbrev StrategyI := List P2Move -> Nat

def prefixP2 (p2 : Nat -> P2Move) : Nat -> List P2Move
  | 0 => []
  | t + 1 => prefixP2 p2 t ++ [p2 t]

theorem prefixP2_length (p2 : Nat -> P2Move) : ∀ t, (prefixP2 p2 t).length = t
  | 0 => rfl
  | t + 1 => by
      simp [prefixP2, prefixP2_length p2 t]

def playI (σ : StrategyI) (p2 : Nat -> P2Move) : Baire :=
  fun t => σ (prefixP2 p2 t)

/-- Player II's move sequence p2 outputs y : Baire iff the non-pass moves of p2
    occur at a strictly increasing sequence of rounds r 0 < r 1 < ... and equal y. -/
def Outputs (p2 : Nat -> P2Move) (y : Baire) : Prop :=
  ∃ r : Nat -> Nat,
    (∀ a b, a < b -> r a < r b) ∧
    (∀ k, p2 (r k) = some (y k)) ∧
    (∀ t d, p2 t = some d -> ∃ k, r k = t)

def WinsII (f : Baire -> Baire) (σ : StrategyI) (p2 : Nat -> P2Move) : Prop :=
  Outputs p2 (f (playI σ p2))

def WinningStrategyI (f : Baire -> Baire) (σ : StrategyI) : Prop :=
  ∀ p2, ¬ WinsII f σ p2

/-! ## 3. Baire-Class-1 (Eventually-Stabilizing Computable Limit) Predicate -/

def IsBaireClass1 (f : Baire -> Baire) : Prop :=
  ∃ approx : Baire -> Nat -> Baire,
    (∀ s x z, AgreesBefore s x z -> approx z s = approx x s) ∧
    (∀ z, ∃ S, ∀ s, S ≤ s -> approx z s = f z)

/-! ## 4. Explicit Counterexample Functions f1 and f2 -/

def stepSeq (a b k : Nat) : Baire :=
  fun i => if i < k then a else b

def MatchesPattern (c : Nat) (z : Baire) (n j : Nat) : Prop :=
  1 ≤ n ∧
  (∀ i, i < n -> z i = 0) ∧
  z n = c ∧
  (∀ i, i < j -> z (n + 1 + i) = 0) ∧
  z (n + 1 + j) = 1

theorem matchesPattern_unique_n {c : Nat} (hc : c ≠ 0) {z : Baire} {n1 j1 n2 j2 : Nat}
    (h1 : MatchesPattern c z n1 j1) (h2 : MatchesPattern c z n2 j2) : n1 = n2 := by
  rcases h1 with ⟨_, hz1, hc1, _, _⟩
  rcases h2 with ⟨_, hz2, hc2, _, _⟩
  by_cases hlt : n1 < n2
  · have := hz2 n1 hlt
    rw [hc1] at this
    exact absurd this hc
  · by_cases hgt : n2 < n1
    · have := hz1 n2 hgt
      rw [hc2] at this
      exact absurd this hc
    · omega

open Classical in
noncomputable def makeF (c a b : Nat) (z : Baire) : Baire :=
  if h : ∃ n, ∃ j, MatchesPattern c z n j then
    stepSeq a b (Classical.choose h + 1)
  else
    fun _ => a

theorem makeF_of_matches {c a b : Nat} (hc : c ≠ 0) {z : Baire} {n j : Nat}
    (hm : MatchesPattern c z n j) :
    makeF c a b z = stepSeq a b (n + 1) := by
  have hex : ∃ n', ∃ j', MatchesPattern c z n' j' := ⟨n, j, hm⟩
  unfold makeF
  simp only [hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨j', hm'⟩
  have hneq : Classical.choose hex = n := matchesPattern_unique_n hc hm' hm
  rw [hneq]

theorem makeF_of_not_matches {c a b : Nat} {z : Baire}
    (hnm : ¬ ∃ n j, MatchesPattern c z n j) :
    makeF c a b z = fun _ => a := by
  unfold makeF
  simp only [hnm, ↓reduceDIte]

noncomputable def f1 : Baire -> Baire := makeF 1 0 1
noncomputable def f2 : Baire -> Baire := makeF 2 1 0

/-! ### 4.1 Computable Stagewise Approximation Proving Baire Class 1 -/

/-- Find the least index < bound where z i ≠ 0. -/
def firstNonZeroAux (z : Baire) (idx : Nat) : Nat -> Option Nat
  | 0 => none
  | rem + 1 =>
      if z idx != 0 then some idx
      else firstNonZeroAux z (idx + 1) rem

theorem firstNonZeroAux_eq_some {z : Baire} :
    ∀ (rem idx n : Nat),
      firstNonZeroAux z idx rem = some n ->
      idx ≤ n ∧ n < idx + rem ∧ z n ≠ 0 ∧ (∀ i, idx ≤ i -> i < n -> z i = 0)
  | 0, idx, n, h => by simp [firstNonZeroAux] at h
  | rem + 1, idx, n, h => by
      simp only [firstNonZeroAux] at h
      by_cases hz : z idx = 0
      · have hne : (z idx != 0) = false := by simp [hz]
        rw [hne] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases firstNonZeroAux_eq_some rem (idx + 1) n h with ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, ?_⟩
        intro i hi1 hi2
        by_cases heq : i = idx
        · rw [heq]; exact hz
        · exact h4 i (by omega) hi2
      · have hne : (z idx != 0) = true := by simp [hz]
        rw [hne] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨Nat.le_refl _, by omega, hz, ?_⟩
        intro i hi1 hi2
        omega

theorem firstNonZeroAux_eq_none {z : Baire} :
    ∀ (rem idx : Nat),
      firstNonZeroAux z idx rem = none ->
      ∀ i, idx ≤ i -> i < idx + rem -> z i = 0
  | 0, idx, _, i, hi1, hi2 => by omega
  | rem + 1, idx, h, i, hi1, hi2 => by
      simp only [firstNonZeroAux] at h
      by_cases hz : z idx = 0
      · have hne : (z idx != 0) = false := by simp [hz]
        rw [hne] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases heq : i = idx
        · rw [heq]; exact hz
        · exact firstNonZeroAux_eq_none rem (idx + 1) h i (by omega) (by omega)
      · have hne : (z idx != 0) = true := by simp [hz]
        rw [hne] at h
        simp at h

theorem firstNonZeroAux_congr {x z : Baire} :
    ∀ (rem idx : Nat),
      (∀ i, idx ≤ i -> i < idx + rem -> z i = x i) ->
      firstNonZeroAux z idx rem = firstNonZeroAux x idx rem
  | 0, _, _ => rfl
  | rem + 1, idx, hag => by
      simp only [firstNonZeroAux]
      have h0 : z idx = x idx := hag idx (Nat.le_refl _) (by omega)
      rw [h0]
      by_cases hne : (x idx != 0) = true
      · simp [hne]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact firstNonZeroAux_congr rem (idx + 1) (fun i h1 h2 => hag i (by omega) (by omega))

def approxF (c a b : Nat) (z : Baire) (s : Nat) : Baire :=
  match firstNonZeroAux z 0 s with
  | none => fun _ => a
  | some n =>
      if 1 ≤ n && z n == c then
        match firstNonZeroAux z (n + 1) (s - (n + 1)) with
        | some m => if z m == 1 then stepSeq a b (n + 1) else fun _ => a
        | none => fun _ => a
      else fun _ => a

theorem approxF_agrees {c a b s : Nat} {x z : Baire} (hag : AgreesBefore s x z) :
    approxF c a b z s = approxF c a b x s := by
  unfold approxF
  have h1 : firstNonZeroAux z 0 s = firstNonZeroAux x 0 s :=
    firstNonZeroAux_congr s 0 (fun i _ hi => hag i (by omega))
  rw [h1]
  cases hfn : firstNonZeroAux x 0 s with
  | none => rfl
  | some n =>
      dsimp only
      rcases firstNonZeroAux_eq_some s 0 n hfn with ⟨_, hlt, _, _⟩
      have hzn : z n = x n := hag n (by omega)
      rw [hzn]
      by_cases hcond : (1 ≤ n && x n == c) = true
      · simp only [hcond, ↓reduceIte]
        have h2 : firstNonZeroAux z (n + 1) (s - (n + 1)) =
                  firstNonZeroAux x (n + 1) (s - (n + 1)) :=
          firstNonZeroAux_congr (s - (n + 1)) (n + 1) (fun i _ hi => hag i (by omega))
        rw [h2]
        cases hfn2 : firstNonZeroAux x (n + 1) (s - (n + 1)) with
        | none => rfl
        | some m =>
            dsimp only
            rcases firstNonZeroAux_eq_some (s - (n + 1)) (n + 1) m hfn2 with ⟨_, hlt2, _, _⟩
            have hzm : z m = x m := hag m (by omega)
            rw [hzm]
      · simp [hcond]

theorem makeF_baire1 {c a b : Nat} (hc : c ≠ 0) : IsBaireClass1 (makeF c a b) := by
  refine ⟨approxF c a b, ?_, ?_⟩
  · intro s x z hag
    exact approxF_agrees hag
  · intro z
    by_cases hpat : ∃ n j, MatchesPattern c z n j
    · rcases hpat with ⟨n, j, hm⟩
      refine ⟨n + 1 + j + 1, ?_⟩
      intro s hs
      rw [makeF_of_matches hc hm]
      rcases hm with ⟨hn1, hzeros1, hzc, hzeros2, hz1⟩
      unfold approxF
      cases hfn : firstNonZeroAux z 0 s with
      | none =>
          have := firstNonZeroAux_eq_none s 0 hfn n (Nat.zero_le _) (by omega)
          rw [hzc] at this
          exact absurd this hc
      | some n' =>
          dsimp only
          rcases firstNonZeroAux_eq_some s 0 n' hfn with ⟨_, _, hzn', hle'⟩
          have hn_eq : n' = n := by
            by_cases hlt : n' < n
            · exact absurd (hzeros1 n' hlt) hzn'
            · by_cases hgt : n < n'
              · have := hle' n (Nat.zero_le _) hgt
                rw [hzc] at this
                exact absurd this hc
              · omega
          subst n'
          have hcond : (1 ≤ n && z n == c) = true := by
            simp [hn1, hzc]
          simp only [hcond, ↓reduceIte]
          cases hfn2 : firstNonZeroAux z (n + 1) (s - (n + 1)) with
          | none =>
              have := firstNonZeroAux_eq_none (s - (n + 1)) (n + 1) hfn2 (n + 1 + j)
                (by omega) (by omega)
              rw [hz1] at this
              exact absurd this (by decide)
          | some m =>
              dsimp only
              rcases firstNonZeroAux_eq_some (s - (n + 1)) (n + 1) m hfn2 with ⟨hm1, _, hzm, hle2⟩
              have hm_eq : m = n + 1 + j := by
                by_cases hlt : m < n + 1 + j
                · have := hzeros2 (m - (n + 1)) (by omega)
                  have hidx : n + 1 + (m - (n + 1)) = m := by omega
                  rw [hidx] at this
                  exact absurd this hzm
                · by_cases hgt : n + 1 + j < m
                  · have := hle2 (n + 1 + j) (by omega) hgt
                    rw [hz1] at this
                    exact absurd this (by decide)
                  · omega
              subst m
              simp [hz1]
    · -- No pattern match: approxF stabilizes at fun _ => a
      refine ⟨0, ?_⟩
      intro s _
      rw [makeF_of_not_matches hpat]
      unfold approxF
      cases hfn : firstNonZeroAux z 0 s with
      | none => rfl
      | some n =>
          rcases firstNonZeroAux_eq_some s 0 n hfn with ⟨_, _, _, hle1⟩
          by_cases hcond : (1 ≤ n && z n == c) = true
          · simp only [hcond, ↓reduceIte]
            cases hfn2 : firstNonZeroAux z (n + 1) (s - (n + 1)) with
            | none => rfl
            | some m =>
                rcases firstNonZeroAux_eq_some (s - (n + 1)) (n + 1) m hfn2 with ⟨hm1, _, _, hle2⟩
                by_cases hzm : z m = 1
                · exfalso
                  apply hpat
                  refine ⟨n, m - (n + 1), ?_, ?_, ?_, ?_, ?_⟩
                  · simp [Bool.and_eq_true] at hcond; exact hcond.1
                  · intro i hi; exact hle1 i (Nat.zero_le _) hi
                  · simp [Bool.and_eq_true] at hcond; exact hcond.2
                  · intro i hi; exact hle2 (n + 1 + i) (by omega) (by omega)
                  · have hidx : n + 1 + (m - (n + 1)) = m := by omega
                    rw [hidx]; exact hzm
                · simp [hzm]
          · simp [hcond]

theorem f1_baire1 : IsBaireClass1 f1 := makeF_baire1 (by decide)
theorem f2_baire1 : IsBaireClass1 f2 := makeF_baire1 (by decide)

/-! ### 4.2 Exact Characterization of Discontinuity Sets of f1 and f2 -/

def IsDiscForm (c : Nat) (x : Baire) : Prop :=
  ∃ n, 1 ≤ n ∧ (∀ i, i < n -> x i = 0) ∧ x n = c ∧ (∀ j, x (n + 1 + j) = 0)

theorem least_nonzero (x : Baire) (h : ∃ n, x n ≠ 0) :
    ∃ n, x n ≠ 0 ∧ ∀ i, i < n -> x i = 0 := by
  have aux : ∀ m, (∃ k, k ≤ m ∧ x k ≠ 0) -> ∃ n, x n ≠ 0 ∧ ∀ i, i < n -> x i = 0 := by
    intro m
    induction m with
    | zero =>
        intro ⟨k, hk, hxk⟩
        have : k = 0 := by omega
        subst this
        exact ⟨0, hxk, fun i hi => by omega⟩
    | succ m ih =>
        intro ⟨k, hk, hxk⟩
        by_cases hprev : ∃ k', k' ≤ m ∧ x k' ≠ 0
        · exact ih hprev
        · refine ⟨m + 1, ?_, ?_⟩
          · have : k = m + 1 := by
              by_cases hle : k ≤ m
              · exact absurd ⟨k, hle, hxk⟩ hprev
              · omega
            rw [← this]; exact hxk
          · intro i hi
            by_cases hzi : x i = 0
            · exact hzi
            · exact absurd ⟨i, by omega, hzi⟩ hprev
  rcases h with ⟨n, hn⟩
  exact aux n ⟨n, Nat.le_refl _, hn⟩

theorem makeF_discontinuous_iff {c a b : Nat} (hc : c ≠ 0) (hab : a ≠ b) (x : Baire) :
    DiscontinuousAt (makeF c a b) x ↔ IsDiscForm c x := by
  constructor
  · intro hdisc
    by_cases hzero : ∀ i, x i = 0
    · -- x = 0^infty: f is continuous at x, contradiction
      exfalso
      apply hdisc
      intro m
      refine ⟨m, ?_⟩
      intro z hag j hj
      have hnm_x : ¬ ∃ n j', MatchesPattern c x n j' := by
        intro ⟨n, _, _, _, hxc, _, _⟩
        rw [hzero n] at hxc
        exact hc hxc.symm
      rw [makeF_of_not_matches hnm_x]
      by_cases hpat : ∃ n j', MatchesPattern c z n j'
      · rcases hpat with ⟨n, j', hm⟩
        rw [makeF_of_matches hc hm]
        rcases hm with ⟨_, _, hzc, _, _⟩
        have hnm : m ≤ n := by
          by_cases hlt : n < m
          · have := hag n hlt
            rw [hzero n, hzc] at this
            exact absurd this hc
          · omega
        unfold stepSeq
        have hjlt : j < n + 1 := by omega
        simp [hjlt]
      · rw [makeF_of_not_matches hpat]
    · have hex : ∃ n, x n ≠ 0 := by
        by_cases h : ∃ n, x n ≠ 0
        · exact h
        · exfalso
          apply hzero
          intro i
          by_cases hi : x i = 0
          · exact hi
          · exact absurd ⟨i, hi⟩ h
      rcases least_nonzero x hex with ⟨n, hxn, hzeros1⟩
      by_cases hn0 : n = 0
      · -- x(0) ≠ 0: continuous on cylinder of length 1
        exfalso
        apply hdisc
        intro m
        refine ⟨1, ?_⟩
        intro z hag j _
        have hnm_x : ¬ ∃ n' j', MatchesPattern c x n' j' := by
          intro ⟨n', _, hn'1, hz', _, _, _⟩
          have := hz' 0 (by omega)
          rw [hn0] at hxn
          exact hxn this
        have hnm_z : ¬ ∃ n' j', MatchesPattern c z n' j' := by
          intro ⟨n', _, hn'1, hz', _, _, _⟩
          have h0 := hag 0 (by decide)
          have := hz' 0 (by omega)
          rw [h0] at this
          rw [hn0] at hxn
          exact hxn this
        rw [makeF_of_not_matches hnm_x, makeF_of_not_matches hnm_z]
      · by_cases hxc : x n = c
        · by_cases htail : ∀ j, x (n + 1 + j) = 0
          · exact ⟨n, by omega, hzeros1, hxc, htail⟩
          · -- There is a least j with x (n + 1 + j) ≠ 0: locally constant!
            exfalso
            have hex2 : ∃ j, (fun j => x (n + 1 + j)) j ≠ 0 := by
              by_cases h : ∃ j, x (n + 1 + j) ≠ 0
              · exact h
              · exfalso; apply htail; intro j
                by_cases hj : x (n + 1 + j) = 0
                · exact hj
                · exact absurd ⟨j, hj⟩ h
            rcases least_nonzero (fun j => x (n + 1 + j)) hex2 with ⟨j0, hxj0, hzeros2⟩
            apply hdisc
            intro m
            refine ⟨n + 1 + j0 + 1, ?_⟩
            intro z hag j _
            by_cases hx1 : x (n + 1 + j0) = 1
            · have hmx : MatchesPattern c x n j0 :=
                ⟨by omega, hzeros1, hxc, hzeros2, hx1⟩
              have hmz : MatchesPattern c z n j0 := by
                refine ⟨by omega, ?_, ?_, ?_, ?_⟩
                · intro i hi; rw [hag i (by omega)]; exact hzeros1 i hi
                · rw [hag n (by omega)]; exact hxc
                · intro i hi; rw [hag (n + 1 + i) (by omega)]; exact hzeros2 i hi
                · rw [hag (n + 1 + j0) (by omega)]; exact hx1
              rw [makeF_of_matches hc hmx, makeF_of_matches hc hmz]
            · have hnm_x : ¬ ∃ n' j', MatchesPattern c x n' j' := by
                intro ⟨n', j', hm'⟩
                rcases hm' with ⟨_, h0', hc', h02', h1'⟩
                have hn_eq : n' = n := by
                  by_cases hlt : n' < n
                  · have := hzeros1 n' hlt; rw [hc'] at this; exact absurd this hc
                  · by_cases hgt : n < n'
                    · have := h0' n hgt; rw [hxc] at this; exact absurd this hc
                    · omega
                subst hn_eq
                have hj_eq : j' = j0 := by
                  by_cases hlt : j' < j0
                  · have := hzeros2 j' hlt; rw [h1'] at this; exact absurd this (by decide)
                  · by_cases hgt : j0 < j'
                    · exact absurd (h02' j0 hgt) hxj0
                    · omega
                subst hj_eq
                exact hx1 h1'
              have hnm_z : ¬ ∃ n' j', MatchesPattern c z n' j' := by
                intro ⟨n', j', hm'⟩
                rcases hm' with ⟨_, h0', hc', h02', h1'⟩
                have hn_eq : n' = n := by
                  by_cases hlt : n' < n
                  · have := hag n' (by omega)
                    rw [hzeros1 n' hlt, hc'] at this
                    exact absurd this hc
                  · by_cases hgt : n < n'
                    · have := h0' n hgt
                      rw [hag n (by omega), hxc] at this
                      exact absurd this hc
                    · omega
                subst n'
                have hj_eq : j' = j0 := by
                  by_cases hlt : j' < j0
                  · have := hag (n + 1 + j') (by omega)
                    rw [hzeros2 j' hlt, h1'] at this
                    exact absurd this (by decide)
                  · by_cases hgt : j0 < j'
                    · have := h02' j0 hgt
                      rw [hag (n + 1 + j0) (by omega)] at this
                      exact absurd this hxj0
                    · omega
                subst j'
                rw [hag (n + 1 + j0) (by omega)] at h1'
                exact hx1 h1'
              rw [makeF_of_not_matches hnm_x, makeF_of_not_matches hnm_z]
        · -- x n ≠ c and x n ≠ 0: locally constant = const a on cylinder of length n + 1
          exfalso
          apply hdisc
          intro m
          refine ⟨n + 1, ?_⟩
          intro z hag j _
          have hnm_x : ¬ ∃ n' j', MatchesPattern c x n' j' := by
            intro ⟨n', _, _, h0', hc', _, _⟩
            by_cases hlt : n' < n
            · have := hzeros1 n' hlt; rw [hc'] at this; exact absurd this hc
            · by_cases hgt : n < n'
              · exact hxn (h0' n hgt)
              · have heq : n' = n := by omega
                rw [heq] at hc'; exact hxc hc'
          have hnm_z : ¬ ∃ n' j', MatchesPattern c z n' j' := by
            intro ⟨n', _, _, h0', hc', _, _⟩
            by_cases hlt : n' < n
            · have := hag n' (by omega); rw [hzeros1 n' hlt, hc'] at this; exact absurd this hc
            · by_cases hgt : n < n'
              · have := h0' n hgt; rw [hag n (by omega)] at this; exact hxn this
              · have heq : n' = n := by omega
                rw [heq, hag n (by omega)] at hc'; exact hxc hc'
          rw [makeF_of_not_matches hnm_x, makeF_of_not_matches hnm_z]
  · -- Converse: IsDiscForm c x -> DiscontinuousAt (makeF c a b) x
    intro ⟨n, hn1, hzeros1, hxc, htail⟩ hcont
    rcases hcont (n + 2) with ⟨k, hk⟩
    -- Build z = 0^n c 0^k 1 0^infty
    let z : Baire := fun i => if i = n + 1 + k then 1 else x i
    have hag : AgreesBefore k x z := by
      intro i hi
      dsimp [z]
      have hne : i ≠ n + 1 + k := by omega
      simp [hne]
    have hnm_x : ¬ ∃ n' j', MatchesPattern c x n' j' := by
      intro ⟨n', j', _, h0', hc', _, h1'⟩
      have hn_eq : n' = n := by
        by_cases hlt : n' < n
        · have := hzeros1 n' hlt; rw [hc'] at this; exact absurd this hc
        · by_cases hgt : n < n'
          · have := h0' n hgt; rw [hxc] at this; exact absurd this hc
          · omega
      subst hn_eq
      rw [htail j'] at h1'
      exact absurd h1' (by decide)
    have hmz : MatchesPattern c z n k := by
      refine ⟨hn1, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp [z]
        have hne : i ≠ n + 1 + k := by omega
        simp [hne, hzeros1 i hi]
      · dsimp [z]
        have hne : n ≠ n + 1 + k := by omega
        simp [hne, hxc]
      · intro i hi
        dsimp [z]
        have hne : i ≠ k := by omega
        simp [hne, htail i]
      · dsimp [z]
        simp
    have hfz := makeF_of_matches (a := a) (b := b) hc hmz
    have hfx := makeF_of_not_matches (c := c) (a := a) (b := b) hnm_x
    have heq := hk z hag (n + 1) (by omega)
    rw [hfz, hfx] at heq
    unfold stepSeq at heq
    have hnotlt : ¬ (n + 1 < n + 1) := Nat.lt_irrefl _
    simp [hnotlt] at heq
    exact hab heq.symm

theorem f1_discontinuous_iff (x : Baire) : DiscontinuousAt f1 x ↔ IsDiscForm 1 x :=
  makeF_discontinuous_iff (by decide) (by decide) x

theorem f2_discontinuous_iff (x : Baire) : DiscontinuousAt f2 x ↔ IsDiscForm 2 x :=
  makeF_discontinuous_iff (by decide) (by decide) x

theorem disc_f1_f2_disjoint (x : Baire) : ¬ (DiscontinuousAt f1 x ∧ DiscontinuousAt f2 x) := by
  intro ⟨h1, h2⟩
  rw [f1_discontinuous_iff] at h1
  rw [f2_discontinuous_iff] at h2
  rcases h1 with ⟨n1, _, hz1, hx1, _⟩
  rcases h2 with ⟨n2, _, hz2, hx2, _⟩
  by_cases hlt : n1 < n2
  · have := hz2 n1 hlt; rw [hx1] at this; exact absurd this (by decide)
  · by_cases hgt : n2 < n1
    · have := hz1 n2 hgt; rw [hx2] at this; exact absurd this (by decide)
    · have heq : n1 = n2 := by omega
      rw [heq] at hx1
      rw [hx1] at hx2
      exact absurd hx2 (by decide)

/-! ## 5. The Single Computable Strategy tau Winning for Both f1 and f2 -/

def firstNonNoneAux (idx : Nat) : List P2Move -> Option (Nat × Nat)
  | [] => none
  | none :: rest => firstNonNoneAux (idx + 1) rest
  | some k :: _ => some (idx, k)

def firstNonNone (h : List P2Move) : Option (Nat × Nat) :=
  firstNonNoneAux 0 h

def nonNoneVals : List P2Move -> List Nat
  | [] => []
  | none :: rest => nonNoneVals rest
  | some k :: rest => k :: nonNoneVals rest

def tau (h : List P2Move) : Nat :=
  match firstNonNone h with
  | none => 0
  | some (t0, k0) =>
      let n := t0 + 1
      if h.length == n then
        if k0 == 0 then 1
        else if k0 == 1 then 2
        else 0
      else
        let vs := nonNoneVals h
        if k0 == 0 then
          match vs[n + 1]? with
          | some 0 => 1
          | _ => 0
        else if k0 == 1 then
          match vs[n + 1]? with
          | some 1 => 1
          | _ => 0
        else 0

/-! ### 5.1 Helper Lemmas Relating prefixP2, firstNonNone, nonNoneVals, and Outputs -/

theorem firstNonNoneAux_append_none (idx : Nat) (l : List P2Move) :
    firstNonNoneAux idx (l ++ [none]) = firstNonNoneAux idx l := by
  induction l generalizing idx with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | none => exact ih (idx + 1)
      | some k => rfl

theorem firstNonNoneAux_all_none (idx : Nat) (l : List P2Move)
    (hall : ∀ x, x ∈ l -> x = none) :
    firstNonNoneAux idx l = none := by
  induction l generalizing idx with
  | nil => rfl
  | cons a rest ih =>
      have ha : a = none := hall a (List.Mem.head rest)
      subst ha
      exact ih (idx + 1) (fun x hx => hall x (List.Mem.tail none hx))

theorem firstNonNoneAux_append_some (idx : Nat) (l : List P2Move) (k : Nat)
    (hall : ∀ x, x ∈ l -> x = none) :
    firstNonNoneAux idx (l ++ [some k]) = some (idx + l.length, k) := by
  induction l generalizing idx with
  | nil => simp [firstNonNoneAux]
  | cons a rest ih =>
      have ha : a = none := hall a (List.Mem.head rest)
      subst ha
      simp only [List.cons_append, firstNonNoneAux, List.length_cons]
      have h := ih (idx + 1) (fun x hx => hall x (List.Mem.tail none hx))
      rw [h]
      congr 1
      congr 1
      omega

theorem firstNonNoneAux_append_of_some (idx : Nat) (l1 l2 : List P2Move) (p : Nat × Nat)
    (h : firstNonNoneAux idx l1 = some p) :
    firstNonNoneAux idx (l1 ++ l2) = some p := by
  induction l1 generalizing idx with
  | nil => simp [firstNonNoneAux] at h
  | cons a rest ih =>
      cases a with
      | none => exact ih (idx + 1) h
      | some k => simpa [firstNonNoneAux] using h

theorem prefixP2_mem_none {p2 : Nat -> P2Move} {t : Nat}
    (hnone : ∀ i, i < t -> p2 i = none) :
    ∀ x, x ∈ prefixP2 p2 t -> x = none := by
  induction t with
  | zero => intro x hx; cases hx
  | succ t ih =>
      intro x hx
      simp only [prefixP2, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ih (fun i hi => hnone i (by omega)) x hx
      · rw [hx]; exact hnone t (by omega)

theorem firstNonNone_prefixP2_before {p2 : Nat -> P2Move} {t0 t : Nat}
    (hnone : ∀ i, i < t0 -> p2 i = none) (ht : t ≤ t0) :
    firstNonNone (prefixP2 p2 t) = none := by
  unfold firstNonNone
  exact firstNonNoneAux_all_none 0 (prefixP2 p2 t)
    (prefixP2_mem_none (fun i hi => hnone i (by omega)))

theorem firstNonNone_prefixP2_after {p2 : Nat -> P2Move} {t0 k0 t : Nat}
    (hnone : ∀ i, i < t0 -> p2 i = none) (hsome : p2 t0 = some k0) (ht : t0 + 1 ≤ t) :
    firstNonNone (prefixP2 p2 t) = some (t0, k0) := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases heq : t = t0
      · subst heq
        unfold firstNonNone
        simp only [prefixP2, hsome]
        have h := firstNonNoneAux_append_some 0 (prefixP2 p2 t) k0 (prefixP2_mem_none hnone)
        rw [prefixP2_length] at h
        simpa using h
      · have hprev := ih (by omega)
        unfold firstNonNone at hprev ⊢
        simp only [prefixP2]
        exact firstNonNoneAux_append_of_some 0 (prefixP2 p2 t) [p2 t] (t0, k0) hprev

theorem nonNoneVals_append (l1 l2 : List P2Move) :
    nonNoneVals (l1 ++ l2) = nonNoneVals l1 ++ nonNoneVals l2 := by
  induction l1 with
  | nil => rfl
  | cons a rest ih =>
      cases a with
      | none => exact ih
      | some k => simp [nonNoneVals, ih]

theorem mono_ge (r : Nat -> Nat) (hmono : ∀ a b, a < b -> r a < r b) :
    ∀ k, r 0 + k ≤ r k
  | 0 => Nat.le_refl _
  | k + 1 => by
      have ih := mono_ge r hmono k
      have hlt := hmono k (k + 1) (by omega)
      omega

theorem nonNoneVals_prefixP2_eq (p2 : Nat -> P2Move) (y : Baire) (r : Nat -> Nat)
    (hmono : ∀ a b, a < b -> r a < r b)
    (hval : ∀ k, p2 (r k) = some (y k))
    (honly : ∀ t d, p2 t = some d -> ∃ k, r k = t) :
    ∀ t, ∃ m,
      nonNoneVals (prefixP2 p2 t) = List.ofFn (fun i : Fin m => y i.val) ∧
      (∀ k, k < m -> r k < t) ∧
      (∀ k, m ≤ k -> t ≤ r k) := by
  intro t
  induction t with
  | zero =>
      refine ⟨0, rfl, ?_, ?_⟩
      · intro k hk; omega
      · intro k _; exact Nat.zero_le _
  | succ t ih =>
      rcases ih with ⟨m, hlist, hlt, hge⟩
      simp only [prefixP2, nonNoneVals_append, hlist]
      cases hp : p2 t with
      | none =>
          refine ⟨m, ?_, ?_, ?_⟩
          · simp [nonNoneVals]
          · intro k hk; have := hlt k hk; omega
          · intro k hk
            have htk := hge k hk
            by_cases heq : t = r k
            · rw [heq, hval k] at hp
              cases hp
            · omega
      | some d =>
          rcases honly t d hp with ⟨k0, hrk0⟩
          have hk0_eq : k0 = m := by
            by_cases h1 : k0 < m
            · have := hlt k0 h1; omega
            · by_cases h2 : m < k0
              · have := hmono m k0 h2
                have := hge m (Nat.le_refl m)
                omega
              · omega
          subst k0
          have hd_eq : d = y m := by
            rw [← hrk0, hval m] at hp
            injection hp with hd
            exact hd.symm
          subst d
          refine ⟨m + 1, ?_, ?_, ?_⟩
          · simp only [nonNoneVals]
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi1
              simp only [List.getElem_ofFn]
              by_cases him : i < m
              · rw [List.getElem_append_left (by simp [him])]
                simp
              · have hieq : i = m := by omega
                subst i
                rw [List.getElem_append_right (by simp)]
                simp
          · intro k hk
            by_cases hkm : k < m
            · have := hlt k hkm; omega
            · have hkeq : k = m := by omega
              subst k; omega
          · intro k hk
            have := hmono m k (by omega)
            omega

theorem getElem?_nonNoneVals_le {p2 : Nat -> P2Move} {y : Baire} {r : Nat -> Nat}
    (hmono : ∀ a b, a < b -> r a < r b)
    (hval : ∀ k, p2 (r k) = some (y k))
    (honly : ∀ t d, p2 t = some d -> ∃ k, r k = t)
    {k t : Nat} (ht : t ≤ r k) :
    (nonNoneVals (prefixP2 p2 t))[k]? = none := by
  rcases nonNoneVals_prefixP2_eq p2 y r hmono hval honly t with ⟨m, hlist, hlt, _⟩
  rw [hlist]
  have hmk : m ≤ k := by
    by_cases hkm : k < m
    · have := hlt k hkm; omega
    · omega
  rw [List.getElem?_eq_none]
  simp [hmk]

theorem getElem?_nonNoneVals_gt {p2 : Nat -> P2Move} {y : Baire} {r : Nat -> Nat}
    (hmono : ∀ a b, a < b -> r a < r b)
    (hval : ∀ k, p2 (r k) = some (y k))
    (honly : ∀ t d, p2 t = some d -> ∃ k, r k = t)
    {k t : Nat} (ht : r k < t) :
    (nonNoneVals (prefixP2 p2 t))[k]? = some (y k) := by
  rcases nonNoneVals_prefixP2_eq p2 y r hmono hval honly t with ⟨m, hlist, _, hge⟩
  rw [hlist]
  have hkm : k < m := by
    by_cases hmk : m ≤ k
    · have := hge k hmk; omega
    · omega
  simp [hkm]

/-! ### 5.2 Proof that tau Wins Both G_cont(f1) and G_cont(f2) -/

theorem tau_wins_f1 : WinningStrategyI f1 tau := by
  intro p2 ⟨r, hmono, hval, honly⟩
  let x := playI tau p2
  let y := f1 x
  let t0 := r 0
  let k0 := y 0
  let n := t0 + 1
  have hnone0 : ∀ i, i < t0 -> p2 i = none := by
    intro i hi
    cases hp : p2 i with
    | none => rfl
    | some d =>
        rcases honly i d hp with ⟨k, hrk⟩
        by_cases hk0 : k = 0
        · subst hk0; omega
        · have := hmono 0 k (by omega); omega
  have hsome0 : p2 t0 = some k0 := hval 0
  have hzeros_pre : ∀ i, i < n -> x i = 0 := by
    intro i hi
    dsimp [x, playI, tau]
    rw [firstNonNone_prefixP2_before hnone0 (by omega)]
  have hxn : x n = (if k0 == 0 then 1 else if k0 == 1 then 2 else 0) := by
    dsimp [x, playI, tau]
    rw [firstNonNone_prefixP2_after hnone0 hsome0 (Nat.le_refl n)]
    simp [prefixP2_length, n]
  by_cases hk0_0 : k0 = 0
  · -- Case k0 = 0: x n = 1; compare y (n + 1) with f1 x (n + 1)
    have hxn1 : x n = 1 := by simp [hk0_0] at hxn; exact hxn
    have hrn1_gt : n < r (n + 1) := by
      have := mono_ge r hmono (n + 1)
      omega
    have hmid_zero : ∀ t, n < t -> t ≤ r (n + 1) -> x t = 0 := by
      intro t ht1 ht2
      dsimp [x, playI, tau]
      rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
      have hlen : (prefixP2 p2 t).length ≠ n := by rw [prefixP2_length]; omega
      have hget := getElem?_nonNoneVals_le hmono hval honly ht2
      simp [hlen, hk0_0, hget, n]
    by_cases hyn1 : y (n + 1) = 0
    · -- y (n + 1) = 0 -> x (r (n + 1) + 1) = 1 -> MatchesPattern 1 x n (r (n + 1) - n)
      have hx_hit : x (r (n + 1) + 1) = 1 := by
        dsimp [x, playI, tau]
        rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
        have hlen : (prefixP2 p2 (r (n + 1) + 1)).length ≠ n := by
          rw [prefixP2_length]; omega
        have hget := getElem?_nonNoneVals_gt hmono hval honly (k := n + 1) (t := r (n + 1) + 1) (by omega)
        have hyn1' : f1 (playI tau p2) (t0 + 1 + 1) = 0 := hyn1
        simp [hlen, hk0_0, hget, hyn1', n]
      have hmx : MatchesPattern 1 x n (r (n + 1) - n) := by
        refine ⟨by omega, hzeros_pre, hxn1, ?_, ?_⟩
        · intro i hi
          exact hmid_zero (n + 1 + i) (by omega) (by omega)
        · have hidx : n + 1 + (r (n + 1) - n) = r (n + 1) + 1 := by omega
          rw [hidx]; exact hx_hit
      have hfx : f1 x = stepSeq 0 1 (n + 1) := makeF_of_matches (by decide) hmx
      have hy_val : y (n + 1) = 1 := by
        dsimp [y]
        rw [hfx]
        simp [stepSeq]
      rw [hyn1] at hy_val
      exact absurd hy_val (by decide)
    · -- y (n + 1) ≠ 0 -> x t = 0 for all t > n -> f1 x = const 0 -> y (n + 1) = 0, contradiction
      have htail_zero : ∀ t, n < t -> x t = 0 := by
        intro t ht
        by_cases hle : t ≤ r (n + 1)
        · exact hmid_zero t ht hle
        · dsimp [x, playI, tau]
          rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
          have hlen : (prefixP2 p2 t).length ≠ n := by rw [prefixP2_length]; omega
          have hget := getElem?_nonNoneVals_gt hmono hval honly (k := n + 1) (t := t) (by omega)
          simp only [hlen, beq_iff_eq, ↓reduceIte, hk0_0, hget, n]
          cases hyc : f1 (playI tau p2) (t0 + 1 + 1) with
          | zero => exact absurd hyc hyn1
          | succ _ => rfl
      have hnm : ¬ ∃ n' j', MatchesPattern 1 x n' j' := by
        intro ⟨n', j', _, h0', hc', _, h1'⟩
        have hn_eq : n' = n := by
          by_cases hlt : n' < n
          · have := hzeros_pre n' hlt; rw [hc'] at this; exact absurd this (by decide)
          · by_cases hgt : n < n'
            · have := h0' n hgt; rw [hxn1] at this; exact absurd this (by decide)
            · omega
        subst hn_eq
        have := htail_zero (n + 1 + j') (by omega)
        rw [h1'] at this
        exact absurd this (by decide)
      have hfx : f1 x = fun _ => 0 := makeF_of_not_matches hnm
      have hy_val : y (n + 1) = 0 := by
        dsimp [y]; rw [hfx]
      exact hyn1 hy_val
  · -- Case k0 ≠ 0: either x n = 2 (if k0 = 1) or x n = 0 (and x = 0^infty if k0 ≥ 2).
    -- In both subcases, x cannot match MatchesPattern 1, so f1 x = const 0, hence y 0 = 0 ≠ k0!
    have hnm : ¬ ∃ n' j', MatchesPattern 1 x n' j' := by
      intro ⟨n', j', _, h0', hc', _, _⟩
      by_cases hk0_1 : k0 = 1
      · have hxn2 : x n = 2 := by simp [hk0_1] at hxn; exact hxn
        by_cases hlt : n' < n
        · have := hzeros_pre n' hlt; rw [hc'] at this; exact absurd this (by decide)
        · by_cases hgt : n < n'
          · have := h0' n hgt; rw [hxn2] at this; exact absurd this (by decide)
          · have heq : n' = n := by omega
            rw [heq, hxn2] at hc'
            exact absurd hc' (by decide)
      · -- k0 ≥ 2: tau always plays 0
        have hall0 : ∀ t, x t = 0 := by
          intro t
          dsimp [x, playI, tau]
          by_cases hlt : t < n
          · rw [firstNonNone_prefixP2_before hnone0 (by omega)]
          · rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
            simp [hk0_0, hk0_1]
        rw [hall0 n'] at hc'
        exact absurd hc' (by decide)
    have hfx : f1 x = fun _ => 0 := makeF_of_not_matches hnm
    have hy0 : k0 = 0 := by
      dsimp [k0, y]; rw [hfx]
    exact hk0_0 hy0

theorem tau_wins_f2 : WinningStrategyI f2 tau := by
  intro p2 ⟨r, hmono, hval, honly⟩
  let x := playI tau p2
  let y := f2 x
  let t0 := r 0
  let k0 := y 0
  let n := t0 + 1
  have hnone0 : ∀ i, i < t0 -> p2 i = none := by
    intro i hi
    cases hp : p2 i with
    | none => rfl
    | some d =>
        rcases honly i d hp with ⟨k, hrk⟩
        by_cases hk0 : k = 0
        · subst hk0; omega
        · have := hmono 0 k (by omega); omega
  have hsome0 : p2 t0 = some k0 := hval 0
  have hzeros_pre : ∀ i, i < n -> x i = 0 := by
    intro i hi
    dsimp [x, playI, tau]
    rw [firstNonNone_prefixP2_before hnone0 (by omega)]
  have hxn : x n = (if k0 == 0 then 1 else if k0 == 1 then 2 else 0) := by
    dsimp [x, playI, tau]
    rw [firstNonNone_prefixP2_after hnone0 hsome0 (Nat.le_refl n)]
    simp [prefixP2_length, n]
  by_cases hk0_1 : k0 = 1
  · -- Case k0 = 1: x n = 2; compare y (n + 1) with f2 x (n + 1)
    have hxn2 : x n = 2 := by simp [hk0_1] at hxn; exact hxn
    have hrn1_gt : n < r (n + 1) := by
      have := mono_ge r hmono (n + 1)
      omega
    have hmid_zero : ∀ t, n < t -> t ≤ r (n + 1) -> x t = 0 := by
      intro t ht1 ht2
      dsimp [x, playI, tau]
      rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
      have hlen : (prefixP2 p2 t).length ≠ n := by rw [prefixP2_length]; omega
      have hget := getElem?_nonNoneVals_le hmono hval honly ht2
      simp [hlen, hk0_1, hget, n]
    by_cases hyn1 : y (n + 1) = 1
    · -- y (n + 1) = 1 -> x (r (n + 1) + 1) = 1 -> MatchesPattern 2 x n (r (n + 1) - n)
      have hx_hit : x (r (n + 1) + 1) = 1 := by
        dsimp [x, playI, tau]
        rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
        have hlen : (prefixP2 p2 (r (n + 1) + 1)).length ≠ n := by
          rw [prefixP2_length]; omega
        have hget := getElem?_nonNoneVals_gt hmono hval honly (k := n + 1) (t := r (n + 1) + 1) (by omega)
        have hyn1' : f2 (playI tau p2) (t0 + 1 + 1) = 1 := hyn1
        simp [hlen, hk0_1, hget, hyn1', n]
      have hmx : MatchesPattern 2 x n (r (n + 1) - n) := by
        refine ⟨by omega, hzeros_pre, hxn2, ?_, ?_⟩
        · intro i hi
          exact hmid_zero (n + 1 + i) (by omega) (by omega)
        · have hidx : n + 1 + (r (n + 1) - n) = r (n + 1) + 1 := by omega
          rw [hidx]; exact hx_hit
      have hfx : f2 x = stepSeq 1 0 (n + 1) := makeF_of_matches (by decide) hmx
      have hy_val : y (n + 1) = 0 := by
        dsimp [y]
        rw [hfx]
        simp [stepSeq]
      rw [hyn1] at hy_val
      exact absurd hy_val (by decide)
    · -- y (n + 1) ≠ 1 -> x t = 0 for all t > n -> f2 x = const 1 -> y (n + 1) = 1, contradiction
      have htail_zero : ∀ t, n < t -> x t = 0 := by
        intro t ht
        by_cases hle : t ≤ r (n + 1)
        · exact hmid_zero t ht hle
        · dsimp [x, playI, tau]
          rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
          have hlen : (prefixP2 p2 t).length ≠ n := by rw [prefixP2_length]; omega
          have hget := getElem?_nonNoneVals_gt hmono hval honly (k := n + 1) (t := t) (by omega)
          simp only [hlen, beq_iff_eq, ↓reduceIte, hk0_1, hget, n]
          have h10 : ¬ (1 = 0) := by decide
          simp only [h10, ↓reduceIte]
          cases hyc : f2 (playI tau p2) (t0 + 1 + 1) with
          | zero => rfl
          | succ m =>
              cases m with
              | zero => exact absurd hyc hyn1
              | succ _ => rfl
      have hnm : ¬ ∃ n' j', MatchesPattern 2 x n' j' := by
        intro ⟨n', j', _, h0', hc', _, h1'⟩
        have hn_eq : n' = n := by
          by_cases hlt : n' < n
          · have := hzeros_pre n' hlt; rw [hc'] at this; exact absurd this (by decide)
          · by_cases hgt : n < n'
            · have := h0' n hgt; rw [hxn2] at this; exact absurd this (by decide)
            · omega
        subst hn_eq
        have := htail_zero (n + 1 + j') (by omega)
        rw [h1'] at this
        exact absurd this (by decide)
      have hfx : f2 x = fun _ => 1 := makeF_of_not_matches hnm
      have hy_val : y (n + 1) = 1 := by
        dsimp [y]; rw [hfx]
      exact hyn1 hy_val
  · -- Case k0 ≠ 1: either x n = 1 (if k0 = 0) or x = 0^infty (if k0 ≥ 2).
    -- In both subcases, x cannot match MatchesPattern 2, so f2 x = const 1, hence y 0 = 1 ≠ k0!
    have hnm : ¬ ∃ n' j', MatchesPattern 2 x n' j' := by
      intro ⟨n', j', _, h0', hc', _, _⟩
      by_cases hk0_0 : k0 = 0
      · have hxn1 : x n = 1 := by simp [hk0_0] at hxn; exact hxn
        by_cases hlt : n' < n
        · have := hzeros_pre n' hlt; rw [hc'] at this; exact absurd this (by decide)
        · by_cases hgt : n < n'
          · have := h0' n hgt; rw [hxn1] at this; exact absurd this (by decide)
          · have heq : n' = n := by omega
            rw [heq, hxn1] at hc'
            exact absurd hc' (by decide)
      · have hall0 : ∀ t, x t = 0 := by
          intro t
          dsimp [x, playI, tau]
          by_cases hlt : t < n
          · rw [firstNonNone_prefixP2_before hnone0 (by omega)]
          · rw [firstNonNone_prefixP2_after hnone0 hsome0 (by omega)]
            simp [hk0_0, hk0_1]
        rw [hall0 n'] at hc'
        exact absurd hc' (by decide)
    have hfx : f2 x = fun _ => 1 := makeF_of_not_matches hnm
    have hy0 : k0 = 1 := by
      dsimp [k0, y]; rw [hfx]
    exact hk0_1 hy0

/-! ## 6. Main Unrealizability Theorems (Resolving Open Question 18 / DiscPoint) -/

/-- No function (computable, continuous, or arbitrary) can extract a point of
    discontinuity of f from a Player I winning strategy alone. -/
theorem no_point_realizer :
    ¬ ∃ R : StrategyI -> Baire,
        ∀ (f : Baire -> Baire) (σ : StrategyI),
          WinningStrategyI f σ -> DiscontinuousAt f (R σ) := by
  intro ⟨R, hR⟩
  have h1 : DiscontinuousAt f1 (R tau) := hR f1 tau tau_wins_f1
  have h2 : DiscontinuousAt f2 (R tau) := hR f2 tau tau_wins_f2
  exact disc_f1_f2_disjoint (R tau) ⟨h1, h2⟩

/-- Even restricted to Baire-class-1 (eventually-stabilizing computable limit)
    functions, no point-only realizer exists. -/
theorem no_point_realizer_baire1 :
    ¬ ∃ R : StrategyI -> Baire,
        ∀ (f : Baire -> Baire) (σ : StrategyI),
          IsBaireClass1 f -> WinningStrategyI f σ -> DiscontinuousAt f (R σ) := by
  intro ⟨R, hR⟩
  have h1 : DiscontinuousAt f1 (R tau) := hR f1 tau f1_baire1 tau_wins_f1
  have h2 : DiscontinuousAt f2 (R tau) := hR f2 tau f2_baire1 tau_wins_f2
  exact disc_f1_f2_disjoint (R tau) ⟨h1, h2⟩

/-- No function can realize Nobrega-Pauly's DiscPoint problem (outputting a
    discontinuity witness ((x_n), x, pref) from a Player I winning strategy). -/
theorem no_witness_realizer :
    ¬ ∃ R : StrategyI -> DiscWitness,
        ∀ (f : Baire -> Baire) (σ : StrategyI),
          WinningStrategyI f σ -> IsDiscWitness f (R σ) := by
  intro ⟨R, hR⟩
  apply no_point_realizer
  refine ⟨fun σ => (R σ).pt, ?_⟩
  intro f σ hwin
  exact isDiscWitness_implies_discontinuousAt f (R σ) (hR f σ hwin)

/-- Even restricted to Baire-class-1 functions, Nobrega-Pauly's DiscPoint has
    no realizer at all (Weihrauch degree top). -/
theorem no_witness_realizer_baire1 :
    ¬ ∃ R : StrategyI -> DiscWitness,
        ∀ (f : Baire -> Baire) (σ : StrategyI),
          IsBaireClass1 f -> WinningStrategyI f σ -> IsDiscWitness f (R σ) := by
  intro ⟨R, hR⟩
  apply no_point_realizer_baire1
  refine ⟨fun σ => (R σ).pt, ?_⟩
  intro f σ hb1 hwin
  exact isDiscWitness_implies_discontinuousAt f (R σ) (hR f σ hb1 hwin)

/-! ## 7. Contrast: Non-Uniform Existence of Computable Discontinuity Points -/

def eventuallyPass (w : List P2Move) : Nat -> P2Move :=
  fun t =>
    if h : t < w.length then w[t] else none

theorem prefixP2_eventuallyPass_eq (w : List P2Move) :
    prefixP2 (eventuallyPass w) w.length = w := by
  have aux : ∀ k (hk : k ≤ w.length),
      prefixP2 (eventuallyPass w) k = w.take k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [prefixP2, ih (by omega), eventuallyPass]
        have hlt : k < w.length := by omega
        simp only [hlt, ↓reduceDIte]
        apply List.ext_getElem
        · simp [Nat.min_eq_left hk]
        · intro i hi1 hi2
          simp only [List.length_append, List.length_take, List.length_singleton,
            Nat.min_eq_left (by omega : k ≤ w.length)] at hi1
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [Nat.min_eq_left (by omega : k ≤ w.length), hik])]
            simp
          · have hieq : i = k := by omega
            subst i
            rw [List.getElem_append_right (by simp [Nat.min_eq_left (by omega : k ≤ w.length)])]
            simp [Nat.min_eq_left (by omega : k ≤ w.length)]
  have := aux w.length (Nat.le_refl _)
  simpa using this

/-- Every Player I winning strategy σ for f produces a discontinuity point of f
    of the form playI σ (eventuallyPass w) for some finite prefix w (relative to
    σ, every such point is computable). This contrasts sharply with the uniform
    unrealizability proved above. -/
theorem exists_discontinuity_in_eventuallyPass (f : Baire -> Baire) (σ : StrategyI)
    (hwin : WinningStrategyI f σ) :
    ∃ w : List P2Move, DiscontinuousAt f (playI σ (eventuallyPass w)) := by
  by_cases hex : ∃ w : List P2Move, DiscontinuousAt f (playI σ (eventuallyPass w))
  · exact hex
  · exfalso
    have hall : ∀ w : List P2Move, ContinuousAt f (playI σ (eventuallyPass w)) := by
      intro w
      by_cases hc : ContinuousAt f (playI σ (eventuallyPass w))
      · exact hc
      · exact absurd ⟨w, hc⟩ hex
    -- Recursively build a chain of finite prefixes w_n and outputs y_n
    let step : (List P2Move × Nat) -> (List P2Move × Nat) := fun ⟨w, n⟩ =>
      let xw := playI σ (eventuallyPass w)
      let k := Classical.choose (hall w (n + 1))
      let pad := k - w.length
      (w ++ List.replicate pad none ++ [some (f xw n)], n + 1)
    let chain : Nat -> List P2Move × Nat := fun n =>
      Nat.rec ([], 0) (fun _ acc => step acc) n
    have hchain_snd : ∀ n, (chain n).2 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          dsimp [chain, step]
          exact congrArg (· + 1) ih
    let W : Nat -> List P2Move := fun n => (chain n).1
    have hW_step : ∀ n,
        W (n + 1) =
          W n ++ List.replicate (Classical.choose (hall (W n) (n + 1)) - (W n).length) none ++
          [some (f (playI σ (eventuallyPass (W n))) n)] := by
      intro n
      dsimp [W, chain, step]
      rw [hchain_snd n]
    have hW_len_lt : ∀ n, (W n).length < (W (n + 1)).length := by
      intro n
      rw [hW_step n]
      simp
    have hW_prefix : ∀ n i (hi : i < (W n).length), (W (n + 1))[i]'(Nat.lt_trans hi (hW_len_lt n)) = (W n)[i] := by
      intro n i hi
      rw [List.getElem_eq_iff]
      have hstep := hW_step n
      have h1 : (W (n + 1))[i]? =
          (W n ++ (List.replicate (Classical.choose (hall (W n) (n + 1)) - (W n).length) none ++
            [some (f (playI σ (eventuallyPass (W n))) n)]))[i]? := by
        rw [hstep, List.append_assoc]
      rw [h1, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    have hW_len_mono : ∀ a d, (W a).length ≤ (W (a + d)).length := by
      intro a d
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (hW_len_lt (a + d)))
    have hW_prefix_le : ∀ a b (hab : a ≤ b) i (hi : i < (W a).length),
        (W b)[i]'(by
          have h1 := hW_len_mono a (b - a)
          have heq : a + (b - a) = b := by omega
          rw [heq] at h1; exact Nat.lt_of_lt_of_le hi h1) = (W a)[i] := by
      intro a b hab
      induction b with
      | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          intro i hi; rfl
      | succ b ih =>
          intro i hi
          by_cases heq : a = b + 1
          · subst heq; rfl
          · have hab' : a ≤ b := by omega
            have h1 := hW_len_mono a (b - a)
            have hba : a + (b - a) = b := by omega
            rw [hba] at h1
            have hib : i < (W b).length := Nat.lt_of_lt_of_le hi h1
            exact (hW_prefix b i hib).trans (ih hab' i hi)
    have hW_len_ge : ∀ n, n ≤ (W n).length := by
      intro n
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => have := hW_len_lt n; omega
    -- Define the infinite Player II play p2* as the union of W n
    let p2star : Nat -> P2Move := fun t => (W (t + 1))[t]'(by have := hW_len_ge (t + 1); omega)
    have hp2star_eq : ∀ n t (ht : t < (W n).length), p2star t = (W n)[t] := by
      intro n t ht
      dsimp [p2star]
      by_cases hle : t + 1 ≤ n
      · exact (hW_prefix_le (t + 1) n hle t (by have := hW_len_ge (t + 1); omega)).symm
      · exact hW_prefix_le n (t + 1) (by omega) t ht
    -- Define r n = (W (n + 1)).length - 1, the position of the n-th non-pass move
    let r : Nat -> Nat := fun n => (W (n + 1)).length - 1
    have hr_mono : ∀ a b, a < b -> r a < r b := by
      intro a b hab
      have h1 := hW_len_lt (a + 1)
      have h2 := hW_len_mono (a + 1 + 1) (b - (a + 1))
      have heq : a + 1 + 1 + (b - (a + 1)) = b + 1 := by omega
      rw [heq] at h2
      have h3 := hW_len_ge (a + 1)
      dsimp [r]
      omega
    have hr_val : ∀ n, p2star (r n) = some (f (playI σ (eventuallyPass (W n))) n) := by
      intro n
      have hrlt : r n < (W (n + 1)).length := by
        dsimp [r]; have := hW_len_ge (n + 1); omega
      rw [hp2star_eq (n + 1) (r n) hrlt]
      rw [List.getElem_eq_iff]
      have hstep := hW_step n
      have hlen_eq : (W (n + 1)).length =
          (W n ++ List.replicate (Classical.choose (hall (W n) (n + 1)) - (W n).length) none).length + 1 := by
        rw [hstep]; simp; omega
      have hr_eq : r n =
          (W n ++ List.replicate (Classical.choose (hall (W n) (n + 1)) - (W n).length) none).length := by
        dsimp [r]; omega
      rw [hstep, hr_eq, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hr_only : ∀ t d, p2star t = some d -> ∃ k, r k = t := by
      intro t d hp
      have aux : ∀ n, t < (W n).length -> ∃ k, r k = t := by
        intro n
        induction n with
        | zero => intro ht; have : (W 0).length = 0 := rfl; omega
        | succ n ih =>
            intro ht
            by_cases hlt : t < (W n).length
            · exact ih hlt
            · by_cases heq : t = r n
              · exact ⟨n, heq.symm⟩
              · exfalso
                rw [hp2star_eq (n + 1) t ht] at hp
                have hstep := hW_step n
                have h1 : (W (n + 1))[t]? = some (some d) := by
                  rw [List.getElem?_eq_getElem ht, hp]
                rw [hstep] at h1
                have hlt_left : t < (W n ++ List.replicate (Classical.choose (hall (W n) (n + 1)) - (W n).length) none).length := by
                  have hlen_eq : (W (n + 1)).length =
                      (W n ++ List.replicate (Classical.choose (hall (W n) (n + 1)) - (W n).length) none).length + 1 := by
                    rw [hstep]; simp; omega
                  dsimp [r] at heq
                  omega
                rw [List.getElem?_append_left hlt_left] at h1
                rw [List.getElem?_append_right (by omega)] at h1
                have hrep : t - (W n).length < Classical.choose (hall (W n) (n + 1)) - (W n).length := by
                  simp at hlt_left; omega
                rw [List.getElem?_replicate] at h1
                simp [hrep] at h1
      exact aux (t + 1) (by have := hW_len_ge (t + 1); omega)
    -- Show that f (playI σ p2star) n = f (playI σ (eventuallyPass (W n))) n for all n
    have hagree_f : ∀ n, f (playI σ p2star) n = f (playI σ (eventuallyPass (W n))) n := by
      intro n
      have hspec := Classical.choose_spec (hall (W n) (n + 1))
      let k := Classical.choose (hall (W n) (n + 1))
      have hag : AgreesBefore k (playI σ (eventuallyPass (W n))) (playI σ p2star) := by
        intro i hi
        dsimp [playI]
        congr 1
        apply List.ext_getElem
        · simp [prefixP2_length]
        · intro j hj1 hj2
          have hjlt : j < i := by rw [prefixP2_length] at hj1; exact hj1
          have hget_prefix : ∀ (p : Nat -> P2Move) (m idx : Nat) (h : idx < (prefixP2 p m).length),
              (prefixP2 p m)[idx] = p idx := by
            intro p m
            induction m with
            | zero => intro idx h; simp [prefixP2] at h
            | succ m ihm =>
                intro idx h
                simp only [prefixP2] at h ⊢
                rw [List.length_append, prefixP2_length, List.length_singleton] at h
                by_cases hlt : idx < m
                · rw [List.getElem_append_left (by rw [prefixP2_length]; exact hlt)]
                  exact ihm idx (by rw [prefixP2_length]; exact hlt)
                · have heq : idx = m := by omega
                  subst idx
                  rw [List.getElem_append_right (by rw [prefixP2_length]; exact Nat.le_refl _)]
                  simp [prefixP2_length]
          rw [hget_prefix p2star i j hj1, hget_prefix (eventuallyPass (W n)) i j hj2]
          have hjlt_wn1 : j < (W (n + 1)).length := by
            have hstep := hW_step n
            have hlen : (W (n + 1)).length = (W n).length + (k - (W n).length) + 1 := by
              rw [hstep]; simp [k]; omega
            omega
          rw [hp2star_eq (n + 1) j hjlt_wn1]
          dsimp [eventuallyPass]
          by_cases hjlt_wn : j < (W n).length
          · simp only [hjlt_wn, ↓reduceDIte]
            exact hW_prefix n j hjlt_wn
          · simp only [hjlt_wn, ↓reduceDIte]
            rw [List.getElem_eq_iff]
            have hstep := hW_step n
            rw [hstep]
            have hjlt_left : j < (W n ++ List.replicate (k - (W n).length) none).length := by
              simp; omega
            rw [List.getElem?_append_left hjlt_left]
            rw [List.getElem?_append_right (by omega)]
            have hrep : j - (W n).length < k - (W n).length := by omega
            rw [List.getElem?_replicate]
            simp [hrep]
      exact hspec (playI σ p2star) hag n (by omega)
    apply hwin p2star
    refine ⟨r, hr_mono, ?_, hr_only⟩
    intro n
    rw [hagree_f n]
    exact hr_val n

end DiscPointResolution

#print axioms DiscPointResolution.f1_discontinuous_iff
#print axioms DiscPointResolution.f2_discontinuous_iff
#print axioms DiscPointResolution.disc_f1_f2_disjoint
#print axioms DiscPointResolution.f1_baire1
#print axioms DiscPointResolution.f2_baire1
#print axioms DiscPointResolution.tau_wins_f1
#print axioms DiscPointResolution.tau_wins_f2
#print axioms DiscPointResolution.no_point_realizer
#print axioms DiscPointResolution.no_point_realizer_baire1
#print axioms DiscPointResolution.no_witness_realizer
#print axioms DiscPointResolution.no_witness_realizer_baire1
#print axioms DiscPointResolution.exists_discontinuity_in_eventuallyPass
