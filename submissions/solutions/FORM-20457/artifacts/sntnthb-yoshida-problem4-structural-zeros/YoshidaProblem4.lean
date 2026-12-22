/-
  YoshidaProblem4.lean
  Complete resolution of Problem 4 of Ruriko Yoshida (2010),
  "Open Problems on Connectivity of Fibers with Positive Margins in
   Multi-dimensional Contingency Tables",
  Journal of Algebraic Statistics 1(1), pp. 13-26 (DOI: 10.18409/jas.v1i1.5),
  and the equivalent concluding Open Problem of Fabio Rapallo & Ruriko Yoshida (2010),
  "Markov bases and subbases for bounded contingency tables",
  Annals of the Institute of Statistical Mathematics 62(4), pp. 785-805 (arXiv:0905.4841).

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace YoshidaProblem4

/-! ## Section 1: Finite Sums over `Fin n` -/

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem le_finSum {n : Nat} (f : Fin n → Nat) (k : Fin n) : f k ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · exact Nat.le_add_left _ _
    · intro i
      exact Nat.le_trans (ih (fun j => f j.castSucc) i) (Nat.le_add_right _ _)

theorem finSum_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    have hle := le_finSum f i
    omega
  · intro h
    rw [finSum_congr h, finSum_zero]

theorem finSum_pos_iff {n : Nat} (f : Fin n → Nat) :
    0 < finSum f ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    induction n with
    | zero => simp [finSum] at h
    | succ n ih =>
      simp only [finSum] at h
      by_cases hlast : 0 < f (Fin.last n)
      · exact ⟨Fin.last n, hlast⟩
      · have hprev : 0 < finSum (fun i : Fin n => f i.castSucc) := by omega
        obtain ⟨i, hi⟩ := ih (fun i => f i.castSucc) hprev
        exact ⟨i.castSucc, hi⟩
  · rintro ⟨i, hi⟩
    exact Nat.lt_of_lt_of_le hi (le_finSum f i)

theorem finSum_eq_of_le_of_sum_eq {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (hsum : finSum f = finSum g) : ∀ i, f i = g i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum] at hsum
    have hprev_le : finSum (fun i : Fin n => f i.castSucc) ≤
                    finSum (fun i : Fin n => g i.castSucc) :=
      finSum_le_finSum (fun i => hle i.castSucc)
    have hlast_le := hle (Fin.last n)
    have hprev_eq : finSum (fun i : Fin n => f i.castSucc) =
                    finSum (fun i : Fin n => g i.castSucc) := by omega
    have hlast_eq : f (Fin.last n) = g (Fin.last n) := by omega
    intro i
    refine Fin.lastCases hlast_eq (fun j => ih (fun k => hle k.castSucc) hprev_eq j) i

theorem exists_lt_of_sum_eq_of_gt {n : Nat} {f g : Fin n → Nat}
    (hsum : finSum f = finSum g) {i₀ : Fin n} (hgt : g i₀ < f i₀) :
    ∃ i₁ : Fin n, f i₁ < g i₁ := by
  apply Classical.byContradiction
  intro h
  have hge : ∀ i, g i ≤ f i := by
    intro i
    by_cases hlt : f i < g i
    · exact False.elim (h ⟨i, hlt⟩)
    · omega
  have heq := finSum_eq_of_le_of_sum_eq hge hsum.symm i₀
  omega

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  omega

theorem finSum_ite_eq {n : Nat} (k : Fin n) (v : Nat) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [finSum_eq_zero_iff]
        intro i
        have hne : i.castSucc ≠ Fin.last n := castSucc_ne_last i
        simp [hne]
      simp [h0]
    · intro k'
      have hlast : Fin.last n ≠ k'.castSucc := (castSucc_ne_last k').symm
      have hprev : finSum (fun i : Fin n => if i.castSucc = k'.castSucc then v else 0) = v := by
        rw [finSum_congr (g := fun i : Fin n => if i = k' then v else 0)
            (fun i => by simp [Fin.castSucc_inj])]
        exact ih k'
      simp [hlast, hprev]

theorem finSum_update_add {n : Nat} (f : Fin n → Nat) (k : Fin n) (d : Nat) :
    finSum (fun i => if i = k then f i + d else f i) = finSum f + d := by
  have h : (fun i => if i = k then f i + d else f i) =
           (fun i => f i + (if i = k then d else 0)) := by
    funext i
    split <;> omega
  rw [h, finSum_add, finSum_ite_eq]

theorem finSum_update_sub {n : Nat} (f : Fin n → Nat) (k : Fin n) (d : Nat) (hk : d ≤ f k) :
    finSum (fun i => if i = k then f i - d else f i) + d = finSum f := by
  have h := finSum_update_add (fun i => if i = k then f i - d else f i) k d
  have h2 : finSum (fun i => if i = k then (if i = k then f i - d else f i) + d
                             else if i = k then f i - d else f i) = finSum f := by
    apply finSum_congr
    intro i
    split
    · subst_vars; omega
    · rfl
  omega

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_const (n c : Nat) : finSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.succ_mul]

theorem finSum_indicator_le {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    finSum (fun i => if P i then 1 else 0) ≤ n := by
  calc finSum (fun i => if P i then 1 else 0)
      ≤ finSum (fun _ : Fin n => 1) := finSum_le_finSum (fun i => by split <;> omega)
    _ = n * 1 := finSum_const n 1
    _ = n := Nat.mul_one n

theorem finSum_indicator_not_range {k n : Nat} (f : Fin k → Fin n) (hf : ∀ a b, f a = f b → a = b)
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ t : Fin k, ¬ P (f t)) :
    finSum (fun i : Fin n => if P i then 1 else 0) + k ≤ n := by
  -- Prove by induction on k using indicator of range
  have hrange : ∀ (m : Nat) (g : Fin m → Fin n),
      (∀ a b, g a = g b → a = b) →
      (∀ t : Fin m, ¬ P (g t)) →
      finSum (fun i : Fin n => if P i ∨ (∃ t : Fin m, g t = i) then 1 else 0) =
      finSum (fun i : Fin n => if P i then 1 else 0) + m := by
    intro m
    induction m with
    | zero =>
      intro g _ _
      simp only [Nat.add_zero]
      apply finSum_congr
      intro i
      have hne : ¬ (∃ t : Fin 0, g t = i) := fun ⟨t, _⟩ => Fin.elim0 t
      by_cases hpi : P i <;> simp [hpi, hne]
    | succ m ih =>
      intro g hg hPg
      let g' : Fin m → Fin n := fun t => g t.castSucc
      have hg' : ∀ a b, g' a = g' b → a = b := fun a b h =>
        Fin.castSucc_inj.mp (hg _ _ h)
      have hPg' : ∀ t : Fin m, ¬ P (g' t) := fun t => hPg t.castSucc
      have hlast_not_P : ¬ P (g (Fin.last m)) := hPg (Fin.last m)
      have hlast_not_g' : ¬ (∃ t : Fin m, g' t = g (Fin.last m)) := by
        rintro ⟨t, ht⟩
        have heq := hg t.castSucc (Fin.last m) ht
        exact castSucc_ne_last t heq
      have hstep :
          (fun i : Fin n => if P i ∨ (∃ t : Fin (m + 1), g t = i) then 1 else 0) =
          (fun i : Fin n =>
            (if P i ∨ (∃ t : Fin m, g' t = i) then 1 else 0) +
            (if i = g (Fin.last m) then 1 else 0)) := by
        funext i
        by_cases hi : i = g (Fin.last m)
        · subst hi
          have h1 : P (g (Fin.last m)) ∨ (∃ t : Fin (m + 1), g t = g (Fin.last m)) :=
            Or.inr ⟨Fin.last m, rfl⟩
          have h2 : ¬ (P (g (Fin.last m)) ∨ (∃ t : Fin m, g' t = g (Fin.last m))) :=
            fun h => h.elim hlast_not_P hlast_not_g'
          simp [h2]
        · have hiff : (∃ t : Fin (m + 1), g t = i) ↔ (∃ t : Fin m, g' t = i) := by
            constructor
            · rintro ⟨t, ht⟩
              refine Fin.lastCases ?_ ?_ t ht
              · intro hlast; exact False.elim (hi hlast.symm)
              · intro t' ht'; exact ⟨t', ht'⟩
            · rintro ⟨t', ht'⟩
              exact ⟨t'.castSucc, ht'⟩
          by_cases h1 : P i ∨ (∃ t : Fin m, g' t = i)
          · have h2 : P i ∨ (∃ t : Fin (m + 1), g t = i) := h1.imp id hiff.mpr
            simp [hi, h1, h2]
          · have h2 : ¬ (P i ∨ (∃ t : Fin (m + 1), g t = i)) :=
              fun h => h1 (h.imp id hiff.mp)
            simp [hi, h1, h2]
      rw [hstep, finSum_add, finSum_ite_eq, ih g' hg' hPg']
      omega
  have h1 := hrange k f hf hP
  have h2 := finSum_indicator_le (fun i : Fin n => P i ∨ (∃ t : Fin k, f t = i))
  omega

/-! ## Section 2: Tables, Margins, Fibers, and Degree-2 Basic Moves -/

abbrev Table (I J : Nat) := Fin I → Fin J → Nat

def Supported {I J : Nat} (E : Fin I → Fin J → Prop) (x : Table I J) : Prop :=
  ∀ i j, ¬ E i j → x i j = 0

def rowSum {I J : Nat} (x : Table I J) (i : Fin I) : Nat :=
  finSum (fun j => x i j)

def colSum {I J : Nat} (x : Table I J) (j : Fin J) : Nat :=
  finSum (fun i => x i j)

def totalSum {I J : Nat} (x : Table I J) : Nat :=
  finSum (fun i => rowSum x i)

theorem totalSum_eq_colSum {I J : Nat} (x : Table I J) :
    totalSum x = finSum (fun j => colSum x j) :=
  finSum_swap x

def SameFiber {I J : Nat} (x y : Table I J) : Prop :=
  (∀ i, rowSum x i = rowSum y i) ∧ (∀ j, colSum x j = colSum y j)

def PosMargins {I J : Nat} (x : Table I J) : Prop :=
  (∀ i, 0 < rowSum x i) ∧ (∀ j, 0 < colSum x j)

def addTable {I J : Nat} (x y : Table I J) : Table I J :=
  fun i j => x i j + y i j

def subTable {I J : Nat} (x y : Table I J) : Table I J :=
  fun i j => x i j - y i j

def leTable {I J : Nat} (x y : Table I J) : Prop :=
  ∀ i j, x i j ≤ y i j

theorem addTable_comm {I J : Nat} (x y : Table I J) : addTable x y = addTable y x := by
  funext i j; exact Nat.add_comm _ _

theorem addTable_subTable {I J : Nat} {x y : Table I J} (h : leTable y x) :
    addTable y (subTable x y) = x := by
  funext i j; simp only [addTable, subTable]; have := h i j; omega

theorem rowSum_addTable {I J : Nat} (x y : Table I J) (i : Fin I) :
    rowSum (addTable x y) i = rowSum x i + rowSum y i :=
  finSum_add _ _

theorem colSum_addTable {I J : Nat} (x y : Table I J) (j : Fin J) :
    colSum (addTable x y) j = colSum x j + colSum y j :=
  finSum_add _ _

theorem totalSum_addTable {I J : Nat} (x y : Table I J) :
    totalSum (addTable x y) = totalSum x + totalSum y := by
  simp only [totalSum]
  rw [finSum_congr (fun i => rowSum_addTable x y i)]
  exact finSum_add _ _

theorem Supported_addTable {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (hx : Supported E x) (hy : Supported E y) : Supported E (addTable x y) := by
  intro i j hne
  simp only [addTable, hx i j hne, hy i j hne]

theorem Supported_subTable {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (hx : Supported E x) : Supported E (subTable x y) := by
  intro i j hne
  simp only [subTable, hx i j hne, Nat.zero_sub]

theorem SameFiber_refl {I J : Nat} (x : Table I J) : SameFiber x x :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem SameFiber_symm {I J : Nat} {x y : Table I J} (h : SameFiber x y) : SameFiber y x :=
  ⟨fun i => (h.1 i).symm, fun j => (h.2 j).symm⟩

theorem SameFiber_trans {I J : Nat} {x y z : Table I J}
    (h1 : SameFiber x y) (h2 : SameFiber y z) : SameFiber x z :=
  ⟨fun i => (h1.1 i).trans (h2.1 i), fun j => (h1.2 j).trans (h2.2 j)⟩

theorem SameFiber_totalSum {I J : Nat} {x y : Table I J} (h : SameFiber x y) :
    totalSum x = totalSum y :=
  finSum_congr h.1

theorem SameFiber_addTable {I J : Nat} {x y r : Table I J} (h : SameFiber x y) :
    SameFiber (addTable x r) (addTable y r) := by
  constructor
  · intro i; rw [rowSum_addTable, rowSum_addTable, h.1 i]
  · intro j; rw [colSum_addTable, colSum_addTable, h.2 j]

theorem PosMargins_of_SameFiber {I J : Nat} {x y : Table I J}
    (hpos : PosMargins x) (hf : SameFiber x y) : PosMargins y :=
  ⟨fun i => hf.1 i ▸ hpos.1 i, fun j => hf.2 j ▸ hpos.2 j⟩

/-- A single degree-2 basic move (2x2 minor) in E:
    adds +1 at (i1, j1) and (i2, j2), subtracts 1 at (i1, j2) and (i2, j1). -/
def BasicStep {I J : Nat} (E : Fin I → Fin J → Prop) (x y : Table I J) : Prop :=
  ∃ (i₁ i₂ : Fin I) (j₁ j₂ : Fin J),
    i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    E i₁ j₁ ∧ E i₁ j₂ ∧ E i₂ j₁ ∧ E i₂ j₂ ∧
    1 ≤ x i₁ j₂ ∧ 1 ≤ x i₂ j₁ ∧
    (∀ i j,
      y i j =
        if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then x i j + 1
        else if (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁) then x i j - 1
        else x i j)

inductive BasicReach {I J : Nat} (E : Fin I → Fin J → Prop) :
    Table I J → Table I J → Prop
  | refl (x : Table I J) : BasicReach E x x
  | step {x y z : Table I J} : BasicStep E x y → BasicReach E y z → BasicReach E x z

theorem BasicReach_trans {I J : Nat} {E : Fin I → Fin J → Prop} {x y z : Table I J}
    (h1 : BasicReach E x y) (h2 : BasicReach E y z) : BasicReach E x z := by
  induction h1 with
  | refl _ => exact h2
  | step hxy _ ih => exact BasicReach.step hxy (ih h2)

theorem BasicStep_symm {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (h : BasicStep E x y) : BasicStep E y x := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, hx12, hx21, hy⟩ := h
  refine ⟨i₁, i₂, j₂, j₁, hi, hj.symm, h12, h11, h22, h21, ?_, ?_, ?_⟩
  · have := hy i₁ j₁; simp at this; omega
  · have := hy i₂ j₂; simp at this; omega
  · intro i j
    have hij := hy i j
    by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;>
    by_cases h3 : j = j₁ <;> by_cases h4 : j = j₂
    all_goals simp_all; try omega

theorem BasicReach_symm {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (h : BasicReach E x y) : BasicReach E y x := by
  induction h with
  | refl _ => exact BasicReach.refl _
  | step hxy _ ih => exact BasicReach_trans ih (BasicReach.step (BasicStep_symm hxy) (BasicReach.refl _))

theorem BasicStep_addTable {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (r : Table I J) (h : BasicStep E x y) : BasicStep E (addTable x r) (addTable y r) := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, hx12, hx21, hy⟩ := h
  refine ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, ?_, ?_, ?_⟩
  · simp only [addTable]; omega
  · simp only [addTable]; omega
  · intro i j
    simp only [addTable]
    have hij := hy i j
    by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;>
    by_cases h3 : j = j₁ <;> by_cases h4 : j = j₂
    all_goals simp_all; try omega

theorem BasicReach_addTable {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (r : Table I J) (h : BasicReach E x y) : BasicReach E (addTable x r) (addTable y r) := by
  induction h with
  | refl _ => exact BasicReach.refl _
  | step hxy _ ih => exact BasicReach.step (BasicStep_addTable r hxy) ih

theorem BasicStep_Supported {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (hx : Supported E x) (h : BasicStep E x y) : Supported E y := by
  obtain ⟨i₁, i₂, j₁, j₂, _, _, h11, h12, h21, h22, _, _, hy⟩ := h
  intro i j hne
  rw [hy i j]
  have h1 : ¬ ((i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne h11
    · exact hne h22
  have h2 : ¬ ((i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne h12
    · exact hne h21
  simp [h1, h2, hx i j hne]

theorem BasicStep_SameFiber {I J : Nat} {E : Fin I → Fin J → Prop} {x y : Table I J}
    (h : BasicStep E x y) : SameFiber x y := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, _, _, _, _, hx12, hx21, hy⟩ := h
  constructor
  · intro i
    simp only [rowSum]
    by_cases h1 : i = i₁
    · subst i
      have hy' : (fun j => y i₁ j) =
          (fun j => if j = j₁ then (if j = j₂ then x i₁ j - 1 else x i₁ j) + 1
                    else if j = j₂ then x i₁ j - 1 else x i₁ j) := by
        funext j
        rw [hy i₁ j]
        by_cases hj1 : j = j₁ <;> by_cases hj2 : j = j₂ <;> simp_all
      rw [hy', finSum_update_add]
      have hsub := finSum_update_sub (fun j => x i₁ j) j₂ 1 hx12
      omega
    · by_cases h2 : i = i₂
      · subst i
        have hy' : (fun j => y i₂ j) =
            (fun j => if j = j₂ then (if j = j₁ then x i₂ j - 1 else x i₂ j) + 1
                      else if j = j₁ then x i₂ j - 1 else x i₂ j) := by
          funext j
          rw [hy i₂ j]
          by_cases hj1 : j = j₁ <;> by_cases hj2 : j = j₂ <;> simp_all
        rw [hy', finSum_update_add]
        have hsub := finSum_update_sub (fun j => x i₂ j) j₁ 1 hx21
        omega
      · apply finSum_congr; intro j; rw [hy i j]; simp [h1, h2]
  · intro j
    simp only [colSum]
    by_cases h1 : j = j₁
    · subst j
      have hy' : (fun i => y i j₁) =
          (fun i => if i = i₁ then (if i = i₂ then x i j₁ - 1 else x i j₁) + 1
                    else if i = i₂ then x i j₁ - 1 else x i j₁) := by
        funext i
        rw [hy i j₁]
        by_cases hi1 : i = i₁ <;> by_cases hi2 : i = i₂ <;> simp_all
      rw [hy', finSum_update_add]
      have hsub := finSum_update_sub (fun i => x i j₁) i₂ 1 hx21
      omega
    · by_cases h2 : j = j₂
      · subst j
        have hy' : (fun i => y i j₂) =
            (fun i => if i = i₂ then (if i = i₁ then x i j₂ - 1 else x i j₂) + 1
                      else if i = i₁ then x i j₂ - 1 else x i j₂) := by
          funext i
          rw [hy i j₂]
          by_cases hi1 : i = i₁ <;> by_cases hi2 : i = i₂ <;> simp_all
        rw [hy', finSum_update_add]
        have hsub := finSum_update_sub (fun i => x i j₂) i₁ 1 hx12
        omega
      · apply finSum_congr; intro i; rw [hy i j]; simp [h1, h2]

def PosMarginConnected {I J : Nat} (E : Fin I → Fin J → Prop) : Prop :=
  ∀ x y : Table I J,
    Supported E x → Supported E y → PosMargins x → SameFiber x y → BasicReach E x y

def AllFibersConnected {I J : Nat} (E : Fin I → Fin J → Prop) : Prop :=
  ∀ x y : Table I J,
    Supported E x → Supported E y → SameFiber x y → BasicReach E x y

/-! ## Section 3: Simple Even Cycles and Conformal Cycle Decomposition -/

def nextFin {k : Nat} (hk : 0 < k) (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ hk⟩

theorem nextFin_ne {k : Nat} (hk : 2 ≤ k) (t : Fin k) : nextFin (by omega) t ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextFin] at hv
  by_cases ht : t.val + 1 < k
  · rw [Nat.mod_eq_of_lt ht] at hv; omega
  · have htk : t.val + 1 = k := by omega
    rw [htk, Nat.mod_self] at hv
    omega

theorem nextFin_inj {k : Nat} (hk : 0 < k) {a b : Fin k}
    (h : nextFin hk a = nextFin hk b) : a = b := by
  have hv := congrArg Fin.val h
  simp only [nextFin] at hv
  apply Fin.ext
  by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
  · have hbk : b.val + 1 = k := by omega
    rw [Nat.mod_eq_of_lt ha, hbk, Nat.mod_self] at hv; omega
  · have hak : a.val + 1 = k := by omega
    rw [hak, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
  · omega

theorem nextFin_surj {k : Nat} (hk : 0 < k) (a : Fin k) :
    ∃ t : Fin k, nextFin hk t = a := by
  by_cases h0 : a.val = 0
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [nextFin]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, Nat.mod_self, h0]
  · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [nextFin]
    have ha1 : a.val - 1 + 1 = a.val := by omega
    rw [ha1, Nat.mod_eq_of_lt a.isLt]

structure SimpleCycle {I J : Nat} (E : Fin I → Fin J → Prop) where
  k : Nat
  hk : 2 ≤ k
  rs : Fin k → Fin I
  cs : Fin k → Fin J
  rs_inj : ∀ a b, rs a = rs b → a = b
  cs_inj : ∀ a b, cs a = cs b → a = b
  hpos : ∀ t : Fin k, E (rs t) (cs t)
  hneg : ∀ t : Fin k, E (rs (nextFin (by omega) t)) (cs t)

def IsInduced {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) : Prop :=
  ∀ a b : Fin C.k, E (C.rs a) (C.cs b) → a = b ∨ a = nextFin (by have := C.hk; omega) b

def ChordalBipartite {I J : Nat} (E : Fin I → Fin J → Prop) : Prop :=
  ∀ C : SimpleCycle E, 3 ≤ C.k → ¬ IsInduced C

open Classical in
noncomputable def cyclePos {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) :
    Table I J :=
  fun i j => if ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j then 1 else 0

open Classical in
noncomputable def cycleNeg {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) :
    Table I J :=
  fun i j =>
    if ∃ t : Fin C.k, C.rs (nextFin (by have := C.hk; omega) t) = i ∧ C.cs t = j then 1 else 0

theorem cyclePos_at {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) (t : Fin C.k) :
    cyclePos C (C.rs t) (C.cs t) = 1 := by
  classical
  simp only [cyclePos]
  split
  · rfl
  · rename_i h; exact False.elim (h ⟨t, rfl, rfl⟩)

theorem cycleNeg_at {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) (t : Fin C.k) :
    cycleNeg C (C.rs (nextFin (by have := C.hk; omega) t)) (C.cs t) = 1 := by
  classical
  simp only [cycleNeg]
  split
  · rfl
  · rename_i h; exact False.elim (h ⟨t, rfl, rfl⟩)

theorem cyclePos_Supported {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) :
    Supported E (cyclePos C) := by
  classical
  intro i j hne
  simp only [cyclePos]
  split
  · rename_i h
    obtain ⟨t, rfl, rfl⟩ := h
    exact False.elim (hne (C.hpos t))
  · rfl

theorem cycleNeg_Supported {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) :
    Supported E (cycleNeg C) := by
  classical
  intro i j hne
  simp only [cycleNeg]
  split
  · rename_i h
    obtain ⟨t, rfl, rfl⟩ := h
    exact False.elim (hne (C.hneg t))
  · rfl

theorem cyclePos_disjoint_cycleNeg {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E)
    (i : Fin I) (j : Fin J) :
    ¬ (cyclePos C i j = 1 ∧ cycleNeg C i j = 1) := by
  classical
  rintro ⟨hp, hn⟩
  simp only [cyclePos, cycleNeg] at hp hn
  split at hp
  · split at hn
    · rename_i h1 h2
      obtain ⟨t1, hr1, hc1⟩ := h1
      obtain ⟨t2, hr2, hc2⟩ := h2
      have ht : t1 = t2 := C.cs_inj _ _ (hc1.trans hc2.symm)
      subst ht
      have hnext := C.rs_inj _ _ (hr1.trans hr2.symm)
      exact nextFin_ne C.hk t1 hnext.symm
    · simp at hn
  · simp at hp

theorem cyclePos_rowSum {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) (i : Fin I) :
    rowSum (cyclePos C) i = if ∃ t : Fin C.k, C.rs t = i then 1 else 0 := by
  classical
  simp only [rowSum, cyclePos]
  by_cases hi : ∃ t : Fin C.k, C.rs t = i
  · simp only [hi, ↓reduceIte]
    obtain ⟨t₀, rfl⟩ := hi
    have hfun : (fun j : Fin J => if ∃ t : Fin C.k, C.rs t = C.rs t₀ ∧ C.cs t = j then 1 else 0) =
                (fun j : Fin J => if j = C.cs t₀ then 1 else 0) := by
      funext j
      by_cases hj : j = C.cs t₀
      · subst hj
        have hex : ∃ t : Fin C.k, C.rs t = C.rs t₀ ∧ C.cs t = C.cs t₀ := ⟨t₀, rfl, rfl⟩
        simp [hex]
      · have hno : ¬ ∃ t : Fin C.k, C.rs t = C.rs t₀ ∧ C.cs t = j := by
          rintro ⟨t, hr, hc⟩
          have ht := C.rs_inj _ _ hr
          subst ht
          exact hj hc.symm
        simp [hj, hno]
    rw [hfun, finSum_ite_eq]
  · simp only [hi, ↓reduceIte]
    rw [finSum_eq_zero_iff]
    intro j
    have hno : ¬ ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j := fun ⟨t, hr, _⟩ => hi ⟨t, hr⟩
    simp [hno]

theorem cycleNeg_rowSum {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) (i : Fin I) :
    rowSum (cycleNeg C) i = if ∃ t : Fin C.k, C.rs t = i then 1 else 0 := by
  classical
  simp only [rowSum, cycleNeg]
  have hk0 : 0 < C.k := by have := C.hk; omega
  by_cases hi : ∃ t : Fin C.k, C.rs t = i
  · simp only [hi, ↓reduceIte]
    obtain ⟨t₁, rfl⟩ := hi
    obtain ⟨t₀, ht₀⟩ := nextFin_surj hk0 t₁
    have hfun : (fun j : Fin J =>
        if ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs t₁ ∧ C.cs t = j then 1 else 0) =
        (fun j : Fin J => if j = C.cs t₀ then 1 else 0) := by
      funext j
      by_cases hj : j = C.cs t₀
      · subst hj
        have hex : ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs t₁ ∧ C.cs t = C.cs t₀ :=
          ⟨t₀, by rw [ht₀], rfl⟩
        simp [hex]
      · have hno : ¬ ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs t₁ ∧ C.cs t = j := by
          rintro ⟨t, hr, hc⟩
          have hnt : nextFin hk0 t = t₁ := C.rs_inj _ _ hr
          have ht : t = t₀ := nextFin_inj hk0 (hnt.trans ht₀.symm)
          subst ht
          exact hj hc.symm
        simp [hj, hno]
    rw [hfun, finSum_ite_eq]
  · simp only [hi, ↓reduceIte]
    rw [finSum_eq_zero_iff]
    intro j
    have hno : ¬ ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j :=
      fun ⟨t, hr, _⟩ => hi ⟨nextFin hk0 t, hr⟩
    simp [hno]

theorem cyclePos_colSum {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) (j : Fin J) :
    colSum (cyclePos C) j = if ∃ t : Fin C.k, C.cs t = j then 1 else 0 := by
  classical
  simp only [colSum, cyclePos]
  by_cases hj : ∃ t : Fin C.k, C.cs t = j
  · simp only [hj, ↓reduceIte]
    obtain ⟨t₀, rfl⟩ := hj
    have hfun : (fun i : Fin I => if ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = C.cs t₀ then 1 else 0) =
                (fun i : Fin I => if i = C.rs t₀ then 1 else 0) := by
      funext i
      by_cases hi : i = C.rs t₀
      · subst hi
        have hex : ∃ t : Fin C.k, C.rs t = C.rs t₀ ∧ C.cs t = C.cs t₀ := ⟨t₀, rfl, rfl⟩
        simp [hex]
      · have hno : ¬ ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = C.cs t₀ := by
          rintro ⟨t, hr, hc⟩
          have ht := C.cs_inj _ _ hc
          subst ht
          exact hi hr.symm
        simp [hi, hno]
    rw [hfun, finSum_ite_eq]
  · simp only [hj, ↓reduceIte]
    rw [finSum_eq_zero_iff]
    intro i
    have hno : ¬ ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j := fun ⟨t, _, hc⟩ => hj ⟨t, hc⟩
    simp [hno]

theorem cycleNeg_colSum {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) (j : Fin J) :
    colSum (cycleNeg C) j = if ∃ t : Fin C.k, C.cs t = j then 1 else 0 := by
  classical
  simp only [colSum, cycleNeg]
  have hk0 : 0 < C.k := by have := C.hk; omega
  by_cases hj : ∃ t : Fin C.k, C.cs t = j
  · simp only [hj, ↓reduceIte]
    obtain ⟨t₀, rfl⟩ := hj
    have hfun : (fun i : Fin I =>
        if ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = C.cs t₀ then 1 else 0) =
        (fun i : Fin I => if i = C.rs (nextFin hk0 t₀) then 1 else 0) := by
      funext i
      by_cases hi : i = C.rs (nextFin hk0 t₀)
      · subst hi
        have hex : ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs (nextFin hk0 t₀) ∧ C.cs t = C.cs t₀ :=
          ⟨t₀, rfl, rfl⟩
        simp [hex]
      · have hno : ¬ ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = C.cs t₀ := by
          rintro ⟨t, hr, hc⟩
          have ht := C.cs_inj _ _ hc
          subst ht
          exact hi hr.symm
        simp [hi, hno]
    rw [hfun, finSum_ite_eq]
  · simp only [hj, ↓reduceIte]
    rw [finSum_eq_zero_iff]
    intro i
    have hno : ¬ ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j :=
      fun ⟨t, _, hc⟩ => hj ⟨t, hc⟩
    simp [hno]

theorem cyclePos_SameFiber_cycleNeg {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) :
    SameFiber (cyclePos C) (cycleNeg C) :=
  ⟨fun i => by rw [cyclePos_rowSum, cycleNeg_rowSum],
   fun j => by rw [cyclePos_colSum, cycleNeg_colSum]⟩

theorem cyclePos_totalSum {I J : Nat} {E : Fin I → Fin J → Prop} (C : SimpleCycle E) :
    totalSum (cyclePos C) = C.k := by
  classical
  simp only [totalSum]
  rw [finSum_congr (fun i => cyclePos_rowSum C i)]
  -- Sum of indicator of range of injective C.rs : Fin C.k -> Fin I equals C.k
  have h : ∀ (m : Nat) (f : Fin m → Fin I), (∀ a b, f a = f b → a = b) →
      finSum (fun i : Fin I => if ∃ t : Fin m, f t = i then 1 else 0) = m := by
    intro m
    induction m with
    | zero =>
      intro f _
      rw [finSum_eq_zero_iff]
      intro i
      have hno : ¬ ∃ t : Fin 0, f t = i := fun ⟨t, _⟩ => Fin.elim0 t
      simp [hno]
    | succ m ih =>
      intro f hf
      let f' : Fin m → Fin I := fun t => f t.castSucc
      have hf' : ∀ a b, f' a = f' b → a = b := fun a b h =>
        Fin.castSucc_inj.mp (hf _ _ h)
      have hlast_not : ¬ ∃ t : Fin m, f' t = f (Fin.last m) := by
        rintro ⟨t, ht⟩
        exact castSucc_ne_last t (hf _ _ ht)
      have hstep :
          (fun i : Fin I => if ∃ t : Fin (m + 1), f t = i then 1 else 0) =
          (fun i : Fin I => (if ∃ t : Fin m, f' t = i then 1 else 0) +
                            (if i = f (Fin.last m) then 1 else 0)) := by
        funext i
        by_cases hi : i = f (Fin.last m)
        · subst hi
          have hex : ∃ t : Fin (m + 1), f t = f (Fin.last m) := ⟨Fin.last m, rfl⟩
          simp [hex, hlast_not]
        · have hiff : (∃ t : Fin (m + 1), f t = i) ↔ (∃ t : Fin m, f' t = i) := by
            constructor
            · rintro ⟨t, ht⟩
              refine Fin.lastCases ?_ ?_ t ht
              · intro h1; exact False.elim (hi h1.symm)
              · intro t' ht'; exact ⟨t', ht'⟩
            · rintro ⟨t', ht'⟩; exact ⟨t'.castSucc, ht'⟩
          by_cases h1 : ∃ t : Fin m, f' t = i
          · have h2 := hiff.mpr h1
            simp [h1, h2, hi]
          · have h2 : ¬ ∃ t : Fin (m + 1), f t = i := fun h => h1 (hiff.mp h)
            simp [h1, h2, hi]
      rw [hstep, finSum_add, finSum_ite_eq, ih f' hf']
  exact h C.k C.rs C.rs_inj

noncomputable def applyCycle {I J : Nat} {E : Fin I → Fin J → Prop}
    (C : SimpleCycle E) (u : Table I J) : Table I J :=
  addTable (subTable u (cyclePos C)) (cycleNeg C)

theorem applyCycle_Supported {I J : Nat} {E : Fin I → Fin J → Prop}
    (C : SimpleCycle E) {u : Table I J} (hu : Supported E u) :
    Supported E (applyCycle C u) :=
  Supported_addTable (Supported_subTable hu) (cycleNeg_Supported C)

theorem applyCycle_SameFiber {I J : Nat} {E : Fin I → Fin J → Prop}
    (C : SimpleCycle E) {u : Table I J} (hle : leTable (cyclePos C) u) :
    SameFiber u (applyCycle C u) := by
  have h1 : SameFiber (addTable (cyclePos C) (subTable u (cyclePos C)))
                      (addTable (cycleNeg C) (subTable u (cyclePos C))) :=
    SameFiber_addTable (cyclePos_SameFiber_cycleNeg C)
  rw [addTable_comm (cycleNeg C), addTable_subTable hle] at h1
  exact h1

/-- Pigeonhole principle on Fin n: any function Nat -> Fin n repeats within 0..n. -/
theorem pigeonhole_fin {n : Nat} (f : Nat → Fin n) :
    ∃ p q : Nat, p < q ∧ q ≤ n ∧ f p = f q := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    by_cases hlast : ∃ a b : Nat, a < b ∧ b ≤ n + 1 ∧ f a = Fin.last n ∧ f b = Fin.last n
    · obtain ⟨a, b, hab, hbn, ha, hb⟩ := hlast
      exact ⟨a, b, hab, hbn, ha.trans hb.symm⟩
    · -- At most one index in 0..n+1 maps to Fin.last n
      by_cases hex : ∃ m : Nat, m ≤ n + 1 ∧ f m = Fin.last n
      · obtain ⟨m, hmn, hfm⟩ := hex
        -- Define g : Nat -> Fin n skipping m
        let idx : Nat → Nat := fun t => if t < m then t else t + 1
        have hidx_ne : ∀ t, t ≤ n → idx t ≠ m := by
          intro t _; simp only [idx]; split <;> omega
        have hidx_le : ∀ t, t ≤ n → idx t ≤ n + 1 := by
          intro t ht; simp only [idx]; split <;> omega
        have hidx_not_last : ∀ t, t ≤ n → f (idx t) ≠ Fin.last n := by
          intro t ht heq
          have hne := hidx_ne t ht
          by_cases hlt : idx t < m
          · exact hlast ⟨idx t, m, hlt, hmn, heq, hfm⟩
          · exact hlast ⟨m, idx t, by omega, hidx_le t ht, hfm, heq⟩
        let g : Nat → Fin n := fun t =>
          if h : t ≤ n then
            ⟨(f (idx t)).val, by
              have hne := hidx_not_last t h
              have hlt := (f (idx t)).isLt
              apply Classical.byContradiction
              intro hge
              have hv : (f (idx t)).val = n := by omega
              exact hne (Fin.ext hv)⟩
          else ⟨0, by
            by_cases hn : n = 0
            · subst hn
              exfalso
              have h0 : f 0 = Fin.last 0 := Fin.ext (by omega)
              have h1 : f 1 = Fin.last 0 := Fin.ext (by omega)
              exact hlast ⟨0, 1, by omega, by omega, h0, h1⟩
            · omega⟩
        obtain ⟨p, q, hpq, hqn, hgpq⟩ := ih g
        have hpn : p ≤ n := by omega
        have hv : (f (idx p)).val = (f (idx q)).val := by
          have := congrArg Fin.val hgpq
          simp only [g, hpn, hqn, ↓reduceDIte] at this
          exact this
        have hidx_lt : idx p < idx q := by
          simp only [idx]; split <;> split <;> omega
        exact ⟨idx p, idx q, hidx_lt, hidx_le q hqn, Fin.ext hv⟩
      · -- No index in 0..n+1 maps to Fin.last n
        let g : Nat → Fin n := fun t =>
          if h : t ≤ n then
            ⟨(f t).val, by
              have hlt := (f t).isLt
              apply Classical.byContradiction
              intro hge
              have hv : (f t).val = n := by omega
              exact hex ⟨t, by omega, Fin.ext hv⟩⟩
          else ⟨0, by
            by_cases hn : n = 0
            · subst hn
              exfalso
              exact hex ⟨0, by omega, Fin.ext (by omega)⟩
            · omega⟩
        obtain ⟨p, q, hpq, hqn, hgpq⟩ := ih g
        have hpn : p ≤ n := by omega
        have hv : (f p).val = (f q).val := by
          have := congrArg Fin.val hgpq
          simp only [g, hpn, hqn, ↓reduceDIte] at this
          exact this
        exact ⟨p, q, hpq, by omega, Fin.ext hv⟩

/-- Minimum witness of a nonempty Nat predicate. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ d, d < m → ¬ P d := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ d, d < n ∧ P d
    · obtain ⟨d, hdn, hd⟩ := hlt
      exact ih d hdn hd
    · exact ⟨n, hn, fun d hdn hd => hlt ⟨d, hdn, hd⟩⟩

/-- Conformal simple even-cycle extraction:
    for any two distinct supported tables in the same fiber, there exists a simple even cycle C
    in E with y < x on C⁺ and x < y on C⁻. -/
theorem conformal_cycle_exists {I J : Nat} {E : Fin I → Fin J → Prop}
    {x y : Table I J} (hx : Supported E x) (hy : Supported E y)
    (hf : SameFiber x y) (hne : x ≠ y) :
    ∃ C : SimpleCycle E,
      (∀ t : Fin C.k, y (C.rs t) (C.cs t) < x (C.rs t) (C.cs t)) ∧
      (∀ t : Fin C.k, x (C.rs (nextFin (by have := C.hk; omega) t)) (C.cs t) <
                      y (C.rs (nextFin (by have := C.hk; omega) t)) (C.cs t)) := by
  classical
  -- Step 1: Find an initial cell (i0, j0) with y i0 j0 < x i0 j0
  have hstart : ∃ i₀ : Fin I, ∃ j₀ : Fin J, y i₀ j₀ < x i₀ j₀ := by
    apply Classical.byContradiction
    intro hno
    have hle : ∀ i j, x i j ≤ y i j := by
      intro i j
      by_cases hlt : y i j < x i j
      · exact False.elim (hno ⟨i, j, hlt⟩)
      · omega
    apply hne
    funext i j
    exact finSum_eq_of_le_of_sum_eq (fun j' => hle i j') (hf.1 i) j
  obtain ⟨i₀, j₀, h0⟩ := hstart
  -- Step 2: Build alternating walk (r t, c t) with y (r t) (c t) < x (r t) (c t)
  -- and x (r (t+1)) (c t) < y (r (t+1)) (c t).
  let step : (p : { p : Fin I × Fin J // y p.1 p.2 < x p.1 p.2 }) →
      { q : Fin I × Fin J // y q.1 q.2 < x q.1 q.2 ∧ x q.1 p.1.2 < y q.1 p.1.2 } := fun p =>
    let r' := Classical.choose (exists_lt_of_sum_eq_of_gt (hf.2 p.1.2) p.2)
    let hr' : x r' p.1.2 < y r' p.1.2 :=
      Classical.choose_spec (exists_lt_of_sum_eq_of_gt (hf.2 p.1.2) p.2)
    let c' := Classical.choose (exists_lt_of_sum_eq_of_gt (hf.1 r').symm hr')
    let hc' : y r' c' < x r' c' :=
      Classical.choose_spec (exists_lt_of_sum_eq_of_gt (hf.1 r').symm hr')
    ⟨(r', c'), hc', hr'⟩
  let walk : Nat → { p : Fin I × Fin J // y p.1 p.2 < x p.1 p.2 } :=
    Nat.rec ⟨(i₀, j₀), h0⟩ (fun _ cur => ⟨(step cur).1, (step cur).2.1⟩)
  let r : Nat → Fin I := fun t => (walk t).1.1
  let c : Nat → Fin J := fun t => (walk t).1.2
  have hpos_w : ∀ t, y (r t) (c t) < x (r t) (c t) := fun t => (walk t).2
  have hneg_w : ∀ t, x (r (t + 1)) (c t) < y (r (t + 1)) (c t) := fun t => (step (walk t)).2.2
  -- Step 3: Pigeonhole gives a repeat; pick minimal d = q - p >= 1 with r p = r q or c p = c q
  have hrep : ∃ d, 1 ≤ d ∧ ∃ p, r p = r (p + d) ∨ c p = c (p + d) := by
    obtain ⟨p, q, hpq, _, hrpq⟩ := pigeonhole_fin r
    refine ⟨q - p, by omega, p, Or.inl ?_⟩
    exact hrpq.trans (congrArg r (by omega))
  obtain ⟨d, ⟨hd1, ⟨p, hp⟩⟩, hmin⟩ := exists_min_nat (fun d => 1 ≤ d ∧ ∃ p, r p = r (p + d) ∨ c p = c (p + d)) hrep
  have hd2 : 2 ≤ d := by
    by_cases h1 : d = 1
    · subst h1
      rcases hp with hr | hc
      · have h1 := hpos_w p
        have h2 := hneg_w p
        rw [← hr] at h2; omega
      · have h1 := hneg_w p
        have h2 := hpos_w (p + 1)
        rw [← hc] at h2; omega
    · omega
  have hdist : ∀ a b, a < b → b - a < d → r a ≠ r b ∧ c a ≠ c b := by
    intro a b hab hlt
    have hno := hmin (b - a) hlt
    constructor
    · intro h
      apply hno
      refine ⟨by omega, a, Or.inl ?_⟩
      have : a + (b - a) = b := by omega
      rw [this]; exact h
    · intro h
      apply hno
      refine ⟨by omega, a, Or.inr ?_⟩
      have : a + (b - a) = b := by omega
      rw [this]; exact h
  have hEdge_pos : ∀ t, E (r t) (c t) := by
    intro t
    apply Classical.byContradiction
    intro hneE
    have h0' := hx (r t) (c t) hneE
    have := hpos_w t; omega
  have hEdge_neg : ∀ t, E (r (t + 1)) (c t) := by
    intro t
    apply Classical.byContradiction
    intro hneE
    have h0' := hy (r (t + 1)) (c t) hneE
    have := hneg_w t; omega
  -- Step 4: Two cases: r p = r (p + d) or c p = c (p + d)
  rcases hp with hr_eq | hc_eq
  · -- Case 1: r p = r (p + d)
    refine ⟨{
      k := d
      hk := hd2
      rs := fun t => r (p + t.val)
      cs := fun t => c (p + t.val)
      rs_inj := fun a b hab => by
        apply Fin.ext
        by_cases hlt : a.val < b.val
        · exact False.elim ((hdist (p + a.val) (p + b.val) (by omega) (by omega)).1 hab)
        · by_cases hgt : b.val < a.val
          · exact False.elim ((hdist (p + b.val) (p + a.val) (by omega) (by omega)).1 hab.symm)
          · omega
      cs_inj := fun a b hab => by
        apply Fin.ext
        by_cases hlt : a.val < b.val
        · exact False.elim ((hdist (p + a.val) (p + b.val) (by omega) (by omega)).2 hab)
        · by_cases hgt : b.val < a.val
          · exact False.elim ((hdist (p + b.val) (p + a.val) (by omega) (by omega)).2 hab.symm)
          · omega
      hpos := fun t => hEdge_pos (p + t.val)
      hneg := fun t => by
        simp only [nextFin]
        by_cases ht : t.val + 1 < d
        · rw [Nat.mod_eq_of_lt ht]
          have : p + (t.val + 1) = (p + t.val) + 1 := by omega
          rw [this]; exact hEdge_neg (p + t.val)
        · have htd : t.val + 1 = d := by omega
          rw [htd, Nat.mod_self, Nat.add_zero, hr_eq]
          have : p + d = (p + t.val) + 1 := by omega
          rw [this]; exact hEdge_neg (p + t.val)
    }, fun t => hpos_w (p + t.val), fun t => by
      simp only [nextFin]
      have htlt : t.val < d := t.isLt
      by_cases ht : t.val + 1 < d
      · rw [Nat.mod_eq_of_lt ht]
        have : p + (t.val + 1) = (p + t.val) + 1 := by omega
        rw [this]; exact hneg_w (p + t.val)
      · have htd : t.val + 1 = d := by omega
        rw [htd, Nat.mod_self, Nat.add_zero, hr_eq]
        have : p + d = (p + t.val) + 1 := by omega
        rw [this]; exact hneg_w (p + t.val)⟩
  · -- Case 2: c p = c (p + d)
    refine ⟨{
      k := d
      hk := hd2
      rs := fun t => r (p + 1 + t.val)
      cs := fun t => c (p + 1 + t.val)
      rs_inj := fun a b hab => by
        apply Fin.ext
        by_cases hlt : a.val < b.val
        · exact False.elim ((hdist (p + 1 + a.val) (p + 1 + b.val) (by omega) (by omega)).1 hab)
        · by_cases hgt : b.val < a.val
          · exact False.elim ((hdist (p + 1 + b.val) (p + 1 + a.val) (by omega) (by omega)).1 hab.symm)
          · omega
      cs_inj := fun a b hab => by
        apply Fin.ext
        by_cases hlt : a.val < b.val
        · exact False.elim ((hdist (p + 1 + a.val) (p + 1 + b.val) (by omega) (by omega)).2 hab)
        · by_cases hgt : b.val < a.val
          · exact False.elim ((hdist (p + 1 + b.val) (p + 1 + a.val) (by omega) (by omega)).2 hab.symm)
          · omega
      hpos := fun t => hEdge_pos (p + 1 + t.val)
      hneg := fun t => by
        simp only [nextFin]
        by_cases ht : t.val + 1 < d
        · rw [Nat.mod_eq_of_lt ht]
          have : p + 1 + (t.val + 1) = (p + 1 + t.val) + 1 := by omega
          rw [this]; exact hEdge_neg (p + 1 + t.val)
        · have htd : t.val + 1 = d := by omega
          rw [htd, Nat.mod_self, Nat.add_zero]
          have hceq : p + 1 + t.val = p + d := by omega
          rw [hceq, ← hc_eq]
          exact hEdge_neg p
    }, fun t => hpos_w (p + 1 + t.val), fun t => by
      simp only [nextFin]
      have htlt : t.val < d := t.isLt
      by_cases ht : t.val + 1 < d
      · rw [Nat.mod_eq_of_lt ht]
        have : p + 1 + (t.val + 1) = (p + 1 + t.val) + 1 := by omega
        rw [this]; exact hneg_w (p + 1 + t.val)
      · have htd : t.val + 1 = d := by omega
        rw [htd, Nat.mod_self, Nat.add_zero]
        have hceq : p + 1 + t.val = p + d := by omega
        rw [hceq, ← hc_eq]
        exact hneg_w p⟩

def l1Dist {I J : Nat} (x y : Table I J) : Nat :=
  finSum (fun i => finSum (fun j => (x i j - y i j) + (y i j - x i j)))

theorem l1Dist_applyCycle_lt {I J : Nat} {E : Fin I → Fin J → Prop}
    {x y : Table I J} (C : SimpleCycle E)
    (hpos : ∀ t : Fin C.k, y (C.rs t) (C.cs t) < x (C.rs t) (C.cs t))
    (hneg : ∀ t : Fin C.k, x (C.rs (nextFin (by have := C.hk; omega) t)) (C.cs t) <
                           y (C.rs (nextFin (by have := C.hk; omega) t)) (C.cs t)) :
    l1Dist (applyCycle C x) y < l1Dist x y := by
  classical
  have hk0 : 0 < C.k := by have := C.hk; omega
  have hcell_le : ∀ i j,
      ((applyCycle C x i j - y i j) + (y i j - applyCycle C x i j)) ≤
      ((x i j - y i j) + (y i j - x i j)) := by
    intro i j
    simp only [applyCycle, addTable, subTable]
    by_cases hp : cyclePos C i j = 1
    · have hn : cycleNeg C i j = 0 := by
        have hdis := cyclePos_disjoint_cycleNeg C i j
        simp only [cycleNeg] at hdis ⊢
        split
        · exfalso; exact hdis ⟨hp, by simp [*]⟩
        · rfl
      simp only [cyclePos] at hp
      split at hp
      · rename_i h
        obtain ⟨t, rfl, rfl⟩ := h
        have hlt := hpos t
        rw [cyclePos_at C t, hn]; omega
      · simp at hp
    · have hp0 : cyclePos C i j = 0 := by
        simp only [cyclePos] at hp ⊢
        split at hp <;> simp_all
      by_cases hn : cycleNeg C i j = 1
      · simp only [cycleNeg] at hn
        split at hn
        · rename_i h
          obtain ⟨t, rfl, rfl⟩ := h
          have hlt := hneg t
          rw [hp0, cycleNeg_at C t]; omega
        · simp at hn
      · have hn0 : cycleNeg C i j = 0 := by
          simp only [cycleNeg] at hn ⊢
          split at hn <;> simp_all
        rw [hp0, hn0]; omega
  -- Strictly smaller at (C.rs 0, C.cs 0)
  let t0 : Fin C.k := ⟨0, hk0⟩
  have hstrict :
      ((applyCycle C x (C.rs t0) (C.cs t0) - y (C.rs t0) (C.cs t0)) +
       (y (C.rs t0) (C.cs t0) - applyCycle C x (C.rs t0) (C.cs t0))) <
      ((x (C.rs t0) (C.cs t0) - y (C.rs t0) (C.cs t0)) +
       (y (C.rs t0) (C.cs t0) - x (C.rs t0) (C.cs t0))) := by
    simp only [applyCycle, addTable, subTable]
    have hp := cyclePos_at C t0
    have hn : cycleNeg C (C.rs t0) (C.cs t0) = 0 := by
      have hdis := cyclePos_disjoint_cycleNeg C (C.rs t0) (C.cs t0)
      simp only [cycleNeg] at hdis ⊢
      split
      · exfalso; exact hdis ⟨hp, by simp [*]⟩
      · rfl
    have hlt := hpos t0
    rw [hp, hn]; omega
  -- Sum over cells: if a <= b everywhere and a < b at one point, sum a < sum b
  have hrow_le : ∀ i,
      finSum (fun j => (applyCycle C x i j - y i j) + (y i j - applyCycle C x i j)) ≤
      finSum (fun j => (x i j - y i j) + (y i j - x i j)) :=
    fun i => finSum_le_finSum (fun j => hcell_le i j)
  have hrow_strict :
      finSum (fun j => (applyCycle C x (C.rs t0) j - y (C.rs t0) j) +
                       (y (C.rs t0) j - applyCycle C x (C.rs t0) j)) <
      finSum (fun j => (x (C.rs t0) j - y (C.rs t0) j) +
                       (y (C.rs t0) j - x (C.rs t0) j)) := by
    have hle := hrow_le (C.rs t0)
    by_cases heq :
        finSum (fun j => (applyCycle C x (C.rs t0) j - y (C.rs t0) j) +
                         (y (C.rs t0) j - applyCycle C x (C.rs t0) j)) =
        finSum (fun j => (x (C.rs t0) j - y (C.rs t0) j) +
                         (y (C.rs t0) j - x (C.rs t0) j))
    · have hpt := finSum_eq_of_le_of_sum_eq (fun j => hcell_le (C.rs t0) j) heq (C.cs t0)
      omega
    · omega
  have htot_le : l1Dist (applyCycle C x) y ≤ l1Dist x y :=
    finSum_le_finSum hrow_le
  by_cases heq : l1Dist (applyCycle C x) y = l1Dist x y
  · have hpt := finSum_eq_of_le_of_sum_eq hrow_le heq (C.rs t0)
    omega
  · omega

/-! ## Section 4: 4-Cycle Basic Moves and Chord Splitting -/

theorem four_cycle_basic_step {I J : Nat} {E : Fin I → Fin J → Prop}
    (C : SimpleCycle E) (hk2 : C.k = 2) {u : Table I J} (hle : leTable (cyclePos C) u) :
    BasicStep E u (applyCycle C u) := by
  classical
  have hk0 : 0 < C.k := by omega
  let t0 : Fin C.k := ⟨0, by omega⟩
  let t1 : Fin C.k := ⟨1, by omega⟩
  have hnext0 : nextFin hk0 t0 = t1 := by
    apply Fin.ext; simp only [nextFin, t0, t1]; rw [hk2]
  have hnext1 : nextFin hk0 t1 = t0 := by
    apply Fin.ext; simp only [nextFin, t0, t1]; rw [hk2]
  have ht01 : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; simp [t0, t1] at this
  have hri : C.rs t1 ≠ C.rs t0 := fun h => ht01 (C.rs_inj _ _ h).symm
  have hcj : C.cs t0 ≠ C.cs t1 := fun h => ht01 (C.cs_inj _ _ h)
  have hE11 : E (C.rs t1) (C.cs t0) := hnext0 ▸ C.hneg t0
  have hE12 : E (C.rs t1) (C.cs t1) := C.hpos t1
  have hE21 : E (C.rs t0) (C.cs t0) := C.hpos t0
  have hE22 : E (C.rs t0) (C.cs t1) := hnext1 ▸ C.hneg t1
  have hu12 : 1 ≤ u (C.rs t1) (C.cs t1) := by
    have := hle (C.rs t1) (C.cs t1); rw [cyclePos_at C t1] at this; exact this
  have hu21 : 1 ≤ u (C.rs t0) (C.cs t0) := by
    have := hle (C.rs t0) (C.cs t0); rw [cyclePos_at C t0] at this; exact this
  refine ⟨C.rs t1, C.rs t0, C.cs t0, C.cs t1, hri, hcj, hE11, hE12, hE21, hE22, hu12, hu21, ?_⟩
  intro i j
  have hall : ∀ t : Fin C.k, t = t0 ∨ t = t1 := by
    intro t
    have hlt : t.val < 2 := hk2 ▸ t.isLt
    by_cases h0 : t.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by simp only [t1]; omega))
  have hp_iff : (∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j) ↔
      (i = C.rs t1 ∧ j = C.cs t1) ∨ (i = C.rs t0 ∧ j = C.cs t0) := by
    constructor
    · rintro ⟨t, rfl, rfl⟩
      rcases hall t with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨t1, rfl, rfl⟩
      · exact ⟨t0, rfl, rfl⟩
  have hn_iff : (∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j) ↔
      (i = C.rs t1 ∧ j = C.cs t0) ∨ (i = C.rs t0 ∧ j = C.cs t1) := by
    constructor
    · rintro ⟨t, rfl, rfl⟩
      rcases hall t with rfl | rfl
      · exact Or.inl ⟨by rw [hnext0], rfl⟩
      · exact Or.inr ⟨by rw [hnext1], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨t0, by rw [hnext0], rfl⟩
      · exact ⟨t1, by rw [hnext1], rfl⟩
  simp only [applyCycle, addTable, subTable, cyclePos, cycleNeg]
  by_cases h1 : (i = C.rs t1 ∧ j = C.cs t0) ∨ (i = C.rs t0 ∧ j = C.cs t1)
  · have h2 : ¬ ((i = C.rs t1 ∧ j = C.cs t1) ∨ (i = C.rs t0 ∧ j = C.cs t0)) := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩); exact hcj h; exact hri h
      · rintro (⟨h, _⟩ | ⟨_, h⟩); exact hri h.symm; exact hcj h.symm
    have hpn : ¬ ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j := fun h => h2 (hp_iff.mp h)
    have hnn : ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j := hn_iff.mpr h1
    simp [h1, hpn, hnn]
  · have hnn : ¬ ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j := fun h => h1 (hn_iff.mp h)
    by_cases h2 : (i = C.rs t1 ∧ j = C.cs t1) ∨ (i = C.rs t0 ∧ j = C.cs t0)
    · have hpn : ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j := hp_iff.mpr h2
      simp [h1, h2, hpn, hnn]
    · have hpn : ¬ ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j := fun h => h2 (hp_iff.mp h)
      simp [h1, h2, hpn, hnn]

/-- Helper for modular arithmetic on Fin k. -/
theorem mod_add_shift {k a b : Nat} (hk : 0 < k) (ha : a < k) (hb : b < k) :
    (a + (b + k - a) % k) % k = b := by
  by_cases hab : a ≤ b
  · have h1 : (b + k - a) % k = b - a := by
      have : b + k - a = (b - a) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : a + (b - a) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have h1 : (b + k - a) % k = b + k - a := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : a + (b + k - a) = b + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem mod_eq_sub_of_ge {k n : Nat} (h1 : k ≤ n) (h2 : n < 2 * k) :
    n % k = n - k := by
  calc n % k = ((n - k) + k) % k := by rw [Nat.sub_add_cancel h1]
    _ = (n - k) % k := Nat.add_mod_right _ _
    _ = n - k := Nat.mod_eq_of_lt (by omega)

theorem mod_add_inj {k a x y : Nat} (ha : a < k) (hx : x < k) (hy : y < k)
    (h : (a + x) % k = (a + y) % k) : x = y := by
  by_cases c1 : a + x < k <;> by_cases c2 : a + y < k
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h; omega
  · rw [Nat.mod_eq_of_lt c1, mod_eq_sub_of_ge (by omega) (by omega)] at h; omega
  · rw [mod_eq_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt c2] at h; omega
  · rw [mod_eq_sub_of_ge (by omega) (by omega), mod_eq_sub_of_ge (by omega) (by omega)] at h; omega

theorem chord_split {I J : Nat} {E : Fin I → Fin J → Prop}
    (C : SimpleCycle E) (hk3 : 3 ≤ C.k) (hni : ¬ IsInduced C) :
    ∃ C₁ C₂ : SimpleCycle E,
      C₁.k < C.k ∧ C₂.k < C.k ∧
      (∀ u : Table I J, leTable (cyclePos C) u →
        leTable (cyclePos C₁) u ∧
        leTable (cyclePos C₂) (applyCycle C₁ u) ∧
        applyCycle C₂ (applyCycle C₁ u) = applyCycle C u) := by
  classical
  have hk0 : 0 < C.k := by omega
  have hex : ∃ a b : Fin C.k, E (C.rs a) (C.cs b) ∧ a ≠ b ∧ a ≠ nextFin hk0 b := by
    apply Classical.byContradiction
    intro hno
    apply hni
    intro a b hab
    apply Classical.byContradiction
    intro hnot
    exact hno ⟨a, b, hab, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  obtain ⟨a, b, hchord, hab_ne, hanext_ne⟩ := hex
  let m : Nat := (b.val + C.k - a.val) % C.k
  have hm_lt : m < C.k := Nat.mod_lt _ hk0
  have ham : (a.val + m) % C.k = b.val := mod_add_shift hk0 a.isLt b.isLt
  have hm_pos : 1 ≤ m := by
    by_cases h0 : m = 0
    · exfalso
      rw [h0, Nat.add_zero, Nat.mod_eq_of_lt a.isLt] at ham
      exact hab_ne (Fin.ext ham)
    · omega
  have hm_le : m ≤ C.k - 2 := by
    by_cases hlast : m = C.k - 1
    · exfalso
      apply hanext_ne
      apply Fin.ext
      simp only [nextFin]
      have h1 : (b.val + 1) % C.k = ((a.val + m) % C.k + 1) % C.k := by rw [ham]
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : a.val + m + 1 = a.val + C.k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    · omega
  -- Construct C₁ of length 2*(m+1)
  let k₁ : Nat := m + 1
  have hk₁2 : 2 ≤ k₁ := by omega
  have hk₁lt : k₁ < C.k := by omega
  let idx₁ : Fin k₁ → Fin C.k := fun t => ⟨(a.val + t.val) % C.k, Nat.mod_lt _ hk0⟩
  have hidx₁_inj : ∀ t₁ t₂ : Fin k₁, idx₁ t₁ = idx₁ t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    exact Fin.ext (mod_add_inj a.isLt (by have := t₁.isLt; omega) (by have := t₂.isLt; omega)
      (congrArg Fin.val h))
  have hidx₁_step : ∀ t : Fin k₁, t.val < m →
      idx₁ (nextFin (by omega) t) = nextFin hk0 (idx₁ t) := by
    intro t htm
    apply Fin.ext
    simp only [idx₁, nextFin]
    have hlt : t.val + 1 < k₁ := by omega
    rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc, ← Nat.mod_add_mod]
  have hidx₁_last : ∀ t : Fin k₁, t.val = m →
      idx₁ (nextFin (by omega) t) = a ∧ idx₁ t = b := by
    intro t htm
    constructor
    · apply Fin.ext; simp only [idx₁, nextFin]
      have htk : t.val + 1 = k₁ := by omega
      rw [htk, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
    · apply Fin.ext; simp only [idx₁, htm]; exact ham
  let C₁ : SimpleCycle E := {
    k := k₁
    hk := hk₁2
    rs := fun t => C.rs (idx₁ t)
    cs := fun t => C.cs (idx₁ t)
    rs_inj := fun t₁ t₂ h => hidx₁_inj t₁ t₂ (C.rs_inj _ _ h)
    cs_inj := fun t₁ t₂ h => hidx₁_inj t₁ t₂ (C.cs_inj _ _ h)
    hpos := fun t => C.hpos (idx₁ t)
    hneg := fun t => by
      by_cases htm : t.val < m
      · rw [hidx₁_step t htm]; exact C.hneg (idx₁ t)
      · have hteq : t.val = m := by have := t.isLt; omega
        obtain ⟨h1, h2⟩ := hidx₁_last t hteq
        rw [h1, h2]; exact hchord
  }
  -- Construct C₂ of length 2*(C.k - m)
  let k₂ : Nat := C.k - m
  have hk₂2 : 2 ≤ k₂ := by omega
  have hk₂lt : k₂ < C.k := by omega
  let ridx₂ : Fin k₂ → Fin C.k := fun t =>
    if t.val = 0 then a else ⟨(b.val + t.val) % C.k, Nat.mod_lt _ hk0⟩
  let cidx₂ : Fin k₂ → Fin C.k := fun t =>
    ⟨(b.val + t.val) % C.k, Nat.mod_lt _ hk0⟩
  have hcidx₂_inj : ∀ t₁ t₂ : Fin k₂, cidx₂ t₁ = cidx₂ t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    exact Fin.ext (mod_add_inj b.isLt (by have := t₁.isLt; omega) (by have := t₂.isLt; omega)
      (congrArg Fin.val h))
  have hshift_b : ∀ x : Nat, (b.val + x) % C.k = (a.val + (m + x)) % C.k := by
    intro x
    rw [← ham, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hridx₂_ne_a : ∀ t : Fin k₂, 1 ≤ t.val → (b.val + t.val) % C.k ≠ a.val := by
    intro t ht heq
    rw [hshift_b t.val] at heq
    have h0 : (a.val + (m + t.val)) % C.k = (a.val + 0) % C.k := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]; exact heq
    have hzero := mod_add_inj a.isLt (by have := t.isLt; omega) hk0 h0
    omega
  have hridx₂_inj : ∀ t₁ t₂ : Fin k₂, ridx₂ t₁ = ridx₂ t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [ridx₂, h1, h2, ↓reduceIte] at h
      exact False.elim (hridx₂_ne_a t₂ (by omega) (congrArg Fin.val h).symm)
    · simp only [ridx₂, h1, h2, ↓reduceIte] at h
      exact False.elim (hridx₂_ne_a t₁ (by omega) (congrArg Fin.val h))
    · simp only [ridx₂, h1, h2, ↓reduceIte] at h
      exact hcidx₂_inj t₁ t₂ h
  have hridx₂_step : ∀ t : Fin k₂,
      ridx₂ (nextFin (by omega) t) = nextFin hk0 (cidx₂ t) := by
    intro t
    by_cases ht : t.val + 1 < k₂
    · have hnt : (nextFin (by omega) t).val = t.val + 1 := by
        simp only [nextFin]; exact Nat.mod_eq_of_lt ht
      apply Fin.ext
      simp only [ridx₂]
      rw [hnt]
      have hne0 : t.val + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, cidx₂, nextFin]
      rw [← Nat.add_assoc, ← Nat.mod_add_mod]
    · have htl : t.val + 1 = k₂ := by have := t.isLt; omega
      have hnt : (nextFin (by omega) t).val = 0 := by
        simp only [nextFin, htl, Nat.mod_self]
      have hr : ridx₂ (nextFin (by omega) t) = a := by simp only [ridx₂]; rw [hnt]; simp
      rw [hr]
      apply Fin.ext
      simp only [nextFin, cidx₂]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hshift_b (t.val + 1)]
      have hsum : a.val + (m + (t.val + 1)) = a.val + C.k := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  let C₂ : SimpleCycle E := {
    k := k₂
    hk := hk₂2
    rs := fun t => C.rs (ridx₂ t)
    cs := fun t => C.cs (cidx₂ t)
    rs_inj := fun t₁ t₂ h => hridx₂_inj t₁ t₂ (C.rs_inj _ _ h)
    cs_inj := fun t₁ t₂ h => hcidx₂_inj t₁ t₂ (C.cs_inj _ _ h)
    hpos := fun t => by
      by_cases h0 : t.val = 0
      · have hr : ridx₂ t = a := by simp [ridx₂, h0]
        have hc : cidx₂ t = b :=
          Fin.ext (by simp [cidx₂, h0, Nat.mod_eq_of_lt b.isLt])
        rw [hr, hc]; exact hchord
      · have hr : ridx₂ t = cidx₂ t := by simp [ridx₂, cidx₂, h0]
        rw [hr]; exact C.hpos (cidx₂ t)
    hneg := fun t => by
      rw [hridx₂_step t]; exact C.hneg (cidx₂ t)
  }
  -- Partition of Fin C.k for cyclePos
  have hpart_pos : ∀ s : Fin C.k,
      (∃ t : Fin k₁, idx₁ t = s) ↔ ¬ (∃ t : Fin k₂, 1 ≤ t.val ∧ cidx₂ t = s) := by
    intro s
    let d : Nat := (s.val + C.k - a.val) % C.k
    have hd_lt : d < C.k := Nat.mod_lt _ hk0
    have had : (a.val + d) % C.k = s.val := mod_add_shift hk0 a.isLt s.isLt
    constructor
    · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂ge, ht₂⟩
      have h1 : (a.val + t₁.val) % C.k = (a.val + (m + t₂.val)) % C.k := by
        rw [← hshift_b t₂.val]
        exact congrArg Fin.val (ht₁.trans ht₂.symm)
      have heq := mod_add_inj a.isLt (by have := t₁.isLt; omega) (by have := t₂.isLt; omega) h1
      have := t₁.isLt; omega
    · intro hno
      by_cases hdm : d ≤ m
      · exact ⟨⟨d, by omega⟩, Fin.ext had⟩
      · exfalso
        apply hno
        refine ⟨⟨d - m, by dsimp [k₂]; exact Nat.sub_lt_sub_right (by omega) hd_lt⟩, by dsimp; omega, ?_⟩
        apply Fin.ext
        simp only [cidx₂]
        rw [hshift_b (d - m)]
        have : m + (d - m) = d := by omega
        rw [this]; exact had
  -- Partition of Fin C.k for cycleNeg
  have hpart_neg : ∀ s : Fin C.k,
      (∃ t : Fin k₁, t.val < m ∧ idx₁ t = s) ↔ ¬ (∃ t : Fin k₂, cidx₂ t = s) := by
    intro s
    let d : Nat := (s.val + C.k - a.val) % C.k
    have hd_lt : d < C.k := Nat.mod_lt _ hk0
    have had : (a.val + d) % C.k = s.val := mod_add_shift hk0 a.isLt s.isLt
    constructor
    · rintro ⟨t₁, ht₁lt, ht₁⟩ ⟨t₂, ht₂⟩
      have h1 : (a.val + t₁.val) % C.k = (a.val + (m + t₂.val)) % C.k := by
        rw [← hshift_b t₂.val]
        exact congrArg Fin.val (ht₁.trans ht₂.symm)
      have heq := mod_add_inj a.isLt (by omega) (by have := t₂.isLt; omega) h1
      omega
    · intro hno
      by_cases hdm : d < m
      · exact ⟨⟨d, by omega⟩, hdm, Fin.ext had⟩
      · exfalso
        apply hno
        refine ⟨⟨d - m, by omega⟩, ?_⟩
        apply Fin.ext
        simp only [cidx₂]
        rw [hshift_b (d - m)]
        have : m + (d - m) = d := by omega
        rw [this]; exact had
  -- Pointwise equations relating C₁, C₂, and C
  have hpos_eq : ∀ i j,
      cyclePos C₁ i j + cyclePos C₂ i j =
      cyclePos C i j + (if i = C.rs a ∧ j = C.cs b then 1 else 0) := by
    intro i j
    have hC1 : (∃ t : Fin C₁.k, C₁.rs t = i ∧ C₁.cs t = j) ↔
        (∃ s : Fin C.k, C.rs s = i ∧ C.cs s = j ∧ ∃ t : Fin k₁, idx₁ t = s) := by
      constructor
      · rintro ⟨t, hr, hc⟩; exact ⟨idx₁ t, hr, hc, t, rfl⟩
      · rintro ⟨s, hr, hc, t, rfl⟩; exact ⟨t, hr, hc⟩
    have hC2 : (∃ t : Fin C₂.k, C₂.rs t = i ∧ C₂.cs t = j) ↔
        (i = C.rs a ∧ j = C.cs b) ∨
        (∃ s : Fin C.k, C.rs s = i ∧ C.cs s = j ∧ ∃ t : Fin k₂, 1 ≤ t.val ∧ cidx₂ t = s) := by
      constructor
      · rintro ⟨t, hr, hc⟩
        by_cases h0 : t.val = 0
        · left
          have hrt : ridx₂ t = a := by simp [ridx₂, h0]
          have hct : cidx₂ t = b := Fin.ext (by simp [cidx₂, h0, Nat.mod_eq_of_lt b.isLt])
          exact ⟨by simpa [C₂, hrt] using hr.symm, by simpa [C₂, hct] using hc.symm⟩
        · right
          have hrt : ridx₂ t = cidx₂ t := by simp [ridx₂, cidx₂, h0]
          exact ⟨cidx₂ t, by simpa [C₂, hrt] using hr, hc, t, by omega, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨s, hr, hc, t, htge, rfl⟩)
        · refine ⟨⟨0, by dsimp [C₂, k₂]; omega⟩, ?_, ?_⟩
          · simp [C₂, ridx₂]
          · simp [C₂, cidx₂, Nat.mod_eq_of_lt b.isLt]
        · refine ⟨t, ?_, hc⟩
          have hne0 : t.val ≠ 0 := by omega
          simp [C₂, ridx₂, cidx₂, hne0, hr]
    have hchord_not_pos : ¬ (∃ s : Fin C.k, C.rs s = C.rs a ∧ C.cs s = C.cs b) := by
      rintro ⟨s, hr, hc⟩
      exact hab_ne ((C.rs_inj _ _ hr).symm.trans (C.cs_inj _ _ hc))
    simp only [cyclePos]
    by_cases hch : i = C.rs a ∧ j = C.cs b
    · rcases hch with ⟨rfl, rfl⟩
      have hn1 : ¬ ∃ t : Fin C₁.k, C₁.rs t = C.rs a ∧ C₁.cs t = C.cs b := by
        rw [hC1]; rintro ⟨s, hr, hc, _⟩; exact hchord_not_pos ⟨s, hr, hc⟩
      have hy2 : ∃ t : Fin C₂.k, C₂.rs t = C.rs a ∧ C₂.cs t = C.cs b :=
        hC2.mpr (Or.inl ⟨rfl, rfl⟩)
      simp only [hn1, hy2, hchord_not_pos, and_self, ↓reduceIte]
    · by_cases hC : ∃ s : Fin C.k, C.rs s = i ∧ C.cs s = j
      · obtain ⟨s, hrs, hcs⟩ := hC
        have hyC : ∃ s : Fin C.k, C.rs s = i ∧ C.cs s = j := ⟨s, hrs, hcs⟩
        have huniq : ∀ s', C.rs s' = i ∧ C.cs s' = j → s' = s := fun s' h =>
          C.rs_inj _ _ (h.1.trans hrs.symm)
        by_cases hs1 : ∃ t : Fin k₁, idx₁ t = s
        · have hy1 : ∃ t : Fin C₁.k, C₁.rs t = i ∧ C₁.cs t = j := hC1.mpr ⟨s, hrs, hcs, hs1⟩
          have hn2 : ¬ ∃ t : Fin C₂.k, C₂.rs t = i ∧ C₂.cs t = j := by
            rw [hC2]; rintro (h | ⟨s', hr', hc', ht2⟩)
            · exact hch h
            · have hs' := huniq s' ⟨hr', hc'⟩; subst s'; exact (hpart_pos s).mp hs1 ht2
          simp only [hch, hyC, hy1, hn2, ↓reduceIte]
        · have hn1 : ¬ ∃ t : Fin C₁.k, C₁.rs t = i ∧ C₁.cs t = j := by
            rw [hC1]; rintro ⟨s', hr', hc', ht1⟩
            have hs' := huniq s' ⟨hr', hc'⟩; subst s'; exact hs1 ht1
          have ht2 : ∃ t : Fin k₂, 1 ≤ t.val ∧ cidx₂ t = s := by
            apply Classical.byContradiction
            intro hno; exact hs1 ((hpart_pos s).mpr hno)
          have hy2 : ∃ t : Fin C₂.k, C₂.rs t = i ∧ C₂.cs t = j :=
            hC2.mpr (Or.inr ⟨s, hrs, hcs, ht2⟩)
          simp only [hch, hyC, hn1, hy2, ↓reduceIte]
      · have hn1 : ¬ ∃ t : Fin C₁.k, C₁.rs t = i ∧ C₁.cs t = j := by
          rw [hC1]; rintro ⟨s, hr, hc, _⟩; exact hC ⟨s, hr, hc⟩
        have hn2 : ¬ ∃ t : Fin C₂.k, C₂.rs t = i ∧ C₂.cs t = j := by
          rw [hC2]; rintro (h | ⟨s, hr, hc, _⟩)
          · exact hch h
          · exact hC ⟨s, hr, hc⟩
        simp only [hch, hC, hn1, hn2, ↓reduceIte]
  have hneg_eq : ∀ i j,
      cycleNeg C₁ i j + cycleNeg C₂ i j =
      cycleNeg C i j + (if i = C.rs a ∧ j = C.cs b then 1 else 0) := by
    intro i j
    have hC1 : (∃ t : Fin C₁.k, C₁.rs (nextFin (by have := C₁.hk; omega) t) = i ∧ C₁.cs t = j) ↔
        (i = C.rs a ∧ j = C.cs b) ∨
        (∃ s : Fin C.k, C.rs (nextFin hk0 s) = i ∧ C.cs s = j ∧ ∃ t : Fin k₁, t.val < m ∧ idx₁ t = s) := by
      constructor
      · rintro ⟨t, hr, hc⟩
        by_cases htm : t.val < m
        · right
          exact ⟨idx₁ t, by simpa [C₁, hidx₁_step t htm] using hr, hc, t, htm, rfl⟩
        · left
          have hteq : t.val = m := by have := t.isLt; dsimp [C₁] at this; omega
          obtain ⟨h1, h2⟩ := hidx₁_last t hteq
          exact ⟨by simpa [C₁, h1] using hr.symm, by simpa [C₁, h2] using hc.symm⟩
      · rintro (⟨rfl, rfl⟩ | ⟨s, hr, hc, t, htm, rfl⟩)
        · refine ⟨⟨m, by dsimp [C₁, k₁]; omega⟩, ?_, ?_⟩
          · obtain ⟨h1, _⟩ := hidx₁_last ⟨m, by omega⟩ rfl
            simp [C₁, h1]
          · obtain ⟨_, h2⟩ := hidx₁_last ⟨m, by omega⟩ rfl
            simp [C₁, h2]
        · exact ⟨t, by simpa [C₁, hidx₁_step t htm] using hr, hc⟩
    have hC2 : (∃ t : Fin C₂.k, C₂.rs (nextFin (by have := C₂.hk; omega) t) = i ∧ C₂.cs t = j) ↔
        (∃ s : Fin C.k, C.rs (nextFin hk0 s) = i ∧ C.cs s = j ∧ ∃ t : Fin k₂, cidx₂ t = s) := by
      constructor
      · rintro ⟨t, hr, hc⟩
        exact ⟨cidx₂ t, by simpa [C₂, hridx₂_step t] using hr, hc, t, rfl⟩
      · rintro ⟨s, hr, hc, t, rfl⟩
        exact ⟨t, by simpa [C₂, hridx₂_step t] using hr, hc⟩
    have hchord_not_neg : ¬ (∃ s : Fin C.k, C.rs (nextFin hk0 s) = C.rs a ∧ C.cs s = C.cs b) := by
      rintro ⟨s, hr, hc⟩
      have h1 := C.rs_inj _ _ hr
      have h2 := C.cs_inj _ _ hc
      subst h2
      exact hanext_ne h1.symm
    simp only [cycleNeg]
    by_cases hch : i = C.rs a ∧ j = C.cs b
    · rcases hch with ⟨rfl, rfl⟩
      have hn2 : ¬ ∃ t : Fin C₂.k, C₂.rs (nextFin (by have := C₂.hk; omega) t) = C.rs a ∧ C₂.cs t = C.cs b := by
        rw [hC2]; rintro ⟨s, hr, hc, _⟩; exact hchord_not_neg ⟨s, hr, hc⟩
      have hy1 : ∃ t : Fin C₁.k, C₁.rs (nextFin (by have := C₁.hk; omega) t) = C.rs a ∧ C₁.cs t = C.cs b :=
        hC1.mpr (Or.inl ⟨rfl, rfl⟩)
      simp only [hy1, hn2, hchord_not_neg, and_self, ↓reduceIte]
    · by_cases hC : ∃ s : Fin C.k, C.rs (nextFin hk0 s) = i ∧ C.cs s = j
      · obtain ⟨s, hrs, hcs⟩ := hC
        have hyC : ∃ s : Fin C.k, C.rs (nextFin hk0 s) = i ∧ C.cs s = j := ⟨s, hrs, hcs⟩
        have huniq : ∀ s', C.rs (nextFin hk0 s') = i ∧ C.cs s' = j → s' = s := fun s' h =>
          C.cs_inj _ _ (h.2.trans hcs.symm)
        by_cases hs1 : ∃ t : Fin k₁, t.val < m ∧ idx₁ t = s
        · have hy1 : ∃ t : Fin C₁.k, C₁.rs (nextFin (by have := C₁.hk; omega) t) = i ∧ C₁.cs t = j :=
            hC1.mpr (Or.inr ⟨s, hrs, hcs, hs1⟩)
          have hn2 : ¬ ∃ t : Fin C₂.k, C₂.rs (nextFin (by have := C₂.hk; omega) t) = i ∧ C₂.cs t = j := by
            rw [hC2]; rintro ⟨s', hr', hc', ht2⟩
            have hs' := huniq s' ⟨hr', hc'⟩; subst s'; exact (hpart_neg s).mp hs1 ht2
          simp only [hch, hyC, hy1, hn2, ↓reduceIte]
        · have hn1 : ¬ ∃ t : Fin C₁.k, C₁.rs (nextFin (by have := C₁.hk; omega) t) = i ∧ C₁.cs t = j := by
            rw [hC1]; rintro (h | ⟨s', hr', hc', ht1⟩)
            · exact hch h
            · have hs' := huniq s' ⟨hr', hc'⟩; subst s'; exact hs1 ht1
          have ht2 : ∃ t : Fin k₂, cidx₂ t = s := by
            apply Classical.byContradiction
            intro hno; exact hs1 ((hpart_neg s).mpr hno)
          have hy2 : ∃ t : Fin C₂.k, C₂.rs (nextFin (by have := C₂.hk; omega) t) = i ∧ C₂.cs t = j :=
            hC2.mpr ⟨s, hrs, hcs, ht2⟩
          simp only [hch, hyC, hn1, hy2, ↓reduceIte]
      · have hn1 : ¬ ∃ t : Fin C₁.k, C₁.rs (nextFin (by have := C₁.hk; omega) t) = i ∧ C₁.cs t = j := by
          rw [hC1]; rintro (h | ⟨s, hr, hc, _⟩)
          · exact hch h
          · exact hC ⟨s, hr, hc⟩
        have hn2 : ¬ ∃ t : Fin C₂.k, C₂.rs (nextFin (by have := C₂.hk; omega) t) = i ∧ C₂.cs t = j := by
          rw [hC2]; rintro ⟨s, hr, hc, _⟩; exact hC ⟨s, hr, hc⟩
        simp only [hch, hC, hn1, hn2, ↓reduceIte]
  -- Conclude the three properties of C₁, C₂ for any u with cyclePos C ≤ u!
  refine ⟨C₁, C₂, hk₁lt, hk₂lt, ?_⟩
  intro u hle
  have h1 : leTable (cyclePos C₁) u := by
    intro i j
    have hp := hpos_eq i j
    have hleij := hle i j
    by_cases hch : i = C.rs a ∧ j = C.cs b
    · rcases hch with ⟨rfl, rfl⟩
      have hc2_1 : cyclePos C₂ (C.rs a) (C.cs b) = 1 := by
        let z0 : Fin C₂.k := ⟨0, by dsimp [C₂]; omega⟩
        have h := cyclePos_at C₂ z0
        have hr0 : C₂.rs z0 = C.rs a := by simp [C₂, ridx₂, z0]
        have hc0 : C₂.cs z0 = C.cs b := by simp [C₂, cidx₂, z0, Nat.mod_eq_of_lt b.isLt]
        rwa [hr0, hc0] at h
      simp [hc2_1] at hp; omega
    · simp [hch] at hp; omega
  have h2 : leTable (cyclePos C₂) (applyCycle C₁ u) := by
    intro i j
    have hp := hpos_eq i j
    have hn := hneg_eq i j
    have hleij := hle i j
    simp only [applyCycle, addTable, subTable]
    by_cases hch : i = C.rs a ∧ j = C.cs b
    · rcases hch with ⟨rfl, rfl⟩
      have hneg1 : cycleNeg C₁ (C.rs a) (C.cs b) = 1 := by
        let zm : Fin C₁.k := ⟨m, by dsimp [C₁]; omega⟩
        have h := cycleNeg_at C₁ zm
        obtain ⟨hr_m, hc_m⟩ := hidx₁_last zm rfl
        have hr0 : C₁.rs (nextFin (by have := C₁.hk; omega) zm) = C.rs a := by simp [C₁, hr_m]
        have hc0 : C₁.cs zm = C.cs b := by simp [C₁, hc_m]
        rwa [hr0, hc0] at h
      have hc2_le : cyclePos C₂ (C.rs a) (C.cs b) ≤ 1 := by
        simp only [cyclePos]; split <;> omega
      omega
    · simp [hch] at hp; omega
  have h3 : applyCycle C₂ (applyCycle C₁ u) = applyCycle C u := by
    funext i j
    have hp := hpos_eq i j
    have hn := hneg_eq i j
    have hleij := hle i j
    have h1ij := h1 i j
    have h2ij := h2 i j
    simp only [applyCycle, addTable, subTable] at h2ij ⊢
    omega
  exact ⟨h1, h2, h3⟩

/-! ## Section 5: Minimal Outside Edge Covers and the Sharp Bound I + J - 3 -/

def CoversOutside {I J : Nat} (E : Fin I → Fin J → Prop)
    (C : SimpleCycle E) (W : Table I J) : Prop :=
  Supported E W ∧
  (∀ i j, W i j ≤ 1) ∧
  (∀ i : Fin I, (∀ t : Fin C.k, C.rs t ≠ i) → 1 ≤ rowSum W i) ∧
  (∀ j : Fin J, (∀ t : Fin C.k, C.cs t ≠ j) → 1 ≤ colSum W j)

def MinimalOutsideCover {I J : Nat} (E : Fin I → Fin J → Prop)
    (C : SimpleCycle E) (W : Table I J) : Prop :=
  CoversOutside E C W ∧
  ∀ W' : Table I J, CoversOutside E C W' → leTable W' W → W' = W

theorem exists_minimal_outside_cover {I J : Nat} {E : Fin I → Fin J → Prop}
    (C : SimpleCycle E) {u : Table I J} (hu : Supported E u)
    (hpos : PosMargins u) (hle : leTable (cyclePos C) u) :
    ∃ W : Table I J, MinimalOutsideCover E C W ∧ leTable W (subTable u (cyclePos C)) := by
  classical
  let u' : Table I J := subTable u (cyclePos C)
  let W0 : Table I J := fun i j => if 0 < u' i j then 1 else 0
  have hW0_le : leTable W0 u' := by
    intro i j; simp only [W0]; split <;> omega
  have hW0_cov : CoversOutside E C W0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hne
      have h0 : u' i j = 0 := Supported_subTable hu i j hne
      simp [W0, h0]
    · intro i j; simp only [W0]; split <;> omega
    · intro i hi
      have hrow_pos : rowSum (cyclePos C) i = 0 := by
        rw [cyclePos_rowSum]
        have hno : ¬ ∃ t : Fin C.k, C.rs t = i := fun ⟨t, ht⟩ => hi t ht
        simp [hno]
      have hrow_u' : rowSum u' i = rowSum u i := by
        have h := rowSum_addTable (cyclePos C) u' i
        rw [addTable_subTable hle, hrow_pos, Nat.zero_add] at h
        exact h.symm
      have hpos_i : 0 < rowSum u' i := hrow_u' ▸ hpos.1 i
      obtain ⟨j, hj⟩ := (finSum_pos_iff (fun j => u' i j)).mp hpos_i
      have hW0_1 : W0 i j = 1 := by simp [W0, hj]
      have := le_finSum (fun j => W0 i j) j
      simp only [rowSum]; omega
    · intro j hj
      have hcol_pos : colSum (cyclePos C) j = 0 := by
        rw [cyclePos_colSum]
        have hno : ¬ ∃ t : Fin C.k, C.cs t = j := fun ⟨t, ht⟩ => hj t ht
        simp [hno]
      have hcol_u' : colSum u' j = colSum u j := by
        have h := colSum_addTable (cyclePos C) u' j
        rw [addTable_subTable hle, hcol_pos, Nat.zero_add] at h
        exact h.symm
      have hpos_j : 0 < colSum u' j := hcol_u' ▸ hpos.2 j
      obtain ⟨i, hi⟩ := (finSum_pos_iff (fun i => u' i j)).mp hpos_j
      have hW0_1 : W0 i j = 1 := by simp [W0, hi]
      have := le_finSum (fun i => W0 i j) i
      simp only [colSum]; omega
  -- Minimize totalSum W among covers W ≤ u'
  have hex : ∃ n, ∃ W : Table I J, CoversOutside E C W ∧ leTable W u' ∧ totalSum W = n :=
    ⟨totalSum W0, W0, hW0_cov, hW0_le, rfl⟩
  obtain ⟨n, ⟨W, hWcov, hWle, hWtot⟩, hmin⟩ := exists_min_nat
    (fun n => ∃ W : Table I J, CoversOutside E C W ∧ leTable W u' ∧ totalSum W = n) hex
  refine ⟨W, ⟨hWcov, ?_⟩, hWle⟩
  intro W' hW'cov hW'le
  have htot_le : totalSum W' ≤ totalSum W :=
    finSum_le_finSum (fun i => finSum_le_finSum (fun j => hW'le i j))
  have htot_eq : totalSum W' = totalSum W := by
    by_cases hlt : totalSum W' < totalSum W
    · exfalso
      apply hmin (totalSum W') (hWtot ▸ hlt)
      exact ⟨W', hW'cov, fun i j => Nat.le_trans (hW'le i j) (hWle i j), rfl⟩
    · omega
  funext i j
  have hrow_eq : rowSum W' i = rowSum W i :=
    finSum_eq_of_le_of_sum_eq (fun i' => finSum_le_finSum (fun j' => hW'le i' j')) htot_eq i
  exact finSum_eq_of_le_of_sum_eq (fun j' => hW'le i j') hrow_eq j

theorem minimal_outside_cover_totalSum_le {I J : Nat} {E : Fin I → Fin J → Prop}
    {C : SimpleCycle E} {W : Table I J} (hW : MinimalOutsideCover E C W) :
    totalSum W + 2 * C.k ≤ I + J := by
  classical
  -- Every 1-entry (i, j) of W must be the unique 1 in an outside row i OR an outside col j
  have hcrit : ∀ i j, W i j = 1 →
      ((∀ t : Fin C.k, C.rs t ≠ i) ∧ rowSum W i = 1) ∨
      ((∀ t : Fin C.k, C.cs t ≠ j) ∧ colSum W j = 1) := by
    intro i₀ j₀ h1
    apply Classical.byContradiction
    intro hneither
    let W' : Table I J := fun i j => if i = i₀ ∧ j = j₀ then 0 else W i j
    have hW'le : leTable W' W := by
      intro i j; simp only [W']; split <;> omega
    have hW'cov : CoversOutside E C W' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hne; simp only [W']; split; rfl; exact hW.1.1 i j hne
      · intro i j; simp only [W']; split; omega; exact hW.1.2.1 i j
      · intro i hi
        by_cases heq : i = i₀
        · subst heq
          have hgt1 : 2 ≤ rowSum W i := by
            have hge1 := hW.1.2.2.1 i hi
            by_cases heq1 : rowSum W i = 1
            · exact False.elim (hneither (Or.inl ⟨hi, heq1⟩))
            · omega
          have hfun : (fun j => W' i j) = (fun j => if j = j₀ then W i j - 1 else W i j) := by
            funext j; simp only [W']
            by_cases hj : j = j₀
            · subst hj; simp [h1]
            · simp [hj]
          simp only [rowSum]; rw [hfun]
          have hsub := finSum_update_sub (fun j => W i j) j₀ 1 (by omega)
          simp only [rowSum] at hgt1; omega
        · have hfun : (fun j => W' i j) = (fun j => W i j) := by
            funext j; simp [W', heq]
          simp only [rowSum]; rw [hfun]; exact hW.1.2.2.1 i hi
      · intro j hj
        by_cases heq : j = j₀
        · subst heq
          have hgt1 : 2 ≤ colSum W j := by
            have hge1 := hW.1.2.2.2 j hj
            by_cases heq1 : colSum W j = 1
            · exact False.elim (hneither (Or.inr ⟨hj, heq1⟩))
            · omega
          have hfun : (fun i => W' i j) = (fun i => if i = i₀ then W i j - 1 else W i j) := by
            funext i; simp only [W']
            by_cases hi : i = i₀
            · subst hi; simp [h1]
            · simp [hi]
          simp only [colSum]; rw [hfun]
          have hsub := finSum_update_sub (fun i => W i j) i₀ 1 (by omega)
          simp only [colSum] at hgt1; omega
        · have hfun : (fun i => W' i j) = (fun i => W i j) := by
            funext i; simp [W', heq]
          simp only [colSum]; rw [hfun]; exact hW.1.2.2.2 j hj
    have heq := hW.2 W' hW'cov hW'le
    have h0 := congrFun (congrFun heq i₀) j₀
    simp only [W', and_self, ↓reduceIte] at h0
    omega
  -- Split W into row-unique and col-unique indicators
  let Rind : Table I J := fun i j =>
    if W i j = 1 ∧ (∀ t : Fin C.k, C.rs t ≠ i) ∧ rowSum W i = 1 then 1 else 0
  let Cind : Table I J := fun i j =>
    if W i j = 1 ∧ (∀ t : Fin C.k, C.cs t ≠ j) ∧ colSum W j = 1 then 1 else 0
  have hle_sum : ∀ i j, W i j ≤ Rind i j + Cind i j := by
    intro i j
    have h01 := hW.1.2.1 i j
    by_cases h1 : W i j = 1
    · rcases hcrit i j h1 with hr | hc
      · have : Rind i j = 1 := by simp [Rind, h1, hr.1, hr.2]
        omega
      · have : Cind i j = 1 := by simp [Cind, h1, hc.1, hc.2]
        omega
    · omega
  have htot_le : totalSum W ≤ totalSum Rind + totalSum Cind := by
    calc totalSum W
        ≤ totalSum (addTable Rind Cind) :=
          finSum_le_finSum (fun i => finSum_le_finSum (fun j => hle_sum i j))
      _ = totalSum Rind + totalSum Cind := totalSum_addTable Rind Cind
  have hR_le : totalSum Rind + C.k ≤ I := by
    have hrow : ∀ i, rowSum Rind i ≤ if (∀ t : Fin C.k, C.rs t ≠ i) then 1 else 0 := by
      intro i
      split
      · rename_i hi
        by_cases hr1 : rowSum W i = 1
        · calc rowSum Rind i ≤ rowSum W i := finSum_le_finSum (fun j => by
                  dsimp only [Rind]; split
                  · rename_i h; omega
                  · omega)
            _ = 1 := hr1
        · have h0 : rowSum Rind i = 0 := by
            rw [rowSum, finSum_eq_zero_iff]; intro j
            dsimp only [Rind]; split
            · rename_i h; exact False.elim (hr1 h.2.2)
            · rfl
          omega
      · rename_i hi
        have h0 : rowSum Rind i = 0 := by
          rw [rowSum, finSum_eq_zero_iff]; intro j
          dsimp only [Rind]; split
          · rename_i h; exact False.elim (hi h.2.1)
          · rfl
        omega
    have h1 : totalSum Rind ≤ finSum (fun i : Fin I => if (∀ t : Fin C.k, C.rs t ≠ i) then 1 else 0) :=
      finSum_le_finSum hrow
    have h2 := finSum_indicator_not_range C.rs C.rs_inj (fun i => ∀ t : Fin C.k, C.rs t ≠ i)
      (fun t h => h t rfl)
    omega
  have hC_le : totalSum Cind + C.k ≤ J := by
    rw [totalSum_eq_colSum]
    have hcol : ∀ j, colSum Cind j ≤ if (∀ t : Fin C.k, C.cs t ≠ j) then 1 else 0 := by
      intro j
      split
      · rename_i hj
        by_cases hc1 : colSum W j = 1
        · calc colSum Cind j ≤ colSum W j := finSum_le_finSum (fun i => by
                  dsimp only [Cind]; split
                  · rename_i h; omega
                  · omega)
            _ = 1 := hc1
        · have h0 : colSum Cind j = 0 := by
            rw [colSum, finSum_eq_zero_iff]; intro i
            dsimp only [Cind]; split
            · rename_i h; exact False.elim (hc1 h.2.2)
            · rfl
          omega
      · rename_i hj
        have h0 : colSum Cind j = 0 := by
          rw [colSum, finSum_eq_zero_iff]; intro i
          dsimp only [Cind]; split
          · rename_i h; exact False.elim (hj h.2.1)
          · rfl
        omega
    have h1 : finSum (fun j => colSum Cind j) ≤
              finSum (fun j : Fin J => if (∀ t : Fin C.k, C.cs t ≠ j) then 1 else 0) :=
      finSum_le_finSum hcol
    have h2 := finSum_indicator_not_range C.cs C.cs_inj (fun j => ∀ t : Fin C.k, C.cs t ≠ j)
      (fun t h => h t rfl)
    omega
  omega

theorem cyclePos_add_cover_PosMargins {I J : Nat} {E : Fin I → Fin J → Prop}
    {C : SimpleCycle E} {W : Table I J} (hW : CoversOutside E C W) :
    PosMargins (addTable (cyclePos C) W) := by
  constructor
  · intro i
    rw [rowSum_addTable, cyclePos_rowSum]
    by_cases hi : ∃ t : Fin C.k, C.rs t = i
    · simp only [hi, ↓reduceIte]; omega
    · have hall : ∀ t : Fin C.k, C.rs t ≠ i := fun t ht => hi ⟨t, ht⟩
      have := hW.2.2.1 i hall
      omega
  · intro j
    rw [colSum_addTable, cyclePos_colSum]
    by_cases hj : ∃ t : Fin C.k, C.cs t = j
    · simp only [hj, ↓reduceIte]; omega
    · have hall : ∀ t : Fin C.k, C.cs t ≠ j := fun t ht => hj ⟨t, ht⟩
      have := hW.2.2.2 j hall
      omega

/-! ## Section 6: Main Characterization Theorems (Resolution of Problem 4) -/

/-- Strong induction on cycle length: any simple even cycle step reduces to 4-cycles
    and induced even cycles of length >= 6. -/
theorem cycle_reach_of_induced {I J : Nat} {E : Fin I → Fin J → Prop}
    (hind : ∀ (C : SimpleCycle E), 3 ≤ C.k → IsInduced C →
      ∀ u : Table I J, Supported E u → PosMargins u → leTable (cyclePos C) u →
        BasicReach E u (applyCycle C u)) :
    ∀ (k : Nat) (C : SimpleCycle E), C.k = k →
      ∀ u : Table I J, Supported E u → PosMargins u → leTable (cyclePos C) u →
        BasicReach E u (applyCycle C u) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro C hCk u hu hpos hle
    by_cases hk2 : C.k = 2
    · exact BasicReach.step (four_cycle_basic_step C hk2 hle) (BasicReach.refl _)
    · have hk3 : 3 ≤ C.k := by have := C.hk; omega
      by_cases hi : IsInduced C
      · exact hind C hk3 hi u hu hpos hle
      · obtain ⟨C₁, C₂, hlt1, hlt2, hsplit⟩ := chord_split C hk3 hi
        obtain ⟨hle1, hle2, hcomp⟩ := hsplit u hle
        have hstep1 : BasicReach E u (applyCycle C₁ u) :=
          ih C₁.k (hCk ▸ hlt1) C₁ rfl u hu hpos hle1
        have hu1_sup : Supported E (applyCycle C₁ u) := applyCycle_Supported C₁ hu
        have hu1_pos : PosMargins (applyCycle C₁ u) :=
          PosMargins_of_SameFiber hpos (applyCycle_SameFiber C₁ hle1)
        have hstep2 : BasicReach E (applyCycle C₁ u) (applyCycle C₂ (applyCycle C₁ u)) :=
          ih C₂.k (hCk ▸ hlt2) C₂ rfl (applyCycle C₁ u) hu1_sup hu1_pos hle2
        rw [hcomp] at hstep2
        exact BasicReach_trans hstep1 hstep2

/-- **Main Theorem 1 (Exact Necessary and Sufficient Condition for Yoshida 2010, Problem 4):**
    For any I x J table with structural zeros S (allowed cells E = (I x J) \ S),
    every positive-margin fiber is connected by degree-2 basic moves (2x2 minors)
    IF AND ONLY IF for every induced even cycle C of length >= 6 in E and every
    minimal edge cover W of V(G) \ V(C), the two 0-1 tables C⁺ + W and C⁻ + W
    are connected by degree-2 basic moves in E. -/
theorem problem4_iff_induced_cycle_edge_cover {I J : Nat} (E : Fin I → Fin J → Prop) :
    PosMarginConnected E ↔
    (∀ (C : SimpleCycle E), 3 ≤ C.k → IsInduced C →
      ∀ W : Table I J, MinimalOutsideCover E C W →
        BasicReach E (addTable (cyclePos C) W) (addTable (cycleNeg C) W)) := by
  constructor
  · -- (=>) Necessity: C⁺ + W and C⁻ + W lie in a positive-margin fiber
    intro hconn C _ _ W hW
    have hsup1 : Supported E (addTable (cyclePos C) W) :=
      Supported_addTable (cyclePos_Supported C) hW.1.1
    have hsup2 : Supported E (addTable (cycleNeg C) W) :=
      Supported_addTable (cycleNeg_Supported C) hW.1.1
    have hpos : PosMargins (addTable (cyclePos C) W) :=
      cyclePos_add_cover_PosMargins hW.1
    have hfib : SameFiber (addTable (cyclePos C) W) (addTable (cycleNeg C) W) :=
      SameFiber_addTable (cyclePos_SameFiber_cycleNeg C)
    exact hconn _ _ hsup1 hsup2 hpos hfib
  · -- (<=) Sufficiency: conformal cycle decomposition + chord splitting + minimal cover lift
    intro hcond
    have hind : ∀ (C : SimpleCycle E), 3 ≤ C.k → IsInduced C →
        ∀ u : Table I J, Supported E u → PosMargins u → leTable (cyclePos C) u →
          BasicReach E u (applyCycle C u) := by
      intro C hk3 hi u hu hpos hle
      obtain ⟨W, hWmin, hWle⟩ := exists_minimal_outside_cover C hu hpos hle
      have hreachW : BasicReach E (addTable (cyclePos C) W) (addTable (cycleNeg C) W) :=
        hcond C hk3 hi W hWmin
      let r₀ : Table I J := subTable (subTable u (cyclePos C)) W
      have hlift := BasicReach_addTable r₀ hreachW
      have hlhs : addTable (addTable (cyclePos C) W) r₀ = u := by
        funext i j
        simp only [addTable, subTable, r₀]
        have h1 := hle i j; have h2 := hWle i j; simp only [subTable] at h2; omega
      have hrhs : addTable (addTable (cycleNeg C) W) r₀ = applyCycle C u := by
        funext i j
        simp only [applyCycle, addTable, subTable, r₀]
        have h1 := hle i j; have h2 := hWle i j; simp only [subTable] at h2; omega
      rw [hlhs, hrhs] at hlift
      exact hlift
    -- Induction on l1Dist x y
    have hmain : ∀ d (x y : Table I J), l1Dist x y = d →
        Supported E x → Supported E y → PosMargins x → SameFiber x y → BasicReach E x y := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro x y hd hx hy hpos hf
        by_cases hxy : x = y
        · subst hxy; exact BasicReach.refl _
        · obtain ⟨C, hposC, hnegC⟩ := conformal_cycle_exists hx hy hf hxy
          have hleC : leTable (cyclePos C) x := by
            intro i j
            simp only [cyclePos]
            split
            · rename_i h
              obtain ⟨t, rfl, rfl⟩ := h
              have := hposC t; omega
            · omega
          have hstep : BasicReach E x (applyCycle C x) :=
            cycle_reach_of_induced hind C.k C rfl x hx hpos hleC
          have hlt : l1Dist (applyCycle C x) y < d :=
            hd ▸ l1Dist_applyCycle_lt C hposC hnegC
          have hsup1 : Supported E (applyCycle C x) := applyCycle_Supported C hx
          have hfib1 : SameFiber x (applyCycle C x) := applyCycle_SameFiber C hleC
          have hpos1 : PosMargins (applyCycle C x) := PosMargins_of_SameFiber hpos hfib1
          have hfib2 : SameFiber (applyCycle C x) y := SameFiber_trans (SameFiber_symm hfib1) hf
          have hrest : BasicReach E (applyCycle C x) y :=
            ih (l1Dist (applyCycle C x) y) hlt (applyCycle C x) y rfl hsup1 hy hpos1 hfib2
          exact BasicReach_trans hstep hrest
    intro x y hx hy hpos hf
    exact hmain (l1Dist x y) x y rfl hx hy hpos hf

/-- **Main Theorem 2 (Sharp Finite-Total-Count Characterization):**
    Every positive-margin fiber of E is connected by degree-2 basic moves
    IF AND ONLY IF every positive-margin fiber of total count N ≤ I + J - 3 is connected. -/
theorem problem4_iff_bounded_total {I J : Nat} (E : Fin I → Fin J → Prop) :
    PosMarginConnected E ↔
    (∀ x y : Table I J,
      Supported E x → Supported E y → PosMargins x → SameFiber x y →
      totalSum x ≤ I + J - 3 → BasicReach E x y) := by
  constructor
  · intro h x y hx hy hpos hf _
    exact h x y hx hy hpos hf
  · intro hbdd
    rw [problem4_iff_induced_cycle_edge_cover]
    intro C hk3 _ W hW
    have hsup1 : Supported E (addTable (cyclePos C) W) :=
      Supported_addTable (cyclePos_Supported C) hW.1.1
    have hsup2 : Supported E (addTable (cycleNeg C) W) :=
      Supported_addTable (cycleNeg_Supported C) hW.1.1
    have hpos : PosMargins (addTable (cyclePos C) W) :=
      cyclePos_add_cover_PosMargins hW.1
    have hfib : SameFiber (addTable (cyclePos C) W) (addTable (cycleNeg C) W) :=
      SameFiber_addTable (cyclePos_SameFiber_cycleNeg C)
    have htot : totalSum (addTable (cyclePos C) W) ≤ I + J - 3 := by
      rw [totalSum_addTable, cyclePos_totalSum]
      have hWle := minimal_outside_cover_totalSum_le hW
      omega
    exact hbdd _ _ hsup1 hsup2 hpos hfib htot

/-- **Theorem 3 (Recovery of Ohsugi-Hibi Chordal Bipartite Sufficiency for ALL Fibers):**
    If G = (I ⊔ J, E) is chordal bipartite (no induced cycle of length >= 6),
    then EVERY fiber (with or without positive margins) is connected by degree-2 moves. -/
theorem chordal_bipartite_all_fibers_connected {I J : Nat} {E : Fin I → Fin J → Prop}
    (hcb : ChordalBipartite E) : AllFibersConnected E := by
  have hcyc : ∀ (k : Nat) (C : SimpleCycle E), C.k = k →
      ∀ u : Table I J, leTable (cyclePos C) u → BasicReach E u (applyCycle C u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro C hCk u hle
      by_cases hk2 : C.k = 2
      · exact BasicReach.step (four_cycle_basic_step C hk2 hle) (BasicReach.refl _)
      · have hk3 : 3 ≤ C.k := by have := C.hk; omega
        have hni : ¬ IsInduced C := hcb C hk3
        obtain ⟨C₁, C₂, hlt1, hlt2, hsplit⟩ := chord_split C hk3 hni
        obtain ⟨hle1, hle2, hcomp⟩ := hsplit u hle
        have h1 := ih C₁.k (hCk ▸ hlt1) C₁ rfl u hle1
        have h2 := ih C₂.k (hCk ▸ hlt2) C₂ rfl (applyCycle C₁ u) hle2
        rw [hcomp] at h2
        exact BasicReach_trans h1 h2
  have hmain : ∀ d (x y : Table I J), l1Dist x y = d →
      Supported E x → Supported E y → SameFiber x y → BasicReach E x y := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x y hd hx hy hf
      by_cases hxy : x = y
      · subst hxy; exact BasicReach.refl _
      · obtain ⟨C, hposC, hnegC⟩ := conformal_cycle_exists hx hy hf hxy
        have hleC : leTable (cyclePos C) x := by
          intro i j; simp only [cyclePos]; split
          · rename_i h; obtain ⟨t, rfl, rfl⟩ := h; have := hposC t; omega
          · omega
        have hstep := hcyc C.k C rfl x hleC
        have hlt : l1Dist (applyCycle C x) y < d := hd ▸ l1Dist_applyCycle_lt C hposC hnegC
        have hsup1 := applyCycle_Supported C hx
        have hfib1 := applyCycle_SameFiber C hleC
        have hfib2 := SameFiber_trans (SameFiber_symm hfib1) hf
        exact BasicReach_trans hstep (ih _ hlt _ _ rfl hsup1 hy hfib2)
  intro x y hx hy hf
  exact hmain (l1Dist x y) x y rfl hx hy hf

/-! ## Section 7: Sharpness of the Bound I + J - 3 for All I ≥ 3, J ≥ 3 -/

def sharpE (I J : Nat) (i : Fin I) (j : Fin J) : Prop :=
  (i.val < 3 ∧ j.val < 3 ∧ i.val ≠ j.val) ∨
  (3 ≤ i.val ∧ j.val = 0) ∨
  (i.val = 0 ∧ 3 ≤ j.val)

theorem sharpE_no_basicStep {I J : Nat} {x y : Table I J}
    (h : BasicStep (sharpE I J) x y) : False := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, _, _, _⟩ := h
  have hi_ne : i₁.val ≠ i₂.val := fun hv => hi (Fin.ext hv)
  have hj_ne : j₁.val ≠ j₂.val := fun hv => hj (Fin.ext hv)
  simp only [sharpE] at h11 h12 h21 h22
  omega

theorem sharpE_basicReach_eq {I J : Nat} {x y : Table I J}
    (h : BasicReach (sharpE I J) x y) : x = y := by
  cases h with
  | refl _ => rfl
  | step hstep _ => exact False.elim (sharpE_no_basicStep hstep)

theorem finSum_ge_of_ge_on_tail {n m : Nat} (_hm : m ≤ n) (f : Fin n → Nat)
    (hf : ∀ i : Fin n, m ≤ i.val → 1 ≤ f i) :
    n - m ≤ finSum f := by
  have h1 : finSum (fun i : Fin n => if m ≤ i.val then 1 else 0) ≤ finSum f :=
    finSum_le_finSum (fun i => by split; exact hf i ‹_›; omega)
  have h2 : ∀ k : Nat, ∀ (g : Fin k → Nat),
      (∀ i : Fin k, g i = if m ≤ i.val then 1 else 0) →
      finSum g = k - m := by
    intro k
    induction k with
    | zero => intro g _; simp [finSum]
    | succ k ih =>
      intro g hg
      simp only [finSum]
      have hprev := ih (fun i : Fin k => g i.castSucc) (fun i => hg i.castSucc)
      have hlast := hg (Fin.last k)
      rw [hprev, hlast]
      simp only [Fin.last]
      split <;> omega
  have h3 := h2 n (fun i : Fin n => if m ≤ i.val then 1 else 0) (fun _ => rfl)
  omega

/-- **Theorem 4 (Exact Sharpness of the Total-Count Bound I + J - 3):**
    For every I ≥ 3 and J ≥ 3, there exists an I x J structural-zero pattern E
    such that every positive-margin fiber of total count N ≤ I + J - 4 is connected
    by degree-2 moves (in fact has size 1), yet E is NOT positive-margin connected
    (a positive-margin fiber of total count N = I + J - 3 is disconnected). -/
theorem bound_sharp (I J : Nat) (hI : 3 ≤ I) (hJ : 3 ≤ J) :
    ∃ E : Fin I → Fin J → Prop,
      (∀ x y : Table I J,
        Supported E x → Supported E y → PosMargins x → SameFiber x y →
        totalSum x ≤ I + J - 4 → BasicReach E x y) ∧
      ¬ PosMarginConnected E := by
  refine ⟨sharpE I J, ?_, ?_⟩
  · -- Part 1: Every positive-margin fiber with totalSum x ≤ I + J - 4 has size 1
    intro x y hx hy hpos hf htot
    by_cases hxy : x = y
    · subst hxy; exact BasicReach.refl _
    · exfalso
      obtain ⟨C, hposC, _⟩ := conformal_cycle_exists hx hy hf hxy
      have hCk3 : 3 ≤ C.k := by
        by_cases hk2 : C.k = 2
        · have hle : leTable (cyclePos C) x := by
            intro i j; simp only [cyclePos]; split
            · rename_i h; obtain ⟨t, rfl, rfl⟩ := h; have := hposC t; omega
            · omega
          exact False.elim (sharpE_no_basicStep (four_cycle_basic_step C hk2 hle))
        · have := C.hk; omega
      -- Every vertex of C must have val < 3 (since vertices with val >= 3 have degree 1)
      have hC_r : ∀ t : Fin C.k, (C.rs t).val < 3 := by
        intro t
        have hp := C.hpos t
        have hk0 : 0 < C.k := by omega
        obtain ⟨t', ht'⟩ := nextFin_surj hk0 t
        have hn : sharpE I J (C.rs t) (C.cs t') := ht' ▸ C.hneg t'
        have hne_c : (C.cs t).val ≠ (C.cs t').val := by
          intro hv
          have hteq : t = t' := C.cs_inj _ _ (Fin.ext hv)
          subst hteq
          exact nextFin_ne C.hk t ht'
        simp only [sharpE] at hp hn
        omega
      have hC_c : ∀ t : Fin C.k, (C.cs t).val < 3 := by
        intro t
        have hp := C.hpos t
        have hn := C.hneg t
        have hne_r : (C.rs t).val ≠ (C.rs (nextFin (by omega) t)).val := by
          intro hv
          exact nextFin_ne C.hk t (C.rs_inj _ _ (Fin.ext hv)).symm
        simp only [sharpE] at hp hn
        omega
      -- Decompose totalSum x into three disjoint regions:
      -- Region A: i < 3 and j < 3 (contains cyclePos C, so sum >= C.k >= 3)
      -- Region B: i >= 3 (every row i >= 3 has rowSum x i >= 1, so sum >= I - 3)
      -- Region C: i = 0 and j >= 3 (every col j >= 3 has x 0 j = colSum x j >= 1, so sum >= J - 3)
      let A : Table I J := fun i j => if i.val < 3 ∧ j.val < 3 then x i j else 0
      let B : Table I J := fun i j => if 3 ≤ i.val then x i j else 0
      let D : Table I J := fun i j => if i.val < 3 ∧ 3 ≤ j.val then x i j else 0
      have hsplit : ∀ i j, A i j + B i j + D i j = x i j := by
        intro i j; simp only [A, B, D]
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
        · have h1 : ¬ 3 ≤ i.val := by omega
          have h2 : ¬ 3 ≤ j.val := by omega
          simp [hi, hj, h1, h2]
        · have h1 : ¬ 3 ≤ i.val := by omega
          have h2 : 3 ≤ j.val := by omega
          simp [hi, hj, h1, h2]
        · have h1 : 3 ≤ i.val := by omega
          simp [hi, h1]
        · have h1 : 3 ≤ i.val := by omega
          simp [hi, h1]
      have htot_eq : totalSum A + totalSum B + totalSum D = totalSum x := by
        rw [← totalSum_addTable, ← totalSum_addTable]
        apply finSum_congr; intro i; apply finSum_congr; intro j
        exact hsplit i j
      -- Region A >= C.k >= 3
      have hA_ge : 3 ≤ totalSum A := by
        have hleA : leTable (cyclePos C) A := by
          intro i j; simp only [cyclePos, A]
          split
          · rename_i h
            obtain ⟨t, rfl, rfl⟩ := h
            have hr := hC_r t; have hc := hC_c t; have hlt := hposC t
            simp only [hr, hc, and_self, ↓reduceIte]; omega
          · omega
        have htotA : totalSum (cyclePos C) ≤ totalSum A :=
          finSum_le_finSum (fun i => finSum_le_finSum (fun j => hleA i j))
        rw [cyclePos_totalSum] at htotA; omega
      -- Region B >= I - 3
      have hB_ge : I - 3 ≤ totalSum B := by
        apply finSum_ge_of_ge_on_tail hI (fun i => rowSum B i)
        intro i hi
        have hrow : rowSum B i = rowSum x i := by
          apply finSum_congr; intro j; simp [B, hi]
        rw [hrow]; exact hpos.1 i
      -- Region D >= J - 3
      have hD_ge : J - 3 ≤ totalSum D := by
        rw [totalSum_eq_colSum]
        apply finSum_ge_of_ge_on_tail hJ (fun j => colSum D j)
        intro j hj
        have hcol : colSum D j = colSum x j := by
          apply finSum_congr; intro i
          simp only [D]
          by_cases hi : i.val < 3
          · simp [hi, hj]
          · have h0 : x i j = 0 := hx i j (by simp only [sharpE]; omega)
            simp [hi, h0]
        rw [hcol]; exact hpos.2 j
      omega
  · -- Part 2: Disconnected positive-margin fiber at total count I + J - 3
    intro hconn
    let x₁ : Table I J := fun i j =>
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
         (3 ≤ i.val ∧ j.val = 0) ∨ (i.val = 0 ∧ 3 ≤ j.val) then 1 else 0
    let x₂ : Table I J := fun i j =>
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) ∨
         (3 ≤ i.val ∧ j.val = 0) ∨ (i.val = 0 ∧ 3 ≤ j.val) then 1 else 0
    have hsup1 : Supported (sharpE I J) x₁ := by
      intro i j hne; simp only [x₁]; split
      · rename_i h; exfalso; apply hne; simp only [sharpE]; omega
      · rfl
    have hsup2 : Supported (sharpE I J) x₂ := by
      intro i j hne; simp only [x₂]; split
      · rename_i h; exfalso; apply hne; simp only [sharpE]; omega
      · rfl
    have hpos1 : PosMargins x₁ := by
      constructor
      · intro i
        by_cases h0 : i.val = 0
        · have h1 := le_finSum (fun j => x₁ i j) ⟨1, by omega⟩
          have hv : x₁ i ⟨1, by omega⟩ = 1 := by simp [x₁, h0]
          simp only [rowSum]; omega
        · by_cases h1 : i.val = 1
          · have h := le_finSum (fun j => x₁ i j) ⟨2, by omega⟩
            have hv : x₁ i ⟨2, by omega⟩ = 1 := by simp [x₁, h1]
            simp only [rowSum]; omega
          · have h := le_finSum (fun j => x₁ i j) ⟨0, by omega⟩
            have hv : x₁ i ⟨0, by omega⟩ = 1 := by
              have hge2 : i.val = 2 ∨ 3 ≤ i.val := by omega
              dsimp only [x₁]; split
              · rfl
              · rename_i hc; exfalso; apply hc; rcases hge2 with h2 | h3 <;> omega
            simp only [rowSum]; omega
      · intro j
        by_cases h0 : j.val = 0
        · have h := le_finSum (fun i => x₁ i j) ⟨2, by omega⟩
          have hv : x₁ ⟨2, by omega⟩ j = 1 := by simp [x₁, h0]
          simp only [colSum]; omega
        · by_cases h1 : j.val = 1
          · have h := le_finSum (fun i => x₁ i j) ⟨0, by omega⟩
            have hv : x₁ ⟨0, by omega⟩ j = 1 := by simp [x₁, h1]
            simp only [colSum]; omega
          · by_cases h2 : j.val = 2
            · have h := le_finSum (fun i => x₁ i j) ⟨1, by omega⟩
              have hv : x₁ ⟨1, by omega⟩ j = 1 := by simp [x₁, h2]
              simp only [colSum]; omega
            · have h := le_finSum (fun i => x₁ i j) ⟨0, by omega⟩
              have hv : x₁ ⟨0, by omega⟩ j = 1 := by
                have hge3 : 3 ≤ j.val := by omega
                dsimp only [x₁]; split
                · rfl
                · rename_i hc; exfalso; apply hc; omega
              simp only [colSum]; omega
    have hfib : SameFiber x₁ x₂ := by
      constructor
      · intro i
        by_cases h0 : i.val = 0
        · have hs1 : (fun j : Fin J => x₁ i j) =
              (fun j : Fin J => (if j = ⟨1, by omega⟩ then 1 else 0) +
                                (if 3 ≤ j.val then 1 else 0)) := by
            funext j; simp only [x₁]
            by_cases hj1 : j = ⟨1, by omega⟩
            · subst hj1; simp [h0]
            · have hjv : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
              by_cases hj3 : 3 ≤ j.val <;> simp [h0, hj1, hjv, hj3]
          have hs2 : (fun j : Fin J => x₂ i j) =
              (fun j : Fin J => (if j = ⟨2, by omega⟩ then 1 else 0) +
                                (if 3 ≤ j.val then 1 else 0)) := by
            funext j; simp only [x₂]
            by_cases hj2 : j = ⟨2, by omega⟩
            · subst hj2; simp [h0]
            · have hjv : j.val ≠ 2 := fun hv => hj2 (Fin.ext hv)
              by_cases hj3 : 3 ≤ j.val <;> simp [h0, hj2, hjv, hj3]
          simp only [rowSum]; rw [hs1, hs2, finSum_add, finSum_add, finSum_ite_eq, finSum_ite_eq]
        · by_cases h1 : i.val = 1
          · have hs1 : (fun j : Fin J => x₁ i j) = (fun j => if j = ⟨2, by omega⟩ then 1 else 0) := by
              funext j; simp only [x₁]
              by_cases hj : j = ⟨2, by omega⟩
              · subst hj; simp [h1]
              · have hjv : j.val ≠ 2 := fun hv => hj (Fin.ext hv)
                simp [h1, hj, hjv]
            have hs2 : (fun j : Fin J => x₂ i j) = (fun j => if j = ⟨0, by omega⟩ then 1 else 0) := by
              funext j; simp only [x₂]
              by_cases hj : j = ⟨0, by omega⟩
              · subst hj; simp [h1]
              · have hjv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
                simp [h1, hj, hjv]
            simp only [rowSum]; rw [hs1, hs2, finSum_ite_eq, finSum_ite_eq]
          · by_cases h2 : i.val = 2
            · have hs1 : (fun j : Fin J => x₁ i j) = (fun j => if j = ⟨0, by omega⟩ then 1 else 0) := by
                funext j; simp only [x₁]
                by_cases hj : j = ⟨0, by omega⟩
                · subst hj; simp [h2]
                · have hjv : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
                  simp [h2, hj, hjv]
              have hs2 : (fun j : Fin J => x₂ i j) = (fun j => if j = ⟨1, by omega⟩ then 1 else 0) := by
                funext j; simp only [x₂]
                by_cases hj : j = ⟨1, by omega⟩
                · subst hj; simp [h2]
                · have hjv : j.val ≠ 1 := fun hv => hj (Fin.ext hv)
                  simp [h2, hj, hjv]
              simp only [rowSum]; rw [hs1, hs2, finSum_ite_eq, finSum_ite_eq]
            · apply finSum_congr; intro j; simp [x₁, x₂, h0, h1, h2]
      · intro j
        by_cases h0 : j.val = 0
        · have hs1 : (fun i : Fin I => x₁ i j) =
              (fun i : Fin I => (if i = ⟨2, by omega⟩ then 1 else 0) +
                                (if 3 ≤ i.val then 1 else 0)) := by
            funext i; simp only [x₁]
            by_cases hi2 : i = ⟨2, by omega⟩
            · subst hi2; simp [h0]
            · have hiv : i.val ≠ 2 := fun hv => hi2 (Fin.ext hv)
              by_cases hi3 : 3 ≤ i.val <;> simp [h0, hi2, hiv, hi3]
          have hs2 : (fun i : Fin I => x₂ i j) =
              (fun i : Fin I => (if i = ⟨1, by omega⟩ then 1 else 0) +
                                (if 3 ≤ i.val then 1 else 0)) := by
            funext i; simp only [x₂]
            by_cases hi1 : i = ⟨1, by omega⟩
            · subst hi1; simp [h0]
            · have hiv : i.val ≠ 1 := fun hv => hi1 (Fin.ext hv)
              by_cases hi3 : 3 ≤ i.val <;> simp [h0, hi1, hiv, hi3]
          simp only [colSum]; rw [hs1, hs2, finSum_add, finSum_add, finSum_ite_eq, finSum_ite_eq]
        · by_cases h1 : j.val = 1
          · have hs1 : (fun i : Fin I => x₁ i j) = (fun i => if i = ⟨0, by omega⟩ then 1 else 0) := by
              funext i; simp only [x₁]
              by_cases hi : i = ⟨0, by omega⟩
              · subst hi; simp [h1]
              · have hiv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
                simp [h1, hi, hiv]
            have hs2 : (fun i : Fin I => x₂ i j) = (fun i => if i = ⟨2, by omega⟩ then 1 else 0) := by
              funext i; simp only [x₂]
              by_cases hi : i = ⟨2, by omega⟩
              · subst hi; simp [h1]
              · have hiv : i.val ≠ 2 := fun hv => hi (Fin.ext hv)
                simp [h1, hi, hiv]
            simp only [colSum]; rw [hs1, hs2, finSum_ite_eq, finSum_ite_eq]
          · by_cases h2 : j.val = 2
            · have hs1 : (fun i : Fin I => x₁ i j) = (fun i => if i = ⟨1, by omega⟩ then 1 else 0) := by
                funext i; simp only [x₁]
                by_cases hi : i = ⟨1, by omega⟩
                · subst hi; simp [h2]
                · have hiv : i.val ≠ 1 := fun hv => hi (Fin.ext hv)
                  simp [h2, hi, hiv]
              have hs2 : (fun i : Fin I => x₂ i j) = (fun i => if i = ⟨0, by omega⟩ then 1 else 0) := by
                funext i; simp only [x₂]
                by_cases hi : i = ⟨0, by omega⟩
                · subst hi; simp [h2]
                · have hiv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
                  simp [h2, hi, hiv]
              simp only [colSum]; rw [hs1, hs2, finSum_ite_eq, finSum_ite_eq]
            · apply finSum_congr; intro i; simp [x₁, x₂, h0, h1, h2]
    have hreach := hconn x₁ x₂ hsup1 hsup2 hpos1 hfib
    have heq := sharpE_basicReach_eq hreach
    have hcell := congrFun (congrFun heq ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [x₁, x₂] at hcell

/-! ## Section 8: Strict Separation from Chordal Bipartiteness (Minimal 4 × 3 Example) -/

/-- The 4 × 3 structural-zero pattern: C₆ on rows 0,1,2 × cols 0,1,2 plus universal row 3. -/
def E43 (i : Fin 4) (j : Fin 3) : Prop :=
  i.val = 3 ∨ i.val ≠ j.val

/-- Helper: injective map Fin k → Fin 3 implies k ≤ 3. -/
theorem inj_fin3_le {k : Nat} (f : Fin k → Fin 3) (hf : ∀ a b, f a = f b → a = b) : k ≤ 3 := by
  by_cases h4 : 4 ≤ k
  · exfalso
    let g : Nat → Fin 3 := fun t => if h : t < k then f ⟨t, h⟩ else ⟨0, by omega⟩
    obtain ⟨p, q, hpq, hq3, hgpq⟩ := pigeonhole_fin g
    have hp : p < k := by omega
    have hq : q < k := by omega
    simp only [g, hp, hq, ↓reduceDIte] at hgpq
    have heq := hf ⟨p, hp⟩ ⟨q, hq⟩ hgpq
    have := congrArg Fin.val heq; simp at this; omega
  · omega

/-- Helper: injective map Fin 3 → Fin 3 is surjective. -/
theorem inj_fin3_surj (f : Fin 3 → Fin 3) (hf : ∀ a b, f a = f b → a = b) (y : Fin 3) :
    ∃ x : Fin 3, f x = y := by
  have h01 : f 0 ≠ f 1 := fun h => by have := hf 0 1 h; exact absurd this (by decide)
  have h02 : f 0 ≠ f 2 := fun h => by have := hf 0 2 h; exact absurd this (by decide)
  have h12 : f 1 ≠ f 2 := fun h => by have := hf 1 2 h; exact absurd this (by decide)
  have hv01 : (f 0).val ≠ (f 1).val := fun h => h01 (Fin.ext h)
  have hv02 : (f 0).val ≠ (f 2).val := fun h => h02 (Fin.ext h)
  have hv12 : (f 1).val ≠ (f 2).val := fun h => h12 (Fin.ext h)
  have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt; have hy := y.isLt
  by_cases c0 : (f 0).val = y.val
  · exact ⟨0, Fin.ext c0⟩
  · by_cases c1 : (f 1).val = y.val
    · exact ⟨1, Fin.ext c1⟩
    · exact ⟨2, Fin.ext (by omega)⟩

/-- Helper: single-edge table with 1 at (i₀, j₀) and 0 elsewhere. -/
def unitTable {I J : Nat} (i₀ : Fin I) (j₀ : Fin J) : Table I J :=
  fun i j => if i = i₀ ∧ j = j₀ then 1 else 0

/-- Helper: adding a 2x2 swap of two unit tables to any base table R is a BasicStep. -/
theorem basicStep_unit_swap {I J : Nat} {E : Fin I → Fin J → Prop}
    (R : Table I J) (i₁ i₂ : Fin I) (j₁ j₂ : Fin J)
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h11 : E i₁ j₁) (h12 : E i₁ j₂) (h21 : E i₂ j₁) (h22 : E i₂ j₂) :
    BasicStep E
      (addTable R (addTable (unitTable i₁ j₂) (unitTable i₂ j₁)))
      (addTable R (addTable (unitTable i₁ j₁) (unitTable i₂ j₂))) := by
  refine ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, ?_, ?_, ?_⟩
  · simp [addTable, unitTable]; omega
  · simp [addTable, unitTable]; omega
  · intro i j
    simp only [addTable, unitTable]
    by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;>
    by_cases h3 : j = j₁ <;> by_cases h4 : j = j₂
    all_goals simp_all; try omega

/-- **Theorem 5 (Strict Separation of Positive-Margin Connectivity from Chordal Bipartiteness):**
    The 4 × 3 pattern E43 (C₆ + universal row) is:
    (1) NOT chordal bipartite (contains an induced 6-cycle),
    (2) NOT all-fibers connected (has a disconnected zero-margin fiber of total count 3),
    (3) YET PosMarginConnected E43 holds for ALL infinitely many positive-margin fibers! -/
theorem non_chordal_pos_connected_4x3 :
    ¬ ChordalBipartite E43 ∧ ¬ AllFibersConnected E43 ∧ PosMarginConnected E43 := by
  -- Explicit induced C₆ in E43: rs = [0,1,2], cs = [2,0,1]
  let C6 : SimpleCycle E43 := {
    k := 3
    hk := by omega
    rs := fun t => ⟨t.val, by have := t.isLt; omega⟩
    cs := fun t => ⟨(t.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    rs_inj := fun a b h => Fin.ext (congrArg (Fin.val : Fin 4 → Nat) h)
    cs_inj := fun a b h => by
      have hv := congrArg (Fin.val : Fin 3 → Nat) h; dsimp at hv
      have ha := a.isLt; have hb := b.isLt
      apply Fin.ext; omega
    hpos := fun t => by
      right; dsimp; have := t.isLt; omega
    hneg := fun t => by
      right; dsimp [nextFin]; have := t.isLt; omega
  }
  have hC6_ind : IsInduced C6 := by
    intro a b hab
    dsimp [C6, E43] at hab
    have ha : a.val < 3 := a.isLt
    have hb : b.val < 3 := b.isLt
    rcases hab with h3 | hne
    · omega
    · by_cases h1 : a.val = b.val
      · exact Or.inl (Fin.ext h1)
      · right; apply Fin.ext; dsimp [C6, nextFin]; omega
  refine ⟨?_, ?_, ?_⟩
  · -- (1) ¬ ChordalBipartite E43
    intro hcb
    exact hcb C6 (by dsimp [C6]; omega) hC6_ind
  · -- (2) ¬ AllFibersConnected E43 (cyclePos C6 is isolated because row 3 has sum 0)
    intro hall
    have hreach : BasicReach E43 (cyclePos C6) (cycleNeg C6) :=
      hall _ _ (cyclePos_Supported C6) (cycleNeg_Supported C6) (cyclePos_SameFiber_cycleNeg C6)
    have hno_step : ∀ y, ¬ BasicStep E43 (cyclePos C6) y := by
      intro y hstep
      obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, hx12, hx21, _⟩ := hstep
      have hi1_lt : i₁.val < 3 := by
        simp only [cyclePos, C6] at hx12
        split at hx12
        · rename_i h; obtain ⟨t, hr, _⟩ := h; rw [← hr]; exact t.isLt
        · omega
      have hi2_lt : i₂.val < 3 := by
        simp only [cyclePos, C6] at hx21
        split at hx21
        · rename_i h; obtain ⟨t, hr, _⟩ := h; rw [← hr]; exact t.isLt
        · omega
      have hi_ne : i₁.val ≠ i₂.val := fun hv => hi (Fin.ext hv)
      have hj_ne : j₁.val ≠ j₂.val := fun hv => hj (Fin.ext hv)
      simp only [E43] at h11 h12 h21 h22
      omega
    have haux : ∀ x y, BasicReach E43 x y → x = cyclePos C6 → y = cycleNeg C6 → False := by
      intro x y hr hx hy
      cases hr with
      | refl =>
        have heq : cyclePos C6 = cycleNeg C6 := hx.symm.trans hy
        have hdis := cyclePos_disjoint_cycleNeg C6 (C6.rs 0) (C6.cs 0)
        have h1 := cyclePos_at C6 0
        exact hdis ⟨h1, by rw [← heq]; exact h1⟩
      | step hstep _ =>
        subst hx
        exact hno_step _ hstep
    exact haux _ _ hreach rfl rfl
  · -- (3) PosMarginConnected E43 via Main Theorem 1 + uniform 3-step path!
    rw [problem4_iff_induced_cycle_edge_cover]
    intro C hk3 hCind W hW
    have hk_le : C.k ≤ 3 := inj_fin3_le C.cs C.cs_inj
    have hk_eq : C.k = 3 := by omega
    have hk0 : 0 < C.k := by omega
    -- Row 3 cannot be in range C.rs because row 3 is adjacent to all 3 columns
    have hr3_out : ∀ t : Fin C.k, C.rs t ≠ ⟨3, by omega⟩ := by
      intro t hrt
      let t1 : Fin C.k := nextFin hk0 t
      have hE : E43 (C.rs t) (C.cs t1) := by rw [hrt]; exact Or.inl rfl
      rcases hCind t t1 hE with heq | hnext
      · exact nextFin_ne C.hk t heq.symm
      · have hval : t.val = ((t.val + 1) % C.k + 1) % C.k := congrArg Fin.val hnext
        have htlt : t.val < 3 := by have := t.isLt; omega
        generalize hv : t.val = v at hval htlt
        rw [hk_eq] at hval; omega
    -- Since row 3 is outside C, rowSum W 3 ≥ 1, so ∃ j₀ with W 3 j₀ = 1
    have hrow3 : 1 ≤ rowSum W ⟨3, by omega⟩ := hW.1.2.2.1 ⟨3, by omega⟩ hr3_out
    obtain ⟨j₀, hj₀_pos⟩ := (finSum_pos_iff (fun j => W ⟨3, by omega⟩ j)).mp
      (Nat.lt_of_lt_of_le (by omega) hrow3)
    -- Surjectivity of C.cs gives t₀ with C.cs t₀ = j₀
    let cs3 : Fin 3 → Fin 3 := fun t => C.cs ⟨t.val, by omega⟩
    have hcs3_inj : ∀ a b, cs3 a = cs3 b → a = b := fun a b h => by
      have heq := C.cs_inj _ _ h
      exact Fin.ext (congrArg (Fin.val : Fin C.k → Nat) heq)
    obtain ⟨t₀_3, ht₀_3⟩ := inj_fin3_surj cs3 hcs3_inj j₀
    let t₀ : Fin C.k := ⟨t₀_3.val, by omega⟩
    have hcs_t₀ : C.cs t₀ = j₀ := ht₀_3
    let t₁ : Fin C.k := nextFin hk0 t₀
    let t₂ : Fin C.k := nextFin hk0 t₁
    have hnext_t₂ : nextFin hk0 t₂ = t₀ := by
      apply Fin.ext; simp only [t₂, t₁, nextFin]
      have htlt : t₀.val < 3 := by have := t₀.isLt; omega
      generalize hv : t₀.val = v at htlt ⊢
      rw [hk_eq]; omega
    have ht01 : t₀ ≠ t₁ := (nextFin_ne C.hk t₀).symm
    have ht12 : t₁ ≠ t₂ := (nextFin_ne C.hk t₁).symm
    have ht20 : t₂ ≠ t₀ := by intro h; exact nextFin_ne C.hk t₂ (hnext_t₂.trans h.symm)
    -- Lift from W₁ = unitTable 3 j₀ to W
    let r3 : Fin 4 := ⟨3, by omega⟩
    let W₁ : Table 4 3 := unitTable r3 j₀
    have hW1_le : leTable W₁ W := by
      intro i j; simp only [W₁, unitTable]
      split
      · rename_i h; rcases h with ⟨rfl, rfl⟩; exact hj₀_pos
      · omega
    -- Construct the 3 intermediate tables from cyclePos C + W₁ to cycleNeg C + W₁
    let T0 : Table 4 3 := addTable (cyclePos C) W₁
    let T1 : Table 4 3 := addTable (addTable (unitTable (C.rs t₀) (C.cs t₀))
                                             (unitTable (C.rs t₂) (C.cs t₂)))
                                   (addTable (unitTable (C.rs t₁) (C.cs t₀))
                                             (unitTable r3 (C.cs t₁)))
    let T2 : Table 4 3 := addTable (addTable (unitTable (C.rs t₀) (C.cs t₀))
                                             (unitTable (C.rs t₁) (C.cs t₀)))
                                   (addTable (unitTable (C.rs t₂) (C.cs t₁))
                                             (unitTable r3 (C.cs t₂)))
    let T3 : Table 4 3 := addTable (cycleNeg C) W₁
    -- Helper: characterization of cyclePos C and cycleNeg C in terms of t₀, t₁, t₂
    have hall_t : ∀ t : Fin C.k, t = t₀ ∨ t = t₁ ∨ t = t₂ := by
      intro t
      have h0 : t₀.val < 3 := by have := t₀.isLt; omega
      have ht : t.val < 3 := by have := t.isLt; omega
      have h1 : t₁.val = (t₀.val + 1) % 3 := by
        have hv : t₁.val = (t₀.val + 1) % C.k := rfl
        rw [hv]; generalize t₀.val = v; rw [hk_eq]
      have h2 : t₂.val = ((t₀.val + 1) % 3 + 1) % 3 := by
        have hv : t₂.val = ((t₀.val + 1) % C.k + 1) % C.k := rfl
        rw [hv]; generalize t₀.val = v; rw [hk_eq]
      by_cases c0 : t.val = t₀.val
      · exact Or.inl (Fin.ext c0)
      · by_cases c1 : t.val = t₁.val
        · exact Or.inr (Or.inl (Fin.ext c1))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    have hT0_eq : ∀ i j,
        T0 i j = unitTable (C.rs t₀) (C.cs t₀) i j + unitTable (C.rs t₁) (C.cs t₁) i j +
                 unitTable (C.rs t₂) (C.cs t₂) i j + unitTable r3 (C.cs t₀) i j := by
      intro i j
      simp only [T0, addTable, W₁, ← hcs_t₀, unitTable, cyclePos]
      have hp_iff : (∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j) ↔
          (i = C.rs t₀ ∧ j = C.cs t₀) ∨ (i = C.rs t₁ ∧ j = C.cs t₁) ∨ (i = C.rs t₂ ∧ j = C.cs t₂) := by
        constructor
        · rintro ⟨t, rfl, rfl⟩
          rcases hall_t t with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨t₀, rfl, rfl⟩
          · exact ⟨t₁, rfl, rfl⟩
          · exact ⟨t₂, rfl, rfl⟩
      have hne01 : C.rs t₀ ≠ C.rs t₁ := fun h => ht01 (C.rs_inj _ _ h)
      have hne12 : C.rs t₁ ≠ C.rs t₂ := fun h => ht12 (C.rs_inj _ _ h)
      have hne20 : C.rs t₂ ≠ C.rs t₀ := fun h => ht20 (C.rs_inj _ _ h)
      by_cases c0 : i = C.rs t₀ ∧ j = C.cs t₀
      · rcases c0 with ⟨rfl, rfl⟩
        have h1 : ∃ t : Fin C.k, C.rs t = C.rs t₀ ∧ C.cs t = C.cs t₀ := ⟨t₀, rfl, rfl⟩
        simp [h1, hne01, hne20.symm]
      · by_cases c1 : i = C.rs t₁ ∧ j = C.cs t₁
        · rcases c1 with ⟨rfl, rfl⟩
          have h1 : ∃ t : Fin C.k, C.rs t = C.rs t₁ ∧ C.cs t = C.cs t₁ := ⟨t₁, rfl, rfl⟩
          simp [h1, hne01.symm, hne12]
        · by_cases c2 : i = C.rs t₂ ∧ j = C.cs t₂
          · rcases c2 with ⟨rfl, rfl⟩
            have h1 : ∃ t : Fin C.k, C.rs t = C.rs t₂ ∧ C.cs t = C.cs t₂ := ⟨t₂, rfl, rfl⟩
            simp [h1, hne20, hne12.symm]
          · have hno : ¬ ∃ t : Fin C.k, C.rs t = i ∧ C.cs t = j := by
              intro h; rcases hp_iff.mp h with h0 | h1 | h2
              · exact c0 h0
              · exact c1 h1
              · exact c2 h2
            simp [hno, c0, c1, c2]
    have hT3_eq : ∀ i j,
        T3 i j = unitTable (C.rs t₁) (C.cs t₀) i j + unitTable (C.rs t₂) (C.cs t₁) i j +
                 unitTable (C.rs t₀) (C.cs t₂) i j + unitTable r3 (C.cs t₀) i j := by
      intro i j
      simp only [T3, addTable, W₁, ← hcs_t₀, unitTable, cycleNeg]
      have hn_iff : (∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j) ↔
          (i = C.rs t₁ ∧ j = C.cs t₀) ∨ (i = C.rs t₂ ∧ j = C.cs t₁) ∨ (i = C.rs t₀ ∧ j = C.cs t₂) := by
        constructor
        · rintro ⟨t, rfl, rfl⟩
          rcases hall_t t with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨by rw [hnext_t₂], rfl⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨t₀, rfl, rfl⟩
          · exact ⟨t₁, rfl, rfl⟩
          · exact ⟨t₂, by rw [hnext_t₂], rfl⟩
      have hne01 : C.rs t₀ ≠ C.rs t₁ := fun h => ht01 (C.rs_inj _ _ h)
      have hne12 : C.rs t₁ ≠ C.rs t₂ := fun h => ht12 (C.rs_inj _ _ h)
      have hne20 : C.rs t₂ ≠ C.rs t₀ := fun h => ht20 (C.rs_inj _ _ h)
      by_cases c0 : i = C.rs t₁ ∧ j = C.cs t₀
      · rcases c0 with ⟨rfl, rfl⟩
        have h1 : ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs t₁ ∧ C.cs t = C.cs t₀ := ⟨t₀, rfl, rfl⟩
        simp [h1, hne12, hne01.symm]
      · by_cases c1 : i = C.rs t₂ ∧ j = C.cs t₁
        · rcases c1 with ⟨rfl, rfl⟩
          have h1 : ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs t₂ ∧ C.cs t = C.cs t₁ := ⟨t₁, rfl, rfl⟩
          simp [h1, hne12.symm, hne20]
        · by_cases c2 : i = C.rs t₀ ∧ j = C.cs t₂
          · rcases c2 with ⟨rfl, rfl⟩
            have h1 : ∃ t : Fin C.k, C.rs (nextFin hk0 t) = C.rs t₀ ∧ C.cs t = C.cs t₂ :=
              ⟨t₂, by rw [hnext_t₂], rfl⟩
            simp [h1, hne01, hne20.symm]
          · have hno : ¬ ∃ t : Fin C.k, C.rs (nextFin hk0 t) = i ∧ C.cs t = j := by
              intro h; rcases hn_iff.mp h with h0 | h1 | h2
              · exact c0 h0
              · exact c1 h1
              · exact c2 h2
            simp [hno, c0, c1, c2]
    have hne_r0_3 : C.rs t₀ ≠ r3 := hr3_out t₀
    have hne_r1_3 : C.rs t₁ ≠ r3 := hr3_out t₁
    have hne_r2_3 : C.rs t₂ ≠ r3 := hr3_out t₂
    have hne_c01 : C.cs t₀ ≠ C.cs t₁ := fun h => ht01 (C.cs_inj _ _ h)
    have hne_c12 : C.cs t₁ ≠ C.cs t₂ := fun h => ht12 (C.cs_inj _ _ h)
    have hne_c20 : C.cs t₂ ≠ C.cs t₀ := fun h => ht20 (C.cs_inj _ _ h)
    -- Step 1: T0 → T1 on rows (r3, rs t₁), cols (cs t₁, cs t₀)
    have hstep1 : BasicStep E43 T0 T1 := by
      let R1 := addTable (unitTable (C.rs t₀) (C.cs t₀)) (unitTable (C.rs t₂) (C.cs t₂))
      have h := basicStep_unit_swap R1 r3 (C.rs t₁) (C.cs t₁) (C.cs t₀)
        hne_r1_3.symm hne_c01.symm (Or.inl rfl) (Or.inl rfl) (C.hpos t₁) (C.hneg t₀)
      have heq0 : T0 = addTable R1 (addTable (unitTable r3 (C.cs t₀)) (unitTable (C.rs t₁) (C.cs t₁))) := by
        funext i j; rw [hT0_eq i j]; simp only [R1, addTable]; omega
      have heq1 : T1 = addTable R1 (addTable (unitTable r3 (C.cs t₁)) (unitTable (C.rs t₁) (C.cs t₀))) := by
        funext i j; simp only [T1, R1, addTable]; omega
      rw [heq0, heq1]; exact h
    -- Step 2: T1 → T2 on rows (r3, rs t₂), cols (cs t₂, cs t₁)
    have hstep2 : BasicStep E43 T1 T2 := by
      let R2 := addTable (unitTable (C.rs t₀) (C.cs t₀)) (unitTable (C.rs t₁) (C.cs t₀))
      have h := basicStep_unit_swap R2 r3 (C.rs t₂) (C.cs t₂) (C.cs t₁)
        hne_r2_3.symm hne_c12.symm (Or.inl rfl) (Or.inl rfl) (C.hpos t₂) (C.hneg t₁)
      have heq1 : T1 = addTable R2 (addTable (unitTable r3 (C.cs t₁)) (unitTable (C.rs t₂) (C.cs t₂))) := by
        funext i j; simp only [T1, R2, addTable]; omega
      have heq2 : T2 = addTable R2 (addTable (unitTable r3 (C.cs t₂)) (unitTable (C.rs t₂) (C.cs t₁))) := by
        funext i j; simp only [T2, R2, addTable]; omega
      rw [heq1, heq2]; exact h
    -- Step 3: T2 → T3 on rows (r3, rs t₀), cols (cs t₀, cs t₂)
    have hstep3 : BasicStep E43 T2 T3 := by
      let R3 := addTable (unitTable (C.rs t₁) (C.cs t₀)) (unitTable (C.rs t₂) (C.cs t₁))
      have h := basicStep_unit_swap R3 r3 (C.rs t₀) (C.cs t₀) (C.cs t₂)
        hne_r0_3.symm hne_c20.symm (Or.inl rfl) (Or.inl rfl) (C.hpos t₀) (hnext_t₂ ▸ C.hneg t₂)
      have heq2 : T2 = addTable R3 (addTable (unitTable r3 (C.cs t₂)) (unitTable (C.rs t₀) (C.cs t₀))) := by
        funext i j; simp only [T2, R3, addTable]; omega
      have heq3 : T3 = addTable R3 (addTable (unitTable r3 (C.cs t₀)) (unitTable (C.rs t₀) (C.cs t₂))) := by
        funext i j; rw [hT3_eq i j]; simp only [R3, addTable]; omega
      rw [heq2, heq3]; exact h
    have hreach03 : BasicReach E43 T0 T3 :=
      BasicReach.step hstep1 (BasicReach.step hstep2 (BasicReach.step hstep3 (BasicReach.refl _)))
    -- Lift by r_rem = W - W₁
    let r_rem : Table 4 3 := subTable W W₁
    have hlift := BasicReach_addTable r_rem hreach03
    have hlhs : addTable T0 r_rem = addTable (cyclePos C) W := by
      funext i j; simp only [T0, addTable, subTable, r_rem]; have := hW1_le i j; omega
    have hrhs : addTable T3 r_rem = addTable (cycleNeg C) W := by
      funext i j; simp only [T3, addTable, subTable, r_rem]; have := hW1_le i j; omega
    rw [hlhs, hrhs] at hlift
    exact hlift

end YoshidaProblem4

#print axioms YoshidaProblem4.problem4_iff_induced_cycle_edge_cover
#print axioms YoshidaProblem4.problem4_iff_bounded_total
#print axioms YoshidaProblem4.chordal_bipartite_all_fibers_connected
#print axioms YoshidaProblem4.bound_sharp
#print axioms YoshidaProblem4.non_chordal_pos_connected_4x3

