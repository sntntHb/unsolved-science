/-!
# RTA Open Problem #69 (Mid-Commutativity): Unification Type and Non-1-Syntacticity

We formalize two theorems resolving core parts of the mid-commutativity question in
RTA Open Problem #69 (Kirchner and Zhang, 1993):
  M = { (x + y) + (u + v) = (x + u) + (y + v) }.

1. **Exact Unification Type = Infinitary (omega)** (`midComm_unification_type_infinitary`):
  - Every finite M-unification problem (over any type `C` of constants, including
    `C = Empty` for elementary unification and arbitrary `C` for unification with constants)
    possesses a minimal complete set of M-unifiers (via well-foundedness of the strict
    instantiation preorder using a lexicographic `Nat × Nat` measure). Thus M is NOT type zero.
  - The single elementary equation `x + y =?_M u + v` has an infinite family `{σ_k}_{k : Nat}`
    of pairwise incomparable minimal M-unifiers, so NO finite complete set of M-unifiers exists.
    Thus M is neither unitary nor finitary.
   - Together, the unification type of mid-commutativity M is **infinitary**.

2. **Syntactic Type Lower Bound: M is Not 1-Syntactic** (`midComm_not_one_syntactic`):
   - For every finite presentation `E'` sound for `=_M`, there exist terms `s, t` with `s =_M t`
     that cannot be connected by any `E'`-proof using at most one root step.
   - Thus M is not syntactic (not 1-syntactic in the sense of Boudet and Contejean, 1992).

Pure Lean 4.36.0 (`Init`-only, zero external imports).
-/

namespace MidComm

/-- Terms over a binary operator `+`, variables `Nat`, and constants `C`. -/
inductive Term (C : Type) where
  | var   : Nat → Term C
  | const : C → Term C
  | add   : Term C → Term C → Term C
  deriving DecidableEq

/-- Substitutions mapping variable indices to terms. -/
abbrev Subst (C : Type) := Nat → Term C

/-- Apply a substitution to a term. -/
def subst {C : Type} (ρ : Subst C) : Term C → Term C
  | .var x     => ρ x
  | .const c   => .const c
  | .add t1 t2 => .add (subst ρ t1) (subst ρ t2)

/-- Composition of substitutions: `comp ρ₂ ρ₁ x = subst ρ₂ (ρ₁ x)`. -/
def comp {C : Type} (ρ₂ ρ₁ : Subst C) : Subst C :=
  fun x => subst ρ₂ (ρ₁ x)

theorem subst_id {C : Type} (t : Term C) : subst Term.var t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | add t1 t2 ih1 ih2 => simp [subst, ih1, ih2]

theorem subst_comp {C : Type} (ρ₂ ρ₁ : Subst C) (t : Term C) :
    subst ρ₂ (subst ρ₁ t) = subst (comp ρ₂ ρ₁) t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | add t1 t2 ih1 ih2 => simp [subst, ih1, ih2]

/-- Number of leaves of a term (always `≥ 1`). -/
def size {C : Type} : Term C → Nat
  | .var _     => 1
  | .const _   => 1
  | .add t1 t2 => size t1 + size t2

theorem size_pos {C : Type} (t : Term C) : 1 ≤ size t := by
  induction t with
  | var _ => exact Nat.le_refl 1
  | const _ => exact Nat.le_refl 1
  | add t1 t2 ih1 ih2 =>
    simp [size]
    omega

/-- Height of a term (leaves have height 0). -/
def height {C : Type} : Term C → Nat
  | .var _     => 0
  | .const _   => 0
  | .add t1 t2 => 1 + max (height t1) (height t2)

/-- List of variable occurrences in a term. -/
def vars {C : Type} : Term C → List Nat
  | .var x     => [x]
  | .const _   => []
  | .add t1 t2 => vars t1 ++ vars t2

theorem vars_length_le_size {C : Type} (t : Term C) : (vars t).length ≤ size t := by
  induction t with
  | var _ => simp [vars, size]
  | const _ => simp [vars, size]
  | add t1 t2 ih1 ih2 =>
    simp [vars, size, List.length_append]
    omega

theorem size_le_subst {C : Type} (ρ : Subst C) (t : Term C) :
    size t ≤ size (subst ρ t) := by
  induction t with
  | var x => exact size_pos (ρ x)
  | const _ => exact Nat.le_refl 1
  | add t1 t2 ih1 ih2 =>
    simp [size, subst]
    omega

theorem size_subst_eq_imp_var_size_one {C : Type} (ρ : Subst C) (t : Term C)
    (h : size (subst ρ t) = size t) :
    ∀ z, z ∈ vars t → size (ρ z) = 1 := by
  induction t with
  | var x =>
    intro z hz
    simp [vars] at hz
    subst hz
    simpa [subst, size] using h
  | const _ =>
    intro z hz
    simp [vars] at hz
  | add t1 t2 ih1 ih2 =>
    simp [size, subst] at h
    have h1 := size_le_subst ρ t1
    have h2 := size_le_subst ρ t2
    have eq1 : size (subst ρ t1) = size t1 := by omega
    have eq2 : size (subst ρ t2) = size t2 := by omega
    intro z hz
    simp [vars] at hz
    cases hz with
    | inl hzl => exact ih1 eq1 z hzl
    | inr hzr => exact ih2 eq2 z hzr

theorem mem_vars_subst_iff {C : Type} (ρ : Subst C) (t : Term C) (w : Nat) :
    w ∈ vars (subst ρ t) ↔ ∃ z, z ∈ vars t ∧ w ∈ vars (ρ z) := by
  induction t with
  | var x =>
    simp [subst, vars]
  | const _ =>
    simp [subst, vars]
  | add t1 t2 ih1 ih2 =>
    simp [subst, vars, ih1, ih2]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        rcases h1 with ⟨z, hz, hw⟩
        exact ⟨z, Or.inl hz, hw⟩
      | inr h2 =>
        rcases h2 with ⟨z, hz, hw⟩
        exact ⟨z, Or.inr hz, hw⟩
    · intro h
      rcases h with ⟨z, hz, hw⟩
      cases hz with
      | inl hzl => exact Or.inl ⟨z, hzl, hw⟩
      | inr hzr => exact Or.inr ⟨z, hzr, hw⟩

theorem subst_congr_on_vars {C : Type} (ρ₁ ρ₂ : Subst C) (t : Term C)
    (h : ∀ z, z ∈ vars t → ρ₁ z = ρ₂ z) :
    subst ρ₁ t = subst ρ₂ t := by
  induction t with
  | var x =>
    exact h x (by simp [vars])
  | const _ => rfl
  | add t1 t2 ih1 ih2 =>
    simp [subst]
    constructor
    · exact ih1 (fun z hz => h z (by simp [vars, hz]))
    · exact ih2 (fun z hz => h z (by simp [vars, hz]))

/-! ## Mid-Commutativity Equivalence Relation -/

/-- One step of mid-commutativity `(x + y) + (u + v) = (x + u) + (y + v)` in context. -/
inductive MStep {C : Type} : Term C → Term C → Prop where
  | root (x y u v : Term C) :
      MStep (.add (.add x y) (.add u v)) (.add (.add x u) (.add y v))
  | left {s1 s2 : Term C} (t : Term C) :
      MStep s1 s2 → MStep (.add s1 t) (.add s2 t)
  | right (s : Term C) {t1 t2 : Term C} :
      MStep t1 t2 → MStep (.add s t1) (.add s t2)

theorem MStep.symm {C : Type} {s t : Term C} (h : MStep s t) : MStep t s := by
  induction h with
  | root x y u v => exact .root x u y v
  | left t _ ih => exact .left t ih
  | right s _ ih => exact .right s ih

/-- Reflexive-transitive closure of `MStep` (symmetric since `MStep` is symmetric). -/
inductive MEquiv {C : Type} : Term C → Term C → Prop where
  | refl (t : Term C) : MEquiv t t
  | step {s t u : Term C} : MStep s t → MEquiv t u → MEquiv s u

theorem MEquiv.trans {C : Type} {s t u : Term C} (h1 : MEquiv s t) (h2 : MEquiv t u) :
    MEquiv s u := by
  induction h1 with
  | refl _ => exact h2
  | step hst _ ih => exact .step hst (ih h2)

theorem MEquiv.symm {C : Type} {s t : Term C} (h : MEquiv s t) : MEquiv t s := by
  induction h with
  | refl _ => exact .refl _
  | step hst _ ih => exact ih.trans (.step hst.symm (.refl _))

theorem MEquiv.add_left {C : Type} {s1 s2 : Term C} (t : Term C) (h : MEquiv s1 s2) :
    MEquiv (.add s1 t) (.add s2 t) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (.left t hstep) ih

theorem MEquiv.add_right {C : Type} (s : Term C) {t1 t2 : Term C} (h : MEquiv t1 t2) :
    MEquiv (.add s t1) (.add s t2) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (.right s hstep) ih

theorem MEquiv.add_congr {C : Type} {s1 s2 t1 t2 : Term C}
    (h1 : MEquiv s1 s2) (h2 : MEquiv t1 t2) :
    MEquiv (.add s1 t1) (.add s2 t2) :=
  (MEquiv.add_left t1 h1).trans (MEquiv.add_right s2 h2)

theorem MStep.subst {C : Type} (ρ : Subst C) {s t : Term C} (h : MStep s t) :
    MStep (MidComm.subst ρ s) (MidComm.subst ρ t) := by
  induction h with
  | root x y u v => exact .root _ _ _ _
  | left t _ ih => exact .left _ ih
  | right s _ ih => exact .right _ ih

theorem MEquiv.subst {C : Type} (ρ : Subst C) {s t : Term C} (h : MEquiv s t) :
    MEquiv (MidComm.subst ρ s) (MidComm.subst ρ t) := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step (hstep.subst ρ) ih

theorem MEquiv.subst_congr {C : Type} {ρ₁ ρ₂ : Subst C} (t : Term C)
    (h : ∀ x, x ∈ vars t → MEquiv (ρ₁ x) (ρ₂ x)) :
    MEquiv (MidComm.subst ρ₁ t) (MidComm.subst ρ₂ t) := by
  induction t with
  | var x => exact h x (by simp [vars])
  | const _ => exact .refl _
  | add t1 t2 ih1 ih2 =>
    exact MEquiv.add_congr
      (ih1 (fun x hx => h x (by simp [vars, hx])))
      (ih2 (fun x hx => h x (by simp [vars, hx])))

theorem MStep.size_eq {C : Type} {s t : Term C} (h : MStep s t) : size s = size t := by
  induction h with
  | root x y u v =>
    simp [size]
    omega
  | left t _ ih =>
    simp [size, ih]
  | right s _ ih =>
    simp [size, ih]

theorem MEquiv.size_eq {C : Type} {s t : Term C} (h : MEquiv s t) : size s = size t := by
  induction h with
  | refl _ => rfl
  | step hstep _ ih => exact hstep.size_eq.trans ih

theorem MStep.mem_vars_iff {C : Type} {s t : Term C} (h : MStep s t) (z : Nat) :
    z ∈ vars s ↔ z ∈ vars t := by
  induction h with
  | root x y u v =>
    simp [vars]
    constructor
    · intro h
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · intro h
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  | left t _ ih =>
    simp [vars, ih]
  | right s _ ih =>
    simp [vars, ih]

theorem MEquiv.mem_vars_iff {C : Type} {s t : Term C} (h : MEquiv s t) (z : Nat) :
    z ∈ vars s ↔ z ∈ vars t := by
  induction h with
  | refl _ => exact Iff.rfl
  | step hstep _ ih => exact (hstep.mem_vars_iff z).trans ih

theorem MEquiv.var_eq {C : Type} {x : Nat} {t : Term C} (h : MEquiv (.var x) t) :
    t = .var x := by
  cases h with
  | refl _ => rfl
  | step hstep _ => cases hstep

/-! ## Deduplication and Finite List Pigeonhole Lemmas -/

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {x : Nat} {l : List Nat} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a xs ih =>
    simp [dedup]
    split
    · rename_i ha
      constructor
      · intro h
        exact Or.inr (ih.mp h)
      · intro h
        cases h with
        | inl hxa => subst hxa; exact ih.mpr ha
        | inr hxs => exact ih.mpr hxs
    · simp [ih]

theorem nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a xs ih =>
    simp [dedup]
    split
    · exact ih
    · rename_i ha
      exact List.nodup_cons.mpr ⟨fun h => ha (mem_dedup.mp h), ih⟩

theorem dedup_length_le (l : List Nat) : (dedup l).length ≤ l.length := by
  induction l with
  | nil => simp [dedup]
  | cons a xs ih =>
    simp [dedup]
    split
    · omega
    · simp; omega

/-- Remove all occurrences of `a` from a list of `Nat`. -/
def removeNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then removeNat a xs else x :: removeNat a xs

theorem mem_removeNat {a x : Nat} {l : List Nat} :
    x ∈ removeNat a l ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp [removeNat]
  | cons y ys ih =>
    simp [removeNat]
    split
    · rename_i hya
      subst hya
      constructor
      · intro h
        have ⟨h1, h2⟩ := ih.mp h
        exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hxy => exact absurd hxy h2
        | inr hys => exact ih.mpr ⟨hys, h2⟩
    · rename_i hya
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact ⟨Or.inl rfl, hya⟩
        · have ⟨h1, h2⟩ := ih.mp hys
          exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hxy => subst hxy; exact List.mem_cons_self
        | inr hys => exact List.mem_cons_of_mem y (ih.mpr ⟨hys, h2⟩)

theorem nodup_removeNat {a : Nat} {l : List Nat} (h : l.Nodup) : (removeNat a l).Nodup := by
  induction l with
  | nil => simp [removeNat]
  | cons y ys ih =>
    have ⟨hy, hys⟩ := List.nodup_cons.mp h
    simp [removeNat]
    split
    · exact ih hys
    · exact List.nodup_cons.mpr ⟨fun hmem => hy (mem_removeNat.mp hmem).1, ih hys⟩

theorem length_removeNat_of_mem {a : Nat} {l : List Nat} (hn : l.Nodup) (hm : a ∈ l) :
    (removeNat a l).length + 1 = l.length := by
  induction l with
  | nil => cases hm
  | cons y ys ih =>
    have ⟨hy, hys⟩ := List.nodup_cons.mp hn
    simp [removeNat]
    split
    · rename_i hya
      subst hya
      have hnot : y ∉ ys := hy
      have hrem : removeNat y ys = ys := by
        clear ih hm hy hys hn
        induction ys with
        | nil => rfl
        | cons z zs ihz =>
          have hzy : z ≠ y := fun h => hnot (by simp [h])
          have hnot' : y ∉ zs := fun h => hnot (by simp [h])
          simp [removeNat, hzy, ihz hnot']
      rw [hrem]
    · rename_i hya
      have hmem : a ∈ ys := by
        cases hm with
        | head => exact absurd rfl hya
        | tail _ h => exact h
      have := ih hys hmem
      simp
      omega

theorem length_le_of_nodup_subset {l1 l2 : List Nat}
    (hn : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    have ha2 : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x, x ∈ xs → x ∈ removeNat a l2 := by
      intro x hx
      refine mem_removeNat.mpr ⟨hsub x (by simp [hx]), ?_⟩
      intro hxa
      subst hxa
      exact ha hx
    have hle := ih hxs hsub'
    have hlen : (removeNat a l2).length + 1 ≤ l2.length := by
      clear ih hsub hsub' hle ha hxs hn
      induction l2 with
      | nil => cases ha2
      | cons y ys ihy =>
        simp [removeNat]
        split
        · have hle2 : (removeNat a ys).length ≤ ys.length := by
            clear ihy ha2
            induction ys with
            | nil => simp [removeNat]
            | cons z zs ihz =>
              simp only [removeNat]
              split
              · simp; omega
              · simp; omega
          omega
        · rename_i hya
          have hmem : a ∈ ys := by
            cases ha2 with
            | head => exact absurd rfl hya
            | tail _ h => exact h
          have := ihy hmem
          simp; omega
    simp; omega

/-- If a partial map `f : Nat → Option Nat` covers a `Nodup` list `B` from a `Nodup` list `A`,
    then `B.length ≤ A.length`. -/
theorem partial_surj_length_le {A B : List Nat} (f : Nat → Option Nat)
    (hB : B.Nodup)
    (hcov : ∀ b, b ∈ B → ∃ a, a ∈ A ∧ f a = some b) :
    B.length ≤ A.length := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact Nat.le_refl 0
    | cons b bs =>
      rcases hcov b (by simp) with ⟨a, ha, _⟩
      cases ha
  | cons a as ih =>
    cases hfa : f a with
    | none =>
      have hcov' : ∀ b, b ∈ B → ∃ a', a' ∈ as ∧ f a' = some b := by
        intro b hb
        rcases hcov b hb with ⟨a', ha', hfa'⟩
        cases ha' with
        | head => rw [hfa] at hfa'; cases hfa'
        | tail _ h => exact ⟨a', h, hfa'⟩
      have := ih hB hcov'
      simp; omega
    | some y =>
      have hB' : (removeNat y B).Nodup := nodup_removeNat hB
      have hcov' : ∀ b, b ∈ removeNat y B → ∃ a', a' ∈ as ∧ f a' = some b := by
        intro b hb
        have ⟨hbB, hby⟩ := mem_removeNat.mp hb
        rcases hcov b hbB with ⟨a', ha', hfa'⟩
        cases ha' with
        | head =>
          rw [hfa] at hfa'
          cases hfa'
          exact absurd rfl hby
        | tail _ h => exact ⟨a', h, hfa'⟩
      have hle := ih hB' hcov'
      by_cases hy : y ∈ B
      · have heq := length_removeNat_of_mem hB hy
        simp; omega
      · have hrem : removeNat y B = B := by
          clear ih hcov hcov' hle hB hB'
          induction B with
          | nil => rfl
          | cons z zs ihz =>
            have hzy : z ≠ y := fun h => hy (by simp [h])
            have hy' : y ∉ zs := fun h => hy (by simp [h])
            simp [removeNat, hzy, ihz hy']
        rw [hrem] at hle
        simp; omega

/-- If `B.length = A.length` under a covering partial map `f : Nat → Option Nat`
    with `A.Nodup` and `B.Nodup`, then `f` is total and injective on `A`. -/
theorem partial_surj_eq_imp_total_inj {A B : List Nat} (f : Nat → Option Nat)
    (hA : A.Nodup) (hB : B.Nodup)
    (hcov : ∀ b, b ∈ B → ∃ a, a ∈ A ∧ f a = some b)
    (hlen : B.length = A.length) :
    (∀ a, a ∈ A → ∃ b, b ∈ B ∧ f a = some b) ∧
    (∀ a1 a2, a1 ∈ A → a2 ∈ A → f a1 = f a2 → a1 = a2) := by
  induction A generalizing B with
  | nil =>
    constructor
    · intro a ha; cases ha
    · intro a1 _ ha1; cases ha1
  | cons a as ih =>
    have ⟨ha_not, has_nodup⟩ := List.nodup_cons.mp hA
    cases hfa : f a with
    | none =>
      have hcov' : ∀ b, b ∈ B → ∃ a', a' ∈ as ∧ f a' = some b := by
        intro b hb
        rcases hcov b hb with ⟨a', ha', hfa'⟩
        cases ha' with
        | head => rw [hfa] at hfa'; cases hfa'
        | tail _ h => exact ⟨a', h, hfa'⟩
      have hle := partial_surj_length_le f hB hcov'
      simp at hlen
      omega
    | some y =>
      by_cases hy : y ∈ B
      · have hB' : (removeNat y B).Nodup := nodup_removeNat hB
        have hcov' : ∀ b, b ∈ removeNat y B → ∃ a', a' ∈ as ∧ f a' = some b := by
          intro b hb
          have ⟨hbB, hby⟩ := mem_removeNat.mp hb
          rcases hcov b hbB with ⟨a', ha', hfa'⟩
          cases ha' with
          | head =>
            rw [hfa] at hfa'
            cases hfa'
            exact absurd rfl hby
          | tail _ h => exact ⟨a', h, hfa'⟩
        have hrem_len := length_removeNat_of_mem hB hy
        have hlen' : (removeNat y B).length = as.length := by
          simp at hlen; omega
        have ⟨htot', hinj'⟩ := ih has_nodup hB' hcov' hlen'
        constructor
        · intro x hx
          cases hx with
          | head => exact ⟨y, hy, hfa⟩
          | tail _ hxs =>
            rcases htot' x hxs with ⟨b, hb, hfx⟩
            exact ⟨b, (mem_removeNat.mp hb).1, hfx⟩
        · intro a1 a2 h1 h2 heq
          cases h1 with
          | head =>
            cases h2 with
            | head => rfl
            | tail _ h2s =>
              rcases htot' a2 h2s with ⟨b, hb, hfa2⟩
              rw [hfa, hfa2] at heq
              cases heq
              exact absurd rfl (mem_removeNat.mp hb).2
          | tail _ h1s =>
            cases h2 with
            | head =>
              rcases htot' a1 h1s with ⟨b, hb, hfa1⟩
              rw [hfa, hfa1] at heq
              cases heq
              exact absurd rfl (mem_removeNat.mp hb).2
            | tail _ h2s =>
              exact hinj' a1 a2 h1s h2s heq
      · have hcov' : ∀ b, b ∈ B → ∃ a', a' ∈ as ∧ f a' = some b := by
          intro b hb
          rcases hcov b hb with ⟨a', ha', hfa'⟩
          cases ha' with
          | head =>
            rw [hfa] at hfa'
            cases hfa'
            exact absurd hb hy
          | tail _ h => exact ⟨a', h, hfa'⟩
        have hle := partial_surj_length_le f hB hcov'
        simp at hlen
        omega

/-- Construct a left-inverse map for an injective function on a finite list. -/
def invertOn (f : Nat → Option Nat) : List Nat → Nat → Nat
  | [], w => w
  | a :: as, w => if f a = some w then a else invertOn f as w

theorem invertOn_spec (f : Nat → Option Nat) (A : List Nat)
    (hinj : ∀ a1 a2, a1 ∈ A → a2 ∈ A → f a1 = f a2 → a1 = a2) :
    ∀ a w, a ∈ A → f a = some w → invertOn f A w = a := by
  induction A with
  | nil => intro a _ ha; cases ha
  | cons x xs ih =>
    intro a w ha hfa
    simp [invertOn]
    split
    · rename_i hfx
      have heq : f x = f a := by rw [hfx, hfa]
      exact hinj x a (by simp) ha heq
    · rename_i hfx
      cases ha with
      | head => exact absurd hfa hfx
      | tail _ hxs =>
        exact ih (fun a1 a2 h1 h2 => hinj a1 a2 (by simp [h1]) (by simp [h2])) a w hxs hfa

/-! ## Unification Framework and Well-Foundedness of Strict Instantiation -/

/-- A substitution `σ` unifies a finite list of equations `Γ` modulo `M`. -/
def Unifies {C : Type} (Γ : List (Term C × Term C)) (σ : Subst C) : Prop :=
  ∀ e, e ∈ Γ → MEquiv (subst σ e.1) (subst σ e.2)

/-- `τ` is at least as general as `σ` on `V` modulo `M` (`τ ≤_M σ` on `V`). -/
def InstOn {C : Type} (V : List Nat) (τ σ : Subst C) : Prop :=
  ∃ ρ : Subst C, ∀ x, x ∈ V → MEquiv (subst ρ (τ x)) (σ x)

/-- `τ` is strictly more general than `σ` on `V` modulo `M` (`τ <_M σ` on `V`). -/
def StrictMoreGen {C : Type} (V : List Nat) (τ σ : Subst C) : Prop :=
  InstOn V τ σ ∧ ¬ InstOn V σ τ

theorem InstOn.refl {C : Type} (V : List Nat) (σ : Subst C) : InstOn V σ σ :=
  ⟨Term.var, fun x _ => by rw [subst_id]; exact .refl _⟩

theorem InstOn.trans {C : Type} {V : List Nat} {τ σ η : Subst C}
    (h1 : InstOn V τ σ) (h2 : InstOn V σ η) : InstOn V τ η := by
  rcases h1 with ⟨ρ1, hρ1⟩
  rcases h2 with ⟨ρ2, hρ2⟩
  refine ⟨comp ρ2 ρ1, fun x hx => ?_⟩
  rw [← subst_comp]
  exact ((hρ1 x hx).subst ρ2).trans (hρ2 x hx)

/-- Total leaf-size of `σ` restricted to `V`. -/
def totalSize {C : Type} (V : List Nat) (σ : Subst C) : Nat :=
  match V with
  | [] => 0
  | x :: xs => size (σ x) + totalSize xs σ

/-- Raw list of variable occurrences of `σ` restricted to `V`. -/
def allVars {C : Type} (V : List Nat) (σ : Subst C) : List Nat :=
  match V with
  | [] => []
  | x :: xs => vars (σ x) ++ allVars xs σ

/-- Distinct variables occurring in `σ(V)`. -/
def distinctVars {C : Type} (V : List Nat) (σ : Subst C) : List Nat :=
  dedup (allVars V σ)

theorem mem_allVars_iff {C : Type} (V : List Nat) (σ : Subst C) (z : Nat) :
    z ∈ allVars V σ ↔ ∃ x, x ∈ V ∧ z ∈ vars (σ x) := by
  induction V with
  | nil => simp [allVars]
  | cons a xs ih => simp [allVars, ih]

theorem allVars_length_le_totalSize {C : Type} (V : List Nat) (σ : Subst C) :
    (allVars V σ).length ≤ totalSize V σ := by
  induction V with
  | nil => simp [allVars, totalSize]
  | cons a xs ih =>
    simp only [allVars, totalSize, List.length_append]
    have h1 := vars_length_le_size (σ a)
    omega

theorem distinctVars_length_le_totalSize {C : Type} (V : List Nat) (σ : Subst C) :
    (distinctVars V σ).length ≤ totalSize V σ :=
  Nat.le_trans (dedup_length_le _) (allVars_length_le_totalSize V σ)

theorem totalSize_le_of_instOn {C : Type} {V : List Nat} {τ σ : Subst C}
    (h : InstOn V τ σ) : totalSize V τ ≤ totalSize V σ := by
  rcases h with ⟨ρ, hρ⟩
  induction V with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp [totalSize]
    have ha : size (τ a) ≤ size (σ a) := by
      have h1 := size_le_subst ρ (τ a)
      have h2 := (hρ a (by simp)).size_eq
      omega
    have hxs := ih (fun x hx => hρ x (by simp [hx]))
    omega

/-- Extract a variable if a term is a variable. -/
def asVar {C : Type} : Term C → Option Nat
  | .var w => some w
  | _      => none

theorem size_one_cases {C : Type} {t : Term C} (h : size t = 1) :
    (∃ w, t = .var w) ∨ (∃ c, t = .const c) := by
  cases t with
  | var w => exact Or.inl ⟨w, rfl⟩
  | const c => exact Or.inr ⟨c, rfl⟩
  | add t1 t2 =>
    have h1 := size_pos t1
    have h2 := size_pos t2
    simp [size] at h
    omega

/-- Core descent lemma: if `τ ≤_M σ` on `V` and `totalSize V τ = totalSize V σ`,
    then either `|distinctVars V σ| < |distinctVars V τ|`, OR `σ ≤_M τ` on `V`. -/
theorem instOn_eq_size_dichotomy {C : Type} {V : List Nat} {τ σ : Subst C}
    (hinst : InstOn V τ σ) (hsz : totalSize V τ = totalSize V σ) :
    (distinctVars V σ).length < (distinctVars V τ).length ∨ InstOn V σ τ := by
  rcases hinst with ⟨ρ, hρ⟩
  -- First, for every x ∈ V, size (subst ρ (τ x)) = size (τ x)
  have hsz_each : ∀ x, x ∈ V → size (subst ρ (τ x)) = size (τ x) := by
    have hsum : ∀ L : List Nat,
        (∀ x, x ∈ L → MEquiv (subst ρ (τ x)) (σ x)) →
        totalSize L τ = totalSize L σ →
        ∀ x, x ∈ L → size (subst ρ (τ x)) = size (τ x) := by
      intro L hL hLsz
      induction L with
      | nil => intro x hx; cases hx
      | cons a xs ih =>
        simp [totalSize] at hLsz
        have ha_le : size (τ a) ≤ size (σ a) := by
          have := size_le_subst ρ (τ a)
          have := (hL a (by simp)).size_eq
          omega
        have hxs_le : totalSize xs τ ≤ totalSize xs σ :=
          totalSize_le_of_instOn ⟨ρ, fun x hx => hL x (by simp [hx])⟩
        have ha_eq : size (τ a) = size (σ a) := by omega
        have hxs_eq : totalSize xs τ = totalSize xs σ := by omega
        intro x hx
        cases hx with
        | head =>
          rw [(hL a (by simp)).size_eq, ha_eq]
        | tail _ hxs =>
          exact ih (fun y hy => hL y (by simp [hy])) hxs_eq x hxs
    exact hsum V hρ hsz
  -- Hence every variable z ∈ distinctVars V τ has size (ρ z) = 1
  have hvar_one : ∀ z, z ∈ distinctVars V τ → size (ρ z) = 1 := by
    intro z hz
    have hz' := mem_dedup.mp hz
    rcases (mem_allVars_iff V τ z).mp hz' with ⟨x, hxV, hzx⟩
    exact size_subst_eq_imp_var_size_one ρ (τ x) (hsz_each x hxV) z hzx
  -- Define partial map f z = asVar (ρ z)
  let f : Nat → Option Nat := fun z => asVar (ρ z)
  -- f covers distinctVars V σ from distinctVars V τ
  have hcov : ∀ w, w ∈ distinctVars V σ → ∃ z, z ∈ distinctVars V τ ∧ f z = some w := by
    intro w hw
    have hw' := mem_dedup.mp hw
    rcases (mem_allVars_iff V σ w).mp hw' with ⟨x, hxV, hwx⟩
    have hwx' : w ∈ vars (subst ρ (τ x)) := ((hρ x hxV).mem_vars_iff w).mpr hwx
    rcases (mem_vars_subst_iff ρ (τ x) w).mp hwx' with ⟨z, hzx, hwρz⟩
    have hz_in : z ∈ distinctVars V τ :=
      mem_dedup.mpr ((mem_allVars_iff V τ z).mpr ⟨x, hxV, hzx⟩)
    have hsz1 := hvar_one z hz_in
    rcases size_one_cases hsz1 with ⟨w', hw'⟩ | ⟨c, hc⟩
    · rw [hw'] at hwρz
      simp [vars] at hwρz
      subst hwρz
      exact ⟨z, hz_in, by simp [f, hw', asVar]⟩
    · rw [hc] at hwρz
      simp [vars] at hwρz
  have hle : (distinctVars V σ).length ≤ (distinctVars V τ).length :=
    partial_surj_length_le f (nodup_dedup _) hcov
  by_cases hlt : (distinctVars V σ).length < (distinctVars V τ).length
  · exact Or.inl hlt
  · right
    have heq : (distinctVars V σ).length = (distinctVars V τ).length := by omega
    have ⟨htot, hinj⟩ :=
      partial_surj_eq_imp_total_inj f (nodup_dedup _) (nodup_dedup _) hcov heq
    -- Build inverse substitution ρ⁻¹
    let ρinv : Subst C := fun w => Term.var (invertOn f (distinctVars V τ) w)
    refine ⟨ρinv, fun x hxV => ?_⟩
    have hleft : subst ρinv (subst ρ (τ x)) = τ x := by
      rw [subst_comp]
      have hcongr : subst (comp ρinv ρ) (τ x) = subst Term.var (τ x) := by
        apply subst_congr_on_vars
        intro z hzx
        have hz_in : z ∈ distinctVars V τ :=
          mem_dedup.mpr ((mem_allVars_iff V τ z).mpr ⟨x, hxV, hzx⟩)
        rcases htot z hz_in with ⟨w, _, hfz⟩
        have hρz : ρ z = Term.var w := by
          cases hrz : ρ z with
          | var w' =>
            simp [f, hrz, asVar] at hfz
            rw [hfz]
          | const _ => simp [f, hrz, asVar] at hfz
          | add _ _ => simp [f, hrz, asVar] at hfz
        simp [comp, hρz, subst, ρinv]
        exact invertOn_spec f (distinctVars V τ) hinj z w hz_in hfz
      rw [hcongr, subst_id]
    have hstep := ((hρ x hxV).symm).subst ρinv
    rw [hleft] at hstep
    exact hstep

/-- Lexicographic `Nat × Nat` measure for `StrictMoreGen V`. -/
def unifMeasure {C : Type} (V : List Nat) (σ : Subst C) : Nat × Nat :=
  (totalSize V σ, totalSize V σ - (distinctVars V σ).length)

theorem measure_lt_of_strictMoreGen {C : Type} {V : List Nat} {τ σ : Subst C}
    (h : StrictMoreGen V τ σ) :
    Prod.Lex (· < ·) (· < ·) (unifMeasure V τ) (unifMeasure V σ) := by
  have hle := totalSize_le_of_instOn h.1
  by_cases hlt : totalSize V τ < totalSize V σ
  · exact Prod.Lex.left _ _ hlt
  · have heq : totalSize V τ = totalSize V σ := by omega
    cases instOn_eq_size_dichotomy h.1 heq with
    | inl hdlt =>
      have hle_t := distinctVars_length_le_totalSize V τ
      have hle_s := distinctVars_length_le_totalSize V σ
      unfold unifMeasure
      rw [heq]
      apply Prod.Lex.right
      omega
    | inr hrev =>
      exact absurd hrev h.2

/-- The strict instantiation relation `StrictMoreGen V` is well-founded! -/
theorem wf_strictMoreGen {C : Type} (V : List Nat) :
    WellFounded (StrictMoreGen (C := C) V) := by
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : Nat × Nat → Nat × Nat → Prop) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  exact InvImage.wf (unifMeasure V) hwf |> Subrelation.wf (fun h => measure_lt_of_strictMoreGen h)

/-! ## Complete Sets and Minimal Complete Sets of M-Unifiers -/

/-- `S` is a complete set of `M`-unifiers for `U` on variables `V`. -/
def IsCompleteSet {C : Type} (V : List Nat) (U S : Subst C → Prop) : Prop :=
  (∀ τ, S τ → U τ) ∧ (∀ σ, U σ → ∃ τ, S τ ∧ InstOn V τ σ)

/-- `CSU` is a minimal complete set of `M`-unifiers for `U` on variables `V`. -/
def IsMinCompleteSet {C : Type} (V : List Nat) (U CSU : Subst C → Prop) : Prop :=
  IsCompleteSet V U CSU ∧
  (∀ τ1 τ2, CSU τ1 → CSU τ2 → InstOn V τ1 τ2 → τ1 = τ2)

/-- A substitution `τ` is minimal in `U` on `V`. -/
def IsMinimalIn {C : Type} (V : List Nat) (U : Subst C → Prop) (τ : Subst C) : Prop :=
  U τ ∧ ∀ σ, U σ → InstOn V σ τ → InstOn V τ σ

theorem exists_minimal_below {C : Type} (V : List Nat) (U : Subst C → Prop) :
    ∀ σ, U σ → ∃ τ, IsMinimalIn V U τ ∧ InstOn V τ σ := by
  intro σ
  induction σ using (wf_strictMoreGen V).induction with
  | h σ ih =>
    intro hU
    by_cases hmin : ∀ τ, U τ → InstOn V τ σ → InstOn V σ τ
    · exact ⟨σ, ⟨hU, hmin⟩, InstOn.refl V σ⟩
    · have hex : ∃ τ, U τ ∧ InstOn V τ σ ∧ ¬ InstOn V σ τ := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro τ hUτ hinst
        apply Classical.byContradiction
        intro hnot
        exact hno ⟨τ, hUτ, hinst, hnot⟩
      rcases hex with ⟨τ, hUτ, hinst, hnot⟩
      rcases ih τ ⟨hinst, hnot⟩ hUτ with ⟨τ', hmin', hinst'⟩
      exact ⟨τ', hmin', hinst'.trans hinst⟩

/-- Mutual instantiation equivalence on `V`. -/
def InstEquiv {C : Type} (V : List Nat) (τ1 τ2 : Subst C) : Prop :=
  InstOn V τ1 τ2 ∧ InstOn V τ2 τ1

/-- Equivalence relation on a subtype `{ τ // P τ }`: mutual instantiation on `V`. -/
def subtypeSetoid {C : Type} (V : List Nat) (P : Subst C → Prop) :
    Setoid { τ : Subst C // P τ } where
  r a b := InstEquiv V a.1 b.1
  iseqv := {
    refl := fun a => ⟨InstOn.refl V a.1, InstOn.refl V a.1⟩
    symm := fun h => ⟨h.2, h.1⟩
    trans := fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  }

/-- **Theorem 1a:** Every `M`-unification problem `Γ` (over any constant type `C`)
    has a minimal complete set of `M`-unifiers. Hence `M` is NOT nullary (type zero). -/
theorem midComm_exists_minCompleteSet {C : Type} (V : List Nat) (Γ : List (Term C × Term C)) :
    ∃ CSU : Subst C → Prop, IsMinCompleteSet V (Unifies Γ) CSU := by
  let P := IsMinimalIn V (Unifies Γ)
  let S := subtypeSetoid (C := C) V P
  let rep : Quotient S → { τ : Subst C // P τ } :=
    fun q => Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q, Quotient.mk S (rep q) = q :=
    fun q => Classical.choose_spec (Quotient.exists_rep q)
  let CSU : Subst C → Prop := fun τ =>
    ∃ hP : P τ, (rep (Quotient.mk S ⟨τ, hP⟩)).1 = τ
  refine ⟨CSU, ⟨?_, ?_⟩, ?_⟩
  · intro τ ⟨hP, _⟩
    exact hP.1
  · intro σ hσ
    rcases exists_minimal_below V (Unifies Γ) σ hσ with ⟨τ, hmin, hinst⟩
    let q := Quotient.mk S ⟨τ, hmin⟩
    let r := rep q
    have hqeq : Quotient.mk S r = q := hrep q
    have heqv : InstEquiv V r.1 τ := Quotient.exact hqeq
    refine ⟨r.1, ⟨r.2, ?_⟩, heqv.1.trans hinst⟩
    have hmk : Quotient.mk S ⟨r.1, r.2⟩ = q := hqeq
    rw [hmk]
  · intro τ1 τ2 ⟨hP1, heq1⟩ ⟨hP2, heq2⟩ hinst12
    have hinst21 : InstOn V τ2 τ1 := hP2.2 τ1 hP1.1 hinst12
    have hq : Quotient.mk S ⟨τ1, hP1⟩ = Quotient.mk S ⟨τ2, hP2⟩ :=
      Quotient.sound ⟨hinst12, hinst21⟩
    rw [← heq1, ← heq2, hq]

/-! ## Right-Comb Rigidity and Non-Leaf Subterm Property -/

/-- A right-comb term has no `+` on the left of any `+`. -/
def isRightComb {C : Type} : Term C → Prop
  | .var _                => True
  | .const _              => True
  | .add (.var _) r       => isRightComb r
  | .add (.const _) r     => isRightComb r
  | .add (.add _ _) _     => False

theorem MStep.not_rightComb {C : Type} {s t : Term C}
    (hs : isRightComb s) (hstep : MStep s t) : False := by
  induction hstep with
  | root x y u v =>
    exact hs
  | left t h1 ih =>
    cases h1 with
    | root x y u v => exact hs
    | left _ _ => exact hs
    | right _ _ => exact hs
  | right s h2 ih =>
    cases s with
    | var _ => exact ih hs
    | const _ => exact ih hs
    | add _ _ => exact hs

/-- Rigidity: any right-comb has a singleton `M`-equivalence class. -/
theorem MEquiv.eq_of_rightComb {C : Type} {s t : Term C}
    (hs : isRightComb s) (heq : MEquiv s t) : t = s := by
  cases heq with
  | refl _ => rfl
  | step hstep _ => exact False.elim (hstep.not_rightComb hs)

/-- Right-comb builder: `rcomb base k tail = var (base + 2*(k-1)) + (... + (var base + tail)...)`. -/
def rcomb {C : Type} (base : Nat) : Nat → Term C → Term C
  | 0, tail     => tail
  | k + 1, tail => .add (.var (base + 2 * k)) (rcomb base k tail)

theorem isRightComb_rcomb {C : Type} (base k : Nat) (tail : Term C)
    (ht : isRightComb tail) : isRightComb (rcomb (C := C) base k tail) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ih

theorem size_rcomb {C : Type} (base k : Nat) (tail : Term C) :
    size (rcomb (C := C) base k tail) = k + size tail := by
  induction k with
  | zero => simp [rcomb]
  | succ k ih =>
    simp [rcomb, size, ih]
    omega

theorem mem_vars_rcomb_iff {C : Type} (base k : Nat) (tail : Term C) (z : Nat) :
    z ∈ vars (rcomb (C := C) base k tail) ↔
    (∃ j, j < k ∧ z = base + 2 * j) ∨ z ∈ vars tail := by
  induction k with
  | zero =>
    simp [rcomb]
  | succ k ih =>
    simp [rcomb, vars, ih]
    constructor
    · intro h
      cases h with
      | inl hhead => exact Or.inl ⟨k, Nat.lt_succ_self k, hhead⟩
      | inr htail =>
        cases htail with
        | inl hex =>
          rcases hex with ⟨j, hj, hzj⟩
          exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hzj⟩
        | inr hv => exact Or.inr hv
    · intro h
      cases h with
      | inl hex =>
        rcases hex with ⟨j, hj, hzj⟩
        by_cases hjk : j = k
        · subst hjk; exact Or.inl hzj
        · exact Or.inr (Or.inl ⟨j, by omega, hzj⟩)
      | inr hv => exact Or.inr (Or.inr hv)

/-- Zip/unzip lemma: `A + B ≈_M C + D` implies `rcomb a k A + rcomb b k B ≈_M rcomb a k C + rcomb b k D`. -/
theorem MEquiv.rcomb_pair {C : Type} (a b k : Nat) {A B D E : Term C}
    (h : MEquiv (.add A B) (.add D E)) :
    MEquiv (.add (rcomb a k A) (rcomb b k B)) (.add (rcomb a k D) (rcomb b k E)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [rcomb]
    have h1 : MEquiv
        (.add (.add (.var (a + 2 * k)) (rcomb a k A)) (.add (.var (b + 2 * k)) (rcomb b k B)))
        (.add (.add (.var (a + 2 * k)) (.var (b + 2 * k))) (.add (rcomb a k A) (rcomb b k B))) :=
      .step (.root _ _ _ _) (.refl _)
    have h2 : MEquiv
        (.add (.add (.var (a + 2 * k)) (.var (b + 2 * k))) (.add (rcomb a k A) (rcomb b k B)))
        (.add (.add (.var (a + 2 * k)) (.var (b + 2 * k))) (.add (rcomb a k D) (rcomb b k E))) :=
      MEquiv.add_right _ ih
    have h3 : MEquiv
        (.add (.add (.var (a + 2 * k)) (.var (b + 2 * k))) (.add (rcomb a k D) (rcomb b k E)))
        (.add (.add (.var (a + 2 * k)) (rcomb a k D)) (.add (.var (b + 2 * k)) (rcomb b k E))) :=
      .step (.root _ _ _ _) (.refl _)
    exact h1.trans (h2.trans h3)

/-- Key structural lemma for `sigma_minimal`:
    If `subst ρ t = rcomb base k tail` and `size t < size (rcomb base k tail)`
    (where `tail = add (var p) (var q)`), then some variable `z ∈ vars t`
    is mapped to a non-leaf subtree of `rcomb base k tail`, which contains BOTH `p` and `q`. -/
theorem rcomb_smaller_subst_captures_tail {C : Type} (base k p q : Nat)
    (ρ : Subst C) (t : Term C)
    (heq : subst ρ t = rcomb (C := C) base k (.add (.var p) (.var q)))
    (hlt : size t < size (rcomb (C := C) base k (.add (.var p) (.var q)))) :
    ∃ z, z ∈ vars t ∧ p ∈ vars (ρ z) ∧ q ∈ vars (ρ z) := by
  induction k generalizing t with
  | zero =>
    simp [rcomb, size] at heq hlt
    cases t with
    | var z =>
      simp [subst] at heq
      refine ⟨z, by simp [vars], ?_, ?_⟩
      · rw [heq]; simp [vars]
      · rw [heq]; simp [vars]
    | const c =>
      simp [subst] at heq
    | add t1 t2 =>
      have h1 := size_pos t1
      have h2 := size_pos t2
      simp [size] at hlt
      omega
  | succ k ih =>
    cases t with
    | var z =>
      simp [subst] at heq
      refine ⟨z, by simp [vars], ?_, ?_⟩
      · rw [heq]
        exact (mem_vars_rcomb_iff base (k + 1) _ p).mpr (Or.inr (by simp [vars]))
      · rw [heq]
        exact (mem_vars_rcomb_iff base (k + 1) _ q).mpr (Or.inr (by simp [vars]))
    | const c =>
      simp [subst, rcomb] at heq
    | add t1 t2 =>
      simp [subst, rcomb] at heq
      rcases heq with ⟨heq1, heq2⟩
      have hsz1 : size t1 = 1 := by
        have hle := size_le_subst ρ t1
        have hpos := size_pos t1
        rw [heq1] at hle
        simp [size] at hle
        omega
      have hlt2 : size t2 < size (rcomb (C := C) base k (.add (.var p) (.var q))) := by
        simp [size, rcomb] at hlt
        omega
      rcases ih t2 heq2 hlt2 with ⟨z, hz, hp, hq⟩
      exact ⟨z, by simp [vars, hz], hp, hq⟩

/-! ## Infinite Family of Minimal M-Unifiers of `x + y =?_M u + v` -/

/-- The elementary equation `x₀ + x₁ =?_M x₂ + x₃`. -/
def baseEq {C : Type} : List (Term C × Term C) :=
  [(.add (.var 0) (.var 1), .add (.var 2) (.var 3))]

/-- The variable list `[0, 1, 2, 3]` of `baseEq`. -/
def baseVars : List Nat := [0, 1, 2, 3]

/-- The infinite family `σ_k` (`k : Nat`) of minimal `M`-unifiers of `x₀ + x₁ =?_M x₂ + x₃`:
    using `p = 0, q = 1, r = 2, s = 3`, `a_j = 4 + 2*j`, `b_j = 5 + 2*j`. -/
def sigma {C : Type} (k : Nat) : Subst C
  | 0 => rcomb 4 k (.add (.var 0) (.var 1))
  | 1 => rcomb 5 k (.add (.var 2) (.var 3))
  | 2 => rcomb 4 k (.add (.var 0) (.var 2))
  | 3 => rcomb 5 k (.add (.var 1) (.var 3))
  | n => .var n

theorem sigma_unifies {C : Type} (k : Nat) :
    Unifies (baseEq (C := C)) (sigma k) := by
  intro e he
  simp [baseEq] at he
  subst he
  simp [subst, sigma]
  exact MEquiv.rcomb_pair 4 5 k (.step (.root _ _ _ _) (.refl _))

theorem totalSize_sigma {C : Type} (k : Nat) :
    totalSize baseVars (sigma (C := C) k) = 4 * (k + 2) := by
  simp [baseVars, totalSize, sigma, size_rcomb, size]
  omega

/-- Auxiliary: `1 ∉ vars (sigma k 2)`. -/
theorem not_mem_vars_sigma2_one {C : Type} (k : Nat) :
    1 ∉ vars (sigma (C := C) k 2) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `0 ∉ vars (sigma k 3)`. -/
theorem not_mem_vars_sigma3_zero {C : Type} (k : Nat) :
    0 ∉ vars (sigma (C := C) k 3) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `2 ∉ vars (sigma k 3)`. -/
theorem not_mem_vars_sigma3_two {C : Type} (k : Nat) :
    2 ∉ vars (sigma (C := C) k 3) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `3 ∉ vars (sigma k 2)`. -/
theorem not_mem_vars_sigma2_three {C : Type} (k : Nat) :
    3 ∉ vars (sigma (C := C) k 2) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `0 ∉ vars (sigma k 1)`. -/
theorem not_mem_vars_sigma1_zero {C : Type} (k : Nat) :
    0 ∉ vars (sigma (C := C) k 1) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `2 ∉ vars (sigma k 0)`. -/
theorem not_mem_vars_sigma0_two {C : Type} (k : Nat) :
    2 ∉ vars (sigma (C := C) k 0) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `1 ∉ vars (sigma k 1)`. -/
theorem not_mem_vars_sigma1_one {C : Type} (k : Nat) :
    1 ∉ vars (sigma (C := C) k 1) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- Auxiliary: `3 ∉ vars (sigma k 0)`. -/
theorem not_mem_vars_sigma0_three {C : Type} (k : Nat) :
    3 ∉ vars (sigma (C := C) k 0) := by
  simp [sigma, mem_vars_rcomb_iff, vars]
  intro j _ h
  omega

/-- The `2*k + 4` variables `0, 1, 2, 3, 4, 5, ..., 2*k + 3` all occur in `distinctVars baseVars (sigma k)`. -/
def rangeNat : Nat → List Nat
  | 0     => []
  | n + 1 => n :: rangeNat n

theorem length_rangeNat (n : Nat) : (rangeNat n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rangeNat, ih]

theorem mem_rangeNat_iff {x n : Nat} : x ∈ rangeNat n ↔ x < n := by
  induction n with
  | zero => simp [rangeNat]
  | succ n ih =>
    simp [rangeNat, ih]
    omega

theorem nodup_rangeNat (n : Nat) : (rangeNat n).Nodup := by
  induction n with
  | zero => simp [rangeNat]
  | succ n ih =>
    exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl n (mem_rangeNat_iff.mp h), ih⟩

theorem distinctVars_sigma_ge {C : Type} (k : Nat) :
    2 * k + 4 ≤ (distinctVars baseVars (sigma (C := C) k)).length := by
  have hsub : ∀ x, x ∈ rangeNat (2 * k + 4) → x ∈ distinctVars baseVars (sigma (C := C) k) := by
    intro x hx
    have hlt := mem_rangeNat_iff.mp hx
    apply mem_dedup.mpr
    apply (mem_allVars_iff baseVars (sigma k) x).mpr
    by_cases h0 : x = 0
    · subst h0; exact ⟨0, by simp [baseVars], (mem_vars_rcomb_iff 4 k _ 0).mpr (Or.inr (by simp [vars]))⟩
    by_cases h1 : x = 1
    · subst h1; exact ⟨0, by simp [baseVars], (mem_vars_rcomb_iff 4 k _ 1).mpr (Or.inr (by simp [vars]))⟩
    by_cases h2 : x = 2
    · subst h2; exact ⟨1, by simp [baseVars], (mem_vars_rcomb_iff 5 k _ 2).mpr (Or.inr (by simp [vars]))⟩
    by_cases h3 : x = 3
    · subst h3; exact ⟨1, by simp [baseVars], (mem_vars_rcomb_iff 5 k _ 3).mpr (Or.inr (by simp [vars]))⟩
    -- Now 4 ≤ x < 2*k + 4
    by_cases heven : (x - 4) % 2 = 0
    · refine ⟨0, by simp [baseVars], (mem_vars_rcomb_iff 4 k _ x).mpr (Or.inl ⟨(x - 4) / 2, ?_, ?_⟩)⟩
      · omega
      · omega
    · refine ⟨1, by simp [baseVars], (mem_vars_rcomb_iff 5 k _ x).mpr (Or.inl ⟨(x - 5) / 2, ?_, ?_⟩)⟩
      · omega
      · omega
  have hle := length_le_of_nodup_subset (nodup_rangeNat (2 * k + 4)) hsub
  rw [length_rangeNat] at hle
  exact hle

/-- Every `σ_k` is a MINIMAL `M`-unifier of `baseEq` on `baseVars`! -/
theorem sigma_minimal {C : Type} (k : Nat) :
    IsMinimalIn baseVars (Unifies (baseEq (C := C))) (sigma k) := by
  refine ⟨sigma_unifies k, ?_⟩
  intro τ hτ hinst
  rcases hinst with ⟨ρ, hρ⟩
  -- By rigidity of right-combs, subst ρ (τ i) = sigma k i for i = 0, 1, 2, 3!
  have heq0 : subst ρ (τ 0) = sigma k 0 :=
    (MEquiv.eq_of_rightComb (isRightComb_rcomb 4 k _ trivial) (hρ 0 (by simp [baseVars])).symm)
  have heq1 : subst ρ (τ 1) = sigma k 1 :=
    (MEquiv.eq_of_rightComb (isRightComb_rcomb 5 k _ trivial) (hρ 1 (by simp [baseVars])).symm)
  have heq2 : subst ρ (τ 2) = sigma k 2 :=
    (MEquiv.eq_of_rightComb (isRightComb_rcomb 4 k _ trivial) (hρ 2 (by simp [baseVars])).symm)
  have heq3 : subst ρ (τ 3) = sigma k 3 :=
    (MEquiv.eq_of_rightComb (isRightComb_rcomb 5 k _ trivial) (hρ 3 (by simp [baseVars])).symm)
  -- τ unifies baseEq, so MEquiv (τ 0 + τ 1) (τ 2 + τ 3)
  have hτeq : MEquiv (.add (τ 0) (τ 1)) (.add (τ 2) (τ 3)) :=
    hτ (.add (.var 0) (.var 1), .add (.var 2) (.var 3)) (by simp [baseEq])
  -- Prove size (τ i) = size (sigma k i) for i = 0, 1, 2, 3!
  have hsz0 : size (τ 0) = size (sigma (C := C) k 0) := by
    have hle : size (τ 0) ≤ size (sigma (C := C) k 0) := by rw [← heq0]; exact size_le_subst ρ (τ 0)
    by_cases hlt : size (τ 0) < size (sigma (C := C) k 0)
    · rcases rcomb_smaller_subst_captures_tail 4 k 0 1 ρ (τ 0) heq0 hlt with ⟨z, hz0, h0, h1⟩
      have hz23 : z ∈ vars (.add (τ 2) (τ 3)) :=
        (hτeq.mem_vars_iff z).mp (by simp [vars, hz0])
      simp [vars] at hz23
      cases hz23 with
      | inl hz2 =>
        have h1in : 1 ∈ vars (sigma (C := C) k 2) := by
          rw [← heq2]; exact (mem_vars_subst_iff ρ (τ 2) 1).mpr ⟨z, hz2, h1⟩
        exact False.elim (not_mem_vars_sigma2_one k h1in)
      | inr hz3 =>
        have h0in : 0 ∈ vars (sigma (C := C) k 3) := by
          rw [← heq3]; exact (mem_vars_subst_iff ρ (τ 3) 0).mpr ⟨z, hz3, h0⟩
        exact False.elim (not_mem_vars_sigma3_zero k h0in)
    · omega
  have hsz1 : size (τ 1) = size (sigma (C := C) k 1) := by
    have hle : size (τ 1) ≤ size (sigma (C := C) k 1) := by rw [← heq1]; exact size_le_subst ρ (τ 1)
    by_cases hlt : size (τ 1) < size (sigma (C := C) k 1)
    · rcases rcomb_smaller_subst_captures_tail 5 k 2 3 ρ (τ 1) heq1 hlt with ⟨z, hz1, h2, h3⟩
      have hz23 : z ∈ vars (.add (τ 2) (τ 3)) :=
        (hτeq.mem_vars_iff z).mp (by simp [vars, hz1])
      simp [vars] at hz23
      cases hz23 with
      | inl hz2 =>
        have h3in : 3 ∈ vars (sigma (C := C) k 2) := by
          rw [← heq2]; exact (mem_vars_subst_iff ρ (τ 2) 3).mpr ⟨z, hz2, h3⟩
        exact False.elim (not_mem_vars_sigma2_three k h3in)
      | inr hz3 =>
        have h2in : 2 ∈ vars (sigma (C := C) k 3) := by
          rw [← heq3]; exact (mem_vars_subst_iff ρ (τ 3) 2).mpr ⟨z, hz3, h2⟩
        exact False.elim (not_mem_vars_sigma3_two k h2in)
    · omega
  have hsz2 : size (τ 2) = size (sigma (C := C) k 2) := by
    have hle : size (τ 2) ≤ size (sigma (C := C) k 2) := by rw [← heq2]; exact size_le_subst ρ (τ 2)
    by_cases hlt : size (τ 2) < size (sigma (C := C) k 2)
    · rcases rcomb_smaller_subst_captures_tail 4 k 0 2 ρ (τ 2) heq2 hlt with ⟨z, hz2, h0, h2⟩
      have hz01 : z ∈ vars (.add (τ 0) (τ 1)) :=
        (hτeq.mem_vars_iff z).mpr (by simp [vars, hz2])
      simp [vars] at hz01
      cases hz01 with
      | inl hz0 =>
        have h2in : 2 ∈ vars (sigma (C := C) k 0) := by
          rw [← heq0]; exact (mem_vars_subst_iff ρ (τ 0) 2).mpr ⟨z, hz0, h2⟩
        exact False.elim (not_mem_vars_sigma0_two k h2in)
      | inr hz1 =>
        have h0in : 0 ∈ vars (sigma (C := C) k 1) := by
          rw [← heq1]; exact (mem_vars_subst_iff ρ (τ 1) 0).mpr ⟨z, hz1, h0⟩
        exact False.elim (not_mem_vars_sigma1_zero k h0in)
    · omega
  have hsz3 : size (τ 3) = size (sigma (C := C) k 3) := by
    have hle : size (τ 3) ≤ size (sigma (C := C) k 3) := by rw [← heq3]; exact size_le_subst ρ (τ 3)
    by_cases hlt : size (τ 3) < size (sigma (C := C) k 3)
    · rcases rcomb_smaller_subst_captures_tail 5 k 1 3 ρ (τ 3) heq3 hlt with ⟨z, hz3, h1, h3⟩
      have hz01 : z ∈ vars (.add (τ 0) (τ 1)) :=
        (hτeq.mem_vars_iff z).mpr (by simp [vars, hz3])
      simp [vars] at hz01
      cases hz01 with
      | inl hz0 =>
        have h3in : 3 ∈ vars (sigma (C := C) k 0) := by
          rw [← heq0]; exact (mem_vars_subst_iff ρ (τ 0) 3).mpr ⟨z, hz0, h3⟩
        exact False.elim (not_mem_vars_sigma0_three k h3in)
      | inr hz1 =>
        have h1in : 1 ∈ vars (sigma (C := C) k 1) := by
          rw [← heq1]; exact (mem_vars_subst_iff ρ (τ 1) 1).mpr ⟨z, hz1, h1⟩
        exact False.elim (not_mem_vars_sigma1_one k h1in)
    · omega
  -- Hence totalSize baseVars τ = totalSize baseVars (sigma k)
  have htot : totalSize baseVars τ = totalSize baseVars (sigma (C := C) k) := by
    simp [baseVars, totalSize, hsz0, hsz1, hsz2, hsz3]
  -- Also distinctVars baseVars τ ⊆ vars (τ 0 + τ 1), so length ≤ 2*k + 4
  have hdle : (distinctVars baseVars τ).length ≤ 2 * k + 4 := by
    have hsub : ∀ z, z ∈ distinctVars baseVars τ → z ∈ vars (.add (τ 0) (τ 1)) := by
      intro z hz
      have hz' := mem_dedup.mp hz
      rcases (mem_allVars_iff baseVars τ z).mp hz' with ⟨x, hx, hzx⟩
      simp [baseVars] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [vars, hzx]
      · simp [vars, hzx]
      · exact (hτeq.mem_vars_iff z).mpr (by simp [vars, hzx])
      · exact (hτeq.mem_vars_iff z).mpr (by simp [vars, hzx])
    have h1 : (distinctVars baseVars τ).length ≤ (vars (.add (τ 0) (τ 1))).length :=
      length_le_of_nodup_subset (nodup_dedup _) hsub
    have h2 := vars_length_le_size (.add (τ 0) (τ 1))
    simp [size, hsz0, hsz1, sigma, size_rcomb] at h2
    omega
  have hdge := distinctVars_sigma_ge (C := C) k
  -- Apply our dichotomy lemma!
  cases instOn_eq_size_dichotomy ⟨ρ, hρ⟩ htot with
  | inl hdlt => omega
  | inr hrev => exact hrev

/-- Maximum `totalSize` over a finite list of substitutions. -/
def maxTotalSize {C : Type} (V : List Nat) : List (Subst C) → Nat
  | [] => 0
  | τ :: rest => max (totalSize V τ) (maxTotalSize V rest)

theorem totalSize_le_maxTotalSize {C : Type} (V : List Nat) (L : List (Subst C))
    (τ : Subst C) (hτ : τ ∈ L) : totalSize V τ ≤ maxTotalSize V L := by
  induction L with
  | nil => cases hτ
  | cons a rest ih =>
    cases hτ with
    | head => exact Nat.le_max_left _ _
    | tail _ hr => exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

/-- **Theorem 1b:** The elementary equation `x₀ + x₁ =?_M x₂ + x₃` has NO finite
    complete set of `M`-unifiers (for any constant type `C`). -/
theorem midComm_no_finite_completeSet {C : Type} (L : List (Subst C)) :
    ¬ IsCompleteSet baseVars (Unifies (baseEq (C := C))) (fun τ => τ ∈ L) := by
  intro ⟨hSound, hComp⟩
  have hmem : ∀ k : Nat, ∃ τ, τ ∈ L ∧ totalSize baseVars τ = 4 * (k + 2) := by
    intro k
    rcases hComp (sigma k) (sigma_unifies k) with ⟨τ, hτL, hinst⟩
    have hrev : InstOn baseVars (sigma k) τ :=
      (sigma_minimal k).2 τ (hSound τ hτL) hinst
    have hle1 := totalSize_le_of_instOn hinst
    have hle2 := totalSize_le_of_instOn hrev
    refine ⟨τ, hτL, ?_⟩
    rw [← totalSize_sigma (C := C) k]
    omega
  rcases hmem (maxTotalSize baseVars L + 1) with ⟨τ, hτL, heq⟩
  have hle := totalSize_le_maxTotalSize baseVars L τ hτL
  omega

/-- **Main Theorem 1 (RTA Open Problem #69 — Unification Type of Mid-Commutativity):**
    Over any type `C` of constants (including `C = Empty` for elementary unification and
    arbitrary `C` for unification with constants), mid-commutativity `M` has
    **unification type infinitary (`ω`)**:
    1. Every finite `M`-unification problem has a minimal complete set of `M`-unifiers
       (not nullary / type zero).
    2. The elementary problem `x₀ + x₁ =?_M x₂ + x₃` has no finite complete set of
       `M`-unifiers (neither unitary nor finitary). -/
theorem midComm_unification_type_infinitary (C : Type) :
    (∀ (V : List Nat) (Γ : List (Term C × Term C)),
      ∃ CSU : Subst C → Prop, IsMinCompleteSet V (Unifies Γ) CSU) ∧
    (∀ L : List (Subst C),
      ¬ IsCompleteSet baseVars (Unifies (baseEq (C := C))) (fun τ => τ ∈ L)) :=
  ⟨fun V Γ => midComm_exists_minCompleteSet V Γ, fun L => midComm_no_finite_completeSet L⟩

/-! ## Syntactic Type Lower Bound: Mid-Commutativity is Not 1-Syntactic -/

/-- A finite presentation `E'` is sound for mid-commutativity `M`. -/
def SoundPresentation {C : Type} (E' : List (Term C × Term C)) : Prop :=
  ∀ e, e ∈ E' → MEquiv e.1 e.2

/-- A single root step using an axiom of `E'` in either orientation. -/
def RootStep {C : Type} (E' : List (Term C × Term C)) (u v : Term C) : Prop :=
  ∃ e, e ∈ E' ∧ ∃ ρ : Subst C,
    (u = subst ρ e.1 ∧ v = subst ρ e.2) ∨ (u = subst ρ e.2 ∧ v = subst ρ e.1)

/-- Arbitrary non-root equivalence modulo `M` (every non-root `E'`-proof in a sound
    presentation `E'` preserves the root constructor and rewrites each child modulo `M`). -/
def NonRootMEquiv {C : Type} : Term C → Term C → Prop
  | .var x, .var y         => x = y
  | .const c, .const d     => c = d
  | .add s1 s2, .add t1 t2 => MEquiv s1 t1 ∧ MEquiv s2 t2
  | _, _                   => False

/-- Provable with at most 1 root step of `E'` (and arbitrary non-root `M`-steps). -/
def AtMostOneRootStep {C : Type} (E' : List (Term C × Term C)) (s t : Term C) : Prop :=
  NonRootMEquiv s t ∨
  ∃ u v, NonRootMEquiv s u ∧ RootStep E' u v ∧ NonRootMEquiv v t

/-- Maximum height of any left- or right-hand side in `E'`. -/
def maxHeight {C : Type} : List (Term C × Term C) → Nat
  | [] => 0
  | (l, r) :: rest => max (max (height l) (height r)) (maxHeight rest)

theorem height_le_maxHeight {C : Type} {E' : List (Term C × Term C)} {e : Term C × Term C}
    (he : e ∈ E') : height e.1 ≤ maxHeight E' ∧ height e.2 ≤ maxHeight E' := by
  induction E' with
  | nil => cases he
  | cons p rest ih =>
    cases he with
    | head =>
      simp only [maxHeight]
      omega
    | tail _ hr =>
      have ⟨h1, h2⟩ := ih hr
      simp only [maxHeight]
      omega

/-- Walking down a right-comb: if `subst ρ l = rcomb base k tail` (with `tail = add (var p) (var q)`)
    and `height l ≤ k`, then some variable `z ∈ vars l` captures both `p` and `q`. -/
theorem rcomb_height_captures_tail {C : Type} (base k p q : Nat)
    (ρ : Subst C) (l : Term C)
    (heq : subst ρ l = rcomb base k (.add (.var p) (.var q)))
    (hht : height l ≤ k) :
    ∃ z, z ∈ vars l ∧ p ∈ vars (ρ z) ∧ q ∈ vars (ρ z) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | var z =>
      simp [subst, rcomb] at heq
      refine ⟨z, by simp [vars], ?_, ?_⟩
      · rw [heq]; simp [vars]
      · rw [heq]; simp [vars]
    | const c =>
      simp [subst, rcomb] at heq
    | add l1 l2 =>
      simp [height] at hht
  | succ k ih =>
    cases l with
    | var z =>
      simp [subst] at heq
      refine ⟨z, by simp [vars], ?_, ?_⟩
      · rw [heq]
        exact (mem_vars_rcomb_iff base (k + 1) _ p).mpr (Or.inr (by simp [vars]))
      · rw [heq]
        exact (mem_vars_rcomb_iff base (k + 1) _ q).mpr (Or.inr (by simp [vars]))
    | const c =>
      simp [subst, rcomb] at heq
    | add l1 l2 =>
      simp [subst, rcomb] at heq
      simp [height] at hht
      have hht2 : height l2 ≤ k := by omega
      rcases ih l2 heq.2 hht2 with ⟨z, hz, hp, hq⟩
      exact ⟨z, by simp [vars, hz], hp, hq⟩

/-- **Main Theorem 2 (RTA Open Problem #69 — Mid-Commutativity is Not 1-Syntactic):**
    For EVERY finite sound presentation `E'` of mid-commutativity `M` (over any constant type `C`),
    there exist terms `s, t` with `MEquiv s t` that cannot be proved equal using at most
    one root step of `E'` (even allowing arbitrary non-root `M`-steps).
    Hence the syntactic type of `M` is strictly greater than `1`. -/
theorem midComm_not_one_syntactic {C : Type} (E' : List (Term C × Term C))
    (hSound : SoundPresentation E') :
    ∃ s t : Term C, MEquiv s t ∧ ¬ AtMostOneRootStep E' s t := by
  let k := maxHeight E' + 1
  let s : Term C := .add (sigma k 0) (sigma k 1)
  let t : Term C := .add (sigma k 2) (sigma k 3)
  refine ⟨s, t, MEquiv.rcomb_pair 4 5 k (.step (.root _ _ _ _) (.refl _)), ?_⟩
  intro h1
  -- Rigidity of left and right children of s and t
  have hRig_s0 : isRightComb (sigma (C := C) k 0) := isRightComb_rcomb 4 k _ trivial
  have hRig_s1 : isRightComb (sigma (C := C) k 1) := isRightComb_rcomb 5 k _ trivial
  have hRig_t0 : isRightComb (sigma (C := C) k 2) := isRightComb_rcomb 4 k _ trivial
  have hRig_t1 : isRightComb (sigma (C := C) k 3) := isRightComb_rcomb 5 k _ trivial
  have hne : s ≠ t := by
    intro heq
    have h02 : sigma (C := C) k 0 = sigma k 2 :=
      congrArg (fun x => match x with | .add a _ => a | z => z) heq
    have h1in : 1 ∈ vars (sigma (C := C) k 2) := by
      rw [← h02]
      exact (mem_vars_rcomb_iff 4 k _ 1).mpr (Or.inr (by simp [vars]))
    exact not_mem_vars_sigma2_one k h1in
  cases h1 with
  | inl hnr =>
    simp [s, t, NonRootMEquiv] at hnr
    have heq0 := MEquiv.eq_of_rightComb hRig_s0 hnr.1
    have heq1 := MEquiv.eq_of_rightComb hRig_s1 hnr.2
    exact hne (by simp [s, t, heq0, heq1])
  | inr hroot =>
    rcases hroot with ⟨u, v, hsu, hstep, hvt⟩
    -- Non-root steps from s leave s unchanged; non-root steps to t start at t
    have hu : u = s := by
      cases u with
      | var _ => simp [s, NonRootMEquiv] at hsu
      | const _ => simp [s, NonRootMEquiv] at hsu
      | add u1 u2 =>
        simp [s, NonRootMEquiv] at hsu
        rw [MEquiv.eq_of_rightComb hRig_s0 hsu.1, MEquiv.eq_of_rightComb hRig_s1 hsu.2]
    have hv : v = t := by
      cases v with
      | var _ => simp [t, NonRootMEquiv] at hvt
      | const _ => simp [t, NonRootMEquiv] at hvt
      | add v1 v2 =>
        simp [t, NonRootMEquiv] at hvt
        rw [MEquiv.eq_of_rightComb hRig_t0 hvt.1.symm, MEquiv.eq_of_rightComb hRig_t1 hvt.2.symm]
    subst hu; subst hv
    -- Now RootStep E' s t holds: s = subst ρ l and t = subst ρ r with MEquiv l r and height l ≤ maxHeight E'
    rcases hstep with ⟨e, heE', ρ, hdir⟩
    have hex : ∃ l r : Term C, MEquiv l r ∧ height l ≤ maxHeight E' ∧
        s = subst ρ l ∧ t = subst ρ r := by
      have ⟨hhl, hhr⟩ := height_le_maxHeight heE'
      cases hdir with
      | inl h => exact ⟨e.1, e.2, hSound e heE', hhl, h.1, h.2⟩
      | inr h => exact ⟨e.2, e.1, (hSound e heE').symm, hhr, h.1, h.2⟩
    rcases hex with ⟨l, r, hlr, hhtl, hsl, htr⟩
    -- Case split on l
    cases l with
    | var z =>
      have hr_var := MEquiv.var_eq hlr
      subst hr_var
      exact hne (hsl.trans htr.symm)
    | const c =>
      simp [s, subst] at hsl
    | add l1 l2 =>
      simp [s, subst] at hsl
      simp [height] at hhtl
      have hht1 : height l1 ≤ k := by omega
      rcases rcomb_height_captures_tail 4 k 0 1 ρ l1 hsl.1.symm hht1 with ⟨z, hz1, h0, h1⟩
      have hzr : z ∈ vars r := (hlr.mem_vars_iff z).mp (by simp [vars, hz1])
      cases r with
      | var w =>
        have hl_var := MEquiv.var_eq hlr.symm
        cases hl_var
      | const c =>
        simp [t, subst] at htr
      | add r1 r2 =>
        simp [t, subst] at htr
        simp [vars] at hzr
        cases hzr with
        | inl hzr1 =>
          have h1in : 1 ∈ vars (sigma (C := C) k 2) := by
            rw [htr.1]; exact (mem_vars_subst_iff ρ r1 1).mpr ⟨z, hzr1, h1⟩
          exact not_mem_vars_sigma2_one k h1in
        | inr hzr2 =>
          have h0in : 0 ∈ vars (sigma (C := C) k 3) := by
            rw [htr.2]; exact (mem_vars_subst_iff ρ r2 0).mpr ⟨z, hzr2, h0⟩
          exact not_mem_vars_sigma3_zero k h0in

end MidComm

#print axioms MidComm.midComm_exists_minCompleteSet
#print axioms MidComm.midComm_no_finite_completeSet
#print axioms MidComm.midComm_unification_type_infinitary
#print axioms MidComm.midComm_not_one_syntactic

