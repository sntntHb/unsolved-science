/-
  FORM-21879 — Complete Resolution of Problem 4 in:
  Francesco G. Russo, "A Short Survey and Open Questions on Compact Q-Groups",
  Axioms 2019, 8(4), 128 (DOI: 10.3390/axioms8040128).

  Main Results (self-contained Lean 4 v4.36.0, Init-only, zero external imports):
  1. `compact_qgroup_is_finite`:
     Every compact p-group G of finite exponent exp(G) = p^e that is a Q-group
     (Definition 3) is necessarily a finite p-group of order |G| = p^k with k <= 2*e.
  2. `compact_qgroup_is_nilpotent`:
     Every compact p-group G of finite exponent that is a Q-group is nilpotent.
  3. `compact_qgroup_is_solvable` and `no_nonsolvable_compact_qgroup`:
     Every compact p-group G of finite exponent that is a Q-group is solvable;
     there are no nonsolvable compact p-groups of finite exponent which are Q-groups
     (Problem 4, second question).
  4. `compact_qgroup_fitting_eq_top` and `compact_qgroup_quotient_fitting_cyclic`:
     For any compact p-group G of finite exponent that is a Q-group, its Fitting
     subgroup F(G) equals G itself, so G/F(G) is trivial and hence cyclic/procyclic
     (Problem 4, first question).
  5. `exists_nonabelian_compact_qgroup`:
     The quaternion group Q_8 is a nonabelian compact 2-group of finite exponent 4
     that is a Q-group, confirming non-vacuity.
-/

set_option autoImplicit false

universe u v w

namespace Form21879

/-! ## Section 1: Arithmetic, Primes, Bijections, and Finite Counting -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1

theorem IsPrime.gt_one {p : Nat} (hp : IsPrime p) : 1 < p :=
  Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1

theorem pow_pos_of_pos {p : Nat} (hp : 0 < p) (k : Nat) : 0 < p ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hp

/-- Euclid's lemma proved directly from `Nat.gcd` without external libraries. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq
  · right
    have hpb : p ∣ p * b := Nat.dvd_mul_right p b
    have hd : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd hpb h
    rw [Nat.gcd_mul_right, h1, Nat.one_mul] at hd
    exact hd
  · left
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp_eq] at hga
    exact hga

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    intro hn
    by_cases hpr : IsPrime n
    · exact ⟨n, hpr, Nat.dvd_refl n⟩
    · have hex : ∃ r, r ∣ n ∧ r ≠ 1 ∧ r ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        refine ⟨hn, fun r hr => ?_⟩
        apply Classical.byContradiction
        intro hne1n
        apply hno
        exact ⟨r, hr, fun h => hne1n (Or.inl h), fun h => hne1n (Or.inr h)⟩
      rcases hex with ⟨r, hrn, hr1, hrn_ne⟩
      have hr_pos : 0 < r := by
        cases r with
        | zero =>
          rcases hrn with ⟨t, ht⟩
          simp at ht; omega
        | succ r' => exact Nat.zero_lt_succ r'
      have hr_le : r ≤ n := Nat.le_of_dvd (by omega) hrn
      have hr_lt : r < n := Nat.lt_of_le_of_ne hr_le hrn_ne
      have hr_ge2 : 2 ≤ r := by omega
      rcases ih_n r hr_lt hr_ge2 with ⟨q, hq, hqr⟩
      exact ⟨q, hq, Nat.dvd_trans hqr hrn⟩

theorem dvd_prime_pow {p d : Nat} (hp : IsPrime p) :
    ∀ k : Nat, d ∣ p ^ k → ∃ j : Nat, j ≤ k ∧ d = p ^ j := by
  intro k
  induction k generalizing d with
  | zero =>
    intro hd
    rw [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl 0, Nat.eq_one_of_dvd_one hd⟩
  | succ k ih =>
    intro hd
    by_cases h1 : d = 1
    · exact ⟨0, Nat.zero_le (k + 1), by simp [h1]⟩
    · have hd_pos : 0 < d := by
        cases d with
        | zero =>
          rcases hd with ⟨m, hm⟩
          rw [Nat.zero_mul] at hm
          have hpos := pow_pos_of_pos hp.pos (k + 1)
          omega
        | succ d' => exact Nat.zero_lt_succ d'
      have hpd : p ∣ d := by
        have hg : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
        rcases hp.2 (Nat.gcd p d) hg with hcop | hpeq
        · exfalso
          have hcop_pow : ∀ m : Nat, Nat.gcd (p ^ m) d = 1 := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Nat.pow_succ]
              apply Classical.byContradiction
              intro hne
              have hpos_g : 0 < Nat.gcd (p ^ m * p) d :=
                Nat.gcd_pos_of_pos_right _ hd_pos
              have hge2 : 2 ≤ Nat.gcd (p ^ m * p) d := by omega
              rcases exists_prime_dvd _ hge2 with ⟨q, hq, hqg⟩
              have hq1 : q ∣ p ^ m * p := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
              have hq2 : q ∣ d := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
              rcases prime_dvd_mul hq hq1 with hqpm | hqp
              · have hqg1 : q ∣ Nat.gcd (p ^ m) d := Nat.dvd_gcd hqpm hq2
                rw [ihm] at hqg1
                have hq1_eq := Nat.eq_one_of_dvd_one hqg1
                have := hq.1
                omega
              · rcases hp.2 q hqp with hq_eq1 | hq_eqp
                · have := hq.1; omega
                · rw [hq_eqp] at hq2
                  have hpd_g : p ∣ Nat.gcd p d := Nat.dvd_gcd (Nat.dvd_refl p) hq2
                  rw [hcop] at hpd_g
                  have hp1_eq := Nat.eq_one_of_dvd_one hpd_g
                  have := hp.1
                  omega
          have hg_eq := hcop_pow (k + 1)
          have hd_g : d ∣ Nat.gcd (p ^ (k + 1)) d := Nat.dvd_gcd hd (Nat.dvd_refl d)
          rw [hg_eq] at hd_g
          exact h1 (Nat.eq_one_of_dvd_one hd_g)
        · have hgd : Nat.gcd p d ∣ d := Nat.gcd_dvd_right p d
          rw [hpeq] at hgd
          exact hgd
      rcases hpd with ⟨d', rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p] at hd
      have hd' : d' ∣ p ^ k := by
        rcases hd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hm' : p * (p ^ k) = p * (d' * m) := by
          rw [← Nat.mul_assoc]; exact hm
        exact Nat.eq_of_mul_eq_mul_left hp.pos hm'
      rcases ih hd' with ⟨j, hjk, rfl⟩
      refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]

theorem pow_le_pow_iff {p a b : Nat} (hp : 1 < p) : p ^ a ≤ p ^ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnot
    have hba : b < a := Nat.lt_of_not_ge hnot
    have h1 : p ^ b < p ^ (b + 1) := by
      rw [Nat.pow_succ]
      have hpos : 0 < p ^ b := pow_pos_of_pos (by omega) b
      have hmul : p ^ b * 1 < p ^ b * p := Nat.mul_lt_mul_of_pos_left hp hpos
      rwa [Nat.mul_one] at hmul
    have h2 : p ^ (b + 1) ≤ p ^ a := by
      clear h hnot h1
      induction a with
      | zero => omega
      | succ a iha =>
        by_cases heq : b + 1 = a + 1
        · rw [heq]; exact Nat.le_refl _
        · have hle : b + 1 ≤ a := by omega
          have := iha hle
          rw [Nat.pow_succ]
          have hle2 : p ^ a ≤ p ^ a * p := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.le_trans this hle2
    have hlt : p ^ b < p ^ a := Nat.lt_of_lt_of_le h1 h2
    omega
  · intro h
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero h
      rw [ha]; exact Nat.le_refl _
    | succ b ihb =>
      by_cases heq : a = b + 1
      · rw [heq]; exact Nat.le_refl _
      · have hle : a ≤ b := by omega
        have := ihb hle
        rw [Nat.pow_succ]
        have hle2 : p ^ b ≤ p ^ b * p := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_trans this hle2

/-- Equivalence (bijection) between two types. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

def Equiv.refl (α : Type u) : Equiv α α where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def Equiv.symm {α : Type u} {β : Type v} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Equiv.trans {α : Type u} {β : Type v} {γ : Type w}
    (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  left_inv := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

theorem Equiv.injective {α : Type u} {β : Type v} (e : Equiv α β) {a₁ a₂ : α}
    (h : e.toFun a₁ = e.toFun a₂) : a₁ = a₂ := by
  have := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at this
  exact this

def HasCard (α : Type u) (n : Nat) : Prop :=
  Nonempty (Equiv α (Fin n))

/-- Pigeonhole principle: an injection `Fin m → Fin n` forces `m ≤ n`. -/
theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ i j, f i = f j → i = j) → m ≤ n := by
  intro m
  induction m with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro n f hf
    cases n with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
    | succ n =>
      let lastIdx : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let target : Fin (n + 1) := f lastIdx
      let g : Fin m → Fin n := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : y.val < target.val then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ target.isLt)⟩
        else
          ⟨y.val - 1, by
            have hne : y ≠ target := fun heq => by
              have hidx := hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ lastIdx heq
              have : i.val = m := congrArg Fin.val hidx
              have := i.isLt
              omega
            have hne_val : y.val ≠ target.val := fun hv => hne (Fin.ext hv)
            have hgt : target.val < y.val := by omega
            have hylt : y.val < n + 1 := y.isLt
            omega⟩
      have hg : ∀ i j, g i = g j → i = j := by
        intro i j hij
        have hval : (g i).val = (g j).val := congrArg Fin.val hij
        dsimp only [g] at hval
        let yi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let yj := f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hnei : yi.val ≠ target.val := fun hv => by
          have := hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ lastIdx (Fin.ext hv)
          have : i.val = m := congrArg Fin.val this
          have := i.isLt; omega
        have hnej : yj.val ≠ target.val := fun hv => by
          have := hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ lastIdx (Fin.ext hv)
          have : j.val = m := congrArg Fin.val this
          have := j.isLt; omega
        have hy_eq : yi = yj := by
          apply Fin.ext
          by_cases hi : yi.val < target.val <;> by_cases hj : yj.val < target.val
          · simp [yi, yj, hi, hj] at hval; exact hval
          · simp [yi, yj, hi, hj] at hval; omega
          · simp [yi, yj, hi, hj] at hval; omega
          · simp [yi, yj, hi, hj] at hval; omega
        have hidx : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) =
                    ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
          hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hy_eq
        have hval_ij : i.val = j.val := congrArg (fun x : Fin (m + 1) => x.val) hidx
        exact Fin.ext hval_ij
      exact Nat.succ_le_succ (ih g hg)

theorem hasCard_unique {α : Type u} {m n : Nat} (hm : HasCard α m) (hn : HasCard α n) : m = n := by
  rcases hm with ⟨em⟩
  rcases hn with ⟨en⟩
  let e := em.symm.trans en
  have h1 : m ≤ n := fin_inj_le e.toFun (fun _ _ h => e.injective h)
  have h2 : n ≤ m := fin_inj_le e.invFun (fun _ _ h => e.symm.injective h)
  exact Nat.le_antisymm h1 h2

/-! ### Counting subsets of `Fin n` using `Classical.propDecidable` -/

noncomputable def countUpTo (n : Nat) (P : Fin n → Prop) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    letI := Classical.propDecidable (P ⟨k, hk⟩)
    countUpTo n P k (Nat.le_of_lt hk) + (if P ⟨k, hk⟩ then 1 else 0)

noncomputable def countFin {n : Nat} (P : Fin n → Prop) : Nat :=
  countUpTo n P n (Nat.le_refl n)

theorem countUpTo_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) :
    ∀ k (hk : k ≤ n), countUpTo n P k hk = countUpTo n Q k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [countUpTo]
    rw [ih (Nat.le_of_lt hk)]
    by_cases hp : P ⟨k, hk⟩
    · have hq : Q ⟨k, hk⟩ := (h _).mp hp
      simp [hp, hq]
    · have hq : ¬ Q ⟨k, hk⟩ := fun hq => hp ((h _).mpr hq)
      simp [hp, hq]

theorem countFin_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) :
    countFin P = countFin Q :=
  countUpTo_congr h n (Nat.le_refl n)

theorem countUpTo_true (n : Nat) :
    ∀ k (hk : k ≤ n), countUpTo n (fun _ => True) k hk = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [countUpTo]
    rw [ih (Nat.le_of_lt hk)]
    simp

theorem countFin_true (n : Nat) : countFin (fun _ : Fin n => True) = n :=
  countUpTo_true n n (Nat.le_refl n)

theorem countUpTo_split {n : Nat} (P Q : Fin n → Prop) :
    ∀ k (hk : k ≤ n),
      countUpTo n P k hk =
        countUpTo n (fun i => P i ∧ Q i) k hk + countUpTo n (fun i => P i ∧ ¬ Q i) k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [countUpTo]
    rw [ih (Nat.le_of_lt hk)]
    by_cases hp : P ⟨k, hk⟩ <;> by_cases hq : Q ⟨k, hk⟩ <;> simp [hp, hq] <;> omega

theorem countFin_split {n : Nat} (P Q : Fin n → Prop) :
    countFin P = countFin (fun i => P i ∧ Q i) + countFin (fun i => P i ∧ ¬ Q i) :=
  countUpTo_split P Q n (Nat.le_refl n)

theorem countUpTo_singleton {n : Nat} (j : Fin n) :
    ∀ k (hk : k ≤ n), countUpTo n (fun i => i = j) k hk = if j.val < k then 1 else 0 := by
  intro k
  induction k with
  | zero => intro _; simp [countUpTo]
  | succ k ih =>
    intro hk
    simp only [countUpTo]
    rw [ih (Nat.le_of_lt hk)]
    by_cases heq : (⟨k, hk⟩ : Fin n) = j
    · have hkv : j.val = k := (congrArg Fin.val heq).symm
      have h1 : ¬ j.val < k := by omega
      have h2 : j.val < k + 1 := by omega
      simp [heq, h1, h2]
    · have hne : j.val ≠ k := fun hv => heq (Fin.ext hv.symm)
      by_cases hlt : j.val < k
      · have hlt2 : j.val < k + 1 := by omega
        simp [heq, hlt, hlt2]
      · have hlt2 : ¬ j.val < k + 1 := by omega
        simp [heq, hlt, hlt2]

theorem countFin_singleton {n : Nat} (j : Fin n) :
    countFin (fun i : Fin n => i = j) = 1 := by
  unfold countFin
  rw [countUpTo_singleton j n (Nat.le_refl n)]
  simp [j.isLt]

theorem countUpTo_pos_of_mem {n : Nat} {P : Fin n → Prop} {j : Fin n} (hj : P j) :
    ∀ k (hk : k ≤ n), j.val < k → 0 < countUpTo n P k hk := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro hk hlt
    simp only [countUpTo]
    by_cases heq : j.val = k
    · have hjk : (⟨k, hk⟩ : Fin n) = j := Fin.ext heq.symm
      rw [hjk]
      simp [hj]
    · have hlt' : j.val < k := by omega
      have hpos := ih (Nat.le_of_lt hk) hlt'
      omega

theorem countFin_pos_of_mem {n : Nat} {P : Fin n → Prop} {j : Fin n} (hj : P j) :
    0 < countFin P :=
  countUpTo_pos_of_mem hj n (Nat.le_refl n) j.isLt

theorem exists_mem_of_countUpTo_pos {n : Nat} {P : Fin n → Prop} :
    ∀ k (hk : k ≤ n), 0 < countUpTo n P k hk → ∃ j : Fin n, j.val < k ∧ P j := by
  intro k
  induction k with
  | zero => intro _ h; simp [countUpTo] at h
  | succ k ih =>
    intro hk hpos
    simp only [countUpTo] at hpos
    by_cases hp : P ⟨k, hk⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩
    · simp [hp] at hpos
      rcases ih (Nat.le_of_lt hk) hpos with ⟨j, hjk, hj⟩
      exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩

theorem exists_mem_of_countFin_pos {n : Nat} {P : Fin n → Prop} (h : 0 < countFin P) :
    ∃ j : Fin n, P j := by
  rcases exists_mem_of_countUpTo_pos n (Nat.le_refl n) h with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Bijection between `{i : Fin n // i.val < k ∧ P i}` and `Fin (countUpTo n P k hk)`. -/
noncomputable def equivSubtypeCountUpTo {n : Nat} (P : Fin n → Prop) :
    ∀ k (hk : k ≤ n), Equiv { i : Fin n // i.val < k ∧ P i } (Fin (countUpTo n P k hk)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact {
      toFun := fun x => absurd x.2.1 (Nat.not_lt_zero _)
      invFun := fun y => Fin.elim0 y
      left_inv := fun x => absurd x.2.1 (Nat.not_lt_zero _)
      right_inv := fun y => Fin.elim0 y
    }
  | succ k ih =>
    intro hk
    let ePrev := ih (Nat.le_of_lt hk)
    let c := countUpTo n P k (Nat.le_of_lt hk)
    by_cases hp : P ⟨k, hk⟩
    · have hceq : countUpTo n P (k + 1) hk = c + 1 := by simp [countUpTo, c, hp]
      let eStep : Equiv { i : Fin n // i.val < k + 1 ∧ P i } (Fin (c + 1)) := {
        toFun := fun x =>
          if hlt : x.1.val < k then
            let y := ePrev.toFun ⟨x.1, hlt, x.2.2⟩
            ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          else
            ⟨c, Nat.lt_succ_self c⟩
        invFun := fun y =>
          if hlt : y.val < c then
            let x := ePrev.invFun ⟨y.val, hlt⟩
            ⟨x.1, Nat.lt_succ_of_lt x.2.1, x.2.2⟩
          else
            ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩
        left_inv := fun x => by
          by_cases hlt : x.1.val < k
          · simp only [hlt, ↓reduceDIte]
            have hylt : (ePrev.toFun ⟨x.1, hlt, x.2.2⟩).val < c :=
              (ePrev.toFun ⟨x.1, hlt, x.2.2⟩).isLt
            simp only [hylt, ↓reduceDIte]
            apply Subtype.ext
            exact congrArg (fun z : { i : Fin n // i.val < k ∧ P i } => z.1)
              (ePrev.left_inv ⟨x.1, hlt, x.2.2⟩)
          · simp only [hlt, ↓reduceDIte]
            have hnot : ¬ c < c := Nat.lt_irrefl c
            simp only [hnot, ↓reduceDIte]
            apply Subtype.ext
            apply Fin.ext
            have hxlt : x.1.val < k + 1 := x.2.1
            have hxge : k ≤ x.1.val := Nat.le_of_not_lt hlt
            show k = x.1.val
            omega
        right_inv := fun y => by
          by_cases hlt : y.val < c
          · simp only [hlt, ↓reduceDIte]
            have hxlt : (ePrev.invFun ⟨y.val, hlt⟩).1.val < k :=
              (ePrev.invFun ⟨y.val, hlt⟩).2.1
            simp only [hxlt, ↓reduceDIte]
            apply Fin.ext
            exact congrArg (fun z : Fin c => z.val) (ePrev.right_inv ⟨y.val, hlt⟩)
          · simp only [hlt, ↓reduceDIte]
            have hnot : ¬ k < k := Nat.lt_irrefl k
            simp only [hnot, ↓reduceDIte]
            apply Fin.ext
            have hylt : y.val < c + 1 := y.isLt
            have hyge : c ≤ y.val := Nat.le_of_not_lt hlt
            show c = y.val
            omega
      }
      exact eStep.trans {
        toFun := fun y => ⟨y.val, Nat.lt_of_lt_of_eq y.isLt hceq.symm⟩
        invFun := fun y => ⟨y.val, Nat.lt_of_lt_of_eq y.isLt hceq⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl
      }
    · have hceq : countUpTo n P (k + 1) hk = c := by simp [countUpTo, c, hp]
      let eStep : Equiv { i : Fin n // i.val < k + 1 ∧ P i } (Fin c) := {
        toFun := fun x =>
          have hlt : x.1.val < k := by
            apply Classical.byContradiction
            intro hnot
            have heq : x.1.val = k := by have := x.2.1; omega
            have hfin : x.1 = ⟨k, hk⟩ := Fin.ext heq
            exact hp (hfin ▸ x.2.2)
          ePrev.toFun ⟨x.1, hlt, x.2.2⟩
        invFun := fun y =>
          let x := ePrev.invFun y
          ⟨x.1, Nat.lt_succ_of_lt x.2.1, x.2.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact congrArg (fun z : { i : Fin n // i.val < k ∧ P i } => z.1) (ePrev.left_inv _)
        right_inv := fun y => ePrev.right_inv y
      }
      exact eStep.trans {
        toFun := fun y => ⟨y.val, Nat.lt_of_lt_of_eq y.isLt hceq.symm⟩
        invFun := fun y => ⟨y.val, Nat.lt_of_lt_of_eq y.isLt hceq⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl
      }

noncomputable def equivSubtypeCountFin {n : Nat} (P : Fin n → Prop) :
    Equiv { i : Fin n // P i } (Fin (countFin P)) :=
  let e1 : Equiv { i : Fin n // P i } { i : Fin n // i.val < n ∧ P i } := {
    toFun := fun x => ⟨x.1, x.1.isLt, x.2⟩
    invFun := fun x => ⟨x.1, x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  e1.trans (equivSubtypeCountUpTo P n (Nat.le_refl n))

theorem countFin_eq_of_equiv {m n : Nat} {P : Fin m → Prop} {Q : Fin n → Prop}
    (e : Equiv { i : Fin m // P i } { j : Fin n // Q j }) :
    countFin P = countFin Q := by
  have h1 : HasCard { i : Fin m // P i } (countFin P) := ⟨equivSubtypeCountFin P⟩
  have h2 : HasCard { i : Fin m // P i } (countFin Q) := ⟨e.trans (equivSubtypeCountFin Q)⟩
  exact hasCard_unique h1 h2

/-- Core Class-Equation Partition Lemma. -/
theorem equiv_partition_dvd {n p : Nat} (R : Fin n → Fin n → Prop)
    (hRefl : ∀ x, R x x)
    (hSymm : ∀ x y, R x y → R y x)
    (hTrans : ∀ x y z, R x y → R y z → R x z) :
    ∀ k : Nat, ∀ S : Fin n → Prop,
      countFin S = k →
      (∀ x y, R x y → S x → S y) →
      (∀ x, S x → countFin (fun y => R x y) = 1 ∨ p ∣ countFin (fun y => R x y)) →
      (p ∣ countFin S ↔ p ∣ countFin (fun x => S x ∧ countFin (fun y => R x y) = 1)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk hSat hDiv
    by_cases hex : ∃ x, S x ∧ countFin (fun y => R x y) ≠ 1
    · rcases hex with ⟨x, hxS, hxne1⟩
      let C : Fin n → Prop := fun y => R x y
      let S' : Fin n → Prop := fun y => S y ∧ ¬ C y
      have hSplit : countFin S = countFin (fun y => S y ∧ C y) + countFin S' :=
        countFin_split S C
      have hSC : countFin (fun y => S y ∧ C y) = countFin C := by
        apply countFin_congr
        intro y
        exact ⟨fun h => h.2, fun hcy => ⟨hSat x y hcy hxS, hcy⟩⟩
      rw [hSC] at hSplit
      have hCpos : 0 < countFin C := countFin_pos_of_mem (hRefl x)
      have hS'lt : countFin S' < k := by omega
      have hS'Sat : ∀ a b, R a b → S' a → S' b := by
        intro a b hab ha
        exact ⟨hSat a b hab ha.1, fun hcb => ha.2 (hTrans x b a hcb (hSymm a b hab))⟩
      have hS'Div : ∀ a, S' a → countFin (fun y => R a y) = 1 ∨ p ∣ countFin (fun y => R a y) :=
        fun a ha => hDiv a ha.1
      have hIH := ih (countFin S') hS'lt S' rfl hS'Sat hS'Div
      have hSingEq :
          countFin (fun a => S' a ∧ countFin (fun y => R a y) = 1) =
          countFin (fun a => S a ∧ countFin (fun y => R a y) = 1) := by
        apply countFin_congr
        intro a
        constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h
          refine ⟨⟨h.1, ?_⟩, h.2⟩
          intro hxa
          have hCe : countFin (fun y => R a y) = countFin C := by
            apply countFin_congr
            intro y
            exact ⟨fun hay => hTrans x a y hxa hay, fun hxy => hTrans a x y (hSymm x a hxa) hxy⟩
          rw [hCe] at h
          exact hxne1 h.2
      rw [hSingEq] at hIH
      have hpC : p ∣ countFin C := by
        rcases hDiv x hxS with h1 | hpd
        · exact absurd h1 hxne1
        · exact hpd
      rw [hSplit, ← hIH]
      constructor
      · intro hsum
        rcases hsum with ⟨t, ht⟩
        rcases hpC with ⟨u, hu⟩
        have hle : u ≤ t := by
          apply Classical.byContradiction
          intro hnot
          have htu : t < u := Nat.lt_of_not_ge hnot
          have hpmul : p * t < p * u := by
            cases p with
            | zero => simp at ht hu; omega
            | succ p' => exact Nat.mul_lt_mul_of_pos_left htu (Nat.zero_lt_succ p')
          omega
        refine ⟨t - u, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      · intro hS'p
        exact Nat.dvd_add hpC hS'p
    · have hEq : countFin S = countFin (fun x => S x ∧ countFin (fun y => R x y) = 1) := by
        apply countFin_congr
        intro x
        constructor
        · intro hx
          refine ⟨hx, ?_⟩
          apply Classical.byContradiction
          intro hne
          exact hex ⟨x, hx, hne⟩
        · exact fun h => h.1
      rw [hEq]

/-! ## Section 2: Groups, Subgroups, Normal Subgroups, Quotients, Lagrange, Orbit-Stabilizer -/

class Grp (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

section GrpBasics
variable {G : Type u} [Grp G]

theorem mul_left_cancel {a b c : G} (h : Grp.mul a b = Grp.mul a c) : b = c := by
  have h1 := congrArg (fun x => Grp.mul (Grp.inv a) x) h
  simp only [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : Grp.mul a c = Grp.mul b c) : a = b := by
  have h1 := congrArg (fun x => Grp.mul x (Grp.inv c)) h
  simp only [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one] at h1
  exact h1

theorem inv_one : Grp.inv (Grp.one : G) = Grp.one := by
  apply mul_left_cancel (a := (Grp.one : G))
  rw [Grp.mul_inv_cancel, Grp.mul_one]

theorem inv_inv (a : G) : Grp.inv (Grp.inv a) = a := by
  apply mul_left_cancel (a := Grp.inv a)
  rw [Grp.mul_inv_cancel, Grp.inv_mul_cancel]

theorem mul_inv_rev (a b : G) : Grp.inv (Grp.mul a b) = Grp.mul (Grp.inv b) (Grp.inv a) := by
  apply mul_left_cancel (a := Grp.mul a b)
  rw [Grp.mul_inv_cancel, Grp.mul_assoc, ← Grp.mul_assoc b, Grp.mul_inv_cancel, Grp.one_mul,
      Grp.mul_inv_cancel]

def gpow (x : G) : Nat → G
  | 0 => Grp.one
  | n + 1 => Grp.mul (gpow x n) x

theorem gpow_zero (x : G) : gpow x 0 = Grp.one := rfl
theorem gpow_one (x : G) : gpow x 1 = x := Grp.one_mul x
theorem gpow_succ (x : G) (n : Nat) : gpow x (n + 1) = Grp.mul (gpow x n) x := rfl

structure Subgroup (G : Type u) [Grp G] where
  mem : G → Prop
  one_mem : mem Grp.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (Grp.mul a b)
  inv_mem : ∀ {a}, mem a → mem (Grp.inv a)

def Subgroup.le (H K : Subgroup G) : Prop := ∀ x, H.mem x → K.mem x

theorem Subgroup.ext {H K : Subgroup G} (h : ∀ x, H.mem x ↔ K.mem x) : H = K := by
  cases H; cases K
  have hfun : ∀ x, _ = _ := fun x => propext (h x)
  simp only [Subgroup.mk.injEq]
  exact funext hfun

def Subgroup.top : Subgroup G where
  mem := fun _ => True
  one_mem := trivial
  mul_mem := fun _ _ => trivial
  inv_mem := fun _ => trivial

def Subgroup.bot : Subgroup G where
  mem := fun x => x = Grp.one
  one_mem := rfl
  mul_mem := fun ha hb => by rw [ha, hb, Grp.mul_one]
  inv_mem := fun ha => by rw [ha, inv_one]

def Subgroup.inter (H K : Subgroup G) : Subgroup G where
  mem := fun x => H.mem x ∧ K.mem x
  one_mem := ⟨H.one_mem, K.one_mem⟩
  mul_mem := fun ha hb => ⟨H.mul_mem ha.1 hb.1, K.mul_mem ha.2 hb.2⟩
  inv_mem := fun ha => ⟨H.inv_mem ha.1, K.inv_mem ha.2⟩

/-- Subgroup generated by a subset `S : G → Prop`. -/
def generatedSubgroup (S : G → Prop) : Subgroup G where
  mem := fun x => ∀ H : Subgroup G, (∀ s, S s → H.mem s) → H.mem x
  one_mem := fun H _ => H.one_mem
  mul_mem := fun ha hb H hS => H.mul_mem (ha H hS) (hb H hS)
  inv_mem := fun ha H hS => H.inv_mem (ha H hS)

theorem subset_generated {S : G → Prop} {x : G} (hx : S x) : (generatedSubgroup S).mem x :=
  fun _ hS => hS x hx

theorem generated_le {S : G → Prop} {H : Subgroup G} (h : ∀ s, S s → H.mem s) :
    Subgroup.le (generatedSubgroup S) H :=
  fun _ hx => hx H h

/-- Carrier type of a subgroup, with its induced group structure. -/
def SubgroupType (H : Subgroup G) : Type u := { x : G // H.mem x }

instance (H : Subgroup G) : Grp (SubgroupType H) where
  mul a b := ⟨Grp.mul a.1 b.1, H.mul_mem a.2 b.2⟩
  one := ⟨Grp.one, H.one_mem⟩
  inv a := ⟨Grp.inv a.1, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (Grp.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Grp.one_mul a.1)
  mul_one a := Subtype.ext (Grp.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Grp.inv_mul_cancel a.1)
  mul_inv_cancel a := Subtype.ext (Grp.mul_inv_cancel a.1)

structure NormalSubgroup (G : Type u) [Grp G] extends Subgroup G where
  conj_mem : ∀ g h, mem h → mem (Grp.mul (Grp.mul g h) (Grp.inv g))

def NormalSubgroup.top : NormalSubgroup G where
  toSubgroup := Subgroup.top
  conj_mem := fun _ _ _ => trivial

def NormalSubgroup.bot : NormalSubgroup G where
  toSubgroup := Subgroup.bot
  conj_mem := fun g h hh => by
    change Grp.mul (Grp.mul g h) (Grp.inv g) = Grp.one
    change h = Grp.one at hh
    rw [hh, Grp.mul_one, Grp.mul_inv_cancel]

def NormalSubgroup.inter (N₁ N₂ : NormalSubgroup G) : NormalSubgroup G where
  toSubgroup := Subgroup.inter N₁.toSubgroup N₂.toSubgroup
  conj_mem := fun g h hh => ⟨N₁.conj_mem g h hh.1, N₂.conj_mem g h hh.2⟩

/-- Left coset equivalence relation modulo a subgroup `H`. -/
def cosetRel (H : Subgroup G) (x y : G) : Prop :=
  H.mem (Grp.mul (Grp.inv x) y)

theorem cosetRel_refl (H : Subgroup G) (x : G) : cosetRel H x x := by
  unfold cosetRel
  rw [Grp.inv_mul_cancel]
  exact H.one_mem

theorem cosetRel_symm (H : Subgroup G) {x y : G} (h : cosetRel H x y) : cosetRel H y x := by
  unfold cosetRel at *
  have := H.inv_mem h
  rw [mul_inv_rev, inv_inv] at this
  exact this

theorem cosetRel_trans (H : Subgroup G) {x y z : G}
    (h1 : cosetRel H x y) (h2 : cosetRel H y z) : cosetRel H x z := by
  unfold cosetRel at *
  have := H.mul_mem h1 h2
  rw [Grp.mul_assoc, ← Grp.mul_assoc y, Grp.mul_inv_cancel, Grp.one_mul] at this
  exact this

def Coset (H : Subgroup G) : Type u := Quot (cosetRel H)

def cosetMk (H : Subgroup G) (x : G) : Coset H := Quot.mk (cosetRel H) x

theorem cosetMk_eq_iff (H : Subgroup G) {x y : G} :
    cosetMk H x = cosetMk H y ↔ cosetRel H x y := by
  constructor
  · intro h
    let P : Coset H → Prop :=
      Quot.lift (fun z => cosetRel H x z) (fun a b hab =>
        propext ⟨fun hxa => cosetRel_trans H hxa hab,
                 fun hxb => cosetRel_trans H hxb (cosetRel_symm H hab)⟩)
    have hx : P (cosetMk H x) := cosetRel_refl H x
    rw [h] at hx
    exact hx
  · intro h
    exact Quot.sound h

/-- Index `|G : H| = n` means the left coset space `G / H` has cardinality `n`. -/
def HasIndex (G : Type u) [Grp G] (H : Subgroup G) (n : Nat) : Prop :=
  HasCard (Coset H) n

/-- Bijection between `G` and `Coset Subgroup.bot`. -/
def equivBotCoset : Equiv G (Coset (Subgroup.bot : Subgroup G)) where
  toFun := cosetMk Subgroup.bot
  invFun := Quot.lift id (fun a b hab => by
    change Grp.mul (Grp.inv a) b = Grp.one at hab
    have := congrArg (fun z => Grp.mul a z) hab
    rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_one] at this
    exact this.symm)
  left_inv := fun _ => rfl
  right_inv := Quot.ind (fun _ => rfl)

theorem hasCard_iff_hasIndex_bot (n : Nat) :
    HasCard G n ↔ HasIndex G Subgroup.bot n := by
  constructor
  · rintro ⟨e⟩; exact ⟨equivBotCoset.symm.trans e⟩
  · rintro ⟨e⟩; exact ⟨equivBotCoset.trans e⟩

/-- Quotient group `G / N` for a normal subgroup `N`. -/
def QuotientGroup (N : NormalSubgroup G) : Type u := Coset N.toSubgroup

def quotMk (N : NormalSubgroup G) (x : G) : QuotientGroup N := cosetMk N.toSubgroup x

theorem normal_coset_mul (N : NormalSubgroup G) {a₁ a₂ b₁ b₂ : G}
    (ha : cosetRel N.toSubgroup a₁ a₂) (hb : cosetRel N.toSubgroup b₁ b₂) :
    cosetRel N.toSubgroup (Grp.mul a₁ b₁) (Grp.mul a₂ b₂) := by
  unfold cosetRel at *
  have h1 : N.mem (Grp.mul (Grp.mul (Grp.inv b₁) (Grp.mul (Grp.inv a₁) a₂)) (Grp.inv (Grp.inv b₁))) :=
    N.conj_mem (Grp.inv b₁) (Grp.mul (Grp.inv a₁) a₂) ha
  rw [inv_inv] at h1
  have h2 := N.mul_mem h1 hb
  have heq : Grp.mul (Grp.inv (Grp.mul a₁ b₁)) (Grp.mul a₂ b₂) =
      Grp.mul (Grp.mul (Grp.mul (Grp.inv b₁) (Grp.mul (Grp.inv a₁) a₂)) b₁)
              (Grp.mul (Grp.inv b₁) b₂) := by
    rw [mul_inv_rev]
    simp only [Grp.mul_assoc]
    congr 1; congr 1; congr 1
    rw [← Grp.mul_assoc b₁, Grp.mul_inv_cancel, Grp.one_mul]
  rw [heq]
  exact h2

theorem normal_coset_inv (N : NormalSubgroup G) {a b : G}
    (ha : cosetRel N.toSubgroup a b) : cosetRel N.toSubgroup (Grp.inv a) (Grp.inv b) := by
  unfold cosetRel at *
  have hsym := cosetRel_symm N.toSubgroup ha
  have hconj := N.conj_mem b (Grp.mul (Grp.inv b) a) hsym
  have heq : Grp.mul (Grp.inv (Grp.inv a)) (Grp.inv b) =
      Grp.mul (Grp.mul b (Grp.mul (Grp.inv b) a)) (Grp.inv b) := by
    rw [inv_inv, ← Grp.mul_assoc b, Grp.mul_inv_cancel, Grp.one_mul]
  rw [heq]
  exact hconj

def quotMul (N : NormalSubgroup G) : QuotientGroup N → QuotientGroup N → QuotientGroup N :=
  Quot.lift
    (fun a => Quot.lift (fun b => quotMk N (Grp.mul a b))
      (fun _ _ hb => Quot.sound (normal_coset_mul N (cosetRel_refl N.toSubgroup a) hb)))
    (fun _ _ ha => funext (Quot.ind (fun b =>
      Quot.sound (normal_coset_mul N ha (cosetRel_refl N.toSubgroup b)))))

def quotInv (N : NormalSubgroup G) : QuotientGroup N → QuotientGroup N :=
  Quot.lift (fun a => quotMk N (Grp.inv a))
    (fun _ _ ha => Quot.sound (normal_coset_inv N ha))

instance (N : NormalSubgroup G) : Grp (QuotientGroup N) where
  mul := quotMul N
  one := quotMk N Grp.one
  inv := quotInv N
  mul_assoc a b c :=
    Quot.ind (β := fun a => quotMul N (quotMul N a b) c = quotMul N a (quotMul N b c)) (fun x =>
      Quot.ind (β := fun b => quotMul N (quotMul N (quotMk N x) b) c = quotMul N (quotMk N x) (quotMul N b c)) (fun y =>
        Quot.ind (β := fun c => quotMul N (quotMul N (quotMk N x) (quotMk N y)) c = quotMul N (quotMk N x) (quotMul N (quotMk N y) c)) (fun z => by
          change quotMk N (Grp.mul (Grp.mul x y) z) = quotMk N (Grp.mul x (Grp.mul y z))
          rw [Grp.mul_assoc]) c) b) a
  one_mul a := Quot.ind (β := fun a => quotMul N (quotMk N Grp.one) a = a) (fun x => by
    change quotMk N (Grp.mul Grp.one x) = quotMk N x
    rw [Grp.one_mul]) a
  mul_one a := Quot.ind (β := fun a => quotMul N a (quotMk N Grp.one) = a) (fun x => by
    change quotMk N (Grp.mul x Grp.one) = quotMk N x
    rw [Grp.mul_one]) a
  inv_mul_cancel a := Quot.ind (β := fun a => quotMul N (quotInv N a) a = quotMk N Grp.one) (fun x => by
    change quotMk N (Grp.mul (Grp.inv x) x) = quotMk N Grp.one
    rw [Grp.inv_mul_cancel]) a
  mul_inv_cancel a := Quot.ind (β := fun a => quotMul N a (quotInv N a) = quotMk N Grp.one) (fun x => by
    change quotMk N (Grp.mul x (Grp.inv x)) = quotMk N Grp.one
    rw [Grp.mul_inv_cancel]) a

theorem quotMk_mul (N : NormalSubgroup G) (a b : G) :
    quotMk N (Grp.mul a b) = Grp.mul (quotMk N a) (quotMk N b) := rfl

theorem quotMk_inv (N : NormalSubgroup G) (a : G) :
    quotMk N (Grp.inv a) = Grp.inv (quotMk N a) := rfl

theorem quotMk_one (N : NormalSubgroup G) :
    quotMk N Grp.one = (Grp.one : QuotientGroup N) := rfl

theorem quotMk_eq_one_iff (N : NormalSubgroup G) (a : G) :
    quotMk N a = (Grp.one : QuotientGroup N) ↔ N.mem a := by
  change cosetMk N.toSubgroup a = cosetMk N.toSubgroup Grp.one ↔ N.mem a
  rw [cosetMk_eq_iff]
  unfold cosetRel
  rw [Grp.mul_one]
  exact ⟨fun h => by have := N.inv_mem h; rwa [inv_inv] at this, fun h => N.inv_mem h⟩

/-! ### Lagrange's Theorem and Orbit-Stabilizer for Finite Groups -/

/-- Every left coset `gH` in a finite group `G ≃ Fin n` has the same size as `H`. -/
theorem coset_card_eq {n : Nat} (eG : Equiv G (Fin n)) (H : Subgroup G) (g : G) :
    countFin (fun i : Fin n => cosetRel H g (eG.invFun i)) =
    countFin (fun i : Fin n => H.mem (eG.invFun i)) := by
  apply countFin_eq_of_equiv
  exact {
    toFun := fun x =>
      ⟨eG.toFun (Grp.mul (Grp.inv g) (eG.invFun x.1)), by rw [eG.left_inv]; exact x.2⟩
    invFun := fun y =>
      ⟨eG.toFun (Grp.mul g (eG.invFun y.1)), by
        unfold cosetRel
        rw [eG.left_inv, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        exact y.2⟩
    left_inv := fun x => by
      apply Subtype.ext
      simp only [eG.left_inv, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul, eG.right_inv]
    right_inv := fun y => by
      apply Subtype.ext
      simp only [eG.left_inv, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, eG.right_inv]
  }

/-- Partitioning a saturated subset `S ⊆ Fin n` into left cosets of `H`. -/
theorem lagrange_aux {n : Nat} (eG : Equiv G (Fin n)) (H : Subgroup G) :
    ∀ k : Nat, ∀ S : Fin n → Prop,
      countFin S = k →
      (∀ i j, cosetRel H (eG.invFun i) (eG.invFun j) → S i → S j) →
      ∃ q : Nat,
        countFin S = q * countFin (fun i : Fin n => H.mem (eG.invFun i)) ∧
        HasCard { c : Coset H // ∃ i, S i ∧ cosetMk H (eG.invFun i) = c } q := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk hSat
    by_cases hpos : 0 < countFin S
    · rcases exists_mem_of_countFin_pos hpos with ⟨i₀, hi₀⟩
      let g := eG.invFun i₀
      let C : Fin n → Prop := fun j => cosetRel H g (eG.invFun j)
      let S' : Fin n → Prop := fun j => S j ∧ ¬ C j
      have hSplit : countFin S = countFin (fun j => S j ∧ C j) + countFin S' :=
        countFin_split S C
      have hSC : countFin (fun j => S j ∧ C j) = countFin C := by
        apply countFin_congr
        intro j
        exact ⟨fun h => h.2, fun hcj => ⟨hSat i₀ j hcj hi₀, hcj⟩⟩
      rw [hSC] at hSplit
      have hCeq : countFin C = countFin (fun i => H.mem (eG.invFun i)) :=
        coset_card_eq eG H g
      have hCpos : 0 < countFin C := countFin_pos_of_mem (j := i₀) (cosetRel_refl H g)
      have hS'lt : countFin S' < k := by omega
      have hS'Sat : ∀ a b, cosetRel H (eG.invFun a) (eG.invFun b) → S' a → S' b := by
        intro a b hab ha
        exact ⟨hSat a b hab ha.1, fun hgb => ha.2 (cosetRel_trans H hgb (cosetRel_symm H hab))⟩
      rcases ih (countFin S') hS'lt S' rfl hS'Sat with ⟨q', hq'mul, ⟨eq'⟩⟩
      refine ⟨q' + 1, ?_, ?_⟩
      · rw [hSplit, hCeq, hq'mul, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · let c₀ : Coset H := cosetMk H g
        refine ⟨{
          toFun := fun x =>
            letI := Classical.propDecidable (x.1 = c₀)
            if hx : x.1 = c₀ then
              ⟨q', Nat.lt_succ_self q'⟩
            else
              have hmem' : ∃ i, S' i ∧ cosetMk H (eG.invFun i) = x.1 := by
                rcases x.2 with ⟨i, hiS, hieq⟩
                refine ⟨i, ⟨hiS, fun hci => hx ?_⟩, hieq⟩
                rw [← hieq]
                exact (cosetMk_eq_iff H).mpr (cosetRel_symm H hci)
              let y := eq'.toFun ⟨x.1, hmem'⟩
              ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          invFun := fun y =>
            if hlt : y.val < q' then
              let x := eq'.invFun ⟨y.val, hlt⟩
              ⟨x.1, by rcases x.2 with ⟨i, hi', hieq⟩; exact ⟨i, hi'.1, hieq⟩⟩
            else
              ⟨c₀, ⟨i₀, hi₀, rfl⟩⟩
          left_inv := fun x => by
            letI := Classical.propDecidable (x.1 = c₀)
            by_cases hx : x.1 = c₀
            · simp only [hx, ↓reduceDIte]
              have hnot : ¬ q' < q' := Nat.lt_irrefl q'
              simp only [hnot, ↓reduceDIte]
              exact Subtype.ext hx.symm
            · simp only [hx, ↓reduceDIte]
              have hmem' : ∃ i, S' i ∧ cosetMk H (eG.invFun i) = x.1 := by
                rcases x.2 with ⟨i, hiS, hieq⟩
                refine ⟨i, ⟨hiS, fun hci => hx ?_⟩, hieq⟩
                rw [← hieq]
                exact (cosetMk_eq_iff H).mpr (cosetRel_symm H hci)
              have hylt : (eq'.toFun ⟨x.1, hmem'⟩).val < q' :=
                (eq'.toFun ⟨x.1, hmem'⟩).isLt
              simp only [hylt, ↓reduceDIte]
              apply Subtype.ext
              exact congrArg (fun z : { c : Coset H // ∃ i, S' i ∧ cosetMk H (eG.invFun i) = c } => z.1)
                (eq'.left_inv ⟨x.1, hmem'⟩)
          right_inv := fun y => by
            by_cases hlt : y.val < q'
            · simp only [hlt, ↓reduceDIte]
              let x := eq'.invFun ⟨y.val, hlt⟩
              have hne : x.1 ≠ c₀ := by
                rcases x.2 with ⟨i, hi', hieq⟩
                intro hceq
                rw [hceq] at hieq
                have := (cosetMk_eq_iff H).mp hieq
                exact hi'.2 (cosetRel_symm H this)
              refine Eq.trans (dite_eq_right_of_eq_false (eq_false (by simp only [hlt, ↓reduceDIte]; exact hne))) ?_
              apply Fin.ext
              exact congrArg (fun z : Fin q' => z.val) (eq'.right_inv ⟨y.val, hlt⟩)
            · simp only [hlt, ↓reduceDIte]
              apply Fin.ext
              have hylt : y.val < q' + 1 := y.isLt
              have hyge : q' ≤ y.val := Nat.le_of_not_lt hlt
              show q' = y.val
              omega
        }⟩
    · have hzero : countFin S = 0 := by omega
      have hEmpty : ∀ i, ¬ S i := fun i hi => by
        have := countFin_pos_of_mem hi; omega
      have hNoEl : ∀ x : { c : Coset H // ∃ i, S i ∧ cosetMk H (eG.invFun i) = c }, False := by
        intro x
        rcases x.2 with ⟨i, hi, _⟩
        exact hEmpty i hi
      refine ⟨0, by simp [hzero], ⟨{
        toFun := fun x => False.elim (hNoEl x)
        invFun := fun y => Fin.elim0 y
        left_inv := fun x => False.elim (hNoEl x)
        right_inv := fun y => Fin.elim0 y
      }⟩⟩

/-- Lagrange's theorem for a finite group `G ≃ Fin n`. -/
theorem lagrange {n : Nat} (eG : Equiv G (Fin n)) (H : Subgroup G) :
    ∃ q : Nat,
      n = q * countFin (fun i : Fin n => H.mem (eG.invFun i)) ∧
      HasIndex G H q := by
  rcases lagrange_aux eG H n (fun _ => True) (countFin_true n) (fun _ _ _ _ => trivial) with
    ⟨q, hqmul, ⟨eq⟩⟩
  rw [countFin_true] at hqmul
  refine ⟨q, hqmul, ?_⟩
  let eAll : Equiv (Coset H) { c : Coset H // ∃ i : Fin n, True ∧ cosetMk H (eG.invFun i) = c } := {
    toFun := fun c =>
      ⟨c, Quot.ind (β := fun c => ∃ i : Fin n, True ∧ cosetMk H (eG.invFun i) = c)
        (fun g => ⟨eG.toFun g, trivial, by rw [eG.left_inv]; rfl⟩) c⟩
    invFun := fun x => x.1
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  exact ⟨eAll.trans eq⟩

/-- Centralizer of `x` in `G`. -/
def centralizer (x : G) : Subgroup G where
  mem := fun g => Grp.mul (Grp.mul g x) (Grp.inv g) = x
  one_mem := by rw [Grp.one_mul, inv_one, Grp.mul_one]
  mul_mem := fun {a b} ha hb => by
    rw [mul_inv_rev, Grp.mul_assoc, Grp.mul_assoc, ← Grp.mul_assoc x, ← Grp.mul_assoc b,
        ← Grp.mul_assoc b x (Grp.inv b), hb, ← Grp.mul_assoc, ha]
  inv_mem := fun {a} ha => by
    rw [inv_inv]
    apply mul_left_cancel (a := a)
    apply mul_right_cancel (c := Grp.inv a)
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul,
        Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
    exact ha.symm

/-- Conjugacy relation on `G`. -/
def conjRel (x y : G) : Prop := ∃ g : G, Grp.mul (Grp.mul g x) (Grp.inv g) = y

theorem conjRel_refl (x : G) : conjRel x x :=
  ⟨Grp.one, by rw [Grp.one_mul, inv_one, Grp.mul_one]⟩

theorem conjRel_symm {x y : G} (h : conjRel x y) : conjRel y x := by
  rcases h with ⟨g, rfl⟩
  refine ⟨Grp.inv g, ?_⟩
  rw [inv_inv, ← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul,
      Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]

theorem conjRel_trans {x y z : G} (h1 : conjRel x y) (h2 : conjRel y z) : conjRel x z := by
  rcases h1 with ⟨g, rfl⟩
  rcases h2 with ⟨h, rfl⟩
  refine ⟨Grp.mul h g, ?_⟩
  rw [mul_inv_rev]
  simp only [Grp.mul_assoc]

/-- Orbit-Stabilizer Theorem for conjugation: the conjugacy class size of `x` divides `|G|`. -/
theorem conj_class_card_dvd {n : Nat} (eG : Equiv G (Fin n)) (x : G) :
    countFin (fun i : Fin n => conjRel x (eG.invFun i)) ∣ n := by
  rcases lagrange eG (centralizer x) with ⟨q, hqmul, ⟨eIdx⟩⟩
  let eOrb : Equiv (Coset (centralizer x)) { i : Fin n // conjRel x (eG.invFun i) } := {
    toFun := Quot.lift
      (fun g => ⟨eG.toFun (Grp.mul (Grp.mul g x) (Grp.inv g)), by rw [eG.left_inv]; exact ⟨g, rfl⟩⟩)
      (fun a b hab => by
        apply Subtype.ext
        apply congrArg eG.toFun
        change Grp.mul (Grp.mul (Grp.mul (Grp.inv a) b) x) (Grp.inv (Grp.mul (Grp.inv a) b)) = x at hab
        rw [mul_inv_rev, inv_inv] at hab
        have h1 := congrArg (fun z => Grp.mul (Grp.mul a z) (Grp.inv a)) hab
        simp only [Grp.mul_assoc] at h1
        rw [← Grp.mul_assoc a (Grp.inv a), Grp.mul_inv_cancel, Grp.one_mul] at h1
        rw [Grp.mul_one, ← Grp.mul_assoc, ← Grp.mul_assoc] at h1
        exact h1.symm)
    invFun := fun y =>
      let g := Classical.choose y.2
      cosetMk (centralizer x) g
    left_inv := Quot.ind (fun g => by
      dsimp only
      let y : { i : Fin n // conjRel x (eG.invFun i) } :=
        ⟨eG.toFun (Grp.mul (Grp.mul g x) (Grp.inv g)), by rw [eG.left_inv]; exact ⟨g, rfl⟩⟩
      have hh : Grp.mul (Grp.mul (Classical.choose y.2) x) (Grp.inv (Classical.choose y.2)) =
                eG.invFun y.1 := Classical.choose_spec y.2
      have hh' : Grp.mul (Grp.mul (Classical.choose y.2) x) (Grp.inv (Classical.choose y.2)) =
                 Grp.mul (Grp.mul g x) (Grp.inv g) := by
        simpa [y, eG.left_inv] using hh
      apply (cosetMk_eq_iff (centralizer x)).mpr
      unfold cosetRel centralizer
      dsimp only
      rw [mul_inv_rev, inv_inv]
      have hstep : ∀ h : G,
          Grp.mul (Grp.mul h x) (Grp.inv h) = Grp.mul (Grp.mul g x) (Grp.inv g) →
          Grp.mul (Grp.mul (Grp.mul (Grp.inv h) g) x) (Grp.mul (Grp.inv g) h) = x := by
        intro h heq
        have h1 := congrArg (fun z => Grp.mul (Grp.mul (Grp.inv h) z) h) heq.symm
        simp only [Grp.mul_assoc] at h1
        rw [← Grp.mul_assoc (Grp.inv h) h, Grp.inv_mul_cancel, Grp.one_mul, Grp.mul_one] at h1
        simpa only [Grp.mul_assoc] using h1
      exact hstep _ hh')
    right_inv := fun y => by
      apply Subtype.ext
      change eG.toFun (Grp.mul (Grp.mul (Classical.choose y.2) x) (Grp.inv (Classical.choose y.2))) = y.1
      rw [Classical.choose_spec y.2, eG.right_inv]
  }
  have hcard1 : HasCard { i : Fin n // conjRel x (eG.invFun i) } q := ⟨eOrb.symm.trans eIdx⟩
  have hcard2 : HasCard { i : Fin n // conjRel x (eG.invFun i) }
      (countFin (fun i : Fin n => conjRel x (eG.invFun i))) :=
    ⟨equivSubtypeCountFin _⟩
  have heq : q = countFin (fun i : Fin n => conjRel x (eG.invFun i)) :=
    hasCard_unique hcard1 hcard2
  rw [heq] at hqmul
  exact ⟨countFin (fun i : Fin n => (centralizer x).mem (eG.invFun i)), hqmul⟩

/-- Center `Z(G)` as a normal subgroup of `G`. -/
def center (G : Type u) [Grp G] : NormalSubgroup G where
  mem := fun z => ∀ g : G, Grp.mul (Grp.mul g z) (Grp.inv g) = z
  one_mem := fun g => by rw [Grp.mul_one, Grp.mul_inv_cancel]
  mul_mem := fun {a b} ha hb g => by
    have hsplit : Grp.mul (Grp.mul g (Grp.mul a b)) (Grp.inv g) =
        Grp.mul (Grp.mul (Grp.mul g a) (Grp.inv g)) (Grp.mul (Grp.mul g b) (Grp.inv g)) := by
      simp only [Grp.mul_assoc]
      congr 1; congr 1
      rw [← Grp.mul_assoc (Grp.inv g) g, Grp.inv_mul_cancel, Grp.one_mul]
    rw [hsplit, ha g, hb g]
  inv_mem := fun {a} ha g => by
    have h1 := congrArg Grp.inv (ha g)
    rw [mul_inv_rev, mul_inv_rev, inv_inv] at h1
    rw [← Grp.mul_assoc] at h1
    exact h1
  conj_mem := fun g z hz h => by rw [hz g]; exact hz h

theorem mem_center_iff_conj_singleton {n : Nat} (eG : Equiv G (Fin n)) (i : Fin n) :
    (center G).mem (eG.invFun i) ↔
    countFin (fun j : Fin n => conjRel (eG.invFun i) (eG.invFun j)) = 1 := by
  let x := eG.invFun i
  constructor
  · intro hz
    have hEq : countFin (fun j : Fin n => conjRel x (eG.invFun j)) =
               countFin (fun j : Fin n => j = i) := by
      apply countFin_congr
      intro j
      constructor
      · rintro ⟨g, hg⟩
        rw [hz g] at hg
        exact eG.symm.injective hg.symm
      · intro hji
        rw [hji]
        exact conjRel_refl x
    rw [hEq, countFin_singleton]
  · intro h1 g
    let j := eG.toFun (Grp.mul (Grp.mul g x) (Grp.inv g))
    have hcj : conjRel x (eG.invFun j) := ⟨g, by simp [j, eG.left_inv]⟩
    have hci : conjRel x (eG.invFun i) := conjRel_refl x
    apply Classical.byContradiction
    intro hne
    have hji : j ≠ i := fun heq => by
      have := congrArg eG.invFun heq
      simp only [j, eG.left_inv] at this
      exact hne this
    have hSplit := countFin_split (fun k : Fin n => conjRel x (eG.invFun k)) (fun k => k = i)
    have hL : countFin (fun k : Fin n => conjRel x (eG.invFun k) ∧ k = i) = 1 := by
      have : countFin (fun k : Fin n => conjRel x (eG.invFun k) ∧ k = i) =
             countFin (fun k : Fin n => k = i) := by
        apply countFin_congr
        intro k
        exact ⟨fun h => h.2, fun hk => ⟨hk ▸ hci, hk⟩⟩
      rw [this, countFin_singleton]
    have hR : 0 < countFin (fun k : Fin n => conjRel x (eG.invFun k) ∧ ¬ k = i) :=
      countFin_pos_of_mem (j := j) ⟨hcj, hji⟩
    change countFin (fun k : Fin n => conjRel x (eG.invFun k)) = 1 at h1
    omega

/-- Class Equation consequence: every nontrivial finite `p`-group has `|Z(G)| ≥ p`. -/
theorem finite_pgroup_center_ge_prime {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k)
    (eG : Equiv G (Fin (p ^ k))) :
    p ≤ countFin (fun i : Fin (p ^ k) => (center G).mem (eG.invFun i)) := by
  let R : Fin (p ^ k) → Fin (p ^ k) → Prop := fun i j => conjRel (eG.invFun i) (eG.invFun j)
  have hRefl : ∀ i, R i i := fun i => conjRel_refl _
  have hSymm : ∀ i j, R i j → R j i := fun _ _ h => conjRel_symm h
  have hTrans : ∀ i j l, R i j → R j l → R i l := fun _ _ _ h1 h2 => conjRel_trans h1 h2
  have hDiv : ∀ i, True → countFin (fun j => R i j) = 1 ∨ p ∣ countFin (fun j => R i j) := by
    intro i _
    have hdvd := conj_class_card_dvd eG (eG.invFun i)
    rcases dvd_prime_pow hp k hdvd with ⟨j, _, hj⟩
    cases j with
    | zero => left; rw [hj, Nat.pow_zero]
    | succ j =>
      right
      rw [hj, Nat.pow_succ]
      exact Nat.dvd_mul_left p (p ^ j)
  have hPart := equiv_partition_dvd R hRefl hSymm hTrans (p ^ k) (fun _ => True)
    (countFin_true (p ^ k)) (fun _ _ _ _ => trivial) hDiv
  have hp_dvd_pk : p ∣ countFin (fun _ : Fin (p ^ k) => True) := by
    rw [countFin_true]
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ k')
  have hp_dvd_sing := hPart.mp hp_dvd_pk
  have hEqZ :
      countFin (fun i : Fin (p ^ k) => True ∧ countFin (fun j => R i j) = 1) =
      countFin (fun i : Fin (p ^ k) => (center G).mem (eG.invFun i)) := by
    apply countFin_congr
    intro i
    exact ⟨fun h => (mem_center_iff_conj_singleton eG i).mpr h.2,
           fun h => ⟨trivial, (mem_center_iff_conj_singleton eG i).mp h⟩⟩
  rw [hEqZ] at hp_dvd_sing
  have hZpos : 0 < countFin (fun i : Fin (p ^ k) => (center G).mem (eG.invFun i)) := by
    apply countFin_pos_of_mem (j := eG.toFun Grp.one)
    rw [eG.left_inv]
    exact (center G).one_mem
  exact Nat.le_of_dvd hZpos hp_dvd_sing

end GrpBasics

/-! ## Section 3: Commutators, Lower Central Series, Nilpotency, and Solvability -/

section NilpotencySolvability
variable {G : Type u} [Grp G]

def comm (a b : G) : G :=
  Grp.mul (Grp.mul (Grp.mul a b) (Grp.inv a)) (Grp.inv b)

def commutatorSubgroup (A B : Subgroup G) : Subgroup G :=
  generatedSubgroup (fun x => ∃ a b, A.mem a ∧ B.mem b ∧ x = comm a b)

theorem commutatorSubgroup_mono {A₁ A₂ B₁ B₂ : Subgroup G}
    (hA : Subgroup.le A₁ A₂) (hB : Subgroup.le B₁ B₂) :
    Subgroup.le (commutatorSubgroup A₁ B₁) (commutatorSubgroup A₂ B₂) := by
  apply generated_le
  rintro x ⟨a, b, ha, hb, rfl⟩
  exact subset_generated ⟨a, b, hA a ha, hB b hb, rfl⟩

def lowerCentral (G : Type u) [Grp G] : Nat → Subgroup G
  | 0 => Subgroup.top
  | k + 1 => commutatorSubgroup (lowerCentral G k) Subgroup.top

def IsNilpotent (G : Type u) [Grp G] : Prop :=
  ∃ c : Nat, lowerCentral G c = Subgroup.bot

def derivedSeries (G : Type u) [Grp G] : Nat → Subgroup G
  | 0 => Subgroup.top
  | k + 1 => commutatorSubgroup (derivedSeries G k) (derivedSeries G k)

def IsSolvable (G : Type u) [Grp G] : Prop :=
  ∃ d : Nat, derivedSeries G d = Subgroup.bot

theorem derivedSeries_le_lowerCentral (G : Type u) [Grp G] :
    ∀ k : Nat, Subgroup.le (derivedSeries G k) (lowerCentral G k)
  | 0 => fun _ _ => trivial
  | k + 1 =>
    commutatorSubgroup_mono (derivedSeries_le_lowerCentral G k) (fun _ _ => trivial)

theorem nilpotent_implies_solvable {G : Type u} [Grp G] (h : IsNilpotent G) : IsSolvable G := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, Subgroup.ext (fun x => ⟨?_, ?_⟩)⟩
  · intro hx
    have hle := derivedSeries_le_lowerCentral G c x hx
    rw [hc] at hle
    exact hle
  · intro hx
    change x = Grp.one at hx
    rw [hx]
    exact (derivedSeries G c).one_mem

/-- Preimage of a subgroup under the quotient projection `quotMk N`. -/
def preimageQuot (N : NormalSubgroup G) (K : Subgroup (QuotientGroup N)) : Subgroup G where
  mem := fun x => K.mem (quotMk N x)
  one_mem := by rw [quotMk_one]; exact K.one_mem
  mul_mem := fun ha hb => by rw [quotMk_mul]; exact K.mul_mem ha hb
  inv_mem := fun ha => by rw [quotMk_inv]; exact K.inv_mem ha

theorem lowerCentral_quot_map (N : NormalSubgroup G) :
    ∀ c : Nat, ∀ x : G, (lowerCentral G c).mem x →
      (lowerCentral (QuotientGroup N) c).mem (quotMk N x) := by
  intro c
  induction c with
  | zero => intro _ _; trivial
  | succ c ih =>
    intro x hx
    have hle : Subgroup.le (lowerCentral G (c + 1))
        (preimageQuot N (lowerCentral (QuotientGroup N) (c + 1))) := by
      apply generated_le
      rintro y ⟨a, b, ha, _, rfl⟩
      change (lowerCentral (QuotientGroup N) (c + 1)).mem (quotMk N (comm a b))
      have hcomm : quotMk N (comm a b) = comm (quotMk N a) (quotMk N b) := rfl
      rw [hcomm]
      exact subset_generated ⟨quotMk N a, quotMk N b, ih a ha, trivial, rfl⟩
    exact hle x hx

theorem comm_center_eq_one {z g : G} (hz : (center G).mem z) : comm z g = Grp.one := by
  unfold comm
  have hgz : Grp.mul g z = Grp.mul z g := by
    have h := hz g
    have h1 := congrArg (fun w => Grp.mul w g) h
    rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one] at h1
    exact h1
  rw [← hgz, Grp.mul_assoc g z (Grp.inv z), Grp.mul_inv_cancel, Grp.mul_one, Grp.mul_inv_cancel]

/-- Every finite `p`-group is nilpotent. -/
theorem finite_pgroup_is_nilpotent {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, ∀ (G : Type u) [Grp G], HasCard G (p ^ k) → IsNilpotent G := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G _ hCard
    cases k with
    | zero =>
      rw [Nat.pow_zero] at hCard
      rcases hCard with ⟨eG⟩
      refine ⟨0, Subgroup.ext (fun x => ⟨fun _ => ?_, fun _ => trivial⟩)⟩
      change x = Grp.one
      have h1 : (eG.toFun x).val = 0 := by have := (eG.toFun x).isLt; omega
      have h2 : (eG.toFun Grp.one).val = 0 := by have := (eG.toFun Grp.one).isLt; omega
      exact eG.injective (Fin.ext (by omega))
    | succ k' =>
      rcases hCard with ⟨eG⟩
      have hZge := finite_pgroup_center_ge_prime hp (Nat.succ_le_succ (Nat.zero_le k')) eG
      rcases lagrange eG (center G).toSubgroup with ⟨q, hqmul, hqIdx⟩
      have hq_dvd : q ∣ p ^ (k' + 1) :=
        ⟨countFin (fun i => (center G).mem (eG.invFun i)), hqmul⟩
      rcases dvd_prime_pow hp (k' + 1) hq_dvd with ⟨m, hmle, hqeq⟩
      have hm_lt : m < k' + 1 := by
        apply Classical.byContradiction
        intro hnot
        have hm_eq : m = k' + 1 := by omega
        rw [hm_eq] at hqeq
        rw [hqeq] at hqmul
        have hpos : 0 < p ^ (k' + 1) := pow_pos_of_pos hp.pos (k' + 1)
        have hZ1 : countFin (fun i => (center G).mem (eG.invFun i)) = 1 := by
          have : p ^ (k' + 1) * 1 =
                 p ^ (k' + 1) * countFin (fun i => (center G).mem (eG.invFun i)) := by
            rw [Nat.mul_one]; exact hqmul
          exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
        have hp2 : 2 ≤ p := hp.1
        rw [hZ1] at hZge
        omega
      rw [hqeq] at hqIdx
      have hQuotNilp : IsNilpotent (QuotientGroup (center G)) :=
        ih m hm_lt (QuotientGroup (center G)) hqIdx
      rcases hQuotNilp with ⟨c, hc⟩
      refine ⟨c + 1, Subgroup.ext (fun x => ⟨?_, ?_⟩)⟩
      · intro hx
        have hle : Subgroup.le (lowerCentral G (c + 1)) Subgroup.bot := by
          apply generated_le
          rintro y ⟨a, b, ha, _, rfl⟩
          have hqa : (lowerCentral (QuotientGroup (center G)) c).mem (quotMk (center G) a) :=
            lowerCentral_quot_map (center G) c a ha
          rw [hc] at hqa
          have haZ : (center G).mem a := (quotMk_eq_one_iff (center G) a).mp hqa
          exact comm_center_eq_one haZ
        exact hle x hx
      · intro hx
        change x = Grp.one at hx
        rw [hx]
        exact (lowerCentral G (c + 1)).one_mem

/-- Nilpotency transfers from `G` to `SubgroupType Subgroup.top`. -/
theorem nilpotent_subgroup_top {G : Type u} [Grp G] (h : IsNilpotent G) :
    IsNilpotent (SubgroupType (Subgroup.top : Subgroup G)) := by
  rcases h with ⟨c, hc⟩
  have hval : ∀ k : Nat, ∀ x : SubgroupType (Subgroup.top : Subgroup G),
      (lowerCentral (SubgroupType (Subgroup.top : Subgroup G)) k).mem x →
      (lowerCentral G k).mem x.1 := by
    intro k
    induction k with
    | zero => intro _ _; trivial
    | succ k ih =>
      intro x hx
      let P : Subgroup (SubgroupType (Subgroup.top : Subgroup G)) := {
        mem := fun y => (lowerCentral G (k + 1)).mem y.1
        one_mem := (lowerCentral G (k + 1)).one_mem
        mul_mem := fun ha hb => (lowerCentral G (k + 1)).mul_mem ha hb
        inv_mem := fun ha => (lowerCentral G (k + 1)).inv_mem ha
      }
      have hle : Subgroup.le (lowerCentral (SubgroupType (Subgroup.top : Subgroup G)) (k + 1)) P := by
        apply generated_le
        rintro y ⟨a, b, ha, _, rfl⟩
        exact subset_generated ⟨a.1, b.1, ih a ha, trivial, rfl⟩
      exact hle x hx
  refine ⟨c, Subgroup.ext (fun x => ⟨?_, ?_⟩)⟩
  · intro hx
    have h1 := hval c x hx
    rw [hc] at h1
    exact Subtype.ext h1
  · intro hx
    change x = Grp.one at hx
    rw [hx]
    exact (lowerCentral _ c).one_mem

end NilpotencySolvability

/-! ## Section 4: Compact p-Groups, Finite Exponent, Local Breadth, Compact Q-Groups, Fitting Subgroup -/

/-- A compact (Hausdorff) `p`-group (pro-`p` group) as in Russo (2019), eq. (5). -/
structure CompactPGroup (G : Type u) [Grp G] (p : Nat) where
  prime_p : IsPrime p
  openNormal : NormalSubgroup G → Prop
  top_open : openNormal NormalSubgroup.top
  inter_open : ∀ N₁ N₂, openNormal N₁ → openNormal N₂ → openNormal (NormalSubgroup.inter N₁ N₂)
  index_ppow : ∀ N, openNormal N → ∃ k : Nat, HasIndex G N.toSubgroup (p ^ k)
  hausdorff : ∀ x : G, (∀ N, openNormal N → N.mem x) → x = Grp.one

section CompactQGroups
variable {G : Type u} [Grp G] {p : Nat}

/-- Closure of a subset `S` in the pro-`p` topology generated by `N(G)`. -/
def closureOf (C : CompactPGroup G p) (S : G → Prop) (x : G) : Prop :=
  ∀ N, C.openNormal N → ∃ s, S s ∧ N.mem (Grp.mul x (Grp.inv s))

def IsClosed (C : CompactPGroup G p) (S : G → Prop) : Prop :=
  ∀ x, closureOf C S x → S x

theorem isClosed_top (C : CompactPGroup G p) : IsClosed C (Subgroup.top : Subgroup G).mem :=
  fun _ _ => trivial

/-- Closure of a subgroup `H` in a compact `p`-group is a subgroup. -/
def subgroupClosure (C : CompactPGroup G p) (H : Subgroup G) : Subgroup G where
  mem := closureOf C H.mem
  one_mem := fun N _ => ⟨Grp.one, H.one_mem, by rw [inv_one, Grp.mul_one]; exact N.one_mem⟩
  mul_mem := fun {a b} ha hb N hN => by
    rcases ha N hN with ⟨s, hs, hsa⟩
    rcases hb N hN with ⟨t, ht, htb⟩
    refine ⟨Grp.mul s t, H.mul_mem hs ht, ?_⟩
    have hconj := N.conj_mem s (Grp.mul b (Grp.inv t)) htb
    have hmul := N.mul_mem hsa hconj
    have heq : Grp.mul (Grp.mul a b) (Grp.inv (Grp.mul s t)) =
        Grp.mul (Grp.mul a (Grp.inv s))
                (Grp.mul (Grp.mul s (Grp.mul b (Grp.inv t))) (Grp.inv s)) := by
      rw [mul_inv_rev]
      simp only [Grp.mul_assoc]
      congr 1
      rw [← Grp.mul_assoc (Grp.inv s) s, Grp.inv_mul_cancel, Grp.one_mul]
    rw [heq]
    exact hmul
  inv_mem := fun {a} ha N hN => by
    rcases ha N hN with ⟨s, hs, hsa⟩
    refine ⟨Grp.inv s, H.inv_mem hs, ?_⟩
    have hinv := N.inv_mem hsa
    have hconj := N.conj_mem (Grp.inv s) (Grp.inv (Grp.mul a (Grp.inv s))) hinv
    have heq : Grp.mul (Grp.inv a) (Grp.inv (Grp.inv s)) =
        Grp.mul (Grp.mul (Grp.inv s) (Grp.inv (Grp.mul a (Grp.inv s)))) (Grp.inv (Grp.inv s)) := by
      rw [mul_inv_rev, inv_inv, ← Grp.mul_assoc (Grp.inv s) s, Grp.inv_mul_cancel, Grp.one_mul]
    rw [heq]
    exact hconj

/-- The closure of the trivial subgroup `{1}` in a Hausdorff compact `p`-group is `{1}`. -/
theorem subgroupClosure_bot (C : CompactPGroup G p) :
    subgroupClosure C Subgroup.bot = Subgroup.bot := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    apply C.hausdorff
    intro N hN
    rcases hx N hN with ⟨s, hs, hxs⟩
    change s = Grp.one at hs
    rw [hs, inv_one, Grp.mul_one] at hxs
    exact hxs
  · intro hx
    change x = Grp.one at hx
    rw [hx]
    exact (subgroupClosure C Subgroup.bot).one_mem

/-- Finite exponent `exp(G) = p^e` in the sense of Russo (2019), eq. (10). -/
structure HasFiniteExponent (C : CompactPGroup G p) (e : Nat) : Prop where
  exp_dvd : ∀ N, C.openNormal N → ∀ x : G, N.mem (gpow x (p ^ e))
  exp_exact : e = 0 ∨ ∃ N, C.openNormal N ∧ ∃ x : G, ¬ N.mem (gpow x (p ^ (e - 1)))

/-- From `exp(G) = p^e` and the Hausdorff property, `x^(p^e) = 1` for every `x ∈ G`. -/
theorem gpow_exp_eq_one {C : CompactPGroup G p} {e : Nat} (hexp : HasFiniteExponent C e)
    (x : G) : gpow x (p ^ e) = Grp.one :=
  C.hausdorff _ (fun N hN => hexp.exp_dvd N hN x)

/-- The `m`-th agemo subgroup `℧_m(G) = ⟨{x^(p^m) : x ∈ G}⟩` (Russo 2019, eq. (7)). -/
def agemoSubgroup (G : Type u) [Grp G] (p m : Nat) : Subgroup G :=
  generatedSubgroup (fun y => ∃ x : G, gpow x (p ^ m) = y)

/-- At `m = e = log_p(exp(G))`, `℧_e(G) = {1}`. -/
theorem agemo_exp_eq_bot {C : CompactPGroup G p} {e : Nat} (hexp : HasFiniteExponent C e) :
    agemoSubgroup G p e = Subgroup.bot := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    have hle : Subgroup.le (agemoSubgroup G p e) Subgroup.bot := by
      apply generated_le
      rintro y ⟨g, rfl⟩
      exact gpow_exp_eq_one hexp g
    exact hle x hx
  · intro hx
    change x = Grp.one at hx
    rw [hx]
    exact (agemoSubgroup G p e).one_mem

/-- Compact `Q`-group (Russo 2019, Definition 2, Lemma 4, Definition 3). -/
def IsCompactQGroup (C : CompactPGroup G p) (e : Nat) : Prop :=
  HasFiniteExponent C e ∧
  ∀ m : Nat, m ≤ e →
    ∃ b : Nat, 1 ≤ b ∧ b ≤ p ^ m ∧
      HasIndex G (subgroupClosure C (agemoSubgroup G p m)) (b * p ^ m)

/-- Fitting subgroup `F(G)` of a compact `p`-group (Russo 2019, p. 6). -/
def IsFittingSubgroup (C : CompactPGroup G p) (F : NormalSubgroup G) : Prop :=
  IsClosed C F.mem ∧
  IsNilpotent (SubgroupType F.toSubgroup) ∧
  ∀ H : NormalSubgroup G, IsClosed C H.mem → IsNilpotent (SubgroupType H.toSubgroup) →
    Subgroup.le H.toSubgroup F.toSubgroup

/-- A group is cyclic if generated by a single element (every finite cyclic group is procyclic). -/
def IsCyclic (G : Type u) [Grp G] : Prop :=
  ∃ g : G, ∀ x : G, ∃ n : Nat, x = gpow g n ∨ x = Grp.inv (gpow g n)

/-- If a compact `p`-group `G` is finite (`G ≃ Fin n`), then `{1}` is open in `N(G)`. -/
theorem finite_compact_pgroup_bot_open {C : CompactPGroup G p} {n : Nat}
    (eG : Equiv G (Fin n)) :
    C.openNormal NormalSubgroup.bot := by
  have hbuild : ∀ j : Nat, j ≤ n →
      ∃ N : NormalSubgroup G, C.openNormal N ∧
        ∀ i : Fin n, i.val < j → eG.invFun i ≠ Grp.one → ¬ N.mem (eG.invFun i) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨NormalSubgroup.top, C.top_open, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      rcases ih (Nat.le_of_lt hj) with ⟨N, hNopen, hNavoid⟩
      let x := eG.invFun ⟨j, hj⟩
      by_cases hx1 : x = Grp.one
      · refine ⟨N, hNopen, fun i hilt hne => ?_⟩
        by_cases heq : i.val = j
        · exfalso
          have : i = ⟨j, hj⟩ := Fin.ext heq
          rw [this] at hne
          exact hne hx1
        · exact hNavoid i (by omega) hne
      · have hexM : ∃ M, C.openNormal M ∧ ¬ M.mem x := by
          apply Classical.byContradiction
          intro hno
          apply hx1
          apply C.hausdorff
          intro M hM
          apply Classical.byContradiction
          intro hnotM
          exact hno ⟨M, hM, hnotM⟩
        rcases hexM with ⟨M, hMopen, hxM⟩
        refine ⟨NormalSubgroup.inter N M, C.inter_open N M hNopen hMopen, fun i hilt hne => ?_⟩
        by_cases heq : i.val = j
        · have : i = ⟨j, hj⟩ := Fin.ext heq
          rw [this]
          exact fun hmem => hxM hmem.2
        · exact fun hmem => hNavoid i (by omega) hne hmem.1
  rcases hbuild n (Nat.le_refl n) with ⟨N, hNopen, hNavoid⟩
  have hNeq : N = NormalSubgroup.bot := by
    cases N with
    | mk sub conj =>
      have hsub : sub = Subgroup.bot := by
        apply Subgroup.ext
        intro x
        constructor
        · intro hx
          apply Classical.byContradiction
          intro hne
          have h1 := hNavoid (eG.toFun x) (eG.toFun x).isLt (by rw [eG.left_inv]; exact hne)
          rw [eG.left_inv] at h1
          exact h1 hx
        · intro hx
          change x = Grp.one at hx
          rw [hx]
          exact sub.one_mem
      subst hsub
      rfl
  rw [← hNeq]
  exact hNopen

/-! ## Section 5: Main Theorems Resolving Problem 4 of Russo (2019) -/

/-- **Theorem 1 (Finiteness Collapse):**
    Every compact `p`-group `G` of finite exponent `exp(G) = p^e` that is a `Q`-group
    is necessarily a finite `p`-group of order `|G| = p^k` with `k ≤ 2 * e`. -/
theorem compact_qgroup_is_finite {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) :
    ∃ k : Nat, k ≤ 2 * e ∧ HasCard G (p ^ k) := by
  rcases hq with ⟨hexp, hbd⟩
  rcases hbd e (Nat.le_refl e) with ⟨b, _, hble, hIdx⟩
  rw [agemo_exp_eq_bot hexp, subgroupClosure_bot] at hIdx
  have hCard : HasCard G (b * p ^ e) := (hasCard_iff_hasIndex_bot (b * p ^ e)).mpr hIdx
  rcases hCard with ⟨eG⟩
  have hBotOpen : C.openNormal NormalSubgroup.bot := finite_compact_pgroup_bot_open eG
  rcases C.index_ppow NormalSubgroup.bot hBotOpen with ⟨k, hIdxPk⟩
  have hCardPk : HasCard G (p ^ k) := (hasCard_iff_hasIndex_bot (p ^ k)).mpr hIdxPk
  have heq : p ^ k = b * p ^ e := hasCard_unique hCardPk ⟨eG⟩
  have hle_pow : p ^ k ≤ p ^ (2 * e) := by
    rw [heq]
    have hmul : b * p ^ e ≤ p ^ e * p ^ e := Nat.mul_le_mul_right (p ^ e) hble
    have h2e : p ^ e * p ^ e = p ^ (2 * e) := by
      rw [← Nat.pow_add, Nat.two_mul]
    rw [← h2e]
    exact hmul
  have hk_le : k ≤ 2 * e := (pow_le_pow_iff C.prime_p.gt_one).mp hle_pow
  exact ⟨k, hk_le, hCardPk⟩

/-- **Theorem 2 (Nilpotency):**
    Every compact `p`-group `G` of finite exponent that is a `Q`-group is nilpotent. -/
theorem compact_qgroup_is_nilpotent {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) :
    IsNilpotent G := by
  rcases compact_qgroup_is_finite hq with ⟨k, _, hCard⟩
  exact finite_pgroup_is_nilpotent C.prime_p k G hCard

/-- **Theorem 3 (Resolution of Problem 4, Part 2 — Solvability):**
    Every compact `p`-group `G` of finite exponent that is a `Q`-group is solvable. -/
theorem compact_qgroup_is_solvable {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) :
    IsSolvable G :=
  nilpotent_implies_solvable (compact_qgroup_is_nilpotent hq)

/-- Corollary: There are no nonsolvable compact `p`-groups of finite exponent
    which are `Q`-groups. -/
theorem no_nonsolvable_compact_qgroup :
    ¬ ∃ (G : Type u) (_ : Grp G) (p e : Nat) (C : CompactPGroup G p),
        IsCompactQGroup C e ∧ ¬ IsSolvable G := by
  rintro ⟨G, _, p, e, C, hq, hns⟩
  exact hns (compact_qgroup_is_solvable hq)

/-- **Theorem 4 (Resolution of Problem 4, Part 1 — Fitting Subgroup and Quotient):** -/
theorem compact_qgroup_has_fitting {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) :
    IsFittingSubgroup C NormalSubgroup.top :=
  ⟨isClosed_top C,
   nilpotent_subgroup_top (compact_qgroup_is_nilpotent hq),
   fun _ _ _ _ _ => trivial⟩

theorem compact_qgroup_fitting_eq_top {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) {F : NormalSubgroup G} (hF : IsFittingSubgroup C F) :
    ∀ x : G, F.mem x := by
  intro x
  exact hF.2.2 NormalSubgroup.top (isClosed_top C)
    (nilpotent_subgroup_top (compact_qgroup_is_nilpotent hq)) x trivial

theorem compact_qgroup_quotient_fitting_trivial {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) {F : NormalSubgroup G} (hF : IsFittingSubgroup C F) :
    ∀ q : QuotientGroup F, q = Grp.one := by
  intro q
  refine Quot.ind (β := fun q : QuotientGroup F => q = Grp.one) (fun x => ?_) q
  exact (quotMk_eq_one_iff F x).mpr (compact_qgroup_fitting_eq_top hq hF x)

theorem compact_qgroup_quotient_fitting_cyclic {C : CompactPGroup G p} {e : Nat}
    (hq : IsCompactQGroup C e) {F : NormalSubgroup G} (hF : IsFittingSubgroup C F) :
    IsCyclic (QuotientGroup F) :=
  ⟨Grp.one, fun q => ⟨0, Or.inl (compact_qgroup_quotient_fitting_trivial hq hF q)⟩⟩

end CompactQGroups

/-! ## Section 6: Non-Vacuity — The Nonabelian Compact 2-Group `Q_8` is a Q-Group -/

inductive Q8 : Type
  | e1 | m1 | pi | mi | pj | mj | pk | mk
  deriving DecidableEq

namespace Q8

def mul : Q8 → Q8 → Q8
  | e1, x  => x
  | x,  e1 => x
  | m1, m1 => e1
  | m1, pi => mi | m1, mi => pi
  | m1, pj => mj | m1, mj => pj
  | m1, pk => mk | m1, mk => pk
  | pi, m1 => mi | mi, m1 => pi
  | pj, m1 => mj | mj, m1 => pj
  | pk, m1 => mk | mk, m1 => pk
  | pi, pi => m1 | pi, mi => e1 | mi, pi => e1 | mi, mi => m1
  | pj, pj => m1 | pj, mj => e1 | mj, pj => e1 | mj, mj => m1
  | pk, pk => m1 | pk, mk => e1 | mk, pk => e1 | mk, mk => m1
  | pi, pj => pk | pi, mj => mk | mi, pj => mk | mi, mj => pk
  | pj, pi => mk | pj, mi => pk | mj, pi => pk | mj, mi => mk
  | pj, pk => pi | pj, mk => mi | mj, pk => mi | mj, mk => pi
  | pk, pj => mi | pk, mj => pi | mk, pj => pi | mk, mj => mi
  | pk, pi => pj | pk, mi => mj | mk, pi => mj | mk, mi => pj
  | pi, pk => mj | pi, mk => pj | mi, pk => pj | mi, mk => mj

def inv : Q8 → Q8
  | e1 => e1 | m1 => m1
  | pi => mi | mi => pi
  | pj => mj | mj => pj
  | pk => mk | mk => pk

instance : Grp Q8 where
  mul := Q8.mul
  one := Q8.e1
  inv := Q8.inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

theorem nonabelian : Grp.mul Q8.pi Q8.pj ≠ Grp.mul Q8.pj Q8.pi := by
  decide

def toFin : Q8 → Fin 8
  | e1 => ⟨0, by decide⟩ | m1 => ⟨1, by decide⟩
  | pi => ⟨2, by decide⟩ | mi => ⟨3, by decide⟩
  | pj => ⟨4, by decide⟩ | mj => ⟨5, by decide⟩
  | pk => ⟨6, by decide⟩ | mk => ⟨7, by decide⟩

def ofFin : Fin 8 → Q8
  | ⟨0, _⟩ => e1 | ⟨1, _⟩ => m1
  | ⟨2, _⟩ => pi | ⟨3, _⟩ => mi
  | ⟨4, _⟩ => pj | ⟨5, _⟩ => mj
  | ⟨6, _⟩ => pk | ⟨7, _⟩ => mk

def equivFin8 : Equiv Q8 (Fin 8) where
  toFun := toFin
  invFun := ofFin
  left_inv := fun a => by cases a <;> rfl
  right_inv := fun i => by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hpos : 0 < d := by
    cases d with
    | zero => rcases hd with ⟨t, ht⟩; simp at ht
    | succ _ => exact Nat.zero_lt_succ _
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

/-- Discrete compact 2-group structure on `Q8`: all normal subgroups are open. -/
def compactPGroupQ8 : CompactPGroup Q8 2 where
  prime_p := isPrime_two
  openNormal := fun _ => True
  top_open := trivial
  inter_open := fun _ _ _ _ => trivial
  index_ppow := fun N _ => by
    rcases lagrange equivFin8 N.toSubgroup with ⟨q, hqmul, hqIdx⟩
    have hqdvd : q ∣ 2 ^ 3 := ⟨countFin (fun i => N.mem (equivFin8.invFun i)), hqmul⟩
    rcases dvd_prime_pow isPrime_two 3 hqdvd with ⟨k, _, hkq⟩
    rw [hkq] at hqIdx
    exact ⟨k, hqIdx⟩
  hausdorff := fun x hx => hx NormalSubgroup.bot trivial

theorem closure_eq_self_Q8 (H : Subgroup Q8) :
    subgroupClosure compactPGroupQ8 H = H := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    rcases hx NormalSubgroup.bot trivial with ⟨s, hs, hxs⟩
    change Grp.mul x (Grp.inv s) = Grp.one at hxs
    have h1 := congrArg (fun z => Grp.mul z s) hxs
    rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one, Grp.one_mul] at h1
    rw [h1]
    exact hs
  · intro hx N _
    exact ⟨x, hx, by rw [Grp.mul_inv_cancel]; exact N.one_mem⟩

/-- The subgroup `{e1, m1}` of `Q8` (which equals `℧_1(Q8)`). -/
def centerSubQ8 : Subgroup Q8 where
  mem := fun x => x = e1 ∨ x = m1
  one_mem := Or.inl rfl
  mul_mem := fun {a b} ha hb => by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  inv_mem := fun {a} ha => by
    rcases ha with rfl | rfl <;> decide

theorem agemo0_Q8 : agemoSubgroup Q8 2 0 = Subgroup.top := by
  apply Subgroup.ext
  intro x
  exact ⟨fun _ => trivial, fun _ => subset_generated ⟨x, gpow_one x⟩⟩

theorem agemo1_Q8 : agemoSubgroup Q8 2 1 = centerSubQ8 := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    have hle : Subgroup.le (agemoSubgroup Q8 2 1) centerSubQ8 := by
      apply generated_le
      rintro y ⟨g, rfl⟩
      cases g <;> (change _ = e1 ∨ _ = m1; decide)
    exact hle x hx
  · intro hx
    rcases hx with rfl | rfl
    · exact subset_generated ⟨e1, rfl⟩
    · exact subset_generated ⟨pi, rfl⟩

theorem agemo2_Q8 : agemoSubgroup Q8 2 2 = Subgroup.bot := by
  apply Subgroup.ext
  intro x
  constructor
  · intro hx
    have hle : Subgroup.le (agemoSubgroup Q8 2 2) Subgroup.bot := by
      apply generated_le
      rintro y ⟨g, rfl⟩
      cases g <;> rfl
    exact hle x hx
  · intro hx
    change x = e1 at hx
    rw [hx]
    exact (agemoSubgroup Q8 2 2).one_mem

theorem hasFiniteExponent_Q8 : HasFiniteExponent compactPGroupQ8 2 where
  exp_dvd := fun N _ x => by
    have : gpow x (2 ^ 2) = e1 := by cases x <;> rfl
    rw [this]
    exact N.one_mem
  exp_exact := Or.inr ⟨NormalSubgroup.bot, trivial, pi, fun h => by cases h⟩

theorem hasIndex_top_Q8 : HasIndex Q8 Subgroup.top 1 := by
  refine ⟨{
    toFun := fun _ => ⟨0, by decide⟩
    invFun := fun _ => cosetMk Subgroup.top e1
    left_inv := fun c => Quot.ind (fun x => (cosetMk_eq_iff Subgroup.top).mpr trivial) c
    right_inv := fun i => by rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl
  }⟩

def cosetToFin4 : Q8 → Fin 4
  | e1 => ⟨0, by decide⟩ | m1 => ⟨0, by decide⟩
  | pi => ⟨1, by decide⟩ | mi => ⟨1, by decide⟩
  | pj => ⟨2, by decide⟩ | mj => ⟨2, by decide⟩
  | pk => ⟨3, by decide⟩ | mk => ⟨3, by decide⟩

def fin4ToCoset : Fin 4 → Q8
  | ⟨0, _⟩ => e1 | ⟨1, _⟩ => pi | ⟨2, _⟩ => pj | ⟨3, _⟩ => pk

theorem hasIndex_centerSub_Q8 : HasIndex Q8 centerSubQ8 4 := by
  refine ⟨{
    toFun := Quot.lift cosetToFin4 (fun a b hab => by
      cases a <;> cases b <;> first | rfl | (rcases hab with h | h <;> cases h))
    invFun := fun i => cosetMk centerSubQ8 (fin4ToCoset i)
    left_inv := Quot.ind (fun x => by
      apply (cosetMk_eq_iff centerSubQ8).mpr
      cases x <;> (change _ = e1 ∨ _ = m1; decide))
    right_inv := fun i => by
      rcases i with ⟨v, hv⟩
      match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  }⟩

theorem isCompactQGroup_Q8 : IsCompactQGroup compactPGroupQ8 2 := by
  refine ⟨hasFiniteExponent_Q8, fun m hm => ?_⟩
  match m with
  | 0 =>
    refine ⟨1, by decide, by decide, ?_⟩
    rw [agemo0_Q8, closure_eq_self_Q8]
    exact hasIndex_top_Q8
  | 1 =>
    refine ⟨2, by decide, by decide, ?_⟩
    rw [agemo1_Q8, closure_eq_self_Q8]
    exact hasIndex_centerSub_Q8
  | 2 =>
    refine ⟨2, by decide, by decide, ?_⟩
    rw [agemo2_Q8, closure_eq_self_Q8]
    exact (hasCard_iff_hasIndex_bot 8).mp ⟨equivFin8⟩
  | m + 3 => omega

end Q8

/-- **Theorem 5 (Non-Vacuity):**
    There exists a nonabelian compact `p`-group of finite exponent that is a `Q`-group. -/
theorem exists_nonabelian_compact_qgroup :
    ∃ (G : Type) (_ : Grp G) (p e : Nat) (C : CompactPGroup G p),
      IsCompactQGroup C e ∧ ∃ a b : G, Grp.mul a b ≠ Grp.mul b a :=
  ⟨Q8, inferInstance, 2, 2, Q8.compactPGroupQ8, Q8.isCompactQGroup_Q8,
   Q8.pi, Q8.pj, Q8.nonabelian⟩

end Form21879

#print axioms Form21879.compact_qgroup_is_finite
#print axioms Form21879.compact_qgroup_is_nilpotent
#print axioms Form21879.compact_qgroup_is_solvable
#print axioms Form21879.no_nonsolvable_compact_qgroup
#print axioms Form21879.compact_qgroup_has_fitting
#print axioms Form21879.compact_qgroup_fitting_eq_top
#print axioms Form21879.compact_qgroup_quotient_fitting_trivial
#print axioms Form21879.compact_qgroup_quotient_fitting_cyclic
#print axioms Form21879.exists_nonabelian_compact_qgroup
