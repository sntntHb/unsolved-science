/-
  Resolution of Szegedy's Conjecture on Hypercubes and Forest-Gluing Reflection Complexes
  (Balázs Szegedy, "An information theoretic approach to Sidorenko's conjecture",
   arXiv:1406.6738v3, Section 8: "We conjecture that in high enough dimension they
   [hypercubes] are not in R and thus the class of thick graphs is bigger then R.")

  We prove in pure Lean 4 (v4.36.0, Init-only):
  1. For every n ≥ 4, the n-dimensional hypercube Q_n is NOT in R.
  2. Q_1, Q_2, Q_3 ARE in R (establishing the exact threshold: Q_n ∈ R ↔ n ≤ 3 for n ≥ 1).
  3. For every n ≥ 1, Q_n IS a thick graph.
  4. Every graph in R is thick, and therefore R is a strict subclass of Thick.
-/

namespace SzegedyHypercube

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Finite Simple Graphs, Isomorphisms, and Forests -/

structure SimpleGraph (m : Nat) where
  adj : Fin m → Fin m → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

structure GraphIso {m k : Nat} (G : SimpleGraph m) (H : SimpleGraph k) where
  toFun : Fin m → Fin k
  invFun : Fin k → Fin m
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, G.adj u v ↔ H.adj (toFun u) (toFun v)

def GraphIso.refl {m : Nat} (G : SimpleGraph m) : GraphIso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_adj _ _ := Iff.rfl

def GraphIso.symm {m k : Nat} {G : SimpleGraph m} {H : SimpleGraph k}
    (e : GraphIso G H) : GraphIso H G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_adj u v := by
    have h := e.map_adj (e.invFun u) (e.invFun v)
    rw [e.right_inv, e.right_inv] at h
    exact h.symm

def GraphIso.trans {m k l : Nat} {G : SimpleGraph m} {H : SimpleGraph k} {K : SimpleGraph l}
    (e₁ : GraphIso G H) (e₂ : GraphIso H K) : GraphIso G K where
  toFun u := e₂.toFun (e₁.toFun u)
  invFun w := e₁.invFun (e₂.invFun w)
  left_inv u := by simp [e₂.left_inv, e₁.left_inv]
  right_inv w := by simp [e₁.right_inv, e₂.right_inv]
  map_adj u v := (e₁.map_adj u v).trans (e₂.map_adj (e₁.toFun u) (e₁.toFun v))

theorem GraphIso.toFun_inj {m k : Nat} {G : SimpleGraph m} {H : SimpleGraph k}
    (e : GraphIso G H) {u v : Fin m} (h : e.toFun u = e.toFun v) : u = v := by
  have := congrArg e.invFun h
  simpa [e.left_inv] using this

/-- A simple cycle of length k ≥ 3 inside a vertex subset X. -/
def HasCycleIn {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop) : Prop :=
  ∃ (k : Nat) (hk : k ≥ 3) (c : Fin k → Fin m),
    (∀ i, X (c i)) ∧
    (∀ i j, c i = c j → i = j) ∧
    (∀ i : Fin k, G.adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))

/-- A subset X spans a forest in G iff G[X] contains no simple cycle of length ≥ 3. -/
def IsForest {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop) : Prop :=
  ¬ HasCycleIn G X

theorem IsForest.subset {m : Nat} {G : SimpleGraph m} {X Y : Fin m → Prop}
    (hY : IsForest G Y) (hsub : ∀ v, X v → Y v) : IsForest G X := by
  intro ⟨k, hk, c, hcX, hinj, hadj⟩
  exact hY ⟨k, hk, c, fun i => hsub _ (hcX i), hinj, hadj⟩

/-- Auxiliary: an injective function `Fin L → Fin m` implies `L ≤ m` (pigeonhole). -/
private theorem fin_inj_le : ∀ {L m : Nat} (f : Fin L → Fin m),
    (∀ i j, f i = f j → i = j) → L ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | L + 1, m + 1, f, hinj => by
    let last : Fin (m + 1) := f ⟨L, Nat.lt_succ_self L⟩
    let g : Fin L → Fin m := fun i =>
      let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if h : v.val < last.val then
        ⟨v.val, by omega⟩
      else
        ⟨v.val - 1, by
          have hne : v ≠ last := fun heq => by
            have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨L, Nat.lt_succ_self L⟩ heq
            exact Nat.ne_of_lt i.isLt (congrArg Fin.val this)
          have hgt : v.val > last.val := by
            have : v.val ≠ last.val := fun hv => hne (Fin.ext hv)
            omega
          omega⟩
    have hginj : ∀ i j : Fin L, g i = g j → i = j := by
      intro i j hij
      have hfi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ last.val := fun hv => by
        have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨L, Nat.lt_succ_self L⟩ (Fin.ext hv)
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val this)
      have hfj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ last.val := fun hv => by
        have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨L, Nat.lt_succ_self L⟩ (Fin.ext hv)
        exact Nat.ne_of_lt j.isLt (congrArg Fin.val this)
      have hval : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                  (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
        dsimp only [g] at hij
        split at hij <;> split at hij <;> simp only [Fin.mk.injEq] at hij <;> omega
      have hfin : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (L + 1)) =
                  ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        hinj _ _ (Fin.ext hval)
      exact Fin.ext (Fin.mk.inj hfin)
    exact Nat.succ_le_succ (fin_inj_le g hginj)

/-- A simple path of length L inside X. -/
private def IsSimplePath {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop) (L : Nat) : Prop :=
  ∃ p : Fin L → Fin m,
    (∀ i, X (p i)) ∧
    (∀ i j, p i = p j → i = j) ∧
    (∀ (i : Nat) (hi : i + 1 < L), G.adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))

/-- Find the largest L ≤ bound satisfying a predicate P (classical). -/
private theorem exists_max_nat (P : Nat → Prop) (bound : Nat)
    (h0 : ∃ n, n ≤ bound ∧ P n) :
    ∃ L, L ≤ bound ∧ P L ∧ ∀ k, L < k → k ≤ bound → ¬ P k := by
  induction bound with
  | zero =>
    rcases h0 with ⟨n, hn, hPn⟩
    have : n = 0 := by omega
    subst this
    exact ⟨0, Nat.le_refl 0, hPn, fun k hk1 hk2 => by omega⟩
  | succ b ih =>
    by_cases htop : P (b + 1)
    · exact ⟨b + 1, Nat.le_refl _, htop, fun k hk1 hk2 => by omega⟩
    · have hprev : ∃ n, n ≤ b ∧ P n := by
        rcases h0 with ⟨n, hn, hPn⟩
        have : n ≠ b + 1 := fun heq => htop (heq ▸ hPn)
        exact ⟨n, by omega, hPn⟩
      rcases ih hprev with ⟨L, hLb, hPL, hmax⟩
      refine ⟨L, by omega, hPL, fun k hk1 hk2 => ?_⟩
      by_cases hkb : k = b + 1
      · subst hkb; exact htop
      · exact hmax k hk1 (by omega)

/-- Every nonempty finite induced subgraph of minimum degree ≥ 2 contains a simple cycle. -/
theorem exists_cycle_of_min_deg_ge_two {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop)
    (hne : ∃ x, X x)
    (hdeg : ∀ x, X x → ∃ y z, X y ∧ X z ∧ y ≠ z ∧ G.adj x y ∧ G.adj x z) :
    HasCycleIn G X := by
  have hex1 : ∃ L, L ≤ m ∧ IsSimplePath G X L := by
    rcases hne with ⟨x, hx⟩
    have hm : 1 ≤ m := by have := x.isLt; omega
    refine ⟨1, hm, fun _ => x, fun _ => hx, ?_, fun i hi => by omega⟩
    intro i j _; exact Fin.ext (by omega)
  rcases exists_max_nat (IsSimplePath G X) m hex1 with ⟨L, hLm, ⟨p, hpX, hpinj, hpadj⟩, hmax⟩
  have hLpos : 1 ≤ L := by
    by_cases h0 : L = 0
    · subst h0
      rcases hne with ⟨x, hx⟩
      have hm : 1 ≤ m := by have := x.isLt; omega
      exact absurd ⟨fun _ => x, fun _ => hx, fun i j _ => Fin.ext (by omega), fun i hi => by omega⟩
        (hmax 1 Nat.zero_lt_one hm)
    · omega
  -- Any neighbor w ∈ X of p(L-1) must already appear in p
  have hmem : ∀ w, X w → G.adj (p ⟨L - 1, by omega⟩) w → ∃ j : Fin L, p j = w := by
    intro w hw hadj
    apply Classical.byContradiction
    intro hnot
    let p' : Fin (L + 1) → Fin m := fun i =>
      if h : i.val < L then p ⟨i.val, h⟩ else w
    have hp'X : ∀ i, X (p' i) := by
      intro i; dsimp only [p']; split
      · exact hpX _
      · exact hw
    have hp'inj : ∀ i j, p' i = p' j → i = j := by
      intro i j hij
      dsimp only [p'] at hij
      split at hij <;> split at hij
      · have hfin := hpinj ⟨i.val, ‹_›⟩ ⟨j.val, ‹_›⟩ hij
        exact Fin.ext (Fin.mk.inj hfin)
      · exact False.elim (hnot ⟨⟨i.val, ‹_›⟩, hij⟩)
      · exact False.elim (hnot ⟨⟨j.val, ‹_›⟩, hij.symm⟩)
      · exact Fin.ext (by omega)
    have hp'adj : ∀ (i : Nat) (hi : i + 1 < L + 1), G.adj (p' ⟨i, by omega⟩) (p' ⟨i + 1, hi⟩) := by
      intro i hi
      dsimp only [p']
      by_cases h1 : i + 1 < L
      · have h0 : i < L := by omega
        simp only [h0, h1, dite_true]
        exact hpadj i h1
      · have h0 : i < L := by omega
        have heq : i = L - 1 := by omega
        simp only [h0, h1, dite_true, dite_false]
        have : (⟨i, h0⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext heq
        rw [this]
        exact hadj
    have hL1m : L + 1 ≤ m := fin_inj_le p' hp'inj
    exact hmax (L + 1) (Nat.lt_succ_self L) hL1m ⟨p', hp'X, hp'inj, hp'adj⟩
  rcases hdeg (p ⟨L - 1, by omega⟩) (hpX ⟨L - 1, by omega⟩) with ⟨y, z, hyX, hzX, hyz, hadjy, hadjz⟩
  rcases hmem y hyX hadjy with ⟨jy, hjy⟩
  rcases hmem z hzX hadjz with ⟨jz, hjz⟩
  have hjy_ne_last : jy.val ≠ L - 1 := fun heq => by
    have : jy = ⟨L - 1, by omega⟩ := Fin.ext heq
    rw [this] at hjy
    exact G.loopless _ (hjy ▸ hadjy)
  have hjz_ne_last : jz.val ≠ L - 1 := fun heq => by
    have : jz = ⟨L - 1, by omega⟩ := Fin.ext heq
    rw [this] at hjz
    exact G.loopless _ (hjz ▸ hadjz)
  have hjyz : jy.val ≠ jz.val := fun heq =>
    hyz (hjy.symm.trans (congrArg p (Fin.ext heq) |>.trans hjz))
  have hex_j : ∃ j : Fin L, j.val + 2 < L ∧ G.adj (p ⟨L - 1, by omega⟩) (p j) := by
    by_cases h1 : jy.val + 2 < L
    · exact ⟨jy, h1, hjy.symm ▸ hadjy⟩
    · refine ⟨jz, ?_, hjz.symm ▸ hadjz⟩
      omega
  rcases hex_j with ⟨j, hj, hadj_back⟩
  refine ⟨L - j.val, by omega, fun t => p ⟨j.val + t.val, by omega⟩, ?_, ?_, ?_⟩
  · intro t; exact hpX _
  · intro t₁ t₂ ht
    have hfin := hpinj _ _ ht
    have hval : j.val + t₁.val = j.val + t₂.val := congrArg Fin.val hfin
    exact Fin.ext (by omega)
  · intro t
    dsimp only
    by_cases hlast : t.val + 1 < L - j.val
    · have hmod : (t.val + 1) % (L - j.val) = t.val + 1 := Nat.mod_eq_of_lt hlast
      have hidx : (⟨j.val + (t.val + 1) % (L - j.val), by omega⟩ : Fin L) =
                  ⟨j.val + t.val + 1, by omega⟩ := Fin.ext (by simp [hmod, Nat.add_assoc])
      rw [hidx]
      exact hpadj (j.val + t.val) (by omega)
    · have htval : t.val + 1 = L - j.val := by omega
      have hmod : (t.val + 1) % (L - j.val) = 0 := by rw [htval]; exact Nat.mod_self _
      have h1 : (⟨j.val + t.val, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by simp; omega)
      have h2 : (⟨j.val + (t.val + 1) % (L - j.val), by omega⟩ : Fin L) = j :=
        Fin.ext (by simp [hmod])
      rw [h1, h2]
      exact hadj_back

/-! ## Section 2: The n-Dimensional Hypercube Q_n -/

abbrev BoolVec (n : Nat) := Fin n → Bool

def flipBit {n : Nat} (u : BoolVec n) (i : Fin n) : BoolVec n :=
  fun j => if j = i then !u j else u j

theorem flipBit_self {n : Nat} (u : BoolVec n) (i : Fin n) :
    flipBit (flipBit u i) i = u := by
  funext j
  dsimp only [flipBit]
  by_cases h : j = i <;> simp [h]

theorem flipBit_ne {n : Nat} (u : BoolVec n) (i : Fin n) :
    flipBit u i ≠ u := by
  intro h
  have hi := congrFun h i
  simp [flipBit] at hi

theorem flipBit_inj {n : Nat} (u : BoolVec n) {i j : Fin n}
    (h : flipBit u i = flipBit u j) : i = j := by
  apply Classical.byContradiction
  intro hne
  have hi := congrFun h i
  simp [flipBit, hne] at hi

theorem flipBit_comm {n : Nat} (u : BoolVec n) (i j : Fin n) :
    flipBit (flipBit u i) j = flipBit (flipBit u j) i := by
  funext k
  dsimp only [flipBit]
  by_cases h1 : k = i <;> by_cases h2 : k = j
  · subst h1; subst h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

def cubeAdj {n : Nat} (u v : BoolVec n) : Prop :=
  ∃ i : Fin n, flipBit u i = v

theorem cubeAdj_symm {n : Nat} {u v : BoolVec n} (h : cubeAdj u v) : cubeAdj v u := by
  rcases h with ⟨i, rfl⟩
  exact ⟨i, flipBit_self u i⟩

theorem cubeAdj_loopless {n : Nat} (u : BoolVec n) : ¬ cubeAdj u u := by
  rintro ⟨i, hi⟩
  exact flipBit_ne u i hi

/-- Canonical bijection between `BoolVec n` and `Fin (2 ^ n)`. -/
def encodeBoolVec : ∀ {n : Nat}, BoolVec n → Fin (2 ^ n)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 1, u =>
    let rest := encodeBoolVec (fun i : Fin n => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let bit := if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0
    ⟨rest.val + bit * 2 ^ n, by
      have hr := rest.isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      dsimp only [bit]
      cases u ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega⟩

def decodeBoolVec : ∀ {n : Nat}, Fin (2 ^ n) → BoolVec n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, x =>
    let lo : Fin (2 ^ n) := ⟨x.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    let prev := decodeBoolVec lo
    fun i =>
      if h : i.val < n then prev ⟨i.val, h⟩
      else x.val / 2 ^ n == 1

theorem decode_encode : ∀ {n : Nat} (u : BoolVec n), decodeBoolVec (encodeBoolVec u) = u
  | 0, u => by funext i; exact Fin.elim0 i
  | n + 1, u => by
    funext i
    dsimp only [decodeBoolVec, encodeBoolVec]
    have hrest := (encodeBoolVec (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).isLt
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    by_cases hi : i.val < n
    · simp only [hi, dite_true]
      have hmod : ((encodeBoolVec (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val +
                   (if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) * 2 ^ n) % 2 ^ n =
                  (encodeBoolVec (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrest]
      have hfin : (⟨_, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) =
                  encodeBoolVec (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
        Fin.ext hmod
      rw [hfin, decode_encode]
    · simp only [hi, dite_false]
      have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; have := i.isLt; omega)
      rw [hieq]
      have hdiv : ((encodeBoolVec (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val +
                   (if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) * 2 ^ n) / 2 ^ n =
                  if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrest, Nat.zero_add]
      rw [hdiv]
      cases u ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem encode_decode : ∀ {n : Nat} (x : Fin (2 ^ n)), encodeBoolVec (decodeBoolVec x) = x
  | 0, x => Fin.ext (by have := x.isLt; simp at this; omega)
  | n + 1, x => by
    apply Fin.ext
    dsimp only [encodeBoolVec, decodeBoolVec]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hsub : (fun i : Fin n =>
        if h : i.val < n then decodeBoolVec ⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩ ⟨i.val, h⟩
        else (x.val / 2 ^ n == 1)) = decodeBoolVec ⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩ := by
      funext i
      simp [i.isLt]
    rw [hsub, encode_decode]
    have hnotlt : ¬ (n < n) := Nat.lt_irrefl n
    simp only [hnotlt, dite_false]
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hxlt : x.val < 2 ^ n * 2 := hpow ▸ x.isLt
    have hdiv_lt : x.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ n) 2 ▸ hxlt)
    have hdm : x.val % 2 ^ n + 2 ^ n * (x.val / 2 ^ n) = x.val := Nat.mod_add_div x.val (2 ^ n)
    have hcases : x.val / 2 ^ n = 0 ∨ x.val / 2 ^ n = 1 := by
      cases hq : x.val / 2 ^ n with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr rfl
        | succ _ => rw [hq] at hdiv_lt; omega
    rcases hcases with h0 | h1
    · rw [h0] at hdm ⊢; simp at hdm ⊢; exact hdm
    · rw [h1] at hdm ⊢; simp at hdm ⊢; omega

/-- The n-dimensional hypercube graph Q_n on `Fin (2 ^ n)`. -/
def Hypercube (n : Nat) : SimpleGraph (2 ^ n) where
  adj u v := cubeAdj (decodeBoolVec u) (decodeBoolVec v)
  symm _ _ h := cubeAdj_symm h
  loopless u := cubeAdj_loopless (decodeBoolVec u)

/-- Key property 1 of Q_n: any two distinct vertices have at most 2 common neighbors. -/
theorem cube_common_neighbors_le_two {n : Nat} {u v : BoolVec n} (huv : u ≠ v) :
    ∃ a b : Fin n, ∀ i : Fin n, cubeAdj (flipBit u i) v → i = a ∨ i = b := by
  by_cases hex : ∃ i : Fin n, cubeAdj (flipBit u i) v
  · rcases hex with ⟨i₀, j₀, h0⟩
    refine ⟨i₀, j₀, fun i ⟨j, h⟩ => ?_⟩
    have hij₀ : i₀ ≠ j₀ := by
      intro heq; subst heq; rw [flipBit_self] at h0; exact huv h0
    have hij : i ≠ j := by
      intro heq; subst heq; rw [flipBit_self] at h; exact huv h
    have hvi : v i = !u i := by
      have := congrFun h i
      dsimp only [flipBit] at this
      simp only [hij, ite_false, ite_true] at this
      exact this.symm
    apply Classical.byContradiction
    intro hnot
    have hi1 : i ≠ i₀ := fun heq => hnot (Or.inl heq)
    have hi2 : i ≠ j₀ := fun heq => hnot (Or.inr heq)
    have hvi' : v i = u i := by
      have := congrFun h0 i
      dsimp only [flipBit] at this
      simp only [hi1, hi2, ite_false] at this
      exact this.symm
    rw [hvi'] at hvi
    cases h : u i <;> rw [h] at hvi <;> simp at hvi
  · by_cases hn : n = 0
    · subst hn
      exact False.elim (huv (funext fun i => Fin.elim0 i))
    · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun i hi => False.elim (hex ⟨i, hi⟩)⟩

/-- Key property 2 of Q_n: connectivity (any proper nonempty subset has a boundary edge). -/
private theorem cube_boundary_aux : ∀ {n : Nat} (k : Nat) (B : BoolVec n → Prop)
    (u v : BoolVec n), B u → ¬ B v →
    (∀ i : Fin n, i.val ≥ k → u i = v i) →
    ∃ x : BoolVec n, ∃ i : Fin n, B x ∧ ¬ B (flipBit x i)
  | _, 0, _, u, v, hu, hv, hall => by
    have : u = v := funext fun i => hall i (Nat.zero_le _)
    exact False.elim (hv (this ▸ hu))
  | n, k + 1, B, u, v, hu, hv, hall => by
    by_cases hk : k < n
    · let idx : Fin n := ⟨k, hk⟩
      by_cases heq : u idx = v idx
      · exact cube_boundary_aux k B u v hu hv (fun i hi => by
          by_cases hki : i.val = k
          · have : i = idx := Fin.ext hki
            rw [this]; exact heq
          · exact hall i (by omega))
      · let u' := flipBit u idx
        by_cases hu' : B u'
        · refine cube_boundary_aux k B u' v hu' hv (fun i hi => ?_)
          by_cases hki : i.val = k
          · have : i = idx := Fin.ext hki
            rw [this]
            dsimp only [u', flipBit]
            simp only [ite_true]
            cases h1 : u idx <;> cases h2 : v idx <;> simp_all
          · dsimp only [u', flipBit]
            have hne : i ≠ idx := fun h => hki (congrArg Fin.val h)
            simp [hne]
            exact hall i (by omega)
        · exact ⟨u, idx, hu, hu'⟩
    · exact cube_boundary_aux k B u v hu hv (fun i hi => by omega)

theorem cube_has_boundary {n : Nat} (B : BoolVec n → Prop)
    (hB : ∃ u, B u) (hnotB : ∃ v, ¬ B v) :
    ∃ u : BoolVec n, ∃ i : Fin n, B u ∧ ¬ B (flipBit u i) := by
  rcases hB with ⟨u, hu⟩
  rcases hnotB with ⟨v, hv⟩
  exact cube_boundary_aux n B u v hu hv (fun i hi => False.elim (Nat.not_lt_of_ge hi i.isLt))

/-- Counting helper: cardinality of a predicate on `Fin n` (classical). -/
noncomputable def countFin : ∀ {n : Nat}, (Fin n → Prop) → Nat
  | 0, _ => 0
  | n + 1, P =>
    countFin (fun i : Fin n => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    if P ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

theorem countFin_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    countFin P ≤ countFin Q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    dsimp only [countFin]
    have h1 := ih (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
    · have hq : Q ⟨n, Nat.lt_succ_self n⟩ := h _ hp
      simp [hp, hq]; omega
    · by_cases hq : Q ⟨n, Nat.lt_succ_self n⟩ <;> simp [hp, hq] <;> omega

theorem countFin_disjoint_add {n : Nat} (P Q : Fin n → Prop)
    (hdisj : ∀ i, ¬ (P i ∧ Q i)) :
    countFin (fun i => P i ∨ Q i) = countFin P + countFin Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [countFin]
    rw [ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => hdisj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
    · have hnq : ¬ Q ⟨n, Nat.lt_succ_self n⟩ := fun hq => hdisj _ ⟨hp, hq⟩
      simp [hp, hnq]; omega
    · by_cases hq : Q ⟨n, Nat.lt_succ_self n⟩ <;> simp [hp, hq] <;> omega

theorem countFin_univ (n : Nat) : countFin (fun _ : Fin n => True) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countFin, ih]

theorem countFin_false (n : Nat) : countFin (fun _ : Fin n => False) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countFin, ih]

theorem countFin_le_univ {n : Nat} (P : Fin n → Prop) : countFin P ≤ n := by
  have h1 := countFin_mono (P := P) (Q := fun _ : Fin n => True) (fun _ _ => trivial)
  rw [countFin_univ] at h1
  exact h1

theorem countFin_compl {n : Nat} (P : Fin n → Prop) :
    countFin P + countFin (fun i => ¬ P i) = n := by
  rw [← countFin_disjoint_add P (fun i => ¬ P i) (fun i ⟨h1, h2⟩ => h2 h1)]
  have h1 : countFin (fun i => P i ∨ ¬ P i) ≤ n := countFin_le_univ _
  have h2 : countFin (fun _ : Fin n => True) ≤ countFin (fun i => P i ∨ ¬ P i) :=
    countFin_mono (fun i _ => Classical.em (P i))
  rw [countFin_univ] at h2
  omega

theorem countFin_singleton {n : Nat} (c : Fin n) :
    countFin (fun i : Fin n => i = c) = 1 := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ m ih =>
    dsimp only [countFin]
    by_cases hc : c.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ c := fun h => by
        have hv : m = c.val := congrArg Fin.val h; omega
      have heq : (fun i : Fin m => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = c) =
                 (fun i : Fin m => i = ⟨c.val, hc⟩) := by
        funext i; exact propext ⟨fun h => Fin.ext (show i.val = c.val from congrArg Fin.val h),
                                 fun h => Fin.ext (show i.val = c.val from congrArg Fin.val h)⟩
      rw [heq, ih ⟨c.val, hc⟩]
      simp [hne]
    · have hle0 := countFin_mono (P := fun i : Fin m => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = c)
        (Q := fun _ : Fin m => False) (fun i hi => by have hv : i.val = c.val := congrArg Fin.val hi; omega)
      rw [countFin_false] at hle0
      have h0 : countFin (fun i : Fin m => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = c) = 0 := by omega
      have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = c := Fin.ext (by simp; have := c.isLt; omega)
      rw [h0]; simp [heq]

theorem countFin_le_two {n : Nat} {P : Fin n → Prop} (a b : Fin n)
    (h : ∀ i, P i → i = a ∨ i = b) : countFin P ≤ 2 := by
  have hsub : countFin P ≤ countFin (fun i => i = a ∨ i = b) := countFin_mono h
  by_cases hab : a = b
  · subst hab
    have h1 : countFin (fun i => i = a ∨ i = a) ≤ countFin (fun i => i = a) :=
      countFin_mono (fun i hi => hi.elim id id)
    rw [countFin_singleton] at h1
    omega
  · rw [countFin_disjoint_add (fun i => i = a) (fun i => i = b)
        (fun i ⟨h1, h2⟩ => hab (h1.symm.trans h2)),
        countFin_singleton, countFin_singleton] at hsub
    omega

theorem countFin_ge_two_exists_pair {n : Nat} {P : Fin n → Prop} (h : countFin P ≥ 2) :
    ∃ i j : Fin n, i ≠ j ∧ P i ∧ P j := by
  apply Classical.byContradiction
  intro hnot
  by_cases hex : ∃ a : Fin n, P a
  · rcases hex with ⟨a, ha⟩
    have hall : ∀ i, P i → i = a := fun i hi => by
      apply Classical.byContradiction
      intro hne
      exact hnot ⟨i, a, hne, hi, ha⟩
    have hle := countFin_mono hall
    rw [countFin_singleton] at hle
    omega
  · have hle0 := countFin_mono (P := P) (Q := fun _ : Fin n => False) (fun i hi => hex ⟨i, hi⟩)
    rw [countFin_false] at hle0
    omega

private theorem countFin_le_of_inj_gen : ∀ {m₁ m₂ : Nat} (P : Fin m₁ → Prop) (Q : Fin m₂ → Prop)
    (f : Fin m₁ → Fin m₂),
    (∀ i, P i → Q (f i)) → (∀ i j, P i → P j → f i = f j → i = j) →
    countFin P ≤ countFin Q
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | k + 1, m₂, P, Q, f, hmap, hinj => by
    dsimp only [countFin]
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    by_cases hp : P last
    · have hite : (if P ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr (fun h => absurd hp h)
      rw [hite]
      let q₀ := f last
      have hq₀ : Q q₀ := hmap last hp
      let Q' : Fin m₂ → Prop := fun y => Q y ∧ y ≠ q₀
      have hdisj : ∀ y, ¬ (Q' y ∧ y = q₀) := fun y ⟨⟨_, hne⟩, heq⟩ => hne heq
      have heqQ : countFin Q = countFin (fun y => Q' y ∨ y = q₀) := by
        have h1 := countFin_mono (P := Q) (Q := fun y => Q' y ∨ y = q₀) (fun y hy => by
          by_cases h : y = q₀
          · exact Or.inr h
          · exact Or.inl ⟨hy, h⟩)
        have h2 := countFin_mono (P := fun y => Q' y ∨ y = q₀) (Q := Q) (fun y hy => by
          rcases hy with ⟨hQy, _⟩ | rfl
          · exact hQy
          · exact hq₀)
        omega
      rw [heqQ, countFin_disjoint_add Q' (fun y => y = q₀) hdisj, countFin_singleton]
      have hprev := countFin_le_of_inj_gen
        (fun i : Fin k => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) Q'
        (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => ⟨hmap _ hi, fun hfeq => by
          have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last hi hp hfeq
          exact Nat.ne_of_lt i.isLt (Fin.mk.inj this)⟩)
        (fun i j hi hj hfeq => Fin.ext (Fin.mk.inj (hinj _ _ hi hj hfeq)))
      omega
    · have hite : (if P ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr (fun h => absurd h hp)
      rw [hite, Nat.add_zero]
      exact countFin_le_of_inj_gen
        (fun i : Fin k => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) Q
        (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => hmap _ hi)
        (fun i j hi hj hfeq => Fin.ext (Fin.mk.inj (hinj _ _ hi hj hfeq)))

theorem countFin_le_of_inj {n : Nat} {P Q : Fin n → Prop}
    (f : Fin n → Fin n)
    (hmap : ∀ i, P i → Q (f i))
    (hinj : ∀ i j, P i → P j → f i = f j → i = j) :
    countFin P ≤ countFin Q :=
  countFin_le_of_inj_gen P Q f hmap hinj

/-! ## Section 3: b-Hypergraphs, Reflection Complexes, C, and R (Szegedy Defs 4.1, 4.3, 5.2) -/

structure BHypergraph (m : Nat) where
  E : (Fin m → Prop) → Prop
  B : (Fin m → Prop) → (Fin m → Prop) → Prop
  B_symm : ∀ A₁ A₂, B A₁ A₂ → B A₂ A₁

def imgSet {m m' : Nat} (f : Fin m → Fin m') (S : Fin m → Prop) : Fin m' → Prop :=
  fun w => ∃ v, S v ∧ f v = w

def unionSet {m : Nat} (A B : Fin m → Prop) : Fin m → Prop :=
  fun w => A w ∨ B w

def pairSet {m : Nat} (u v : Fin m) : Fin m → Prop :=
  fun w => w = u ∨ w = v

theorem pairSet_symm {m : Nat} (u v : Fin m) : pairSet u v = pairSet v u := by
  funext w; exact propext ⟨fun h => h.symm, fun h => h.symm⟩

/-- Definition 4.3: Frame F(M) of a b-hypergraph M (edges of size 2). -/
def BHypergraph.frame {m : Nat} (M : BHypergraph m) : SimpleGraph m where
  adj u v := u ≠ v ∧ M.E (pairSet u v)
  symm u v := fun ⟨hne, hE⟩ => ⟨hne.symm, pairSet_symm u v ▸ hE⟩
  loopless _ := fun ⟨hne, _⟩ => hne rfl

/-- Trivial reflection complex M_0 on {0, 1} with E_0 = {{0, 1}}, B_0 = ∅. -/
def trivialRC : BHypergraph 2 where
  E S := S = fun _ => True
  B _ _ := False
  B_symm _ _ h := h

/-- Exact reflection step M' = r_{L, X}(M) (Szegedy, Section 4, pp. 6-7). -/
def IsReflectionStep {m m' : Nat} (M : BHypergraph m) (L X : Fin m → Prop)
    (M' : BHypergraph m') : Prop :=
  M.E L ∧
  (∀ v, X v → L v) ∧
  ∃ (τ₁ τ₂ : Fin m → Fin m'),
    (∀ u v, τ₁ u = τ₁ v → u = v) ∧
    (∀ u v, L u → L v → τ₂ u = τ₂ v → u = v) ∧
    (∀ u v, L v → (τ₁ u = τ₂ v ↔ u = v ∧ X u)) ∧
    (∀ w : Fin m', (∃ u, τ₁ u = w) ∨ (∃ v, L v ∧ τ₂ v = w)) ∧
    (∀ S : Fin m' → Prop, M'.E S ↔
      (∃ K, M.E K ∧ S = imgSet τ₁ K) ∨
      (∃ K, M.E K ∧ (∀ v, K v → L v) ∧ S = imgSet τ₂ K) ∨
      (∃ K₁ K₂, M.E K₁ ∧ M.E K₂ ∧ (∀ v, K₂ v → L v) ∧
                (∀ v, X v → K₁ v) ∧ (∀ v, X v → K₂ v) ∧
                S = unionSet (imgSet τ₁ K₁) (imgSet τ₂ K₂))) ∧
    (∀ A₁ A₂ : Fin m' → Prop, M'.B A₁ A₂ ↔
      (∃ P₁ P₂, M.B P₁ P₂ ∧ A₁ = imgSet τ₁ P₁ ∧ A₂ = imgSet τ₁ P₂) ∨
      (∃ P₁ P₂, M.B P₁ P₂ ∧ (∀ v, P₁ v → L v) ∧ (∀ v, P₂ v → L v) ∧
                A₁ = imgSet τ₂ P₁ ∧ A₂ = imgSet τ₂ P₂) ∨
      (∃ K₁ K₂, M.E K₁ ∧ M.E K₂ ∧ (∀ v, K₂ v → L v) ∧
                (∀ v, X v → K₁ v) ∧ (∀ v, X v → K₂ v) ∧
                ((A₁ = imgSet τ₁ K₁ ∧ A₂ = imgSet τ₂ K₂) ∨
                 (A₁ = imgSet τ₂ K₂ ∧ A₂ = imgSet τ₁ K₁))))

/-- Definition 4.1: Reflection complexes. -/
inductive IsReflectionComplex : ∀ {m : Nat}, BHypergraph m → Prop
  | trivial : IsReflectionComplex trivialRC
  | step {m m' : Nat} {M : BHypergraph m} {M' : BHypergraph m'}
      {L X : Fin m → Prop} :
      IsReflectionComplex M →
      IsReflectionStep M L X M' →
      IsReflectionComplex M'

/-- Definition 5.2: Reflection complexes C built via forest-gluing steps. -/
inductive InClassC : ∀ {m : Nat}, BHypergraph m → Prop
  | trivial : InClassC trivialRC
  | step {m m' : Nat} {M : BHypergraph m} {M' : BHypergraph m'}
      {L X : Fin m → Prop} :
      InClassC M →
      IsReflectionStep M L X M' →
      IsForest M.frame X →
      InClassC M'

theorem InClassC.toReflectionComplex {m : Nat} {M : BHypergraph m} (h : InClassC M) :
    IsReflectionComplex M := by
  induction h with
  | trivial => exact IsReflectionComplex.trivial
  | step _ hstep _ ih => exact IsReflectionComplex.step ih hstep

/-- Definition 5.2: The graph class R (frames of reflection complexes in C). -/
def InClassR {m : Nat} (G : SimpleGraph m) : Prop :=
  ∃ (k : Nat) (M : BHypergraph k), InClassC M ∧ Nonempty (GraphIso G M.frame)

/-- Every edge of a reflection complex has at least 2 distinct vertices. -/
theorem rc_edge_ge_two {m : Nat} {M : BHypergraph m} (hM : IsReflectionComplex M) :
    ∀ K, M.E K → ∃ u v, u ≠ v ∧ K u ∧ K v := by
  induction hM with
  | trivial =>
    intro K hK
    dsimp only [trivialRC] at hK
    subst hK
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, trivial, trivial⟩
  | step hprev hstep ih =>
    rcases hstep with ⟨_, _, τ₁, τ₂, hτ₁, hτ₂, _, _, hE', _⟩
    intro S hS
    rw [hE'] at hS
    rcases hS with ⟨K, hK, rfl⟩ | ⟨K, hK, hKL, rfl⟩ | ⟨K₁, K₂, hK₁, _, _, _, _, rfl⟩
    · rcases ih K hK with ⟨u, v, huv, hu, hv⟩
      exact ⟨τ₁ u, τ₁ v, fun h => huv (hτ₁ u v h), ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rcases ih K hK with ⟨u, v, huv, hu, hv⟩
      exact ⟨τ₂ u, τ₂ v, fun h => huv (hτ₂ u v (hKL u hu) (hKL v hv) h), ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rcases ih K₁ hK₁ with ⟨u, v, huv, hu, hv⟩
      exact ⟨τ₁ u, τ₁ v, fun h => huv (hτ₁ u v h), Or.inl ⟨u, hu, rfl⟩, Or.inl ⟨v, hv, rfl⟩⟩

/-- Lemma 4.2 (frun): Edges of the frame of r_{L, X}(M) come solely from first-type edges. -/
theorem frame_reflection_step {m m' : Nat} {M : BHypergraph m} {M' : BHypergraph m'}
    {L X : Fin m → Prop} (hM : IsReflectionComplex M)
    {τ₁ τ₂ : Fin m → Fin m'}
    (hτ₁ : ∀ u v, τ₁ u = τ₁ v → u = v)
    (hτ₂ : ∀ u v, L u → L v → τ₂ u = τ₂ v → u = v)
    (hE' : ∀ S : Fin m' → Prop, M'.E S ↔
      (∃ K, M.E K ∧ S = imgSet τ₁ K) ∨
      (∃ K, M.E K ∧ (∀ v, K v → L v) ∧ S = imgSet τ₂ K) ∨
      (∃ K₁ K₂, M.E K₁ ∧ M.E K₂ ∧ (∀ v, K₂ v → L v) ∧
                (∀ v, X v → K₁ v) ∧ (∀ v, X v → K₂ v) ∧
                S = unionSet (imgSet τ₁ K₁) (imgSet τ₂ K₂))) :
    ∀ a b : Fin m', M'.frame.adj a b ↔
      (∃ u v, M.frame.adj u v ∧ a = τ₁ u ∧ b = τ₁ v) ∨
      (∃ u v, M.frame.adj u v ∧ L u ∧ L v ∧ a = τ₂ u ∧ b = τ₂ v) := by
  intro a b
  constructor
  · rintro ⟨hab, hEab⟩
    rw [hE'] at hEab
    rcases hEab with ⟨K, hK, hEq⟩ | ⟨K, hK, hKL, hEq⟩ | ⟨K₁, K₂, hK₁, _, _, _, _, hEq⟩
    · have ha : imgSet τ₁ K a := by rw [← hEq]; exact Or.inl rfl
      have hb : imgSet τ₁ K b := by rw [← hEq]; exact Or.inr rfl
      rcases ha with ⟨u, huK, rfl⟩
      rcases hb with ⟨v, hvK, rfl⟩
      left
      refine ⟨u, v, ⟨fun h => hab (congrArg τ₁ h), ?_⟩, rfl, rfl⟩
      have hKeq : K = pairSet u v := by
        funext x
        apply propext
        constructor
        · intro hx
          have : pairSet (τ₁ u) (τ₁ v) (τ₁ x) := by rw [hEq]; exact ⟨x, hx, rfl⟩
          rcases this with h1 | h2
          · exact Or.inl (hτ₁ x u h1)
          · exact Or.inr (hτ₁ x v h2)
        · rintro (rfl | rfl)
          · exact huK
          · exact hvK
      rw [← hKeq]; exact hK
    · have ha : imgSet τ₂ K a := by rw [← hEq]; exact Or.inl rfl
      have hb : imgSet τ₂ K b := by rw [← hEq]; exact Or.inr rfl
      rcases ha with ⟨u, huK, rfl⟩
      rcases hb with ⟨v, hvK, rfl⟩
      right
      refine ⟨u, v, ⟨fun h => hab (congrArg τ₂ h), ?_⟩, hKL u huK, hKL v hvK, rfl, rfl⟩
      have hKeq : K = pairSet u v := by
        funext x
        apply propext
        constructor
        · intro hx
          have : pairSet (τ₂ u) (τ₂ v) (τ₂ x) := by rw [hEq]; exact ⟨x, hx, rfl⟩
          rcases this with h1 | h2
          · exact Or.inl (hτ₂ x u (hKL x hx) (hKL u huK) h1)
          · exact Or.inr (hτ₂ x v (hKL x hx) (hKL v hvK) h2)
        · rintro (rfl | rfl)
          · exact huK
          · exact hvK
      rw [← hKeq]; exact hK
    · rcases rc_edge_ge_two hM K₁ hK₁ with ⟨u, v, huv, huK₁, hvK₁⟩
      have hu_in : pairSet a b (τ₁ u) := by rw [hEq]; exact Or.inl ⟨u, huK₁, rfl⟩
      have hv_in : pairSet a b (τ₁ v) := by rw [hEq]; exact Or.inl ⟨v, hvK₁, rfl⟩
      have hne_img : τ₁ u ≠ τ₁ v := fun h => huv (hτ₁ u v h)
      have hK₁eq : K₁ = pairSet u v := by
        funext x
        apply propext
        constructor
        · intro hx
          have hx_in : pairSet a b (τ₁ x) := by rw [hEq]; exact Or.inl ⟨x, hx, rfl⟩
          rcases hu_in with hua | hub <;> rcases hv_in with hva | hvb
          · exact False.elim (hne_img (hua.trans hva.symm))
          · rcases hx_in with hxa | hxb
            · exact Or.inl (hτ₁ x u (hxa.trans hua.symm))
            · exact Or.inr (hτ₁ x v (hxb.trans hvb.symm))
          · rcases hx_in with hxa | hxb
            · exact Or.inr (hτ₁ x v (hxa.trans hva.symm))
            · exact Or.inl (hτ₁ x u (hxb.trans hub.symm))
          · exact False.elim (hne_img (hub.trans hvb.symm))
        · rintro (rfl | rfl)
          · exact huK₁
          · exact hvK₁
      left
      rcases hu_in with hua | hub <;> rcases hv_in with hva | hvb
      · exact False.elim (hne_img (hua.trans hva.symm))
      · exact ⟨u, v, ⟨huv, hK₁eq ▸ hK₁⟩, hua.symm, hvb.symm⟩
      · exact ⟨v, u, ⟨huv.symm, pairSet_symm u v ▸ (hK₁eq ▸ hK₁)⟩, hva.symm, hub.symm⟩
      · exact False.elim (hne_img (hub.trans hvb.symm))
  · rintro (⟨u, v, ⟨huv, hEuv⟩, rfl, rfl⟩ | ⟨u, v, ⟨huv, hEuv⟩, hLu, hLv, rfl, rfl⟩)
    · refine ⟨fun h => huv (hτ₁ u v h), (hE' _).mpr (Or.inl ⟨pairSet u v, hEuv, ?_⟩)⟩
      funext w
      apply propext
      constructor
      · rintro (rfl | rfl)
        · exact ⟨u, Or.inl rfl, rfl⟩
        · exact ⟨v, Or.inr rfl, rfl⟩
      · rintro ⟨x, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · refine ⟨fun h => huv (hτ₂ u v hLu hLv h), (hE' _).mpr (Or.inr (Or.inl ⟨pairSet u v, hEuv, ?_, ?_⟩))⟩
      · intro x hx; rcases hx with rfl | rfl <;> assumption
      · funext w
        apply propext
        constructor
        · rintro (rfl | rfl)
          · exact ⟨u, Or.inl rfl, rfl⟩
          · exact ⟨v, Or.inr rfl, rfl⟩
        · rintro ⟨x, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl

/-- If X = L in a reflection step, the frame does not change (up to isomorphism). -/
private theorem frame_iso_of_X_eq_L {m m' : Nat} {M : BHypergraph m} {M' : BHypergraph m'}
    {L X : Fin m → Prop} (hM : IsReflectionComplex M) (hstep : IsReflectionStep M L X M')
    (hXL : ∀ v, L v → X v) :
    Nonempty (GraphIso M.frame M'.frame) := by
  rcases hstep with ⟨hEL, hsub, τ₁, τ₂, hτ₁, hτ₂, hglue, hsurj, hE', _⟩
  have hτ₁_surj : ∀ w : Fin m', ∃ u : Fin m, τ₁ u = w := by
    intro w
    rcases hsurj w with ⟨u, hu⟩ | ⟨v, hLv, hv⟩
    · exact ⟨u, hu⟩
    · have hXv : X v := hXL v hLv
      have heq : τ₁ v = τ₂ v := (hglue v v hLv).mpr ⟨rfl, hXv⟩
      exact ⟨v, heq.trans hv⟩
  let inv : Fin m' → Fin m := fun w => Classical.choose (hτ₁_surj w)
  have hright : ∀ w, τ₁ (inv w) = w := fun w => Classical.choose_spec (hτ₁_surj w)
  have hleft : ∀ u, inv (τ₁ u) = u := fun u => hτ₁ _ _ (hright (τ₁ u))
  have hfr := frame_reflection_step hM hτ₁ hτ₂ hE'
  refine ⟨⟨τ₁, inv, hleft, hright, fun u v => ?_⟩⟩
  rw [hfr]
  constructor
  · intro hadj; exact Or.inl ⟨u, v, hadj, rfl, rfl⟩
  · rintro (⟨u', v', hadj, hu, hv⟩ | ⟨u', v', hadj, hLu', hLv', hu, hv⟩)
    · rw [hτ₁ u u' hu, hτ₁ v v' hv]; exact hadj
    · have hu' : τ₁ u' = τ₂ u' := (hglue u' u' hLu').mpr ⟨rfl, hXL u' hLu'⟩
      have hv' : τ₁ v' = τ₂ v' := (hglue v' v' hLv').mpr ⟨rfl, hXL v' hLv'⟩
      rw [hτ₁ u u' (hu.trans hu'.symm), hτ₁ v v' (hv.trans hv'.symm)]
      exact hadj

/-- Every M ∈ C with |V(M)| > 2 has a frame isomorphic to the frame of a strict forest-gluing step. -/
private theorem exists_strict_forest_step {m : Nat} {M : BHypergraph m} (hC : InClassC M)
    (hm : m > 2) :
    ∃ (k k' : Nat) (M₁ : BHypergraph k) (M₂ : BHypergraph k') (L X : Fin k → Prop),
      IsReflectionComplex M₁ ∧
      IsReflectionStep M₁ L X M₂ ∧
      IsForest M₁.frame X ∧
      (∃ v, L v ∧ ¬ X v) ∧
      Nonempty (GraphIso M.frame M₂.frame) := by
  induction hC with
  | trivial => omega
  | @step m₁ m₂ M₁ M₂ L X hC₁ hstep hfor ih =>
    by_cases hstrict : ∃ v, L v ∧ ¬ X v
    · exact ⟨m₁, m₂, M₁, M₂, L, X, hC₁.toReflectionComplex, hstep, hfor, hstrict,
             ⟨GraphIso.refl M₂.frame⟩⟩
    · have hXL : ∀ v, L v → X v := fun v hLv => by
        apply Classical.byContradiction
        intro hnX
        exact hstrict ⟨v, hLv, hnX⟩
      rcases frame_iso_of_X_eq_L hC₁.toReflectionComplex hstep hXL with ⟨e⟩
      have hm₁ : m₁ > 2 := by
        have hle1 : m₂ ≤ m₁ := fin_inj_le e.invFun (fun u v h => by
          have := congrArg e.toFun h; simpa [e.right_inv] using this)
        omega
      rcases ih hm₁ with ⟨k, k', N₁, N₂, L', X', hRC, hst, hfo, hstr, ⟨e'⟩⟩
      exact ⟨k, k', N₁, N₂, L', X', hRC, hst, hfo, hstr, ⟨e.symm.trans e'⟩⟩

/-! ## Section 4: Main Theorem 1 — Q_n ∉ R for all n ≥ 4 -/

/--
  Main Theorem 1: For every n ≥ 4, the n-dimensional hypercube Q_n is NOT in R.
-/
theorem hypercube_not_in_R (n : Nat) (hn : n ≥ 4) : ¬ InClassR (Hypercube n) := by
  rintro ⟨m, M, hC, ⟨e₀⟩⟩
  have h2n_gt : 2 ^ n > 2 := by
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  have hm_gt : m > 2 := by
    have hle : 2 ^ n ≤ m := fin_inj_le e₀.toFun (fun u v h => e₀.toFun_inj h)
    omega
  rcases exists_strict_forest_step hC hm_gt with
    ⟨k, k', M₁, M₂, L, X, hRC₁, hstep, hfor, ⟨v₀, hLv₀, hnXv₀⟩, ⟨e₁⟩⟩
  let iso : GraphIso (Hypercube n) M₂.frame := e₀.trans e₁
  rcases hstep with ⟨hEL, hsub, τ₁, τ₂, hτ₁, hτ₂, hglue, hsurj, hE', hB'⟩
  have hfr := frame_reflection_step hRC₁ hτ₁ hτ₂ hE'
  let toM₂ : BoolVec n → Fin k' := fun u => iso.toFun (encodeBoolVec u)
  let ofM₂ : Fin k' → BoolVec n := fun w => decodeBoolVec (iso.invFun w)
  have hto_of : ∀ w, toM₂ (ofM₂ w) = w := fun w => by
    dsimp only [toM₂, ofM₂]; rw [encode_decode, iso.right_inv]
  have hof_to : ∀ u, ofM₂ (toM₂ u) = u := fun u => by
    dsimp only [toM₂, ofM₂]; rw [iso.left_inv, decode_encode]
  have hto_inj : ∀ u v, toM₂ u = toM₂ v → u = v := fun u v h => by
    have := congrArg ofM₂ h; simpa [hof_to] using this
  have hadj_iff : ∀ u v : BoolVec n, cubeAdj u v ↔ M₂.frame.adj (toM₂ u) (toM₂ v) := by
    intro u v
    have h := iso.map_adj (encodeBoolVec u) (encodeBoolVec v)
    dsimp only [Hypercube] at h
    rw [decode_encode, decode_encode] at h
    exact h
  let B : BoolVec n → Prop := fun u => ∃ v, L v ∧ ¬ X v ∧ τ₂ v = toM₂ u
  let B' : BoolVec n → Prop := fun u => ∃ v, L v ∧ ¬ X v ∧ τ₁ v = toM₂ u
  let Xstar : BoolVec n → Prop := fun u => ∃ v, X v ∧ τ₁ v = toM₂ u
  have hB_B' : ∀ u, ¬ (B u ∧ B' u) := by
    rintro u ⟨⟨v₁, hLv₁, hnXv₁, h1⟩, ⟨v₂, _, _, h2⟩⟩
    have hEq : τ₁ v₂ = τ₂ v₁ := h2.trans h1.symm
    have ⟨rfl, hXv₁⟩ := (hglue v₂ v₁ hLv₁).mp hEq
    exact hnXv₁ hXv₁
  have hB_Xstar : ∀ u, ¬ (B u ∧ Xstar u) := by
    rintro u ⟨⟨v₁, hLv₁, hnXv₁, h1⟩, ⟨v₂, hXv₂, h2⟩⟩
    have hEq : τ₁ v₂ = τ₂ v₁ := h2.trans h1.symm
    have ⟨rfl, hXv₁⟩ := (hglue v₂ v₁ hLv₁).mp hEq
    exact hnXv₁ hXv₁
  have hB'_Xstar : ∀ u, ¬ (B' u ∧ Xstar u) := by
    rintro u ⟨⟨v₁, _, hnXv₁, h1⟩, ⟨v₂, hXv₂, h2⟩⟩
    have := hτ₁ v₁ v₂ (h1.trans h2.symm)
    subst this; exact hnXv₁ hXv₂
  have hB_ne : ∃ u, B u := ⟨ofM₂ (τ₂ v₀), v₀, hLv₀, hnXv₀, (hto_of _).symm⟩
  have hnotB_ne : ∃ u, ¬ B u :=
    ⟨ofM₂ (τ₁ v₀), fun hB => hB_B' _ ⟨hB, v₀, hLv₀, hnXv₀, (hto_of _).symm⟩⟩
  let NB : BoolVec n → Prop := fun x => ¬ B x ∧ ∃ i : Fin n, B (flipBit x i)
  have hNB_ne : ∃ x, NB x := by
    rcases cube_has_boundary B hB_ne hnotB_ne with ⟨u, i, huB, hniB⟩
    exact ⟨flipBit u i, hniB, i, by rw [flipBit_self]; exact huB⟩
  have hNB_sub_Xstar : ∀ x, NB x → Xstar x := by
    rintro x ⟨hxnB, i, v, hLv, hnXv, hv⟩
    have hadj : M₂.frame.adj (toM₂ (flipBit x i)) (toM₂ x) :=
      (hadj_iff _ _).mp ⟨i, flipBit_self x i⟩
    rw [hfr] at hadj
    rcases hadj with ⟨a, b, hadj₁, ha, hb⟩ | ⟨a, b, hadj₁, hLa, hLb, ha, hb⟩
    · have : τ₁ a = τ₂ v := ha.symm.trans hv.symm
      have ⟨rfl, hXv⟩ := (hglue a v hLv).mp this
      exact False.elim (hnXv hXv)
    · by_cases hXb : X b
      · exact ⟨b, hXb, ((hglue b b hLb).mpr ⟨rfl, hXb⟩).trans hb.symm⟩
      · exact False.elim (hxnB ⟨b, hLb, hXb, hb.symm⟩)
  let σ : BoolVec n → BoolVec n := fun u =>
    if h : B u then ofM₂ (τ₁ (Classical.choose h)) else u
  have hσ_spec : ∀ u (h : B u), B' (σ u) ∧
      ∀ x, Xstar x → cubeAdj u x → cubeAdj (σ u) x := by
    intro u hBu
    dsimp only [σ]
    simp only [hBu, dite_true]
    let v := Classical.choose hBu
    have hv : L v ∧ ¬ X v ∧ τ₂ v = toM₂ u := Classical.choose_spec hBu
    refine ⟨⟨v, hv.1, hv.2.1, (hto_of _).symm⟩, ?_⟩
    intro x ⟨w, hXw, hw⟩ hadj
    have hM₂adj : M₂.frame.adj (toM₂ u) (toM₂ x) := (hadj_iff u x).mp hadj
    rw [hfr] at hM₂adj
    rcases hM₂adj with ⟨a, b, _, ha, _⟩ | ⟨a, b, hadj₁, hLa, hLb, ha, hb⟩
    · have : τ₁ a = τ₂ v := ha.symm.trans hv.2.2.symm
      have ⟨rfl, hXv⟩ := (hglue a v hv.1).mp this
      exact False.elim (hv.2.1 hXv)
    · have hav : a = v := hτ₂ a v hLa hv.1 (ha.symm.trans hv.2.2.symm)
      have hbw : b = w := by
        have hLw : L w := hsub w hXw
        have : τ₂ w = τ₁ w := ((hglue w w hLw).mpr ⟨rfl, hXw⟩).symm
        exact hτ₂ b w hLb hLw (hb.symm.trans hw.symm |>.trans this.symm)
      rw [hav, hbw] at hadj₁
      exact (hadj_iff _ _).mpr ((hfr _ _).mpr (Or.inl ⟨v, w, hadj₁, hto_of _, hw.symm⟩))
  have hσ_inj : ∀ u₁ u₂, B u₁ → B u₂ → σ u₁ = σ u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    dsimp only [σ] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    have hτeq : τ₁ (Classical.choose h1) = τ₁ (Classical.choose h2) := by
      have := congrArg toM₂ heq; simpa [hto_of] using this
    have hveq : Classical.choose h1 = Classical.choose h2 := hτ₁ _ _ hτeq
    have hs1 := (Classical.choose_spec h1).2.2
    have hs2 := (Classical.choose_spec h2).2.2
    rw [hveq] at hs1
    exact hto_inj u₁ u₂ (hs1.symm.trans hs2)
  -- Step 1: For every v ∈ B, |{i | B (flipBit v i)}| ≥ n - 2
  have hdegB : ∀ v, B v → countFin (fun i : Fin n => B (flipBit v i)) ≥ n - 2 := by
    intro v hBv
    have hσv := hσ_spec v hBv
    have hne : v ≠ σ v := fun heq => hB_B' v ⟨hBv, heq ▸ hσv.1⟩
    rcases cube_common_neighbors_le_two hne with ⟨a, b, hab⟩
    have hcompl_le : countFin (fun i : Fin n => ¬ B (flipBit v i)) ≤ 2 := by
      refine countFin_le_two a b (fun i hni => hab i ?_)
      have hNB : NB (flipBit v i) := ⟨hni, i, by rw [flipBit_self]; exact hBv⟩
      exact cubeAdj_symm (hσv.2 (flipBit v i) (hNB_sub_Xstar _ hNB) ⟨i, rfl⟩)
    have hsum := countFin_compl (fun i : Fin n => B (flipBit v i))
    omega
  -- Step 2: For every x ∈ NB, |N(x) ∩ B| + |N(x) ∩ NB| ≥ n - 1
  have hdeg_BNB : ∀ x, NB x →
      countFin (fun i : Fin n => B (flipBit x i)) +
      countFin (fun i : Fin n => NB (flipBit x i)) ≥ n - 1 := by
    intro x ⟨hxnB, i₀, hBv⟩
    let v := flipBit x i₀
    have hv_deg := hdegB v hBv
    have hsub_j : ∀ j : Fin n, B (flipBit v j) ∨ j = i₀ →
        B (flipBit x j) ∨ NB (flipBit x j) := by
      rintro j (hBvj | rfl)
      · by_cases hBxj : B (flipBit x j)
        · exact Or.inl hBxj
        · refine Or.inr ⟨hBxj, i₀, ?_⟩
          rw [flipBit_comm]; exact hBvj
      · exact Or.inl hBv
    have hdisj_v : ∀ j : Fin n, ¬ (B (flipBit v j) ∧ j = i₀) := by
      rintro j ⟨hBj, rfl⟩
      dsimp only [v] at hBj
      rw [flipBit_self] at hBj
      exact hxnB hBj
    have hdisj_x : ∀ j : Fin n, ¬ (B (flipBit x j) ∧ NB (flipBit x j)) :=
      fun j ⟨h1, h2, _⟩ => h2 h1
    have hle := countFin_mono hsub_j
    rw [countFin_disjoint_add _ _ hdisj_v, countFin_singleton] at hle
    rw [countFin_disjoint_add _ _ hdisj_x] at hle
    omega
  -- Step 3: For every x ∈ NB, |N(x) ∩ B'| ≥ |N(x) ∩ B|
  have hdeg_B'_ge_B : ∀ x, NB x →
      countFin (fun i : Fin n => B (flipBit x i)) ≤
      countFin (fun i : Fin n => B' (flipBit x i)) := by
    intro x hNBx
    have hXstarx : Xstar x := hNB_sub_Xstar x hNBx
    have hstep_adj : ∀ i : Fin n, B (flipBit x i) →
        ∃ j : Fin n, flipBit x j = σ (flipBit x i) ∧ B' (flipBit x j) := by
      intro i hBi
      have hsp := hσ_spec (flipBit x i) hBi
      have hadj : cubeAdj x (σ (flipBit x i)) :=
        cubeAdj_symm (hsp.2 x hXstarx ⟨i, flipBit_self x i⟩)
      rcases hadj with ⟨j, hj⟩
      exact ⟨j, hj, hj ▸ hsp.1⟩
    let f : Fin n → Fin n := fun i =>
      if h : B (flipBit x i) then Classical.choose (hstep_adj i h) else i
    refine countFin_le_of_inj f ?_ ?_
    · intro i hBi
      dsimp only [f]; rw [dite_eq_left hBi]
      exact (Classical.choose_spec (hstep_adj i hBi)).2
    · intro i j hBi hBj hfeq
      dsimp only [f] at hfeq
      rw [dite_eq_left hBi, dite_eq_left hBj] at hfeq
      have hi := (Classical.choose_spec (hstep_adj i hBi)).1
      have hj := (Classical.choose_spec (hstep_adj j hBj)).1
      rw [hfeq] at hi
      have hσeq : σ (flipBit x i) = σ (flipBit x j) := hi.symm.trans hj
      have hflip := hσ_inj _ _ hBi hBj hσeq
      exact flipBit_inj x hflip
  -- Step 4: For every x ∈ NB, |N(x) ∩ NB| ≥ n - 2 ≥ 2
  have hdeg_NB_ge_two : ∀ x, NB x →
      countFin (fun i : Fin n => NB (flipBit x i)) ≥ 2 := by
    intro x hNBx
    have h1 := hdeg_BNB x hNBx
    have h2 := hdeg_B'_ge_B x hNBx
    have hdisj1 : ∀ i : Fin n, ¬ (B (flipBit x i) ∧ B' (flipBit x i)) :=
      fun i => hB_B' (flipBit x i)
    have hdisj2 : ∀ i : Fin n, ¬ ((B (flipBit x i) ∨ B' (flipBit x i)) ∧ NB (flipBit x i)) := by
      rintro i ⟨hBi | hB'i, hNBi⟩
      · exact hNBi.1 hBi
      · exact hB'_Xstar _ ⟨hB'i, hNB_sub_Xstar _ hNBi⟩
    have htot := countFin_le_univ (fun i : Fin n => (B (flipBit x i) ∨ B' (flipBit x i)) ∨ NB (flipBit x i))
    rw [countFin_disjoint_add _ _ hdisj2] at htot
    rw [countFin_disjoint_add _ _ hdisj1] at htot
    omega
  -- Step 5: NB induces a nonempty graph of minimum degree ≥ 2 in Hypercube n, hence has a cycle!
  let NBfin : Fin (2 ^ n) → Prop := fun u => NB (decodeBoolVec u)
  have hcyc_cube : HasCycleIn (Hypercube n) NBfin := by
    refine exists_cycle_of_min_deg_ge_two (Hypercube n) NBfin ?_ ?_
    · rcases hNB_ne with ⟨x, hx⟩
      exact ⟨encodeBoolVec x, by dsimp only [NBfin]; rw [decode_encode]; exact hx⟩
    · intro u hu
      have h2 := hdeg_NB_ge_two (decodeBoolVec u) hu
      rcases countFin_ge_two_exists_pair h2 with ⟨i, j, hij, hi, hj⟩
      refine ⟨encodeBoolVec (flipBit (decodeBoolVec u) i),
              encodeBoolVec (flipBit (decodeBoolVec u) j),
              ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [NBfin]; rw [decode_encode]; exact hi
      · dsimp only [NBfin]; rw [decode_encode]; exact hj
      · intro heq
        have := congrArg decodeBoolVec heq
        rw [decode_encode, decode_encode] at this
        exact hij (flipBit_inj _ this)
      · dsimp only [Hypercube]; rw [decode_encode]; exact ⟨i, rfl⟩
      · dsimp only [Hypercube]; rw [decode_encode]; exact ⟨j, rfl⟩
  -- Transport the cycle from Hypercube n (in NBfin) to M₁.frame (in X), contradicting IsForest M₁.frame X!
  rcases hcyc_cube with ⟨len, hlen, c, hcNB, hcinj, hcadj⟩
  have hcX : ∀ t : Fin len, ∃ v : Fin k, X v ∧ τ₁ v = iso.toFun (c t) := by
    intro t
    have hXst := hNB_sub_Xstar (decodeBoolVec (c t)) (hcNB t)
    rcases hXst with ⟨v, hXv, hv⟩
    refine ⟨v, hXv, ?_⟩
    dsimp only [toM₂] at hv
    rw [encode_decode] at hv
    exact hv
  let c₁ : Fin len → Fin k := fun t => Classical.choose (hcX t)
  have hc₁_X : ∀ t, X (c₁ t) := fun t => (Classical.choose_spec (hcX t)).1
  have hc₁_eq : ∀ t, τ₁ (c₁ t) = iso.toFun (c t) := fun t => (Classical.choose_spec (hcX t)).2
  have hc₁_inj : ∀ t₁ t₂, c₁ t₁ = c₁ t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    have h1 := congrArg τ₁ h
    rw [hc₁_eq, hc₁_eq] at h1
    exact hcinj t₁ t₂ (iso.toFun_inj h1)
  have hc₁_adj : ∀ t : Fin len,
      M₁.frame.adj (c₁ t) (c₁ ⟨(t.val + 1) % len, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    let t' : Fin len := ⟨(t.val + 1) % len, Nat.mod_lt _ (by omega)⟩
    have hadjM₂ : M₂.frame.adj (τ₁ (c₁ t)) (τ₁ (c₁ t')) := by
      rw [hc₁_eq, hc₁_eq]
      exact (iso.map_adj _ _).mp (hcadj t)
    rw [hfr] at hadjM₂
    rcases hadjM₂ with ⟨a, b, hadj₁, ha, hb⟩ | ⟨a, b, hadj₁, hLa, hLb, ha, hb⟩
    · rw [hτ₁ _ _ ha, hτ₁ _ _ hb]; exact hadj₁
    · have ⟨haeq, _⟩ := (hglue (c₁ t) a hLa).mp ha
      have ⟨hbeq, _⟩ := (hglue (c₁ t') b hLb).mp hb
      rw [haeq, hbeq]; exact hadj₁
  exact hfor ⟨len, hlen, c₁, hc₁_X, hc₁_inj, hc₁_adj⟩

/-! ## Section 5: Sharpness — Q_1, Q_2, Q_3 ∈ R -/

/-- Constructive reflection step given explicit embeddings τ₁, τ₂. -/
def mkReflection {m m' : Nat} (M : BHypergraph m) (L X : Fin m → Prop)
    (τ₁ τ₂ : Fin m → Fin m') : BHypergraph m' where
  E S :=
    (∃ K, M.E K ∧ S = imgSet τ₁ K) ∨
    (∃ K, M.E K ∧ (∀ v, K v → L v) ∧ S = imgSet τ₂ K) ∨
    (∃ K₁ K₂, M.E K₁ ∧ M.E K₂ ∧ (∀ v, K₂ v → L v) ∧
              (∀ v, X v → K₁ v) ∧ (∀ v, X v → K₂ v) ∧
              S = unionSet (imgSet τ₁ K₁) (imgSet τ₂ K₂))
  B A₁ A₂ :=
    (∃ P₁ P₂, M.B P₁ P₂ ∧ A₁ = imgSet τ₁ P₁ ∧ A₂ = imgSet τ₁ P₂) ∨
    (∃ P₁ P₂, M.B P₁ P₂ ∧ (∀ v, P₁ v → L v) ∧ (∀ v, P₂ v → L v) ∧
              A₁ = imgSet τ₂ P₁ ∧ A₂ = imgSet τ₂ P₂) ∨
    (∃ K₁ K₂, M.E K₁ ∧ M.E K₂ ∧ (∀ v, K₂ v → L v) ∧
              (∀ v, X v → K₁ v) ∧ (∀ v, X v → K₂ v) ∧
              ((A₁ = imgSet τ₁ K₁ ∧ A₂ = imgSet τ₂ K₂) ∨
               (A₁ = imgSet τ₂ K₂ ∧ A₂ = imgSet τ₁ K₁)))
  B_symm A₁ A₂ h := by
    rcases h with ⟨P₁, P₂, hB, rfl, rfl⟩ | ⟨P₁, P₂, hB, h1, h2, rfl, rfl⟩ |
                  ⟨K₁, K₂, h1, h2, h3, h4, h5, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨P₂, P₁, M.B_symm _ _ hB, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨P₂, P₁, M.B_symm _ _ hB, h2, h1, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨K₁, K₂, h1, h2, h3, h4, h5, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨K₁, K₂, h1, h2, h3, h4, h5, Or.inl ⟨rfl, rfl⟩⟩)

theorem mkReflection_step {m m' : Nat} (M : BHypergraph m) (L X : Fin m → Prop)
    (τ₁ τ₂ : Fin m → Fin m')
    (hEL : M.E L) (hsub : ∀ v, X v → L v)
    (hτ₁ : ∀ u v, τ₁ u = τ₁ v → u = v)
    (hτ₂ : ∀ u v, L u → L v → τ₂ u = τ₂ v → u = v)
    (hglue : ∀ u v, L v → (τ₁ u = τ₂ v ↔ u = v ∧ X u))
    (hsurj : ∀ w : Fin m', (∃ u, τ₁ u = w) ∨ (∃ v, L v ∧ τ₂ v = w)) :
    IsReflectionStep M L X (mkReflection M L X τ₁ τ₂) :=
  ⟨hEL, hsub, τ₁, τ₂, hτ₁, hτ₂, hglue, hsurj, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Every reflection complex contains its full vertex set as an edge. -/
theorem rc_univ_edge {m : Nat} {M : BHypergraph m} (hM : IsReflectionComplex M) :
    M.E (fun _ => True) := by
  induction hM with
  | trivial => rfl
  | @step m₁ m₂ M₁ M₂ L X hRC₁ hstep ih =>
    rcases hstep with ⟨hEL, hsub, τ₁, τ₂, _, _, _, hsurj, hE', _⟩
    rw [hE']
    right; right
    refine ⟨fun _ => True, L, ih, hEL, fun _ h => h, fun _ _ => trivial, hsub, ?_⟩
    funext w
    apply propext
    constructor
    · intro _
      rcases hsurj w with ⟨u, rfl⟩ | ⟨v, hLv, rfl⟩
      · exact Or.inl ⟨u, trivial, rfl⟩
      · exact Or.inr ⟨v, hLv, rfl⟩
    · intro _; trivial

/-- Any subset of size ≤ 2 spans a forest in any simple graph. -/
private theorem isForest_of_le_two {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop)
    (a b : Fin m) (hX : ∀ v, X v → v = a ∨ v = b) : IsForest G X := by
  rintro ⟨k, hk, c, hcX, hcinj, _⟩
  have h0 := hX (c ⟨0, by omega⟩) (hcX ⟨0, by omega⟩)
  have h1 := hX (c ⟨1, by omega⟩) (hcX ⟨1, by omega⟩)
  have h2 := hX (c ⟨2, by omega⟩) (hcX ⟨2, by omega⟩)
  have h01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := fun h => by
    have hv : 0 = 1 := Fin.mk.inj (hcinj ⟨0, by omega⟩ ⟨1, by omega⟩ h); omega
  have h02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := fun h => by
    have hv : 0 = 2 := Fin.mk.inj (hcinj ⟨0, by omega⟩ ⟨2, by omega⟩ h); omega
  have h12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ := fun h => by
    have hv : 1 = 2 := Fin.mk.inj (hcinj ⟨1, by omega⟩ ⟨2, by omega⟩ h); omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)

/-- Decidable cube adjacency helper for concrete small n. -/
private def cubeAdjBool (n : Nat) (u v : Fin (2 ^ n)) : Bool :=
  let rec loop (k : Nat) : Bool :=
    match k with
    | 0 => false
    | k' + 1 =>
      if h : k' < n then
        let i : Fin n := ⟨k', h⟩
        let eqAll : Bool :=
          let rec chk (j : Nat) : Bool :=
            match j with
            | 0 => true
            | j' + 1 =>
              if hj : j' < n then
                (flipBit (decodeBoolVec u) i ⟨j', hj⟩ == decodeBoolVec v ⟨j', hj⟩) && chk j'
              else chk j'
          chk n
        eqAll || loop k'
      else loop k'
  loop n

private theorem cubeAdjBool_iff (n : Nat) (u v : Fin (2 ^ n)) :
    (Hypercube n).adj u v ↔ cubeAdjBool n u v = true := by
  have hchk : ∀ (i : Fin n) (m : Nat),
      (cubeAdjBool.loop.chk n u v i m = true ↔
        ∀ j : Fin n, j.val < m → flipBit (decodeBoolVec u) i j = decodeBoolVec v j) := by
    intro i m
    induction m with
    | zero =>
      simp only [cubeAdjBool.loop.chk]
      exact ⟨fun _ j hj => by omega, fun _ => trivial⟩
    | succ m' ih =>
      simp only [cubeAdjBool.loop.chk]
      by_cases hm : m' < n
      · simp only [hm, dite_true, Bool.and_eq_true, beq_iff_eq, ih]
        constructor
        · rintro ⟨h1, h2⟩ j hj
          by_cases hjm : j.val < m'
          · exact h2 j hjm
          · have : j = ⟨m', hm⟩ := Fin.ext (by simp; omega)
            rw [this]; exact h1
        · intro hall
          exact ⟨hall ⟨m', hm⟩ (Nat.lt_succ_self m'), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩
      · simp only [hm, dite_false, ih]
        constructor
        · intro h j hj; exact h j (by have := j.isLt; omega)
        · intro h j hj; exact h j (Nat.lt_succ_of_lt hj)
  have hloop : ∀ m : Nat,
      (cubeAdjBool.loop n u v m = true ↔
        ∃ i : Fin n, i.val < m ∧ flipBit (decodeBoolVec u) i = decodeBoolVec v) := by
    intro m
    induction m with
    | zero =>
      simp only [cubeAdjBool.loop]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hi, _⟩ => by omega⟩
    | succ m' ih =>
      simp only [cubeAdjBool.loop]
      by_cases hm : m' < n
      · simp only [hm, dite_true, Bool.or_eq_true, ih, hchk]
        constructor
        · rintro (h1 | ⟨i, hi, heq⟩)
          · exact ⟨⟨m', hm⟩, Nat.lt_succ_self m', funext fun j => h1 j j.isLt⟩
          · exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
        · rintro ⟨i, hi, heq⟩
          by_cases him : i.val < m'
          · exact Or.inr ⟨i, him, heq⟩
          · left
            have : i = ⟨m', hm⟩ := Fin.ext (by simp; omega)
            subst this
            exact fun j _ => congrFun heq j
      · simp only [hm, dite_false, ih]
        constructor
        · rintro ⟨i, hi, heq⟩; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
        · rintro ⟨i, hi, heq⟩; exact ⟨i, by have := i.isLt; omega, heq⟩
  dsimp only [Hypercube, cubeAdj, cubeAdjBool]
  rw [hloop n]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩

private theorem trivialRC_adj_iff (u v : Fin 2) :
    trivialRC.frame.adj u v ↔ (u != v) = true := by
  constructor
  · intro ⟨hne, _⟩; simp [hne]
  · intro hne
    have huv : u ≠ v := by simp at hne; exact hne
    refine ⟨huv, ?_⟩
    funext w; apply propext
    constructor
    · intro _; trivial
    · intro _
      have : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
      exact this u v w huv

/-- Q_1 ∈ R: trivialRC has frame isomorphic to Hypercube 1. -/
theorem hypercube_in_R_one : InClassR (Hypercube 1) := by
  refine ⟨2, trivialRC, InClassC.trivial, ⟨⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩⟩⟩
  intro u v
  rw [cubeAdjBool_iff, trivialRC_adj_iff]
  have hdec : ∀ a b : Fin 2, cubeAdjBool 1 a b = (a != b) := by decide
  rw [hdec u v]; rfl

/-- Explicit C_4 reflection complex rcC4 on Fin 4 (vertices 0-1-2-3-0). -/
private def τ₁_P3 : Fin 2 → Fin 3 := fun i => ⟨i.val, by omega⟩
private def τ₂_P3 : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩

private def rcP3 : BHypergraph 3 :=
  mkReflection trivialRC (fun _ => True) (fun i => i = ⟨1, by omega⟩) τ₁_P3 τ₂_P3

private theorem rcP3_step :
    IsReflectionStep trivialRC (fun _ => True) (fun i => i = ⟨1, by omega⟩) rcP3 := by
  refine mkReflection_step trivialRC _ _ τ₁_P3 τ₂_P3 rfl (fun _ _ => trivial)
    (by decide) (fun u v _ _ => (by decide : ∀ a b : Fin 2, τ₂_P3 a = τ₂_P3 b → a = b) u v)
    (fun u v _ => (by decide : ∀ a b : Fin 2, τ₁_P3 a = τ₂_P3 b ↔ a = b ∧ a = ⟨1, by omega⟩) u v)
    (fun w => by
      have h : ∀ x : Fin 3, (∃ u : Fin 2, τ₁_P3 u = x) ∨ (∃ v : Fin 2, τ₂_P3 v = x) := by decide
      rcases h w with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨v, trivial, hv⟩)

private theorem rcP3_inC : InClassC rcP3 :=
  InClassC.step InClassC.trivial rcP3_step
    (isForest_of_le_two _ _ ⟨1, by omega⟩ ⟨1, by omega⟩ (fun _ h => Or.inl h))

private def τ₁_C4 : Fin 3 → Fin 4 := fun i => ⟨i.val, by omega⟩
private def τ₂_C4 : Fin 3 → Fin 4 := fun i => if i.val = 1 then ⟨3, by omega⟩ else ⟨i.val, by omega⟩

/-- Explicit reflection complex in C whose frame is C_4 (0-1-2-3-0). -/
def rcC4 : BHypergraph 4 :=
  mkReflection rcP3 (fun _ => True) (fun i => i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩) τ₁_C4 τ₂_C4

private theorem rcC4_step :
    IsReflectionStep rcP3 (fun _ => True) (fun i => i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩) rcC4 := by
  refine mkReflection_step rcP3 _ _ τ₁_C4 τ₂_C4
    (rc_univ_edge rcP3_inC.toReflectionComplex) (fun _ _ => trivial)
    (by decide) (fun u v _ _ => (by decide : ∀ a b : Fin 3, τ₂_C4 a = τ₂_C4 b → a = b) u v)
    (fun u v _ => (by decide : ∀ a b : Fin 3, τ₁_C4 a = τ₂_C4 b ↔ a = b ∧ (a = ⟨0, by omega⟩ ∨ a = ⟨2, by omega⟩)) u v)
    (fun w => by
      have h : ∀ x : Fin 4, (∃ u : Fin 3, τ₁_C4 u = x) ∨ (∃ v : Fin 3, τ₂_C4 v = x) := by decide
      rcases h w with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨v, trivial, hv⟩)

theorem rcC4_inC : InClassC rcC4 :=
  InClassC.step rcP3_inC rcC4_step
    (isForest_of_le_two _ _ ⟨0, by omega⟩ ⟨2, by omega⟩ (fun _ h => h))

private def p3AdjBool (a b : Fin 3) : Bool :=
  (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) ||
  (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 1)

private theorem rcP3_adj_iff (a b : Fin 3) :
    rcP3.frame.adj a b ↔ p3AdjBool a b = true := by
  have hfr := frame_reflection_step (M' := rcP3) (L := fun _ => True) (X := fun i => i = ⟨1, by omega⟩)
    IsReflectionComplex.trivial
    (by decide : ∀ u v : Fin 2, τ₁_P3 u = τ₁_P3 v → u = v)
    (fun u v _ _ => (by decide : ∀ a b : Fin 2, τ₂_P3 a = τ₂_P3 b → a = b) u v)
    (fun _ => Iff.rfl) a b
  rw [hfr]
  have h1 : ∀ x y : Fin 3,
      ((∃ u v : Fin 2, (u != v) = true ∧ x = τ₁_P3 u ∧ y = τ₁_P3 v) ∨
       (∃ u v : Fin 2, (u != v) = true ∧ x = τ₂_P3 u ∧ y = τ₂_P3 v)) ↔ p3AdjBool x y = true := by
    decide
  rw [← h1 a b]
  constructor
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, _, _, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (trivialRC_adj_iff u v).mp huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (trivialRC_adj_iff u v).mp huv, rfl, rfl⟩
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (trivialRC_adj_iff u v).mpr huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (trivialRC_adj_iff u v).mpr huv, trivial, trivial, rfl, rfl⟩

private def c4AdjBool (a b : Fin 4) : Bool :=
  (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) ||
  (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 1) ||
  (a.val == 2 && b.val == 3) || (a.val == 3 && b.val == 2) ||
  (a.val == 3 && b.val == 0) || (a.val == 0 && b.val == 3)

theorem rcC4_adj_iff (a b : Fin 4) :
    rcC4.frame.adj a b ↔ c4AdjBool a b = true := by
  have hfr := frame_reflection_step (M' := rcC4) (L := fun _ => True)
    (X := fun i => i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩)
    rcP3_inC.toReflectionComplex
    (by decide : ∀ u v : Fin 3, τ₁_C4 u = τ₁_C4 v → u = v)
    (fun u v _ _ => (by decide : ∀ a b : Fin 3, τ₂_C4 a = τ₂_C4 b → a = b) u v)
    (fun _ => Iff.rfl) a b
  rw [hfr]
  have h1 : ∀ x y : Fin 4,
      ((∃ u v : Fin 3, p3AdjBool u v = true ∧ x = τ₁_C4 u ∧ y = τ₁_C4 v) ∨
       (∃ u v : Fin 3, p3AdjBool u v = true ∧ x = τ₂_C4 u ∧ y = τ₂_C4 v)) ↔ c4AdjBool x y = true := by
    decide
  rw [← h1 a b]
  constructor
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, _, _, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (rcP3_adj_iff u v).mp huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (rcP3_adj_iff u v).mp huv, rfl, rfl⟩
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (rcP3_adj_iff u v).mpr huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (rcP3_adj_iff u v).mpr huv, trivial, trivial, rfl, rfl⟩

/-- Q_2 ∈ R: rcC4 has frame isomorphic to Hypercube 2. -/
theorem hypercube_in_R_two : InClassR (Hypercube 2) := by
  let f : Fin 4 → Fin 4 := fun x =>
    if x.val = 2 then ⟨3, by omega⟩ else if x.val = 3 then ⟨2, by omega⟩ else x
  refine ⟨4, rcC4, rcC4_inC, ⟨⟨f, f, by decide, by decide, ?_⟩⟩⟩
  intro u v
  rw [cubeAdjBool_iff, rcC4_adj_iff]
  have hdec : ∀ a b : Fin 4, cubeAdjBool 2 a b = c4AdjBool (f a) (f b) := by decide
  rw [hdec u v]

/-- Step 3 & 4 toward Q_3 ∈ R: rcHalfQ3 (6 vertices) and rcQ3 (8 vertices). -/
private def τ₁_H3 : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩
private def τ₂_H3 : Fin 4 → Fin 6 := fun i =>
  if i.val = 0 then ⟨4, by omega⟩ else if i.val = 3 then ⟨5, by omega⟩ else ⟨i.val, by omega⟩

private def rcHalfQ3 : BHypergraph 6 :=
  mkReflection rcC4 (fun _ => True) (fun i => i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩) τ₁_H3 τ₂_H3

private theorem rcHalfQ3_step :
    IsReflectionStep rcC4 (fun _ => True)
      (fun i => i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩) rcHalfQ3 := by
  refine mkReflection_step rcC4 _ _ τ₁_H3 τ₂_H3
    (rc_univ_edge rcC4_inC.toReflectionComplex) (fun _ _ => trivial)
    (by decide) (fun u v _ _ => (by decide : ∀ a b : Fin 4, τ₂_H3 a = τ₂_H3 b → a = b) u v)
    (fun u v _ => (by decide : ∀ a b : Fin 4, τ₁_H3 a = τ₂_H3 b ↔ a = b ∧ (a = ⟨1, by omega⟩ ∨ a = ⟨2, by omega⟩)) u v)
    (fun w => by
      have h : ∀ x : Fin 6, (∃ u : Fin 4, τ₁_H3 u = x) ∨ (∃ v : Fin 4, τ₂_H3 v = x) := by decide
      rcases h w with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨v, trivial, hv⟩)

private theorem rcHalfQ3_inC : InClassC rcHalfQ3 :=
  InClassC.step rcC4_inC rcHalfQ3_step
    (isForest_of_le_two _ _ ⟨1, by omega⟩ ⟨2, by omega⟩ (fun _ h => h))

private def halfQ3Adj (a b : Fin 6) : Bool :=
  (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) ||
  (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 1) ||
  (a.val == 2 && b.val == 3) || (a.val == 3 && b.val == 2) ||
  (a.val == 3 && b.val == 0) || (a.val == 0 && b.val == 3) ||
  (a.val == 4 && b.val == 1) || (a.val == 1 && b.val == 4) ||
  (a.val == 2 && b.val == 5) || (a.val == 5 && b.val == 2) ||
  (a.val == 5 && b.val == 4) || (a.val == 4 && b.val == 5)

private theorem rcHalfQ3_adj_iff (a b : Fin 6) :
    rcHalfQ3.frame.adj a b ↔ halfQ3Adj a b = true := by
  have hfr := frame_reflection_step (M' := rcHalfQ3) (L := fun _ => True)
    (X := fun i => i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩)
    rcC4_inC.toReflectionComplex
    (by decide : ∀ u v : Fin 4, τ₁_H3 u = τ₁_H3 v → u = v)
    (fun u v _ _ => (by decide : ∀ a b : Fin 4, τ₂_H3 a = τ₂_H3 b → a = b) u v)
    (fun _ => Iff.rfl) a b
  rw [hfr]
  have h1 : ∀ x y : Fin 6,
      ((∃ u v : Fin 4, c4AdjBool u v = true ∧ x = τ₁_H3 u ∧ y = τ₁_H3 v) ∨
       (∃ u v : Fin 4, c4AdjBool u v = true ∧ x = τ₂_H3 u ∧ y = τ₂_H3 v)) ↔ halfQ3Adj x y = true := by
    decide
  rw [← h1 a b]
  constructor
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, _, _, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (rcC4_adj_iff u v).mp huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (rcC4_adj_iff u v).mp huv, rfl, rfl⟩
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (rcC4_adj_iff u v).mpr huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (rcC4_adj_iff u v).mpr huv, trivial, trivial, rfl, rfl⟩

private def X_Q3_bool (i : Fin 6) : Bool :=
  i.val == 0 || i.val == 3 || i.val == 4 || i.val == 5

private def X_Q3 (i : Fin 6) : Prop := X_Q3_bool i = true

private theorem isForest_X_Q3 : IsForest rcHalfQ3.frame X_Q3 := by
  rintro ⟨k, hk, c, hcX, hcinj, hcadj⟩
  let u0 := c ⟨0, by omega⟩
  let u1 := c ⟨1, by omega⟩
  let u2 := c ⟨2, by omega⟩
  have h01 : halfQ3Adj u0 u1 = true := by
    have h := hcadj ⟨0, by omega⟩
    have hmod : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1, by omega⟩ := Fin.ext hmod
    rw [hidx] at h
    exact (rcHalfQ3_adj_iff u0 u1).mp h
  have h12 : halfQ3Adj u1 u2 = true := by
    have h := hcadj ⟨1, by omega⟩
    have hmod : (1 + 1) % k = 2 := Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨2, by omega⟩ := Fin.ext hmod
    rw [hidx] at h
    exact (rcHalfQ3_adj_iff u1 u2).mp h
  have hne : u0 ≠ u2 := fun h => by
    have hv : 0 = 2 := Fin.mk.inj (hcinj ⟨0, by omega⟩ ⟨2, by omega⟩ h); omega
  have hno_path2 : ∀ a b d : Fin 6,
      X_Q3_bool a = true → X_Q3_bool b = true → X_Q3_bool d = true →
      halfQ3Adj a b = true → halfQ3Adj b d = true → a = d := by decide
  exact hne (hno_path2 u0 u1 u2 (hcX ⟨0, by omega⟩) (hcX ⟨1, by omega⟩) (hcX ⟨2, by omega⟩) h01 h12)

private def τ₁_Q3 : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩
private def τ₂_Q3 : Fin 6 → Fin 8 := fun i =>
  if i.val = 1 then ⟨6, by omega⟩ else if i.val = 2 then ⟨7, by omega⟩ else ⟨i.val, by omega⟩

private def rcQ3 : BHypergraph 8 :=
  mkReflection rcHalfQ3 (fun _ => True) X_Q3 τ₁_Q3 τ₂_Q3

private theorem rcQ3_step :
    IsReflectionStep rcHalfQ3 (fun _ => True) X_Q3 rcQ3 := by
  refine mkReflection_step rcHalfQ3 _ _ τ₁_Q3 τ₂_Q3
    (rc_univ_edge rcHalfQ3_inC.toReflectionComplex) (fun _ _ => trivial)
    (by decide) (fun u v _ _ => (by decide : ∀ a b : Fin 6, τ₂_Q3 a = τ₂_Q3 b → a = b) u v)
    (fun u v _ => (by decide : ∀ a b : Fin 6, τ₁_Q3 a = τ₂_Q3 b ↔ a = b ∧ X_Q3_bool a = true) u v)
    (fun w => by
      have h : ∀ x : Fin 8, (∃ u : Fin 6, τ₁_Q3 u = x) ∨ (∃ v : Fin 6, τ₂_Q3 v = x) := by decide
      rcases h w with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨v, trivial, hv⟩)

private theorem rcQ3_inC : InClassC rcQ3 :=
  InClassC.step rcHalfQ3_inC rcQ3_step isForest_X_Q3

private def q3ToRc : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨6, by omega⟩
  | ⟨5, _⟩ => ⟨7, by omega⟩
  | ⟨6, _⟩ => ⟨4, by omega⟩
  | ⟨7, _⟩ => ⟨5, by omega⟩

private def rcToQ3 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩
  | ⟨4, _⟩ => ⟨6, by omega⟩
  | ⟨5, _⟩ => ⟨7, by omega⟩
  | ⟨6, _⟩ => ⟨4, by omega⟩
  | ⟨7, _⟩ => ⟨5, by omega⟩

private def q3AdjBool (a b : Fin 8) : Bool :=
  let d := (rcToQ3 a).val ^^^ (rcToQ3 b).val
  d == 1 || d == 2 || d == 4

/-- Q_3 ∈ R: rcQ3 has frame isomorphic to Hypercube 3. -/
theorem hypercube_in_R_three : InClassR (Hypercube 3) := by
  have hfr := frame_reflection_step (M' := rcQ3) (L := fun _ => True) (X := X_Q3)
    rcHalfQ3_inC.toReflectionComplex
    (by decide : ∀ u v : Fin 6, τ₁_Q3 u = τ₁_Q3 v → u = v)
    (fun u v _ _ => (by decide : ∀ a b : Fin 6, τ₂_Q3 a = τ₂_Q3 b → a = b) u v)
    (fun _ => Iff.rfl)
  have hrcQ3_adj : ∀ a b : Fin 8, rcQ3.frame.adj a b ↔ q3AdjBool a b = true := by
    intro a b
    rw [hfr]
    have h1 : ∀ x y : Fin 8,
        ((∃ u v : Fin 6, halfQ3Adj u v = true ∧ x = τ₁_Q3 u ∧ y = τ₁_Q3 v) ∨
         (∃ u v : Fin 6, halfQ3Adj u v = true ∧ x = τ₂_Q3 u ∧ y = τ₂_Q3 v)) ↔ q3AdjBool x y = true := by
      decide
    rw [← h1 a b]
    constructor
    · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, _, _, rfl, rfl⟩)
      · exact Or.inl ⟨u, v, (rcHalfQ3_adj_iff u v).mp huv, rfl, rfl⟩
      · exact Or.inr ⟨u, v, (rcHalfQ3_adj_iff u v).mp huv, rfl, rfl⟩
    · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
      · exact Or.inl ⟨u, v, (rcHalfQ3_adj_iff u v).mpr huv, rfl, rfl⟩
      · exact Or.inr ⟨u, v, (rcHalfQ3_adj_iff u v).mpr huv, trivial, trivial, rfl, rfl⟩
  refine ⟨8, rcQ3, rcQ3_inC, ⟨⟨q3ToRc, rcToQ3, by decide, by decide, ?_⟩⟩⟩
  intro u v
  rw [cubeAdjBool_iff, hrcQ3_adj]
  have hdec : ∀ a b : Fin 8, cubeAdjBool 3 a b = q3AdjBool (q3ToRc a) (q3ToRc b) := by decide
  rw [hdec u v]

/-- Exact characterization: for every n ≥ 1, Q_n ∈ R if and only if n ≤ 3. -/
theorem hypercube_in_R_iff (n : Nat) (hn : n ≥ 1) :
    InClassR (Hypercube n) ↔ n ≤ 3 := by
  constructor
  · intro hR
    apply Classical.byContradiction
    intro hgt
    exact hypercube_not_in_R n (by omega) hR
  · intro hle
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact hypercube_in_R_one
    · exact hypercube_in_R_two
    · exact hypercube_in_R_three

/-! ## Section 6: Thick Reflection Complexes and R ⊆ Thick (Szegedy Def 5.1, Thm 5.2) -/

abbrev SetFunc (m : Nat) := (Fin m → Prop) → Int

def emptySet {m : Nat} : Fin m → Prop := fun _ => False
def singletonSet {m : Nat} (v : Fin m) : Fin m → Prop := fun w => w = v
def interSet {m : Nat} (A B : Fin m → Prop) : Fin m → Prop := fun w => A w ∧ B w

noncomputable def indicator {m : Nat} (A : Fin m → Prop) : SetFunc m :=
  fun S => if S = A then 1 else 0

noncomputable def tVec {m : Nat} (A B : Fin m → Prop) : SetFunc m :=
  fun S => indicator (unionSet A B) S - indicator A S - indicator B S + indicator (interSet A B) S

/--
  The cone W_B + Q_U of set functions supported on subsets of U ⊆ Fin m (Szegedy, Sections 4–5):
  - W_B = linear span of {t_{A₁, A₂} | (A₁, A₂) ∈ B, A₁, A₂ ⊆ U}
  - Q_U = ⟨1_∅⟩ + cone({t_{A₁, A₂} | A₁, A₂ ⊆ U} ∪ {1_A | A ⊆ U})
  Any function in `InConeWQ_on B U` is an integer-coefficient element of W_B + Q_U
  (with non-negative coefficients on Q_U), hence automatically lies in the real
  cone W_B(ℝ) + Q_U(ℝ_{≥0}).
-/
inductive InConeWQ_on {m : Nat} (B : (Fin m → Prop) → (Fin m → Prop) → Prop) (U : Fin m → Prop) :
    SetFunc m → Prop
  | zero : InConeWQ_on B U (fun _ => 0)
  | add {f g : SetFunc m} : InConeWQ_on B U f → InConeWQ_on B U g →
      InConeWQ_on B U (fun S => f S + g S)
  | smul_nat (c : Nat) {f : SetFunc m} : InConeWQ_on B U f →
      InConeWQ_on B U (fun S => (c : Int) * f S)
  | of_empty (c : Int) : InConeWQ_on B U (fun S => c * indicator emptySet S)
  | of_ind {A : Fin m → Prop} : (∀ v, A v → U v) → InConeWQ_on B U (indicator A)
  | of_t_pos {A₁ A₂ : Fin m → Prop} : (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) →
      InConeWQ_on B U (tVec A₁ A₂)
  | of_B (c : Int) {A₁ A₂ : Fin m → Prop} : B A₁ A₂ →
      (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) →
      InConeWQ_on B U (fun S => c * tVec A₁ A₂ S)

abbrev InConeWQ {m : Nat} (B : (Fin m → Prop) → (Fin m → Prop) → Prop) : SetFunc m → Prop :=
  InConeWQ_on B (fun _ => True)

theorem InConeWQ_on.mono {m : Nat}
    {B₁ B₂ : (Fin m → Prop) → (Fin m → Prop) → Prop} {U₁ U₂ : Fin m → Prop}
    (hB : ∀ A₁ A₂, (∀ v, A₁ v → U₁ v) → (∀ v, A₂ v → U₁ v) → B₁ A₁ A₂ → B₂ A₁ A₂)
    (hU : ∀ v, U₁ v → U₂ v)
    {f : SetFunc m} (hf : InConeWQ_on B₁ U₁ f) :
    InConeWQ_on B₂ U₂ f := by
  induction hf with
  | zero => exact InConeWQ_on.zero
  | add _ _ ih1 ih2 => exact InConeWQ_on.add ih1 ih2
  | smul_nat c _ ih => exact InConeWQ_on.smul_nat c ih
  | of_empty c => exact InConeWQ_on.of_empty c
  | of_ind hA => exact InConeWQ_on.of_ind (fun v hv => hU v (hA v hv))
  | of_t_pos h1 h2 =>
    exact InConeWQ_on.of_t_pos (fun v hv => hU v (h1 v hv)) (fun v hv => hU v (h2 v hv))
  | of_B c h h1 h2 =>
    exact InConeWQ_on.of_B c (hB _ _ h1 h2 h)
      (fun v hv => hU v (h1 v hv)) (fun v hv => hU v (h2 v hv))

/-- Pushforward of a set function supported on subsets of U along φ : 2^V → 2^{V'}. -/
noncomputable def pushFuncOn {m m' : Nat} (U : Fin m → Prop)
    (φ : (Fin m → Prop) → (Fin m' → Prop)) (f : SetFunc m) : SetFunc m' :=
  fun T => if h : ∃ S, (∀ v, S v → U v) ∧ φ S = T then f (Classical.choose h) else 0

theorem pushFuncOn_apply {m m' : Nat} {U : Fin m → Prop}
    {φ : (Fin m → Prop) → (Fin m' → Prop)}
    (hinj : ∀ S₁ S₂, (∀ v, S₁ v → U v) → (∀ v, S₂ v → U v) → φ S₁ = φ S₂ → S₁ = S₂)
    (f : SetFunc m) {S : Fin m → Prop} (hSU : ∀ v, S v → U v) :
    pushFuncOn U φ f (φ S) = f S := by
  dsimp only [pushFuncOn]
  have hex : ∃ S', (∀ v, S' v → U v) ∧ φ S' = φ S := ⟨S, hSU, rfl⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  exact congrArg f (hinj _ _ hspec.1 hSU hspec.2)

theorem pushFuncOn_indicator {m m' : Nat} {U : Fin m → Prop}
    {φ : (Fin m → Prop) → (Fin m' → Prop)}
    (hinj : ∀ S₁ S₂, (∀ v, S₁ v → U v) → (∀ v, S₂ v → U v) → φ S₁ = φ S₂ → S₁ = S₂)
    {A : Fin m → Prop} (hAU : ∀ v, A v → U v) :
    pushFuncOn U φ (indicator A) = indicator (φ A) := by
  funext T
  dsimp only [pushFuncOn, indicator]
  by_cases h : ∃ S, (∀ v, S v → U v) ∧ φ S = T
  · simp only [h, dite_true]
    have hspec := Classical.choose_spec h
    by_cases hEq : Classical.choose h = A
    · have hT : T = φ A := hspec.2.symm.trans (congrArg φ hEq)
      rw [ite_eq_left_iff.mpr (fun hn => absurd hEq hn), ite_eq_left_iff.mpr (fun hn => absurd hT hn)]
    · have hT : T ≠ φ A := fun ht => hEq (hinj _ _ hspec.1 hAU (hspec.2.trans ht))
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn hEq), ite_eq_right_iff.mpr (fun hn => absurd hn hT)]
  · simp only [h, dite_false]
    have hT : T ≠ φ A := fun ht => h ⟨A, hAU, ht.symm⟩
    simp [hT]

theorem pushFuncOn_add {m m' : Nat} (U : Fin m → Prop)
    (φ : (Fin m → Prop) → (Fin m' → Prop)) (f g : SetFunc m) :
    pushFuncOn U φ (fun S => f S + g S) = fun T => pushFuncOn U φ f T + pushFuncOn U φ g T := by
  funext T
  dsimp only [pushFuncOn]
  by_cases h : ∃ S, (∀ v, S v → U v) ∧ φ S = T
  · simp only [h, dite_true]
  · simp only [h, dite_false]; omega

theorem pushFuncOn_mul {m m' : Nat} (U : Fin m → Prop)
    (φ : (Fin m → Prop) → (Fin m' → Prop)) (c : Int) (f : SetFunc m) :
    pushFuncOn U φ (fun S => c * f S) = fun T => c * pushFuncOn U φ f T := by
  funext T
  dsimp only [pushFuncOn]
  by_cases h : ∃ S, (∀ v, S v → U v) ∧ φ S = T
  · simp only [h, dite_true]
  · simp only [h, dite_false]; simp

theorem pushFuncOn_tVec {m m' : Nat} {U : Fin m → Prop}
    {φ : (Fin m → Prop) → (Fin m' → Prop)}
    (hinj : ∀ S₁ S₂, (∀ v, S₁ v → U v) → (∀ v, S₂ v → U v) → φ S₁ = φ S₂ → S₁ = S₂)
    (hunion : ∀ A₁ A₂, (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) →
      φ (unionSet A₁ A₂) = unionSet (φ A₁) (φ A₂))
    (hinter : ∀ A₁ A₂, (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) →
      φ (interSet A₁ A₂) = interSet (φ A₁) (φ A₂))
    {A₁ A₂ : Fin m → Prop} (h1 : ∀ v, A₁ v → U v) (h2 : ∀ v, A₂ v → U v) :
    pushFuncOn U φ (tVec A₁ A₂) = tVec (φ A₁) (φ A₂) := by
  funext T
  have hsub : ∀ f₁ f₂ : SetFunc m,
      pushFuncOn U φ (fun S => f₁ S - f₂ S) T = pushFuncOn U φ f₁ T - pushFuncOn U φ f₂ T := by
    intro f₁ f₂; dsimp only [pushFuncOn]
    by_cases h : ∃ S, (∀ v, S v → U v) ∧ φ S = T
    · simp only [h, dite_true]
    · simp only [h, dite_false]; omega
  have hU : ∀ v, unionSet A₁ A₂ v → U v := fun v hv => hv.elim (h1 v) (h2 v)
  have hI : ∀ v, interSet A₁ A₂ v → U v := fun v hv => h1 v hv.1
  change pushFuncOn U φ (fun S => (indicator (unionSet A₁ A₂) S - indicator A₁ S - indicator A₂ S) +
    indicator (interSet A₁ A₂) S) T = _
  rw [pushFuncOn_add]
  dsimp only
  rw [hsub, hsub,
      pushFuncOn_indicator hinj hU, pushFuncOn_indicator hinj h1,
      pushFuncOn_indicator hinj h2, pushFuncOn_indicator hinj hI,
      hunion A₁ A₂ h1 h2, hinter A₁ A₂ h1 h2]
  rfl

theorem InConeWQ_on.pushforward {m m' : Nat}
    {B : (Fin m → Prop) → (Fin m → Prop) → Prop} {U : Fin m → Prop}
    {B' : (Fin m' → Prop) → (Fin m' → Prop) → Prop} {U' : Fin m' → Prop}
    (φ : (Fin m → Prop) → (Fin m' → Prop))
    (hinj : ∀ S₁ S₂, (∀ v, S₁ v → U v) → (∀ v, S₂ v → U v) → φ S₁ = φ S₂ → S₁ = S₂)
    (hmapU : ∀ S, (∀ v, S v → U v) → ∀ w, φ S w → U' w)
    (hempty : φ emptySet = emptySet)
    (hunion : ∀ A₁ A₂, (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) →
      φ (unionSet A₁ A₂) = unionSet (φ A₁) (φ A₂))
    (hinter : ∀ A₁ A₂, (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) →
      φ (interSet A₁ A₂) = interSet (φ A₁) (φ A₂))
    (hB : ∀ A₁ A₂, (∀ v, A₁ v → U v) → (∀ v, A₂ v → U v) → B A₁ A₂ → B' (φ A₁) (φ A₂))
    {f : SetFunc m} (hf : InConeWQ_on B U f) :
    InConeWQ_on B' U' (pushFuncOn U φ f) := by
  induction hf with
  | zero =>
    have : pushFuncOn U φ (fun _ => 0) = fun _ => 0 := by
      funext T; dsimp only [pushFuncOn]; split <;> rfl
    rw [this]; exact InConeWQ_on.zero
  | add _ _ ih1 ih2 =>
    rw [pushFuncOn_add]; exact InConeWQ_on.add ih1 ih2
  | smul_nat c _ ih =>
    rw [pushFuncOn_mul]; exact InConeWQ_on.smul_nat c ih
  | of_empty c =>
    have heq : pushFuncOn U φ (fun S => c * indicator emptySet S) =
               fun T => c * indicator emptySet T := by
      rw [pushFuncOn_mul, pushFuncOn_indicator hinj (A := emptySet) (fun _ h => False.elim h), hempty]
    rw [heq]; exact InConeWQ_on.of_empty c
  | of_ind hA =>
    rw [pushFuncOn_indicator hinj hA]
    exact InConeWQ_on.of_ind (hmapU _ hA)
  | of_t_pos h1 h2 =>
    rw [pushFuncOn_tVec hinj hunion hinter h1 h2]
    exact InConeWQ_on.of_t_pos (hmapU _ h1) (hmapU _ h2)
  | @of_B c A₁ A₂ h h1 h2 =>
    have heq : pushFuncOn U φ (fun S => c * tVec A₁ A₂ S) = fun T => c * tVec (φ A₁) (φ A₂) T := by
      rw [pushFuncOn_mul, pushFuncOn_tVec hinj hunion hinter h1 h2]
    rw [heq]; exact InConeWQ_on.of_B c (hB _ _ h1 h2 h) (hmapU _ h1) (hmapU _ h2)

/-- Sum of an Int-valued function on Fin n. -/
def sumFin : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFin]; rw [ih]; omega

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFin_single {n : Nat} (c : Fin n) (val : Int) :
    sumFin (fun i : Fin n => if i = c then val else 0) = val := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ m ih =>
    dsimp only [sumFin]
    by_cases hc : c.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ c := fun h => by
        have hv : m = c.val := congrArg Fin.val h; omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Int.add_zero]
      have heq : (fun i : Fin m => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = c then val else 0) =
                 (fun i : Fin m => if i = ⟨c.val, hc⟩ then val else 0) := by
        funext i
        by_cases h : i = ⟨c.val, hc⟩
        · have h' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = c :=
            Fin.ext (show i.val = c.val from congrArg Fin.val h)
          simp [h]
        · have h' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ c := fun he =>
            h (Fin.ext (show i.val = c.val from congrArg Fin.val he))
          simp [h, h']
      rw [heq, ih ⟨c.val, hc⟩]
    · have hzero : sumFin (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = c then val else 0) = 0 := by
        refine (sumFin_congr fun i => ?_).trans (sumFin_zero m)
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ c := fun h => by
          have hv : i.val = c.val := congrArg Fin.val h; omega
        simp [hne]
      have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = c := Fin.ext (by simp; have := c.isLt; omega)
      rw [hzero, Int.zero_add, ite_eq_left_iff.mpr (fun h => absurd heq h)]

/-- Degree of vertex v in the induced subgraph G[X]. -/
noncomputable def degIn {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop) (v : Fin m) : Nat :=
  countFin (fun u : Fin m => X u ∧ G.adj v u)

/-- Szegedy's set function h_H(X) (Section 5, p. 8). -/
noncomputable def hFunc {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop) : SetFunc m :=
  fun S =>
    - indicator X S
    + sumFin (fun u : Fin m =>
        sumFin (fun v : Fin m =>
          if u.val < v.val ∧ X u ∧ X v ∧ G.adj u v then indicator (pairSet u v) S else 0))
    - sumFin (fun v : Fin m =>
        if X v then ((degIn G X v : Int) - 1) * indicator (singletonSet v) S else 0)

/-- Definition 5.1: A b-hypergraph M is thick if h_{F(M)}(V) ∈ W_B + Q_V. -/
def IsThick {m : Nat} (M : BHypergraph m) : Prop :=
  InConeWQ M.B (hFunc M.frame (fun _ => True))

/-- Definition 5.1: A graph G is thick if it is the frame of a thick reflection complex. -/
def IsThickGraph {m : Nat} (G : SimpleGraph m) : Prop :=
  ∃ (k : Nat) (M : BHypergraph k),
    IsReflectionComplex M ∧ IsThick M ∧ Nonempty (GraphIso G M.frame)

theorem hFunc_empty {m : Nat} (G : SimpleGraph m) :
    hFunc G emptySet = fun S => - indicator emptySet S := by
  funext S
  dsimp only [hFunc]
  have h1 : sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
      if u.val < v.val ∧ emptySet u ∧ emptySet v ∧ G.adj u v then indicator (pairSet u v) S else 0)) = 0 := by
    refine (sumFin_congr fun u => (sumFin_congr fun v => ?_).trans (sumFin_zero m)).trans (sumFin_zero m)
    simp [emptySet]
  have h2 : sumFin (fun v : Fin m =>
      if emptySet v then ((degIn G emptySet v : Int) - 1) * indicator (singletonSet v) S else 0) = 0 := by
    refine (sumFin_congr fun v => ?_).trans (sumFin_zero m)
    simp [emptySet]
  rw [h1, h2]; omega

theorem hFunc_singleton {m : Nat} (G : SimpleGraph m) (v : Fin m) :
    hFunc G (singletonSet v) = fun _ => 0 := by
  funext S
  dsimp only [hFunc]
  have h1 : sumFin (fun a : Fin m => sumFin (fun b : Fin m =>
      if a.val < b.val ∧ singletonSet v a ∧ singletonSet v b ∧ G.adj a b
      then indicator (pairSet a b) S else 0)) = 0 := by
    refine (sumFin_congr fun a => (sumFin_congr fun b => ?_).trans (sumFin_zero m)).trans (sumFin_zero m)
    have hnot : ¬ (a.val < b.val ∧ singletonSet v a ∧ singletonSet v b ∧ G.adj a b) := by
      rintro ⟨hlt, rfl, rfl, _⟩; exact Nat.lt_irrefl _ hlt
    simp [hnot]
  have hdeg0 : degIn G (singletonSet v) v = 0 := by
    dsimp only [degIn]
    have hle := countFin_mono (P := fun u : Fin m => singletonSet v u ∧ G.adj v u)
      (Q := fun _ : Fin m => False) (fun u ⟨hu, hadj⟩ => G.loopless v (hu ▸ hadj))
    rw [countFin_false] at hle; omega
  have h2 : sumFin (fun w : Fin m =>
      if singletonSet v w then ((degIn G (singletonSet v) w : Int) - 1) * indicator (singletonSet w) S else 0) =
      - indicator (singletonSet v) S := by
    have heq : (fun w : Fin m =>
        if singletonSet v w then ((degIn G (singletonSet v) w : Int) - 1) * indicator (singletonSet w) S else 0) =
        (fun w : Fin m => if w = v then - indicator (singletonSet v) S else 0) := by
      funext w
      dsimp only [singletonSet]
      by_cases hw : w = v
      · subst hw; simp [hdeg0]
      · simp [hw]
    rw [heq, sumFin_single]
  rw [h1, h2]; omega

theorem hFunc_edge {m : Nat} (G : SimpleGraph m) {u v : Fin m} (hadj : G.adj u v) :
    hFunc G (pairSet u v) = fun _ => 0 := by
  -- WLOG assume u.val < v.val (since pairSet u v = pairSet v u)
  suffices ∀ {a b : Fin m}, a.val < b.val → G.adj a b → hFunc G (pairSet a b) = fun _ => 0 by
    have hne : u ≠ v := fun h => G.loopless u (h ▸ hadj)
    by_cases hlt : u.val < v.val
    · exact this hlt hadj
    · have hgt : v.val < u.val := by
        have : u.val ≠ v.val := fun h => hne (Fin.ext h)
        omega
      rw [pairSet_symm]
      exact this hgt (G.symm u v hadj)
  intro a b hlt hab
  funext S
  dsimp only [hFunc]
  have h1 : sumFin (fun x : Fin m => sumFin (fun y : Fin m =>
      if x.val < y.val ∧ pairSet a b x ∧ pairSet a b y ∧ G.adj x y
      then indicator (pairSet x y) S else 0)) = indicator (pairSet a b) S := by
    have hinner : ∀ x : Fin m, sumFin (fun y : Fin m =>
        if x.val < y.val ∧ pairSet a b x ∧ pairSet a b y ∧ G.adj x y
        then indicator (pairSet x y) S else 0) =
        if x = a then indicator (pairSet a b) S else 0 := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp only [ite_true]
        have heq : (fun y : Fin m =>
            if x.val < y.val ∧ pairSet x b x ∧ pairSet x b y ∧ G.adj x y
            then indicator (pairSet x y) S else 0) =
            (fun y : Fin m => if y = b then indicator (pairSet x b) S else 0) := by
          funext y
          by_cases hyb : y = b
          · subst hyb
            have hcond : x.val < y.val ∧ pairSet x y x ∧ pairSet x y y ∧ G.adj x y :=
              ⟨hlt, Or.inl rfl, Or.inr rfl, hab⟩
            simp [hcond]
          · have hnot : ¬ (x.val < y.val ∧ pairSet x b x ∧ pairSet x b y ∧ G.adj x y) := by
              rintro ⟨hxy, _, rfl | rfl, _⟩
              · exact Nat.lt_irrefl _ hxy
              · exact hyb rfl
            simp [hyb, hnot]
        rw [heq, sumFin_single]
      · simp only [hxa, ite_false]
        refine (sumFin_congr fun y => ?_).trans (sumFin_zero m)
        have hnot : ¬ (x.val < y.val ∧ pairSet a b x ∧ pairSet a b y ∧ G.adj x y) := by
          rintro ⟨hxy, rfl | rfl, rfl | rfl, _⟩
          · exact hxa rfl
          · exact hxa rfl
          · omega
          · exact Nat.lt_irrefl _ hxy
        simp [hnot]
    rw [sumFin_congr hinner, sumFin_single]
  have hdega : degIn G (pairSet a b) a = 1 := by
    have heq : (fun w : Fin m => pairSet a b w ∧ G.adj a w) = (fun w : Fin m => w = b) := by
      funext w; apply propext; constructor
      · rintro ⟨hwa | hwb, h⟩
        · exact False.elim (G.loopless a (hwa ▸ h))
        · exact hwb
      · intro hwb; exact ⟨Or.inr hwb, hwb ▸ hab⟩
    dsimp only [degIn]; rw [heq, countFin_singleton]
  have hdegb : degIn G (pairSet a b) b = 1 := by
    have heq : (fun w : Fin m => pairSet a b w ∧ G.adj b w) = (fun w : Fin m => w = a) := by
      funext w; apply propext; constructor
      · rintro ⟨hwa | hwb, h⟩
        · exact hwa
        · exact False.elim (G.loopless b (hwb ▸ h))
      · intro hwa; exact ⟨Or.inl hwa, hwa ▸ G.symm a b hab⟩
    dsimp only [degIn]; rw [heq, countFin_singleton]
  have h2 : sumFin (fun w : Fin m =>
      if pairSet a b w then ((degIn G (pairSet a b) w : Int) - 1) * indicator (singletonSet w) S else 0) = 0 := by
    refine (sumFin_congr fun w => ?_).trans (sumFin_zero m)
    by_cases hw : pairSet a b w
    · rcases hw with hwa | hwb
      · subst hwa; simp [pairSet, hdega]
      · subst hwb; simp [pairSet, hdegb]
    · simp [hw]
  rw [h1, h2]; omega

/-- Inclusion-exclusion for countFin. -/
private theorem countFin_union_add_inter {n : Nat} (P Q : Fin n → Prop) :
    countFin (fun i => P i ∨ Q i) + countFin (fun i => P i ∧ Q i) = countFin P + countFin Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [countFin]
    have h := ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                 (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hp : P ⟨n, Nat.lt_succ_self n⟩ <;> by_cases hq : Q ⟨n, Nat.lt_succ_self n⟩ <;>
      simp [hp, hq] <;> omega

/-- Szegedy's Lemma 5.1 (hincl): inclusion-exclusion for hFunc when there are no crossing edges. -/
theorem hFunc_union {m : Nat} (G : SimpleGraph m) (A₁ A₂ : Fin m → Prop)
    (hcross : ∀ a b, A₁ a → ¬ A₂ a → A₂ b → ¬ A₁ b → ¬ G.adj a b) :
    ∀ S, hFunc G (unionSet A₁ A₂) S =
      hFunc G A₁ S + hFunc G A₂ S - hFunc G (interSet A₁ A₂) S - tVec A₁ A₂ S := by
  intro S
  dsimp only [hFunc, tVec]
  -- Edge sum inclusion-exclusion
  have hedge :
      sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ unionSet A₁ A₂ u ∧ unionSet A₁ A₂ v ∧ G.adj u v then indicator (pairSet u v) S else 0)) =
      sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ A₁ u ∧ A₁ v ∧ G.adj u v then indicator (pairSet u v) S else 0)) +
      sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ A₂ u ∧ A₂ v ∧ G.adj u v then indicator (pairSet u v) S else 0)) -
      sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ interSet A₁ A₂ u ∧ interSet A₁ A₂ v ∧ G.adj u v then indicator (pairSet u v) S else 0)) := by
    rw [← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro u
    rw [← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro v
    by_cases hlt : u.val < v.val
    · by_cases hadj : G.adj u v
      · by_cases hu1 : A₁ u <;> by_cases hu2 : A₂ u <;> by_cases hv1 : A₁ v <;> by_cases hv2 : A₂ v
        all_goals first
          | exact False.elim (hcross u v hu1 hu2 hv2 hv1 hadj)
          | exact False.elim (hcross v u hv1 hv2 hu2 hu1 (G.symm u v hadj))
          | simp [unionSet, interSet, hlt, hadj, hu1, hu2, hv1, hv2]
      · simp [hadj]
    · simp [hlt]
  -- Vertex degree sum inclusion-exclusion
  have hvert :
      sumFin (fun v : Fin m =>
        if unionSet A₁ A₂ v then ((degIn G (unionSet A₁ A₂) v : Int) - 1) * indicator (singletonSet v) S else 0) =
      sumFin (fun v : Fin m =>
        if A₁ v then ((degIn G A₁ v : Int) - 1) * indicator (singletonSet v) S else 0) +
      sumFin (fun v : Fin m =>
        if A₂ v then ((degIn G A₂ v : Int) - 1) * indicator (singletonSet v) S else 0) -
      sumFin (fun v : Fin m =>
        if interSet A₁ A₂ v then ((degIn G (interSet A₁ A₂) v : Int) - 1) * indicator (singletonSet v) S else 0) := by
    rw [← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro v
    by_cases hv1 : A₁ v <;> by_cases hv2 : A₂ v
    · have hdeg : degIn G (unionSet A₁ A₂) v + degIn G (interSet A₁ A₂) v =
                  degIn G A₁ v + degIn G A₂ v := by
        dsimp only [degIn]
        have hU : (fun u : Fin m => unionSet A₁ A₂ u ∧ G.adj v u) =
                  (fun u : Fin m => (A₁ u ∧ G.adj v u) ∨ (A₂ u ∧ G.adj v u)) := by
          funext u; exact propext ⟨fun ⟨h, ha⟩ => h.elim (fun h1 => Or.inl ⟨h1, ha⟩) (fun h2 => Or.inr ⟨h2, ha⟩),
                                   fun h => h.elim (fun ⟨h1, ha⟩ => ⟨Or.inl h1, ha⟩) (fun ⟨h2, ha⟩ => ⟨Or.inr h2, ha⟩)⟩
        have hI : (fun u : Fin m => interSet A₁ A₂ u ∧ G.adj v u) =
                  (fun u : Fin m => (A₁ u ∧ G.adj v u) ∧ (A₂ u ∧ G.adj v u)) := by
          funext u; exact propext ⟨fun ⟨⟨h1, h2⟩, ha⟩ => ⟨⟨h1, ha⟩, ⟨h2, ha⟩⟩,
                                   fun ⟨⟨h1, ha⟩, ⟨h2, _⟩⟩ => ⟨⟨h1, h2⟩, ha⟩⟩
        rw [hU, hI]
        exact countFin_union_add_inter _ _
      simp only [unionSet, interSet, hv1, hv2, and_self, or_self, ite_true]
      have hint : (degIn G (unionSet A₁ A₂) v : Int) + (degIn G (interSet A₁ A₂) v : Int) =
                  (degIn G A₁ v : Int) + (degIn G A₂ v : Int) := by omega
      by_cases hS : S = singletonSet v
      · simp [indicator, hS]; omega
      · simp [indicator, hS]
    · -- v ∈ A₁ \ A₂: deg_{A₁∪A₂}(v) = deg_{A₁}(v)
      have hdeg : degIn G (unionSet A₁ A₂) v = degIn G A₁ v := by
        dsimp only [degIn]
        have hEq : (fun u : Fin m => unionSet A₁ A₂ u ∧ G.adj v u) =
                   (fun u : Fin m => A₁ u ∧ G.adj v u) := by
          funext u; apply propext; constructor
          · rintro ⟨hu1 | hu2, hadj⟩
            · exact ⟨hu1, hadj⟩
            · by_cases h1 : A₁ u
              · exact ⟨h1, hadj⟩
              · exact False.elim (hcross v u hv1 hv2 hu2 h1 hadj)
          · rintro ⟨hu1, hadj⟩; exact ⟨Or.inl hu1, hadj⟩
        rw [hEq]
      simp [unionSet, interSet, hv1, hv2, hdeg]
    · -- v ∈ A₂ \ A₁: deg_{A₁∪A₂}(v) = deg_{A₂}(v)
      have hdeg : degIn G (unionSet A₁ A₂) v = degIn G A₂ v := by
        dsimp only [degIn]
        have hEq : (fun u : Fin m => unionSet A₁ A₂ u ∧ G.adj v u) =
                   (fun u : Fin m => A₂ u ∧ G.adj v u) := by
          funext u; apply propext; constructor
          · rintro ⟨hu1 | hu2, hadj⟩
            · by_cases h2 : A₂ u
              · exact ⟨h2, hadj⟩
              · exact False.elim (hcross u v hu1 h2 hv2 hv1 (G.symm v u hadj))
            · exact ⟨hu2, hadj⟩
          · rintro ⟨hu2, hadj⟩; exact ⟨Or.inr hu2, hadj⟩
        rw [hEq]
      simp [unionSet, interSet, hv1, hv2, hdeg]
    · simp [unionSet, interSet, hv1, hv2]
  rw [hedge, hvert]; omega

/-- Szegedy's Lemma 5.2 (forcon): If X spans a forest in G, then -h_G(X) ∈ Q_X. -/
theorem neg_hFunc_forest_in_Q {m : Nat} (G : SimpleGraph m) (X : Fin m → Prop)
    (hfor : IsForest G X) :
    InConeWQ_on (fun _ _ => False) X (fun S => - hFunc G X S) := by
  suffices ∀ k : Nat, ∀ Y : Fin m → Prop, countFin Y ≤ k → IsForest G Y →
      InConeWQ_on (fun _ _ => False) Y (fun S => - hFunc G Y S) by
    exact this (countFin X) X (Nat.le_refl _) hfor
  intro k
  induction k with
  | zero =>
    intro Y hle _
    have hYempty : Y = emptySet := by
      funext v; apply propext; constructor
      · intro hv
        have h1 := countFin_mono (P := fun u : Fin m => u = v) (Q := Y) (fun u hu => hu ▸ hv)
        rw [countFin_singleton] at h1; omega
      · intro h; exact False.elim h
    subst hYempty
    have heq : (fun S => - hFunc G emptySet S) = indicator emptySet := by
      funext S; rw [hFunc_empty]; dsimp only; omega
    rw [heq]; exact InConeWQ_on.of_ind (fun _ h => h)
  | succ k ih =>
    intro Y hle hforY
    by_cases hne : ∃ v, Y v
    · have hlow : ∃ v, Y v ∧ degIn G Y v ≤ 1 := by
        apply Classical.byContradiction
        intro hnot
        have hdeg2 : ∀ v, Y v → ∃ y z, Y y ∧ Y z ∧ y ≠ z ∧ G.adj v y ∧ G.adj v z := by
          intro v hv
          have hge2 : degIn G Y v ≥ 2 := by
            apply Classical.byContradiction
            intro hlt; exact hnot ⟨v, hv, by omega⟩
          rcases countFin_ge_two_exists_pair hge2 with ⟨y, z, hyz, ⟨hyY, hadjy⟩, ⟨hzY, hadjz⟩⟩
          exact ⟨y, z, hyY, hzY, hyz, hadjy, hadjz⟩
        exact hforY (exists_cycle_of_min_deg_ge_two G Y hne hdeg2)
      rcases hlow with ⟨v, hvY, hdeg_le⟩
      let Y' : Fin m → Prop := fun u => Y u ∧ u ≠ v
      have hY'sub : ∀ u, Y' u → Y u := fun _ h => h.1
      have hY'card : countFin Y' ≤ k := by
        have hdisj : ∀ u, ¬ (Y' u ∧ u = v) := fun u ⟨⟨_, hne⟩, heq⟩ => hne heq
        have heqY : Y = fun u => Y' u ∨ u = v := by
          funext u; apply propext; constructor
          · intro hu; by_cases h : u = v; exact Or.inr h; exact Or.inl ⟨hu, h⟩
          · rintro (⟨hu, _⟩ | rfl); exact hu; exact hvY
        have hc := countFin_disjoint_add Y' (fun u => u = v) hdisj
        rw [← heqY, countFin_singleton] at hc; omega
      have hforY' : IsForest G Y' := hforY.subset hY'sub
      have ihY' : InConeWQ_on (fun _ _ => False) Y (fun S => - hFunc G Y' S) :=
        (ih Y' hY'card hforY').mono (fun _ _ _ _ h => h) hY'sub
      by_cases hex_nb : ∃ u, Y u ∧ G.adj v u
      · rcases hex_nb with ⟨u, huY, huv⟩
        have huv_ne : u ≠ v := fun h => G.loopless v (h ▸ huv)
        have huniq : ∀ w, Y w → G.adj v w → w = u := by
          intro w hwY hvw
          apply Classical.byContradiction
          intro hwu
          have h2 : countFin (fun x : Fin m => x = u ∨ x = w) ≤ degIn G Y v :=
            countFin_mono (fun x hx => hx.elim (fun h => h ▸ ⟨huY, huv⟩) (fun h => h ▸ ⟨hwY, hvw⟩))
          rw [countFin_disjoint_add _ _ (fun x ⟨h1, h2⟩ => hwu (h2.symm.trans h1)),
              countFin_singleton, countFin_singleton] at h2
          omega
        have hU : unionSet Y' (pairSet u v) = Y := by
          funext x; apply propext; constructor
          · rintro (⟨hx, _⟩ | (rfl | rfl))
            · exact hx
            · exact huY
            · exact hvY
          · intro hx
            by_cases hxv : x = v
            · exact Or.inr (Or.inr hxv)
            · exact Or.inl ⟨hx, hxv⟩
        have hI : interSet Y' (pairSet u v) = singletonSet u := by
          funext x; apply propext; constructor
          · rintro ⟨⟨_, hxv⟩, rfl | rfl⟩
            · rfl
            · exact False.elim (hxv rfl)
          · rintro rfl; exact ⟨⟨huY, huv_ne⟩, Or.inl rfl⟩
        have hcross : ∀ a b, Y' a → ¬ pairSet u v a → pairSet u v b → ¬ Y' b → ¬ G.adj a b := by
          rintro a b ⟨haY, hav⟩ hnp (rfl | rfl) hnb hadj
          · exact hnb ⟨huY, huv_ne⟩
          · exact hnp (Or.inl (huniq a haY (G.symm a b hadj)))
        have hdecomp : (fun S => - hFunc G Y S) =
            fun S => (- hFunc G Y' S) + tVec Y' (pairSet u v) S := by
          funext S
          have hu_eq := hFunc_union G Y' (pairSet u v) hcross S
          rw [hU, hI, hFunc_edge G (G.symm v u huv), hFunc_singleton] at hu_eq
          omega
        rw [hdecomp]
        exact InConeWQ_on.add ihY'
          (InConeWQ_on.of_t_pos hY'sub (fun x hx => hx.elim (fun h => h ▸ huY) (fun h => h ▸ hvY)))
      · have hU : unionSet Y' (singletonSet v) = Y := by
          funext x; apply propext; constructor
          · rintro (⟨hx, _⟩ | rfl); exact hx; exact hvY
          · intro hx; by_cases hxv : x = v; exact Or.inr hxv; exact Or.inl ⟨hx, hxv⟩
        have hI : interSet Y' (singletonSet v) = emptySet := by
          funext x; apply propext; constructor
          · rintro ⟨⟨_, hxv⟩, rfl⟩; exact hxv rfl
          · intro h; exact False.elim h
        have hcross : ∀ a b, Y' a → ¬ singletonSet v a → singletonSet v b → ¬ Y' b → ¬ G.adj a b := by
          rintro a b ⟨haY, _⟩ _ rfl _ hadj
          exact hex_nb ⟨a, haY, G.symm a b hadj⟩
        have hdecomp : (fun S => - hFunc G Y S) =
            fun S => ((- hFunc G Y' S) + (-1) * indicator emptySet S) + tVec Y' (singletonSet v) S := by
          funext S
          have hu_eq := hFunc_union G Y' (singletonSet v) hcross S
          rw [hU, hI, hFunc_singleton, hFunc_empty] at hu_eq
          dsimp only at hu_eq; omega
        rw [hdecomp]
        exact InConeWQ_on.add (InConeWQ_on.add ihY' (InConeWQ_on.of_empty (-1)))
          (InConeWQ_on.of_t_pos hY'sub (fun x hx => hx ▸ hvY))
    · have hYempty : Y = emptySet := by
        funext v; exact propext ⟨fun hv => hne ⟨v, hv⟩, fun h => False.elim h⟩
      subst hYempty
      have heq : (fun S => - hFunc G emptySet S) = indicator emptySet := by
        funext S; rw [hFunc_empty]; dsimp only; omega
      rw [heq]; exact InConeWQ_on.of_ind (fun _ h => h)

/-- Helper: imgSet of a map injective on K preserves empty, union, inter, and is injective on subsets of K. -/
private theorem imgSet_inj_on {m m' : Nat} {K : Fin m → Prop} {f : Fin m → Fin m'}
    (hf : ∀ u v, K u → K v → f u = f v → u = v)
    {S₁ S₂ : Fin m → Prop} (h1 : ∀ v, S₁ v → K v) (h2 : ∀ v, S₂ v → K v)
    (h : imgSet f S₁ = imgSet f S₂) : S₁ = S₂ := by
  funext u; apply propext; constructor
  · intro hu
    have : imgSet f S₂ (f u) := by rw [← h]; exact ⟨u, hu, rfl⟩
    rcases this with ⟨v, hv, hfv⟩
    rw [hf v u (h2 v hv) (h1 u hu) hfv] at hv; exact hv
  · intro hu
    have : imgSet f S₁ (f u) := by rw [h]; exact ⟨u, hu, rfl⟩
    rcases this with ⟨v, hv, hfv⟩
    rw [hf v u (h1 v hv) (h2 u hu) hfv] at hv; exact hv

private theorem imgSet_empty {m m' : Nat} (f : Fin m → Fin m') :
    imgSet f emptySet = emptySet := by
  funext w; exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => False.elim h⟩

private theorem imgSet_union {m m' : Nat} (f : Fin m → Fin m') (A B : Fin m → Prop) :
    imgSet f (unionSet A B) = unionSet (imgSet f A) (imgSet f B) := by
  funext w; apply propext; constructor
  · rintro ⟨v, h1 | h2, rfl⟩; exact Or.inl ⟨v, h1, rfl⟩; exact Or.inr ⟨v, h2, rfl⟩
  · rintro (⟨v, h1, rfl⟩ | ⟨v, h2, rfl⟩); exact ⟨v, Or.inl h1, rfl⟩; exact ⟨v, Or.inr h2, rfl⟩

private theorem imgSet_inter_on {m m' : Nat} {K : Fin m → Prop} {f : Fin m → Fin m'}
    (hf : ∀ u v, K u → K v → f u = f v → u = v)
    {A B : Fin m → Prop} (hA : ∀ v, A v → K v) (hB : ∀ v, B v → K v) :
    imgSet f (interSet A B) = interSet (imgSet f A) (imgSet f B) := by
  funext w; apply propext; constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨v, h1, rfl⟩, ⟨v, h2, rfl⟩⟩
  · rintro ⟨⟨v₁, h1, rfl⟩, ⟨v₂, h2, hfv⟩⟩
    rw [hf v₂ v₁ (hB v₂ h2) (hA v₁ h1) hfv] at h2; exact ⟨v₁, ⟨h1, h2⟩, rfl⟩

/-- Pushing hFunc along an induced graph embedding of K into a larger graph. -/
private theorem pushFuncOn_hFunc_of_emb {m m' : Nat} {G : SimpleGraph m} {G' : SimpleGraph m'}
    {K : Fin m → Prop} (f : Fin m → Fin m')
    (hf : ∀ u v, K u → K v → f u = f v → u = v)
    (hadj_emb : ∀ u v, K u → K v → (G.adj u v ↔ G'.adj (f u) (f v))) :
    pushFuncOn K (imgSet f) (hFunc G K) = hFunc G' (imgSet f K) := by
  funext T
  have hdeg_eq : ∀ u, K u → degIn G K u = degIn G' (imgSet f K) (f u) := by
    intro u hu
    have hle1 : degIn G K u ≤ degIn G' (imgSet f K) (f u) :=
      countFin_le_of_inj_gen _ _ f
        (fun v ⟨hv, hadj⟩ => ⟨⟨v, hv, rfl⟩, (hadj_emb u v hu hv).mp hadj⟩)
        (fun v₁ v₂ h1 h2 h => hf v₁ v₂ h1.1 h2.1 h)
    have hle2 : degIn G' (imgSet f K) (f u) ≤ degIn G K u := by
      let g : Fin m' → Fin m := fun w =>
        if h : ∃ v, K v ∧ f v = w then Classical.choose h else u
      refine countFin_le_of_inj_gen _ _ g ?_ ?_
      · rintro w ⟨⟨v, hv, rfl⟩, hadj'⟩
        dsimp only [g]
        have hex : ∃ v', K v' ∧ f v' = f v := ⟨v, hv, rfl⟩
        rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = v := hf _ _ hspec.1 hv hspec.2
        rw [heq]
        exact ⟨hv, (hadj_emb u v hu hv).mpr hadj'⟩
      · rintro w₁ w₂ ⟨⟨v₁, hv₁, rfl⟩, _⟩ ⟨⟨v₂, hv₂, rfl⟩, _⟩ hgeq
        dsimp only [g] at hgeq
        have hex1 : ∃ v', K v' ∧ f v' = f v₁ := ⟨v₁, hv₁, rfl⟩
        have hex2 : ∃ v', K v' ∧ f v' = f v₂ := ⟨v₂, hv₂, rfl⟩
        rw [dite_eq_left hex1, dite_eq_left hex2] at hgeq
        have h1 : Classical.choose hex1 = v₁ :=
          hf _ _ (Classical.choose_spec hex1).1 hv₁ (Classical.choose_spec hex1).2
        have h2 : Classical.choose hex2 = v₂ :=
          hf _ _ (Classical.choose_spec hex2).1 hv₂ (Classical.choose_spec hex2).2
        rw [h1, h2] at hgeq
        exact congrArg f hgeq
    omega
  have hpair_img : ∀ u v : Fin m, imgSet f (pairSet u v) = pairSet (f u) (f v) := by
    intro u v; funext w; apply propext; constructor
    · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨u, Or.inl rfl, rfl⟩; exact ⟨v, Or.inr rfl, rfl⟩
  have hsing_img : ∀ v : Fin m, imgSet f (singletonSet v) = singletonSet (f v) := by
    intro v; funext w; apply propext; constructor
    · rintro ⟨x, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨v, rfl, rfl⟩
  have hedge_val : ∀ {k : Nat} (H : SimpleGraph k) (Y : Fin k → Prop) (S : Fin k → Prop),
      sumFin (fun a : Fin k => sumFin (fun b : Fin k =>
        if a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b then indicator (pairSet a b) S else 0)) =
      if ∃ a b : Fin k, a ≠ b ∧ Y a ∧ Y b ∧ H.adj a b ∧ S = pairSet a b then 1 else 0 := by
    intro k H Y S
    by_cases hex : ∃ a b : Fin k, a ≠ b ∧ Y a ∧ Y b ∧ H.adj a b ∧ S = pairSet a b
    · rw [ite_eq_left_iff.mpr (fun h => absurd hex h)]
      rcases hex with ⟨a₀, b₀, hne, ha₀, hb₀, hadj₀, hS⟩
      have hord : ∃ p q : Fin k, p.val < q.val ∧ Y p ∧ Y q ∧ H.adj p q ∧ S = pairSet p q := by
        by_cases hlt : a₀.val < b₀.val
        · exact ⟨a₀, b₀, hlt, ha₀, hb₀, hadj₀, hS⟩
        · have hgt : b₀.val < a₀.val := by
            have : a₀.val ≠ b₀.val := fun h => hne (Fin.ext h); omega
          exact ⟨b₀, a₀, hgt, hb₀, ha₀, H.symm _ _ hadj₀, hS.trans (pairSet_symm a₀ b₀)⟩
      rcases hord with ⟨p, q, hpq, hpY, hqY, hadjpq, hSpq⟩
      have hinner : ∀ a : Fin k, sumFin (fun b : Fin k =>
          if a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b then indicator (pairSet a b) S else 0) =
          if a = p then 1 else 0 := by
        intro a
        by_cases hap : a = p
        · subst hap
          simp only [ite_true]
          have heq : (fun b : Fin k =>
              if a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b then indicator (pairSet a b) S else 0) =
              (fun b : Fin k => if b = q then 1 else 0) := by
            funext b
            by_cases hbq : b = q
            · subst hbq
              have hc : a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b := ⟨hpq, hpY, hqY, hadjpq⟩
              simp [hc, indicator, hSpq]
            · by_cases hc : a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b
              · have hneS : S ≠ pairSet a b := by
                  intro heqS
                  have hq_in : pairSet a b q := by rw [← heqS, hSpq]; exact Or.inr rfl
                  rcases hq_in with hqa | hqb
                  · omega
                  · exact hbq hqb.symm
                simp [hbq, hc, indicator, hneS]
              · simp [hbq, hc]
          rw [heq, sumFin_single]
        · simp only [hap, ite_false]
          refine (sumFin_congr fun b => ?_).trans (sumFin_zero k)
          by_cases hc : a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b
          · have hneS : S ≠ pairSet a b := by
              intro heqS
              have hp_in : pairSet a b p := by rw [← heqS, hSpq]; exact Or.inl rfl
              have ha_in : pairSet p q a := by rw [← hSpq, heqS]; exact Or.inl rfl
              rcases ha_in with rfl | rfl
              · exact hap rfl
              · rcases hp_in with h1 | h2
                · omega
                · have : b.val = p.val := congrArg Fin.val h2.symm; omega
            simp [hc, indicator, hneS]
          · simp [hc]
      rw [sumFin_congr hinner, sumFin_single]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]
      refine (sumFin_congr fun a => (sumFin_congr fun b => ?_).trans (sumFin_zero k)).trans (sumFin_zero k)
      by_cases hc : a.val < b.val ∧ Y a ∧ Y b ∧ H.adj a b
      · have hneS : S ≠ pairSet a b := fun hS =>
          hex ⟨a, b, fun h => Nat.lt_irrefl _ (h ▸ hc.1), hc.2.1, hc.2.2.1, hc.2.2.2, hS⟩
        simp [hc, indicator, hneS]
      · simp [hc]
  have hvert_val : ∀ {k : Nat} (H : SimpleGraph k) (Y : Fin k → Prop) (S : Fin k → Prop),
      sumFin (fun v : Fin k => if Y v then ((degIn H Y v : Int) - 1) * indicator (singletonSet v) S else 0) =
      if h : ∃ v : Fin k, Y v ∧ S = singletonSet v then ((degIn H Y (Classical.choose h) : Int) - 1) else 0 := by
    intro k H Y S
    by_cases hex : ∃ v : Fin k, Y v ∧ S = singletonSet v
    · rw [dite_eq_left hex]
      let v₀ := Classical.choose hex
      have hv₀ : Y v₀ ∧ S = singletonSet v₀ := Classical.choose_spec hex
      have heq : (fun v : Fin k => if Y v then ((degIn H Y v : Int) - 1) * indicator (singletonSet v) S else 0) =
          (fun v : Fin k => if v = v₀ then ((degIn H Y v₀ : Int) - 1) else 0) := by
        funext v
        by_cases hvv : v = v₀
        · subst hvv; simp [hv₀.1, indicator, hv₀.2]
        · have hneS : S ≠ singletonSet v := by
            intro hS
            have : singletonSet v v₀ := by rw [← hS, hv₀.2]; rfl
            exact hvv this.symm
          by_cases hvY : Y v <;> simp [hvv, hvY, indicator, hneS]
      rw [heq, sumFin_single]
    · rw [dite_eq_right hex]
      refine (sumFin_congr fun v => ?_).trans (sumFin_zero k)
      by_cases hvY : Y v
      · have hneS : S ≠ singletonSet v := fun hS => hex ⟨v, hvY, hS⟩
        simp [hvY, indicator, hneS]
      · simp [hvY]
  by_cases hpre : ∃ S, (∀ v, S v → K v) ∧ imgSet f S = T
  · rcases hpre with ⟨S, hSK, rfl⟩
    rw [pushFuncOn_apply (fun _ _ h1 h2 h => imgSet_inj_on hf h1 h2 h) _ hSK]
    dsimp only [hFunc]
    rw [hedge_val G K S, hedge_val G' (imgSet f K) (imgSet f S),
        hvert_val G K S, hvert_val G' (imgSet f K) (imgSet f S)]
    have hind : indicator K S = indicator (imgSet f K) (imgSet f S) := by
      dsimp only [indicator]
      by_cases h : S = K
      · subst h; simp
      · have h' : imgSet f S ≠ imgSet f K := fun heq => h (imgSet_inj_on hf hSK (fun _ hv => hv) heq)
        simp [h, h']
    have hedge_iff : (∃ a b : Fin m, a ≠ b ∧ K a ∧ K b ∧ G.adj a b ∧ S = pairSet a b) ↔
        (∃ a b : Fin m', a ≠ b ∧ imgSet f K a ∧ imgSet f K b ∧ G'.adj a b ∧ imgSet f S = pairSet a b) := by
      constructor
      · rintro ⟨a, b, hne, ha, hb, hadj, rfl⟩
        exact ⟨f a, f b, fun h => hne (hf a b ha hb h), ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩,
               (hadj_emb a b ha hb).mp hadj, hpair_img a b⟩
      · rintro ⟨_, _, hne, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hadj', hpair⟩
        refine ⟨a, b, fun h => hne (congrArg f h), ha, hb, (hadj_emb a b ha hb).mpr hadj', ?_⟩
        exact imgSet_inj_on hf hSK (fun x hx => hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb))
          (hpair.trans (hpair_img a b).symm)
    have hvert_eq :
        (if h : ∃ v : Fin m, K v ∧ S = singletonSet v then ((degIn G K (Classical.choose h) : Int) - 1) else 0) =
        (if h : ∃ v : Fin m', imgSet f K v ∧ imgSet f S = singletonSet v then
          ((degIn G' (imgSet f K) (Classical.choose h) : Int) - 1) else 0) := by
      by_cases h1 : ∃ v : Fin m, K v ∧ S = singletonSet v
      · have h2 : ∃ v : Fin m', imgSet f K v ∧ imgSet f S = singletonSet v := by
          rcases h1 with ⟨v, hv, rfl⟩
          exact ⟨f v, ⟨v, hv, rfl⟩, hsing_img v⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        have hs1 := Classical.choose_spec h1
        have hs2 := Classical.choose_spec h2
        have hch : Classical.choose h2 = f (Classical.choose h1) := by
          have hv1 : S (Classical.choose h1) := Eq.mp (congrFun hs1.2.symm (Classical.choose h1)) rfl
          have hmem : imgSet f S (f (Classical.choose h1)) := ⟨Classical.choose h1, hv1, rfl⟩
          rw [hs2.2] at hmem
          exact hmem.symm
        rw [hch, hdeg_eq _ hs1.1]
      · have h2 : ¬ ∃ v : Fin m', imgSet f K v ∧ imgSet f S = singletonSet v := by
          rintro ⟨_, ⟨v, hv, rfl⟩, hsing⟩
          exact h1 ⟨v, hv, imgSet_inj_on hf hSK (fun x hx => hx ▸ hv) (hsing.trans (hsing_img v).symm)⟩
        rw [dite_eq_right h1, dite_eq_right h2]
    rw [hind, hvert_eq]
    by_cases he : ∃ a b : Fin m, a ≠ b ∧ K a ∧ K b ∧ G.adj a b ∧ S = pairSet a b
    · have he' := hedge_iff.mp he
      simp [he, he']
    · have he' : ¬ ∃ a b : Fin m', a ≠ b ∧ imgSet f K a ∧ imgSet f K b ∧ G'.adj a b ∧ imgSet f S = pairSet a b :=
        fun h => he (hedge_iff.mpr h)
      simp [he, he']
  · dsimp only [pushFuncOn]
    rw [dite_eq_right hpre]
    dsimp only [hFunc]
    rw [hedge_val G' (imgSet f K) T, hvert_val G' (imgSet f K) T]
    have h1 : indicator (imgSet f K) T = 0 := by
      dsimp only [indicator]; simp [show T ≠ imgSet f K from fun h => hpre ⟨K, fun _ hv => hv, h.symm⟩]
    have h2 : ¬ ∃ a b : Fin m', a ≠ b ∧ imgSet f K a ∧ imgSet f K b ∧ G'.adj a b ∧ T = pairSet a b := by
      rintro ⟨_, _, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, _, rfl⟩
      exact hpre ⟨pairSet a b, fun x hx => hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb), hpair_img a b⟩
    have h3 : ¬ ∃ v : Fin m', imgSet f K v ∧ T = singletonSet v := by
      rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact hpre ⟨singletonSet v, fun x hx => hx ▸ hv, hsing_img v⟩
    rw [h1, ite_eq_right_iff.mpr (fun h => absurd h h2), dite_eq_right h3]; omega

/-- Szegedy's Theorem 5.2 (genforgl2): Every edge of M ∈ C spans a thick sub-b-hypergraph. -/
theorem inClassC_edges_thick {m : Nat} {M : BHypergraph m} (hC : InClassC M) :
    ∀ K, M.E K → InConeWQ_on M.B K (hFunc M.frame K) := by
  induction hC with
  | trivial =>
    intro K hK
    dsimp only [trivialRC] at hK; subst hK
    have heq : (fun _ : Fin 2 => True) = pairSet ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      funext w; apply propext; constructor
      · intro _; have : w.val = 0 ∨ w.val = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · intro _; trivial
    have hadj : trivialRC.frame.adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      (trivialRC_adj_iff _ _).mpr (by decide)
    rw [heq, hFunc_edge trivialRC.frame hadj]
    exact InConeWQ_on.zero
  | @step m₁ m₂ M₁ M₂ L X hC₁ hstep hfor ih =>
    rcases hstep with ⟨hEL, hsub, τ₁, τ₂, hτ₁, hτ₂, hglue, hsurj, hE', hB'⟩
    have hfr := frame_reflection_step hC₁.toReflectionComplex hτ₁ hτ₂ hE'
    have hemb₁ : ∀ u v : Fin m₁, M₁.frame.adj u v ↔ M₂.frame.adj (τ₁ u) (τ₁ v) := by
      intro u v; rw [hfr]; constructor
      · intro h; exact Or.inl ⟨u, v, h, rfl, rfl⟩
      · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, hLa, hLb, ha, hb⟩)
        · rw [hτ₁ u a ha, hτ₁ v b hb]; exact hab
        · have ⟨h1, _⟩ := (hglue u a hLa).mp ha
          have ⟨h2, _⟩ := (hglue v b hLb).mp hb
          rw [h1, h2]; exact hab
    have hemb₂ : ∀ u v : Fin m₁, L u → L v → (M₁.frame.adj u v ↔ M₂.frame.adj (τ₂ u) (τ₂ v)) := by
      intro u v hLu hLv; rw [hfr]; constructor
      · intro h; exact Or.inr ⟨u, v, h, hLu, hLv, rfl, rfl⟩
      · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, hLa, hLb, ha, hb⟩)
        · have ⟨h1, _⟩ := (hglue a u hLu).mp ha.symm
          have ⟨h2, _⟩ := (hglue b v hLv).mp hb.symm
          rw [← h1, ← h2]; exact hab
        · rw [hτ₂ u a hLu hLa ha, hτ₂ v b hLv hLb hb]; exact hab
    have hpush₁ : ∀ K, M₁.E K → InConeWQ_on M₂.B (imgSet τ₁ K) (hFunc M₂.frame (imgSet τ₁ K)) := by
      intro K hK
      have hpf := (ih K hK).pushforward (U' := imgSet τ₁ K) (imgSet τ₁)
        (fun _ _ h1 h2 h => imgSet_inj_on (fun u v _ _ hu => hτ₁ u v hu) h1 h2 h)
        (fun S hSK w (hw : imgSet τ₁ S w) => by rcases hw with ⟨v, hv, rfl⟩; exact ⟨v, hSK v hv, rfl⟩)
        (imgSet_empty τ₁) (fun A₁ A₂ _ _ => imgSet_union τ₁ A₁ A₂)
        (fun A₁ A₂ h1 h2 => imgSet_inter_on (fun u v _ _ hu => hτ₁ u v hu) h1 h2)
        (fun A₁ A₂ _ _ hB => (hB' _ _).mpr (Or.inl ⟨A₁, A₂, hB, rfl, rfl⟩))
      rwa [pushFuncOn_hFunc_of_emb τ₁ (fun u v _ _ hu => hτ₁ u v hu) (fun u v _ _ => hemb₁ u v)] at hpf
    have hpush₂ : ∀ K, M₁.E K → (∀ v, K v → L v) →
        InConeWQ_on M₂.B (imgSet τ₂ K) (hFunc M₂.frame (imgSet τ₂ K)) := by
      intro K hK hKL
      have hpf := (ih K hK).pushforward (U' := imgSet τ₂ K) (imgSet τ₂)
        (fun _ _ h1 h2 h => imgSet_inj_on (fun u v hu hv => hτ₂ u v (hKL u hu) (hKL v hv)) h1 h2 h)
        (fun S hSK w (hw : imgSet τ₂ S w) => by rcases hw with ⟨v, hv, rfl⟩; exact ⟨v, hSK v hv, rfl⟩)
        (imgSet_empty τ₂) (fun A₁ A₂ _ _ => imgSet_union τ₂ A₁ A₂)
        (fun A₁ A₂ h1 h2 => imgSet_inter_on (fun u v hu hv => hτ₂ u v (hKL u hu) (hKL v hv)) h1 h2)
        (fun A₁ A₂ h1 h2 hB => (hB' _ _).mpr (Or.inr (Or.inl ⟨A₁, A₂, hB,
          fun v hv => hKL v (h1 v hv), fun v hv => hKL v (h2 v hv), rfl, rfl⟩)))
      rwa [pushFuncOn_hFunc_of_emb τ₂
        (fun u v hu hv => hτ₂ u v (hKL u hu) (hKL v hv))
        (fun u v hu hv => hemb₂ u v (hKL u hu) (hKL v hv))] at hpf
    intro S hS
    rw [hE'] at hS
    rcases hS with ⟨K, hK, rfl⟩ | ⟨K, hK, hKL, rfl⟩ | ⟨K₁, K₂, hK₁, hK₂, hK₂L, hXK₁, hXK₂, rfl⟩
    · exact hpush₁ K hK
    · exact hpush₂ K hK hKL
    · -- Second-type edge A₁ ∪ A₂ where A₁ = imgSet τ₁ K₁, A₂ = imgSet τ₂ K₂
      let A₁ := imgSet τ₁ K₁
      let A₂ := imgSet τ₂ K₂
      have h1 : InConeWQ_on M₂.B (unionSet A₁ A₂) (hFunc M₂.frame A₁) :=
        (hpush₁ K₁ hK₁).mono (fun _ _ _ _ h => h) (fun _ h => Or.inl h)
      have h2 : InConeWQ_on M₂.B (unionSet A₁ A₂) (hFunc M₂.frame A₂) :=
        (hpush₂ K₂ hK₂ hK₂L).mono (fun _ _ _ _ h => h) (fun _ h => Or.inr h)
      have hI : interSet A₁ A₂ = imgSet τ₁ X := by
        funext w; apply propext; constructor
        · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, htv⟩⟩
          have ⟨rfl, hXu⟩ := (hglue u v (hK₂L v hv)).mp htv.symm
          exact ⟨u, hXu, rfl⟩
        · rintro ⟨u, hXu, rfl⟩
          refine ⟨⟨u, hXK₁ u hXu, rfl⟩, ⟨u, hXK₂ u hXu, ((hglue u u (hsub u hXu)).mpr ⟨rfl, hXu⟩).symm⟩⟩
      have hforX : IsForest M₂.frame (imgSet τ₁ X) := by
        rintro ⟨len, hlen, c, hcX, hcinj, hcadj⟩
        let c₁ : Fin len → Fin m₁ := fun t => Classical.choose (hcX t)
        have hc₁X : ∀ t, X (c₁ t) := fun t => (Classical.choose_spec (hcX t)).1
        have hc₁eq : ∀ t, τ₁ (c₁ t) = c t := fun t => (Classical.choose_spec (hcX t)).2
        refine hfor ⟨len, hlen, c₁, hc₁X, fun t₁ t₂ h => hcinj t₁ t₂ (by rw [← hc₁eq, ← hc₁eq, h]), ?_⟩
        intro t
        have hadj := hcadj t
        rw [← hc₁eq, ← hc₁eq] at hadj
        exact (hemb₁ _ _).mpr hadj
      have hnegI : InConeWQ_on M₂.B (unionSet A₁ A₂) (fun T => - hFunc M₂.frame (interSet A₁ A₂) T) := by
        rw [hI]
        exact (neg_hFunc_forest_in_Q M₂.frame (imgSet τ₁ X) hforX).mono
          (fun _ _ _ _ h => False.elim h)
          (fun w hw => by rcases hw with ⟨u, hXu, rfl⟩; exact Or.inl ⟨u, hXK₁ u hXu, rfl⟩)
      have hB12 : M₂.B A₁ A₂ :=
        (hB' A₁ A₂).mpr (Or.inr (Or.inr ⟨K₁, K₂, hK₁, hK₂, hK₂L, hXK₁, hXK₂, Or.inl ⟨rfl, rfl⟩⟩))
      have hnegT : InConeWQ_on M₂.B (unionSet A₁ A₂) (fun T => (-1 : Int) * tVec A₁ A₂ T) :=
        InConeWQ_on.of_B (-1) hB12 (fun _ h => Or.inl h) (fun _ h => Or.inr h)
      have hcross : ∀ a b, A₁ a → ¬ A₂ a → A₂ b → ¬ A₁ b → ¬ M₂.frame.adj a b := by
        rintro _ _ ⟨u, hu, rfl⟩ hnA₂ ⟨v, hv, rfl⟩ hnA₁ hadj
        rw [hfr] at hadj
        rcases hadj with ⟨p, q, _, _, hq⟩ | ⟨p, q, _, hLp, _, hp, _⟩
        · have ⟨rfl, hXp⟩ := (hglue q v (hK₂L v hv)).mp hq.symm
          exact hnA₁ ⟨q, hXK₁ q hXp, hq.symm⟩
        · have ⟨rfl, hXu⟩ := (hglue u p hLp).mp hp
          exact hnA₂ ⟨u, hXK₂ u hXu, hp.symm⟩
      have hsum : hFunc M₂.frame (unionSet A₁ A₂) =
          fun T => ((hFunc M₂.frame A₁ T + hFunc M₂.frame A₂ T) + (- hFunc M₂.frame (interSet A₁ A₂) T)) +
                   (-1 : Int) * tVec A₁ A₂ T := by
        funext T
        have hu := hFunc_union M₂.frame A₁ A₂ hcross T
        omega
      rw [hsum]
      exact InConeWQ_on.add (InConeWQ_on.add (InConeWQ_on.add h1 h2) hnegI) hnegT

/-- Szegedy's Corollary 5.1: Every reflection complex in C is thick. -/
theorem inClassC_isThick {m : Nat} {M : BHypergraph m} (hC : InClassC M) : IsThick M :=
  inClassC_edges_thick hC (fun _ => True) (rc_univ_edge hC.toReflectionComplex)

/-- Szegedy's Corollary 5.1: Every graph in R is a thick graph (R ⊆ Thick). -/
theorem inClassR_implies_thick {m : Nat} (G : SimpleGraph m) (hR : InClassR G) :
    IsThickGraph G := by
  rcases hR with ⟨k, M, hC, iso⟩
  exact ⟨k, M, hC.toReflectionComplex, inClassC_isThick hC, iso⟩

/-! ## Section 7: Hypercubes Are Thick (Szegedy Cor 6.1) & Complete Resolution -/

/-- Blow-up map S ↦ S × {0, 1} from subsets of Fin m to subsets of Fin (2 * m). -/
def blowUp {m : Nat} (S : Fin m → Prop) : Fin (2 * m) → Prop :=
  fun w => S ⟨w.val / 2, by omega⟩

theorem blowUp_inj {m : Nat} {S₁ S₂ : Fin m → Prop} (h : blowUp S₁ = blowUp S₂) : S₁ = S₂ := by
  funext u
  have hu := congrFun h ⟨2 * u.val, by omega⟩
  dsimp only [blowUp] at hu
  have hdiv : (2 * u.val) / 2 = u.val := by omega
  have hfin : (⟨(2 * u.val) / 2, by omega⟩ : Fin m) = u := Fin.ext hdiv
  rw [hfin] at hu
  exact hu

theorem blowUp_empty {m : Nat} : blowUp (emptySet (m := m)) = emptySet := by
  funext w; rfl

theorem blowUp_univ {m : Nat} : blowUp (fun _ : Fin m => True) = fun _ : Fin (2 * m) => True := by
  funext w; rfl

theorem blowUp_union {m : Nat} (A B : Fin m → Prop) :
    blowUp (unionSet A B) = unionSet (blowUp A) (blowUp B) := by
  funext w; rfl

theorem blowUp_inter {m : Nat} (A B : Fin m → Prop) :
    blowUp (interSet A B) = interSet (blowUp A) (blowUp B) := by
  funext w; rfl

/-- The prism graph G □ K₂ on Fin (2 * m), with vertex (v, b) encoded as 2 * v + b. -/
def prismGraph {m : Nat} (G : SimpleGraph m) : SimpleGraph (2 * m) where
  adj a b :=
    (a.val / 2 = b.val / 2 ∧ a.val % 2 ≠ b.val % 2) ∨
    (a.val % 2 = b.val % 2 ∧ G.adj ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩)
  symm a b h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, G.symm _ _ h2⟩
  loopless a h := by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 rfl
    · exact G.loopless _ h2

/-- Lift a map τ : Fin m → Fin m' to Fin (2 * m) → Fin (2 * m') via (v, b) ↦ (τ v, b). -/
def liftMap {m m' : Nat} (τ : Fin m → Fin m') : Fin (2 * m) → Fin (2 * m') :=
  fun w => ⟨2 * (τ ⟨w.val / 2, by omega⟩).val + w.val % 2, by
    have := (τ ⟨w.val / 2, by omega⟩).isLt; omega⟩

theorem imgSet_liftMap_blowUp {m m' : Nat} (τ : Fin m → Fin m') (K : Fin m → Prop) :
    imgSet (liftMap τ) (blowUp K) = blowUp (imgSet τ K) := by
  funext w; apply propext; constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only [blowUp, liftMap]
    have hdiv : (2 * (τ ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2 = (τ ⟨x.val / 2, by omega⟩).val := by omega
    refine ⟨⟨x.val / 2, by omega⟩, hx, Fin.ext (by simp; omega)⟩
  · rintro ⟨v, hv, htv⟩
    refine ⟨⟨2 * v.val + w.val % 2, by omega⟩, ?_, ?_⟩
    · dsimp only [blowUp]
      have hfin : (⟨(2 * v.val + w.val % 2) / 2, by omega⟩ : Fin m) = v := Fin.ext (by simp; omega)
      rw [hfin]; exact hv
    · apply Fin.ext; dsimp only [liftMap]
      have hfin : (⟨(2 * v.val + w.val % 2) / 2, by omega⟩ : Fin m) = v := Fin.ext (by simp; omega)
      rw [hfin]
      have htv_val : (τ v).val = w.val / 2 := congrArg Fin.val htv
      omega

/-- Explicit reflection complex rcC4Prism in C whose frame is prismGraph trivialRC.frame (0-1-3-2-0). -/
private def τ₁_C4p : Fin 3 → Fin 4 := fun i =>
  if i.val = 2 then ⟨3, by omega⟩ else ⟨i.val, by omega⟩
private def τ₂_C4p : Fin 3 → Fin 4 := fun i =>
  if i.val = 1 then ⟨2, by omega⟩ else if i.val = 2 then ⟨3, by omega⟩ else ⟨0, by omega⟩

private def rcC4Prism : BHypergraph 4 :=
  mkReflection rcP3 (fun _ => True) (fun i => i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩) τ₁_C4p τ₂_C4p

private theorem rcC4Prism_step :
    IsReflectionStep rcP3 (fun _ => True)
      (fun i => i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩) rcC4Prism := by
  refine mkReflection_step rcP3 _ _ τ₁_C4p τ₂_C4p
    (rc_univ_edge rcP3_inC.toReflectionComplex) (fun _ _ => trivial)
    (by decide) (fun u v _ _ => (by decide : ∀ a b : Fin 3, τ₂_C4p a = τ₂_C4p b → a = b) u v)
    (fun u v _ => (by decide : ∀ a b : Fin 3, τ₁_C4p a = τ₂_C4p b ↔ a = b ∧ (a = ⟨0, by omega⟩ ∨ a = ⟨2, by omega⟩)) u v)
    (fun w => by
      have h : ∀ x : Fin 4, (∃ u : Fin 3, τ₁_C4p u = x) ∨ (∃ v : Fin 3, τ₂_C4p v = x) := by decide
      rcases h w with ⟨u, hu⟩ | ⟨v, hv⟩
      · exact Or.inl ⟨u, hu⟩
      · exact Or.inr ⟨v, trivial, hv⟩)

private theorem rcC4Prism_inC : InClassC rcC4Prism :=
  InClassC.step rcP3_inC rcC4Prism_step
    (isForest_of_le_two _ _ ⟨0, by omega⟩ ⟨2, by omega⟩ (fun _ h => h))

private def c4PrismAdjBool (a b : Fin 4) : Bool :=
  (a.val / 2 == b.val / 2 && a.val % 2 != b.val % 2) ||
  (a.val % 2 == b.val % 2 && a.val / 2 != b.val / 2)

private theorem rcC4Prism_frame_eq (a b : Fin 4) :
    rcC4Prism.frame.adj a b ↔ (prismGraph trivialRC.frame).adj a b := by
  have hfr := frame_reflection_step (M' := rcC4Prism) (L := fun _ => True)
    (X := fun i => i = ⟨0, by omega⟩ ∨ i = ⟨2, by omega⟩)
    rcP3_inC.toReflectionComplex
    (by decide : ∀ u v : Fin 3, τ₁_C4p u = τ₁_C4p v → u = v)
    (fun u v _ _ => (by decide : ∀ a b : Fin 3, τ₂_C4p a = τ₂_C4p b → a = b) u v)
    (fun _ => Iff.rfl) a b
  rw [hfr]
  have h1 : ∀ x y : Fin 4,
      ((∃ u v : Fin 3, p3AdjBool u v = true ∧ x = τ₁_C4p u ∧ y = τ₁_C4p v) ∨
       (∃ u v : Fin 3, p3AdjBool u v = true ∧ x = τ₂_C4p u ∧ y = τ₂_C4p v)) ↔ c4PrismAdjBool x y = true := by
    decide
  have h2 : (prismGraph trivialRC.frame).adj a b ↔ c4PrismAdjBool a b = true := by
    dsimp only [prismGraph, c4PrismAdjBool]
    rw [trivialRC_adj_iff]
    simp [Fin.ext_iff]
  rw [h2, ← h1 a b]
  constructor
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, _, _, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (rcP3_adj_iff u v).mp huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (rcP3_adj_iff u v).mp huv, rfl, rfl⟩
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
    · exact Or.inl ⟨u, v, (rcP3_adj_iff u v).mpr huv, rfl, rfl⟩
    · exact Or.inr ⟨u, v, (rcP3_adj_iff u v).mpr huv, trivial, trivial, rfl, rfl⟩

/-- C_4-subdivision of any reflection complex M produces a reflection complex Mhat on Fin (2 * m)
    whose frame is M.frame □ K₂ and whose edge-squares are locally thick. -/
private theorem subdivC4_exists {m : Nat} {M : BHypergraph m} (hRC : IsReflectionComplex M) :
    ∃ Mhat : BHypergraph (2 * m),
      IsReflectionComplex Mhat ∧
      (∀ a b, Mhat.frame.adj a b ↔ (prismGraph M.frame).adj a b) ∧
      (∀ K, M.E K → Mhat.E (blowUp K)) ∧
      (∀ A₁ A₂, M.B A₁ A₂ → Mhat.B (blowUp A₁) (blowUp A₂)) ∧
      (∀ u v, M.frame.adj u v →
        InConeWQ_on Mhat.B (blowUp (pairSet u v)) (hFunc Mhat.frame (blowUp (pairSet u v)))) := by
  induction hRC with
  | trivial =>
    refine ⟨rcC4Prism, rcC4Prism_inC.toReflectionComplex, rcC4Prism_frame_eq, ?_, ?_, ?_⟩
    · intro K hK
      dsimp only [trivialRC] at hK; subst hK
      rw [blowUp_univ]
      exact rc_univ_edge rcC4Prism_inC.toReflectionComplex
    · intro _ _ h; exact False.elim h
    · intro u v huv
      have hpair : pairSet u v = fun _ : Fin 2 => True := by
        have hne : u ≠ v := huv.1
        funext w; apply propext; constructor
        · intro _; trivial
        · intro _
          have : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
          exact this u v w hne
      rw [hpair, blowUp_univ]
      exact inClassC_isThick rcC4Prism_inC
  | @step m₁ m₂ M₁ M₂ L X hRC₁ hstep ih =>
    rcases ih with ⟨Mhat₁, hRCh₁, hfrh₁, hEh₁, hBh₁, hsq₁⟩
    rcases hstep with ⟨hEL, hsub, τ₁, τ₂, hτ₁, hτ₂, hglue, hsurj, hE', hB'⟩
    have hfr := frame_reflection_step hRC₁ hτ₁ hτ₂ hE'
    let tauh₁ := liftMap τ₁
    let tauh₂ := liftMap τ₂
    let Mhat₂ := mkReflection Mhat₁ (blowUp L) (blowUp X) tauh₁ tauh₂
    have htauh₁_inj : ∀ u v : Fin (2 * m₁), tauh₁ u = tauh₁ v → u = v := by
      intro u v h
      have hval : 2 * (τ₁ ⟨u.val / 2, by omega⟩).val + u.val % 2 =
                  2 * (τ₁ ⟨v.val / 2, by omega⟩).val + v.val % 2 := Fin.mk.inj h
      have hmod : u.val % 2 = v.val % 2 := by omega
      have hdiv : (τ₁ ⟨u.val / 2, by omega⟩).val = (τ₁ ⟨v.val / 2, by omega⟩).val := by omega
      have hq : u.val / 2 = v.val / 2 := Fin.mk.inj (hτ₁ _ _ (Fin.ext hdiv))
      exact Fin.ext (by omega)
    have htauh₂_inj : ∀ u v : Fin (2 * m₁), blowUp L u → blowUp L v → tauh₂ u = tauh₂ v → u = v := by
      intro u v hLu hLv h
      have hval : 2 * (τ₂ ⟨u.val / 2, by omega⟩).val + u.val % 2 =
                  2 * (τ₂ ⟨v.val / 2, by omega⟩).val + v.val % 2 := Fin.mk.inj h
      have hmod : u.val % 2 = v.val % 2 := by omega
      have hdiv : (τ₂ ⟨u.val / 2, by omega⟩).val = (τ₂ ⟨v.val / 2, by omega⟩).val := by omega
      have hq : u.val / 2 = v.val / 2 := Fin.mk.inj (hτ₂ _ _ hLu hLv (Fin.ext hdiv))
      exact Fin.ext (by omega)
    have hsteph : IsReflectionStep Mhat₁ (blowUp L) (blowUp X) Mhat₂ := by
      refine mkReflection_step Mhat₁ (blowUp L) (blowUp X) tauh₁ tauh₂
        (hEh₁ L hEL) (fun w hw => hsub _ hw) htauh₁_inj htauh₂_inj ?_ ?_
      · intro u v hLv
        constructor
        · intro h
          have hval : 2 * (τ₁ ⟨u.val / 2, by omega⟩).val + u.val % 2 =
                      2 * (τ₂ ⟨v.val / 2, by omega⟩).val + v.val % 2 := Fin.mk.inj h
          have hmod : u.val % 2 = v.val % 2 := by omega
          have hdiv : (τ₁ ⟨u.val / 2, by omega⟩).val = (τ₂ ⟨v.val / 2, by omega⟩).val := by omega
          have ⟨huv, hXu⟩ := (hglue _ _ hLv).mp (Fin.ext hdiv)
          have hq : u.val / 2 = v.val / 2 := Fin.mk.inj huv
          exact ⟨Fin.ext (by omega), hXu⟩
        · rintro ⟨rfl, hXu⟩
          have heq : τ₁ ⟨u.val / 2, by omega⟩ = τ₂ ⟨u.val / 2, by omega⟩ :=
            (hglue _ _ hLv).mpr ⟨rfl, hXu⟩
          exact Fin.ext (by dsimp only [tauh₁, tauh₂, liftMap]; rw [heq])
      · intro w
        rcases hsurj ⟨w.val / 2, by omega⟩ with ⟨u, hu⟩ | ⟨v, hLv, hv⟩
        · left
          refine ⟨⟨2 * u.val + w.val % 2, by omega⟩, Fin.ext ?_⟩
          dsimp only [tauh₁, liftMap]
          have hfin : (⟨(2 * u.val + w.val % 2) / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by simp; omega)
          rw [hfin]
          have huv : (τ₁ u).val = w.val / 2 := congrArg Fin.val hu
          omega
        · right
          refine ⟨⟨2 * v.val + w.val % 2, by omega⟩, ?_, Fin.ext ?_⟩
          · dsimp only [blowUp]
            have hfin : (⟨(2 * v.val + w.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
            rw [hfin]; exact hLv
          · dsimp only [tauh₂, liftMap]
            have hfin : (⟨(2 * v.val + w.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
            rw [hfin]
            have hvv : (τ₂ v).val = w.val / 2 := congrArg Fin.val hv
            omega
    have hfrh₂ := frame_reflection_step (M' := Mhat₂) (L := blowUp L) (X := blowUp X)
      hRCh₁ htauh₁_inj htauh₂_inj (fun _ => Iff.rfl)
    have hfr_prism : ∀ a b : Fin (2 * m₂), Mhat₂.frame.adj a b ↔ (prismGraph M₂.frame).adj a b := by
      intro a b
      rw [hfrh₂]
      constructor
      · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, _, _, rfl, rfl⟩)
        · rw [hfrh₁] at huv
          dsimp only [prismGraph, tauh₁, liftMap] at huv ⊢
          rcases huv with ⟨hdiv, hmod⟩ | ⟨hmod, hadj⟩
          · left
            have hfin : (⟨u.val / 2, by omega⟩ : Fin m₁) = ⟨v.val / 2, by omega⟩ := Fin.ext hdiv
            rw [hfin]; omega
          · right
            refine ⟨by omega, (hfr _ _).mpr (Or.inl ⟨⟨u.val / 2, by omega⟩, ⟨v.val / 2, by omega⟩, hadj, ?_, ?_⟩)⟩
            · exact Fin.ext (by simp; omega)
            · exact Fin.ext (by simp; omega)
        · rw [hfrh₁] at huv
          dsimp only [prismGraph, tauh₂, liftMap] at huv ⊢
          rcases huv with ⟨hdiv, hmod⟩ | ⟨hmod, hadj⟩
          · left
            have hfin : (⟨u.val / 2, by omega⟩ : Fin m₁) = ⟨v.val / 2, by omega⟩ := Fin.ext hdiv
            rw [hfin]; omega
          · right
            refine ⟨by omega, (hfr _ _).mpr (Or.inr ⟨⟨u.val / 2, by omega⟩, ⟨v.val / 2, by omega⟩, hadj, ‹_›, ‹_›, ?_, ?_⟩)⟩
            · exact Fin.ext (by simp; omega)
            · exact Fin.ext (by simp; omega)
      · rintro (⟨hdiv, hmod⟩ | ⟨hmod, hadj⟩)
        · rcases hsurj ⟨a.val / 2, by omega⟩ with ⟨u, hu⟩ | ⟨v, hLv, hv⟩
          · left
            let u₁ : Fin (2 * m₁) := ⟨2 * u.val + a.val % 2, by omega⟩
            let u₂ : Fin (2 * m₁) := ⟨2 * u.val + b.val % 2, by omega⟩
            refine ⟨u₁, u₂, (hfrh₁ u₁ u₂).mpr (Or.inl ⟨by dsimp only [u₁, u₂]; omega, by dsimp only [u₁, u₂]; omega⟩), ?_, ?_⟩
            · apply Fin.ext; dsimp only [tauh₁, liftMap, u₁]
              have hfin : (⟨(2 * u.val + a.val % 2) / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hu; dsimp only at this; omega
            · apply Fin.ext; dsimp only [tauh₁, liftMap, u₂]
              have hfin : (⟨(2 * u.val + b.val % 2) / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hu; dsimp only at this; omega
          · right
            let v₁ : Fin (2 * m₁) := ⟨2 * v.val + a.val % 2, by omega⟩
            let v₂ : Fin (2 * m₁) := ⟨2 * v.val + b.val % 2, by omega⟩
            have hv₁L : blowUp L v₁ := by
              dsimp only [blowUp, v₁]
              have hfin : (⟨(2 * v.val + a.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; exact hLv
            have hv₂L : blowUp L v₂ := by
              dsimp only [blowUp, v₂]
              have hfin : (⟨(2 * v.val + b.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; exact hLv
            refine ⟨v₁, v₂, (hfrh₁ v₁ v₂).mpr (Or.inl ⟨by dsimp only [v₁, v₂]; omega, by dsimp only [v₁, v₂]; omega⟩), hv₁L, hv₂L, ?_, ?_⟩
            · apply Fin.ext; dsimp only [tauh₂, liftMap, v₁]
              have hfin : (⟨(2 * v.val + a.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hv; dsimp only at this; omega
            · apply Fin.ext; dsimp only [tauh₂, liftMap, v₂]
              have hfin : (⟨(2 * v.val + b.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hv; dsimp only at this; omega
        · rw [hfr] at hadj
          rcases hadj with ⟨u, v, huv, hu, hv⟩ | ⟨u, v, huv, hLu, hLv, hu, hv⟩
          · left
            let u₁ : Fin (2 * m₁) := ⟨2 * u.val + a.val % 2, by omega⟩
            let v₁ : Fin (2 * m₁) := ⟨2 * v.val + b.val % 2, by omega⟩
            refine ⟨u₁, v₁, (hfrh₁ u₁ v₁).mpr (Or.inr ⟨by dsimp only [u₁, v₁]; omega, ?_⟩), ?_, ?_⟩
            · have h1 : (⟨u₁.val / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by dsimp only [u₁]; omega)
              have h2 : (⟨v₁.val / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by dsimp only [v₁]; omega)
              rw [h1, h2]; exact huv
            · apply Fin.ext; dsimp only [tauh₁, liftMap, u₁]
              have hfin : (⟨(2 * u.val + a.val % 2) / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hu; dsimp only at this; omega
            · apply Fin.ext; dsimp only [tauh₁, liftMap, v₁]
              have hfin : (⟨(2 * v.val + b.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hv; dsimp only at this; omega
          · right
            let u₁ : Fin (2 * m₁) := ⟨2 * u.val + a.val % 2, by omega⟩
            let v₁ : Fin (2 * m₁) := ⟨2 * v.val + b.val % 2, by omega⟩
            have hu₁L : blowUp L u₁ := by
              dsimp only [blowUp, u₁]
              have hfin : (⟨(2 * u.val + a.val % 2) / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by simp; omega)
              rw [hfin]; exact hLu
            have hv₁L : blowUp L v₁ := by
              dsimp only [blowUp, v₁]
              have hfin : (⟨(2 * v.val + b.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; exact hLv
            refine ⟨u₁, v₁, (hfrh₁ u₁ v₁).mpr (Or.inr ⟨by dsimp only [u₁, v₁]; omega, ?_⟩), hu₁L, hv₁L, ?_, ?_⟩
            · have h1 : (⟨u₁.val / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by dsimp only [u₁]; omega)
              have h2 : (⟨v₁.val / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by dsimp only [v₁]; omega)
              rw [h1, h2]; exact huv
            · apply Fin.ext; dsimp only [tauh₂, liftMap, u₁]
              have hfin : (⟨(2 * u.val + a.val % 2) / 2, by omega⟩ : Fin m₁) = u := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hu; dsimp only at this; omega
            · apply Fin.ext; dsimp only [tauh₂, liftMap, v₁]
              have hfin : (⟨(2 * v.val + b.val % 2) / 2, by omega⟩ : Fin m₁) = v := Fin.ext (by simp; omega)
              rw [hfin]; have := congrArg Fin.val hv; dsimp only at this; omega
    -- Induced embeddings along tauh₁ and tauh₂ (on blowUp L)
    have hembh₁ : ∀ a b : Fin (2 * m₁), Mhat₁.frame.adj a b ↔ Mhat₂.frame.adj (tauh₁ a) (tauh₁ b) := by
      intro a b; rw [hfrh₂]; constructor
      · intro h; exact Or.inl ⟨a, b, h, rfl, rfl⟩
      · rintro (⟨p, q, hpq, hp, hq⟩ | ⟨p, q, hpq, hLp, hLq, hp, hq⟩)
        · rw [htauh₁_inj a p hp, htauh₁_inj b q hq]; exact hpq
        · rcases hsteph with ⟨_, _, _, _, _, _, hglueh, _, _, _⟩
          -- Direct check via hglue on quotient
          have hp_val : 2 * (τ₁ ⟨a.val / 2, by omega⟩).val + a.val % 2 =
                        2 * (τ₂ ⟨p.val / 2, by omega⟩).val + p.val % 2 := Fin.mk.inj hp
          have hq_val : 2 * (τ₁ ⟨b.val / 2, by omega⟩).val + b.val % 2 =
                        2 * (τ₂ ⟨q.val / 2, by omega⟩).val + q.val % 2 := Fin.mk.inj hq
          have ⟨ha_eq, _⟩ := (hglue ⟨a.val / 2, by omega⟩ ⟨p.val / 2, by omega⟩ hLp).mp (Fin.ext (by omega))
          have ⟨hb_eq, _⟩ := (hglue ⟨b.val / 2, by omega⟩ ⟨q.val / 2, by omega⟩ hLq).mp (Fin.ext (by omega))
          have ha' : a = p := Fin.ext (by have := Fin.mk.inj ha_eq; omega)
          have hb' : b = q := Fin.ext (by have := Fin.mk.inj hb_eq; omega)
          rw [ha', hb']; exact hpq
    have hembh₂ : ∀ a b : Fin (2 * m₁), blowUp L a → blowUp L b →
        (Mhat₁.frame.adj a b ↔ Mhat₂.frame.adj (tauh₂ a) (tauh₂ b)) := by
      intro a b hLa hLb; rw [hfrh₂]; constructor
      · intro h; exact Or.inr ⟨a, b, h, hLa, hLb, rfl, rfl⟩
      · rintro (⟨p, q, hpq, hp, hq⟩ | ⟨p, q, hpq, hLp, hLq, hp, hq⟩)
        · have hp_val : 2 * (τ₂ ⟨a.val / 2, by omega⟩).val + a.val % 2 =
                        2 * (τ₁ ⟨p.val / 2, by omega⟩).val + p.val % 2 := Fin.mk.inj hp
          have hq_val : 2 * (τ₂ ⟨b.val / 2, by omega⟩).val + b.val % 2 =
                        2 * (τ₁ ⟨q.val / 2, by omega⟩).val + q.val % 2 := Fin.mk.inj hq
          have ⟨ha_eq, _⟩ := (hglue ⟨p.val / 2, by omega⟩ ⟨a.val / 2, by omega⟩ hLa).mp (Fin.ext (by omega))
          have ⟨hb_eq, _⟩ := (hglue ⟨q.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ hLb).mp (Fin.ext (by omega))
          have ha' : a = p := Fin.ext (by have := Fin.mk.inj ha_eq; omega)
          have hb' : b = q := Fin.ext (by have := Fin.mk.inj hb_eq; omega)
          rw [ha', hb']; exact hpq
        · rw [htauh₂_inj a p hLa hLp hp, htauh₂_inj b q hLb hLq hq]; exact hpq
    refine ⟨Mhat₂, IsReflectionComplex.step hRCh₁ hsteph, hfr_prism, ?_, ?_, ?_⟩
    · intro K hK
      rw [hE'] at hK
      rcases hK with ⟨K₁, hK₁, rfl⟩ | ⟨K₁, hK₁, hK₁L, rfl⟩ | ⟨K₁, K₂, hK₁, hK₂, hK₂L, hXK₁, hXK₂, rfl⟩
      · exact Or.inl ⟨blowUp K₁, hEh₁ K₁ hK₁, (imgSet_liftMap_blowUp τ₁ K₁).symm⟩
      · exact Or.inr (Or.inl ⟨blowUp K₁, hEh₁ K₁ hK₁, fun w hw => hK₁L _ hw,
          (imgSet_liftMap_blowUp τ₂ K₁).symm⟩)
      · exact Or.inr (Or.inr ⟨blowUp K₁, blowUp K₂, hEh₁ K₁ hK₁, hEh₁ K₂ hK₂,
          fun w hw => hK₂L _ hw, fun w hw => hXK₁ _ hw, fun w hw => hXK₂ _ hw,
          by rw [imgSet_liftMap_blowUp, imgSet_liftMap_blowUp, blowUp_union]⟩)
    · intro A₁ A₂ hB
      rw [hB'] at hB
      rcases hB with ⟨P₁, P₂, hP, rfl, rfl⟩ | ⟨P₁, P₂, hP, h1, h2, rfl, rfl⟩ |
                    ⟨K₁, K₂, hK₁, hK₂, hK₂L, hXK₁, hXK₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨blowUp P₁, blowUp P₂, hBh₁ P₁ P₂ hP,
          (imgSet_liftMap_blowUp τ₁ P₁).symm, (imgSet_liftMap_blowUp τ₁ P₂).symm⟩
      · exact Or.inr (Or.inl ⟨blowUp P₁, blowUp P₂, hBh₁ P₁ P₂ hP,
          fun w hw => h1 _ hw, fun w hw => h2 _ hw,
          (imgSet_liftMap_blowUp τ₂ P₁).symm, (imgSet_liftMap_blowUp τ₂ P₂).symm⟩)
      · exact Or.inr (Or.inr ⟨blowUp K₁, blowUp K₂, hEh₁ K₁ hK₁, hEh₁ K₂ hK₂,
          fun w hw => hK₂L _ hw, fun w hw => hXK₁ _ hw, fun w hw => hXK₂ _ hw,
          Or.inl ⟨(imgSet_liftMap_blowUp τ₁ K₁).symm, (imgSet_liftMap_blowUp τ₂ K₂).symm⟩⟩)
      · exact Or.inr (Or.inr ⟨blowUp K₁, blowUp K₂, hEh₁ K₁ hK₁, hEh₁ K₂ hK₂,
          fun w hw => hK₂L _ hw, fun w hw => hXK₁ _ hw, fun w hw => hXK₂ _ hw,
          Or.inr ⟨(imgSet_liftMap_blowUp τ₂ K₂).symm, (imgSet_liftMap_blowUp τ₁ K₁).symm⟩⟩)
    · intro a b hab
      rw [hfr] at hab
      rcases hab with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, hLu, hLv, rfl, rfl⟩
      · have hpair : imgSet tauh₁ (blowUp (pairSet u v)) = blowUp (pairSet (τ₁ u) (τ₁ v)) := by
          rw [imgSet_liftMap_blowUp]; congr 1
          funext w; apply propext; constructor
          · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨u, Or.inl rfl, rfl⟩; exact ⟨v, Or.inr rfl, rfl⟩
        have hpf := (hsq₁ u v huv).pushforward (B' := Mhat₂.B) (U' := imgSet tauh₁ (blowUp (pairSet u v))) (imgSet tauh₁)
          (fun _ _ h1 h2 h => imgSet_inj_on (fun x y _ _ hx => htauh₁_inj x y hx) h1 h2 h)
          (fun S hS w (hw : imgSet tauh₁ S w) => by rcases hw with ⟨x, hx, rfl⟩; exact ⟨x, hS x hx, rfl⟩)
          (imgSet_empty tauh₁) (fun A₁ A₂ _ _ => imgSet_union tauh₁ A₁ A₂)
          (fun A₁ A₂ h1 h2 => imgSet_inter_on (fun x y _ _ hx => htauh₁_inj x y hx) h1 h2)
          (fun A₁ A₂ _ _ hB => Or.inl ⟨A₁, A₂, hB, rfl, rfl⟩)
        rw [pushFuncOn_hFunc_of_emb tauh₁ (fun x y _ _ hx => htauh₁_inj x y hx) (fun x y _ _ => hembh₁ x y)] at hpf
        rwa [hpair] at hpf
      · have hpair : imgSet tauh₂ (blowUp (pairSet u v)) = blowUp (pairSet (τ₂ u) (τ₂ v)) := by
          rw [imgSet_liftMap_blowUp]; congr 1
          funext w; apply propext; constructor
          · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨u, Or.inl rfl, rfl⟩; exact ⟨v, Or.inr rfl, rfl⟩
        have hsubL : ∀ w, blowUp (pairSet u v) w → blowUp L w := by
          intro w hw; dsimp only [blowUp, pairSet] at hw ⊢
          rcases hw with h1 | h2
          · rw [h1]; exact hLu
          · rw [h2]; exact hLv
        have hpf := (hsq₁ u v huv).pushforward (B' := Mhat₂.B) (U' := imgSet tauh₂ (blowUp (pairSet u v))) (imgSet tauh₂)
          (fun _ _ h1 h2 h => imgSet_inj_on (fun x y hx hy => htauh₂_inj x y (hsubL x hx) (hsubL y hy)) h1 h2 h)
          (fun S hS w (hw : imgSet tauh₂ S w) => by rcases hw with ⟨x, hx, rfl⟩; exact ⟨x, hS x hx, rfl⟩)
          (imgSet_empty tauh₂) (fun A₁ A₂ _ _ => imgSet_union tauh₂ A₁ A₂)
          (fun A₁ A₂ h1 h2 => imgSet_inter_on (fun x y hx hy => htauh₂_inj x y (hsubL x hx) (hsubL y hy)) h1 h2)
          (fun A₁ A₂ h1 h2 hB => Or.inr (Or.inl ⟨A₁, A₂, hB,
            fun w hw => hsubL w (h1 w hw), fun w hw => hsubL w (h2 w hw), rfl, rfl⟩))
        rw [pushFuncOn_hFunc_of_emb tauh₂
          (fun x y hx hy => htauh₂_inj x y (hsubL x hx) (hsubL y hy))
          (fun x y hx hy => hembh₂ x y (hsubL x hx) (hsubL y hy))] at hpf
        rwa [hpair] at hpf

/-- Finite sum of elements in InConeWQ_on stays in InConeWQ_on. -/
private theorem InConeWQ_on.sumFin {m k : Nat}
    {B : (Fin m → Prop) → (Fin m → Prop) → Prop} {U : Fin m → Prop}
    (F : Fin k → SetFunc m) (hF : ∀ i : Fin k, InConeWQ_on B U (F i)) :
    InConeWQ_on B U (fun S => sumFin (fun i => F i S)) := by
  induction k with
  | zero => exact InConeWQ_on.zero
  | succ k ih =>
    have hprev := ih (fun i : Fin k => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                     (fun i => hF ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    exact InConeWQ_on.add hprev (hF ⟨k, Nat.lt_succ_self k⟩)

/-- Helper: hFunc of a 4-cycle blowUp (pairSet u v) in prismGraph G (for G.adj u v). -/
private theorem hFunc_prism_square {m : Nat} (G : SimpleGraph m) {u v : Fin m}
    (hlt : u.val < v.val) (hadj : G.adj u v) (T : Fin (2 * m) → Prop) :
    hFunc (prismGraph G) (blowUp (pairSet u v)) T =
      - indicator (blowUp (pairSet u v)) T
      + indicator (blowUp (singletonSet u)) T
      + indicator (blowUp (singletonSet v)) T
      + indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) T
      + indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T
      - indicator (singletonSet ⟨2 * u.val, by omega⟩) T
      - indicator (singletonSet ⟨2 * u.val + 1, by omega⟩) T
      - indicator (singletonSet ⟨2 * v.val, by omega⟩) T
      - indicator (singletonSet ⟨2 * v.val + 1, by omega⟩) T := by
  let u0 : Fin (2 * m) := ⟨2 * u.val, by omega⟩
  let u1 : Fin (2 * m) := ⟨2 * u.val + 1, by omega⟩
  let v0 : Fin (2 * m) := ⟨2 * v.val, by omega⟩
  let v1 : Fin (2 * m) := ⟨2 * v.val + 1, by omega⟩
  let Sq := blowUp (pairSet u v)
  have hSq_iff : ∀ w : Fin (2 * m), Sq w ↔ w = u0 ∨ w = u1 ∨ w = v0 ∨ w = v1 := by
    intro w; dsimp only [Sq, blowUp, pairSet, u0, u1, v0, v1]
    constructor
    · rintro (h | h)
      · have hw : w.val / 2 = u.val := Fin.mk.inj h
        by_cases hm : w.val % 2 = 0
        · exact Or.inl (Fin.ext (by simp; omega))
        · exact Or.inr (Or.inl (Fin.ext (by simp; omega)))
      · have hw : w.val / 2 = v.val := Fin.mk.inj h
        by_cases hm : w.val % 2 = 0
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp; omega))))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp; omega))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Fin.ext (by simp))
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp))
      · exact Or.inr (Fin.ext (by simp; omega))
  have hbu : blowUp (singletonSet u) = pairSet u0 u1 := by
    funext w; dsimp only [blowUp, singletonSet, pairSet, u0, u1]; apply propext; constructor
    · intro h; have hw : w.val / 2 = u.val := Fin.mk.inj h
      by_cases hm : w.val % 2 = 0
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp; omega))
    · rintro (rfl | rfl)
      · exact Fin.ext (by simp)
      · exact Fin.ext (by simp; omega)
  have hbv : blowUp (singletonSet v) = pairSet v0 v1 := by
    funext w; dsimp only [blowUp, singletonSet, pairSet, v0, v1]; apply propext; constructor
    · intro h; have hw : w.val / 2 = v.val := Fin.mk.inj h
      by_cases hm : w.val % 2 = 0
      · exact Or.inl (Fin.ext (by simp; omega))
      · exact Or.inr (Fin.ext (by simp; omega))
    · rintro (rfl | rfl)
      · exact Fin.ext (by simp)
      · exact Fin.ext (by simp; omega)
  -- Helper: degIn (prismGraph G) Sq w = 2 for each of u0, u1, v0, v1
  have hdeg2 : ∀ w : Fin (2 * m), Sq w → degIn (prismGraph G) Sq w = 2 := by
    intro w hw
    have hnb_eq : ∀ a b c : Fin (2 * m), b ≠ c →
        (∀ x : Fin (2 * m), (Sq x ∧ (prismGraph G).adj a x) ↔ x = b ∨ x = c) →
        degIn (prismGraph G) Sq a = 2 := by
      intro a b c hbc hiff
      dsimp only [degIn]
      have heq : (fun x : Fin (2 * m) => Sq x ∧ (prismGraph G).adj a x) = fun x => x = b ∨ x = c :=
        funext fun x => propext (hiff x)
      rw [heq, countFin_disjoint_add _ _ (fun x ⟨h1, h2⟩ => hbc (h1.symm.trans h2)),
          countFin_singleton, countFin_singleton]
    rcases (hSq_iff w).mp hw with rfl | rfl | rfl | rfl
    · refine hnb_eq u0 u1 v0 (fun h => by have := Fin.mk.inj h; omega) (fun x => ?_)
      rw [hSq_iff x]; constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact False.elim ((prismGraph G).loopless _ h)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [u0, v1] at h1 <;> omega
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Or.inl ⟨by dsimp only [u0, u1]; omega, by dsimp only [u0, u1]; omega⟩⟩
        · refine ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr ⟨by dsimp only [u0, v0]; omega, ?_⟩⟩
          have h1 : (⟨u0.val / 2, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [u0]; omega)
          have h2 : (⟨v0.val / 2, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [v0]; omega)
          rw [h1, h2]; exact hadj
    · refine hnb_eq u1 u0 v1 (fun h => by have := Fin.mk.inj h; omega) (fun x => ?_)
      rw [hSq_iff x]; constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact Or.inl rfl
        · exact False.elim ((prismGraph G).loopless _ h)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [u1, v0] at h1 <;> omega
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl ⟨by dsimp only [u1, u0]; omega, by dsimp only [u1, u0]; omega⟩⟩
        · refine ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr ⟨by dsimp only [u1, v1]; omega, ?_⟩⟩
          have h1 : (⟨u1.val / 2, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [u1]; omega)
          have h2 : (⟨v1.val / 2, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [v1]; omega)
          rw [h1, h2]; exact hadj
    · refine hnb_eq v0 u0 v1 (fun h => by have := Fin.mk.inj h; omega) (fun x => ?_)
      rw [hSq_iff x]; constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact Or.inl rfl
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [v0, u1] at h1 <;> omega
        · exact False.elim ((prismGraph G).loopless _ h)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, Or.inr ⟨by dsimp only [v0, u0]; omega, ?_⟩⟩
          have h1 : (⟨v0.val / 2, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [v0]; omega)
          have h2 : (⟨u0.val / 2, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [u0]; omega)
          rw [h1, h2]; exact G.symm _ _ hadj
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl ⟨by dsimp only [v0, v1]; omega, by dsimp only [v0, v1]; omega⟩⟩
    · refine hnb_eq v1 u1 v0 (fun h => by have := Fin.mk.inj h; omega) (fun x => ?_)
      rw [hSq_iff x]; constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [v1, u0] at h1 <;> omega
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim ((prismGraph G).loopless _ h)
      · rintro (rfl | rfl)
        · refine ⟨Or.inr (Or.inl rfl), Or.inr ⟨by dsimp only [v1, u1]; omega, ?_⟩⟩
          have h1 : (⟨v1.val / 2, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [v1]; omega)
          have h2 : (⟨u1.val / 2, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [u1]; omega)
          rw [h1, h2]; exact G.symm _ _ hadj
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨by dsimp only [v1, v0]; omega, by dsimp only [v1, v0]; omega⟩⟩
  -- Vertex sum equals indicator u0 + indicator u1 + indicator v0 + indicator v1
  have hvert : sumFin (fun w : Fin (2 * m) =>
      if Sq w then ((degIn (prismGraph G) Sq w : Int) - 1) * indicator (singletonSet w) T else 0) =
      indicator (singletonSet u0) T + indicator (singletonSet u1) T +
      indicator (singletonSet v0) T + indicator (singletonSet v1) T := by
    have hsplit : (fun w : Fin (2 * m) =>
        if Sq w then ((degIn (prismGraph G) Sq w : Int) - 1) * indicator (singletonSet w) T else 0) =
        fun w => (if w = u0 then indicator (singletonSet u0) T else 0) +
                 (if w = u1 then indicator (singletonSet u1) T else 0) +
                 (if w = v0 then indicator (singletonSet v0) T else 0) +
                 (if w = v1 then indicator (singletonSet v1) T else 0) := by
      funext w
      by_cases hw : Sq w
      · have hd := hdeg2 w hw
        rcases (hSq_iff w).mp hw with rfl | rfl | rfl | rfl
        · have h1 : u0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
          have h2 : u0 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
          have h3 : u0 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
          simp [hw, hd, h1, h2, h3]
        · have h1 : u1 ≠ u0 := fun h => by have := Fin.mk.inj h; omega
          have h2 : u1 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
          have h3 : u1 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
          simp [hw, hd, h1, h2, h3]
        · have h1 : v0 ≠ u0 := fun h => by have := Fin.mk.inj h; omega
          have h2 : v0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
          have h3 : v0 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
          simp [hw, hd, h1, h2, h3]
        · have h1 : v1 ≠ u0 := fun h => by have := Fin.mk.inj h; omega
          have h2 : v1 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
          have h3 : v1 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
          simp [hw, hd, h1, h2, h3]
      · have h1 : w ≠ u0 := fun h => hw ((hSq_iff w).mpr (Or.inl h))
        have h2 : w ≠ u1 := fun h => hw ((hSq_iff w).mpr (Or.inr (Or.inl h)))
        have h3 : w ≠ v0 := fun h => hw ((hSq_iff w).mpr (Or.inr (Or.inr (Or.inl h))))
        have h4 : w ≠ v1 := fun h => hw ((hSq_iff w).mpr (Or.inr (Or.inr (Or.inr h))))
        simp [hw, h1, h2, h3, h4]
    rw [hsplit, sumFin_add, sumFin_add, sumFin_add,
        sumFin_single, sumFin_single, sumFin_single, sumFin_single]
  -- Edge sum equals indicator {u0,u1} + indicator {v0,v1} + indicator {u0,v0} + indicator {u1,v1}
  have hedge : sumFin (fun a : Fin (2 * m) => sumFin (fun b : Fin (2 * m) =>
      if a.val < b.val ∧ Sq a ∧ Sq b ∧ (prismGraph G).adj a b then indicator (pairSet a b) T else 0)) =
      indicator (pairSet u0 u1) T + indicator (pairSet v0 v1) T +
      indicator (pairSet u0 v0) T + indicator (pairSet u1 v1) T := by
    have hinner : ∀ a : Fin (2 * m), sumFin (fun b : Fin (2 * m) =>
        if a.val < b.val ∧ Sq a ∧ Sq b ∧ (prismGraph G).adj a b then indicator (pairSet a b) T else 0) =
        (if a = u0 then indicator (pairSet u0 u1) T + indicator (pairSet u0 v0) T else 0) +
        (if a = u1 then indicator (pairSet u1 v1) T else 0) +
        (if a = v0 then indicator (pairSet v0 v1) T else 0) := by
      intro a
      by_cases ha : Sq a
      · rcases (hSq_iff a).mp ha with rfl | rfl | rfl | rfl
        · have hne1 : u0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
          have hne2 : u0 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
          simp only [ite_true, hne1, hne2, ite_false, Int.add_zero]
          have hfb : (fun b : Fin (2 * m) =>
              if u0.val < b.val ∧ Sq u0 ∧ Sq b ∧ (prismGraph G).adj u0 b then indicator (pairSet u0 b) T else 0) =
              fun b => (if b = u1 then indicator (pairSet u0 u1) T else 0) +
                       (if b = v0 then indicator (pairSet u0 v0) T else 0) := by
            funext b
            by_cases hb : Sq b
            · rcases (hSq_iff b).mp hb with rfl | rfl | rfl | rfl
              · have : ¬ u0.val < u0.val := Nat.lt_irrefl _
                have h1 : u0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
                have h2 : u0 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
                simp [this, h1, h2]
              · have hc : u0.val < u1.val ∧ Sq u0 ∧ Sq u1 ∧ (prismGraph G).adj u0 u1 :=
                  ⟨by dsimp only [u0, u1]; omega, ha, hb, Or.inl ⟨by dsimp only [u0, u1]; omega, by dsimp only [u0, u1]; omega⟩⟩
                have h2 : u1 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
                simp [hc, h2]
              · have hadj' : (prismGraph G).adj u0 v0 := Or.inr ⟨by dsimp only [u0, v0]; omega, by
                  have h1 : (⟨u0.val / 2, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [u0]; omega)
                  have h2 : (⟨v0.val / 2, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [v0]; omega)
                  rw [h1, h2]; exact hadj⟩
                have hc : u0.val < v0.val ∧ Sq u0 ∧ Sq v0 ∧ (prismGraph G).adj u0 v0 :=
                  ⟨by dsimp only [u0, v0]; omega, ha, hb, hadj'⟩
                have h1 : v0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
                simp [hc, h1]
              · have hna : ¬ (prismGraph G).adj u0 v1 := by
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp only [u0, v1] at h1 <;> omega
                have h1 : v1 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
                have h2 : v1 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
                simp [hna, h1, h2]
            · have h1 : b ≠ u1 := fun h => hb ((hSq_iff b).mpr (Or.inr (Or.inl h)))
              have h2 : b ≠ v0 := fun h => hb ((hSq_iff b).mpr (Or.inr (Or.inr (Or.inl h))))
              simp [hb, h1, h2]
          rw [hfb, sumFin_add, sumFin_single, sumFin_single]
        · have hne1 : u1 ≠ u0 := fun h => by have := Fin.mk.inj h; omega
          have hne2 : u1 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
          simp only [ite_true, hne1, hne2, ite_false, Int.zero_add, Int.add_zero]
          have hfb : (fun b : Fin (2 * m) =>
              if u1.val < b.val ∧ Sq u1 ∧ Sq b ∧ (prismGraph G).adj u1 b then indicator (pairSet u1 b) T else 0) =
              fun b => if b = v1 then indicator (pairSet u1 v1) T else 0 := by
            funext b
            by_cases hb : Sq b
            · rcases (hSq_iff b).mp hb with rfl | rfl | rfl | rfl
              · have : ¬ u1.val < u0.val := by dsimp only [u0, u1]; omega
                have h1 : u0 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
                simp [this, h1]
              · have : ¬ u1.val < u1.val := Nat.lt_irrefl _
                have h1 : u1 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
                simp [this, h1]
              · have hna : ¬ (prismGraph G).adj u1 v0 := by
                  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> dsimp only [u1, v0] at h1 <;> omega
                have h1 : v0 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
                simp [hna, h1]
              · have hadj' : (prismGraph G).adj u1 v1 := Or.inr ⟨by dsimp only [u1, v1]; omega, by
                  have h1 : (⟨u1.val / 2, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [u1]; omega)
                  have h2 : (⟨v1.val / 2, by omega⟩ : Fin m) = v := Fin.ext (by dsimp only [v1]; omega)
                  rw [h1, h2]; exact hadj⟩
                have hc : u1.val < v1.val ∧ Sq u1 ∧ Sq v1 ∧ (prismGraph G).adj u1 v1 :=
                  ⟨by dsimp only [u1, v1]; omega, ha, hb, hadj'⟩
                simp [hc]
            · have h1 : b ≠ v1 := fun h => hb ((hSq_iff b).mpr (Or.inr (Or.inr (Or.inr h))))
              simp [hb, h1]
          rw [hfb, sumFin_single]
        · have hne1 : v0 ≠ u0 := fun h => by have := Fin.mk.inj h; omega
          have hne2 : v0 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
          simp only [ite_true, hne1, hne2, ite_false, Int.zero_add]
          have hfb : (fun b : Fin (2 * m) =>
              if v0.val < b.val ∧ Sq v0 ∧ Sq b ∧ (prismGraph G).adj v0 b then indicator (pairSet v0 b) T else 0) =
              fun b => if b = v1 then indicator (pairSet v0 v1) T else 0 := by
            funext b
            by_cases hb : Sq b
            · rcases (hSq_iff b).mp hb with rfl | rfl | rfl | rfl
              · have : ¬ v0.val < u0.val := by dsimp only [u0, v0]; omega
                have h1 : u0 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
                simp [this, h1]
              · have : ¬ v0.val < u1.val := by dsimp only [u1, v0]; omega
                have h1 : u1 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
                simp [this, h1]
              · have : ¬ v0.val < v0.val := Nat.lt_irrefl _
                have h1 : v0 ≠ v1 := fun h => by have := Fin.mk.inj h; omega
                simp [this, h1]
              · have hc : v0.val < v1.val ∧ Sq v0 ∧ Sq v1 ∧ (prismGraph G).adj v0 v1 :=
                  ⟨by dsimp only [v0, v1]; omega, ha, hb, Or.inl ⟨by dsimp only [v0, v1]; omega, by dsimp only [v0, v1]; omega⟩⟩
                simp [hc]
            · have h1 : b ≠ v1 := fun h => hb ((hSq_iff b).mpr (Or.inr (Or.inr (Or.inr h))))
              simp [hb, h1]
          rw [hfb, sumFin_single]
        · have hne1 : v1 ≠ u0 := fun h => by have := Fin.mk.inj h; omega
          have hne2 : v1 ≠ u1 := fun h => by have := Fin.mk.inj h; omega
          have hne3 : v1 ≠ v0 := fun h => by have := Fin.mk.inj h; omega
          simp only [hne1, hne2, hne3, ite_false, Int.add_zero]
          refine (sumFin_congr fun b => ?_).trans (sumFin_zero (2 * m))
          by_cases hb : Sq b
          · rcases (hSq_iff b).mp hb with rfl | rfl | rfl | rfl
            · have : ¬ v1.val < u0.val := by dsimp only [u0, v1]; omega
              simp [this]
            · have : ¬ v1.val < u1.val := by dsimp only [u1, v1]; omega
              simp [this]
            · have : ¬ v1.val < v0.val := by dsimp only [v0, v1]; omega
              simp [this]
            · have : ¬ v1.val < v1.val := Nat.lt_irrefl _
              simp [this]
          · simp [hb]
      · have hne1 : a ≠ u0 := fun h => ha ((hSq_iff a).mpr (Or.inl h))
        have hne2 : a ≠ u1 := fun h => ha ((hSq_iff a).mpr (Or.inr (Or.inl h)))
        have hne3 : a ≠ v0 := fun h => ha ((hSq_iff a).mpr (Or.inr (Or.inr (Or.inl h))))
        simp only [hne1, hne2, hne3, ite_false, Int.add_zero]
        refine (sumFin_congr fun b => ?_).trans (sumFin_zero (2 * m))
        simp [ha]
    rw [sumFin_congr hinner, sumFin_add, sumFin_add,
        sumFin_single, sumFin_single, sumFin_single]
    omega
  dsimp only [hFunc]
  rw [hedge, hvert, hbu, hbv]; dsimp only [Sq, u0, u1, v0, v1]; omega

/-- Key algebraic identity for C_4-subdivision (Szegedy Section 6, p. 9):
    h_{G □ K₂}(V̂) = γ*(h_G(V)) + ∑_{u < v, G.adj u v} h_{G □ K₂}({u, v} × {0, 1}). -/
private theorem hFunc_prism_decomp {m : Nat} (G : SimpleGraph m) (T : Fin (2 * m) → Prop) :
    hFunc (prismGraph G) (fun _ => True) T =
      pushFuncOn (fun _ => True) blowUp (hFunc G (fun _ => True)) T +
      sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ G.adj u v then hFunc (prismGraph G) (blowUp (pairSet u v)) T else 0)) := by
  -- Expand pushFuncOn of hFunc G univ into its 3 linear pieces
  have hpush_lin : pushFuncOn (fun _ => True) blowUp (hFunc G (fun _ => True)) T =
      - indicator (fun _ : Fin (2 * m) => True) T
      + sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
          if u.val < v.val ∧ G.adj u v then indicator (blowUp (pairSet u v)) T else 0))
      - sumFin (fun v : Fin m =>
          ((degIn G (fun _ => True) v : Int) - 1) * indicator (blowUp (singletonSet v)) T) := by
    have hsub : ∀ f₁ f₂ : SetFunc m,
        pushFuncOn (fun _ => True) blowUp (fun S => f₁ S - f₂ S) T =
        pushFuncOn (fun _ => True) blowUp f₁ T - pushFuncOn (fun _ => True) blowUp f₂ T := by
      intro f₁ f₂; dsimp only [pushFuncOn]
      by_cases h : ∃ S, (∀ v : Fin m, S v → True) ∧ blowUp S = T
      · simp only [h, dite_true]
      · simp only [h, dite_false]; omega
    have hneg : ∀ f : SetFunc m,
        pushFuncOn (fun _ => True) blowUp (fun S => - f S) T =
        - pushFuncOn (fun _ => True) blowUp f T := by
      intro f; dsimp only [pushFuncOn]
      by_cases h : ∃ S, (∀ v : Fin m, S v → True) ∧ blowUp S = T
      · simp only [h, dite_true]
      · simp only [h, dite_false]; omega
    have hsum : ∀ {k : Nat} (F : Fin k → SetFunc m),
        pushFuncOn (fun _ => True) blowUp (fun S => sumFin (fun i => F i S)) T =
        sumFin (fun i => pushFuncOn (fun _ => True) blowUp (F i) T) := by
      intro k F
      induction k with
      | zero =>
        dsimp only [sumFin, pushFuncOn]; split <;> rfl
      | succ k ih =>
        dsimp only [sumFin]
        have hadd := congrFun (pushFuncOn_add (fun _ => True) blowUp
          (fun S => sumFin (fun i : Fin k => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ S))
          (F ⟨k, Nat.lt_succ_self k⟩)) T
        rw [hadd, ih (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have hpush_ind : ∀ A : Fin m → Prop,
        pushFuncOn (fun _ => True) blowUp (indicator A) T = indicator (blowUp A) T := fun A =>
      congrFun (pushFuncOn_indicator (fun _ _ _ _ h => blowUp_inj h) (fun _ _ => trivial)) T
    unfold hFunc
    rw [hsub, congrFun (pushFuncOn_add _ _ _ _) T, hneg, hpush_ind, blowUp_univ, hsum, hsum]
    have hpush_congr : ∀ f g : SetFunc m, (∀ S, f S = g S) →
        pushFuncOn (fun _ => True) blowUp f T = pushFuncOn (fun _ => True) blowUp g T :=
      fun _ _ h => by rw [funext h]
    congr 1
    · congr 1
      apply sumFin_congr; intro u
      rw [hsum]
      apply sumFin_congr; intro v
      by_cases h : u.val < v.val ∧ G.adj u v
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
        refine (hpush_congr _ (indicator (pairSet u v)) (fun S => ?_)).trans (hpush_ind (pairSet u v))
        split
        · rfl
        · rename_i hc; exact False.elim (hc ⟨h.1, trivial, trivial, h.2⟩)
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h)]
        refine (hpush_congr _ (fun _ => 0) (fun S => ?_)).trans (by dsimp only [pushFuncOn]; split <;> rfl)
        split
        · rename_i hc; exact False.elim (h ⟨hc.1, hc.2.2.2⟩)
        · rfl
    · apply sumFin_congr; intro v
      refine (hpush_congr _ (fun S => ((degIn G (fun _ => True) v : Int) - 1) * indicator (singletonSet v) S)
        (fun S => by
          split
          · rfl
          · rename_i hc; exact False.elim (hc trivial))).trans ?_
      rw [pushFuncOn_mul]
      dsimp only
      rw [hpush_ind]
  -- Expand the square sum using hFunc_prism_square
  have hsq_sum : sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
      if u.val < v.val ∧ G.adj u v then hFunc (prismGraph G) (blowUp (pairSet u v)) T else 0)) =
      - sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
          if u.val < v.val ∧ G.adj u v then indicator (blowUp (pairSet u v)) T else 0))
      + sumFin (fun v : Fin m =>
          (degIn G (fun _ => True) v : Int) * indicator (blowUp (singletonSet v)) T)
      + sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
          if u.val < v.val ∧ G.adj u v then
            indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) T +
            indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T
          else 0))
      - sumFin (fun v : Fin m =>
          (degIn G (fun _ => True) v : Int) *
            (indicator (singletonSet ⟨2 * v.val, by omega⟩) T +
             indicator (singletonSet ⟨2 * v.val + 1, by omega⟩) T)) := by
    -- Helper: ∑_{u < v, adj u v} (f u + f v) = ∑_v deg(v) * f v
    have hdeg_sum : ∀ f : Fin m → Int,
        sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
          if u.val < v.val ∧ G.adj u v then f u + f v else 0)) =
        sumFin (fun v : Fin m => (degIn G (fun _ => True) v : Int) * f v) := by
      intro f
      -- Split into ∑_{u < v, adj u v} f u + ∑_{u < v, adj u v} f v, swap indices in the second!
      have hswap : ∀ F : Fin m → Fin m → Int,
          sumFin (fun u => sumFin (fun v => F u v)) = sumFin (fun v => sumFin (fun u => F u v)) := by
        intro F
        -- Induction on outer m? Use a general helper on k, l!
        suffices ∀ {k l : Nat} (H : Fin k → Fin l → Int),
            sumFin (fun u => sumFin (fun v => H u v)) = sumFin (fun v => sumFin (fun u => H u v)) by
          exact this F
        intro k
        induction k with
        | zero => intro l H; dsimp only [sumFin]; exact (sumFin_zero l).symm
        | succ k ih =>
          intro l H
          dsimp only [sumFin]
          rw [ih (fun u v => H ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ v), ← sumFin_add]
      have hcount_sum : ∀ (P : Fin m → Prop) (val : Int),
          sumFin (fun u : Fin m => if P u then val else 0) = (countFin P : Int) * val := by
        intro P val
        suffices ∀ {k : Nat} (Q : Fin k → Prop),
            sumFin (fun u : Fin k => if Q u then val else 0) = (countFin Q : Int) * val by
          exact this P
        intro k Q
        induction k with
        | zero => dsimp only [sumFin, countFin]; simp
        | succ k ih =>
          dsimp only [sumFin, countFin]
          rw [ih (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
          by_cases hq : Q ⟨k, Nat.lt_succ_self k⟩ <;> simp [hq]
          · rw [Int.add_mul, Int.one_mul]
      have h1 : sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
            if u.val < v.val ∧ G.adj u v then f u + f v else 0)) =
          sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
            if u.val < v.val ∧ G.adj u v then f u else 0)) +
          sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
            if u.val < v.val ∧ G.adj u v then f v else 0)) := by
        rw [← sumFin_add]; apply sumFin_congr; intro u
        rw [← sumFin_add]; apply sumFin_congr; intro v
        by_cases h : u.val < v.val ∧ G.adj u v <;> simp [h]
      rw [h1, hswap (fun u v => if u.val < v.val ∧ G.adj u v then f v else 0), ← sumFin_add]
      apply sumFin_congr; intro u
      rw [← sumFin_add]
      have hcomb : sumFin (fun v : Fin m =>
          (if u.val < v.val ∧ G.adj u v then f u else 0) +
          (if v.val < u.val ∧ G.adj v u then f u else 0)) =
          sumFin (fun v : Fin m => if True ∧ G.adj u v then f u else 0) := by
        apply sumFin_congr; intro v
        by_cases hadj : G.adj u v
        · have hne : u.val ≠ v.val := fun h => G.loopless u (Fin.ext h ▸ hadj)
          have hsym := G.symm u v hadj
          by_cases hlt : u.val < v.val
          · have hng : ¬ v.val < u.val := by omega
            simp [hadj, hlt, hng]
          · have hgt : v.val < u.val := by omega
            simp [hadj, hsym, hlt, hgt]
        · have hnsym : ¬ G.adj v u := fun h => hadj (G.symm v u h)
          simp [hadj, hnsym]
      rw [hcomb]
      refine (sumFin_congr fun v => ?_).trans (hcount_sum (fun v : Fin m => True ∧ G.adj u v) (f u))
      by_cases hv : True ∧ G.adj u v <;> simp [hv]
    -- Now rewrite each term in the double sum using hFunc_prism_square and split!
    have hrew : sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ G.adj u v then hFunc (prismGraph G) (blowUp (pairSet u v)) T else 0)) =
        sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
          (if u.val < v.val ∧ G.adj u v then - indicator (blowUp (pairSet u v)) T else 0) +
          (if u.val < v.val ∧ G.adj u v then indicator (blowUp (singletonSet u)) T + indicator (blowUp (singletonSet v)) T else 0) +
          (if u.val < v.val ∧ G.adj u v then
            indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) T +
            indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T else 0) -
          (if u.val < v.val ∧ G.adj u v then
            (indicator (singletonSet ⟨2 * u.val, by omega⟩) T + indicator (singletonSet ⟨2 * u.val + 1, by omega⟩) T) +
            (indicator (singletonSet ⟨2 * v.val, by omega⟩) T + indicator (singletonSet ⟨2 * v.val + 1, by omega⟩) T) else 0))) := by
      apply sumFin_congr; intro u; apply sumFin_congr; intro v
      by_cases h : u.val < v.val ∧ G.adj u v
      · simp only [h.1, h.2, and_self, ite_true]
        rw [hFunc_prism_square G h.1 h.2 T]; omega
      · simp [h]
    rw [hrew]
    have hsplit_sum : ∀ (A B C D : Fin m → Fin m → Int),
        sumFin (fun u => sumFin (fun v => A u v + B u v + C u v - D u v)) =
        sumFin (fun u => sumFin (fun v => A u v)) +
        sumFin (fun u => sumFin (fun v => B u v)) +
        sumFin (fun u => sumFin (fun v => C u v)) -
        sumFin (fun u => sumFin (fun v => D u v)) := by
      intro A B C D
      rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
      apply sumFin_congr; intro u
      rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    rw [hsplit_sum]
    have hneg_sum : sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ G.adj u v then - indicator (blowUp (pairSet u v)) T else 0)) =
        - sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
            if u.val < v.val ∧ G.adj u v then indicator (blowUp (pairSet u v)) T else 0)) := by
      have hneg1 : ∀ {k : Nat} (g : Fin k → Int), sumFin (fun i => - g i) = - sumFin g := by
        intro k g; induction k with
        | zero => dsimp only [sumFin, countFin]; simp
        | succ k ih => dsimp only [sumFin]; rw [ih]; omega
      rw [← hneg1]
      apply sumFin_congr; intro u
      rw [← hneg1]
      apply sumFin_congr; intro v
      by_cases h : u.val < v.val ∧ G.adj u v <;> simp [h]
    rw [hneg_sum, hdeg_sum (fun v => indicator (blowUp (singletonSet v)) T),
        hdeg_sum (fun v => indicator (singletonSet ⟨2 * v.val, by omega⟩) T +
                           indicator (singletonSet ⟨2 * v.val + 1, by omega⟩) T)]
  -- Now compare with hFunc (prismGraph G) univ T!
  -- 1. Degree in prismGraph G is deg_G(v) + 1
  have hdeg_prism : ∀ w : Fin (2 * m),
      degIn (prismGraph G) (fun _ => True) w = degIn G (fun _ => True) ⟨w.val / 2, by omega⟩ + 1 := by
    intro w
    let v : Fin m := ⟨w.val / 2, by omega⟩
    let w_opp : Fin (2 * m) := ⟨2 * v.val + (1 - w.val % 2), by omega⟩
    have hP : (fun x : Fin (2 * m) => True ∧ (prismGraph G).adj w x) =
        fun x => (x = w_opp) ∨ (x.val % 2 = w.val % 2 ∧ G.adj v ⟨x.val / 2, by omega⟩) := by
      funext x; apply propext; constructor
      · rintro ⟨_, ⟨hdiv, hmod⟩ | ⟨hmod, hadj⟩⟩
        · left; exact Fin.ext (by dsimp only [w_opp, v]; omega)
        · exact Or.inr ⟨hmod.symm, hadj⟩
      · rintro (rfl | ⟨hmod, hadj⟩)
        · exact ⟨trivial, Or.inl ⟨by dsimp only [w_opp, v]; omega, by dsimp only [w_opp, v]; omega⟩⟩
        · exact ⟨trivial, Or.inr ⟨hmod.symm, hadj⟩⟩
    have hdisj : ∀ x : Fin (2 * m), ¬ (x = w_opp ∧ (x.val % 2 = w.val % 2 ∧ G.adj v ⟨x.val / 2, by omega⟩)) := by
      rintro x ⟨rfl, hmod, _⟩; dsimp only [w_opp, v] at hmod; omega
    dsimp only [degIn]
    rw [hP, countFin_disjoint_add _ _ hdisj, countFin_singleton]
    -- Count of horizontal neighbors equals degIn G univ v
    have hhoriz : countFin (fun x : Fin (2 * m) => x.val % 2 = w.val % 2 ∧ G.adj v ⟨x.val / 2, by omega⟩) =
                  countFin (fun u : Fin m => True ∧ G.adj v u) := by
      have h1 : countFin (fun x : Fin (2 * m) => x.val % 2 = w.val % 2 ∧ G.adj v ⟨x.val / 2, by omega⟩) ≤
                countFin (fun u : Fin m => True ∧ G.adj v u) :=
        countFin_le_of_inj_gen _ _ (fun x : Fin (2 * m) => ⟨x.val / 2, by omega⟩)
          (fun x ⟨_, hadj⟩ => ⟨trivial, hadj⟩)
          (fun x y ⟨hx, _⟩ ⟨hy, _⟩ hdiv => Fin.ext (by have := Fin.mk.inj hdiv; omega))
      have h2 : countFin (fun u : Fin m => True ∧ G.adj v u) ≤
                countFin (fun x : Fin (2 * m) => x.val % 2 = w.val % 2 ∧ G.adj v ⟨x.val / 2, by omega⟩) :=
        countFin_le_of_inj_gen _ _ (fun u : Fin m => ⟨2 * u.val + w.val % 2, by omega⟩)
          (fun u ⟨_, hadj⟩ => ⟨by simp, by
            have hfin : (⟨(2 * u.val + w.val % 2) / 2, by omega⟩ : Fin m) = u := Fin.ext (by simp; omega)
            rw [hfin]; exact hadj⟩)
          (fun u₁ u₂ _ _ heq => Fin.ext (by have := Fin.mk.inj heq; omega))
      omega
    rw [hhoriz]; dsimp only [v]; omega
  -- Pair sum over Fin (2 * m) helper
  have hsum_pair : ∀ F : Fin (2 * m) → Int,
      sumFin F = sumFin (fun v : Fin m => F ⟨2 * v.val, by omega⟩ + F ⟨2 * v.val + 1, by omega⟩) := by
    intro F
    suffices ∀ {k : Nat} (H : Fin (2 * k) → Int),
        sumFin H = sumFin (fun v : Fin k => H ⟨2 * v.val, by omega⟩ + H ⟨2 * v.val + 1, by omega⟩) by
      exact this F
    intro k
    induction k with
    | zero => intro H; rfl
    | succ k ih =>
      intro H
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      -- Unfold sumFin twice on the LHS
      have hstep : ∀ (n : Nat) (G' : Fin (n + 1) → Int),
          sumFin G' = sumFin (fun i : Fin n => G' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + G' ⟨n, Nat.lt_succ_self n⟩ :=
        fun _ _ => rfl
      have h1 := hstep (2 * k + 1) H
      have h2 := hstep (2 * k) (fun i : Fin (2 * k + 1) => H ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [h1, h2, ih (fun i : Fin (2 * k) => H ⟨i.val, by omega⟩)]
      dsimp only [sumFin]
      omega
  -- 2. Vertex sum of hFunc (prismGraph G) univ
  have hvert_prism : sumFin (fun w : Fin (2 * m) =>
      if True then ((degIn (prismGraph G) (fun _ => True) w : Int) - 1) * indicator (singletonSet w) T else 0) =
      sumFin (fun v : Fin m =>
        (degIn G (fun _ => True) v : Int) *
          (indicator (singletonSet ⟨2 * v.val, by omega⟩) T +
           indicator (singletonSet ⟨2 * v.val + 1, by omega⟩) T)) := by
    rw [hsum_pair]
    apply sumFin_congr; intro v
    simp only [ite_true]
    rw [hdeg_prism ⟨2 * v.val, by omega⟩, hdeg_prism ⟨2 * v.val + 1, by omega⟩]
    have h1 : (⟨(2 * v.val) / 2, by omega⟩ : Fin m) = v := Fin.ext (by simp)
    have h2 : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin m) = v := Fin.ext (by simp; omega)
    rw [h1, h2]
    have : (((degIn G (fun _ => True) v + 1 : Nat) : Int) - 1) = (degIn G (fun _ => True) v : Int) := by omega
    rw [this, Int.mul_add]
  -- 3. Edge sum of hFunc (prismGraph G) univ
  have hedge_prism : sumFin (fun a : Fin (2 * m) => sumFin (fun b : Fin (2 * m) =>
      if a.val < b.val ∧ True ∧ True ∧ (prismGraph G).adj a b then indicator (pairSet a b) T else 0)) =
      sumFin (fun v : Fin m => indicator (blowUp (singletonSet v)) T) +
      sumFin (fun u : Fin m => sumFin (fun v : Fin m =>
        if u.val < v.val ∧ G.adj u v then
          indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) T +
          indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T
        else 0)) := by
    rw [hsum_pair]
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [hsum_pair, hsum_pair]
    have hbu : blowUp (singletonSet u) = pairSet ⟨2 * u.val, by omega⟩ ⟨2 * u.val + 1, by omega⟩ := by
      funext w; dsimp only [blowUp, singletonSet, pairSet]; apply propext; constructor
      · intro h; have hw : w.val / 2 = u.val := Fin.mk.inj h
        by_cases hm : w.val % 2 = 0
        · exact Or.inl (Fin.ext (by simp; omega))
        · exact Or.inr (Fin.ext (by simp; omega))
      · rintro (rfl | rfl)
        · exact Fin.ext (by simp)
        · exact Fin.ext (by simp; omega)
    rw [hbu, ← sumFin_add]
    -- Combine inner sums for v : Fin m
    have hinner : sumFin (fun v : Fin m =>
        ((if (2 * u.val) < (2 * v.val) ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩
            then indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) T else 0) +
         (if (2 * u.val) < (2 * v.val + 1) ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩
            then indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T else 0)) +
        ((if (2 * u.val + 1) < (2 * v.val) ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val, by omega⟩
            then indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val, by omega⟩) T else 0) +
         (if (2 * u.val + 1) < (2 * v.val + 1) ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩
            then indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T else 0))) =
        sumFin (fun v : Fin m =>
          (if v = u then indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * u.val + 1, by omega⟩) T else 0) +
          (if u.val < v.val ∧ G.adj u v then
            indicator (pairSet ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) T +
            indicator (pairSet ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) T else 0)) := by
      apply sumFin_congr; intro v
      have h00 : (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩ ↔ G.adj u v := by
        dsimp only [prismGraph]
        have h1 : (⟨(2 * u.val) / 2, by omega⟩ : Fin m) = u := Fin.ext (by simp)
        have h2 : (⟨(2 * v.val) / 2, by omega⟩ : Fin m) = v := Fin.ext (by simp)
        rw [h1, h2]; constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩); omega; exact h
        · intro h; exact Or.inr ⟨by omega, h⟩
      have h11 : (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩ ↔ G.adj u v := by
        dsimp only [prismGraph]
        have h1 : (⟨(2 * u.val + 1) / 2, by omega⟩ : Fin m) = u := Fin.ext (by simp; omega)
        have h2 : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin m) = v := Fin.ext (by simp; omega)
        rw [h1, h2]; constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩); omega; exact h
        · intro h; exact Or.inr ⟨by omega, h⟩
      have h01 : (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩ ↔ v = u := by
        dsimp only [prismGraph]; constructor
        · rintro (⟨hdiv, _⟩ | ⟨hmod, _⟩); exact Fin.ext (by omega); omega
        · rintro rfl; exact Or.inl ⟨by omega, by omega⟩
      have h10 : ¬ (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val, by omega⟩ ∨
                 ¬ (2 * u.val + 1 < 2 * v.val) := by
        by_cases h : v = u
        · subst h; right; omega
        · left; dsimp only [prismGraph]; rintro (⟨hdiv, _⟩ | ⟨hmod, _⟩)
          · exact h (Fin.ext (by omega))
          · omega
      have h10_false : ¬ (2 * u.val + 1 < 2 * v.val ∧ True ∧ True ∧
          (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val, by omega⟩) := by
        rintro ⟨hlt, _, _, hadj⟩
        rcases h10 with h1 | h2; exact h1 hadj; exact h2 hlt
      simp only [h10_false, ite_false, Int.zero_add]
      by_cases hvu : v = u
      · subst hvu
        have hnl : ¬ (v.val < v.val) := Nat.lt_irrefl _
        have hnl2 : ¬ (2 * v.val < 2 * v.val) := Nat.lt_irrefl _
        have hnl3 : ¬ (2 * v.val + 1 < 2 * v.val + 1) := Nat.lt_irrefl _
        have h01t : 2 * v.val < 2 * v.val + 1 ∧ True ∧ True ∧
            (prismGraph G).adj ⟨2 * v.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩ :=
          ⟨by omega, trivial, trivial, h01.mpr rfl⟩
        simp [hnl, hnl2, hnl3, h01t]
      · have h01f : ¬ (2 * u.val < 2 * v.val + 1 ∧ True ∧ True ∧
            (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val + 1, by omega⟩) :=
          fun ⟨_, _, _, h⟩ => hvu (h01.mp h)
        simp only [h01f, hvu, ite_false, Int.add_zero, Int.zero_add]
        by_cases hlt : u.val < v.val ∧ G.adj u v
        · have hc1 : 2 * u.val < 2 * v.val ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩ :=
            ⟨by omega, trivial, trivial, h00.mpr hlt.2⟩
          have hc2 : 2 * u.val + 1 < 2 * v.val + 1 ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩ :=
            ⟨by omega, trivial, trivial, h11.mpr hlt.2⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd hc1 hn),
              ite_eq_left_iff.mpr (fun hn => absurd hc2 hn),
              ite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
        · have hc1 : ¬ (2 * u.val < 2 * v.val ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val, by omega⟩ ⟨2 * v.val, by omega⟩) :=
            fun ⟨h1, _, _, h2⟩ => hlt ⟨by omega, h00.mp h2⟩
          have hc2 : ¬ (2 * u.val + 1 < 2 * v.val + 1 ∧ True ∧ True ∧
              (prismGraph G).adj ⟨2 * u.val + 1, by omega⟩ ⟨2 * v.val + 1, by omega⟩) :=
            fun ⟨h1, _, _, h2⟩ => hlt ⟨by omega, h11.mp h2⟩
          rw [ite_eq_right_iff.mpr (fun hn => absurd hn hc1),
              ite_eq_right_iff.mpr (fun hn => absurd hn hc2),
              ite_eq_right_iff.mpr (fun hn => absurd hn hlt)]
          rfl
    rw [hinner, sumFin_add, sumFin_single]
  -- Combine all 3 parts!
  have hL : hFunc (prismGraph G) (fun _ => True) T =
      (- indicator (fun _ : Fin (2 * m) => True) T +
        sumFin (fun a : Fin (2 * m) => sumFin (fun b : Fin (2 * m) =>
          if a.val < b.val ∧ True ∧ True ∧ (prismGraph G).adj a b then indicator (pairSet a b) T else 0))) -
      sumFin (fun w : Fin (2 * m) =>
        if True then ((degIn (prismGraph G) (fun _ => True) w : Int) - 1) * indicator (singletonSet w) T else 0) := by
    unfold hFunc
    congr 1
    · congr 1
      apply sumFin_congr; intro a; apply sumFin_congr; intro b
      by_cases h : a.val < b.val ∧ (prismGraph G).adj a b
      · simp [h.1, h.2]
      · have h1 : ¬ (a.val < b.val ∧ True ∧ True ∧ (prismGraph G).adj a b) := fun ⟨x, _, _, y⟩ => h ⟨x, y⟩
        rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1)]
        split
        · rename_i hc; exact False.elim (h ⟨hc.1, hc.2.2.2⟩)
        · rfl
    · apply sumFin_congr; intro w; simp
  rw [hL, hpush_lin, hsq_sum, hedge_prism, hvert_prism]
  have hvert_cancel :
      sumFin (fun v : Fin m => (degIn G (fun _ => True) v : Int) * indicator (blowUp (singletonSet v)) T) -
      sumFin (fun v : Fin m => ((degIn G (fun _ => True) v : Int) - 1) * indicator (blowUp (singletonSet v)) T) =
      sumFin (fun v : Fin m => indicator (blowUp (singletonSet v)) T) := by
    rw [← sumFin_sub]; apply sumFin_congr; intro v
    rw [Int.sub_mul, Int.one_mul]; omega
  omega

/-- Szegedy's Corollary 6.1 (for K₂): If G is a thick graph, then G □ K₂ is a thick graph. -/
theorem prism_is_thick {m : Nat} {G : SimpleGraph m} (hT : IsThickGraph G) :
    IsThickGraph (prismGraph G) := by
  rcases hT with ⟨k, M, hRC, hThick, ⟨iso⟩⟩
  rcases subdivC4_exists hRC with ⟨Mhat, hRCh, hfrh, _, hBh, hsq⟩
  have hThickh : IsThick Mhat := by
    have hGeq : Mhat.frame = prismGraph M.frame := by
      cases hm : Mhat.frame with
      | mk adj₁ symm₁ loop₁ =>
        cases hp : prismGraph M.frame with
        | mk adj₂ symm₂ loop₂ =>
          have hadj : adj₁ = adj₂ := by
            funext a b
            have h := hfrh a b
            rw [hm, hp] at h
            exact propext h
          subst hadj; rfl
    have hframe_eq : hFunc Mhat.frame (fun _ => True) = hFunc (prismGraph M.frame) (fun _ => True) := by
      rw [hGeq]
    rw [IsThick, hframe_eq]
    have hdecomp : hFunc (prismGraph M.frame) (fun _ => True) =
        fun T => pushFuncOn (fun _ => True) blowUp (hFunc M.frame (fun _ => True)) T +
          sumFin (fun u : Fin k => sumFin (fun v : Fin k =>
            if u.val < v.val ∧ M.frame.adj u v then hFunc (prismGraph M.frame) (blowUp (pairSet u v)) T else 0)) :=
      funext (hFunc_prism_decomp M.frame)
    rw [hdecomp]
    refine InConeWQ_on.add ?_ ?_
    · exact hThick.pushforward (U' := fun _ => True) blowUp
        (fun _ _ _ _ h => blowUp_inj h) (fun _ _ _ _ => trivial)
        blowUp_empty (fun _ _ _ _ => blowUp_union _ _) (fun _ _ _ _ => blowUp_inter _ _)
        (fun A₁ A₂ _ _ hB => hBh A₁ A₂ hB)
    · refine InConeWQ_on.sumFin _ (fun u => InConeWQ_on.sumFin _ (fun v => ?_))
      by_cases h : u.val < v.val ∧ M.frame.adj u v
      · have heq : (fun T => if u.val < v.val ∧ M.frame.adj u v then
            hFunc (prismGraph M.frame) (blowUp (pairSet u v)) T else 0) =
            hFunc Mhat.frame (blowUp (pairSet u v)) := by
          funext T; simp only [h.1, h.2, and_self, ite_true]; rw [hGeq]
        rw [heq]
        exact (hsq u v h.2).mono (fun _ _ _ _ hB => hB) (fun _ _ => trivial)
      · have heq : (fun T => if u.val < v.val ∧ M.frame.adj u v then
            hFunc (prismGraph M.frame) (blowUp (pairSet u v)) T else 0) = fun _ => 0 := by
          funext T; simp [h]
        rw [heq]; exact InConeWQ_on.zero
  -- Graph isomorphism prismGraph G ≅ prismGraph M.frame ≅ Mhat.frame
  refine ⟨2 * k, Mhat, hRCh, hThickh, ⟨⟨liftMap iso.toFun, liftMap iso.invFun, ?_, ?_, ?_⟩⟩⟩
  · intro w; apply Fin.ext; dsimp only [liftMap]
    have hfin : (⟨(2 * (iso.toFun ⟨w.val / 2, by omega⟩).val + w.val % 2) / 2, by omega⟩ : Fin k) =
                iso.toFun ⟨w.val / 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin, iso.left_inv]; simp; omega
  · intro w; apply Fin.ext; dsimp only [liftMap]
    have hfin : (⟨(2 * (iso.invFun ⟨w.val / 2, by omega⟩).val + w.val % 2) / 2, by omega⟩ : Fin m) =
                iso.invFun ⟨w.val / 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin, iso.right_inv]; simp; omega
  · intro a b
    rw [hfrh]
    dsimp only [prismGraph, liftMap]
    have ha : (⟨(2 * (iso.toFun ⟨a.val / 2, by omega⟩).val + a.val % 2) / 2, by omega⟩ : Fin k) =
              iso.toFun ⟨a.val / 2, by omega⟩ := Fin.ext (by simp; omega)
    have hb : (⟨(2 * (iso.toFun ⟨b.val / 2, by omega⟩).val + b.val % 2) / 2, by omega⟩ : Fin k) =
              iso.toFun ⟨b.val / 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [ha, hb, ← iso.map_adj]
    constructor
    · rintro (⟨hdiv, hmod⟩ | ⟨hmod, hadj⟩)
      · left; refine ⟨?_, by omega⟩
        have hfin : (⟨a.val / 2, by omega⟩ : Fin m) = ⟨b.val / 2, by omega⟩ := Fin.ext hdiv
        rw [hfin]; omega
      · exact Or.inr ⟨by omega, hadj⟩
    · rintro (⟨hdiv, hmod⟩ | ⟨hmod, hadj⟩)
      · left; refine ⟨?_, by omega⟩
        have heq : iso.toFun ⟨a.val / 2, by omega⟩ = iso.toFun ⟨b.val / 2, by omega⟩ :=
          Fin.ext (by omega)
        exact Fin.mk.inj (iso.toFun_inj heq)
      · exact Or.inr ⟨by omega, hadj⟩

/-- Graph isomorphism Hypercube (n + 1) ≅ prismGraph (Hypercube n). -/
private def hypercubeSuccIso (n : Nat) :
    GraphIso (Hypercube (n + 1)) (prismGraph (Hypercube n)) where
  toFun x := ⟨2 * (x.val % 2 ^ n) + x.val / 2 ^ n, by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hmod := Nat.mod_lt x.val hpos
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hxlt : x.val < 2 ^ n * 2 := hpow ▸ x.isLt
    have hdiv : x.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ n) 2 ▸ hxlt)
    omega⟩
  invFun w := ⟨w.val / 2 + (w.val % 2) * 2 ^ n, by
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have h1 : w.val / 2 < 2 ^ n := by omega
    have h2 : w.val % 2 = 0 ∨ w.val % 2 = 1 := by omega
    rcases h2 with h | h <;> rw [h] <;> omega⟩
  left_inv x := by
    apply Fin.ext
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hxlt : x.val < 2 ^ n * 2 := hpow ▸ x.isLt
    have hdiv : x.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ n) 2 ▸ hxlt)
    have hdm := Nat.mod_add_div x.val (2 ^ n)
    have hcases : x.val / 2 ^ n = 0 ∨ x.val / 2 ^ n = 1 := by
      cases hq : x.val / 2 ^ n with
      | zero => exact Or.inl rfl
      | succ k => cases k with | zero => exact Or.inr rfl | succ _ => rw [hq] at hdiv; omega
    rcases hcases with hq0 | hq1
    · dsimp only
      have h1 : (2 * (x.val % 2 ^ n) + x.val / 2 ^ n) / 2 = x.val % 2 ^ n := by rw [hq0]; omega
      have h2 : (2 * (x.val % 2 ^ n) + x.val / 2 ^ n) % 2 = 0 := by rw [hq0]; omega
      rw [h1, h2]; rw [hq0] at hdm; omega
    · dsimp only
      have h1 : (2 * (x.val % 2 ^ n) + x.val / 2 ^ n) / 2 = x.val % 2 ^ n := by rw [hq1]; omega
      have h2 : (2 * (x.val % 2 ^ n) + x.val / 2 ^ n) % 2 = 1 := by rw [hq1]; omega
      rw [h1, h2]; rw [hq1] at hdm; omega
  right_inv w := by
    apply Fin.ext
    dsimp only
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have h1 : w.val / 2 < 2 ^ n := by omega
    have hmod : (w.val / 2 + w.val % 2 * 2 ^ n) % 2 ^ n = w.val / 2 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    have hdiv : (w.val / 2 + w.val % 2 * 2 ^ n) / 2 ^ n = w.val % 2 := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add]
    rw [hmod, hdiv]; omega
  map_adj x y := by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hxlt : x.val < 2 ^ n * 2 := hpow ▸ x.isLt
    have hylt : y.val < 2 ^ n * 2 := hpow ▸ y.isLt
    have hdx : x.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ n) 2 ▸ hxlt)
    have hdy : y.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ n) 2 ▸ hylt)
    let lx : Fin (2 ^ n) := ⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    let ly : Fin (2 ^ n) := ⟨y.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    have hx01 : x.val / 2 ^ n = 0 ∨ x.val / 2 ^ n = 1 := by
      cases hq : x.val / 2 ^ n with
      | zero => exact Or.inl rfl
      | succ k => cases k with | zero => exact Or.inr rfl | succ _ => rw [hq] at hdx; omega
    have hy01 : y.val / 2 ^ n = 0 ∨ y.val / 2 ^ n = 1 := by
      cases hq : y.val / 2 ^ n with
      | zero => exact Or.inl rfl
      | succ k => cases k with | zero => exact Or.inr rfl | succ _ => rw [hq] at hdy; omega
    have hdivx : (2 * (x.val % 2 ^ n) + x.val / 2 ^ n) / 2 = x.val % 2 ^ n := by
      rcases hx01 with h | h <;> rw [h] <;> omega
    have hmodx : (2 * (x.val % 2 ^ n) + x.val / 2 ^ n) % 2 = x.val / 2 ^ n := by
      rcases hx01 with h | h <;> rw [h] <;> omega
    have hdivy : (2 * (y.val % 2 ^ n) + y.val / 2 ^ n) / 2 = y.val % 2 ^ n := by
      rcases hy01 with h | h <;> rw [h] <;> omega
    have hmody : (2 * (y.val % 2 ^ n) + y.val / 2 ^ n) % 2 = y.val / 2 ^ n := by
      rcases hy01 with h | h <;> rw [h] <;> omega
    have hfinx : (⟨(2 * (x.val % 2 ^ n) + x.val / 2 ^ n) / 2, by omega⟩ : Fin (2 ^ n)) = lx := Fin.ext hdivx
    have hfiny : (⟨(2 * (y.val % 2 ^ n) + y.val / 2 ^ n) / 2, by omega⟩ : Fin (2 ^ n)) = ly := Fin.ext hdivy
    dsimp only [Hypercube, prismGraph, cubeAdj]
    rw [hfinx, hfiny, hdivx, hmodx, hdivy, hmody]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hil : i.val < n
      · right
        refine ⟨?_, ⟨⟨i.val, hil⟩, ?_⟩⟩
        · have htop := congrFun hi ⟨n, Nat.lt_succ_self n⟩
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [flipBit, hne, ite_false, decodeBoolVec, Nat.lt_irrefl, dite_false] at htop
          rcases hx01 with hx0 | hx0 <;> rcases hy01 with hy0 | hy0 <;>
            rw [hx0, hy0] at htop <;> simp at htop <;> omega
        · funext j
          have hj := congrFun hi ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          dsimp only [flipBit, decodeBoolVec] at hj ⊢
          simp only [j.isLt, dite_true] at hj
          by_cases hji : j = ⟨i.val, hil⟩
          · have hji' : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i :=
              Fin.ext (show j.val = i.val from congrArg Fin.val hji)
            rw [ite_eq_left_iff.mpr (fun hn => absurd hji' hn)] at hj
            rw [ite_eq_left_iff.mpr (fun hn => absurd hji hn)]
            exact hj
          · have hji' : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ i := fun h =>
              hji (Fin.ext (show j.val = i.val from congrArg Fin.val h))
            simp only [hji, hji', ite_false] at hj ⊢; exact hj
      · left
        have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; have := i.isLt; omega)
        subst hieq
        have hlo : decodeBoolVec lx = decodeBoolVec ly := by
          funext j
          have hj := congrFun hi ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ :=
            fun h => by have := Fin.mk.inj h; omega
          simp only [flipBit, hne, ite_false, decodeBoolVec, j.isLt, dite_true] at hj
          exact hj
        have hmod_eq : x.val % 2 ^ n = y.val % 2 ^ n := by
          have := congrArg encodeBoolVec hlo
          rw [encode_decode, encode_decode] at this
          exact Fin.mk.inj this
        have htop := congrFun hi ⟨n, Nat.lt_succ_self n⟩
        simp only [flipBit, ite_true, decodeBoolVec, Nat.lt_irrefl, dite_false] at htop
        have hne_div : x.val / 2 ^ n ≠ y.val / 2 ^ n := by
          intro heq; rw [heq] at htop; cases (y.val / 2 ^ n == 1) <;> simp at htop
        exact ⟨hmod_eq, hne_div⟩
    · rintro (⟨hmod, hdiv⟩ | ⟨hdiv, ⟨i, hi⟩⟩)
      · refine ⟨⟨n, Nat.lt_succ_self n⟩, funext fun j => ?_⟩
        dsimp only [flipBit, decodeBoolVec]
        by_cases hj : j.val < n
        · have hne : j ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ite_false, hj, dite_true]
          have hfin : (⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) =
                      ⟨y.val % 2 ^ n, Nat.mod_lt _ hpos⟩ := Fin.ext hmod
          rw [hfin]
        · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; have := j.isLt; omega)
          simp only [hjeq, ite_true, Nat.lt_irrefl, dite_false]
          rcases hx01 with hx0 | hx0 <;> rcases hy01 with hy0 | hy0 <;> rw [hx0, hy0] at hdiv ⊢ <;> simp_all
      · refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, funext fun j => ?_⟩
        dsimp only [flipBit, decodeBoolVec]
        by_cases hj : j.val < n
        · simp only [hj, dite_true]
          have hij := congrFun hi ⟨j.val, hj⟩
          dsimp only [flipBit] at hij
          by_cases hjeq : j = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          · have hjeq' : (⟨j.val, hj⟩ : Fin n) = i := Fin.ext (show j.val = i.val from congrArg Fin.val hjeq)
            rw [ite_eq_left_iff.mpr (fun hn => absurd hjeq' hn)] at hij
            rw [ite_eq_left_iff.mpr (fun hn => absurd hjeq hn)]
            exact hij
          · have hjeq' : (⟨j.val, hj⟩ : Fin n) ≠ i := fun h =>
              hjeq (Fin.ext (show j.val = i.val from congrArg Fin.val h))
            simp only [hjeq, hjeq', ite_false] at hij ⊢; exact hij
        · have hne : j ≠ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ite_false, hj, dite_false, hdiv]

/-- Main Theorem 3 (Szegedy Corollary 6.1): Every hypercube Q_n (n ≥ 1) is a thick graph. -/
theorem hypercube_is_thick (n : Nat) (hn : n ≥ 1) : IsThickGraph (Hypercube n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact inClassR_implies_thick (Hypercube 1) hypercube_in_R_one
    | succ k' =>
      have hprev : IsThickGraph (Hypercube (k' + 1)) := ih (by omega)
      rcases prism_is_thick hprev with ⟨m, M, hRC, hThick, ⟨iso⟩⟩
      exact ⟨m, M, hRC, hThick, ⟨(hypercubeSuccIso (k' + 1)).trans iso⟩⟩

/--
  Complete Resolution of Szegedy's Conjecture (arXiv:1406.6738v3, Section 8, p. 11):
  1. For every n ≥ 4, the n-dimensional hypercube Q_n is NOT in R.
  2. Exact threshold: for every n ≥ 1, Q_n ∈ R ↔ n ≤ 3.
  3. For every n ≥ 1, Q_n IS a thick graph.
  4. R is a strict subclass of Thick (R ⊆ Thick, and every Q_n with n ≥ 4 is in Thick \ R).
-/
theorem szegedy_conjecture_resolved :
    (∀ n : Nat, n ≥ 4 → ¬ InClassR (Hypercube n)) ∧
    (∀ n : Nat, n ≥ 1 → (InClassR (Hypercube n) ↔ n ≤ 3)) ∧
    (∀ n : Nat, n ≥ 1 → IsThickGraph (Hypercube n)) ∧
    (∀ {m : Nat} (G : SimpleGraph m), InClassR G → IsThickGraph G) ∧
    (∃ (m : Nat) (G : SimpleGraph m), IsThickGraph G ∧ ¬ InClassR G) :=
  ⟨hypercube_not_in_R,
   hypercube_in_R_iff,
   hypercube_is_thick,
   fun G hR => inClassR_implies_thick G hR,
   ⟨2 ^ 4, Hypercube 4, hypercube_is_thick 4 (by omega), hypercube_not_in_R 4 (by omega)⟩⟩

#print axioms hypercube_not_in_R
#print axioms hypercube_in_R_iff
#print axioms inClassR_implies_thick
#print axioms hypercube_is_thick
#print axioms szegedy_conjecture_resolved

end SzegedyHypercube
