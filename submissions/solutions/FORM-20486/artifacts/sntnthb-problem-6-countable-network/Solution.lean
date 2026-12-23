/-
  Complete Resolution of Problem 6 from:
  Arkady G. Leiderman & Sidney A. Morris,
  "Separability of Topological Groups: A Survey with Open Problems",
  Axioms 2019, 8(1), 3 (DOI: 10.3390/axioms8010003).

  Problem 6 (originally posed in Leiderman & Tkachenko, Topol. Appl. 2018):
  "Let G be a countably compact topological group such that all closed subgroups
  of G are separable, and H a topological group with a countable network.
  Are the closed subgroups of G × H separable?"

  Answer: YES (in ZFC, without even assuming Hausdorffness or commutativity).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

universe u v

namespace LeidermanMorrisProblem6

/-- A subset of `α`, represented as a predicate `α → Prop`. -/
abbrev Set (α : Type u) := α → Prop

/-- A subset `S ⊆ α` is countable if `{x // S x}` injects into `Nat`. -/
def IsCountable {α : Type u} (S : Set α) : Prop :=
  ∃ f : {x : α // S x} → Nat, ∀ a b, f a = f b → a = b

/-! ### Elementary countability infrastructure -/

private def encodePair (a b : Nat) : Nat :=
  (2 ^ a) * (2 * b + 1)

private theorem encodePair_pos (a b : Nat) : 0 < encodePair a b := by
  unfold encodePair
  have h1 : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have h2 : 0 < 2 * b + 1 := by omega
  exact Nat.mul_pos h1 h2

private theorem encodePair_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : encodePair a₁ b₁ = encodePair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero =>
      unfold encodePair at h
      simp only [Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
    | succ k =>
      unfold encodePair at h
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have hodd : (2 * b₁ + 1) % 2 = 1 := by omega
      have heven : (2 ^ k * 2 * (2 * b₂ + 1)) % 2 = 0 := by
        rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        omega
      omega
  | succ k ih =>
    cases a₂ with
    | zero =>
      unfold encodePair at h
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have hodd : (2 * b₂ + 1) % 2 = 1 := by omega
      have heven : (2 ^ k * 2 * (2 * b₁ + 1)) % 2 = 0 := by
        rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        omega
      omega
    | succ k' =>
      unfold encodePair at h
      simp only [Nat.pow_succ] at h
      have h' : 2 ^ k * (2 * b₁ + 1) = 2 ^ k' * (2 * b₂ + 1) := by
        have h1 : 2 ^ k * 2 * (2 * b₁ + 1) = 2 * (2 ^ k * (2 * b₁ + 1)) := by
          rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        have h2 : 2 ^ k' * 2 * (2 * b₂ + 1) = 2 * (2 ^ k' * (2 * b₂ + 1)) := by
          rw [Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
        omega
      have ⟨hk, hb⟩ := ih h'
      exact ⟨congrArg Nat.succ hk, hb⟩

private def encodeList : List Nat → Nat
  | [] => 0
  | a :: xs => encodePair a (encodeList xs)

private theorem encodeList_inj {xs ys : List Nat}
    (h : encodeList xs = encodeList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys' =>
      unfold encodeList at h
      have hpos := encodePair_pos b (encodeList ys')
      omega
  | cons a xs' ih =>
    cases ys with
    | nil =>
      unfold encodeList at h
      have hpos := encodePair_pos a (encodeList xs')
      omega
    | cons b ys' =>
      unfold encodeList at h
      have ⟨hab, htl⟩ := encodePair_inj h
      rw [hab, ih htl]

theorem isCountable_nonempty_surj {α : Type u} {S : Set α}
    (hS : IsCountable S) (hne : ∃ x, S x) :
    ∃ e : Nat → α, (∀ n, S (e n)) ∧ (∀ x, S x → ∃ n, e n = x) := by
  obtain ⟨f, hf⟩ := hS
  obtain ⟨x₀, hx₀⟩ := hne
  classical
  let e : Nat → α := fun n =>
    if h : ∃ y : {x : α // S x}, f y = n then (Classical.choose h).1 else x₀
  refine ⟨e, ?_, ?_⟩
  · intro n
    dsimp only [e]
    split
    · next h => exact (Classical.choose h).2
    · exact hx₀
  · intro x hx
    refine ⟨f ⟨x, hx⟩, ?_⟩
    dsimp only [e]
    have hex : ∃ y : {z : α // S z}, f y = f ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
    rw [dite_eq_left hex]
    have hch : f (Classical.choose hex) = f ⟨x, hx⟩ := Classical.choose_spec hex
    have heq : Classical.choose hex = ⟨x, hx⟩ := hf _ _ hch
    exact congrArg Subtype.val heq

theorem isCountable_image {α : Type u} {β : Type v} {A : Set α}
    (hA : IsCountable A) (φ : α → β) :
    IsCountable (fun y => ∃ x, A x ∧ φ x = y) := by
  obtain ⟨fA, hfA⟩ := hA
  classical
  refine ⟨fun y => fA ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩, ?_⟩
  intro y₁ y₂ heq
  have hx := hfA _ _ heq
  have hxval : Classical.choose y₁.2 = Classical.choose y₂.2 := congrArg Subtype.val hx
  have hy₁ : φ (Classical.choose y₁.2) = y₁.1 := (Classical.choose_spec y₁.2).2
  have hy₂ : φ (Classical.choose y₂.2) = y₂.1 := (Classical.choose_spec y₂.2).2
  apply Subtype.ext
  rw [← hy₁, ← hy₂, hxval]

theorem isCountable_prod {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    (hA : IsCountable A) (hB : IsCountable B) :
    IsCountable (fun p : α × β => A p.1 ∧ B p.2) := by
  obtain ⟨fA, hfA⟩ := hA
  obtain ⟨fB, hfB⟩ := hB
  refine ⟨fun p => encodePair (fA ⟨p.1.1, p.2.1⟩) (fB ⟨p.1.2, p.2.2⟩), ?_⟩
  intro p₁ p₂ heq
  have ⟨h1, h2⟩ := encodePair_inj heq
  have hp1 : p₁.1.1 = p₂.1.1 := congrArg Subtype.val (hfA _ _ h1)
  have hp2 : p₁.1.2 = p₂.1.2 := congrArg Subtype.val (hfB _ _ h2)
  apply Subtype.ext
  exact Prod.ext hp1 hp2

theorem isCountable_list_nat : IsCountable (fun _ : List Nat => True) := by
  refine ⟨fun x => encodeList x.1, ?_⟩
  intro a b h
  exact Subtype.ext (encodeList_inj h)

theorem isCountable_subset {α : Type u} {A B : Set α}
    (hB : IsCountable B) (hsub : ∀ x, A x → B x) : IsCountable A := by
  obtain ⟨f, hf⟩ := hB
  refine ⟨fun x => f ⟨x.1, hsub x.1 x.2⟩, ?_⟩
  intro a b h
  have hab : (⟨a.val, hsub a.val a.property⟩ : {x : α // B x}) = ⟨b.val, hsub b.val b.property⟩ :=
    hf _ _ h
  exact Subtype.ext (congrArg (@Subtype.val α B) hab)

/-! ### Topological spaces, products, and topological groups -/

/-- A topological space on `X`. -/
structure TopSpace (X : Type u) where
  IsOpen : Set X → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ ℱ : Set (Set X), (∀ U, ℱ U → IsOpen U) →
    IsOpen (fun x => ∃ U, ℱ U ∧ U x)

/-- A subset is closed if its complement is open. -/
def TopSpace.IsClosed {X : Type u} (T : TopSpace X) (F : Set X) : Prop :=
  T.IsOpen (fun x => ¬ F x)

/-- Topological closure of a subset `A`. -/
def TopSpace.Closure {X : Type u} (T : TopSpace X) (A : Set X) : Set X :=
  fun x => ∀ U, T.IsOpen U → U x → ∃ y, A y ∧ U y

theorem TopSpace.isClosed_closure {X : Type u} (T : TopSpace X) (A : Set X) :
    T.IsClosed (T.Closure A) := by
  unfold TopSpace.IsClosed
  have heq : (fun x => ¬ T.Closure A x) =
      (fun x => ∃ U, (T.IsOpen U ∧ ∀ y, A y → ¬ U y) ∧ U x) := by
    funext x
    apply propext
    constructor
    · intro hnot
      apply Classical.byContradiction
      intro hall
      apply hnot
      intro U hU hxU
      apply Classical.byContradiction
      intro hnone
      apply hall
      refine ⟨U, ⟨hU, ?_⟩, hxU⟩
      intro y hyA hyU
      exact hnone ⟨y, hyA, hyU⟩
    · rintro ⟨U, ⟨hU, hdisj⟩, hxU⟩ hcl
      obtain ⟨y, hyA, hyU⟩ := hcl U hU hxU
      exact hdisj y hyA hyU
  rw [heq]
  exact T.isOpen_sUnion _ (fun U h => h.1)

theorem TopSpace.subset_closure {X : Type u} (T : TopSpace X) (A : Set X)
    {x : X} (hx : A x) : T.Closure A x :=
  fun _ _ hxU => ⟨x, hx, hxU⟩

theorem TopSpace.closure_mono {X : Type u} (T : TopSpace X) {A B : Set X}
    (h : ∀ x, A x → B x) {x : X} (hx : T.Closure A x) : T.Closure B x :=
  fun U hU hxU =>
    let ⟨y, hyA, hyU⟩ := hx U hU hxU
    ⟨y, h y hyA, hyU⟩

theorem TopSpace.mem_of_closure_of_isClosed {X : Type u} (T : TopSpace X) {F : Set X}
    (hF : T.IsClosed F) {x : X} (hx : T.Closure F x) : F x := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨y, hyF, hyNotF⟩ := hx (fun z => ¬ F z) hF hnot
  exact hyNotF hyF

/-- Continuity of a map between topological spaces. -/
def Continuous {X : Type u} {Y : Type v} (TX : TopSpace X) (TY : TopSpace Y)
    (f : X → Y) : Prop :=
  ∀ V, TY.IsOpen V → TX.IsOpen (fun x => V (f x))

/-- Product topology on `X × Y`. -/
def prodTop {X : Type u} {Y : Type v} (TX : TopSpace X) (TY : TopSpace Y) :
    TopSpace (X × Y) where
  IsOpen W := ∀ p, W p → ∃ U V, TX.IsOpen U ∧ TY.IsOpen V ∧ U p.1 ∧ V p.2 ∧
    ∀ x y, U x → V y → W (x, y)
  isOpen_univ := fun _ _ =>
    ⟨fun _ => True, fun _ => True, TX.isOpen_univ, TY.isOpen_univ, trivial, trivial,
      fun _ _ _ _ => trivial⟩
  isOpen_inter := by
    intro W₁ W₂ h₁ h₂ p ⟨hp₁, hp₂⟩
    obtain ⟨U₁, V₁, hU₁, hV₁, hx₁, hy₁, hsub₁⟩ := h₁ p hp₁
    obtain ⟨U₂, V₂, hU₂, hV₂, hx₂, hy₂, hsub₂⟩ := h₂ p hp₂
    exact ⟨fun x => U₁ x ∧ U₂ x, fun y => V₁ y ∧ V₂ y,
      TX.isOpen_inter U₁ U₂ hU₁ hU₂, TY.isOpen_inter V₁ V₂ hV₁ hV₂,
      ⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩,
      fun x y ⟨hux₁, hux₂⟩ ⟨hvy₁, hvy₂⟩ => ⟨hsub₁ x y hux₁ hvy₁, hsub₂ x y hux₂ hvy₂⟩⟩
  isOpen_sUnion := by
    intro ℱ hℱ p ⟨W, hWF, hpW⟩
    obtain ⟨U, V, hU, hV, hx, hy, hsub⟩ := hℱ W hWF p hpW
    exact ⟨U, V, hU, hV, hx, hy, fun x y hux hvy => ⟨W, hWF, hsub x y hux hvy⟩⟩

/-- An abstract group structure on `G`. -/
structure GroupStruct (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Direct product of two groups. -/
def prodGroup {G : Type u} {H : Type v} (GG : GroupStruct G) (GH : GroupStruct H) :
    GroupStruct (G × H) where
  one := (GG.one, GH.one)
  mul p q := (GG.mul p.1 q.1, GH.mul p.2 q.2)
  inv p := (GG.inv p.1, GH.inv p.2)
  mul_assoc a b c := Prod.ext (GG.mul_assoc a.1 b.1 c.1) (GH.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (GG.one_mul a.1) (GH.one_mul a.2)
  mul_one a := Prod.ext (GG.mul_one a.1) (GH.mul_one a.2)
  mul_left_inv a := Prod.ext (GG.mul_left_inv a.1) (GH.mul_left_inv a.2)
  mul_right_inv a := Prod.ext (GG.mul_right_inv a.1) (GH.mul_right_inv a.2)

/-- A topological group: a group equipped with a topology making multiplication
    and inversion continuous. -/
structure TopGroup (G : Type u) extends GroupStruct G, TopSpace G where
  continuous_mul : Continuous (prodTop toTopSpace toTopSpace) toTopSpace
    (fun p => mul p.1 p.2)
  continuous_inv : Continuous toTopSpace toTopSpace inv

/-- Direct product of two topological groups. -/
def prodTopGroup {G : Type u} {H : Type v} (TG : TopGroup G) (TH : TopGroup H) :
    TopGroup (G × H) where
  toGroupStruct := prodGroup TG.toGroupStruct TH.toGroupStruct
  toTopSpace := prodTop TG.toTopSpace TH.toTopSpace
  continuous_mul := by
    intro W hW ⟨p, q⟩ hpq
    obtain ⟨UG, VH, hUG, hVH, hpqG, hpqH, hsubW⟩ := hW (TG.mul p.1 q.1, TH.mul p.2 q.2) hpq
    have hmulG := TG.continuous_mul UG hUG (p.1, q.1) hpqG
    obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hq₁, hsubG⟩ := hmulG
    have hmulH := TH.continuous_mul VH hVH (p.2, q.2) hpqH
    obtain ⟨V₁, V₂, hV₁, hV₂, hp₂, hq₂, hsubH⟩ := hmulH
    refine ⟨fun x => U₁ x.1 ∧ V₁ x.2, fun y => U₂ y.1 ∧ V₂ y.2, ?_, ?_, ⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩, ?_⟩
    · intro x ⟨hx1, hx2⟩
      exact ⟨U₁, V₁, hU₁, hV₁, hx1, hx2, fun a b ha hb => ⟨ha, hb⟩⟩
    · intro y ⟨hy1, hy2⟩
      exact ⟨U₂, V₂, hU₂, hV₂, hy1, hy2, fun a b ha hb => ⟨ha, hb⟩⟩
    · intro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      exact hsubW _ _ (hsubG x.1 y.1 hx1 hy1) (hsubH x.2 y.2 hx2 hy2)
  continuous_inv := by
    intro W hW p hp
    obtain ⟨UG, VH, hUG, hVH, hpG, hpH, hsubW⟩ := hW (TG.inv p.1, TH.inv p.2) hp
    refine ⟨fun x => UG (TG.inv x), fun y => VH (TH.inv y),
      TG.continuous_inv UG hUG, TH.continuous_inv VH hVH, hpG, hpH, ?_⟩
    intro x y hx hy
    exact hsubW _ _ hx hy

/-! ### Subgroups, separability, countable compactness, and countable networks -/

/-- A subgroup of a group. -/
def IsSubgroup {G : Type u} (GG : GroupStruct G) (S : Set G) : Prop :=
  S GG.one ∧ (∀ a b, S a → S b → S (GG.mul a b)) ∧ (∀ a, S a → S (GG.inv a))

/-- A closed subgroup of a topological group. -/
def IsClosedSubgroup {G : Type u} (TG : TopGroup G) (S : Set G) : Prop :=
  TG.IsClosed S ∧ IsSubgroup TG.toGroupStruct S

/-- A subspace `S ⊆ X` is separable if it contains a countable dense subset
    (with respect to the subspace topology). -/
def IsSeparableSubspace {X : Type u} (T : TopSpace X) (S : Set X) : Prop :=
  ∃ D : Set X, (∀ x, D x → S x) ∧ IsCountable D ∧
    ∀ U, T.IsOpen U → (∃ x, S x ∧ U x) → ∃ d, D d ∧ U d

/-- A topological space is countably compact if every countable open cover
    has a finite subcover. -/
def IsCountablyCompact {X : Type u} (T : TopSpace X) : Prop :=
  ∀ (U : Nat → Set X), (∀ n, T.IsOpen (U n)) → (∀ x, ∃ n, U n x) →
    ∃ m : Nat, ∀ x, ∃ n, n < m ∧ U n x

/-- A family `𝒩` of subsets of `X` is a network for `T` if every open
    neighborhood of every point contains a member of `𝒩` containing that point. -/
def IsNetwork {X : Type u} (T : TopSpace X) (𝒩 : Set (Set X)) : Prop :=
  ∀ x V, T.IsOpen V → V x → ∃ N, 𝒩 N ∧ N x ∧ ∀ y, N y → V y

/-- A topological space has a countable network. -/
def HasCountableNetwork {X : Type u} (T : TopSpace X) : Prop :=
  ∃ 𝒩 : Set (Set X), IsCountable 𝒩 ∧ IsNetwork T 𝒩

/-- A Hausdorff topological space. -/
def IsHausdorff {X : Type u} (T : TopSpace X) : Prop :=
  ∀ x y, x ≠ y → ∃ U V, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-! ### Key lemmas -/

/-- In a countably compact space, every decreasing sequence of nonempty closed
    sets has nonempty intersection. -/
theorem countable_inter_decreasing_closed {X : Type u} {T : TopSpace X}
    (hcc : IsCountablyCompact T) (F : Nat → Set X)
    (hclosed : ∀ n, T.IsClosed (F n))
    (hdec : ∀ n, ∀ x, F (n + 1) x → F n x)
    (hne : ∀ n, ∃ x, F n x) :
    ∃ x, ∀ n, F n x := by
  have hdec_le : ∀ {a b}, a ≤ b → ∀ x, F b x → F a x := by
    intro a b hab
    induction hab with
    | refl => exact fun _ hx => hx
    | step _ ih => exact fun x hx => ih x (hdec _ x hx)
  apply Classical.byContradiction
  intro hnone
  have hcov : ∀ x, ∃ n, ¬ F n x := by
    intro x
    apply Classical.byContradiction
    intro hall
    apply hnone
    refine ⟨x, fun n => ?_⟩
    apply Classical.byContradiction
    intro hn
    exact hall ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hcc (fun n x => ¬ F n x) hclosed hcov
  obtain ⟨x, hx⟩ := hne m
  obtain ⟨n, hnm, hnot⟩ := hm x
  exact hnot (hdec_le (Nat.le_of_lt hnm) x hx)

/-- Every sequence in a countably compact space has a cluster point. -/
theorem cluster_point_of_countablyCompact {X : Type u} {T : TopSpace X}
    (hcc : IsCountablyCompact T) (seq : Nat → X) :
    ∃ g : X, ∀ U, T.IsOpen U → U g → ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ U (seq n) := by
  let tail : Nat → Set X := fun k x => ∃ n, k ≤ n ∧ seq n = x
  let F : Nat → Set X := fun k => T.Closure (tail k)
  have hclosed : ∀ k, T.IsClosed (F k) := fun k => T.isClosed_closure (tail k)
  have hdec : ∀ k x, F (k + 1) x → F k x := by
    intro k x hx
    exact T.closure_mono (fun y ⟨n, hn, hny⟩ => ⟨n, Nat.le_trans (Nat.le_succ k) hn, hny⟩) hx
  have hne : ∀ k, ∃ x, F k x := by
    intro k
    exact ⟨seq k, T.subset_closure (tail k) ⟨k, Nat.le_refl k, rfl⟩⟩
  obtain ⟨g, hg⟩ := countable_inter_decreasing_closed hcc F hclosed hdec hne
  refine ⟨g, ?_⟩
  intro U hU hgU k
  obtain ⟨y, ⟨n, hkn, hny⟩, hyU⟩ := hg k U hU hgU
  exact ⟨n, hkn, hny ▸ hyU⟩

/-- The slice `K_G = {g ∈ G | (g, e_H) ∈ L}` of a closed subgroup `L ≤ G × H`
    is a closed subgroup of `G`. -/
theorem isClosedSubgroup_slice {G : Type u} {H : Type v}
    (TG : TopGroup G) (TH : TopGroup H) {L : Set (G × H)}
    (hL : IsClosedSubgroup (prodTopGroup TG TH) L) :
    IsClosedSubgroup TG (fun g => L (g, TH.one)) := by
  obtain ⟨hLclosed, hLone, hLmul, hLinv⟩ := hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Closedness: preimage of `L` under the continuous slice map `g ↦ (g, 1)`
    have hcont : Continuous TG.toTopSpace (prodTop TG.toTopSpace TH.toTopSpace)
        (fun g => (g, TH.one)) := by
      intro W hW
      have heq : (fun g => W (g, TH.one)) =
          (fun g => ∃ U, (TG.IsOpen U ∧ ∀ x, U x → W (x, TH.one)) ∧ U g) := by
        funext g
        apply propext
        constructor
        · intro hg
          obtain ⟨U, V, hU, _, hgU, h1V, hsub⟩ := hW (g, TH.one) hg
          exact ⟨U, ⟨hU, fun x hx => hsub x TH.one hx h1V⟩, hgU⟩
        · rintro ⟨U, ⟨_, hsub⟩, hgU⟩
          exact hsub g hgU
      rw [heq]
      exact TG.isOpen_sUnion _ (fun U h => h.1)
    exact hcont (fun p => ¬ L p) hLclosed
  · exact hLone
  · intro a b ha hb
    have h := hLmul (a, TH.one) (b, TH.one) ha hb
    simpa [prodTopGroup, prodGroup, TH.one_mul] using h
  · intro a ha
    have h := hLinv (a, TH.one) ha
    have hinv1 : TH.inv TH.one = TH.one := by
      have h1 := TH.mul_left_inv TH.one
      rw [TH.mul_one] at h1
      exact h1
    simpa [prodTopGroup, prodGroup, hinv1] using h

/-! ### Main Theorem: Complete affirmative resolution of Problem 6 -/

/-- **Main Theorem (Resolution of Problem 6, Leiderman & Morris, Axioms 2019).**
    Let `G` be a countably compact topological group such that every closed
    subgroup of `G` is separable, and let `H` be a topological group with a
    countable network. Then every closed subgroup of `G × H` is separable. -/
theorem problem6_leiderman_morris_2019
    {G : Type u} {H : Type v}
    (TG : TopGroup G) (TH : TopGroup H)
    (hG_cc : IsCountablyCompact TG.toTopSpace)
    (hG_css : ∀ K : Set G, IsClosedSubgroup TG K → IsSeparableSubspace TG.toTopSpace K)
    (hH_net : HasCountableNetwork TH.toTopSpace) :
    ∀ L : Set (G × H), IsClosedSubgroup (prodTopGroup TG TH) L →
      IsSeparableSubspace (prodTop TG.toTopSpace TH.toTopSpace) L := by
  intro L hL
  -- Step 1: Extract a countable dense subset `D_K` of the closed slice `K_G ⊆ G`.
  let KG : Set G := fun g => L (g, TH.one)
  have hKG_closed : IsClosedSubgroup TG KG := isClosedSubgroup_slice TG TH hL
  obtain ⟨DK, hDK_sub, hDK_cnt, hDK_dense⟩ := hG_css KG hKG_closed

  -- Step 2: Enumerate the countable network `𝒩` of `H` by `N : Nat → Set H`.
  obtain ⟨𝒩, h𝒩_cnt, h𝒩_net⟩ := hH_net
  have h𝒩_ne : ∃ A, 𝒩 A := by
    obtain ⟨A, hA, _, _⟩ := h𝒩_net TH.one (fun _ => True) TH.isOpen_univ trivial
    exact ⟨A, hA⟩
  obtain ⟨N, hN_mem, hN_surj⟩ := isCountable_nonempty_surj h𝒩_cnt h𝒩_ne

  -- Step 3: Index finite intersections of `N` by `xs : List Nat`, and pick one
  -- witness `w xs ∈ L` whose second coordinate lies in `interN xs` whenever one exists.
  let interN : List Nat → Set H := fun xs y => ∀ i, i ∈ xs → N i y
  let hits : Set (List Nat) := fun xs => ∃ p : G × H, L p ∧ interN xs p.2
  classical
  let w : List Nat → G × H := fun xs =>
    if h : hits xs then Classical.choose h else (TG.one, TH.one)

  have hw_spec : ∀ xs, hits xs → L (w xs) ∧ interN xs (w xs).2 := by
    intro xs hxs
    dsimp only [w]
    rw [dite_eq_left hxs]
    exact Classical.choose_spec hxs

  -- Define `EH = {w xs | hits xs}` and `D = {(d * p.1, p.2) | d ∈ DK, p ∈ EH}`.
  let EH : Set (G × H) := fun p => ∃ xs : List Nat, hits xs ∧ w xs = p
  let D : Set (G × H) := fun q =>
    ∃ r : G × (G × H), (DK r.1 ∧ EH r.2) ∧ (TG.mul r.1 r.2.1, r.2.2) = q

  refine ⟨D, ?_, ?_, ?_⟩

  -- (a) `D ⊆ L`.
  · intro q ⟨⟨d, p⟩, ⟨hd, ⟨xs, hxs, hp⟩⟩, hq⟩
    rw [← hq, ← hp]
    have hdL : L (d, TH.one) := hDK_sub d hd
    have hpL : L (w xs) := (hw_spec xs hxs).1
    have hmul := hL.2.2.1 (d, TH.one) (w xs) hdL hpL
    simpa [prodTopGroup, prodGroup, TH.one_mul] using hmul

  -- (b) `D` is countable.
  · have hhits_cnt : IsCountable hits :=
      isCountable_subset isCountable_list_nat (fun _ _ => trivial)
    have hEH_cnt : IsCountable EH := isCountable_image hhits_cnt w
    have hprod_cnt : IsCountable (fun r : G × (G × H) => DK r.1 ∧ EH r.2) :=
      isCountable_prod hDK_cnt hEH_cnt
    exact isCountable_image hprod_cnt (fun r => (TG.mul r.1 r.2.1, r.2.2))

  -- (c) `D` is dense in `L`.
  · intro W hW ⟨⟨g, h⟩, hghL, hghW⟩
    -- Build the sequence of finite lists `xs_h k = {i ≤ k | h ∈ N i}`.
    let xs_h : Nat → List Nat := fun k =>
      (List.range (k + 1)).filter (fun i => decide (N i h))
    have hxs_hits : ∀ k, hits (xs_h k) := by
      intro k
      refine ⟨(g, h), hghL, ?_⟩
      intro i hi
      have hmem := List.mem_filter.mp hi
      exact of_decide_eq_true hmem.2
    -- Sequence of witnesses `seq k = w (xs_h k) ∈ EH ⊆ L`.
    let seq : Nat → G × H := fun k => w (xs_h k)
    have hseq_L : ∀ k, L (seq k) := fun k => (hw_spec (xs_h k) (hxs_hits k)).1
    have hseq_inter : ∀ k, interN (xs_h k) (seq k).2 :=
      fun k => (hw_spec (xs_h k) (hxs_hits k)).2
    have hseq_EH : ∀ k, EH (seq k) := fun k => ⟨xs_h k, hxs_hits k, rfl⟩

    -- Key convergence property: `(seq k).2 → h` in `H`.
    have hseq_conv : ∀ V, TH.IsOpen V → V h →
        ∃ k₀ : Nat, ∀ n, k₀ ≤ n → V (seq n).2 := by
      intro V hV hhV
      obtain ⟨A, hA𝒩, hhA, hAV⟩ := h𝒩_net h V hV hhV
      obtain ⟨i₀, hi₀⟩ := hN_surj A hA𝒩
      refine ⟨i₀, ?_⟩
      intro n hin
      have hi_mem : i₀ ∈ xs_h n := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr (by omega), ?_⟩
        exact decide_eq_true (hi₀ ▸ hhA)
      have hNi : N i₀ (seq n).2 := hseq_inter n i₀ hi_mem
      exact hAV (seq n).2 (hi₀ ▸ hNi)

    -- By countable compactness of `G`, `(seq k).1` has a cluster point `g* ∈ G`.
    obtain ⟨gstar, hgstar⟩ :=
      cluster_point_of_countablyCompact hG_cc (fun k => (seq k).1)

    -- Show `(g*, h) ∈ L` using closedness of `L`.
    have hgstar_h_L : L (gstar, h) := by
      apply (prodTop TG.toTopSpace TH.toTopSpace).mem_of_closure_of_isClosed hL.1
      intro W' hW' hmem'
      obtain ⟨U', V', hU', hV', hgU', hhV', hsubW'⟩ := hW' (gstar, h) hmem'
      obtain ⟨k₀, hk₀⟩ := hseq_conv V' hV' hhV'
      obtain ⟨n, hkn, hgn⟩ := hgstar U' hU' hgU' k₀
      exact ⟨seq n, hseq_L n, hsubW' (seq n).1 (seq n).2 hgn (hk₀ n hkn)⟩

    -- Hence `a := g * (g*)⁻¹ ∈ K_G`.
    let a : G := TG.mul g (TG.inv gstar)
    have ha_KG : KG a := by
      have hinv := hL.2.2.2 (gstar, h) hgstar_h_L
      have hmul := hL.2.2.1 (g, h) (TG.inv gstar, TH.inv h) hghL hinv
      simpa [KG, a, prodTopGroup, prodGroup, TH.mul_right_inv] using hmul

    -- Note `a * g* = g`.
    have hag : TG.mul a gstar = g := by
      dsimp only [a]
      rw [TG.mul_assoc, TG.mul_left_inv, TG.mul_one]

    -- Use openness of `W` at `(g, h)` and continuity of multiplication in `G` at `(a, g*)`.
    obtain ⟨U, V, hU, hV, hgU, hhV, hsubW⟩ := hW (g, h) hghW
    have hagU : U (TG.mul a gstar) := hag.symm ▸ hgU
    obtain ⟨U₁, U₂, hU₁, hU₂, haU₁, hgsU₂, hmulU⟩ :=
      TG.continuous_mul U hU (a, gstar) hagU

    -- Approximate `a ∈ K_G` by `d ∈ D_K ∩ U₁`, and `(g*, h)` by `seq n ∈ U₂ × V`.
    obtain ⟨d, hdDK, hdU₁⟩ := hDK_dense U₁ hU₁ ⟨a, ha_KG, haU₁⟩
    obtain ⟨k₀, hk₀⟩ := hseq_conv V hV hhV
    obtain ⟨n, hkn, hgnU₂⟩ := hgstar U₂ hU₂ hgsU₂ k₀

    -- Then `(d * (seq n).1, (seq n).2) ∈ D ∩ W`.
    refine ⟨(TG.mul d (seq n).1, (seq n).2), ?_, ?_⟩
    · exact ⟨(d, seq n), ⟨hdDK, hseq_EH n⟩, rfl⟩
    · exact hsubW (TG.mul d (seq n).1) (seq n).2 (hmulU d (seq n).1 hdU₁ hgnU₂) (hk₀ n hkn)

/-- **Hausdorff Corollary.**
    The same conclusion holds immediately when `G` and `H` are Hausdorff
    topological groups (the standard convention in topological group theory). -/
theorem problem6_hausdorff_corollary
    {G : Type u} {H : Type v}
    (TG : TopGroup G) (TH : TopGroup H)
    (_hG_t2 : IsHausdorff TG.toTopSpace) (_hH_t2 : IsHausdorff TH.toTopSpace)
    (hG_cc : IsCountablyCompact TG.toTopSpace)
    (hG_css : ∀ K : Set G, IsClosedSubgroup TG K → IsSeparableSubspace TG.toTopSpace K)
    (hH_net : HasCountableNetwork TH.toTopSpace) :
    ∀ L : Set (G × H), IsClosedSubgroup (prodTopGroup TG TH) L →
      IsSeparableSubspace (prodTop TG.toTopSpace TH.toTopSpace) L :=
  problem6_leiderman_morris_2019 TG TH hG_cc hG_css hH_net

end LeidermanMorrisProblem6

#print axioms LeidermanMorrisProblem6.problem6_leiderman_morris_2019
#print axioms LeidermanMorrisProblem6.problem6_hausdorff_corollary
