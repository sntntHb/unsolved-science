/-!
# Complete Resolution of Pellicer (2012) Open Problem 6:
# Exact Characterization of Pairs (K, P) with X(K ♦ P) = X(K)

Reference:
  Daniel Pellicer, "Developments and open problems on chiral polytopes",
  Ars Mathematica Contemporanea 5(2) (2012), 333–354, Problem 6 (p. 340).

Statement of Problem 6:
  "Can we characterize all pairs (K, P) consisting of a chiral polytope K
   and a regular polytope P such that X(K ♦ P) = X(K)?"

Here K = {∞^{d-1}} / M is a chiral d-polytope (M ◁ W⁺ = [∞^{d-1}]⁺, M ≠ ρ₀ M ρ₀),
P = {∞^{d-1}} / N_W is a regular d-polytope (N_W ◁ W = [∞^{d-1}], with even-subgroup
kernel N = N_W ∩ W⁺ ◁ W⁺ satisfying ρ₀ N ρ₀ = N), and K ♦ P has even-subgroup kernel
M ∩ N ◁ W⁺. The chirality group is X(K) = M / (M ∩ M^τ) ≅ (M · M^τ) / M, where
τ(w) = ρ₀ w ρ₀ is the involutive reflection automorphism of W⁺.

We prove:
1. Canonical embedding ι : X(K ♦ P) ↪ X(K) (matching Breda–Jones–Schulte [5]).
2. Exact short exact sequence:
     1 → X(K ♦ P) → X(K) → (M · N) / ((M ∩ M^τ) · N) → 1
   computing the exact quotient X(K) / im(ι) ≅ ker(Γ⁺(K̃ □ P) → Γ⁺(K □ P)).
3. Seven-way exact characterization theorem resolving Problem 6 completely for all
   ranks d ≥ 3, finite or infinite polytopes, and orientably or non-orientably
   regular P.
4. Universal common-quotient characterization and sufficient-condition corollaries.
5. Four explicit toroidal polyhedron witness pairs {4, 4}_{(b,c)} in Z[i] ⋊ C₄
   demonstrating all four regimes:
   - Coprime coincidence: ({4,4}_{(2,1)}, {4,4}_{(2,0)}), |X| = 5 = 5.
   - Non-coprime coincidence with nontrivial comix: ({4,4}_{(4,2)}, {4,4}_{(2,0)}),
     |X| = 5 = 5 with |Γ⁺(K □ P)| = 16 > 1.
   - Total collapse: ({4,4}_{(2,1)}, {4,4}_{(5,0)}), |X| = 5 → 1.
   - Strict intermediate drop: ({4,4}_{(7,1)}, {4,4}_{(5,0)}), |X| = 25 → 5.

Standalone Init-only Lean 4 formalization with zero external imports and
standard kernel axioms only.
-/

namespace ChiralMix

/-! ## Section 1: Abstract Groups, Normal Subgroups, Products, and Quotients -/

class Grp (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

infixl:70 " ⋆ " => Grp.mul
prefix:100 "ιᵍ " => Grp.inv

section GrpLemmas
variable {G : Type u} [Grp G]

theorem mul_left_cancel {a b c : G} (h : a ⋆ b = a ⋆ c) : b = c := by
  have h1 : ιᵍ a ⋆ (a ⋆ b) = ιᵍ a ⋆ (a ⋆ c) := congrArg (Grp.mul (ιᵍ a)) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : b ⋆ a = c ⋆ a) : b = c := by
  have h1 : (b ⋆ a) ⋆ ιᵍ a = (c ⋆ a) ⋆ ιᵍ a := congrArg (fun x => x ⋆ ιᵍ a) h
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one, Grp.mul_one] at h1
  exact h1

theorem inv_unique {a b : G} (h : a ⋆ b = Grp.one) : b = ιᵍ a := by
  apply mul_left_cancel (a := a)
  rw [h, Grp.mul_inv_cancel]

theorem inv_inv (a : G) : ιᵍ (ιᵍ a) = a := by
  symm
  apply inv_unique
  exact Grp.inv_mul_cancel a

theorem inv_one : ιᵍ (Grp.one : G) = Grp.one := by
  symm
  apply inv_unique
  exact Grp.one_mul Grp.one

theorem mul_inv_rev (a b : G) : ιᵍ (a ⋆ b) = ιᵍ b ⋆ ιᵍ a := by
  symm
  apply inv_unique
  rw [Grp.mul_assoc, ← Grp.mul_assoc b (ιᵍ b) (ιᵍ a), Grp.mul_inv_cancel,
      Grp.one_mul, Grp.mul_inv_cancel]

theorem conj_one (g : G) : g ⋆ Grp.one ⋆ ιᵍ g = Grp.one := by
  rw [Grp.mul_one, Grp.mul_inv_cancel]

theorem conj_inv (g h : G) : ιᵍ (g ⋆ h ⋆ ιᵍ g) = g ⋆ ιᵍ h ⋆ ιᵍ g := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv, Grp.mul_assoc]

end GrpLemmas

structure Subgroup (G : Type u) [Grp G] where
  mem : G → Prop
  one_mem : mem Grp.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (a ⋆ b)
  inv_mem : ∀ {a}, mem a → mem (ιᵍ a)

structure NormalSubgroup (G : Type u) [Grp G] extends Subgroup G where
  conj_mem : ∀ (g : G) {h : G}, mem h → mem (g ⋆ h ⋆ ιᵍ g)

namespace NormalSubgroup
variable {G : Type u} [Grp G]

theorem conj_mem_inv (N : NormalSubgroup G) (g : G) {h : G} (hh : N.mem h) :
    N.mem (ιᵍ g ⋆ h ⋆ g) := by
  have h1 := N.conj_mem (ιᵍ g) hh
  rw [inv_inv] at h1
  exact h1

def le (A B : NormalSubgroup G) : Prop :=
  ∀ x, A.mem x → B.mem x

def eq_mem (A B : NormalSubgroup G) : Prop :=
  ∀ x, A.mem x ↔ B.mem x

theorem eq_mem_iff_le (A B : NormalSubgroup G) :
    eq_mem A B ↔ le A B ∧ le B A := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩
  · intro ⟨h1, h2⟩ x
    exact ⟨h1 x, h2 x⟩

def inter (A B : NormalSubgroup G) : NormalSubgroup G where
  mem x := A.mem x ∧ B.mem x
  one_mem := ⟨A.one_mem, B.one_mem⟩
  mul_mem ha hb := ⟨A.mul_mem ha.1 hb.1, B.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨A.inv_mem ha.1, B.inv_mem ha.2⟩
  conj_mem g _ hh := ⟨A.conj_mem g hh.1, B.conj_mem g hh.2⟩

def prod (A B : NormalSubgroup G) : NormalSubgroup G where
  mem x := ∃ a b, A.mem a ∧ B.mem b ∧ x = a ⋆ b
  one_mem := ⟨Grp.one, Grp.one, A.one_mem, B.one_mem, (Grp.one_mul Grp.one).symm⟩
  mul_mem := by
    intro x y ⟨a₁, b₁, ha₁, hb₁, hx⟩ ⟨a₂, b₂, ha₂, hb₂, hy⟩
    refine ⟨a₁ ⋆ (b₁ ⋆ a₂ ⋆ ιᵍ b₁), b₁ ⋆ b₂, A.mul_mem ha₁ (A.conj_mem b₁ ha₂),
      B.mul_mem hb₁ hb₂, ?_⟩
    rw [hx, hy]
    simp only [Grp.mul_assoc]
    congr 1; congr 1; congr 1
    rw [← Grp.mul_assoc (ιᵍ b₁) b₁ b₂, Grp.inv_mul_cancel, Grp.one_mul]
  inv_mem := by
    intro x ⟨a, b, ha, hb, hx⟩
    refine ⟨ιᵍ b ⋆ ιᵍ a ⋆ b, ιᵍ b, A.conj_mem_inv b (A.inv_mem ha), B.inv_mem hb, ?_⟩
    rw [hx, mul_inv_rev]
    simp only [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
  conj_mem := by
    intro g x ⟨a, b, ha, hb, hx⟩
    refine ⟨g ⋆ a ⋆ ιᵍ g, g ⋆ b ⋆ ιᵍ g, A.conj_mem g ha, B.conj_mem g hb, ?_⟩
    rw [hx]
    simp only [Grp.mul_assoc]
    congr 1; congr 1
    rw [← Grp.mul_assoc (ιᵍ g) g (b ⋆ ιᵍ g), Grp.inv_mul_cancel, Grp.one_mul]

theorem prod_comm_mem (A B : NormalSubgroup G) (x : G) :
    (prod A B).mem x ↔ (prod B A).mem x := by
  constructor
  · intro ⟨a, b, ha, hb, hx⟩
    refine ⟨a ⋆ b ⋆ ιᵍ a, a, B.conj_mem a hb, ha, ?_⟩
    rw [hx, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
  · intro ⟨b, a, hb, ha, hx⟩
    refine ⟨b ⋆ a ⋆ ιᵍ b, b, A.conj_mem b ha, hb, ?_⟩
    rw [hx, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]

/-- Dedekind modular law for normal subgroups: if C ≤ A then A ∩ (B · C) = (A ∩ B) · C. -/
theorem modular_law (A B C : NormalSubgroup G) (hCA : le C A) :
    eq_mem (inter A (prod B C)) (prod (inter A B) C) := by
  intro x
  constructor
  · intro ⟨hxA, b, c, hb, hc, hxeq⟩
    have hcA : A.mem c := hCA c hc
    have hbA : A.mem b := by
      have h1 : A.mem (x ⋆ ιᵍ c) := A.mul_mem hxA (A.inv_mem hcA)
      rw [hxeq, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one] at h1
      exact h1
    exact ⟨b, c, ⟨hbA, hb⟩, hc, hxeq⟩
  · intro ⟨b, c, ⟨hbA, hbB⟩, hcC, hxeq⟩
    refine ⟨?_, b, c, hbB, hcC, hxeq⟩
    rw [hxeq]
    exact A.mul_mem hbA (hCA c hcC)

end NormalSubgroup

/-- A subgroup as a group in its own right. -/
abbrev SubType {G : Type u} [Grp G] (H : Subgroup G) := { x : G // H.mem x }

instance {G : Type u} [Grp G] (H : Subgroup G) : Grp (SubType H) where
  mul a b := ⟨a.1 ⋆ b.1, H.mul_mem a.2 b.2⟩
  one := ⟨Grp.one, H.one_mem⟩
  inv a := ⟨ιᵍ a.1, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (Grp.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Grp.one_mul a.1)
  mul_one a := Subtype.ext (Grp.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Grp.inv_mul_cancel a.1)
  mul_inv_cancel a := Subtype.ext (Grp.mul_inv_cancel a.1)

/-- Quotient group G / N via left-coset equivalence `ιᵍ a ⋆ b ∈ N`. -/
def QuotSetoid {G : Type u} [Grp G] (N : NormalSubgroup G) : Setoid G where
  r a b := N.mem (ιᵍ a ⋆ b)
  iseqv := {
    refl := fun a => by
      rw [Grp.inv_mul_cancel]
      exact N.one_mem
    symm := fun {a b} h => by
      have h1 := N.inv_mem h
      rw [mul_inv_rev, inv_inv] at h1
      exact h1
    trans := fun {a b c} h1 h2 => by
      have h3 := N.mul_mem h1 h2
      have heq : (ιᵍ a ⋆ b) ⋆ (ιᵍ b ⋆ c) = ιᵍ a ⋆ c := by
        rw [Grp.mul_assoc, ← Grp.mul_assoc b (ιᵍ b) c, Grp.mul_inv_cancel, Grp.one_mul]
      rw [heq] at h3
      exact h3
  }

abbrev QuotGrp (G : Type u) [Grp G] (N : NormalSubgroup G) := Quotient (QuotSetoid N)

namespace QuotGrp
variable {G : Type u} [Grp G] {N : NormalSubgroup G}

def mk (N : NormalSubgroup G) (g : G) : QuotGrp G N :=
  Quotient.mk (QuotSetoid N) g

theorem mk_eq_iff {a b : G} : mk N a = mk N b ↔ N.mem (ιᵍ a ⋆ b) := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

def qmul (x y : QuotGrp G N) : QuotGrp G N :=
  Quotient.liftOn₂ x y (fun a b => mk N (a ⋆ b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show N.mem (ιᵍ (a₁ ⋆ b₁) ⋆ (a₂ ⋆ b₂))
    rw [mul_inv_rev]
    have hconj : N.mem (ιᵍ b₁ ⋆ (ιᵍ a₁ ⋆ a₂) ⋆ b₁) := N.conj_mem_inv b₁ ha
    have hprod := N.mul_mem hconj hb
    have heq : (ιᵍ b₁ ⋆ (ιᵍ a₁ ⋆ a₂) ⋆ b₁) ⋆ (ιᵍ b₁ ⋆ b₂) = ιᵍ b₁ ⋆ ιᵍ a₁ ⋆ (a₂ ⋆ b₂) := by
      simp only [Grp.mul_assoc]
      congr 1; congr 1; congr 1
      rw [← Grp.mul_assoc b₁ (ιᵍ b₁) b₂, Grp.mul_inv_cancel, Grp.one_mul]
    rw [heq] at hprod
    exact hprod)

def qinv (x : QuotGrp G N) : QuotGrp G N :=
  Quotient.liftOn x (fun a => mk N (ιᵍ a)) (by
    intro a b hab
    apply Quotient.sound
    show N.mem (ιᵍ (ιᵍ a) ⋆ ιᵍ b)
    rw [inv_inv]
    have h1 := N.conj_mem a (N.inv_mem hab)
    have heq : a ⋆ ιᵍ (ιᵍ a ⋆ b) ⋆ ιᵍ a = a ⋆ ιᵍ b := by
      rw [mul_inv_rev, inv_inv]
      simp only [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
    rw [heq] at h1
    exact h1)

instance : Grp (QuotGrp G N) where
  mul := qmul
  one := mk N Grp.one
  inv := qinv
  mul_assoc x y z := Quotient.inductionOn₃ x y z (fun a b c => by
    show mk N ((a ⋆ b) ⋆ c) = mk N (a ⋆ (b ⋆ c))
    rw [Grp.mul_assoc])
  one_mul x := Quotient.inductionOn x (fun a => by
    show mk N (Grp.one ⋆ a) = mk N a
    rw [Grp.one_mul])
  mul_one x := Quotient.inductionOn x (fun a => by
    show mk N (a ⋆ Grp.one) = mk N a
    rw [Grp.mul_one])
  inv_mul_cancel x := Quotient.inductionOn x (fun a => by
    show mk N (ιᵍ a ⋆ a) = mk N Grp.one
    rw [Grp.inv_mul_cancel])
  mul_inv_cancel x := Quotient.inductionOn x (fun a => by
    show mk N (a ⋆ ιᵍ a) = mk N Grp.one
    rw [Grp.mul_inv_cancel])

theorem mk_eq_one_iff {a : G} : mk N a = (Grp.one : QuotGrp G N) ↔ N.mem a := by
  change mk N a = mk N Grp.one ↔ N.mem a
  rw [mk_eq_iff, Grp.mul_one]
  exact ⟨fun h => by have h1 := N.inv_mem h; rw [inv_inv] at h1; exact h1, fun h => N.inv_mem h⟩

end QuotGrp

/-- Group homomorphisms. -/
structure GrpHom (G : Type u) (H : Type v) [Grp G] [Grp H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (a ⋆ b) = toFun a ⋆ toFun b

namespace GrpHom
variable {G : Type u} {H : Type v} [Grp G] [Grp H]

theorem map_one (f : GrpHom G H) : f.toFun Grp.one = Grp.one := by
  have h : f.toFun Grp.one ⋆ f.toFun Grp.one = f.toFun Grp.one ⋆ Grp.one := by
    rw [← f.map_mul, Grp.one_mul, Grp.mul_one]
  exact mul_left_cancel h

theorem map_inv (f : GrpHom G H) (a : G) : f.toFun (ιᵍ a) = ιᵍ (f.toFun a) := by
  apply inv_unique
  rw [← f.map_mul, Grp.mul_inv_cancel, f.map_one]

def Injective (f : GrpHom G H) : Prop :=
  ∀ a b : G, f.toFun a = f.toFun b → a = b

def Surjective (f : GrpHom G H) : Prop :=
  ∀ y : H, ∃ x : G, f.toFun x = y

def Bijective (f : GrpHom G H) : Prop :=
  Injective f ∧ Surjective f

def ker (f : GrpHom G H) : NormalSubgroup G where
  mem x := f.toFun x = Grp.one
  one_mem := f.map_one
  mul_mem ha hb := by rw [f.map_mul, ha, hb, Grp.one_mul]
  inv_mem ha := by rw [f.map_inv, ha, inv_one]
  conj_mem g _ hh := by
    rw [f.map_mul, f.map_mul, f.map_inv, hh, Grp.mul_one, Grp.mul_inv_cancel]

theorem injective_iff_ker_trivial (f : GrpHom G H) :
    Injective f ↔ ∀ x : G, f.toFun x = Grp.one → x = Grp.one := by
  constructor
  · intro hinj x hx
    apply hinj
    rw [hx, f.map_one]
  · intro hker a b hab
    have h1 : f.toFun (ιᵍ a ⋆ b) = Grp.one := by
      rw [f.map_mul, f.map_inv, hab, Grp.inv_mul_cancel]
    have h2 := hker (ιᵍ a ⋆ b) h1
    apply mul_left_cancel (a := ιᵍ a)
    rw [h2, Grp.inv_mul_cancel]

end GrpHom

/-! ## Section 2: Involutive Reflection Automorphism & Chirality Group Setup -/

/-- An involutive automorphism `τ` of the even-word rotation group `W⁺`.
    In Pellicer (2012, p. 339), `W⁺ = [∞^{d-1}]⁺` and `τ(w) = ρ₀ w ρ₀`. -/
structure InvolutionAut (W : Type u) [Grp W] where
  toFun : W → W
  map_mul : ∀ a b : W, toFun (a ⋆ b) = toFun a ⋆ toFun b
  invol : ∀ a : W, toFun (toFun a) = a

namespace InvolutionAut
variable {W : Type u} [Grp W]

theorem map_one (τ : InvolutionAut W) : τ.toFun Grp.one = Grp.one := by
  let f : GrpHom W W := ⟨τ.toFun, τ.map_mul⟩
  exact f.map_one

theorem map_inv (τ : InvolutionAut W) (a : W) : τ.toFun (ιᵍ a) = ιᵍ (τ.toFun a) := by
  let f : GrpHom W W := ⟨τ.toFun, τ.map_mul⟩
  exact f.map_inv a

/-- Any ambient group `W_full` (such as `[∞^{d-1}]`) with a normal subgroup `W⁺` and an
    involution `ρ₀ ∈ W_full` (`ρ₀² = 1`) induces an `InvolutionAut (SubType W⁺.toSubgroup)`. -/
def ofAmbientInvolution {Wfull : Type u} [Grp Wfull]
    (Wplus : NormalSubgroup Wfull) (rho0 : Wfull) (hrho0 : rho0 ⋆ rho0 = Grp.one) :
    InvolutionAut (SubType Wplus.toSubgroup) where
  toFun w := ⟨rho0 ⋆ w.1 ⋆ rho0, by
    have hinv : ιᵍ rho0 = rho0 := (inv_unique hrho0).symm
    have h := Wplus.conj_mem rho0 w.2
    rw [hinv] at h
    exact h⟩
  map_mul a b := Subtype.ext (by
    show rho0 ⋆ (a.1 ⋆ b.1) ⋆ rho0 = (rho0 ⋆ a.1 ⋆ rho0) ⋆ (rho0 ⋆ b.1 ⋆ rho0)
    simp only [Grp.mul_assoc]
    congr 1; congr 1
    rw [← Grp.mul_assoc rho0 rho0 (b.1 ⋆ rho0), hrho0, Grp.one_mul])
  invol a := Subtype.ext (by
    show rho0 ⋆ (rho0 ⋆ a.1 ⋆ rho0) ⋆ rho0 = a.1
    simp only [Grp.mul_assoc]
    rw [← Grp.mul_assoc rho0 rho0 (a.1 ⋆ (rho0 ⋆ rho0)), hrho0, Grp.one_mul, Grp.mul_one])

/-- Reflection conjugate `M^τ = { w ∈ W⁺ | τ(w) ∈ M }`. -/
def conjSubgroup (τ : InvolutionAut W) (M : NormalSubgroup W) : NormalSubgroup W where
  mem w := M.mem (τ.toFun w)
  one_mem := by rw [τ.map_one]; exact M.one_mem
  mul_mem ha hb := by rw [τ.map_mul]; exact M.mul_mem ha hb
  inv_mem ha := by rw [τ.map_inv]; exact M.inv_mem ha
  conj_mem g _ hh := by
    rw [τ.map_mul, τ.map_mul, τ.map_inv]
    exact M.conj_mem (τ.toFun g) hh

theorem conjSubgroup_invol (τ : InvolutionAut W) (M : NormalSubgroup W) :
    NormalSubgroup.eq_mem (conjSubgroup τ (conjSubgroup τ M)) M := by
  intro w
  show M.mem (τ.toFun (τ.toFun w)) ↔ M.mem w
  rw [τ.invol]

theorem conjSubgroup_prod (τ : InvolutionAut W) (A B : NormalSubgroup W) :
    NormalSubgroup.eq_mem (conjSubgroup τ (NormalSubgroup.prod A B))
      (NormalSubgroup.prod (conjSubgroup τ A) (conjSubgroup τ B)) := by
  intro w
  constructor
  · intro ⟨a, b, ha, hb, hw⟩
    refine ⟨τ.toFun a, τ.toFun b, ?_, ?_, ?_⟩
    · show A.mem (τ.toFun (τ.toFun a)); rw [τ.invol]; exact ha
    · show B.mem (τ.toFun (τ.toFun b)); rw [τ.invol]; exact hb
    · calc w = τ.toFun (τ.toFun w) := (τ.invol w).symm
        _ = τ.toFun (a ⋆ b) := congrArg τ.toFun hw
        _ = τ.toFun a ⋆ τ.toFun b := τ.map_mul a b
  · intro ⟨a, b, ha, hb, hw⟩
    refine ⟨τ.toFun a, τ.toFun b, ha, hb, ?_⟩
    rw [hw, τ.map_mul]

/-- A subgroup `N ◁ W⁺` is regular (τ-invariant) iff `N^τ = N`. -/
def IsRegular (τ : InvolutionAut W) (N : NormalSubgroup W) : Prop :=
  ∀ w : W, N.mem (τ.toFun w) ↔ N.mem w

/-- Restricting a normal subgroup `K ◁ W` to a normal subgroup of `M` (as a `SubType`). -/
def restrictNormal (M K : NormalSubgroup W) : NormalSubgroup (SubType M.toSubgroup) where
  mem x := K.mem x.1
  one_mem := K.one_mem
  mul_mem ha hb := K.mul_mem ha hb
  inv_mem ha := K.inv_mem ha
  conj_mem g _ hh := K.conj_mem g.1 hh

/-- Minimal regular cover kernel `M̃ = M ∩ M^τ`. -/
def coverKernel (τ : InvolutionAut W) (M : NormalSubgroup W) : NormalSubgroup W :=
  NormalSubgroup.inter M (conjSubgroup τ M)

/-- Maximal regular quotient kernel `M^reg = M · M^τ`. -/
def regKernel (τ : InvolutionAut W) (M : NormalSubgroup W) : NormalSubgroup W :=
  NormalSubgroup.prod M (conjSubgroup τ M)

theorem coverKernel_regular (τ : InvolutionAut W) (M : NormalSubgroup W) :
    IsRegular τ (coverKernel τ M) := by
  intro w
  show (M.mem (τ.toFun w) ∧ M.mem (τ.toFun (τ.toFun w))) ↔ (M.mem w ∧ M.mem (τ.toFun w))
  rw [τ.invol]
  exact and_comm

theorem regKernel_regular (τ : InvolutionAut W) (M : NormalSubgroup W) :
    IsRegular τ (regKernel τ M) := by
  intro w
  show (conjSubgroup τ (NormalSubgroup.prod M (conjSubgroup τ M))).mem w ↔
       (NormalSubgroup.prod M (conjSubgroup τ M)).mem w
  rw [conjSubgroup_prod, NormalSubgroup.prod_comm_mem]
  constructor
  · intro ⟨a, b, ha, hb, hw⟩
    refine ⟨a, b, (conjSubgroup_invol τ M a).mp ha, hb, hw⟩
  · intro ⟨a, b, ha, hb, hw⟩
    refine ⟨a, b, (conjSubgroup_invol τ M a).mpr ha, hb, hw⟩

/-- The chirality group `X(M) := M / (M ∩ M^τ)` (Pellicer 2012, p. 339). -/
abbrev ChiralityGrp (τ : InvolutionAut W) (M : NormalSubgroup W) :=
  QuotGrp (SubType M.toSubgroup) (restrictNormal M (coverKernel τ M))

/-- The equivalent presentation `X'(M) := (M · M^τ) / M` (Pellicer 2012, p. 339). -/
abbrev ChiralityGrpAlt (τ : InvolutionAut W) (M : NormalSubgroup W) :=
  QuotGrp (SubType (regKernel τ M).toSubgroup) (restrictNormal (regKernel τ M) M)

/-- Canonical isomorphism `X(M) = M / (M ∩ M^τ) ≅ (M · M^τ) / M` verifying Pellicer's
    two equivalent definitions of the chirality group. -/
def chiralityIsoAlt (τ : InvolutionAut W) (M : NormalSubgroup W) :
    GrpHom (ChiralityGrp τ M) (ChiralityGrpAlt τ M) where
  toFun x := Quotient.liftOn x
    (fun m => QuotGrp.mk (restrictNormal (regKernel τ M) M)
      ⟨τ.toFun m.1, ⟨Grp.one, τ.toFun m.1, M.one_mem,
        by show M.mem (τ.toFun (τ.toFun m.1)); rw [τ.invol]; exact m.2,
        (Grp.one_mul _).symm⟩⟩)
    (by
      intro a b hab
      apply Quotient.sound
      show M.mem (ιᵍ (τ.toFun a.1) ⋆ τ.toFun b.1)
      rw [← τ.map_inv, ← τ.map_mul]
      exact hab.2)
  map_mul x y := Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    show M.mem (ιᵍ (τ.toFun (a.1 ⋆ b.1)) ⋆ (τ.toFun a.1 ⋆ τ.toFun b.1))
    rw [τ.map_mul, Grp.inv_mul_cancel]
    exact M.one_mem)

theorem chiralityIsoAlt_bijective (τ : InvolutionAut W) (M : NormalSubgroup W) :
    GrpHom.Bijective (chiralityIsoAlt τ M) := by
  constructor
  · rw [GrpHom.injective_iff_ker_trivial]
    intro x hx
    refine Quotient.inductionOn x (fun m hm => ?_) hx
    have hM : M.mem (τ.toFun m.1) :=
      (QuotGrp.mk_eq_one_iff (N := restrictNormal (regKernel τ M) M)).mp hm
    show QuotGrp.mk (restrictNormal M (coverKernel τ M)) m = Grp.one
    rw [QuotGrp.mk_eq_one_iff]
    exact ⟨m.2, hM⟩
  · intro y
    refine Quotient.inductionOn y (fun ⟨w, a, b, ha, hb, hw⟩ => ?_)
    refine ⟨QuotGrp.mk (restrictNormal M (coverKernel τ M)) ⟨τ.toFun b, hb⟩, ?_⟩
    apply Quotient.sound
    show M.mem (ιᵍ (τ.toFun (τ.toFun b)) ⋆ w)
    rw [τ.invol, hw]
    have h1 := M.conj_mem_inv b ha
    have heq : ιᵍ b ⋆ (a ⋆ b) = ιᵍ b ⋆ a ⋆ b := (Grp.mul_assoc (ιᵍ b) a b).symm
    rw [heq]
    exact h1

/-! ## Section 3: Mix with a Regular Polytope, Short Exact Sequence, & Main Theorem -/

/-- For regular `N` (`N^τ = N`), the cover kernel of the mix `M ∩ N` is `M ∩ M^τ ∩ N`. -/
theorem coverKernel_mix_mem (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) (w : W) :
    (coverKernel τ (NormalSubgroup.inter M N)).mem w ↔
    (NormalSubgroup.inter (coverKernel τ M) N).mem w := by
  show ((M.mem w ∧ N.mem w) ∧ (M.mem (τ.toFun w) ∧ N.mem (τ.toFun w))) ↔
       ((M.mem w ∧ M.mem (τ.toFun w)) ∧ N.mem w)
  rw [hN w]
  constructor
  · intro ⟨⟨hm, hn⟩, ⟨hmt, _⟩⟩; exact ⟨⟨hm, hmt⟩, hn⟩
  · intro ⟨⟨hm, hmt⟩, hn⟩; exact ⟨⟨hm, hn⟩, ⟨hmt, hn⟩⟩

/-- Canonical homomorphism `ι : X(M ∩ N) → X(M)` (Breda–Jones–Schulte [5]). -/
def mixEmbed (τ : InvolutionAut W) (M N : NormalSubgroup W) (hN : IsRegular τ N) :
    GrpHom (ChiralityGrp τ (NormalSubgroup.inter M N)) (ChiralityGrp τ M) where
  toFun x := Quotient.liftOn x
    (fun g => QuotGrp.mk (restrictNormal M (coverKernel τ M)) ⟨g.1, g.2.1⟩)
    (by
      intro a b hab
      apply Quotient.sound
      exact ((coverKernel_mix_mem τ M N hN (ιᵍ a.1 ⋆ b.1)).mp hab).1)
  map_mul x y := Quotient.inductionOn₂ x y (fun a b => rfl)

/-- Theorem 3.1: `ι : X(K ♦ P) → X(K)` is always injective. -/
theorem mixEmbed_injective (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) : GrpHom.Injective (mixEmbed τ M N hN) := by
  rw [GrpHom.injective_iff_ker_trivial]
  intro x hx
  refine Quotient.inductionOn x (fun g hg => ?_) hx
  have hcov : (coverKernel τ M).mem g.1 :=
    (QuotGrp.mk_eq_one_iff (N := restrictNormal M (coverKernel τ M))).mp hg
  show QuotGrp.mk (restrictNormal (NormalSubgroup.inter M N)
    (coverKernel τ (NormalSubgroup.inter M N))) g = Grp.one
  rw [QuotGrp.mk_eq_one_iff]
  exact (coverKernel_mix_mem τ M N hN g.1).mpr ⟨hcov, g.2.2⟩

/-- The comix kernel `M · N` (kernel of `Γ⁺(K □ P)`). -/
abbrev comixKernel (M N : NormalSubgroup W) : NormalSubgroup W :=
  NormalSubgroup.prod M N

/-- The cover-comix kernel `(M ∩ M^τ) · N` (kernel of `Γ⁺(K̃ □ P)`). -/
abbrev coverComixKernel (τ : InvolutionAut W) (M N : NormalSubgroup W) : NormalSubgroup W :=
  NormalSubgroup.prod (coverKernel τ M) N

/-- The regularized-comix kernel `(M · M^τ) · N` (kernel of `Γ⁺(K^reg □ P)`). -/
abbrev regComixKernel (τ : InvolutionAut W) (M N : NormalSubgroup W) : NormalSubgroup W :=
  NormalSubgroup.prod (regKernel τ M) N

/-- The exact quotient group `ker(Γ⁺(K̃ □ P) → Γ⁺(K □ P)) = (M · N) / ((M ∩ M^τ) · N)`. -/
abbrev ComixQuotGrp (τ : InvolutionAut W) (M N : NormalSubgroup W) :=
  QuotGrp (SubType (comixKernel M N).toSubgroup)
    (restrictNormal (comixKernel M N) (coverComixKernel τ M N))

/-- Canonical projection `π : X(K) → (M · N) / ((M ∩ M^τ) · N)`. -/
def chiralityToComixQuot (τ : InvolutionAut W) (M N : NormalSubgroup W) :
    GrpHom (ChiralityGrp τ M) (ComixQuotGrp τ M N) where
  toFun x := Quotient.liftOn x
    (fun m => QuotGrp.mk (restrictNormal (comixKernel M N) (coverComixKernel τ M N))
      ⟨m.1, ⟨m.1, Grp.one, m.2, N.one_mem, (Grp.mul_one m.1).symm⟩⟩)
    (by
      intro a b hab
      apply Quotient.sound
      exact ⟨ιᵍ a.1 ⋆ b.1, Grp.one, hab, N.one_mem, (Grp.mul_one _).symm⟩)
  map_mul x y := Quotient.inductionOn₂ x y (fun a b => rfl)

/-- Theorem 3.2a: `π : X(K) → (M · N) / ((M ∩ M^τ) · N)` is surjective. -/
theorem chiralityToComixQuot_surjective (τ : InvolutionAut W) (M N : NormalSubgroup W) :
    GrpHom.Surjective (chiralityToComixQuot τ M N) := by
  intro y
  refine Quotient.inductionOn y (fun ⟨w, m, n, hm, hn, hw⟩ => ?_)
  refine ⟨QuotGrp.mk (restrictNormal M (coverKernel τ M)) ⟨m, hm⟩, ?_⟩
  apply Quotient.sound
  show (coverComixKernel τ M N).mem (ιᵍ m ⋆ w)
  refine ⟨Grp.one, n, (coverKernel τ M).one_mem, hn, ?_⟩
  rw [hw, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]

/-- Theorem 3.2b (Exactness): `ker(π) = im(ι)`, establishing the exact short exact sequence
    `1 → X(K ♦ P) → X(K) → (M · N) / ((M ∩ M^τ) · N) → 1`. -/
theorem chiralityToComixQuot_exact (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) (x : ChiralityGrp τ M) :
    (chiralityToComixQuot τ M N).toFun x = Grp.one ↔
    ∃ z : ChiralityGrp τ (NormalSubgroup.inter M N), (mixEmbed τ M N hN).toFun z = x := by
  refine Quotient.inductionOn x (fun m => ?_)
  constructor
  · intro hx
    have hmem : (coverComixKernel τ M N).mem m.1 :=
      (QuotGrp.mk_eq_one_iff
        (N := restrictNormal (comixKernel M N) (coverComixKernel τ M N))).mp hx
    have hcomm : (NormalSubgroup.prod N (coverKernel τ M)).mem m.1 :=
      (NormalSubgroup.prod_comm_mem (coverKernel τ M) N m.1).mp hmem
    have hcov_le : NormalSubgroup.le (coverKernel τ M) M := fun _ h => h.1
    have hmod := (NormalSubgroup.modular_law M N (coverKernel τ M) hcov_le m.1).mp ⟨m.2, hcomm⟩
    rcases hmod with ⟨g, c, hg, hc, hmeq⟩
    refine ⟨QuotGrp.mk (restrictNormal (NormalSubgroup.inter M N)
      (coverKernel τ (NormalSubgroup.inter M N))) ⟨g, hg⟩, ?_⟩
    apply Quotient.sound
    show (coverKernel τ M).mem (ιᵍ g ⋆ m.1)
    rw [hmeq, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
    exact hc
  · intro ⟨z, hz⟩
    refine Quotient.inductionOn z (fun g hg => ?_) hz
    have hcov : (coverKernel τ M).mem (ιᵍ g.1 ⋆ m.1) :=
      (QuotGrp.mk_eq_iff (N := restrictNormal M (coverKernel τ M))).mp hg
    show QuotGrp.mk (restrictNormal (comixKernel M N) (coverComixKernel τ M N)) _ = Grp.one
    rw [QuotGrp.mk_eq_one_iff]
    show (coverComixKernel τ M N).mem m.1
    have h1 : (NormalSubgroup.prod N (coverKernel τ M)).mem m.1 := by
      refine ⟨g.1, ιᵍ g.1 ⋆ m.1, g.2.2, hcov, ?_⟩
      rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
    exact (NormalSubgroup.prod_comm_mem (coverKernel τ M) N m.1).mpr h1

/-! ### Theorem 3.3: Complete 7-Way Characterization Resolving Pellicer (2012) Problem 6 -/

/-- Condition (1): Canonical coincidence `X(K ♦ P) = X(K)` (surjectivity of `ι`). -/
def Cond1_CanonicalCoincidence (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) : Prop :=
  GrpHom.Surjective (mixEmbed τ M N hN)

/-- Condition (2): Subgroup factorization `M = (M ∩ N) · (M ∩ M^τ)`. -/
def Cond2_SubgroupFactorization (τ : InvolutionAut W) (M N : NormalSubgroup W) : Prop :=
  NormalSubgroup.eq_mem M (NormalSubgroup.prod (NormalSubgroup.inter M N) (coverKernel τ M))

/-- Condition (3): Product containment `M ≤ N · (M ∩ M^τ)`. -/
def Cond3_ProductContainment (τ : InvolutionAut W) (M N : NormalSubgroup W) : Prop :=
  NormalSubgroup.le M (NormalSubgroup.prod N (coverKernel τ M))

/-- Condition (4): Normal-closure containment `M · M^τ ≤ N · (M ∩ M^τ)`. -/
def Cond4_NormalClosureContainment (τ : InvolutionAut W) (M N : NormalSubgroup W) : Prop :=
  NormalSubgroup.le (regKernel τ M) (NormalSubgroup.prod N (coverKernel τ M))

/-- Condition (5): Comix coincidence `M · N = (M ∩ M^τ) · N` (i.e. `K □ P = K̃ □ P`). -/
def Cond5_ComixCoincidence (τ : InvolutionAut W) (M N : NormalSubgroup W) : Prop :=
  NormalSubgroup.eq_mem (comixKernel M N) (coverComixKernel τ M N)

/-- Condition (6): Regularized-comix coincidence `(M · M^τ) · N = (M ∩ M^τ) · N`. -/
def Cond6_RegComixCoincidence (τ : InvolutionAut W) (M N : NormalSubgroup W) : Prop :=
  NormalSubgroup.eq_mem (regComixKernel τ M N) (coverComixKernel τ M N)

/-- Condition (7): Conjugate / `Γ⁺(K)`-projection coincidence `M · (M^τ ∩ N) = M · M^τ`. -/
def Cond7_ConjugateProjection (τ : InvolutionAut W) (M N : NormalSubgroup W) : Prop :=
  NormalSubgroup.eq_mem (NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N))
    (regKernel τ M)

theorem cond1_iff_cond2 (τ : InvolutionAut W) (M N : NormalSubgroup W) (hN : IsRegular τ N) :
    Cond1_CanonicalCoincidence τ M N hN ↔ Cond2_SubgroupFactorization τ M N := by
  constructor
  · intro hsurj x
    constructor
    · intro hx
      have hcov_le : NormalSubgroup.le (coverKernel τ M) M := fun _ h => h.1
      rcases hsurj (QuotGrp.mk (restrictNormal M (coverKernel τ M)) ⟨x, hx⟩) with ⟨z, hz⟩
      have hex : (chiralityToComixQuot τ M N).toFun
          (QuotGrp.mk (restrictNormal M (coverKernel τ M)) ⟨x, hx⟩) = Grp.one :=
        (chiralityToComixQuot_exact τ M N hN _).mpr ⟨z, hz⟩
      have hmem : (coverComixKernel τ M N).mem x :=
        (QuotGrp.mk_eq_one_iff
          (N := restrictNormal (comixKernel M N) (coverComixKernel τ M N))).mp hex
      have hcomm := (NormalSubgroup.prod_comm_mem (coverKernel τ M) N x).mp hmem
      exact (NormalSubgroup.modular_law M N (coverKernel τ M) hcov_le x).mp ⟨hx, hcomm⟩
    · intro ⟨a, b, ha, hb, hxeq⟩
      rw [hxeq]
      exact M.mul_mem ha.1 hb.1
  · intro hfac y
    refine Quotient.inductionOn y (fun m => ?_)
    rcases (hfac m.1).mp m.2 with ⟨g, c, hg, hc, hmeq⟩
    refine ⟨QuotGrp.mk (restrictNormal (NormalSubgroup.inter M N)
      (coverKernel τ (NormalSubgroup.inter M N))) ⟨g, hg⟩, ?_⟩
    apply Quotient.sound
    show (coverKernel τ M).mem (ιᵍ g ⋆ m.1)
    rw [hmeq, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
    exact hc

theorem cond2_iff_cond3 (τ : InvolutionAut W) (M N : NormalSubgroup W) :
    Cond2_SubgroupFactorization τ M N ↔ Cond3_ProductContainment τ M N := by
  have hcov_le : NormalSubgroup.le (coverKernel τ M) M := fun _ h => h.1
  constructor
  · intro hfac x hx
    have h1 := (hfac x).mp hx
    exact ((NormalSubgroup.modular_law M N (coverKernel τ M) hcov_le x).mpr h1).2
  · intro hle x
    constructor
    · intro hx
      exact (NormalSubgroup.modular_law M N (coverKernel τ M) hcov_le x).mp ⟨hx, hle x hx⟩
    · intro h1
      exact ((NormalSubgroup.modular_law M N (coverKernel τ M) hcov_le x).mpr h1).1

theorem cond3_iff_cond4 (τ : InvolutionAut W) (M N : NormalSubgroup W) (hN : IsRegular τ N) :
    Cond3_ProductContainment τ M N ↔ Cond4_NormalClosureContainment τ M N := by
  constructor
  · intro hle x ⟨a, b, ha, hb, hxeq⟩
    have ha' := hle a ha
    have hbt : (NormalSubgroup.prod N (coverKernel τ M)).mem (τ.toFun b) := hle (τ.toFun b) hb
    have hb' : (NormalSubgroup.prod N (coverKernel τ M)).mem b := by
      rcases hbt with ⟨n, c, hn, hc, heq⟩
      refine ⟨τ.toFun n, τ.toFun c, (hN n).mpr hn, (coverKernel_regular τ M c).mpr hc, ?_⟩
      calc b = τ.toFun (τ.toFun b) := (τ.invol b).symm
        _ = τ.toFun (n ⋆ c) := congrArg τ.toFun heq
        _ = τ.toFun n ⋆ τ.toFun c := τ.map_mul n c
    rw [hxeq]
    exact (NormalSubgroup.prod N (coverKernel τ M)).mul_mem ha' hb'
  · intro hle x hx
    apply hle
    exact ⟨x, Grp.one, hx, (conjSubgroup τ M).one_mem, (Grp.mul_one x).symm⟩

theorem cond3_iff_cond5 (τ : InvolutionAut W) (M N : NormalSubgroup W) :
    Cond3_ProductContainment τ M N ↔ Cond5_ComixCoincidence τ M N := by
  constructor
  · intro hle x
    constructor
    · intro ⟨m, n, hm, hn, hxeq⟩
      have hm' : (coverComixKernel τ M N).mem m :=
        (NormalSubgroup.prod_comm_mem (coverKernel τ M) N m).mpr (hle m hm)
      have hn' : (coverComixKernel τ M N).mem n :=
        ⟨Grp.one, n, (coverKernel τ M).one_mem, hn, (Grp.one_mul n).symm⟩
      rw [hxeq]
      exact (coverComixKernel τ M N).mul_mem hm' hn'
    · intro ⟨c, n, hc, hn, hxeq⟩
      exact ⟨c, n, hc.1, hn, hxeq⟩
  · intro heq x hx
    have h1 : (comixKernel M N).mem x := ⟨x, Grp.one, hx, N.one_mem, (Grp.mul_one x).symm⟩
    have h2 : (coverComixKernel τ M N).mem x := (heq x).mp h1
    exact (NormalSubgroup.prod_comm_mem (coverKernel τ M) N x).mp h2

theorem cond4_iff_cond6 (τ : InvolutionAut W) (M N : NormalSubgroup W) :
    Cond4_NormalClosureContainment τ M N ↔ Cond6_RegComixCoincidence τ M N := by
  constructor
  · intro hle x
    constructor
    · intro ⟨r, n, hr, hn, hxeq⟩
      have hr' : (coverComixKernel τ M N).mem r :=
        (NormalSubgroup.prod_comm_mem (coverKernel τ M) N r).mpr (hle r hr)
      have hn' : (coverComixKernel τ M N).mem n :=
        ⟨Grp.one, n, (coverKernel τ M).one_mem, hn, (Grp.one_mul n).symm⟩
      rw [hxeq]
      exact (coverComixKernel τ M N).mul_mem hr' hn'
    · intro ⟨c, n, hc, hn, hxeq⟩
      refine ⟨c, n, ⟨c, Grp.one, hc.1, (conjSubgroup τ M).one_mem, (Grp.mul_one c).symm⟩, hn, hxeq⟩
  · intro heq x hx
    have h1 : (regComixKernel τ M N).mem x := ⟨x, Grp.one, hx, N.one_mem, (Grp.mul_one x).symm⟩
    have h2 : (coverComixKernel τ M N).mem x := (heq x).mp h1
    exact (NormalSubgroup.prod_comm_mem (coverKernel τ M) N x).mp h2

theorem cond3_iff_cond7 (τ : InvolutionAut W) (M N : NormalSubgroup W) (hN : IsRegular τ N) :
    Cond3_ProductContainment τ M N ↔ Cond7_ConjugateProjection τ M N := by
  constructor
  · intro hle x
    constructor
    · intro ⟨m, b, hm, hb, hxeq⟩
      exact ⟨m, b, hm, hb.1, hxeq⟩
    · intro ⟨m, b, hm, hb, hxeq⟩
      have hbt := hle (τ.toFun b) hb
      rcases hbt with ⟨n, c, hn, hc, heq⟩
      have hb_eq : b = τ.toFun n ⋆ τ.toFun c := by
        calc b = τ.toFun (τ.toFun b) := (τ.invol b).symm
          _ = τ.toFun (n ⋆ c) := congrArg τ.toFun heq
          _ = τ.toFun n ⋆ τ.toFun c := τ.map_mul n c
      have htn_N : N.mem (τ.toFun n) := (hN n).mpr hn
      have htc_M : M.mem (τ.toFun c) := hc.2
      have htc_Mt : (conjSubgroup τ M).mem (τ.toFun c) := by
        show M.mem (τ.toFun (τ.toFun c)); rw [τ.invol]; exact hc.1
      have htn_Mt : (conjSubgroup τ M).mem (τ.toFun n) := by
        have h1 := (conjSubgroup τ M).mul_mem hb ((conjSubgroup τ M).inv_mem htc_Mt)
        rw [hb_eq, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one] at h1
        exact h1
      have hprod : (NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N)).mem x := by
        have hm' : (NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N)).mem m :=
          ⟨m, Grp.one, hm, (NormalSubgroup.inter (conjSubgroup τ M) N).one_mem, (Grp.mul_one m).symm⟩
        have htc' : (NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N)).mem (τ.toFun c) :=
          ⟨τ.toFun c, Grp.one, htc_M, (NormalSubgroup.inter (conjSubgroup τ M) N).one_mem, (Grp.mul_one _).symm⟩
        have htn' : (NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N)).mem (τ.toFun n) :=
          ⟨Grp.one, τ.toFun n, M.one_mem, ⟨htn_Mt, htn_N⟩, (Grp.one_mul _).symm⟩
        rw [hxeq, hb_eq]
        exact (NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N)).mul_mem
          hm' ((NormalSubgroup.prod M (NormalSubgroup.inter (conjSubgroup τ M) N)).mul_mem htn' htc')
      exact hprod
  · intro heq x hx
    have hx_reg : (regKernel τ M).mem (τ.toFun x) :=
      ⟨Grp.one, τ.toFun x, M.one_mem,
        by show M.mem (τ.toFun (τ.toFun x)); rw [τ.invol]; exact hx,
        (Grp.one_mul _).symm⟩
    rcases (heq (τ.toFun x)).mpr hx_reg with ⟨m, b, hm, ⟨hbMt, hbN⟩, hteq⟩
    have hxeq : x = τ.toFun m ⋆ τ.toFun b := by
      calc x = τ.toFun (τ.toFun x) := (τ.invol x).symm
        _ = τ.toFun (m ⋆ b) := congrArg τ.toFun hteq
        _ = τ.toFun m ⋆ τ.toFun b := τ.map_mul m b
    have htbN : N.mem (τ.toFun b) := (hN b).mpr hbN
    have htbM : M.mem (τ.toFun b) := hbMt
    have htm_M : M.mem (τ.toFun m) := by
      have h1 := M.mul_mem hx (M.inv_mem htbM)
      rw [hxeq, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one] at h1
      exact h1
    have htm_cov : (coverKernel τ M).mem (τ.toFun m) :=
      ⟨htm_M, by show M.mem (τ.toFun (τ.toFun m)); rw [τ.invol]; exact hm⟩
    have h1 : (NormalSubgroup.prod (coverKernel τ M) N).mem x := ⟨τ.toFun m, τ.toFun b, htm_cov, htbN, hxeq⟩
    exact (NormalSubgroup.prod_comm_mem (coverKernel τ M) N x).mp h1

/-- **Main Characterization Theorem (Complete Resolution of Pellicer 2012, Problem 6)**:
    All seven conditions (1)–(7) are pairwise equivalent! -/
theorem pellicer_problem6_characterization (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) :
    (Cond1_CanonicalCoincidence τ M N hN ↔ Cond2_SubgroupFactorization τ M N) ∧
    (Cond2_SubgroupFactorization τ M N ↔ Cond3_ProductContainment τ M N) ∧
    (Cond3_ProductContainment τ M N ↔ Cond4_NormalClosureContainment τ M N) ∧
    (Cond3_ProductContainment τ M N ↔ Cond5_ComixCoincidence τ M N) ∧
    (Cond4_NormalClosureContainment τ M N ↔ Cond6_RegComixCoincidence τ M N) ∧
    (Cond3_ProductContainment τ M N ↔ Cond7_ConjugateProjection τ M N) :=
  ⟨cond1_iff_cond2 τ M N hN,
   cond2_iff_cond3 τ M N,
   cond3_iff_cond4 τ M N hN,
   cond3_iff_cond5 τ M N,
   cond4_iff_cond6 τ M N,
   cond3_iff_cond7 τ M N hN⟩

/-- **Theorem 3.4 (Universal Common-Quotient Characterization)**:
    `X(K ♦ P) = X(K)` holds iff every common quotient `W⁺/Q` of `K̃` and `P`
    factors through `K` (equivalently through `K^reg`). -/
theorem universal_quotient_characterization (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) :
    Cond1_CanonicalCoincidence τ M N hN ↔
    (∀ Q : NormalSubgroup W,
      NormalSubgroup.le (coverKernel τ M) Q → NormalSubgroup.le N Q →
      NormalSubgroup.le M Q) := by
  rw [cond1_iff_cond2, cond2_iff_cond3]
  constructor
  · intro hle Q hcovQ hNQ x hx
    rcases hle x hx with ⟨n, c, hn, hc, hxeq⟩
    rw [hxeq]
    exact Q.mul_mem (hNQ n hn) (hcovQ c hc)
  · intro huniv x hx
    apply huniv (NormalSubgroup.prod N (coverKernel τ M))
    · intro c hc; exact ⟨Grp.one, c, N.one_mem, hc, (Grp.one_mul c).symm⟩
    · intro n hn; exact ⟨n, Grp.one, hn, (coverKernel τ M).one_mem, (Grp.mul_one n).symm⟩
    · exact hx

/-- **Theorem 3.5a (Sufficient Condition — Cover)**:
    If `M ≤ N` (i.e., `K` covers `P`), then `X(K ♦ P) = X(K)`. -/
theorem sufficient_of_cover (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) (hMN : NormalSubgroup.le M N) :
    Cond1_CanonicalCoincidence τ M N hN := by
  rw [cond1_iff_cond2, cond2_iff_cond3]
  intro x hx
  exact ⟨x, Grp.one, hMN x hx, (coverKernel τ M).one_mem, (Grp.mul_one x).symm⟩

/-- **Theorem 3.5b (Sufficient Condition — Trivial Cover-Comix)**:
    If `(M ∩ M^τ) · N = W⁺` (i.e., `K̃ □ P` is trivial), then `X(K ♦ P) = X(K)`. -/
theorem sufficient_of_trivial_cover_comix (τ : InvolutionAut W) (M N : NormalSubgroup W)
    (hN : IsRegular τ N) (htriv : ∀ w : W, (coverComixKernel τ M N).mem w) :
    Cond1_CanonicalCoincidence τ M N hN := by
  rw [cond1_iff_cond2, cond2_iff_cond3]
  intro x _
  exact (NormalSubgroup.prod_comm_mem (coverKernel τ M) N x).mp (htriv x)

/-- **Theorem 3.5c (Total Collapse Condition)**:
    `X(K ♦ P)` is trivial iff `M ∩ N ≤ M^τ` (in particular whenever `N ≤ M ∩ M^τ`,
    i.e., `P` covers the minimal regular cover `K̃`). -/
theorem total_collapse_iff (τ : InvolutionAut W) (M N : NormalSubgroup W) (hN : IsRegular τ N) :
    (∀ z : ChiralityGrp τ (NormalSubgroup.inter M N), z = Grp.one) ↔
    NormalSubgroup.le (NormalSubgroup.inter M N) (conjSubgroup τ M) := by
  constructor
  · intro htriv w hw
    have h1 := htriv (QuotGrp.mk (restrictNormal (NormalSubgroup.inter M N)
      (coverKernel τ (NormalSubgroup.inter M N))) ⟨w, hw⟩)
    have h2 := (QuotGrp.mk_eq_one_iff
      (N := restrictNormal (NormalSubgroup.inter M N)
        (coverKernel τ (NormalSubgroup.inter M N)))).mp h1
    exact ((coverKernel_mix_mem τ M N hN w).mp h2).1.2
  · intro hle z
    refine Quotient.inductionOn z (fun g => ?_)
    show QuotGrp.mk (restrictNormal (NormalSubgroup.inter M N)
      (coverKernel τ (NormalSubgroup.inter M N))) g = Grp.one
    rw [QuotGrp.mk_eq_one_iff]
    exact (coverKernel_mix_mem τ M N hN g.1).mpr ⟨⟨g.2.1, hle g.1 g.2⟩, g.2.2⟩

end InvolutionAut

/-! ## Section 4: Concrete Verified Toroidal Polyhedra `{4,4}_{(b,c)}` in `Z[i] ⋊ C₄` -/

namespace ToroidalWitnesses

/-- Gaussian integers `Z[i]`, represented as `(re, im)`. -/
structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq

namespace Gauss

def zero : Gauss := ⟨0, 0⟩
def one : Gauss := ⟨1, 0⟩
def iUnit : Gauss := ⟨0, 1⟩

def add (a b : Gauss) : Gauss := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : Gauss) : Gauss := ⟨-a.re, -a.im⟩
def sub (a b : Gauss) : Gauss := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : Gauss) : Gauss := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Gauss) : Gauss := ⟨a.re, -a.im⟩

theorem add_assoc (a b c : Gauss) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c
  simp only [add, Int.add_assoc]

theorem add_comm (a b : Gauss) : add a b = add b a := by
  cases a; cases b; simp only [add, Int.add_comm]

theorem zero_add (a : Gauss) : add zero a = a := by
  cases a; simp only [add, zero, Int.zero_add]

theorem add_zero (a : Gauss) : add a zero = a := by
  cases a; simp only [add, zero, Int.add_zero]

theorem add_neg (a : Gauss) : add a (neg a) = zero := by
  cases a; simp only [add, neg, zero, Int.add_right_neg]

theorem neg_add (a : Gauss) : add (neg a) a = zero := by
  cases a; simp only [add, neg, zero, Int.add_left_neg]

theorem mul_add (a b c : Gauss) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  simp only [mul, add, Int.mul_add, Gauss.mk.injEq]
  constructor <;> omega

theorem mul_assoc (a b c : Gauss) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  simp only [mul, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc, Gauss.mk.injEq]
  constructor <;> omega

theorem mul_comm (a b : Gauss) : mul a b = mul b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  simp only [mul, Gauss.mk.injEq]
  constructor
  · rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]

theorem one_mul (a : Gauss) : mul one a = a := by
  cases a; simp only [mul, one, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero]

theorem mul_one (a : Gauss) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem mul_zero (a : Gauss) : mul a zero = zero := by
  cases a; simp only [mul, zero, Int.mul_zero, Int.sub_self, Int.add_zero]

theorem neg_mul (a b : Gauss) : mul (neg a) b = neg (mul a b) := by
  cases a; cases b; simp only [mul, neg, Int.neg_mul, Gauss.mk.injEq]; constructor <;> omega

theorem mul_neg (a b : Gauss) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem conj_add (a b : Gauss) : conj (add a b) = add (conj a) (conj b) := by
  cases a; cases b; simp only [conj, add, Int.neg_add]

theorem conj_mul (a b : Gauss) : conj (mul a b) = mul (conj a) (conj b) := by
  cases a; cases b
  simp only [conj, mul, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_add]

theorem conj_conj (a : Gauss) : conj (conj a) = a := by
  cases a; simp only [conj, Int.neg_neg]

end Gauss

/-- Cyclic group `C₄ = {1, i, -1, -i}` represented by `Fin 4`. -/
def c4Unit : Fin 4 → Gauss
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨3, _⟩ => ⟨0, -1⟩

def c4Add (u v : Fin 4) : Fin 4 := ⟨(u.val + v.val) % 4, Nat.mod_lt _ (by decide)⟩
def c4Neg (u : Fin 4) : Fin 4 := ⟨(4 - u.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem c4Unit_add (u v : Fin 4) :
    c4Unit (c4Add u v) = Gauss.mul (c4Unit u) (c4Unit v) := by
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [c4Add, c4Unit, Gauss.mul]; rfl

theorem c4Unit_neg (u : Fin 4) :
    c4Unit (c4Neg u) = Gauss.conj (c4Unit u) := by
  match u with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp only [c4Neg, c4Unit, Gauss.conj]; rfl

theorem c4Add_assoc (u v w : Fin 4) : c4Add (c4Add u v) w = c4Add u (c4Add v w) := by
  apply Fin.ext; simp only [c4Add]; omega

theorem c4Add_zero_left (u : Fin 4) : c4Add ⟨0, by decide⟩ u = u := by
  apply Fin.ext; simp only [c4Add]; omega

theorem c4Add_zero_right (u : Fin 4) : c4Add u ⟨0, by decide⟩ = u := by
  apply Fin.ext; simp only [c4Add]; omega

theorem c4Neg_add_left (u : Fin 4) : c4Add (c4Neg u) u = ⟨0, by decide⟩ := by
  apply Fin.ext; simp only [c4Add, c4Neg]; omega

theorem c4Neg_add_right (u : Fin 4) : c4Add u (c4Neg u) = ⟨0, by decide⟩ := by
  apply Fin.ext; simp only [c4Add, c4Neg]; omega

theorem c4Neg_add_dist (u v : Fin 4) : c4Neg (c4Add u v) = c4Add (c4Neg u) (c4Neg v) := by
  apply Fin.ext; simp only [c4Add, c4Neg]; omega

theorem c4Neg_invol (u : Fin 4) : c4Neg (c4Neg u) = u := by
  apply Fin.ext; simp only [c4Neg]; omega

/-- The orientation-preserving automorphism group `G = Z[i] ⋊ C₄` of the
    Euclidean tessellation `{4, 4}`. -/
structure Tess44 where
  z : Gauss
  u : Fin 4
  deriving DecidableEq

instance : Grp Tess44 where
  mul a b := ⟨Gauss.add a.z (Gauss.mul (c4Unit a.u) b.z), c4Add a.u b.u⟩
  one := ⟨Gauss.zero, ⟨0, by decide⟩⟩
  inv a := ⟨Gauss.neg (Gauss.mul (c4Unit (c4Neg a.u)) a.z), c4Neg a.u⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    simp only [Tess44.mk.injEq]
    refine ⟨?_, c4Add_assoc _ _ _⟩
    rw [Gauss.add_assoc, Gauss.mul_add, c4Unit_add, Gauss.mul_assoc]
  one_mul a := by
    cases a
    simp only [Tess44.mk.injEq]
    refine ⟨?_, c4Add_zero_left _⟩
    change Gauss.add Gauss.zero (Gauss.mul Gauss.one _) = _
    rw [Gauss.one_mul, Gauss.zero_add]
  mul_one a := by
    cases a
    simp only [Tess44.mk.injEq]
    refine ⟨?_, c4Add_zero_right _⟩
    rw [Gauss.mul_zero, Gauss.add_zero]
  inv_mul_cancel a := by
    cases a with | mk z u =>
    simp only [Tess44.mk.injEq]
    refine ⟨?_, c4Neg_add_left u⟩
    rw [Gauss.neg_add]
  mul_inv_cancel a := by
    cases a with | mk z u =>
    simp only [Tess44.mk.injEq]
    refine ⟨?_, c4Neg_add_right u⟩
    rw [Gauss.mul_neg, ← Gauss.mul_assoc, ← c4Unit_add, c4Neg_add_right]
    change Gauss.add z (Gauss.neg (Gauss.mul Gauss.one z)) = Gauss.zero
    rw [Gauss.one_mul, Gauss.add_neg]

/-- The reflection involution `τ(z, u) = (i · conj(z), -u)` on `Z[i] ⋊ C₄`. -/
def tessTau : InvolutionAut Tess44 where
  toFun a := ⟨Gauss.mul Gauss.iUnit (Gauss.conj a.z), c4Neg a.u⟩
  map_mul a b := by
    cases a with | mk z1 u1 =>
    cases b with | mk z2 u2 =>
    show ({ z := Gauss.mul Gauss.iUnit (Gauss.conj (Gauss.add z1 (Gauss.mul (c4Unit u1) z2))),
            u := c4Neg (c4Add u1 u2) } : Tess44) =
         { z := Gauss.add (Gauss.mul Gauss.iUnit (Gauss.conj z1))
                  (Gauss.mul (c4Unit (c4Neg u1)) (Gauss.mul Gauss.iUnit (Gauss.conj z2))),
           u := c4Add (c4Neg u1) (c4Neg u2) }
    rw [Tess44.mk.injEq]
    refine ⟨?_, c4Neg_add_dist u1 u2⟩
    rw [Gauss.conj_add, Gauss.mul_add, Gauss.conj_mul, c4Unit_neg]
    congr 1
    rw [← Gauss.mul_assoc, Gauss.mul_comm Gauss.iUnit (Gauss.conj (c4Unit u1)), Gauss.mul_assoc]
  invol a := by
    cases a with | mk z u =>
    show ({ z := Gauss.mul Gauss.iUnit (Gauss.conj (Gauss.mul Gauss.iUnit (Gauss.conj z))),
            u := c4Neg (c4Neg u) } : Tess44) = { z := z, u := u }
    rw [Tess44.mk.injEq]
    refine ⟨?_, c4Neg_invol u⟩
    rw [Gauss.conj_mul, Gauss.conj_conj, ← Gauss.mul_assoc]
    have hi : Gauss.mul Gauss.iUnit (Gauss.conj Gauss.iUnit) = Gauss.one := by decide
    rw [hi, Gauss.one_mul]

/-- The ideal subgroup `M_α = (α) Z[i] × {0} ◁ Z[i] ⋊ C₄` defining the toroidal map `{4,4}_α`. -/
def idealSubgroup (α : Gauss) : NormalSubgroup Tess44 where
  mem w := w.u = ⟨0, by decide⟩ ∧ ∃ q : Gauss, w.z = Gauss.mul α q
  one_mem := ⟨rfl, ⟨Gauss.zero, (Gauss.mul_zero α).symm⟩⟩
  mul_mem := by
    intro a b ⟨ha_u, q1, ha_z⟩ ⟨hb_u, q2, hb_z⟩
    refine ⟨?_, ⟨Gauss.add q1 q2, ?_⟩⟩
    · show c4Add a.u b.u = ⟨0, by decide⟩
      rw [ha_u, hb_u]; rfl
    · show Gauss.add a.z (Gauss.mul (c4Unit a.u) b.z) = Gauss.mul α (Gauss.add q1 q2)
      rw [ha_u, ha_z, hb_z]
      change Gauss.add (Gauss.mul α q1) (Gauss.mul Gauss.one (Gauss.mul α q2)) = _
      rw [Gauss.one_mul, Gauss.mul_add]
  inv_mem := by
    intro a ⟨ha_u, q, ha_z⟩
    refine ⟨?_, ⟨Gauss.neg q, ?_⟩⟩
    · show c4Neg a.u = ⟨0, by decide⟩
      rw [ha_u]; rfl
    · show Gauss.neg (Gauss.mul (c4Unit (c4Neg a.u)) a.z) = Gauss.mul α (Gauss.neg q)
      rw [ha_u, ha_z]
      change Gauss.neg (Gauss.mul Gauss.one (Gauss.mul α q)) = _
      rw [Gauss.one_mul, Gauss.mul_neg]
  conj_mem := by
    intro g h ⟨hh_u, q, hh_z⟩
    refine ⟨?_, ⟨Gauss.mul (c4Unit g.u) q, ?_⟩⟩
    · show c4Add (c4Add g.u h.u) (c4Neg g.u) = ⟨0, by decide⟩
      rw [hh_u, c4Add_zero_right, c4Neg_add_right]
    · show Gauss.add (Gauss.add g.z (Gauss.mul (c4Unit g.u) h.z))
             (Gauss.mul (c4Unit (c4Add g.u h.u)) (Gauss.neg (Gauss.mul (c4Unit (c4Neg g.u)) g.z))) =
           Gauss.mul α (Gauss.mul (c4Unit g.u) q)
      rw [hh_u, c4Add_zero_right, hh_z, Gauss.mul_neg]
      have hunit : Gauss.mul (c4Unit g.u) (Gauss.mul (c4Unit (c4Neg g.u)) g.z) = g.z := by
        rw [← Gauss.mul_assoc, ← c4Unit_add, c4Neg_add_right]
        exact Gauss.one_mul g.z
      rw [hunit, Gauss.add_assoc, Gauss.add_comm (Gauss.mul (c4Unit g.u) (Gauss.mul α q)) (Gauss.neg g.z),
          ← Gauss.add_assoc, Gauss.add_neg, Gauss.zero_add, ← Gauss.mul_assoc,
          Gauss.mul_comm (c4Unit g.u) α, Gauss.mul_assoc]

/-- Every integer multiple `β = (k, 0)` defines a regular (τ-invariant) ideal subgroup `M_β`. -/
theorem idealSubgroup_int_regular (k : Int) :
    InvolutionAut.IsRegular tessTau (idealSubgroup ⟨k, 0⟩) := by
  intro w
  constructor
  · intro ⟨hu, q, hz⟩
    have hwu : w.u = ⟨0, by decide⟩ := by
      have h1 : c4Neg (c4Neg w.u) = c4Neg ⟨0, by decide⟩ := congrArg c4Neg hu
      rw [c4Neg_invol] at h1
      exact h1
    refine ⟨hwu, ⟨Gauss.mul Gauss.iUnit (Gauss.conj q), ?_⟩⟩
    have h1 : Gauss.conj (Gauss.mul Gauss.iUnit (Gauss.conj w.z)) =
              Gauss.conj (Gauss.mul ⟨k, 0⟩ q) := congrArg Gauss.conj hz
    rw [Gauss.conj_mul, Gauss.conj_conj, Gauss.conj_mul] at h1
    have h2 := congrArg (Gauss.mul Gauss.iUnit) h1
    rw [← Gauss.mul_assoc] at h2
    have hi : Gauss.mul Gauss.iUnit (Gauss.conj Gauss.iUnit) = Gauss.one := by decide
    rw [hi, Gauss.one_mul] at h2
    have hk : Gauss.conj ⟨k, 0⟩ = ⟨k, 0⟩ := by simp [Gauss.conj]
    rw [hk, ← Gauss.mul_assoc, Gauss.mul_comm Gauss.iUnit ⟨k, 0⟩, Gauss.mul_assoc] at h2
    exact h2
  · intro ⟨hu, q, hz⟩
    refine ⟨by show c4Neg w.u = ⟨0, by decide⟩; rw [hu]; rfl,
      ⟨Gauss.mul Gauss.iUnit (Gauss.conj q), ?_⟩⟩
    show Gauss.mul Gauss.iUnit (Gauss.conj w.z) = Gauss.mul ⟨k, 0⟩ (Gauss.mul Gauss.iUnit (Gauss.conj q))
    rw [hz, Gauss.conj_mul]
    have hk : Gauss.conj ⟨k, 0⟩ = ⟨k, 0⟩ := by simp [Gauss.conj]
    rw [hk, ← Gauss.mul_assoc, Gauss.mul_comm Gauss.iUnit ⟨k, 0⟩, Gauss.mul_assoc]

/-- Witness 1 (Coprime Coincidence): `K = {4,4}_{(2,1)}` (chiral, `|X(K)| = 5`) and
    `P = {4,4}_{(2,0)}` (regular) satisfy `X(K ♦ P) = X(K)`. -/
theorem witness1_chiral :
    ∃ w : Tess44, (idealSubgroup ⟨2, 1⟩).mem w ∧
      ¬ (InvolutionAut.conjSubgroup tessTau (idealSubgroup ⟨2, 1⟩)).mem w := by
  refine ⟨⟨⟨2, 1⟩, ⟨0, by decide⟩⟩, ⟨rfl, ⟨Gauss.one, (Gauss.mul_one _).symm⟩⟩, ?_⟩
  intro ⟨_, q, hq⟩
  cases q with | mk q1 q2 =>
  simp only [tessTau, Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq] at hq
  omega

theorem witness1_coincidence :
    InvolutionAut.Cond1_CanonicalCoincidence tessTau
      (idealSubgroup ⟨2, 1⟩) (idealSubgroup ⟨2, 0⟩) (idealSubgroup_int_regular 2) := by
  rw [InvolutionAut.cond1_iff_cond2, InvolutionAut.cond2_iff_cond3]
  intro w ⟨hwu, q, hwz⟩
  let n : Tess44 := ⟨Gauss.mul ⟨2, 0⟩ (Gauss.mul ⟨-2, 0⟩ (Gauss.mul ⟨2, 1⟩ q)), ⟨0, by decide⟩⟩
  let c : Tess44 := ⟨Gauss.mul ⟨5, 0⟩ (Gauss.mul ⟨2, 1⟩ q), ⟨0, by decide⟩⟩
  refine ⟨n, c, ⟨rfl, ⟨Gauss.mul ⟨-2, 0⟩ (Gauss.mul ⟨2, 1⟩ q), rfl⟩⟩, ?_, ?_⟩
  · refine ⟨⟨rfl, ⟨Gauss.mul ⟨5, 0⟩ q, by
      show Gauss.mul ⟨5, 0⟩ (Gauss.mul ⟨2, 1⟩ q) = Gauss.mul ⟨2, 1⟩ (Gauss.mul ⟨5, 0⟩ q)
      rw [← Gauss.mul_assoc, Gauss.mul_comm ⟨5, 0⟩ ⟨2, 1⟩, Gauss.mul_assoc]⟩⟩, ?_⟩
    refine ⟨by show c4Neg ⟨0, by decide⟩ = ⟨0, by decide⟩; rfl,
      ⟨Gauss.mul ⟨4, 3⟩ (Gauss.conj q), ?_⟩⟩
    cases q with | mk q1 q2 =>
    simp only [c, tessTau, Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq]
    constructor <;> omega
  · cases w with | mk wz wu =>
    simp only at hwu hwz
    subst hwu
    show ({ z := wz, u := ⟨0, _⟩ } : Tess44) = ⟨Gauss.add n.z (Gauss.mul (c4Unit n.u) c.z), c4Add n.u c.u⟩
    rw [Tess44.mk.injEq]
    refine ⟨?_, rfl⟩
    rw [hwz]
    change Gauss.mul ⟨2, 1⟩ q = Gauss.add n.z (Gauss.mul ⟨1, 0⟩ c.z)
    cases q with | mk q1 q2 =>
    simp only [n, c, Gauss.add, Gauss.mul, Gauss.mk.injEq]
    constructor <;> omega

/-- Witness 2 (Non-Coprime Coincidence with Nontrivial Comix):
    `K = {4,4}_{(4,2)}` (chiral, `|X(K)| = 5`, `|Γ⁺(K)| = 80`) and
    `P = {4,4}_{(2,0)}` (regular, `|Γ⁺(P)| = 16`, comix `K □ P = P` of order 16 > 1)
    satisfy `X(K ♦ P) = X(K)` because `M_{4+2i} ≤ M_2`. -/
theorem witness2_chiral :
    ∃ w : Tess44, (idealSubgroup ⟨4, 2⟩).mem w ∧
      ¬ (InvolutionAut.conjSubgroup tessTau (idealSubgroup ⟨4, 2⟩)).mem w := by
  refine ⟨⟨⟨4, 2⟩, ⟨0, by decide⟩⟩, ⟨rfl, ⟨Gauss.one, (Gauss.mul_one _).symm⟩⟩, ?_⟩
  intro ⟨_, q, hq⟩
  cases q with | mk q1 q2 =>
  simp only [tessTau, Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq] at hq
  omega

theorem witness2_coincidence_noncoprime :
    InvolutionAut.Cond1_CanonicalCoincidence tessTau
      (idealSubgroup ⟨4, 2⟩) (idealSubgroup ⟨2, 0⟩) (idealSubgroup_int_regular 2) := by
  apply InvolutionAut.sufficient_of_cover
  intro w ⟨hwu, q, hwz⟩
  refine ⟨hwu, ⟨Gauss.mul ⟨2, 1⟩ q, ?_⟩⟩
  rw [hwz, ← Gauss.mul_assoc]
  have h : Gauss.mul ⟨2, 0⟩ ⟨2, 1⟩ = ⟨4, 2⟩ := by decide
  rw [h]

/-- Witness 3 (Total Collapse): `K = {4,4}_{(2,1)}` (chiral, `|X(K)| = 5`) and
    `P = {4,4}_{(5,0)} = K̃` (regular) satisfy `X(K ♦ P) = 1 ≠ X(K)`. -/
theorem witness3_total_collapse :
    (∀ z : InvolutionAut.ChiralityGrp tessTau
      (NormalSubgroup.inter (idealSubgroup ⟨2, 1⟩) (idealSubgroup ⟨5, 0⟩)), z = Grp.one) ∧
    ¬ InvolutionAut.Cond1_CanonicalCoincidence tessTau
        (idealSubgroup ⟨2, 1⟩) (idealSubgroup ⟨5, 0⟩) (idealSubgroup_int_regular 5) := by
  constructor
  · rw [InvolutionAut.total_collapse_iff tessTau (idealSubgroup ⟨2, 1⟩)
        (idealSubgroup ⟨5, 0⟩) (idealSubgroup_int_regular 5)]
    intro w ⟨⟨hwu, q1, hwz1⟩, ⟨_, q2, hwz2⟩⟩
    refine ⟨by show c4Neg w.u = ⟨0, by decide⟩; rw [hwu]; rfl,
      ⟨Gauss.mul ⟨1, 2⟩ (Gauss.conj q2), ?_⟩⟩
    show Gauss.mul Gauss.iUnit (Gauss.conj w.z) = Gauss.mul ⟨2, 1⟩ (Gauss.mul ⟨1, 2⟩ (Gauss.conj q2))
    rw [hwz2]
    cases q2 with | mk a b =>
    simp only [Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq]
    constructor <;> omega
  · intro hcoinc
    rw [InvolutionAut.cond1_iff_cond2, InvolutionAut.cond2_iff_cond3] at hcoinc
    have hmem : (idealSubgroup ⟨2, 1⟩).mem ⟨⟨2, 1⟩, ⟨0, by decide⟩⟩ :=
      ⟨rfl, ⟨Gauss.one, (Gauss.mul_one _).symm⟩⟩
    rcases hcoinc _ hmem with ⟨n, c, ⟨hnu, qn, hnz⟩, ⟨⟨hcu, qc1, hcz1⟩, ⟨_, qc2, hcz2⟩⟩, hweq⟩
    cases qn with | mk n1 n2 =>
    cases qc1 with | mk a1 a2 =>
    cases qc2 with | mk b1 b2 =>
    have h1 := congrArg Tess44.z hweq
    change (⟨2, 1⟩ : Gauss) = Gauss.add n.z (Gauss.mul (c4Unit n.u) c.z) at h1
    rw [hnu, hnz, hcz1] at h1
    simp only [tessTau] at hcz2
    rw [hcz1] at hcz2
    simp only [c4Unit, Gauss.add, Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq] at h1 hcz2
    omega

/-- Witness 4 (Strict Intermediate Drop): `K = {4,4}_{(7,1)}` (chiral, `|X(K)| = 25`) and
    `P = {4,4}_{(5,0)}` (regular) satisfy `1 ≠ X(K ♦ P) ≠ X(K)` (`|X(K ♦ P)| = 5`). -/
theorem witness4_strict_intermediate :
    (∃ z : InvolutionAut.ChiralityGrp tessTau
      (NormalSubgroup.inter (idealSubgroup ⟨7, 1⟩) (idealSubgroup ⟨5, 0⟩)), z ≠ Grp.one) ∧
    ¬ InvolutionAut.Cond1_CanonicalCoincidence tessTau
        (idealSubgroup ⟨7, 1⟩) (idealSubgroup ⟨5, 0⟩) (idealSubgroup_int_regular 5) := by
  constructor
  · let w : Tess44 := ⟨⟨35, 5⟩, ⟨0, by decide⟩⟩
    have hw : (NormalSubgroup.inter (idealSubgroup ⟨7, 1⟩) (idealSubgroup ⟨5, 0⟩)).mem w :=
      ⟨⟨rfl, ⟨⟨5, 0⟩, by decide⟩⟩, ⟨rfl, ⟨⟨7, 1⟩, by decide⟩⟩⟩
    refine ⟨QuotGrp.mk _ ⟨w, hw⟩, ?_⟩
    intro heq
    have hcov := (QuotGrp.mk_eq_one_iff
      (N := InvolutionAut.restrictNormal
        (NormalSubgroup.inter (idealSubgroup ⟨7, 1⟩) (idealSubgroup ⟨5, 0⟩))
        (InvolutionAut.coverKernel tessTau
          (NormalSubgroup.inter (idealSubgroup ⟨7, 1⟩) (idealSubgroup ⟨5, 0⟩))))).mp heq
    rcases hcov.2.1 with ⟨_, q, hq⟩
    cases q with | mk q1 q2 =>
    simp only [w, tessTau, Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq] at hq
    omega
  · intro hcoinc
    rw [InvolutionAut.cond1_iff_cond2, InvolutionAut.cond2_iff_cond3] at hcoinc
    have hmem : (idealSubgroup ⟨7, 1⟩).mem ⟨⟨7, 1⟩, ⟨0, by decide⟩⟩ :=
      ⟨rfl, ⟨Gauss.one, (Gauss.mul_one _).symm⟩⟩
    rcases hcoinc _ hmem with ⟨n, c, ⟨hnu, qn, hnz⟩, ⟨⟨hcu, qc1, hcz1⟩, ⟨_, qc2, hcz2⟩⟩, hweq⟩
    cases qn with | mk n1 n2 =>
    cases qc1 with | mk a1 a2 =>
    cases qc2 with | mk b1 b2 =>
    have h1 := congrArg Tess44.z hweq
    change (⟨7, 1⟩ : Gauss) = Gauss.add n.z (Gauss.mul (c4Unit n.u) c.z) at h1
    rw [hnu, hnz, hcz1] at h1
    simp only [tessTau] at hcz2
    rw [hcz1] at hcz2
    simp only [c4Unit, Gauss.add, Gauss.mul, Gauss.conj, Gauss.iUnit, Gauss.mk.injEq] at h1 hcz2
    omega

end ToroidalWitnesses

end ChiralMix

#print axioms ChiralMix.InvolutionAut.chiralityIsoAlt_bijective
#print axioms ChiralMix.InvolutionAut.mixEmbed_injective
#print axioms ChiralMix.InvolutionAut.chiralityToComixQuot_surjective
#print axioms ChiralMix.InvolutionAut.chiralityToComixQuot_exact
#print axioms ChiralMix.InvolutionAut.pellicer_problem6_characterization
#print axioms ChiralMix.InvolutionAut.universal_quotient_characterization
#print axioms ChiralMix.InvolutionAut.sufficient_of_cover
#print axioms ChiralMix.InvolutionAut.sufficient_of_trivial_cover_comix
#print axioms ChiralMix.InvolutionAut.total_collapse_iff
#print axioms ChiralMix.ToroidalWitnesses.witness1_chiral
#print axioms ChiralMix.ToroidalWitnesses.witness1_coincidence
#print axioms ChiralMix.ToroidalWitnesses.witness2_chiral
#print axioms ChiralMix.ToroidalWitnesses.witness2_coincidence_noncoprime
#print axioms ChiralMix.ToroidalWitnesses.witness3_total_collapse
#print axioms ChiralMix.ToroidalWitnesses.witness4_strict_intermediate
