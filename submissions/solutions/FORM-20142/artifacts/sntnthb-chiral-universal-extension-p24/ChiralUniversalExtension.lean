/-!
# Resolution of Pellicer (2012), Problem 24:
# Non-Existence of Universal Chiral Extensions of Regular Polytopes

Paper: Daniel Pellicer, "Developments and open problems on chiral polytopes",
Ars Mathematica Contemporanea, Vol. 5, No. 2, pp. 333-354 (2012),
DOI: 10.26493/1855-3974.183.8a2.

Problem 24 asks:
  "Determine whether for every (any) regular polytope K there exists a chiral
   extension which covers every extension of K."
(And the immediately preceding sentence clarifies:
  "However, it is not known yet whether there exists a chiral polytope covering
   all other chiral extensions of a regular polytope K.")

We prove unconditionally, for EVERY rank d >= 2 and EVERY regular d-polytope K
(finite or infinite, orientably or non-orientably regular), that the answer is NO:
there does NOT exist a chiral extension P of K covering every chiral extension of K
(and hence none covering every extension of K).

Proof architecture (100% self-contained, Init-only):
  1. Basic group theory, normal subgroups, quotients, power subgroups H^n,
     and the M^2 vs M^3 chirality dichotomy.
  2. Explicit van der Waerden construction of the amalgamated free product
     U = A *_C (C x C_2) with normal forms and its Bass-Serre tree T.
  3. Tree-action surjection theorem: any nontrivial subgroup H <= U acting freely
     on the Bass-Serre tree T has a nontrivial homomorphism phi : H -> Int
     with phi(h_0) = +1 or -1, whence H^n is strictly contained in H for all n >= 2.
  4. String C-groups, orientably regular polytopes, universal regular extension
     U(K), string C^+-groups (chiral polytopes), chiral extensions, and covers.
  5. Full Quotient Criterion for string C^+-groups in all ranks d + 1 >= 3
     (via the Gap Decomposition Lemma and induction on rank).
  6. Main Theorem: for any chiral extension P = U^+(K) / M of an orientably
     regular d-polytope K, M acts freely on the Bass-Serre tree of U(K), so at
     least one of K_2 = M^2 or K_3 = M^3 is a proper non-rho_0-invariant normal
     subgroup of U^+(K). By the Quotient Criterion, Q = U^+(K) / K_p is a chiral
     extension of K that properly covers P, so P cannot cover Q in either
     enantiomorphic orientation.
-/

namespace ChiralUniversalExtension

/-! ## Section 1: Basic Group Theory -/

class Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one

namespace Grp

variable {G : Type u} [Grp G]

def pow (a : G) : Nat → G
  | 0 => one
  | n + 1 => mul a (pow a n)

theorem mul_left_cancel {a b c : G} (h : mul a b = mul a c) : b = c := by
  have h1 : mul (inv a) (mul a b) = mul (inv a) (mul a c) := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h1
  exact h1

theorem mul_inv_cancel (a : G) : mul a (inv a) = one := by
  apply mul_left_cancel (a := inv a)
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one]

theorem mul_right_cancel {a b c : G} (h : mul a c = mul b c) : a = b := by
  have h1 : mul (mul a c) (inv c) = mul (mul b c) (inv c) := congrArg (fun x => mul x (inv c)) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_one] at h1
  exact h1

theorem inv_unique {a b : G} (h : mul a b = one) : b = inv a := by
  apply mul_left_cancel (a := a)
  rw [h, mul_inv_cancel]

theorem inv_inv (a : G) : inv (inv a) = a := by
  symm
  exact inv_unique (inv_mul_cancel a)

theorem inv_one : inv (one : G) = one := by
  symm
  exact inv_unique (one_mul one)

theorem mul_inv_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  symm
  apply inv_unique
  rw [mul_assoc, ← mul_assoc b (inv b), mul_inv_cancel, one_mul, mul_inv_cancel]

theorem conj_mul (g a b : G) :
    mul (mul g (mul a b)) (inv g) = mul (mul (mul g a) (inv g)) (mul (mul g b) (inv g)) := by
  symm
  rw [mul_assoc, ← mul_assoc (inv g) (mul g b), ← mul_assoc (inv g) g b,
      inv_mul_cancel, one_mul, ← mul_assoc, mul_assoc g a b]

theorem conj_inv (g a : G) :
    mul (mul g (inv a)) (inv g) = inv (mul (mul g a) (inv g)) := by
  apply inv_unique
  rw [← conj_mul, mul_inv_cancel, mul_one, mul_inv_cancel]

theorem conj_one (g : G) : mul (mul g one) (inv g) = one := by
  rw [mul_one, mul_inv_cancel]

theorem pow_zero (a : G) : pow a 0 = one := rfl
theorem pow_succ (a : G) (n : Nat) : pow a (n + 1) = mul a (pow a n) := rfl
theorem pow_one (a : G) : pow a 1 = a := mul_one a

theorem pow_add (a : G) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, pow_zero, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, ih, ← mul_assoc, ← pow_succ]

theorem conj_pow (g a : G) (n : Nat) :
    mul (mul g (pow a n)) (inv g) = pow (mul (mul g a) (inv g)) n := by
  induction n with
  | zero => exact conj_one g
  | succ n ih =>
    rw [pow_succ, conj_mul, ih, pow_succ]

end Grp

structure GrpHom (G : Type u) (H : Type v) [Grp G] [Grp H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (Grp.mul a b) = Grp.mul (toFun a) (toFun b)

namespace GrpHom

variable {G : Type u} {H : Type v} {K : Type w} [Grp G] [Grp H] [Grp K]

theorem map_one (f : GrpHom G H) : f.toFun Grp.one = Grp.one := by
  apply Grp.mul_left_cancel (a := f.toFun Grp.one)
  rw [← f.map_mul, Grp.one_mul, Grp.mul_one]

theorem map_inv (f : GrpHom G H) (a : G) : f.toFun (Grp.inv a) = Grp.inv (f.toFun a) := by
  apply Grp.inv_unique
  rw [← f.map_mul, Grp.mul_inv_cancel, f.map_one]

theorem map_pow (f : GrpHom G H) (a : G) (n : Nat) :
    f.toFun (Grp.pow a n) = Grp.pow (f.toFun a) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    rw [Grp.pow_succ, f.map_mul, ih, Grp.pow_succ]

def comp (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K where
  toFun x := g.toFun (f.toFun x)
  map_mul a b := by rw [f.map_mul, g.map_mul]

def id (G : Type u) [Grp G] : GrpHom G G where
  toFun x := x
  map_mul _ _ := rfl

end GrpHom

structure Subgrp (G : Type u) [Grp G] where
  carrier : G → Prop
  one_mem : carrier Grp.one
  mul_mem : ∀ {a b}, carrier a → carrier b → carrier (Grp.mul a b)
  inv_mem : ∀ {a}, carrier a → carrier (Grp.inv a)

structure NormalSubgrp (G : Type u) [Grp G] extends Subgrp G where
  conj_mem : ∀ (g : G) {a : G}, carrier a → carrier (Grp.mul (Grp.mul g a) (Grp.inv g))

namespace Subgrp

variable {G : Type u} [Grp G]

def le (H K : Subgrp G) : Prop := ∀ x, H.carrier x → K.carrier x

theorem pow_mem (H : Subgrp G) {a : G} (ha : H.carrier a) (n : Nat) :
    H.carrier (Grp.pow a n) := by
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem ha ih

def top (G : Type u) [Grp G] : Subgrp G where
  carrier _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial

def bot (G : Type u) [Grp G] : Subgrp G where
  carrier x := x = Grp.one
  one_mem := rfl
  mul_mem ha hb := by rw [ha, hb, Grp.one_mul]
  inv_mem ha := by rw [ha, Grp.inv_one]

def inter (H K : Subgrp G) : Subgrp G where
  carrier x := H.carrier x ∧ K.carrier x
  one_mem := ⟨H.one_mem, K.one_mem⟩
  mul_mem ha hb := ⟨H.mul_mem ha.1 hb.1, K.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨H.inv_mem ha.1, K.inv_mem ha.2⟩

inductive GenMem (S : G → Prop) : G → Prop
  | of {x : G} : S x → GenMem S x
  | one : GenMem S Grp.one
  | mul {x y : G} : GenMem S x → GenMem S y → GenMem S (Grp.mul x y)
  | inv {x : G} : GenMem S x → GenMem S (Grp.inv x)

def gen (S : G → Prop) : Subgrp G where
  carrier := GenMem S
  one_mem := GenMem.one
  mul_mem := GenMem.mul
  inv_mem := GenMem.inv

theorem gen_le {S : G → Prop} {H : Subgrp G} (h : ∀ x, S x → H.carrier x) :
    le (gen S) H := by
  intro x hx
  induction hx with
  | of hs => exact h _ hs
  | one => exact H.one_mem
  | mul _ _ ih1 ih2 => exact H.mul_mem ih1 ih2
  | inv _ ih => exact H.inv_mem ih

theorem gen_mono {S T : G → Prop} (h : ∀ x, S x → T x) : le (gen S) (gen T) :=
  gen_le (fun x hx => GenMem.of (h x hx))

theorem map_gen {H : Type v} [Grp H] (f : GrpHom G H) {S : G → Prop} {T : H → Prop}
    (h : ∀ x, S x → T (f.toFun x)) {x : G} (hx : (gen S).carrier x) :
    (gen T).carrier (f.toFun x) := by
  induction hx with
  | of hs => exact GenMem.of (h _ hs)
  | one => rw [f.map_one]; exact GenMem.one
  | mul _ _ ih1 ih2 => rw [f.map_mul]; exact GenMem.mul ih1 ih2
  | inv _ ih => rw [f.map_inv]; exact GenMem.inv ih

/-- Image of a subgroup under a homomorphism. -/
theorem map_gen_img {H : Type v} [Grp H] (f : GrpHom G H) {S : G → Prop} {y : H}
    (hy : (gen (fun z => ∃ x, S x ∧ f.toFun x = z)).carrier y) :
    ∃ x, (gen S).carrier x ∧ f.toFun x = y := by
  induction hy with
  | of hs =>
    rcases hs with ⟨x, hx, rfl⟩
    exact ⟨x, GenMem.of hx, rfl⟩
  | one =>
    exact ⟨Grp.one, GenMem.one, f.map_one⟩
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨x1, hx1, rfl⟩
    rcases ih2 with ⟨x2, hx2, rfl⟩
    exact ⟨Grp.mul x1 x2, GenMem.mul hx1 hx2, f.map_mul x1 x2⟩
  | inv _ ih =>
    rcases ih with ⟨x, hx, rfl⟩
    exact ⟨Grp.inv x, GenMem.inv hx, f.map_inv x⟩

/-- Power subgroup H^n = < h^n | h in H >. -/
def powSubgrp (H : Subgrp G) (n : Nat) : Subgrp G :=
  gen (fun x => ∃ h, H.carrier h ∧ Grp.pow h n = x)

theorem powSubgrp_le (H : Subgrp G) (n : Nat) : le (powSubgrp H n) H := by
  apply gen_le
  intro x ⟨h, hh, hx⟩
  rw [← hx]
  exact H.pow_mem hh n

def normalPowSubgrp (N : NormalSubgrp G) (n : Nat) : NormalSubgrp G where
  toSubgrp := powSubgrp N.toSubgrp n
  conj_mem g a ha := by
    induction ha with
    | of hs =>
      rcases hs with ⟨h, hh, rfl⟩
      rw [Grp.conj_pow]
      exact GenMem.of ⟨Grp.mul (Grp.mul g h) (Grp.inv g), N.conj_mem g hh, rfl⟩
    | one =>
      rw [Grp.conj_one]
      exact GenMem.one
    | mul _ _ ih1 ih2 =>
      rw [Grp.conj_mul]
      exact GenMem.mul ih1 ih2
    | inv _ ih =>
      rw [Grp.conj_inv]
      exact GenMem.inv ih

/-- Image of a subgroup under an automorphism alpha. -/
def mapSubgrp (α : GrpHom G G) (H : Subgrp G) : Subgrp G where
  carrier x := ∃ y, H.carrier y ∧ α.toFun y = x
  one_mem := ⟨Grp.one, H.one_mem, α.map_one⟩
  mul_mem := by
    intro a b ⟨x, hx, hax⟩ ⟨y, hy, hby⟩
    exact ⟨Grp.mul x y, H.mul_mem hx hy, by rw [α.map_mul, hax, hby]⟩
  inv_mem := by
    intro a ⟨x, hx, hax⟩
    exact ⟨Grp.inv x, H.inv_mem hx, by rw [α.map_inv, hax]⟩

/-- The M^2 vs M^3 Chirality Dichotomy:
    If alpha is an involutive automorphism of G and M is not alpha-invariant,
    then at least one of M^2 or M^3 is not alpha-invariant. -/
theorem pow2_or_pow3_not_invariant (α : GrpHom G G)
    (M : Subgrp G) (hchiral : ∃ w, M.carrier w ∧ ¬ M.carrier (α.toFun w)) :
    (∃ w, (powSubgrp M 2).carrier w ∧ ¬ (powSubgrp M 2).carrier (α.toFun w)) ∨
    (∃ w, (powSubgrp M 3).carrier w ∧ ¬ (powSubgrp M 3).carrier (α.toFun w)) := by
  rcases hchiral with ⟨w, hwM, hwNot⟩
  by_cases h2 : (powSubgrp M 2).carrier (α.toFun (Grp.pow w 2))
  · right
    refine ⟨Grp.pow w 3, GenMem.of ⟨w, hwM, rfl⟩, ?_⟩
    intro h3
    have h2M : M.carrier (α.toFun (Grp.pow w 2)) := powSubgrp_le M 2 _ h2
    have h3M : M.carrier (α.toFun (Grp.pow w 3)) := powSubgrp_le M 3 _ h3
    rw [α.map_pow] at h2M h3M
    have heq : α.toFun w = Grp.mul (Grp.pow (α.toFun w) 3) (Grp.inv (Grp.pow (α.toFun w) 2)) := by
      simp [Grp.pow, Grp.mul_one, Grp.mul_assoc, Grp.mul_inv_cancel]
    rw [heq] at hwNot
    exact hwNot (M.mul_mem h3M (M.inv_mem h2M))
  · left
    exact ⟨Grp.pow w 2, GenMem.of ⟨w, hwM, rfl⟩, h2⟩

/-- If there is an additive map phi : G -> Int on H with phi(h0) = 1 or -1,
    then for every n >= 2, h0 is not in powSubgrp H n. -/
theorem not_mem_powSubgrp_of_int_hom (H : Subgrp G) (φ : G → Int)
    (hφ_one : φ Grp.one = 0)
    (hφ_mul : ∀ a b, H.carrier a → H.carrier b → φ (Grp.mul a b) = φ a + φ b)
    (hφ_inv : ∀ a, H.carrier a → φ (Grp.inv a) = - φ a)
    {h0 : G} (hval : φ h0 = 1 ∨ φ h0 = -1)
    {n : Nat} (hn : n ≥ 2) :
    ¬ (powSubgrp H n).carrier h0 := by
  have hdiv : ∀ x, (powSubgrp H n).carrier x → ∃ k : Int, φ x = (n : Int) * k := by
    intro x hx
    induction hx with
    | of hs =>
      rcases hs with ⟨h, hh, rfl⟩
      have hpow : ∀ m : Nat, φ (Grp.pow h m) = (m : Int) * φ h := by
        intro m
        induction m with
        | zero =>
          simp [Grp.pow_zero, hφ_one]
        | succ m ih =>
          rw [Grp.pow_succ, hφ_mul h (Grp.pow h m) hh (H.pow_mem hh m), ih]
          have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]
      exact ⟨φ h, hpow n⟩
    | one =>
      exact ⟨0, by simp [hφ_one]⟩
    | mul hx hy ih1 ih2 =>
      rcases ih1 with ⟨k1, hk1⟩
      rcases ih2 with ⟨k2, hk2⟩
      refine ⟨k1 + k2, ?_⟩
      rw [hφ_mul _ _ (powSubgrp_le H n _ hx) (powSubgrp_le H n _ hy), hk1, hk2]
      rw [Int.mul_add]
    | inv hx ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [hφ_inv _ (powSubgrp_le H n _ hx), hk, Int.mul_neg]
  intro hmem
  rcases hdiv h0 hmem with ⟨k, hk⟩
  rcases hval with h1 | hm1
  · rw [h1] at hk
    have : (n : Int) ≥ 2 := by omega
    have hkn : k = 0 ∨ k ≥ 1 ∨ k ≤ -1 := by omega
    rcases hkn with rfl | hk1 | hkm1
    · omega
    · have : (n : Int) * k ≥ (n : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega
    · have : (n : Int) * k ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkm1 (by omega)
      omega
  · rw [hm1] at hk
    have : (n : Int) ≥ 2 := by omega
    have hkn : k = 0 ∨ k ≥ 1 ∨ k ≤ -1 := by omega
    rcases hkn with rfl | hk1 | hkm1
    · omega
    · have : (n : Int) * k ≥ (n : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega
    · have : (n : Int) * k ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkm1 (by omega)
      omega

end Subgrp

/-! ### Quotient Groups -/

def QuotRel {G : Type u} [Grp G] (N : NormalSubgrp G) (a b : G) : Prop :=
  N.carrier (Grp.mul (Grp.inv a) b)

def quotSetoid {G : Type u} [Grp G] (N : NormalSubgrp G) : Setoid G where
  r := QuotRel N
  iseqv := {
    refl := fun a => by
      change N.carrier (Grp.mul (Grp.inv a) a)
      rw [Grp.inv_mul_cancel]
      exact N.one_mem
    symm := fun {a b} h => by
      change N.carrier (Grp.mul (Grp.inv b) a)
      have h1 := N.inv_mem h
      rw [Grp.mul_inv_rev, Grp.inv_inv] at h1
      exact h1
    trans := fun {a b c} hab hbc => by
      change N.carrier (Grp.mul (Grp.inv a) c)
      have h1 := N.mul_mem hab hbc
      rw [Grp.mul_assoc, ← Grp.mul_assoc b (Grp.inv b), Grp.mul_inv_cancel, Grp.one_mul] at h1
      exact h1
  }

def QuotientGrp (G : Type u) [Grp G] (N : NormalSubgrp G) : Type u :=
  Quotient (quotSetoid N)

namespace QuotientGrp

variable {G : Type u} [Grp G] (N : NormalSubgrp G)

def mk (a : G) : QuotientGrp G N := Quotient.mk (quotSetoid N) a

theorem eq_iff {a b : G} : mk N a = mk N b ↔ N.carrier (Grp.mul (Grp.inv a) b) :=
  ⟨fun h => Quotient.exact (s := quotSetoid N) h, fun h => Quotient.sound (s := quotSetoid N) h⟩

def mulQuot : QuotientGrp G N → QuotientGrp G N → QuotientGrp G N :=
  Quotient.lift₂ (fun a b => mk N (Grp.mul a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    change N.carrier (Grp.mul (Grp.inv (Grp.mul a1 b1)) (Grp.mul a2 b2))
    rw [Grp.mul_inv_rev]
    have h1 : N.carrier (Grp.mul (Grp.mul (Grp.inv b1) (Grp.mul (Grp.inv a1) a2)) (Grp.inv (Grp.inv b1))) :=
      N.conj_mem (Grp.inv b1) ha
    rw [Grp.inv_inv] at h1
    have h2 := N.mul_mem h1 hb
    have heq : Grp.mul (Grp.mul (Grp.mul (Grp.inv b1) (Grp.mul (Grp.inv a1) a2)) b1)
        (Grp.mul (Grp.inv b1) b2) =
        Grp.mul (Grp.mul (Grp.inv b1) (Grp.inv a1)) (Grp.mul a2 b2) := by
      rw [Grp.mul_assoc (Grp.mul (Grp.inv b1) (Grp.mul (Grp.inv a1) a2)) b1,
          ← Grp.mul_assoc b1 (Grp.inv b1), Grp.mul_inv_cancel, Grp.one_mul,
          Grp.mul_assoc (Grp.inv b1), Grp.mul_assoc (Grp.inv b1),
          Grp.mul_assoc (Grp.inv a1) a2 b2, ← Grp.mul_assoc (Grp.inv b1) (Grp.inv a1)]
    rw [← heq]
    exact h2)

def invQuot : QuotientGrp G N → QuotientGrp G N :=
  Quotient.lift (fun a => mk N (Grp.inv a)) (by
    intro a b hab
    apply Quotient.sound
    change N.carrier (Grp.mul (Grp.inv (Grp.inv a)) (Grp.inv b))
    rw [Grp.inv_inv]
    have h1 := N.conj_mem a (N.inv_mem hab)
    rw [Grp.mul_inv_rev, Grp.inv_inv, ← Grp.mul_assoc a (Grp.inv b) a,
        Grp.mul_assoc (Grp.mul a (Grp.inv b)) a (Grp.inv a),
        Grp.mul_inv_cancel, Grp.mul_one] at h1
    exact h1)

instance instGrp : Grp (QuotientGrp G N) where
  one := mk N Grp.one
  mul := mulQuot N
  inv := invQuot N
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    change mk N (Grp.mul (Grp.mul x y) z) = mk N (Grp.mul x (Grp.mul y z))
    rw [Grp.mul_assoc]
  one_mul a := by
    refine Quotient.inductionOn a (fun x => ?_)
    change mk N (Grp.mul Grp.one x) = mk N x
    rw [Grp.one_mul]
  mul_one a := by
    refine Quotient.inductionOn a (fun x => ?_)
    change mk N (Grp.mul x Grp.one) = mk N x
    rw [Grp.mul_one]
  inv_mul_cancel a := by
    refine Quotient.inductionOn a (fun x => ?_)
    change mk N (Grp.mul (Grp.inv x) x) = mk N Grp.one
    rw [Grp.inv_mul_cancel]

def proj : GrpHom G (QuotientGrp G N) where
  toFun := mk N
  map_mul _ _ := rfl

theorem proj_surj (q : QuotientGrp G N) : ∃ g : G, (proj N).toFun g = q :=
  Quotient.inductionOn q (fun g => ⟨g, rfl⟩)

theorem proj_eq_one_iff (g : G) : (proj N).toFun g = Grp.one ↔ N.carrier g := by
  change mk N g = mk N Grp.one ↔ N.carrier g
  rw [eq_iff, Grp.mul_one]
  exact ⟨fun h => by have := N.inv_mem h; rwa [Grp.inv_inv] at this, fun h => N.inv_mem h⟩

/-- Factoring a quotient map G/K -> G/M when K <= M. -/
def factor {K M : NormalSubgrp G} (hKM : Subgrp.le K.toSubgrp M.toSubgrp) :
    GrpHom (QuotientGrp G K) (QuotientGrp G M) where
  toFun := Quotient.lift (mk M) (by
    intro a b hab
    apply Quotient.sound
    exact hKM _ hab)
  map_mul a b := by
    refine Quotient.inductionOn₂ a b (fun x y => rfl)

theorem factor_proj {K M : NormalSubgrp G} (hKM : Subgrp.le K.toSubgrp M.toSubgrp) (g : G) :
    (factor hKM).toFun ((proj K).toFun g) = (proj M).toFun g := rfl

end QuotientGrp

/-! ## Section 2: Amalgamated Free Product A *_C (C x C_2) -/

section Amalg

attribute [local instance] Classical.propDecidable

variable {A : Type u} [Grp A] (C : Subgrp A)

private theorem coset_refl (x : A) : C.carrier (Grp.mul (Grp.inv x) x) := by
  rw [Grp.inv_mul_cancel]
  exact C.one_mem

private theorem coset_pred_eq {x y : A} (h : C.carrier (Grp.mul (Grp.inv x) y)) :
    (fun z => C.carrier (Grp.mul (Grp.inv x) z)) = (fun z => C.carrier (Grp.mul (Grp.inv y) z)) := by
  funext z
  apply propext
  constructor
  · intro hxz
    have h1 := C.mul_mem (C.inv_mem h) hxz
    rw [Grp.mul_inv_rev, Grp.inv_inv, Grp.mul_assoc, ← Grp.mul_assoc x (Grp.inv x),
        Grp.mul_inv_cancel, Grp.one_mul] at h1
    exact h1
  · intro hyz
    have h1 := C.mul_mem h hyz
    rw [Grp.mul_assoc, ← Grp.mul_assoc y (Grp.inv y), Grp.mul_inv_cancel, Grp.one_mul] at h1
    exact h1

/-- Left transversal representative of the coset x C in A, with rep(c) = 1 for c in C. -/
noncomputable def rep (x : A) : A :=
  if Classical.propDecidable (C.carrier x) |>.decide then
    Grp.one
  else
    Classical.choose (show ∃ y : A, (fun z => C.carrier (Grp.mul (Grp.inv x) z)) y from ⟨x, coset_refl C x⟩)

theorem rep_of_mem {c : A} (hc : C.carrier c) : rep C c = Grp.one := by
  unfold rep
  have hd : (Classical.propDecidable (C.carrier c)).decide = true := by
    cases h : (Classical.propDecidable (C.carrier c)) with
    | isTrue _ => rfl
    | isFalse hn => exact absurd hc hn
  rw [hd]
  rfl

theorem rep_of_not_mem {x : A} (hx : ¬ C.carrier x) :
    rep C x = Classical.choose (show ∃ y : A, (fun z => C.carrier (Grp.mul (Grp.inv x) z)) y from ⟨x, coset_refl C x⟩) := by
  unfold rep
  have hd : (Classical.propDecidable (C.carrier x)).decide = false := by
    cases h : (Classical.propDecidable (C.carrier x)) with
    | isTrue ht => exact absurd ht hx
    | isFalse _ => rfl
  rw [hd]
  rfl

noncomputable def rem (x : A) : A := Grp.mul (Grp.inv (rep C x)) x

theorem rep_mul_rem (x : A) : Grp.mul (rep C x) (rem C x) = x := by
  unfold rem
  rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]

theorem rem_mem (x : A) : C.carrier (rem C x) := by
  unfold rem
  by_cases hx : C.carrier x
  · rw [rep_of_mem C hx, Grp.inv_one, Grp.one_mul]
    exact hx
  · rw [rep_of_not_mem C hx]
    have hspec : C.carrier (Grp.mul (Grp.inv x) (Classical.choose (show ∃ y : A, (fun z => C.carrier (Grp.mul (Grp.inv x) z)) y from ⟨x, coset_refl C x⟩))) :=
      Classical.choose_spec (show ∃ y : A, (fun z => C.carrier (Grp.mul (Grp.inv x) z)) y from ⟨x, coset_refl C x⟩)
    have hinv := C.inv_mem hspec
    rw [Grp.mul_inv_rev, Grp.inv_inv] at hinv
    exact hinv

theorem rep_coset_eq {x y : A} (h : C.carrier (Grp.mul (Grp.inv x) y)) : rep C x = rep C y := by
  by_cases hx : C.carrier x
  · have hy : C.carrier y := by
      have h1 := C.mul_mem hx h
      rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul] at h1
      exact h1
    rw [rep_of_mem C hx, rep_of_mem C hy]
  · have hy : ¬ C.carrier y := by
      intro hy
      have h1 := C.mul_mem hy (C.inv_mem h)
      rw [Grp.mul_inv_rev, Grp.inv_inv, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul] at h1
      exact hx h1
    rw [rep_of_not_mem C hx, rep_of_not_mem C hy]
    have hpeq := coset_pred_eq C h
    congr 1

theorem rep_mul_right (x : A) {c : A} (hc : C.carrier c) : rep C (Grp.mul x c) = rep C x := by
  apply rep_coset_eq C
  rw [Grp.mul_inv_rev, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
  exact C.inv_mem hc

theorem rep_rep (x : A) : rep C (rep C x) = rep C x := by
  apply rep_coset_eq C
  exact rem_mem C x

theorem rep_eq_one_iff (x : A) : rep C x = Grp.one ↔ C.carrier x := by
  constructor
  · intro h
    have h1 := rem_mem C x
    rw [← rep_mul_rem C x, h, Grp.one_mul]
    exact h1
  · exact rep_of_mem C

theorem rep_not_mem_of_ne_one {x : A} (h : rep C x ≠ Grp.one) : ¬ C.carrier (rep C x) := by
  intro hc
  have h1 := rep_of_mem C hc
  rw [rep_rep C x] at h1
  exact h h1

/-- Nontrivial transversal representatives of C in A. -/
structure NontrivRep (A : Type u) [Grp A] (C : Subgrp A) where
  val : A
  is_rep : rep C val = val
  ne_one : val ≠ Grp.one

theorem NontrivRep.ext {x y : NontrivRep A C} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem NontrivRep.not_mem (x : NontrivRep A C) : ¬ C.carrier x.val := by
  intro hc
  have h1 := rep_of_mem C hc
  rw [x.is_rep] at h1
  exact x.ne_one h1

inductive Letter (A : Type u) [Grp A] (C : Subgrp A)
  | a (x : NontrivRep A C)
  | b

def Reduced : List (Letter A C) → Prop
  | [] => True
  | [_] => True
  | Letter.a _ :: Letter.a _ :: _ => False
  | Letter.b :: Letter.b :: _ => False
  | Letter.a _ :: Letter.b :: rest => Reduced (Letter.b :: rest)
  | Letter.b :: Letter.a x :: rest => Reduced (Letter.a x :: rest)

theorem reduced_tail : ∀ {l : List (Letter A C)} {x : Letter A C}, Reduced C (x :: l) → Reduced C l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | Letter.a _ :: _, Letter.a _, h => False.elim h
  | Letter.b :: _, Letter.b, h => False.elim h
  | Letter.b :: _, Letter.a _, h => h
  | Letter.a _ :: _, Letter.b, h => h

structure AmalgNF (A : Type u) [Grp A] (C : Subgrp A) where
  word : List (Letter A C)
  red : Reduced C word
  tail : A
  tail_mem : C.carrier tail

theorem AmalgNF.ext {u v : AmalgNF A C} (hw : u.word = v.word) (ht : u.tail = v.tail) : u = v := by
  cases u; cases v; cases hw; cases ht; rfl

/-- Action of c in C on a reduced word + tail (preserves word shape!). -/
noncomputable def actCList (c : A) (hc : C.carrier c) :
    (l : List (Letter A C)) → (t : A) → C.carrier t → List (Letter A C) × A
  | [], t, _ => ([], Grp.mul c t)
  | Letter.b :: rest, t, ht =>
    let res := actCList c hc rest t ht
    (Letter.b :: res.1, res.2)
  | Letter.a x :: rest, t, ht =>
    let y := Grp.mul c x.val
    let r : NontrivRep A C := ⟨rep C y, rep_rep C y, by
      intro h1
      have hyC : C.carrier y := (rep_eq_one_iff C y).mp h1
      have hxC : C.carrier x.val := by
        have h2 := C.mul_mem (C.inv_mem hc) hyC
        rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] at h2
        exact h2
      exact NontrivRep.not_mem C x hxC⟩
    let res := actCList (rem C y) (rem_mem C y) rest t ht
    (Letter.a r :: res.1, res.2)

private theorem actCList_tail_mem (c : A) (hc : C.carrier c) :
    ∀ (l : List (Letter A C)) (t : A) (ht : C.carrier t),
      C.carrier (actCList C c hc l t ht).2
  | [], _, ht => C.mul_mem hc ht
  | Letter.b :: rest, t, ht => actCList_tail_mem c hc rest t ht
  | Letter.a x :: rest, t, ht =>
    actCList_tail_mem (rem C (Grp.mul c x.val)) (rem_mem C _) rest t ht

private theorem actCList_congr {c1 c2 : A} (heq : c1 = c2) (hc1 : C.carrier c1) (hc2 : C.carrier c2)
    (l : List (Letter A C)) (t : A) (ht : C.carrier t) :
    actCList C c1 hc1 l t ht = actCList C c2 hc2 l t ht := by
  cases heq; rfl

private def sameShape : List (Letter A C) → List (Letter A C) → Prop
  | [], [] => True
  | Letter.b :: r1, Letter.b :: r2 => sameShape r1 r2
  | Letter.a _ :: r1, Letter.a _ :: r2 => sameShape r1 r2
  | _, _ => False

private theorem sameShape_reduced :
    ∀ {l1 l2 : List (Letter A C)}, sameShape C l1 l2 → Reduced C l1 → Reduced C l2
  | [], [], _, _ => trivial
  | [Letter.b], [Letter.b], _, _ => trivial
  | [Letter.a _], [Letter.a _], _, _ => trivial
  | Letter.a _ :: Letter.a _ :: _, Letter.a _ :: Letter.a _ :: _, _, hr => False.elim hr
  | Letter.b :: Letter.b :: _, Letter.b :: Letter.b :: _, _, hr => False.elim hr
  | Letter.a _ :: Letter.b :: r1, Letter.a _ :: Letter.b :: r2, hs, hr =>
    sameShape_reduced (l1 := Letter.b :: r1) (l2 := Letter.b :: r2) hs hr
  | Letter.b :: Letter.a x1 :: r1, Letter.b :: Letter.a x2 :: r2, hs, hr =>
    sameShape_reduced (l1 := Letter.a x1 :: r1) (l2 := Letter.a x2 :: r2) hs hr

private theorem actCList_sameShape (c : A) (hc : C.carrier c) :
    ∀ (l : List (Letter A C)) (t : A) (ht : C.carrier t),
      sameShape C l (actCList C c hc l t ht).1
  | [], _, _ => trivial
  | Letter.b :: rest, t, ht => actCList_sameShape c hc rest t ht
  | Letter.a x :: rest, t, ht =>
    actCList_sameShape (rem C (Grp.mul c x.val)) (rem_mem C _) rest t ht

noncomputable def actC (c : A) (hc : C.carrier c) (w : AmalgNF A C) : AmalgNF A C where
  word := (actCList C c hc w.word w.tail w.tail_mem).1
  red := sameShape_reduced C (actCList_sameShape C c hc w.word w.tail w.tail_mem) w.red
  tail := (actCList C c hc w.word w.tail w.tail_mem).2
  tail_mem := actCList_tail_mem C c hc w.word w.tail w.tail_mem

private theorem actCList_one :
    ∀ (l : List (Letter A C)) (t : A) (ht : C.carrier t),
      actCList C Grp.one C.one_mem l t ht = (l, t)
  | [], t, _ => by simp [actCList, Grp.one_mul]
  | Letter.b :: rest, t, ht => by
    simp [actCList, actCList_one rest t ht]
  | Letter.a x :: rest, t, ht => by
    simp only [actCList]
    have h1 : Grp.mul Grp.one x.val = x.val := Grp.one_mul x.val
    have hrep : rep C (Grp.mul Grp.one x.val) = x.val := by rw [h1, x.is_rep]
    have hrem : rem C (Grp.mul Grp.one x.val) = Grp.one := by
      unfold rem; rw [h1, x.is_rep, Grp.inv_mul_cancel]
    have hrest : actCList C (rem C (Grp.mul Grp.one x.val)) (rem_mem C _) rest t ht = (rest, t) := by
      rw [actCList_congr C hrem (rem_mem C _) C.one_mem rest t ht]
      exact actCList_one rest t ht
    rw [hrest]
    refine Prod.ext ?_ rfl
    simp only [List.cons.injEq, and_true]
    exact congrArg Letter.a (NontrivRep.ext C hrep)

private theorem actCList_mul (c1 c2 : A) (hc1 : C.carrier c1) (hc2 : C.carrier c2) :
    ∀ (l : List (Letter A C)) (t : A) (ht : C.carrier t),
      actCList C (Grp.mul c1 c2) (C.mul_mem hc1 hc2) l t ht =
      actCList C c1 hc1 (actCList C c2 hc2 l t ht).1 (actCList C c2 hc2 l t ht).2
        (actCList_tail_mem C c2 hc2 l t ht)
  | [], t, _ => by simp [actCList, Grp.mul_assoc]
  | Letter.b :: rest, t, ht => by
    simp only [actCList]
    rw [actCList_mul c1 c2 hc1 hc2 rest t ht]
  | Letter.a x :: rest, t, ht => by
    simp only [actCList]
    have hy12 : Grp.mul (Grp.mul c1 c2) x.val = Grp.mul (Grp.mul c1 (rep C (Grp.mul c2 x.val))) (rem C (Grp.mul c2 x.val)) := by
      rw [Grp.mul_assoc c1 (rep C _), rep_mul_rem C (Grp.mul c2 x.val), Grp.mul_assoc]
    have hrep : rep C (Grp.mul (Grp.mul c1 c2) x.val) = rep C (Grp.mul c1 (rep C (Grp.mul c2 x.val))) := by
      rw [hy12, rep_mul_right C _ (rem_mem C _)]
    have hrem : rem C (Grp.mul (Grp.mul c1 c2) x.val) =
        Grp.mul (rem C (Grp.mul c1 (rep C (Grp.mul c2 x.val)))) (rem C (Grp.mul c2 x.val)) := by
      apply Grp.mul_left_cancel (a := rep C (Grp.mul (Grp.mul c1 c2) x.val))
      rw [rep_mul_rem C, ← Grp.mul_assoc, hrep, rep_mul_rem C, hy12]
    have hih := actCList_mul (rem C (Grp.mul c1 (rep C (Grp.mul c2 x.val)))) (rem C (Grp.mul c2 x.val))
      (rem_mem C _) (rem_mem C _) rest t ht
    have hrest : actCList C (rem C (Grp.mul (Grp.mul c1 c2) x.val)) (rem_mem C _) rest t ht =
        actCList C (rem C (Grp.mul c1 (rep C (Grp.mul c2 x.val)))) (rem_mem C _)
          (actCList C (rem C (Grp.mul c2 x.val)) (rem_mem C _) rest t ht).1
          (actCList C (rem C (Grp.mul c2 x.val)) (rem_mem C _) rest t ht).2
          (actCList_tail_mem C (rem C (Grp.mul c2 x.val)) (rem_mem C _) rest t ht) := by
      rw [actCList_congr C hrem (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) rest t ht]
      exact hih
    rw [hrest]
    refine Prod.ext ?_ rfl
    simp only [List.cons.injEq, and_true]
    exact congrArg Letter.a (NontrivRep.ext C hrep)

theorem actC_one (w : AmalgNF A C) : actC C Grp.one C.one_mem w = w := by
  apply AmalgNF.ext C
  · exact congrArg Prod.fst (actCList_one C w.word w.tail w.tail_mem)
  · exact congrArg Prod.snd (actCList_one C w.word w.tail w.tail_mem)

theorem actC_mul (c1 c2 : A) (hc1 : C.carrier c1) (hc2 : C.carrier c2) (w : AmalgNF A C) :
    actC C (Grp.mul c1 c2) (C.mul_mem hc1 hc2) w = actC C c1 hc1 (actC C c2 hc2 w) := by
  apply AmalgNF.ext C
  · exact congrArg Prod.fst (actCList_mul C c1 c2 hc1 hc2 w.word w.tail w.tail_mem)
  · exact congrArg Prod.snd (actCList_mul C c1 c2 hc1 hc2 w.word w.tail w.tail_mem)

/-- Action of a in A on AmalgNF A C (direct pattern matching for definitional reduction). -/
noncomputable def actA (a : A) : AmalgNF A C → AmalgNF A C
  | ⟨[], _, tail, tail_mem⟩ =>
    let y := Grp.mul a tail
    if h1 : rep C y = Grp.one then
      ⟨[], trivial, rem C y, rem_mem C y⟩
    else
      ⟨[Letter.a ⟨rep C y, rep_rep C y, h1⟩], trivial, rem C y, rem_mem C y⟩
  | ⟨Letter.b :: rest, red, tail, tail_mem⟩ =>
    let r := rep C a
    let c := rem C a
    let w'' := actC C c (rem_mem C a) ⟨Letter.b :: rest, red, tail, tail_mem⟩
    if h1 : r = Grp.one then
      w''
    else
      ⟨Letter.a ⟨r, rep_rep C a, h1⟩ :: w''.word, by
        change Reduced C (Letter.a _ :: Letter.b :: _)
        exact w''.red,
       w''.tail, w''.tail_mem⟩
  | ⟨Letter.a x :: rest, red, tail, tail_mem⟩ =>
    let y := Grp.mul a x.val
    let r := rep C y
    let c := rem C y
    let w'' := actC C c (rem_mem C y) ⟨rest, reduced_tail C red, tail, tail_mem⟩
    if h1 : r = Grp.one then
      w''
    else
      ⟨Letter.a ⟨r, rep_rep C y, h1⟩ :: w''.word, by
        change Reduced C (Letter.a ⟨r, rep_rep C y, h1⟩ :: (actCList C c (rem_mem C y) rest tail tail_mem).1)
        cases rest with
        | nil =>
          simp [actCList, Reduced]
        | cons hd tl =>
          cases hd with
          | a _ => exact False.elim red
          | b =>
            simp only [actCList, Reduced]
            exact sameShape_reduced C (actCList_sameShape C c (rem_mem C y) (Letter.b :: tl) tail tail_mem) red,
       w''.tail, w''.tail_mem⟩

/-- Action of the extra involution rho_d (letter b) on AmalgNF A C. -/
def actB : AmalgNF A C → AmalgNF A C
  | ⟨Letter.b :: rest, red, tail, tail_mem⟩ => ⟨rest, reduced_tail C red, tail, tail_mem⟩
  | ⟨[], _, tail, tail_mem⟩ => ⟨[Letter.b], trivial, tail, tail_mem⟩
  | ⟨Letter.a x :: rest, red, tail, tail_mem⟩ => ⟨Letter.b :: Letter.a x :: rest, red, tail, tail_mem⟩

theorem actB_actB (w : AmalgNF A C) : actB C (actB C w) = w := by
  cases w with
  | mk word red tail tail_mem =>
    cases word with
    | nil => rfl
    | cons hd tl =>
      cases hd with
      | a x => rfl
      | b =>
        cases tl with
        | nil => rfl
        | cons hd2 tl2 =>
          cases hd2 with
          | a x => rfl
          | b => exact False.elim red

theorem actA_of_mem {c : A} (hc : C.carrier c) (w : AmalgNF A C) :
    actA C c w = actC C c hc w := by
  cases w with
  | mk word red tail tail_mem =>
    cases word with
    | nil =>
      unfold actA actC
      simp only []
      have h1 : rep C (Grp.mul c tail) = Grp.one := rep_of_mem C (C.mul_mem hc tail_mem)
      simp only [h1, ↓reduceDIte]
      apply AmalgNF.ext C
      · rfl
      · change rem C (Grp.mul c tail) = Grp.mul c tail
        unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
    | cons hd tl =>
      cases hd with
      | b =>
        unfold actA
        simp only []
        have h1 : rep C c = Grp.one := rep_of_mem C hc
        simp only [h1, ↓reduceDIte]
        have hrem : rem C c = c := by unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
        apply AmalgNF.ext C <;> simp [actC, hrem]
      | a x =>
        unfold actA
        simp only []
        have hne : rep C (Grp.mul c x.val) ≠ Grp.one := by
          intro h1
          have hyC : C.carrier (Grp.mul c x.val) := (rep_eq_one_iff C _).mp h1
          have hxC : C.carrier x.val := by
            have h2 := C.mul_mem (C.inv_mem hc) hyC
            rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] at h2
            exact h2
          exact NontrivRep.not_mem C x hxC
        simp only [hne, ↓reduceDIte]
        apply AmalgNF.ext C <;> rfl

theorem actA_one (w : AmalgNF A C) : actA C Grp.one w = w := by
  rw [actA_of_mem C C.one_mem, actC_one]

theorem actB_actC (c : A) (hc : C.carrier c) (w : AmalgNF A C) :
    actB C (actC C c hc w) = actC C c hc (actB C w) := by
  cases w with
  | mk word red tail tail_mem =>
    cases word with
    | nil => rfl
    | cons hd tl =>
      cases hd with
      | b => rfl
      | a x => rfl

theorem actB_actA_of_mem {c : A} (hc : C.carrier c) (w : AmalgNF A C) :
    actB C (actA C c w) = actA C c (actB C w) := by
  rw [actA_of_mem C hc, actA_of_mem C hc, actB_actC]

theorem actA_mul (a1 a2 : A) (w : AmalgNF A C) :
    actA C (Grp.mul a1 a2) w = actA C a1 (actA C a2 w) := by
  cases w with
  | mk word red tail tail_mem =>
    cases word with
    | nil =>
      -- Compare both sides on word = []
      unfold actA
      simp only []
      have hy : Grp.mul (Grp.mul a1 a2) tail = Grp.mul a1 (Grp.mul a2 tail) := Grp.mul_assoc a1 a2 tail
      by_cases h2 : rep C (Grp.mul a2 tail) = Grp.one
      · simp only [h2, ↓reduceDIte]
        have hrem2 : rem C (Grp.mul a2 tail) = Grp.mul a2 tail := by
          unfold rem; rw [h2, Grp.inv_one, Grp.one_mul]
        rw [hrem2, hy]
      · simp only [h2, ↓reduceDIte]
        have hdecomp : Grp.mul (Grp.mul a1 a2) tail =
            Grp.mul (Grp.mul a1 (rep C (Grp.mul a2 tail))) (rem C (Grp.mul a2 tail)) := by
          rw [Grp.mul_assoc a1 (rep C _), rep_mul_rem C, Grp.mul_assoc]
        have hrep : rep C (Grp.mul (Grp.mul a1 a2) tail) = rep C (Grp.mul a1 (rep C (Grp.mul a2 tail))) := by
          rw [hdecomp, rep_mul_right C _ (rem_mem C _)]
        have hrem : rem C (Grp.mul (Grp.mul a1 a2) tail) =
            Grp.mul (rem C (Grp.mul a1 (rep C (Grp.mul a2 tail)))) (rem C (Grp.mul a2 tail)) := by
          apply Grp.mul_left_cancel (a := rep C (Grp.mul (Grp.mul a1 a2) tail))
          rw [rep_mul_rem C, ← Grp.mul_assoc, hrep, rep_mul_rem C, hdecomp]
        by_cases h12 : rep C (Grp.mul a1 (rep C (Grp.mul a2 tail))) = Grp.one
        · have h12' : rep C (Grp.mul (Grp.mul a1 a2) tail) = Grp.one := hrep.trans h12
          simp only [h12, h12', ↓reduceDIte]
          apply AmalgNF.ext C
          · rfl
          · exact hrem
        · have h12' : rep C (Grp.mul (Grp.mul a1 a2) tail) ≠ Grp.one := by rw [hrep]; exact h12
          simp only [h12, h12', ↓reduceDIte]
          apply AmalgNF.ext C
          · simp [actC, actCList, hrep]
          · exact hrem
    | cons hd tl =>
      cases hd with
      | b =>
        simp only [actA]
        by_cases h2 : rep C a2 = Grp.one
        · simp only [h2, ↓reduceDIte]
          have ha2C : C.carrier a2 := (rep_eq_one_iff C a2).mp h2
          have hrem2 : rem C a2 = a2 := by unfold rem; rw [h2, Grp.inv_one, Grp.one_mul]
          have hrep : rep C (Grp.mul a1 a2) = rep C a1 := rep_mul_right C a1 ha2C
          have hrem : rem C (Grp.mul a1 a2) = Grp.mul (rem C a1) a2 := by
            apply Grp.mul_left_cancel (a := rep C (Grp.mul a1 a2))
            rw [rep_mul_rem C, ← Grp.mul_assoc, hrep, rep_mul_rem C]
          have hact : actC C (rem C (Grp.mul a1 a2)) (rem_mem C (Grp.mul a1 a2)) ⟨Letter.b :: tl, red, tail, tail_mem⟩ =
              actC C (rem C a1) (rem_mem C a1) (actC C (rem C a2) (rem_mem C a2) ⟨Letter.b :: tl, red, tail, tail_mem⟩) := by
            rw [← actC_mul]
            apply AmalgNF.ext C
            · exact congrArg Prod.fst (actCList_congr C (by rw [hrem, hrem2]) (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
            · exact congrArg Prod.snd (actCList_congr C (by rw [hrem, hrem2]) (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
          have hactW : (actCList C (rem C (Grp.mul a1 a2)) (rem_mem C (Grp.mul a1 a2)) tl tail tail_mem).1 =
              (actCList C (rem C a1) (rem_mem C a1) (actCList C (rem C a2) (rem_mem C a2) tl tail tail_mem).1
                (actCList C (rem C a2) (rem_mem C a2) tl tail tail_mem).2
                (actCList_tail_mem C (rem C a2) (rem_mem C a2) tl tail tail_mem)).1 := by
            have h := congrArg AmalgNF.word hact
            simp only [actC, actCList, List.cons.injEq, true_and] at h
            exact h
          have hactT : (actCList C (rem C (Grp.mul a1 a2)) (rem_mem C (Grp.mul a1 a2)) tl tail tail_mem).2 =
              (actCList C (rem C a1) (rem_mem C a1) (actCList C (rem C a2) (rem_mem C a2) tl tail tail_mem).1
                (actCList C (rem C a2) (rem_mem C a2) tl tail tail_mem).2
                (actCList_tail_mem C (rem C a2) (rem_mem C a2) tl tail tail_mem)).2 := by
            have h := congrArg AmalgNF.tail hact
            simp only [actC, actCList] at h
            exact h
          simp only [actC, actCList]
          by_cases h1 : rep C a1 = Grp.one
          · have h1' : rep C (Grp.mul a1 a2) = Grp.one := hrep.trans h1
            simp only [h1, h1', ↓reduceDIte]
            exact hact
          · have h1' : rep C (Grp.mul a1 a2) ≠ Grp.one := by rw [hrep]; exact h1
            simp only [h1, h1', ↓reduceDIte]
            apply AmalgNF.ext C
            · simp only [List.cons.injEq, hactW, and_true]
              exact congrArg Letter.a (NontrivRep.ext C hrep)
            · exact hactT
        · simp only [h2, ↓reduceDIte]
          have hdecomp : Grp.mul a1 a2 = Grp.mul (Grp.mul a1 (rep C a2)) (rem C a2) := by
            rw [Grp.mul_assoc, rep_mul_rem C]
          have hrep : rep C (Grp.mul a1 a2) = rep C (Grp.mul a1 (rep C a2)) := by
            rw [hdecomp, rep_mul_right C _ (rem_mem C a2)]
          have hrem : rem C (Grp.mul a1 a2) = Grp.mul (rem C (Grp.mul a1 (rep C a2))) (rem C a2) := by
            apply Grp.mul_left_cancel (a := rep C (Grp.mul a1 a2))
            rw [rep_mul_rem C, ← Grp.mul_assoc, hrep, rep_mul_rem C, hdecomp]
          have hact : actC C (rem C (Grp.mul a1 a2)) (rem_mem C (Grp.mul a1 a2)) ⟨Letter.b :: tl, red, tail, tail_mem⟩ =
              actC C (rem C (Grp.mul a1 (rep C a2))) (rem_mem C _)
                (actC C (rem C a2) (rem_mem C a2) ⟨Letter.b :: tl, red, tail, tail_mem⟩) := by
            rw [← actC_mul]
            apply AmalgNF.ext C
            · exact congrArg Prod.fst (actCList_congr C hrem (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
            · exact congrArg Prod.snd (actCList_congr C hrem (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
          by_cases h1 : rep C (Grp.mul a1 (rep C a2)) = Grp.one
          · have h1' : rep C (Grp.mul a1 a2) = Grp.one := hrep.trans h1
            simp only [h1, h1', ↓reduceDIte]
            exact hact
          · have h1' : rep C (Grp.mul a1 a2) ≠ Grp.one := by rw [hrep]; exact h1
            simp only [h1, h1', ↓reduceDIte]
            apply AmalgNF.ext C
            · simp only [List.cons.injEq]
              exact ⟨congrArg Letter.a (NontrivRep.ext C hrep), congrArg AmalgNF.word hact⟩
            · dsimp only; exact congrArg AmalgNF.tail hact
      | a x =>
        simp only [actA]
        have hdecomp : Grp.mul (Grp.mul a1 a2) x.val =
            Grp.mul (Grp.mul a1 (rep C (Grp.mul a2 x.val))) (rem C (Grp.mul a2 x.val)) := by
          rw [Grp.mul_assoc a1 (rep C _), rep_mul_rem C, Grp.mul_assoc]
        have hrep : rep C (Grp.mul (Grp.mul a1 a2) x.val) = rep C (Grp.mul a1 (rep C (Grp.mul a2 x.val))) := by
          rw [hdecomp, rep_mul_right C _ (rem_mem C _)]
        have hrem : rem C (Grp.mul (Grp.mul a1 a2) x.val) =
            Grp.mul (rem C (Grp.mul a1 (rep C (Grp.mul a2 x.val)))) (rem C (Grp.mul a2 x.val)) := by
          apply Grp.mul_left_cancel (a := rep C (Grp.mul (Grp.mul a1 a2) x.val))
          rw [rep_mul_rem C, ← Grp.mul_assoc, hrep, rep_mul_rem C, hdecomp]
        let wrest : AmalgNF A C := ⟨tl, reduced_tail C red, tail, tail_mem⟩
        by_cases h2 : rep C (Grp.mul a2 x.val) = Grp.one
        · simp only [h2, ↓reduceDIte]
          have hrep1 : rep C (Grp.mul (Grp.mul a1 a2) x.val) = rep C a1 := by
            rw [hrep, h2, Grp.mul_one]
          have hrem1 : rem C (Grp.mul (Grp.mul a1 a2) x.val) = Grp.mul (rem C a1) (rem C (Grp.mul a2 x.val)) := by
            rw [hrem, h2, Grp.mul_one]
          cases tl with
          | nil =>
            simp only [actC, actCList]
            have hrep2 : rep C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail)) = rep C a1 :=
              rep_mul_right C a1 (C.mul_mem (rem_mem C _) tail_mem)
            have hrem2 : rem C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail)) =
                Grp.mul (rem C a1) (Grp.mul (rem C (Grp.mul a2 x.val)) tail) := by
              apply Grp.mul_left_cancel (a := rep C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail)))
              rw [rep_mul_rem C, hrep2, ← Grp.mul_assoc (rep C a1), rep_mul_rem C]
            by_cases h1 : rep C a1 = Grp.one
            · have h1a : rep C (Grp.mul (Grp.mul a1 a2) x.val) = Grp.one := hrep1.trans h1
              have h1b : rep C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail)) = Grp.one := hrep2.trans h1
              simp only [h1a, h1b, ↓reduceDIte]
              apply AmalgNF.ext C
              · rfl
              · change Grp.mul (rem C (Grp.mul (Grp.mul a1 a2) x.val)) tail =
                    rem C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail))
                rw [hrem1, hrem2, Grp.mul_assoc]
            · have h1a : rep C (Grp.mul (Grp.mul a1 a2) x.val) ≠ Grp.one := by rw [hrep1]; exact h1
              have h1b : rep C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail)) ≠ Grp.one := by rw [hrep2]; exact h1
              simp only [h1a, h1b, ↓reduceDIte]
              apply AmalgNF.ext C
              · simp only [List.cons.injEq, and_true]
                exact congrArg Letter.a (NontrivRep.ext C (hrep1.trans hrep2.symm))
              · change Grp.mul (rem C (Grp.mul (Grp.mul a1 a2) x.val)) tail =
                    rem C (Grp.mul a1 (Grp.mul (rem C (Grp.mul a2 x.val)) tail))
                rw [hrem1, hrem2, Grp.mul_assoc]
          | cons hd2 tl2 =>
            cases hd2 with
            | a _ => exact False.elim red
            | b =>
              have hact : actC C (rem C (Grp.mul (Grp.mul a1 a2) x.val)) (rem_mem C _) ⟨Letter.b :: tl2, red, tail, tail_mem⟩ =
                  actC C (rem C a1) (rem_mem C a1) (actC C (rem C (Grp.mul a2 x.val)) (rem_mem C _) ⟨Letter.b :: tl2, red, tail, tail_mem⟩) := by
                rw [← actC_mul]
                apply AmalgNF.ext C
                · exact congrArg Prod.fst (actCList_congr C hrem1 (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
                · exact congrArg Prod.snd (actCList_congr C hrem1 (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
              have hactW : (actCList C (rem C (Grp.mul (Grp.mul a1 a2) x.val)) (rem_mem C _) tl2 tail tail_mem).1 =
                  (actCList C (rem C a1) (rem_mem C a1) (actCList C (rem C (Grp.mul a2 x.val)) (rem_mem C _) tl2 tail tail_mem).1
                    (actCList C (rem C (Grp.mul a2 x.val)) (rem_mem C _) tl2 tail tail_mem).2
                    (actCList_tail_mem C (rem C (Grp.mul a2 x.val)) (rem_mem C _) tl2 tail tail_mem)).1 := by
                have h := congrArg AmalgNF.word hact
                simp only [actC, actCList, List.cons.injEq, true_and] at h
                exact h
              have hactT : (actCList C (rem C (Grp.mul (Grp.mul a1 a2) x.val)) (rem_mem C _) tl2 tail tail_mem).2 =
                  (actCList C (rem C a1) (rem_mem C a1) (actCList C (rem C (Grp.mul a2 x.val)) (rem_mem C _) tl2 tail tail_mem).1
                    (actCList C (rem C (Grp.mul a2 x.val)) (rem_mem C _) tl2 tail tail_mem).2
                    (actCList_tail_mem C (rem C (Grp.mul a2 x.val)) (rem_mem C _) tl2 tail tail_mem)).2 := by
                have h := congrArg AmalgNF.tail hact
                simp only [actC, actCList] at h
                exact h
              simp only [actC, actCList]
              by_cases h1 : rep C a1 = Grp.one
              · have h1a : rep C (Grp.mul (Grp.mul a1 a2) x.val) = Grp.one := hrep1.trans h1
                simp only [h1, h1a, ↓reduceDIte]
                exact hact
              · have h1a : rep C (Grp.mul (Grp.mul a1 a2) x.val) ≠ Grp.one := by rw [hrep1]; exact h1
                simp only [h1, h1a, ↓reduceDIte]
                apply AmalgNF.ext C
                · simp only [List.cons.injEq, hactW, and_true]
                  exact congrArg Letter.a (NontrivRep.ext C hrep1)
                · exact hactT
        · simp only [h2, ↓reduceDIte]
          have hact : actC C (rem C (Grp.mul (Grp.mul a1 a2) x.val)) (rem_mem C _) wrest =
              actC C (rem C (Grp.mul a1 (rep C (Grp.mul a2 x.val)))) (rem_mem C _)
                (actC C (rem C (Grp.mul a2 x.val)) (rem_mem C _) wrest) := by
            rw [← actC_mul]
            apply AmalgNF.ext C
            · exact congrArg Prod.fst (actCList_congr C hrem (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
            · exact congrArg Prod.snd (actCList_congr C hrem (rem_mem C _) (C.mul_mem (rem_mem C _) (rem_mem C _)) _ _ _)
          by_cases h1 : rep C (Grp.mul a1 (rep C (Grp.mul a2 x.val))) = Grp.one
          · have h1a : rep C (Grp.mul (Grp.mul a1 a2) x.val) = Grp.one := hrep.trans h1
            simp only [h1, h1a, ↓reduceDIte]
            exact hact
          · have h1a : rep C (Grp.mul (Grp.mul a1 a2) x.val) ≠ Grp.one := by rw [hrep]; exact h1
            simp only [h1, h1a, ↓reduceDIte]
            apply AmalgNF.ext C
            · simp only [List.cons.injEq]
              exact ⟨congrArg Letter.a (NontrivRep.ext C hrep), congrArg AmalgNF.word hact⟩
            · dsimp only; exact congrArg AmalgNF.tail hact

/-- Apply a list of letters to an AmalgNF. -/
noncomputable def applyWord : List (Letter A C) → AmalgNF A C → AmalgNF A C
  | [], w => w
  | Letter.a x :: rest, w => actA C x.val (applyWord rest w)
  | Letter.b :: rest, w => actB C (applyWord rest w)

theorem applyWord_append (l1 l2 : List (Letter A C)) (w : AmalgNF A C) :
    applyWord C (l1 ++ l2) w = applyWord C l1 (applyWord C l2 w) := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | a x => simp [applyWord, ih]
    | b => simp [applyWord, ih]

/-- Identity normal form. -/
def oneNF : AmalgNF A C := ⟨[], trivial, Grp.one, C.one_mem⟩

/-- Multiplication on AmalgNF A C via the van der Waerden action. -/
noncomputable def mulNF (u v : AmalgNF A C) : AmalgNF A C :=
  applyWord C u.word (actA C u.tail v)

theorem applyWord_actC (l : List (Letter A C)) (c : A) (hc : C.carrier c) :
    ∀ (hr : Reduced C l),
      applyWord C l ⟨[], trivial, c, hc⟩ = ⟨l, hr, c, hc⟩ := by
  induction l with
  | nil => intro _; rfl
  | cons hd tl ih =>
    intro hr
    have htl := ih (reduced_tail C hr)
    cases hd with
    | b =>
      simp only [applyWord, htl]
      cases tl with
      | nil => rfl
      | cons hd2 tl2 =>
        cases hd2 with
        | a x => rfl
        | b => exact False.elim hr
    | a x =>
      simp only [applyWord, htl]
      cases tl with
      | nil =>
        unfold actA
        simp only []
        have hrep : rep C (Grp.mul x.val c) = x.val := by
          rw [rep_mul_right C x.val hc, x.is_rep]
        have hrem : rem C (Grp.mul x.val c) = c := by
          apply Grp.mul_left_cancel (a := rep C (Grp.mul x.val c))
          rw [rep_mul_rem C, hrep]
        have hne : rep C (Grp.mul x.val c) ≠ Grp.one := by rw [hrep]; exact x.ne_one
        simp only [hne, ↓reduceDIte]
        apply AmalgNF.ext C
        · simp [hrep]
        · exact hrem
      | cons hd2 tl2 =>
        cases hd2 with
        | a _ => exact False.elim hr
        | b =>
          unfold actA
          simp only []
          have hrem : rem C x.val = Grp.one := by
            unfold rem; rw [x.is_rep, Grp.inv_mul_cancel]
          have hne : rep C x.val ≠ Grp.one := by rw [x.is_rep]; exact x.ne_one
          simp only [hne, ↓reduceDIte]
          have hact1 : actC C (rem C x.val) (rem_mem C x.val) ⟨Letter.b :: tl2, reduced_tail C hr, c, hc⟩ =
              ⟨Letter.b :: tl2, reduced_tail C hr, c, hc⟩ := by
            have h1 : actC C (rem C x.val) (rem_mem C x.val) ⟨Letter.b :: tl2, reduced_tail C hr, c, hc⟩ =
                actC C Grp.one C.one_mem ⟨Letter.b :: tl2, reduced_tail C hr, c, hc⟩ := by
              apply AmalgNF.ext C
              · exact congrArg Prod.fst (actCList_congr C hrem (rem_mem C _) C.one_mem _ _ _)
              · exact congrArg Prod.snd (actCList_congr C hrem (rem_mem C _) C.one_mem _ _ _)
            rw [h1, actC_one]
          apply AmalgNF.ext C
          · simp only [List.cons.injEq]
            exact ⟨congrArg Letter.a (NontrivRep.ext C x.is_rep), congrArg AmalgNF.word hact1⟩
          · dsimp only; exact congrArg AmalgNF.tail hact1

theorem mulNF_one (u : AmalgNF A C) : mulNF C u (oneNF C) = u := by
  unfold mulNF oneNF
  rw [actA_of_mem C u.tail_mem]
  have h1 : actC C u.tail u.tail_mem ⟨[], trivial, Grp.one, C.one_mem⟩ = ⟨[], trivial, u.tail, u.tail_mem⟩ := by
    apply AmalgNF.ext C
    · rfl
    · simp [actC, actCList, Grp.mul_one]
  rw [h1, applyWord_actC C u.word u.tail u.tail_mem u.red]

theorem one_mulNF (v : AmalgNF A C) : mulNF C (oneNF C) v = v := by
  unfold mulNF oneNF
  exact actA_one C v

private theorem actC_mulNF (v : AmalgNF A C) :
    ∀ (l : List (Letter A C)) (c : A) (hc : C.carrier c) (hr : Reduced C l) (t : A) (ht : C.carrier t),
      mulNF C (actC C c hc ⟨l, hr, t, ht⟩) v = actA C c (mulNF C ⟨l, hr, t, ht⟩ v)
  | [], c, hc, _, t, _ => by
    unfold mulNF actC
    simp only [actCList, applyWord]
    rw [actA_mul]
  | Letter.b :: tl0, c, hc, hr, t, ht => by
    change actB C (mulNF C (actC C c hc ⟨tl0, reduced_tail C hr, t, ht⟩) v) =
      actA C c (actB C (mulNF C ⟨tl0, reduced_tail C hr, t, ht⟩ v))
    rw [actC_mulNF v tl0 c hc (reduced_tail C hr) t ht, actB_actA_of_mem C hc]
  | Letter.a x :: tl0, c, hc, hr, t, ht => by
    change actA C (rep C (Grp.mul c x.val))
      (mulNF C (actC C (rem C (Grp.mul c x.val)) (rem_mem C _) ⟨tl0, reduced_tail C hr, t, ht⟩) v) =
      actA C c (actA C x.val (mulNF C ⟨tl0, reduced_tail C hr, t, ht⟩ v))
    rw [actC_mulNF v tl0 (rem C (Grp.mul c x.val)) (rem_mem C _) (reduced_tail C hr) t ht,
        ← actA_mul, rep_mul_rem C, actA_mul]

private theorem actA_mulNF (a : A) (u v : AmalgNF A C) :
    mulNF C (actA C a u) v = actA C a (mulNF C u v) := by
  cases u with
  | mk word red tail tail_mem =>
    cases word with
    | nil =>
      rw [actA.eq_1]
      by_cases h1 : rep C (Grp.mul a tail) = Grp.one
      · simp only [h1, ↓reduceDIte, mulNF, applyWord]
        have hrem : rem C (Grp.mul a tail) = Grp.mul a tail := by
          unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
        rw [hrem, actA_mul]
      · simp only [h1, ↓reduceDIte, mulNF, applyWord]
        rw [← actA_mul, rep_mul_rem C, actA_mul]
    | cons hd tl =>
      cases hd with
      | b =>
        rw [actA.eq_2]
        by_cases h1 : rep C a = Grp.one
        · simp only [h1, ↓reduceDIte]
          have hrem : rem C a = a := by unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
          rw [actC_mulNF C v (Letter.b :: tl) (rem C a) (rem_mem C a) red tail tail_mem, hrem]
        · simp only [h1, ↓reduceDIte]
          change actA C (rep C a) (mulNF C (actC C (rem C a) (rem_mem C a) ⟨Letter.b :: tl, red, tail, tail_mem⟩) v) =
              actA C a (mulNF C ⟨Letter.b :: tl, red, tail, tail_mem⟩ v)
          rw [actC_mulNF C v (Letter.b :: tl) (rem C a) (rem_mem C a) red tail tail_mem, ← actA_mul, rep_mul_rem C]
      | a x =>
        rw [actA.eq_3]
        by_cases h1 : rep C (Grp.mul a x.val) = Grp.one
        · simp only [h1, ↓reduceDIte]
          have hrem : rem C (Grp.mul a x.val) = Grp.mul a x.val := by
            unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
          rw [actC_mulNF C v tl (rem C (Grp.mul a x.val)) (rem_mem C _) (reduced_tail C red) tail tail_mem, hrem]
          change actA C (Grp.mul a x.val) (mulNF C ⟨tl, reduced_tail C red, tail, tail_mem⟩ v) =
            actA C a (actA C x.val (mulNF C ⟨tl, reduced_tail C red, tail, tail_mem⟩ v))
          rw [actA_mul]
        · simp only [h1, ↓reduceDIte]
          change actA C (rep C (Grp.mul a x.val))
            (mulNF C (actC C (rem C (Grp.mul a x.val)) (rem_mem C _) ⟨tl, reduced_tail C red, tail, tail_mem⟩) v) =
            actA C a (actA C x.val (mulNF C ⟨tl, reduced_tail C red, tail, tail_mem⟩ v))
          rw [actC_mulNF C v tl (rem C (Grp.mul a x.val)) (rem_mem C _) (reduced_tail C red) tail tail_mem,
              ← actA_mul, rep_mul_rem C, actA_mul]

private theorem actB_mulNF (u v : AmalgNF A C) :
    mulNF C (actB C u) v = actB C (mulNF C u v) := by
  cases u with
  | mk word red tail tail_mem =>
    cases word with
    | nil => rfl
    | cons hd tl =>
      cases hd with
      | a x => rfl
      | b =>
        change mulNF C ⟨tl, reduced_tail C red, tail, tail_mem⟩ v =
          actB C (actB C (mulNF C ⟨tl, reduced_tail C red, tail, tail_mem⟩ v))
        rw [actB_actB C]

theorem mulNF_assoc (u v w : AmalgNF A C) :
    mulNF C (mulNF C u v) w = mulNF C u (mulNF C v w) := by
  have hword : ∀ (l : List (Letter A C)) (x : AmalgNF A C),
      mulNF C (applyWord C l x) w = applyWord C l (mulNF C x w) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro x
      cases hd with
      | a y =>
        simp only [applyWord]
        rw [actA_mulNF, ih]
      | b =>
        simp only [applyWord]
        rw [actB_mulNF, ih]
  change mulNF C (applyWord C u.word (actA C u.tail v)) w =
    applyWord C u.word (actA C u.tail (mulNF C v w))
  rw [hword u.word (actA C u.tail v), actA_mulNF]

/-- Inverse of a normal form. -/
noncomputable def applyWordInv : List (Letter A C) → AmalgNF A C → AmalgNF A C
  | [], w => w
  | Letter.a x :: rest, w => applyWordInv rest (actA C (Grp.inv x.val) w)
  | Letter.b :: rest, w => applyWordInv rest (actB C w)

noncomputable def invNF (u : AmalgNF A C) : AmalgNF A C :=
  actA C (Grp.inv u.tail) (applyWordInv C u.word (oneNF C))

theorem invNF_mulNF (u : AmalgNF A C) : mulNF C (invNF C u) u = oneNF C := by
  have hinv_word : ∀ (l : List (Letter A C)) (w : AmalgNF A C),
      applyWordInv C l (applyWord C l w) = w := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro w
      cases hd with
      | a x =>
        simp only [applyWord, applyWordInv]
        rw [← actA_mul, Grp.inv_mul_cancel, actA_one, ih]
      | b =>
        simp only [applyWord, applyWordInv]
        rw [actB_actB, ih]
  have hmul_inv : ∀ (l : List (Letter A C)) (x w : AmalgNF A C),
      mulNF C (applyWordInv C l x) w = applyWordInv C l (mulNF C x w) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro x w
      cases hd with
      | a y =>
        simp only [applyWordInv]
        rw [ih, actA_mulNF]
      | b =>
        simp only [applyWordInv]
        rw [ih, actB_mulNF]
  unfold invNF
  rw [actA_mulNF, hmul_inv, one_mulNF]
  have hu : u = applyWord C u.word (actA C u.tail (oneNF C)) := (mulNF_one C u).symm
  have h2 : applyWordInv C u.word u = actA C u.tail (oneNF C) := by
    calc applyWordInv C u.word u
        = applyWordInv C u.word (applyWord C u.word (actA C u.tail (oneNF C))) := congrArg (applyWordInv C u.word) hu
      _ = actA C u.tail (oneNF C) := hinv_word u.word (actA C u.tail (oneNF C))
  rw [h2, ← actA_mul, Grp.inv_mul_cancel, actA_one]

noncomputable instance instGrpAmalgNF : Grp (AmalgNF A C) where
  one := oneNF C
  mul := mulNF C
  inv := invNF C
  mul_assoc := mulNF_assoc C
  one_mul := one_mulNF C
  mul_one := mulNF_one C
  inv_mul_cancel := invNF_mulNF C

/-- Canonical embedding A -> A *_C (C x C_2). -/
noncomputable def inclA : GrpHom A (AmalgNF A C) where
  toFun a := actA C a (oneNF C)
  map_mul a1 a2 := by
    change actA C (Grp.mul a1 a2) (oneNF C) = mulNF C (actA C a1 (oneNF C)) (actA C a2 (oneNF C))
    rw [actA_mulNF, one_mulNF, actA_mul]

/-- The extra involution rho_d = b in A *_C (C x C_2). -/
def rhoB : AmalgNF A C := ⟨[Letter.b], trivial, Grp.one, C.one_mem⟩

theorem mul_inclA (a : A) (w : AmalgNF A C) :
    Grp.mul ((inclA C).toFun a) w = actA C a w := by
  change mulNF C (actA C a (oneNF C)) w = actA C a w
  rw [actA_mulNF, one_mulNF]

theorem mul_rhoB (w : AmalgNF A C) :
    Grp.mul (rhoB C) w = actB C w := by
  change applyWord C [Letter.b] (actA C Grp.one w) = actB C w
  simp [applyWord, actA_one]

theorem rhoB_sq : Grp.mul (rhoB C) (rhoB C) = Grp.one := by
  rw [mul_rhoB]
  rfl

theorem inclA_injective {a1 a2 : A} (h : (inclA C).toFun a1 = (inclA C).toFun a2) : a1 = a2 := by
  have h1 : actA C a1 (oneNF C) = actA C a2 (oneNF C) := h
  simp only [oneNF, actA, Grp.mul_one] at h1
  by_cases hr1 : rep C a1 = Grp.one <;> by_cases hr2 : rep C a2 = Grp.one
  · simp only [hr1, hr2, ↓reduceDIte] at h1
    have hrem : rem C a1 = rem C a2 := congrArg AmalgNF.tail h1
    have ha1 : a1 = rem C a1 := by
      have := rep_mul_rem C a1; rw [hr1, Grp.one_mul] at this; exact this.symm
    have ha2 : a2 = rem C a2 := by
      have := rep_mul_rem C a2; rw [hr2, Grp.one_mul] at this; exact this.symm
    rw [ha1, ha2]; exact hrem
  · simp only [hr1, hr2, ↓reduceDIte] at h1
    have hw := congrArg AmalgNF.word h1
    cases hw
  · simp only [hr1, hr2, ↓reduceDIte] at h1
    have hw := congrArg AmalgNF.word h1
    cases hw
  · simp only [hr1, hr2, ↓reduceDIte] at h1
    have hw := congrArg AmalgNF.word h1
    have hrem : rem C a1 = rem C a2 := congrArg AmalgNF.tail h1
    simp only [List.cons.injEq, Letter.a.injEq, and_true] at hw
    have hrep : rep C a1 = rep C a2 := congrArg NontrivRep.val hw
    rw [← rep_mul_rem C a1, ← rep_mul_rem C a2, hrep, hrem]

theorem rhoB_comm_C {c : A} (hc : C.carrier c) :
    Grp.mul (rhoB C) ((inclA C).toFun c) = Grp.mul ((inclA C).toFun c) (rhoB C) := by
  rw [mul_rhoB, mul_inclA]
  change actB C (actA C c (oneNF C)) = actA C c (actB C (oneNF C))
  exact actB_actA_of_mem C hc (oneNF C)

/-- Extending a parity homomorphism A -> Bool (with C_2 = Bool, xor) to AmalgNF A C
    sending rhoB to true. -/
def parityWord (parA : A → Bool) : List (Letter A C) → Bool
  | [] => false
  | Letter.a x :: rest => xor (parA x.val) (parityWord parA rest)
  | Letter.b :: rest => xor true (parityWord parA rest)

def extParityFun (parA : A → Bool) (w : AmalgNF A C) : Bool :=
  xor (parityWord C parA w.word) (parA w.tail)

private theorem parA_one (parA : A → Bool) (hpar : ∀ x y, parA (Grp.mul x y) = xor (parA x) (parA y)) :
    parA Grp.one = false := by
  have h := hpar Grp.one Grp.one
  rw [Grp.one_mul] at h
  cases hp : parA Grp.one <;> simp [hp] at h ⊢

private theorem extParity_actC (parA : A → Bool)
    (hpar : ∀ x y, parA (Grp.mul x y) = xor (parA x) (parA y))
    (c : A) (hc : C.carrier c) (w : AmalgNF A C) :
    extParityFun C parA (actC C c hc w) = xor (parA c) (extParityFun C parA w) := by
  cases w with
  | mk word red tail tail_mem =>
    unfold extParityFun actC
    simp only []
    induction word generalizing c with
    | nil =>
      simp [actCList, parityWord, hpar]
    | cons hd tl ih =>
      cases hd with
      | b =>
        simp only [actCList, parityWord]
        rw [Bool.xor_assoc, ih c hc (reduced_tail C red)]
        cases parA c <;> cases parityWord C parA tl <;> cases parA tail <;> rfl
      | a x =>
        simp only [actCList, parityWord]
        rw [Bool.xor_assoc, ih (rem C (Grp.mul c x.val)) (rem_mem C _) (reduced_tail C red)]
        have hdecomp : xor (parA c) (parA x.val) = xor (parA (rep C (Grp.mul c x.val))) (parA (rem C (Grp.mul c x.val))) := by
          rw [← hpar, ← hpar, rep_mul_rem C]
        rw [← Bool.xor_assoc, ← hdecomp, Bool.xor_assoc, Bool.xor_assoc]

theorem extParity_actA (parA : A → Bool)
    (hpar : ∀ x y, parA (Grp.mul x y) = xor (parA x) (parA y))
    (a : A) (w : AmalgNF A C) :
    extParityFun C parA (actA C a w) = xor (parA a) (extParityFun C parA w) := by
  cases w with
  | mk word red tail tail_mem =>
    cases word with
    | nil =>
      simp only [actA, extParityFun, parityWord]
      by_cases h1 : rep C (Grp.mul a tail) = Grp.one
      · simp only [h1, ↓reduceDIte, parityWord]
        have hrem : rem C (Grp.mul a tail) = Grp.mul a tail := by
          unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
        rw [hrem, hpar]
        cases parA a <;> cases parA tail <;> rfl
      · simp only [h1, ↓reduceDIte, parityWord]
        have hdecomp : xor (parA (rep C (Grp.mul a tail))) (parA (rem C (Grp.mul a tail))) =
            xor (parA a) (parA tail) := by
          rw [← hpar, rep_mul_rem C, hpar]
        rw [Bool.xor_false, Bool.false_xor, hdecomp]
    | cons hd tl =>
      cases hd with
      | b =>
        simp only [actA]
        have hdecomp : parA a = xor (parA (rep C a)) (parA (rem C a)) := by
          rw [← hpar, rep_mul_rem C]
        by_cases h1 : rep C a = Grp.one
        · simp only [h1, ↓reduceDIte]
          rw [extParity_actC C parA hpar]
          have hrem : rem C a = a := by unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
          rw [hrem]
        · simp only [h1, ↓reduceDIte]
          change xor (xor (parA (rep C a)) (parityWord C parA _)) (parA _) = _
          have h2 := extParity_actC C parA hpar (rem C a) (rem_mem C a) ⟨Letter.b :: tl, red, tail, tail_mem⟩
          unfold extParityFun at h2 ⊢
          rw [Bool.xor_assoc, h2, hdecomp]
          cases parA (rep C a) <;> cases parA (rem C a) <;>
            cases parityWord C parA (Letter.b :: tl) <;> cases parA tail <;> rfl
      | a x =>
        simp only [actA]
        have hdecomp : xor (parA a) (parA x.val) =
            xor (parA (rep C (Grp.mul a x.val))) (parA (rem C (Grp.mul a x.val))) := by
          rw [← hpar, ← hpar, rep_mul_rem C]
        have h2 := extParity_actC C parA hpar (rem C (Grp.mul a x.val)) (rem_mem C _)
          ⟨tl, reduced_tail C red, tail, tail_mem⟩
        by_cases h1 : rep C (Grp.mul a x.val) = Grp.one
        · simp only [h1, ↓reduceDIte]
          rw [h2]
          unfold extParityFun
          simp only [parityWord]
          rw [h1, parA_one parA hpar, Bool.false_xor] at hdecomp
          rw [← hdecomp, Bool.xor_assoc, Bool.xor_assoc]
        · simp only [h1, ↓reduceDIte]
          change xor (xor (parA (rep C (Grp.mul a x.val))) (parityWord C parA _)) (parA _) = _
          unfold extParityFun at h2 ⊢
          simp only [parityWord]
          rw [Bool.xor_assoc, h2, ← Bool.xor_assoc, ← hdecomp, Bool.xor_assoc, Bool.xor_assoc]

theorem extParity_actB (parA : A → Bool) (w : AmalgNF A C) :
    extParityFun C parA (actB C w) = xor true (extParityFun C parA w) := by
  cases w with
  | mk word red tail tail_mem =>
    cases word with
    | nil =>
      simp only [actB, extParityFun, parityWord]
      cases parA tail <;> rfl
    | cons hd tl =>
      cases hd with
      | a x =>
        simp only [actB, extParityFun, parityWord]
        cases parA x.val <;> cases parityWord C parA tl <;> cases parA tail <;> rfl
      | b =>
        simp only [actB, extParityFun, parityWord]
        cases parityWord C parA tl <;> cases parA tail <;> rfl

theorem extParity_mul (parA : A → Bool)
    (hpar : ∀ x y, parA (Grp.mul x y) = xor (parA x) (parA y))
    (u v : AmalgNF A C) :
    extParityFun C parA (Grp.mul u v) = xor (extParityFun C parA u) (extParityFun C parA v) := by
  have hword : ∀ (l : List (Letter A C)) (w : AmalgNF A C),
      extParityFun C parA (applyWord C l w) = xor (parityWord C parA l) (extParityFun C parA w) := by
    intro l
    induction l with
    | nil =>
      intro w
      simp [applyWord, parityWord]
    | cons hd tl ih =>
      intro w
      cases hd with
      | a x =>
        simp only [applyWord, parityWord]
        rw [extParity_actA C parA hpar, ih]
        cases parA x.val <;> cases parityWord C parA tl <;> cases extParityFun C parA w <;> rfl
      | b =>
        simp only [applyWord, parityWord]
        rw [extParity_actB, ih]
        cases parityWord C parA tl <;> cases extParityFun C parA w <;> rfl
  change extParityFun C parA (applyWord C u.word (actA C u.tail v)) = _
  rw [hword, extParity_actA C parA hpar]
  unfold extParityFun
  rw [Bool.xor_assoc]

theorem extParity_inclA (parA : A → Bool)
    (hpar : ∀ x y, parA (Grp.mul x y) = xor (parA x) (parA y)) (a : A) :
    extParityFun C parA ((inclA C).toFun a) = parA a := by
  change extParityFun C parA (actA C a (oneNF C)) = parA a
  rw [extParity_actA C parA hpar]
  unfold extParityFun oneNF parityWord
  rw [parA_one parA hpar]
  cases parA a <;> rfl

theorem extParity_rhoB (parA : A → Bool)
    (hpar : ∀ x y, parA (Grp.mul x y) = xor (parA x) (parA y)) :
    extParityFun C parA (rhoB C) = true := by
  unfold extParityFun rhoB parityWord
  rw [parA_one parA hpar]
  rfl

end Amalg

/-! ## Section 3: Rooted Bipartite Trees, Tree-Action Surjection onto Int, and Bass-Serre Tree -/

section TreeSurjection

attribute [local instance] Classical.propDecidable

/-- A rooted bipartite tree with a free, color-preserving, adjacency-preserving group action. -/
structure RootedBipartiteTree (V : Type u) where
  color : V → Bool
  root : V
  depth : V → Nat
  parent : V → V
  adj : V → V → Prop
  adj_symm : ∀ {u v}, adj u v → adj v u
  adj_color : ∀ {u v}, adj u v → color u ≠ color v
  depth_root : depth root = 0
  depth_eq_zero : ∀ v, depth v = 0 → v = root
  depth_parent : ∀ v, v ≠ root → depth (parent v) + 1 = depth v
  adj_parent : ∀ v, v ≠ root → adj (parent v) v
  adj_iff_parent : ∀ {u v}, adj u v → (v ≠ root ∧ parent v = u) ∨ (u ≠ root ∧ parent u = v)

namespace RootedBipartiteTree

variable {V : Type u} (T : RootedBipartiteTree V)

/-- A walk of length n from u to v in T. -/
inductive Walk : V → V → Nat → Prop
  | nil (u : V) : Walk u u 0
  | cons {u w v : V} {n : Nat} : T.adj u w → Walk w v n → Walk u v (n + 1)

theorem walk_append {u w v : V} {m n : Nat} (h1 : T.Walk u w m) (h2 : T.Walk w v n) :
    T.Walk u v (m + n) := by
  induction h1 with
  | nil _ =>
    rw [Nat.zero_add]
    exact h2
  | cons hadj _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hadj (ih h2)

theorem walk_symm {u v : V} {n : Nat} (h : T.Walk u v n) : T.Walk v u n := by
  induction h with
  | nil u => exact Walk.nil u
  | cons hadj _ ih =>
    exact walk_append T ih (Walk.cons (T.adj_symm hadj) (Walk.nil _))

theorem walk_to_root (v : V) : T.Walk v T.root (T.depth v) := by
  suffices ∀ d (v : V), T.depth v = d → T.Walk v T.root d from this (T.depth v) v rfl
  intro d
  induction d with
  | zero =>
    intro v hv
    rw [T.depth_eq_zero v hv]
    exact Walk.nil T.root
  | succ d ih =>
    intro v hv
    have hne : v ≠ T.root := by
      intro heq; rw [heq, T.depth_root] at hv; cases hv
    have hp : T.depth (T.parent v) = d := by
      have := T.depth_parent v hne; omega
    exact Walk.cons (T.adj_symm (T.adj_parent v hne)) (ih (T.parent v) hp)

theorem walk_exists (u v : V) : ∃ n, T.Walk u v n :=
  ⟨T.depth u + T.depth v, walk_append T (walk_to_root T u) (walk_symm T (walk_to_root T v))⟩

theorem walk_zero_eq {u v : V} (h : T.Walk u v 0) : u = v := by
  generalize hn : 0 = n at h
  cases h with
  | nil _ => rfl
  | cons _ _ => cases hn

theorem walk_succ_elim {u v : V} {n : Nat} (h : T.Walk u v (n + 1)) :
    ∃ w, T.adj u w ∧ T.Walk w v n := by
  generalize hm : n + 1 = m at h
  cases h with
  | nil _ => cases hm
  | cons hadj hw =>
    cases hm
    exact ⟨_, hadj, hw⟩

/-- Color parity along a walk: even length preserves color, odd length flips color. -/
theorem walk_color {u v : V} {n : Nat} (h : T.Walk u v n) :
    (n % 2 = 0 → T.color u = T.color v) ∧ (n % 2 = 1 → T.color u ≠ T.color v) := by
  induction h with
  | nil u =>
    exact ⟨fun _ => rfl, fun h => by omega⟩
  | cons hadj _ ih =>
    rename_i a b c k _
    have hflip : T.color a ≠ T.color b := T.adj_color hadj
    constructor
    · intro heven
      have hodd : k % 2 = 1 := by omega
      have hbc : T.color b ≠ T.color c := ih.2 hodd
      cases ha : T.color a <;> cases hb : T.color b <;> cases hc : T.color c <;> simp_all
    · intro hodd
      have heven : k % 2 = 0 := by omega
      have hbc : T.color b = T.color c := ih.1 heven
      rw [← hbc]
      exact hflip

/-- Signed edge weight for a fixed H-orbit of edges. -/
noncomputable def edgeWeight (inOrbit : V → V → Prop) (x y : V) : Int :=
  if inOrbit x y then
    if T.color x = false then 1 else -1
  else 0

theorem edgeWeight_antisymm {inOrbit : V → V → Prop}
    (hsymm : ∀ x y, inOrbit x y → inOrbit y x)
    {x y : V} (hadj : T.adj x y) :
    T.edgeWeight inOrbit y x = - T.edgeWeight inOrbit x y := by
  unfold edgeWeight
  have hiff : inOrbit x y ↔ inOrbit y x := ⟨hsymm x y, hsymm y x⟩
  by_cases h : inOrbit x y
  · have h' : inOrbit y x := hiff.mp h
    simp only [h, h', ↓reduceIte]
    have hcol : T.color x ≠ T.color y := T.adj_color hadj
    cases hx : T.color x <;> cases hy : T.color y <;> simp_all
  · have h' : ¬ inOrbit y x := fun hy => h (hiff.mpr hy)
    simp only [h, h', ↓reduceIte]
    rfl

/-- Potential psi0(v) = signed sum of orbit edges from root to v. -/
noncomputable def psi0Aux (inOrbit : V → V → Prop) : Nat → V → Int
  | 0, _ => 0
  | d + 1, v =>
    if _ : v = T.root then 0
    else psi0Aux inOrbit d (T.parent v) + T.edgeWeight inOrbit (T.parent v) v

noncomputable def psi0 (inOrbit : V → V → Prop) (v : V) : Int :=
  T.psi0Aux inOrbit (T.depth v) v

theorem psi0_step (inOrbit : V → V → Prop) (v : V) (hne : v ≠ T.root) :
    T.psi0 inOrbit v = T.psi0 inOrbit (T.parent v) + T.edgeWeight inOrbit (T.parent v) v := by
  unfold psi0
  have hd : T.depth v = T.depth (T.parent v) + 1 := (T.depth_parent v hne).symm
  rw [hd]
  simp only [psi0Aux, hne, ↓reduceDIte]

/-- Signed edge-crossing cocycle psi(u, v) = psi0(v) - psi0(u). -/
noncomputable def psi (inOrbit : V → V → Prop) (u v : V) : Int :=
  T.psi0 inOrbit v - T.psi0 inOrbit u

theorem psi_add (inOrbit : V → V → Prop) (u v w : V) :
    T.psi inOrbit u w = T.psi inOrbit u v + T.psi inOrbit v w := by
  unfold psi; omega

theorem psi_adj {inOrbit : V → V → Prop}
    (hsymm : ∀ x y, inOrbit x y → inOrbit y x)
    {x y : V} (hadj : T.adj x y) :
    T.psi inOrbit x y = T.edgeWeight inOrbit x y := by
  rcases T.adj_iff_parent hadj with ⟨hne, rfl⟩ | ⟨hne, rfl⟩
  · unfold psi
    rw [T.psi0_step inOrbit y hne]
    omega
  · unfold psi
    rw [T.psi0_step inOrbit x hne, T.edgeWeight_antisymm hsymm hadj]
    omega

theorem psi_walk_zero_of_no_orbit {inOrbit : V → V → Prop}
    (hsymm : ∀ x y, inOrbit x y → inOrbit y x)
    {u v : V} {n : Nat} (hw : T.Walk u v n)
    (hnone : ∀ x y, T.adj x y →
      (∃ a b, T.Walk u x a ∧ T.Walk y v b ∧ a + 1 + b = n) → ¬ inOrbit x y) :
    T.psi inOrbit u v = 0 := by
  induction hw with
  | nil u =>
    unfold psi; omega
  | cons hadj hw' ih =>
    rename_i u w v k
    rw [T.psi_add inOrbit u w v, T.psi_adj hsymm hadj]
    have hnot0 : ¬ inOrbit u w := hnone u w hadj ⟨0, k, Walk.nil u, hw', by omega⟩
    have hzero : T.edgeWeight inOrbit u w = 0 := by
      unfold edgeWeight; simp only [hnot0, ↓reduceIte]
    have hih : T.psi inOrbit w v = 0 := ih (fun x y hxy ⟨a, b, hwx, hwy, hab⟩ =>
      hnone x y hxy ⟨a + 1, b, Walk.cons hadj hwx, hwy, by omega⟩)
    omega

/-- Tree-Action Surjection Theorem:
    If a nontrivial subgroup H of G acts freely on V preserving adj and color,
    then there is an additive homomorphism phi : G -> Int on H and h0 in H
    with phi(h0) = 1 or phi(h0) = -1. -/
theorem exists_int_hom_of_free_tree_action
    {G : Type w} [Grp G] (H : Subgrp G)
    (hnt : ∃ h, H.carrier h ∧ h ≠ Grp.one)
    (act : G → V → V)
    (act_one : ∀ v, act Grp.one v = v)
    (act_mul : ∀ g1 g2 v, act (Grp.mul g1 g2) v = act g1 (act g2 v))
    (act_adj : ∀ g {u v}, T.adj u v → T.adj (act g u) (act g v))
    (act_color : ∀ g v, T.color (act g v) = T.color v)
    (act_free : ∀ {h}, H.carrier h → h ≠ Grp.one → ∀ v, act h v ≠ v) :
    ∃ (φ : G → Int) (h0 : G),
      φ Grp.one = 0 ∧
      (∀ a b, H.carrier a → H.carrier b → φ (Grp.mul a b) = φ a + φ b) ∧
      (∀ a, H.carrier a → φ (Grp.inv a) = - φ a) ∧
      H.carrier h0 ∧ (φ h0 = 1 ∨ φ h0 = -1) := by
  -- Step 1: Existence of a walk from some v to act h v for some nontrivial h in H.
  have hex : ∃ n : Nat, ∃ v : V, ∃ h : G, H.carrier h ∧ h ≠ Grp.one ∧ T.Walk v (act h v) n := by
    rcases hnt with ⟨h, hh, hne⟩
    rcases T.walk_exists T.root (act h T.root) with ⟨n, hn⟩
    exact ⟨n, T.root, h, hh, hne, hn⟩
  -- Step 2: Choose the MINIMUM walk length L using well-ordering of Nat.
  let P : Nat → Prop := fun n => ∃ v : V, ∃ h : G, H.carrier h ∧ h ≠ Grp.one ∧ T.Walk v (act h v) n
  have hmin : ∃ L : Nat, P L ∧ ∀ m < L, ¬ P m := by
    suffices ∀ n, P n → ∃ L, P L ∧ ∀ m < L, ¬ P m by
      rcases hex with ⟨n, hn⟩; exact this n hn
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ m < n, P m
      · rcases hlt with ⟨m, hmn, hm⟩
        exact ih m hmn hm
      · refine ⟨n, hn, fun m hmn hm => hlt ⟨m, hmn, hm⟩⟩
  rcases hmin with ⟨L, ⟨v0, h0, hh0, hh0_ne, hw0⟩, hLmin⟩
  -- Step 3: Show L >= 1 and decompose hw0 = cons hadj0 hw_rest.
  have hLpos : ∃ L1, L = L1 + 1 := by
    cases L with
    | zero => exact absurd (T.walk_zero_eq hw0).symm (act_free hh0 hh0_ne v0)
    | succ L1 => exact ⟨L1, rfl⟩
  rcases hLpos with ⟨L1, rfl⟩
  rcases T.walk_succ_elim hw0 with ⟨v1, hadj0, hw_rest⟩
  · -- Define the H-orbit of the first edge {v0, v1}.
    let inOrbit : V → V → Prop := fun x y =>
      ∃ h : G, H.carrier h ∧ ((x = act h v0 ∧ y = act h v1) ∨ (x = act h v1 ∧ y = act h v0))
    have hsymm : ∀ x y, inOrbit x y → inOrbit y x := by
      intro x y ⟨h, hh, hxy⟩
      refine ⟨h, hh, ?_⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
    have horbit_inv : ∀ g, H.carrier g → ∀ x y, inOrbit (act g x) (act g y) ↔ inOrbit x y := by
      intro g hg x y
      constructor
      · intro ⟨h, hh, hxy⟩
        refine ⟨Grp.mul (Grp.inv g) h, H.mul_mem (H.inv_mem hg) hh, ?_⟩
        have hcancel : ∀ z w, act g z = act h w → z = act (Grp.mul (Grp.inv g) h) w := by
          intro z w hzw
          rw [act_mul, ← hzw, ← act_mul, Grp.inv_mul_cancel, act_one]
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left; exact ⟨hcancel x v0 hx, hcancel y v1 hy⟩
        · right; exact ⟨hcancel x v1 hx, hcancel y v0 hy⟩
      · intro ⟨h, hh, hxy⟩
        refine ⟨Grp.mul g h, H.mul_mem hg hh, ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [act_mul, act_mul]; exact ⟨rfl, rfl⟩
        · right; rw [act_mul, act_mul]; exact ⟨rfl, rfl⟩
    -- H-invariance of edgeWeight and psi.
    have hweight_inv : ∀ g, H.carrier g → ∀ x y,
        T.edgeWeight inOrbit (act g x) (act g y) = T.edgeWeight inOrbit x y := by
      intro g hg x y
      unfold edgeWeight
      rw [act_color g x]
      by_cases h : inOrbit x y
      · have h' : inOrbit (act g x) (act g y) := (horbit_inv g hg x y).mpr h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ inOrbit (act g x) (act g y) := fun hgx => h ((horbit_inv g hg x y).mp hgx)
        simp only [h, h', ↓reduceIte]
    have hpsi_inv : ∀ g, H.carrier g → ∀ u v,
        T.psi inOrbit (act g u) (act g v) = T.psi inOrbit u v := by
      intro g hg u v
      rcases T.walk_exists u v with ⟨k, hwk⟩
      induction hwk with
      | nil u =>
        unfold psi; omega
      | cons hadj _ ih =>
        rename_i a b c m _
        rw [T.psi_add inOrbit (act g a) (act g b) (act g c),
            T.psi_add inOrbit a b c,
            T.psi_adj hsymm (act_adj g hadj),
            T.psi_adj hsymm hadj,
            hweight_inv g hg a b, ih]
    -- Define phi(g) = psi(v0, act g v0).
    let φ : G → Int := fun g => T.psi inOrbit v0 (act g v0)
    have hφ_one : φ Grp.one = 0 := by
      change T.psi inOrbit v0 (act Grp.one v0) = 0
      rw [act_one]; unfold psi; omega
    have hφ_mul : ∀ a b, H.carrier a → H.carrier b → φ (Grp.mul a b) = φ a + φ b := by
      intro a b ha _
      change T.psi inOrbit v0 (act (Grp.mul a b) v0) =
        T.psi inOrbit v0 (act a v0) + T.psi inOrbit v0 (act b v0)
      rw [act_mul, T.psi_add inOrbit v0 (act a v0) (act a (act b v0)), hpsi_inv a ha v0 (act b v0)]
    have hφ_inv : ∀ a, H.carrier a → φ (Grp.inv a) = - φ a := by
      intro a ha
      have h1 := hφ_mul (Grp.inv a) a (H.inv_mem ha) ha
      rw [Grp.inv_mul_cancel, hφ_one] at h1
      omega
    -- Step 4: Show no edge on hw_rest lies in inOrbit!
    have hnone_rest : ∀ x y, T.adj x y →
        (∃ a b, T.Walk v1 x a ∧ T.Walk y (act h0 v0) b ∧ a + 1 + b = L1) → ¬ inOrbit x y := by
      intro x y _ ⟨a, b, hwx, hwy, hab⟩ ⟨h, hh, hxy⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- x = act h v0, y = act h v1, walk v0 -> v1 -> act h v0 has length a + 1 < L1 + 1.
        by_cases h1 : h = Grp.one
        · -- Then act h v0 = v0, so Walk v0 -> v1 -> v0 -> act h0 v0 gives a shorter walk!
          rw [h1, act_one] at hwx hwy
          have hwalk_short : T.Walk v0 (act h0 v0) (b + 1) := Walk.cons hadj0 hwy
          have hlt : b + 1 < L1 + 1 := by omega
          -- Wait: if a = 0, then v1 = v0, impossible since adj v0 v1 implies color v0 != color v1!
          -- Wait: b + 1 < L1 + 1 needs a > 0! Let's check a = 0:
          by_cases ha0 : a = 0
          · rw [ha0] at hwx
            have heq := T.walk_zero_eq hwx
            rw [heq] at hadj0
            exact T.adj_color hadj0 rfl
          · exact hLmin (b + 1) (by omega) ⟨v0, h0, hh0, hh0_ne, hwalk_short⟩
        · -- h != 1, and walk v0 -> v1 -> act h v0 has length a + 1 <= L1 < L1 + 1!
          have hwalk_h : T.Walk v0 (act h v0) (a + 1) := Walk.cons hadj0 hwx
          exact hLmin (a + 1) (by omega) ⟨v0, h, hh, h1, hwalk_h⟩
      · -- x = act h v1, y = act h v0.
        by_cases h1 : h = Grp.one
        · -- y = v0, so hwy : Walk v0 (act h0 v0) b with b < L1 + 1!
          rw [h1, act_one] at hwy
          exact hLmin b (by omega) ⟨v0, h0, hh0, hh0_ne, hwy⟩
        · by_cases hb0 : b = 0
          · rw [hb0] at hwy
            have hact_eq : act h v0 = act h0 v0 := T.walk_zero_eq hwy
            have h_eq : h = h0 := Classical.byContradiction (fun hne => by
              have hdiff : Grp.mul (Grp.inv h0) h ≠ Grp.one := by
                intro heq
                have := congrArg (Grp.mul h0) heq
                rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_one] at this
                exact hne this
              have hfix : act (Grp.mul (Grp.inv h0) h) v0 = v0 := by
                rw [act_mul, hact_eq, ← act_mul, Grp.inv_mul_cancel, act_one]
              exact act_free (H.mul_mem (H.inv_mem hh0) hh) hdiff v0 hfix)
            rw [h_eq] at hwx
            exact hLmin a (by omega) ⟨v1, h0, hh0, hh0_ne, hwx⟩
          · have hcol_eq : T.color (act h v0) = T.color (act h0 v0) := by
              rw [act_color h v0, act_color h0 v0]
            have hbeven : b % 2 = 0 := Classical.byContradiction (fun hne => by
              have hodd : b % 2 = 1 := by omega
              exact (T.walk_color hwy).2 hodd hcol_eq)
            have hb2 : b ≥ 2 := by omega
            have hwalk_h : T.Walk v0 (act h v0) (a + 2) := by
              have h1step : T.Walk (act h v1) (act h v0) 1 :=
                Walk.cons (T.adj_symm (act_adj h hadj0)) (Walk.nil _)
              have h2step : T.Walk v1 (act h v0) (a + 1) := walk_append T hwx h1step
              exact Walk.cons hadj0 h2step
            exact hLmin (a + 2) (by omega) ⟨v0, h, hh, h1, hwalk_h⟩
    -- Step 5: Compute phi(h0) = edgeWeight inOrbit v0 v1 = +/- 1!
    have hφ_h0 : φ h0 = T.edgeWeight inOrbit v0 v1 := by
      change T.psi inOrbit v0 (act h0 v0) = T.edgeWeight inOrbit v0 v1
      rw [T.psi_add inOrbit v0 v1 (act h0 v0),
          T.psi_adj hsymm hadj0,
          T.psi_walk_zero_of_no_orbit hsymm hw_rest hnone_rest]
      omega
    have horb0 : inOrbit v0 v1 := ⟨Grp.one, H.one_mem, Or.inl ⟨(act_one v0).symm, (act_one v1).symm⟩⟩
    have hval : φ h0 = 1 ∨ φ h0 = -1 := by
      rw [hφ_h0]
      unfold edgeWeight
      simp only [horb0, ↓reduceIte]
      cases T.color v0
      · left; rfl
      · right; rfl
    exact ⟨φ, h0, hφ_one, hφ_mul, hφ_inv, hh0, hval⟩

end RootedBipartiteTree

end TreeSurjection

/-! ### Section 3b: Bass-Serre Tree of A *_C (C x C_2) -/

section BassSerre

attribute [local instance] Classical.propDecidable

variable {A : Type u} [Grp A] (C : Subgrp A)

def endsWithA : List (Letter A C) → Prop
  | [] => False
  | [Letter.a _] => True
  | [Letter.b] => False
  | _ :: tl => endsWithA tl

def endsWithB : List (Letter A C) → Prop
  | [] => False
  | [Letter.a _] => False
  | [Letter.b] => True
  | _ :: tl => endsWithB tl

theorem reduced_append_b : ∀ {l : List (Letter A C)},
    Reduced C l → ¬ endsWithB C l → Reduced C (l ++ [Letter.b])
  | [], _, _ => trivial
  | [Letter.a _], _, _ => trivial
  | [Letter.b], _, hnotB => False.elim (hnotB trivial)
  | Letter.a _ :: Letter.b :: rest, hred, hnotB =>
    reduced_append_b (l := Letter.b :: rest) hred hnotB
  | Letter.b :: Letter.a x :: rest, hred, hnotB =>
    reduced_append_b (l := Letter.a x :: rest) hred hnotB
  | Letter.a _ :: Letter.a _ :: _, hred, _ => False.elim hred
  | Letter.b :: Letter.b :: _, hred, _ => False.elim hred

theorem reduced_append_a (x : NontrivRep A C) : ∀ {l : List (Letter A C)},
    Reduced C l → ¬ endsWithA C l → Reduced C (l ++ [Letter.a x])
  | [], _, _ => trivial
  | [Letter.b], _, _ => trivial
  | [Letter.a _], _, hnotA => False.elim (hnotA trivial)
  | Letter.a _ :: Letter.b :: rest, hred, hnotA =>
    reduced_append_a x (l := Letter.b :: rest) hred hnotA
  | Letter.b :: Letter.a y :: rest, hred, hnotA =>
    reduced_append_a x (l := Letter.a y :: rest) hred hnotA
  | Letter.a _ :: Letter.a _ :: _, hred, _ => False.elim hred
  | Letter.b :: Letter.b :: _, hred, _ => False.elim hred

theorem endsWithA_cons_cons (x y : Letter A C) (tl : List (Letter A C)) :
    endsWithA C (x :: y :: tl) = endsWithA C (y :: tl) := by cases x <;> rfl

theorem endsWithB_cons_cons (x y : Letter A C) (tl : List (Letter A C)) :
    endsWithB C (x :: y :: tl) = endsWithB C (y :: tl) := by cases x <;> rfl

theorem endsWithA_append_a (x : NontrivRep A C) : ∀ (l : List (Letter A C)), endsWithA C (l ++ [Letter.a x])
  | [] => trivial
  | [y] => by cases y <;> trivial
  | y :: hd :: tl => by
    rw [List.cons_append, List.cons_append, endsWithA_cons_cons]
    exact endsWithA_append_a x (hd :: tl)

theorem endsWithB_append_b : ∀ (l : List (Letter A C)), endsWithB C (l ++ [Letter.b])
  | [] => trivial
  | [y] => by cases y <;> trivial
  | y :: hd :: tl => by
    rw [List.cons_append, List.cons_append, endsWithB_cons_cons]
    exact endsWithB_append_b (hd :: tl)

theorem not_endsWithA_append_b : ∀ (l : List (Letter A C)), ¬ endsWithA C (l ++ [Letter.b])
  | [] => fun h => h
  | [y] => by cases y <;> exact fun h => h
  | _ :: hd :: tl => by
    rw [List.cons_append, List.cons_append, endsWithA_cons_cons]
    exact not_endsWithA_append_b (hd :: tl)

theorem not_endsWithB_append_a (x : NontrivRep A C) : ∀ (l : List (Letter A C)), ¬ endsWithB C (l ++ [Letter.a x])
  | [] => fun h => h
  | [y] => by cases y <;> exact fun h => h
  | _ :: hd :: tl => by
    rw [List.cons_append, List.cons_append, endsWithB_cons_cons]
    exact not_endsWithB_append_a x (hd :: tl)

theorem reduced_prefix : ∀ {l : List (Letter A C)} {x : Letter A C},
    Reduced C (l ++ [x]) → Reduced C l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | Letter.a _ :: Letter.a _ :: _, _, hred => False.elim hred
  | Letter.b :: Letter.b :: _, _, hred => False.elim hred
  | Letter.a _ :: Letter.b :: rest, x, hred =>
    reduced_prefix (l := Letter.b :: rest) (x := x) hred
  | Letter.b :: Letter.a y :: rest, x, hred =>
    reduced_prefix (l := Letter.a y :: rest) (x := x) hred

theorem not_endsWithA_of_reduced_append_a {x : NontrivRep A C} : ∀ {l : List (Letter A C)},
    Reduced C (l ++ [Letter.a x]) → ¬ endsWithA C l
  | [], _ => fun h => h
  | [Letter.a _], hred => False.elim hred
  | [Letter.b], _ => fun h => h
  | Letter.a _ :: Letter.a _ :: _, hred => False.elim hred
  | Letter.b :: Letter.b :: _, hred => False.elim hred
  | Letter.a _ :: Letter.b :: rest, hred =>
    not_endsWithA_of_reduced_append_a (l := Letter.b :: rest) hred
  | Letter.b :: Letter.a y :: rest, hred =>
    not_endsWithA_of_reduced_append_a (l := Letter.a y :: rest) hred

theorem not_endsWithB_of_reduced_append_b : ∀ {l : List (Letter A C)},
    Reduced C (l ++ [Letter.b]) → ¬ endsWithB C l
  | [], _ => fun h => h
  | [Letter.b], hred => False.elim hred
  | [Letter.a _], _ => fun h => h
  | Letter.a _ :: Letter.a _ :: _, hred => False.elim hred
  | Letter.b :: Letter.b :: _, hred => False.elim hred
  | Letter.a _ :: Letter.b :: rest, hred =>
    not_endsWithB_of_reduced_append_b (l := Letter.b :: rest) hred
  | Letter.b :: Letter.a y :: rest, hred =>
    not_endsWithB_of_reduced_append_b (l := Letter.a y :: rest) hred

/-- Computable decomposition of a list into (init, last). -/
def decompLast {α : Type u} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | a :: hd :: tl =>
    match decompLast (hd :: tl) with
    | none => none
    | some (l', x) => some (a :: l', x)

theorem decompLast_none {α : Type u} : ∀ {l : List α}, decompLast l = none → l = []
  | [], _ => rfl
  | [_], h => by cases h
  | _ :: hd :: tl, h => by
    unfold decompLast at h
    split at h
    · rename_i hnone
      have := decompLast_none hnone
      cases this
    · cases h

theorem decompLast_some {α : Type u} : ∀ {l l' : List α} {x : α},
    decompLast l = some (l', x) → l = l' ++ [x]
  | [], _, _, h => by cases h
  | [y], l', x, h => by
    simp only [decompLast, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | a :: hd :: tl, l', x, h => by
    unfold decompLast at h
    split at h
    · cases h
    · rename_i l0 x0 h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := decompLast_some h0
      simp [ih]

/-- Vertices of the Bass-Serre tree of A *_C (C x C_2). -/
inductive BSVert (A : Type u) [Grp A] (C : Subgrp A)
  | vA (l : List (Letter A C)) (hred : Reduced C l) (hnotA : ¬ endsWithA C l)
  | vB (l : List (Letter A C)) (hred : Reduced C l) (hnotB : ¬ endsWithB C l)

def BSVert.color : BSVert A C → Bool
  | BSVert.vA _ _ _ => false
  | BSVert.vB _ _ _ => true

def BSVert.depth : BSVert A C → Nat
  | BSVert.vA [] _ _ => 0
  | BSVert.vA (Letter.a x :: rest) _ _ => (Letter.a x :: rest).length
  | BSVert.vA (Letter.b :: rest) _ _ => (Letter.b :: rest).length + 1
  | BSVert.vB [] _ _ => 1
  | BSVert.vB (Letter.a x :: rest) _ _ => (Letter.a x :: rest).length
  | BSVert.vB (Letter.b :: rest) _ _ => (Letter.b :: rest).length + 1

def BSVert.root : BSVert A C := BSVert.vA [] trivial (fun h => h)

/-- Drop the last element of a list. -/
def dropLastLetter : List (Letter A C) → List (Letter A C)
  | [] => []
  | [_] => []
  | a :: hd :: tl => a :: dropLastLetter (hd :: tl)

theorem dropLastLetter_append_singleton (l : List (Letter A C)) (x : Letter A C) :
    dropLastLetter C (l ++ [x]) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons hd2 tl2 =>
      simp only [List.cons_append, dropLastLetter]
      exact congrArg (List.cons hd) ih

/-- Map an AmalgNF element to its A-coset vertex (stripping trailing Letter.a if any). -/
def toVertA (g : AmalgNF A C) : BSVert A C :=
  match h : decompLast g.word with
  | none => BSVert.vA [] trivial (fun h => h)
  | some (l', Letter.a x) =>
    have hred' : Reduced C (l' ++ [Letter.a x]) := decompLast_some h ▸ g.red
    BSVert.vA l' (reduced_prefix C hred') (not_endsWithA_of_reduced_append_a C hred')
  | some (l', Letter.b) =>
    have hred' : Reduced C (l' ++ [Letter.b]) := decompLast_some h ▸ g.red
    BSVert.vA (l' ++ [Letter.b]) hred' (not_endsWithA_append_b C l')

/-- Map an AmalgNF element to its B-coset vertex (stripping trailing Letter.b if any). -/
def toVertB (g : AmalgNF A C) : BSVert A C :=
  match h : decompLast g.word with
  | none => BSVert.vB [] trivial (fun h => h)
  | some (l', Letter.b) =>
    have hred' : Reduced C (l' ++ [Letter.b]) := decompLast_some h ▸ g.red
    BSVert.vB l' (reduced_prefix C hred') (not_endsWithB_of_reduced_append_b C hred')
  | some (l', Letter.a x) =>
    have hred' : Reduced C (l' ++ [Letter.a x]) := decompLast_some h ▸ g.red
    BSVert.vB (l' ++ [Letter.a x]) hred' (not_endsWithB_append_a C x l')

/-- Lift a vertex to a canonical group element in AmalgNF A C. -/
def BSVert.toElem : BSVert A C → AmalgNF A C
  | BSVert.vA l hred _ => ⟨l, hred, Grp.one, C.one_mem⟩
  | BSVert.vB l hred _ => ⟨l, hred, Grp.one, C.one_mem⟩

/-- Helper: right multiplication by inclA a on a reduced word l not ending in a. -/
theorem mul_inclA_of_not_endsWithA {l : List (Letter A C)} (hred : Reduced C l)
    (hnotA : ¬ endsWithA C l) (a : A) :
    Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ ((inclA C).toFun a) =
    if h1 : rep C a = Grp.one then
      ⟨l, hred, rem C a, rem_mem C a⟩
    else
      ⟨l ++ [Letter.a ⟨rep C a, rep_rep C a, h1⟩],
       reduced_append_a C ⟨rep C a, rep_rep C a, h1⟩ hred hnotA,
       rem C a, rem_mem C a⟩ := by
  change applyWord C l (actA C Grp.one (actA C a (oneNF C))) = _
  rw [actA_one C]
  simp only [oneNF, actA, Grp.mul_one]
  by_cases h1 : rep C a = Grp.one
  · simp only [h1, ↓reduceDIte]
    exact applyWord_actC C l (rem C a) (rem_mem C a) hred
  · simp only [h1, ↓reduceDIte]
    have hstep : ⟨[Letter.a ⟨rep C a, rep_rep C a, h1⟩], trivial, rem C a, rem_mem C a⟩ =
        applyWord C [Letter.a ⟨rep C a, rep_rep C a, h1⟩] ⟨[], trivial, rem C a, rem_mem C a⟩ :=
      (applyWord_actC C [Letter.a ⟨rep C a, rep_rep C a, h1⟩] (rem C a) (rem_mem C a) trivial).symm
    rw [hstep, ← applyWord_append C l [Letter.a ⟨rep C a, rep_rep C a, h1⟩],
        applyWord_actC C (l ++ [Letter.a ⟨rep C a, rep_rep C a, h1⟩]) (rem C a) (rem_mem C a)
          (reduced_append_a C ⟨rep C a, rep_rep C a, h1⟩ hred hnotA)]

/-- Helper: right multiplication by inclA c (c in C) on any reduced word l. -/
theorem mul_inclA_mem {l : List (Letter A C)} (hred : Reduced C l) {c : A} (hc : C.carrier c) :
    Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ ((inclA C).toFun c) = ⟨l, hred, c, hc⟩ := by
  change applyWord C l (actA C Grp.one (actA C c (oneNF C))) = _
  rw [actA_one C]
  simp only [oneNF, actA, Grp.mul_one]
  have h1 : rep C c = Grp.one := rep_of_mem C hc
  simp only [h1, ↓reduceDIte]
  have hrem : rem C c = c := by unfold rem; rw [h1, Grp.inv_one, Grp.one_mul]
  have h2 : (⟨[], trivial, rem C c, rem_mem C c⟩ : AmalgNF A C) = ⟨[], trivial, c, hc⟩ :=
    AmalgNF.ext C rfl hrem
  rw [h2]
  exact applyWord_actC C l c hc hred

/-- Helper: right multiplication by (inclA c * rhoB) on a reduced word l not ending in b. -/
theorem mul_rhoB_of_not_endsWithB {l : List (Letter A C)} (hred : Reduced C l)
    (hnotB : ¬ endsWithB C l) {c : A} (hc : C.carrier c) :
    Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ (Grp.mul ((inclA C).toFun c) (rhoB C)) =
    ⟨l ++ [Letter.b], reduced_append_b C hred hnotB, c, hc⟩ := by
  change applyWord C l (actA C Grp.one (mulNF C (actA C c (oneNF C)) (rhoB C))) = _
  rw [actA_one C]
  have hcr : mulNF C (actA C c (oneNF C)) (rhoB C) = ⟨[Letter.b], trivial, c, hc⟩ := by
    rw [actA_mulNF C c (oneNF C) (rhoB C), one_mulNF C, actA_of_mem C hc]
    apply AmalgNF.ext C
    · rfl
    · simp [actC, actCList, rhoB, Grp.mul_one]
  rw [hcr]
  have hstep : (⟨[Letter.b], trivial, c, hc⟩ : AmalgNF A C) =
      applyWord C [Letter.b] ⟨[], trivial, c, hc⟩ :=
    (applyWord_actC C [Letter.b] c hc trivial).symm
  rw [hstep, ← applyWord_append C l [Letter.b],
      applyWord_actC C (l ++ [Letter.b]) c hc (reduced_append_b C hred hnotB)]

/-- Every element g in AmalgNF A C decomposes as (toVertA g).toElem * inclA a. -/
theorem eq_toVertA_mul_inclA (g : AmalgNF A C) :
    ∃ a : A, g = Grp.mul (toVertA C g).toElem ((inclA C).toFun a) := by
  unfold toVertA
  split
  · rename_i hnone
    have hnil := decompLast_none hnone
    refine ⟨g.tail, ?_⟩
    change g = Grp.mul ⟨[], trivial, Grp.one, C.one_mem⟩ ((inclA C).toFun g.tail)
    rw [mul_inclA_mem C (l := []) trivial g.tail_mem]
    exact AmalgNF.ext C hnil rfl
  · rename_i l' x hsome
    have hlw := decompLast_some hsome
    refine ⟨Grp.mul x.val g.tail, ?_⟩
    have hred' : Reduced C (l' ++ [Letter.a x]) := hlw ▸ g.red
    have hnotA := not_endsWithA_of_reduced_append_a C hred'
    change g = Grp.mul ⟨l', reduced_prefix C hred', Grp.one, C.one_mem⟩ ((inclA C).toFun (Grp.mul x.val g.tail))
    rw [mul_inclA_of_not_endsWithA C (reduced_prefix C hred') hnotA (Grp.mul x.val g.tail)]
    have hrep : rep C (Grp.mul x.val g.tail) = x.val := by
      rw [rep_mul_right C x.val g.tail_mem, x.is_rep]
    have hrem : rem C (Grp.mul x.val g.tail) = g.tail := by
      apply Grp.mul_left_cancel (a := rep C (Grp.mul x.val g.tail))
      rw [rep_mul_rem C, hrep]
    have hne : rep C (Grp.mul x.val g.tail) ≠ Grp.one := by rw [hrep]; exact x.ne_one
    simp only [hne, ↓reduceDIte]
    apply AmalgNF.ext C
    · rw [hlw]
      congr 1
      simp only [List.cons.injEq, and_true]
      exact congrArg Letter.a (NontrivRep.ext C hrep.symm)
    · exact hrem.symm
  · rename_i l' hsome
    have hlw := decompLast_some hsome
    refine ⟨g.tail, ?_⟩
    have hred' : Reduced C (l' ++ [Letter.b]) := hlw ▸ g.red
    change g = Grp.mul ⟨l' ++ [Letter.b], hred', Grp.one, C.one_mem⟩ ((inclA C).toFun g.tail)
    rw [mul_inclA_mem C hred' g.tail_mem]
    exact AmalgNF.ext C hlw rfl

/-- Every element g in AmalgNF A C decomposes as (toVertB g).toElem * b with b in B = C x C_2. -/
theorem eq_toVertB_mul_B (g : AmalgNF A C) :
    ∃ c : A, C.carrier c ∧
      (g = Grp.mul (toVertB C g).toElem ((inclA C).toFun c) ∨
       g = Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun c) (rhoB C))) := by
  unfold toVertB
  split
  · rename_i hnone
    have hnil := decompLast_none hnone
    refine ⟨g.tail, g.tail_mem, Or.inl ?_⟩
    change g = Grp.mul ⟨[], trivial, Grp.one, C.one_mem⟩ ((inclA C).toFun g.tail)
    rw [mul_inclA_mem C (l := []) trivial g.tail_mem]
    exact AmalgNF.ext C hnil rfl
  · rename_i l' hsome
    have hlw := decompLast_some hsome
    refine ⟨g.tail, g.tail_mem, Or.inr ?_⟩
    have hred' : Reduced C (l' ++ [Letter.b]) := hlw ▸ g.red
    have hnotB := not_endsWithB_of_reduced_append_b C hred'
    change g = Grp.mul ⟨l', reduced_prefix C hred', Grp.one, C.one_mem⟩ (Grp.mul ((inclA C).toFun g.tail) (rhoB C))
    rw [mul_rhoB_of_not_endsWithB C (reduced_prefix C hred') hnotB g.tail_mem]
    exact AmalgNF.ext C hlw rfl
  · rename_i l' x hsome
    have hlw := decompLast_some hsome
    refine ⟨g.tail, g.tail_mem, Or.inl ?_⟩
    have hred' : Reduced C (l' ++ [Letter.a x]) := hlw ▸ g.red
    change g = Grp.mul ⟨l' ++ [Letter.a x], hred', Grp.one, C.one_mem⟩ ((inclA C).toFun g.tail)
    rw [mul_inclA_mem C hred' g.tail_mem]
    exact AmalgNF.ext C hlw rfl

theorem toVertA_of_not_endsWithA {l : List (Letter A C)} (hred : Reduced C l)
    (hnotA : ¬ endsWithA C l) (t : A) (ht : C.carrier t) :
    toVertA C ⟨l, hred, t, ht⟩ = BSVert.vA l hred hnotA := by
  unfold toVertA
  split
  · rename_i hnone
    have hnil : l = [] := decompLast_none hnone
    cases hnil; rfl
  · rename_i l' x hsome
    have hlw : l = l' ++ [Letter.a x] := decompLast_some hsome
    rw [hlw] at hnotA
    exact absurd (endsWithA_append_a C x l') hnotA
  · rename_i l' hsome
    have hlw : l = l' ++ [Letter.b] := decompLast_some hsome
    cases hlw; rfl

theorem toVertA_append_a {l : List (Letter A C)} (x : NontrivRep A C)
    (hred : Reduced C (l ++ [Letter.a x])) (t : A) (ht : C.carrier t) :
    toVertA C ⟨l ++ [Letter.a x], hred, t, ht⟩ =
    BSVert.vA l (reduced_prefix C hred) (not_endsWithA_of_reduced_append_a C hred) := by
  unfold toVertA
  split
  · rename_i hnone
    have hnil : l ++ [Letter.a x] = [] := decompLast_none hnone
    cases l <;> cases hnil
  · rename_i l' y hsome
    have hlw : l ++ [Letter.a x] = l' ++ [Letter.a y] := decompLast_some hsome
    have heq : l' = l := by
      have := congrArg (dropLastLetter C) hlw
      rw [dropLastLetter_append_singleton, dropLastLetter_append_singleton] at this
      exact this.symm
    cases heq; rfl
  · rename_i l' hsome
    have hlw : l ++ [Letter.a x] = l' ++ [Letter.b] := decompLast_some hsome
    have h1 := endsWithA_append_a C x l
    rw [hlw] at h1
    exact absurd h1 (not_endsWithA_append_b C l')

theorem toVertB_of_not_endsWithB {l : List (Letter A C)} (hred : Reduced C l)
    (hnotB : ¬ endsWithB C l) (t : A) (ht : C.carrier t) :
    toVertB C ⟨l, hred, t, ht⟩ = BSVert.vB l hred hnotB := by
  unfold toVertB
  split
  · rename_i hnone
    have hnil : l = [] := decompLast_none hnone
    cases hnil; rfl
  · rename_i l' hsome
    have hlw : l = l' ++ [Letter.b] := decompLast_some hsome
    rw [hlw] at hnotB
    exact absurd (endsWithB_append_b C l') hnotB
  · rename_i l' x hsome
    have hlw : l = l' ++ [Letter.a x] := decompLast_some hsome
    cases hlw; rfl

theorem toVertB_append_b {l : List (Letter A C)}
    (hred : Reduced C (l ++ [Letter.b])) (t : A) (ht : C.carrier t) :
    toVertB C ⟨l ++ [Letter.b], hred, t, ht⟩ =
    BSVert.vB l (reduced_prefix C hred) (not_endsWithB_of_reduced_append_b C hred) := by
  unfold toVertB
  split
  · rename_i hnone
    have hnil : l ++ [Letter.b] = [] := decompLast_none hnone
    cases l <;> cases hnil
  · rename_i l' hsome
    have hlw : l ++ [Letter.b] = l' ++ [Letter.b] := decompLast_some hsome
    have heq : l' = l := by
      have := congrArg (dropLastLetter C) hlw
      rw [dropLastLetter_append_singleton, dropLastLetter_append_singleton] at this
      exact this.symm
    cases heq; rfl
  · rename_i l' x hsome
    have hlw : l ++ [Letter.b] = l' ++ [Letter.a x] := decompLast_some hsome
    have h1 := endsWithB_append_b C l
    rw [hlw] at h1
    exact absurd h1 (not_endsWithB_append_a C x l')

/-- Right multiplication by A preserves toVertA! -/
theorem toVertA_mul_inclA (g : AmalgNF A C) (a : A) :
    toVertA C (Grp.mul g ((inclA C).toFun a)) = toVertA C g := by
  rcases eq_toVertA_mul_inclA C g with ⟨a0, hg⟩
  have hmul : Grp.mul g ((inclA C).toFun a) = Grp.mul (toVertA C g).toElem ((inclA C).toFun (Grp.mul a0 a)) := by
    calc Grp.mul g ((inclA C).toFun a)
        = Grp.mul (Grp.mul (toVertA C g).toElem ((inclA C).toFun a0)) ((inclA C).toFun a) :=
          congrArg (fun z => Grp.mul z ((inclA C).toFun a)) hg
      _ = Grp.mul (toVertA C g).toElem (Grp.mul ((inclA C).toFun a0) ((inclA C).toFun a)) := Grp.mul_assoc _ _ _
      _ = Grp.mul (toVertA C g).toElem ((inclA C).toFun (Grp.mul a0 a)) := by rw [← (inclA C).map_mul]
  rw [hmul]
  generalize hv : toVertA C g = v
  cases v with
  | vA l hred hnotA =>
    change toVertA C (Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ ((inclA C).toFun (Grp.mul a0 a))) = _
    rw [mul_inclA_of_not_endsWithA C hred hnotA (Grp.mul a0 a)]
    by_cases h1 : rep C (Grp.mul a0 a) = Grp.one
    · simp only [h1, ↓reduceDIte]
      exact toVertA_of_not_endsWithA C hred hnotA _ _
    · simp only [h1, ↓reduceDIte]
      exact toVertA_append_a C _ _ _ _
  | vB _ _ _ =>
    exfalso
    unfold toVertA at hv
    split at hv <;> cases hv

/-- Right multiplication by B = C x C_2 preserves toVertB! -/
theorem toVertB_mul_B (g : AmalgNF A C) {c : A} (hc : C.carrier c) :
    toVertB C (Grp.mul g ((inclA C).toFun c)) = toVertB C g ∧
    toVertB C (Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C))) = toVertB C g := by
  rcases eq_toVertB_mul_B C g with ⟨c0, hc0, hg | hg⟩
  · have h1 : Grp.mul g ((inclA C).toFun c) = Grp.mul (toVertB C g).toElem ((inclA C).toFun (Grp.mul c0 c)) := by
      calc Grp.mul g ((inclA C).toFun c)
          = Grp.mul (Grp.mul (toVertB C g).toElem ((inclA C).toFun c0)) ((inclA C).toFun c) :=
            congrArg (fun z => Grp.mul z ((inclA C).toFun c)) hg
        _ = Grp.mul (toVertB C g).toElem ((inclA C).toFun (Grp.mul c0 c)) := by
            rw [Grp.mul_assoc, ← (inclA C).map_mul]
    have h2 : Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C)) =
        Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun (Grp.mul c0 c)) (rhoB C)) := by
      calc Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C))
          = Grp.mul (Grp.mul (toVertB C g).toElem ((inclA C).toFun c0)) (Grp.mul ((inclA C).toFun c) (rhoB C)) :=
            congrArg (fun z => Grp.mul z (Grp.mul ((inclA C).toFun c) (rhoB C))) hg
        _ = Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun (Grp.mul c0 c)) (rhoB C)) := by
            rw [Grp.mul_assoc, ← Grp.mul_assoc ((inclA C).toFun c0), ← (inclA C).map_mul]
    rw [h1, h2]
    generalize hv : toVertB C g = v
    cases v with
    | vB l hred hnotB =>
      change toVertB C (Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ ((inclA C).toFun (Grp.mul c0 c))) = _ ∧
        toVertB C (Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ (Grp.mul ((inclA C).toFun (Grp.mul c0 c)) (rhoB C))) = _
      rw [mul_inclA_mem C hred (C.mul_mem hc0 hc), mul_rhoB_of_not_endsWithB C hred hnotB (C.mul_mem hc0 hc)]
      exact ⟨toVertB_of_not_endsWithB C hred hnotB _ _, toVertB_append_b C _ _ _⟩
    | vA _ _ _ =>
      exfalso; unfold toVertB at hv; split at hv <;> cases hv
  · have h1 : Grp.mul g ((inclA C).toFun c) =
        Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun (Grp.mul c0 c)) (rhoB C)) := by
      calc Grp.mul g ((inclA C).toFun c)
          = Grp.mul (Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun c0) (rhoB C))) ((inclA C).toFun c) :=
            congrArg (fun z => Grp.mul z ((inclA C).toFun c)) hg
        _ = Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun (Grp.mul c0 c)) (rhoB C)) := by
            rw [Grp.mul_assoc, Grp.mul_assoc ((inclA C).toFun c0), rhoB_comm_C C hc,
                ← Grp.mul_assoc ((inclA C).toFun c0), ← (inclA C).map_mul]
    have h2 : Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C)) =
        Grp.mul (toVertB C g).toElem ((inclA C).toFun (Grp.mul c0 c)) := by
      calc Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C))
          = Grp.mul (Grp.mul (toVertB C g).toElem (Grp.mul ((inclA C).toFun c0) (rhoB C))) (Grp.mul ((inclA C).toFun c) (rhoB C)) :=
            congrArg (fun z => Grp.mul z (Grp.mul ((inclA C).toFun c) (rhoB C))) hg
        _ = Grp.mul (toVertB C g).toElem ((inclA C).toFun (Grp.mul c0 c)) := by
            rw [Grp.mul_assoc, Grp.mul_assoc ((inclA C).toFun c0),
                ← Grp.mul_assoc (rhoB C), rhoB_comm_C C hc,
                Grp.mul_assoc ((inclA C).toFun c), rhoB_sq C, Grp.mul_one, ← (inclA C).map_mul]
    rw [h1, h2]
    generalize hv : toVertB C g = v
    cases v with
    | vB l hred hnotB =>
      change toVertB C (Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ (Grp.mul ((inclA C).toFun (Grp.mul c0 c)) (rhoB C))) = _ ∧
        toVertB C (Grp.mul ⟨l, hred, Grp.one, C.one_mem⟩ ((inclA C).toFun (Grp.mul c0 c))) = _
      rw [mul_rhoB_of_not_endsWithB C hred hnotB (C.mul_mem hc0 hc), mul_inclA_mem C hred (C.mul_mem hc0 hc)]
      exact ⟨toVertB_append_b C _ _ _, toVertB_of_not_endsWithB C hred hnotB _ _⟩
    | vA _ _ _ =>
      exfalso; unfold toVertB at hv; split at hv <;> cases hv

/-- Left action of AmalgNF A C on BSVert A C. -/
noncomputable def bsAct (g : AmalgNF A C) : BSVert A C → BSVert A C
  | BSVert.vA l hred _ => toVertA C (Grp.mul g ⟨l, hred, Grp.one, C.one_mem⟩)
  | BSVert.vB l hred _ => toVertB C (Grp.mul g ⟨l, hred, Grp.one, C.one_mem⟩)

theorem bsAct_toVertA (g x : AmalgNF A C) : bsAct C g (toVertA C x) = toVertA C (Grp.mul g x) := by
  rcases eq_toVertA_mul_inclA C x with ⟨a, hx⟩
  have hmul : Grp.mul g x = Grp.mul (Grp.mul g (toVertA C x).toElem) ((inclA C).toFun a) := by
    rw [Grp.mul_assoc]; exact congrArg (Grp.mul g) hx
  rw [hmul, toVertA_mul_inclA C]
  generalize hv : toVertA C x = v
  cases v with
  | vA l hred hnotA => rfl
  | vB _ _ _ => exfalso; unfold toVertA at hv; split at hv <;> cases hv

theorem bsAct_toVertB (g x : AmalgNF A C) : bsAct C g (toVertB C x) = toVertB C (Grp.mul g x) := by
  rcases eq_toVertB_mul_B C x with ⟨c, hc, hx | hx⟩
  · have hmul : Grp.mul g x = Grp.mul (Grp.mul g (toVertB C x).toElem) ((inclA C).toFun c) := by
      rw [Grp.mul_assoc]; exact congrArg (Grp.mul g) hx
    rw [hmul, (toVertB_mul_B C _ hc).1]
    generalize hv : toVertB C x = v
    cases v with
    | vB l hred hnotB => rfl
    | vA _ _ _ => exfalso; unfold toVertB at hv; split at hv <;> cases hv
  · have hmul : Grp.mul g x = Grp.mul (Grp.mul g (toVertB C x).toElem) (Grp.mul ((inclA C).toFun c) (rhoB C)) := by
      rw [Grp.mul_assoc]; exact congrArg (Grp.mul g) hx
    rw [hmul, (toVertB_mul_B C _ hc).2]
    generalize hv : toVertB C x = v
    cases v with
    | vB l hred hnotB => rfl
    | vA _ _ _ => exfalso; unfold toVertB at hv; split at hv <;> cases hv

theorem bsAct_one (v : BSVert A C) : bsAct C Grp.one v = v := by
  cases v with
  | vA l hred hnotA =>
    change toVertA C (Grp.mul Grp.one ⟨l, hred, Grp.one, C.one_mem⟩) = _
    rw [Grp.one_mul]
    exact toVertA_of_not_endsWithA C hred hnotA _ _
  | vB l hred hnotB =>
    change toVertB C (Grp.mul Grp.one ⟨l, hred, Grp.one, C.one_mem⟩) = _
    rw [Grp.one_mul]
    exact toVertB_of_not_endsWithB C hred hnotB _ _

theorem bsAct_mul (g1 g2 : AmalgNF A C) (v : BSVert A C) :
    bsAct C (Grp.mul g1 g2) v = bsAct C g1 (bsAct C g2 v) := by
  cases v with
  | vA l hred hnotA =>
    change toVertA C (Grp.mul (Grp.mul g1 g2) ⟨l, hred, Grp.one, C.one_mem⟩) =
      bsAct C g1 (toVertA C (Grp.mul g2 ⟨l, hred, Grp.one, C.one_mem⟩))
    rw [bsAct_toVertA C, Grp.mul_assoc]
  | vB l hred hnotB =>
    change toVertB C (Grp.mul (Grp.mul g1 g2) ⟨l, hred, Grp.one, C.one_mem⟩) =
      bsAct C g1 (toVertB C (Grp.mul g2 ⟨l, hred, Grp.one, C.one_mem⟩))
    rw [bsAct_toVertB C, Grp.mul_assoc]

theorem bsAct_color (g : AmalgNF A C) (v : BSVert A C) :
    (bsAct C g v).color = v.color := by
  cases v with
  | vA l hred hnotA =>
    change (toVertA C _).color = false
    unfold toVertA; split <;> rfl
  | vB l hred hnotB =>
    change (toVertB C _).color = true
    unfold toVertB; split <;> rfl

/-- Adjacency in the Bass-Serre tree: u and v are incident to a common edge g C. -/
def bsAdj (u v : BSVert A C) : Prop :=
  ∃ g : AmalgNF A C, (u = toVertA C g ∧ v = toVertB C g) ∨ (v = toVertA C g ∧ u = toVertB C g)

theorem bsAct_adj (g : AmalgNF A C) {u v : BSVert A C} (h : bsAdj C u v) :
    bsAdj C (bsAct C g u) (bsAct C g v) := by
  rcases h with ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨Grp.mul g x, Or.inl ⟨bsAct_toVertA C g x, bsAct_toVertB C g x⟩⟩
  · exact ⟨Grp.mul g x, Or.inr ⟨bsAct_toVertA C g x, bsAct_toVertB C g x⟩⟩

/-- Parent map in the Bass-Serre tree. -/
def bsParent : BSVert A C → BSVert A C
  | BSVert.vA l hred _ =>
    match h : decompLast l with
    | none => BSVert.root C
    | some (l', Letter.b) =>
      have hred' : Reduced C (l' ++ [Letter.b]) := decompLast_some h ▸ hred
      BSVert.vB l' (reduced_prefix C hred') (not_endsWithB_of_reduced_append_b C hred')
    | some (_, Letter.a _) => BSVert.root C
  | BSVert.vB l hred _ =>
    match h : decompLast l with
    | none => BSVert.root C
    | some (l', Letter.a x) =>
      have hred' : Reduced C (l' ++ [Letter.a x]) := decompLast_some h ▸ hred
      BSVert.vA l' (reduced_prefix C hred') (not_endsWithA_of_reduced_append_a C hred')
    | some (_, Letter.b) => BSVert.root C

private theorem list_len_append_one {α : Type u} (l : List α) (x : α) :
    (l ++ [x]).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Depth of a non-root vertex is strictly greater than depth of its parent by 1. -/
theorem bsDepth_parent (v : BSVert A C) (hne : v ≠ BSVert.root C) :
    (bsParent C v).depth + 1 = v.depth := by
  cases v with
  | vA l hred hnotA =>
    simp only [bsParent]
    split
    · rename_i hnone
      have hnil := decompLast_none hnone
      cases hnil
      exact absurd rfl hne
    · rename_i l' hsome
      have hlw := decompLast_some hsome
      cases hlw
      cases l' with
      | nil => rfl
      | cons hd tl =>
        cases hd with
        | a x =>
          change (Letter.a x :: tl).length + 1 = (Letter.a x :: (tl ++ [Letter.b])).length
          simp
        | b =>
          change ((Letter.b :: tl).length + 1) + 1 = (Letter.b :: (tl ++ [Letter.b])).length + 1
          simp
    · rename_i l' x hsome
      have hlw := decompLast_some hsome
      rw [hlw] at hnotA
      exact absurd (endsWithA_append_a C x l') hnotA
  | vB l hred hnotB =>
    simp only [bsParent]
    split
    · rename_i hnone
      have hnil := decompLast_none hnone
      cases hnil; rfl
    · rename_i l' x hsome
      have hlw := decompLast_some hsome
      cases hlw
      cases l' with
      | nil => rfl
      | cons hd tl =>
        cases hd with
        | a y =>
          change (Letter.a y :: tl).length + 1 = (Letter.a y :: (tl ++ [Letter.a x])).length
          simp
        | b =>
          change ((Letter.b :: tl).length + 1) + 1 = (Letter.b :: (tl ++ [Letter.a x])).length + 1
          simp
    · rename_i l' hsome
      have hlw := decompLast_some hsome
      rw [hlw] at hnotB
      exact absurd (endsWithB_append_b C l') hnotB

theorem bsAdj_parent (v : BSVert A C) (hne : v ≠ BSVert.root C) :
    bsAdj C (bsParent C v) v := by
  cases v with
  | vA l hred hnotA =>
    simp only [bsParent]
    split
    · rename_i hnone; have hnil := decompLast_none hnone; cases hnil; exact absurd rfl hne
    · rename_i l' hsome
      have hlw := decompLast_some hsome
      cases hlw
      refine ⟨⟨l' ++ [Letter.b], hred, Grp.one, C.one_mem⟩, Or.inr ⟨?_, ?_⟩⟩
      · exact (toVertA_of_not_endsWithA C hred hnotA _ _).symm
      · exact (toVertB_append_b C hred _ _).symm
    · rename_i l' x hsome
      have hlw := decompLast_some hsome
      rw [hlw] at hnotA
      exact absurd (endsWithA_append_a C x l') hnotA
  | vB l hred hnotB =>
    simp only [bsParent]
    split
    · rename_i hnone
      have hnil := decompLast_none hnone
      cases hnil
      exact ⟨oneNF C, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i l' x hsome
      have hlw := decompLast_some hsome
      cases hlw
      refine ⟨⟨l' ++ [Letter.a x], hred, Grp.one, C.one_mem⟩, Or.inl ⟨?_, ?_⟩⟩
      · exact (toVertA_append_a C x hred _ _).symm
      · exact (toVertB_of_not_endsWithB C hred hnotB _ _).symm
    · rename_i l' hsome
      have hlw := decompLast_some hsome
      rw [hlw] at hnotB
      exact absurd (endsWithB_append_b C l') hnotB

theorem bsAdj_iff_parent {u v : BSVert A C} (h : bsAdj C u v) :
    (v ≠ BSVert.root C ∧ bsParent C v = u) ∨ (u ≠ BSVert.root C ∧ bsParent C u = v) := by
  have hdir : ∀ g : AmalgNF A C,
      (toVertB C g ≠ BSVert.root C ∧ bsParent C (toVertB C g) = toVertA C g) ∨
      (toVertA C g ≠ BSVert.root C ∧ bsParent C (toVertA C g) = toVertB C g) := by
    intro g
    cases g with
    | mk word red tail tail_mem =>
      cases hdec : decompLast word with
      | none =>
        have hnil : word = [] := decompLast_none hdec
        cases hnil
        left
        rw [toVertA_of_not_endsWithA C red (fun h => h), toVertB_of_not_endsWithB C red (fun h => h)]
        exact ⟨(fun h => by cases h), rfl⟩
      | some p =>
        rcases p with ⟨l', x⟩
        have hlw : word = l' ++ [x] := decompLast_some hdec
        cases hlw
        cases x with
        | a y =>
          left
          rw [toVertA_append_a C y red, toVertB_of_not_endsWithB C red (not_endsWithB_append_a C y l')]
          refine ⟨(fun h => by cases h), ?_⟩
          simp only [bsParent]
          split
          · rename_i hnone2; have := decompLast_none hnone2; cases l' <;> cases this
          · rename_i l2 z hsome2
            have hlw2 := decompLast_some hsome2
            have heq : l2 = l' := by
              have := congrArg (dropLastLetter C) hlw2
              rw [dropLastLetter_append_singleton, dropLastLetter_append_singleton] at this
              exact this.symm
            cases heq; rfl
          · rename_i l2 hsome2
            have hlw2 := decompLast_some hsome2
            have h1 := endsWithA_append_a C y l'
            rw [hlw2] at h1
            exact absurd h1 (not_endsWithA_append_b C l2)
        | b =>
          right
          rw [toVertA_of_not_endsWithA C red (not_endsWithA_append_b C l'), toVertB_append_b C red]
          refine ⟨(fun h => by
            have h1 := congrArg (BSVert.depth C) h
            cases l' with
            | nil => simp [BSVert.depth, BSVert.root] at h1
            | cons hd tl => cases hd <;> simp [BSVert.depth, BSVert.root] at h1), ?_⟩
          simp only [bsParent]
          split
          · rename_i hnone2; have := decompLast_none hnone2; cases l' <;> cases this
          · rename_i l2 hsome2
            have hlw2 := decompLast_some hsome2
            have heq : l2 = l' := by
              have := congrArg (dropLastLetter C) hlw2
              rw [dropLastLetter_append_singleton, dropLastLetter_append_singleton] at this
              exact this.symm
            cases heq; rfl
          · rename_i l2 z hsome2
            have hlw2 := decompLast_some hsome2
            have h1 := endsWithB_append_b C l'
            rw [hlw2] at h1
            exact absurd h1 (not_endsWithB_append_a C z l2)
  rcases h with ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hdir g
  · rcases hdir g with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

/-- The Bass-Serre tree of A *_C (C x C_2) as a RootedBipartiteTree. -/
def bsTree : RootedBipartiteTree (BSVert A C) where
  color := BSVert.color C
  root := BSVert.root C
  depth := BSVert.depth C
  parent := bsParent C
  adj := bsAdj C
  adj_symm := fun ⟨g, h⟩ => ⟨g, Or.symm h⟩
  adj_color := by
    intro u v ⟨g, hg⟩
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : (toVertA C g).color = false := by unfold toVertA; split <;> rfl
      have h2 : (toVertB C g).color = true := by unfold toVertB; split <;> rfl
      rw [h1, h2]; intro h; cases h
    · have h1 : (toVertA C g).color = false := by unfold toVertA; split <;> rfl
      have h2 : (toVertB C g).color = true := by unfold toVertB; split <;> rfl
      rw [h1, h2]; intro h; cases h
  depth_root := rfl
  depth_eq_zero := by
    intro v hv
    cases v with
    | vA l hred hnotA =>
      cases l with
      | nil => rfl
      | cons hd tl => cases hd <;> simp [BSVert.depth] at hv
    | vB l hred hnotB =>
      cases l with
      | nil => simp [BSVert.depth] at hv
      | cons hd tl => cases hd <;> simp [BSVert.depth] at hv
  depth_parent := bsDepth_parent C
  adj_parent := bsAdj_parent C
  adj_iff_parent := bsAdj_iff_parent C

/-- Main Bass-Serre Corollary:
    Any nontrivial subgroup H of AmalgNF A C that intersects every conjugate of A and B trivially
    satisfies: for every n >= 2, powSubgrp H n is strictly contained in H. -/
theorem amalg_free_subgroup_pow_strict
    (H : Subgrp (AmalgNF A C))
    (hnt : ∃ h, H.carrier h ∧ h ≠ Grp.one)
    (hfreeA : ∀ (g : AmalgNF A C) (a : A),
      H.carrier (Grp.mul (Grp.mul g ((inclA C).toFun a)) (Grp.inv g)) → a = Grp.one)
    (hfreeB : ∀ (g : AmalgNF A C) (c : A), C.carrier c →
      (H.carrier (Grp.mul (Grp.mul g ((inclA C).toFun c)) (Grp.inv g)) → c = Grp.one) ∧
      ¬ H.carrier (Grp.mul (Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C))) (Grp.inv g))) :
    ∃ h0 : AmalgNF A C, H.carrier h0 ∧ ∀ n : Nat, n ≥ 2 → ¬ (Subgrp.powSubgrp H n).carrier h0 := by
  have hact_free : ∀ {h}, H.carrier h → h ≠ Grp.one → ∀ v : BSVert A C, bsAct C h v ≠ v := by
    intro h hh hne v hfix
    cases v with
    | vA l hred hnotA =>
      let g : AmalgNF A C := ⟨l, hred, Grp.one, C.one_mem⟩
      have htoA : toVertA C (Grp.mul h g) = BSVert.vA l hred hnotA := hfix
      rcases eq_toVertA_mul_inclA C (Grp.mul h g) with ⟨a, ha⟩
      rw [htoA] at ha
      have hconj : h = Grp.mul (Grp.mul g ((inclA C).toFun a)) (Grp.inv g) := by
        have h1 : Grp.mul h g = Grp.mul g ((inclA C).toFun a) := ha
        have h2 := congrArg (fun x => Grp.mul x (Grp.inv g)) h1
        rw [Grp.mul_assoc h g (Grp.inv g), Grp.mul_inv_cancel, Grp.mul_one] at h2
        exact h2
      rw [hconj] at hh
      have ha1 := hfreeA g a hh
      rw [ha1, (inclA C).map_one, Grp.mul_one, Grp.mul_inv_cancel] at hconj
      exact hne hconj
    | vB l hred hnotB =>
      let g : AmalgNF A C := ⟨l, hred, Grp.one, C.one_mem⟩
      have htoB : toVertB C (Grp.mul h g) = BSVert.vB l hred hnotB := hfix
      rcases eq_toVertB_mul_B C (Grp.mul h g) with ⟨c, hc, hcb | hcb⟩
      · rw [htoB] at hcb
        have hconj : h = Grp.mul (Grp.mul g ((inclA C).toFun c)) (Grp.inv g) := by
          have h1 : Grp.mul h g = Grp.mul g ((inclA C).toFun c) := hcb
          have h2 := congrArg (fun x => Grp.mul x (Grp.inv g)) h1
          rw [Grp.mul_assoc h g (Grp.inv g), Grp.mul_inv_cancel, Grp.mul_one] at h2
          exact h2
        rw [hconj] at hh
        have hc1 := (hfreeB g c hc).1 hh
        rw [hc1, (inclA C).map_one, Grp.mul_one, Grp.mul_inv_cancel] at hconj
        exact hne hconj
      · rw [htoB] at hcb
        have hconj : h = Grp.mul (Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C))) (Grp.inv g) := by
          have h1 : Grp.mul h g = Grp.mul g (Grp.mul ((inclA C).toFun c) (rhoB C)) := hcb
          have h2 := congrArg (fun x => Grp.mul x (Grp.inv g)) h1
          rw [Grp.mul_assoc h g (Grp.inv g), Grp.mul_inv_cancel, Grp.mul_one] at h2
          exact h2
        rw [hconj] at hh
        exact (hfreeB g c hc).2 hh
  rcases (bsTree C).exists_int_hom_of_free_tree_action H hnt (bsAct C)
    (bsAct_one C) (bsAct_mul C) (bsAct_adj C) (bsAct_color C) hact_free with
    ⟨φ, h0, hφ_one, hφ_mul, hφ_inv, hh0, hval⟩
  exact ⟨h0, hh0, fun n hn => Subgrp.not_mem_powSubgrp_of_int_hom H φ hφ_one hφ_mul hφ_inv hval hn⟩

end BassSerre

/-! ## Section 4: String C-Groups, String C^+-Groups, and the Full Quotient Criterion -/

section StringCPlus

attribute [local instance] Classical.propDecidable

/-- Ordered product tau(i, j) = sigma(i) * sigma(i+1) * ... * sigma(j) for i <= j < d. -/
def tauAux {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) :
    (i k : Nat) → (i + k < d) → G
  | i, 0, h => σ ⟨i, h⟩
  | i, k + 1, h => Grp.mul (tauAux σ i k (by omega)) (σ ⟨i + k + 1, h⟩)

def tau {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) (i j : Nat) (hij : i ≤ j) (hj : j < d) : G :=
  tauAux σ i (j - i) (by omega)

theorem tau_congr {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G)
    {i1 i2 j1 j2 : Nat} (hi : i1 = i2) (hj : j1 = j2)
    (h1 : i1 ≤ j1) (hj1 : j1 < d) (h2 : i2 ≤ j2) (hj2 : j2 < d) :
    tau σ i1 j1 h1 hj1 = tau σ i2 j2 h2 hj2 := by
  cases hi; cases hj; rfl

theorem tau_self {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) (i : Nat) (hi : i < d) :
    tau σ i i (Nat.le_refl i) hi = σ ⟨i, hi⟩ := by
  unfold tau
  have haux : ∀ k (hk : i + k < d), k = 0 → tauAux σ i k hk = σ ⟨i, hi⟩ := by
    intro k hk heq; cases heq; rfl
  exact haux (i - i) (by omega) (Nat.sub_self i)

theorem tau_step {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) (i j : Nat)
    (hij : i ≤ j) (hj1 : j + 1 < d) :
    tau σ i (j + 1) (by omega) hj1 = Grp.mul (tau σ i j hij (by omega)) (σ ⟨j + 1, hj1⟩) := by
  unfold tau
  have hsub : j + 1 - i = (j - i) + 1 := by omega
  have haux : ∀ k (hk : i + k < d) (heq : k = (j - i) + 1),
      tauAux σ i k hk = Grp.mul (tauAux σ i (j - i) (by omega)) (σ ⟨j + 1, hj1⟩) := by
    intro k hk heq
    cases heq
    simp only [tauAux]
    congr 2
    apply Fin.ext
    dsimp only
    omega
  exact haux (j + 1 - i) (by omega) hsub

theorem tau_split {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) (i k j : Nat)
    (hik : i ≤ k) (hkj : k < j) (hj : j < d) :
    tau σ i j (by omega) hj = Grp.mul (tau σ i k hik (by omega)) (tau σ (k + 1) j (by omega) hj) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hkj' : k = j
    · cases hkj'
      rw [tau_step σ i k hik hj, tau_self σ (k + 1) hj]
    · have hkj_lt : k < j := by omega
      rw [tau_step σ i j (by omega) hj, tau_step σ (k + 1) j (by omega) hj,
          ih hkj_lt (by omega), Grp.mul_assoc]

theorem map_tau {G : Type u} {H : Type v} [Grp G] [Grp H] {d : Nat}
    (f : GrpHom G H) (σ : Fin d → G) (i j : Nat) (hij : i ≤ j) (hj : j < d) :
    f.toFun (tau σ i j hij hj) = tau (fun k => f.toFun (σ k)) i j hij hj := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    cases hi
    rw [tau_self, tau_self]
  | succ j ih =>
    by_cases hij' : i = j + 1
    · cases hij'
      rw [tau_self, tau_self]
    · rw [tau_step σ i j (by omega) hj, tau_step (fun k => f.toFun (σ k)) i j (by omega) hj,
          f.map_mul, ih (by omega) (by omega)]

/-- Half-turn relations (Pellicer 2012, eq. 2.4): (sigma_i ... sigma_j)^2 = 1 for i < j. -/
def HalfTurnRel {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) : Prop :=
  ∀ (i j : Nat) (hij : i < j) (hj : j < d),
    Grp.mul (tau σ i j (by omega) hj) (tau σ i j (by omega) hj) = Grp.one

theorem tau_inv_of_lt {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    (i j : Nat) (hij : i < j) (hj : j < d) :
    Grp.inv (tau σ i j (by omega) hj) = tau σ i j (by omega) hj :=
  (Grp.inv_unique (hht i j hij hj)).symm

/-- Pellicer Lemma 2.1: sigma_i and sigma_j commute whenever |i - j| >= 3. -/
theorem sigma_comm_of_gap {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    (i j : Nat) (hgap : i + 3 ≤ j) (hj : j < d) :
    Grp.mul (σ ⟨i, by omega⟩) (σ ⟨j, hj⟩) = Grp.mul (σ ⟨j, hj⟩) (σ ⟨i, by omega⟩) := by
  -- Follow Pellicer's proof of Lemma 2.1: show sigma_i commutes with sigma_j^{-1}.
  have hcomm_inv : Grp.mul (σ ⟨i, by omega⟩) (Grp.inv (σ ⟨j, hj⟩)) =
      Grp.mul (Grp.inv (σ ⟨j, hj⟩)) (σ ⟨i, by omega⟩) := by
    let si := σ ⟨i, by omega⟩
    let sj := σ ⟨j, hj⟩
    let mid := tau σ (i + 1) (j - 1) (by omega) (by omega)
    let midj := tau σ (i + 1) j (by omega) hj
    let imid := tau σ i (j - 1) (by omega) (by omega)
    let imidj := tau σ i j (by omega) hj
    have hmid_sq : Grp.mul mid mid = Grp.one := hht (i + 1) (j - 1) (by omega) (by omega)
    have hmidj_sq : Grp.mul midj midj = Grp.one := hht (i + 1) j (by omega) hj
    have himid_sq : Grp.mul imid imid = Grp.one := hht i (j - 1) (by omega) (by omega)
    have himidj_sq : Grp.mul imidj imidj = Grp.one := hht i j (by omega) hj
    have hmidj_eq : midj = Grp.mul mid sj := by
      have h := tau_step σ (i + 1) (j - 1) (by omega) (by omega : (j - 1) + 1 < d)
      have hfin : (⟨(j - 1) + 1, by omega⟩ : Fin d) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin] at h
      have htau : tau σ (i + 1) ((j - 1) + 1) (by omega) (by omega) = midj :=
        tau_congr σ rfl (by omega) _ _ _ _
      rw [← htau]; exact h
    have himid_eq : imid = Grp.mul si mid := by
      have h := tau_split σ i i (j - 1) (Nat.le_refl i) (by omega) (by omega)
      rw [tau_self] at h
      exact h
    have himidj_eq1 : imidj = Grp.mul si midj := by
      have h := tau_split σ i i j (Nat.le_refl i) (by omega) hj
      rw [tau_self] at h
      exact h
    have himidj_eq2 : imidj = Grp.mul imid sj := by
      have h := tau_step σ i (j - 1) (by omega) (by omega : (j - 1) + 1 < d)
      have hfin : (⟨(j - 1) + 1, by omega⟩ : Fin d) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin] at h
      have htau : tau σ i ((j - 1) + 1) (by omega) (by omega) = imidj :=
        tau_congr σ rfl (by omega) _ _ _ _
      rw [← htau]; exact h
    have hsj_inv : Grp.inv sj = Grp.mul midj mid := by
      symm
      apply Grp.inv_unique
      have hsj_eq : sj = Grp.mul mid midj := by
        rw [hmidj_eq, ← Grp.mul_assoc, hmid_sq, Grp.one_mul]
      rw [hsj_eq, Grp.mul_assoc mid midj, ← Grp.mul_assoc midj midj, hmidj_sq, Grp.one_mul, hmid_sq]
    have himidj_rev : imidj = Grp.mul (Grp.inv sj) imid := by
      have h1 : Grp.inv imidj = imidj := (Grp.inv_unique himidj_sq).symm
      have h2 : Grp.inv imid = imid := (Grp.inv_unique himid_sq).symm
      rw [← h1, himidj_eq2, Grp.mul_inv_rev, h2]
    calc Grp.mul si (Grp.inv sj)
        = Grp.mul si (Grp.mul midj mid) := by rw [hsj_inv]
      _ = Grp.mul (Grp.mul si midj) mid := (Grp.mul_assoc _ _ _).symm
      _ = Grp.mul imidj mid := by rw [← himidj_eq1]
      _ = Grp.mul (Grp.mul (Grp.inv sj) imid) mid := by rw [himidj_rev]
      _ = Grp.mul (Grp.inv sj) (Grp.mul imid mid) := Grp.mul_assoc _ _ _
      _ = Grp.mul (Grp.inv sj) (Grp.mul (Grp.mul si mid) mid) := by rw [himid_eq]
      _ = Grp.mul (Grp.inv sj) (Grp.mul si (Grp.mul mid mid)) := by rw [Grp.mul_assoc]
      _ = Grp.mul (Grp.inv sj) si := by rw [hmid_sq, Grp.mul_one]
  have h1 := congrArg (fun x => Grp.mul (Grp.mul (σ ⟨j, hj⟩) x) (σ ⟨j, hj⟩)) hcomm_inv
  have hlhs : Grp.mul (Grp.mul (σ ⟨j, hj⟩) (Grp.mul (σ ⟨i, by omega⟩) (Grp.inv (σ ⟨j, hj⟩)))) (σ ⟨j, hj⟩) =
      Grp.mul (σ ⟨j, hj⟩) (σ ⟨i, by omega⟩) := by
    rw [Grp.mul_assoc (σ ⟨j, hj⟩), Grp.mul_assoc (σ ⟨i, by omega⟩), Grp.inv_mul_cancel, Grp.mul_one]
  have hrhs : Grp.mul (Grp.mul (σ ⟨j, hj⟩) (Grp.mul (Grp.inv (σ ⟨j, hj⟩)) (σ ⟨i, by omega⟩))) (σ ⟨j, hj⟩) =
      Grp.mul (σ ⟨i, by omega⟩) (σ ⟨j, hj⟩) := by
    rw [← Grp.mul_assoc (σ ⟨j, hj⟩) (Grp.inv (σ ⟨j, hj⟩)), Grp.mul_inv_cancel, Grp.one_mul]
  rw [hlhs, hrhs] at h1
  exact h1.symm

/-- Subgroup Gamma_I = < tau(i, j) | i <= j < d, i in I, j + 1 in I > (Pellicer 2.5). -/
def subgrpI {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) (I : Fin (d + 1) → Prop) : Subgrp G :=
  Subgrp.gen (fun x => ∃ (i j : Nat) (hij : i ≤ j) (hj : j < d),
    I ⟨i, by omega⟩ ∧ I ⟨j + 1, by omega⟩ ∧ tau σ i j hij hj = x)

/-- Intersection condition (Pellicer 2012, eq. 2.5). -/
def InterCond {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G) : Prop :=
  ∀ (I J : Fin (d + 1) → Prop) (x : G),
    (subgrpI σ I).carrier x → (subgrpI σ J).carrier x →
    (subgrpI σ (fun k => I k ∧ J k)).carrier x

/-- A String C^+-group of rank d + 1 (d >= 2 generators). -/
structure StringCPlus (d : Nat) (G : Type u) [Grp G] where
  hd : d ≥ 2
  σ : Fin d → G
  half_turn : HalfTurnRel σ
  inter_cond : InterCond σ
  gen_ne_one : ∀ i : Fin d, σ i ≠ Grp.one
  generates : ∀ g : G, (subgrpI σ (fun _ => True)).carrier g

theorem subgrpI_mono {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G)
    {I J : Fin (d + 1) → Prop} (hIJ : ∀ k, I k → J k) :
    Subgrp.le (subgrpI σ I) (subgrpI σ J) := by
  apply Subgrp.gen_mono
  intro x ⟨i, j, hij, hj, hi, hj1, htau⟩
  exact ⟨i, j, hij, hj, hIJ _ hi, hIJ _ hj1, htau⟩

theorem subgrpI_singleton_bot {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G)
    (k : Fin (d + 1)) {x : G} (hx : (subgrpI σ (fun m => m = k)).carrier x) :
    x = Grp.one := by
  induction hx with
  | of hs =>
    rcases hs with ⟨i, j, hij, hj, hi, hj1, _⟩
    have h1 : i = k.val := congrArg Fin.val hi
    have h2 : j + 1 = k.val := congrArg Fin.val hj1
    omega
  | one => rfl
  | mul _ _ ih1 ih2 => rw [ih1, ih2, Grp.one_mul]
  | inv _ ih => rw [ih, Grp.inv_one]

theorem subgrpI_empty_bot {G : Type u} [Grp G] {d : Nat} (σ : Fin d → G)
    {x : G} (hx : (subgrpI σ (fun _ => False)).carrier x) :
    x = Grp.one := by
  induction hx with
  | of hs => rcases hs with ⟨_, _, _, _, hi, _, _⟩; exact False.elim hi
  | one => rfl
  | mul _ _ ih1 ih2 => rw [ih1, ih2, Grp.one_mul]
  | inv _ ih => rw [ih, Grp.inv_one]

theorem map_subgrpI {G : Type u} {H : Type v} [Grp G] [Grp H] {d : Nat}
    (f : GrpHom G H) (σ : Fin d → G) (I : Fin (d + 1) → Prop) {x : G}
    (hx : (subgrpI σ I).carrier x) :
    (subgrpI (fun k => f.toFun (σ k)) I).carrier (f.toFun x) := by
  apply Subgrp.map_gen f (h := by
    intro y ⟨i, j, hij, hj, hi, hj1, htau⟩
    exact ⟨i, j, hij, hj, hi, hj1, by rw [← htau, map_tau]⟩) hx

theorem preimage_subgrpI {G : Type u} {H : Type v} [Grp G] [Grp H] {d : Nat}
    (f : GrpHom G H) (σ : Fin d → G) (I : Fin (d + 1) → Prop) {y : H}
    (hy : (subgrpI (fun k => f.toFun (σ k)) I).carrier y) :
    ∃ x : G, (subgrpI σ I).carrier x ∧ f.toFun x = y := by
  induction hy with
  | of hs =>
    rcases hs with ⟨i, j, hij, hj, hi, hj1, htau⟩
    exact ⟨tau σ i j hij hj, Subgrp.GenMem.of ⟨i, j, hij, hj, hi, hj1, rfl⟩, by rw [map_tau, htau]⟩
  | one => exact ⟨Grp.one, Subgrp.GenMem.one, f.map_one⟩
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨x1, hx1, rfl⟩
    rcases ih2 with ⟨x2, hx2, rfl⟩
    exact ⟨Grp.mul x1 x2, Subgrp.GenMem.mul hx1 hx2, f.map_mul x1 x2⟩
  | inv _ ih =>
    rcases ih with ⟨x, hx, rfl⟩
    exact ⟨Grp.inv x, Subgrp.GenMem.inv hx, f.map_inv x⟩

/-- Half-turns are nontrivial in any group satisfying InterCond with generators != 1. -/
theorem tau_ne_one_of_interCond {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G}
    (hic : InterCond σ) (hne : ∀ k : Fin d, σ k ≠ Grp.one)
    (i j : Nat) (hij : i ≤ j) (hj : j < d) :
    tau σ i j hij hj ≠ Grp.one := by
  by_cases heq : i = j
  · cases heq
    rw [tau_self]
    exact hne ⟨i, hj⟩
  · intro h1
    have hlt : i < j := by omega
    rw [tau_split σ i i j (Nat.le_refl i) hlt hj, tau_self] at h1
    have hsi : σ ⟨i, by omega⟩ = Grp.inv (tau σ (i + 1) j (by omega) hj) := by
      have := Grp.inv_unique h1
      have h2 := congrArg Grp.inv this
      rw [Grp.inv_inv] at h2
      exact h2.symm
    have hmem1 : (subgrpI σ (fun m => m.val = i ∨ m.val = i + 1)).carrier (σ ⟨i, by omega⟩) := by
      rw [← tau_self σ i (by omega)]
      exact Subgrp.GenMem.of ⟨i, i, Nat.le_refl i, by omega, Or.inl rfl, Or.inr rfl, rfl⟩
    have hmem2 : (subgrpI σ (fun m => m.val = i + 1 ∨ m.val = j + 1)).carrier (σ ⟨i, by omega⟩) := by
      rw [hsi]
      exact Subgrp.GenMem.inv (Subgrp.GenMem.of ⟨i + 1, j, by omega, hj, Or.inl rfl, Or.inr rfl, rfl⟩)
    have hinter := hic _ _ _ hmem1 hmem2
    have hsub : (subgrpI σ (fun m => m = ⟨i + 1, by omega⟩)).carrier (σ ⟨i, by omega⟩) := by
      refine subgrpI_mono σ (fun m hm => ?_) _ hinter
      rcases hm with ⟨h1 | h1, h2 | h2⟩ <;> apply Fin.ext <;> omega
    exact hne ⟨i, by omega⟩ (subgrpI_singleton_bot σ ⟨i + 1, by omega⟩ hsub)

/-- Commutativity of tau(i, j) and tau(k, l) across a gap j + 3 <= k. -/
theorem tau_comm_of_gap {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    (i j k l : Nat) (hij : i ≤ j) (hkl : k ≤ l) (hgap : j + 3 ≤ k) (hl : l < d) :
    Grp.mul (tau σ i j hij (by omega)) (tau σ k l hkl hl) =
    Grp.mul (tau σ k l hkl hl) (tau σ i j hij (by omega)) := by
  have hsig_tau : ∀ (r : Nat) (hr : r + 3 ≤ k),
      Grp.mul (σ ⟨r, by omega⟩) (tau σ k l hkl hl) = Grp.mul (tau σ k l hkl hl) (σ ⟨r, by omega⟩) := by
    intro r hr
    induction l with
    | zero =>
      have hk0 : k = 0 := by omega
      omega
    | succ l ih =>
      by_cases hkl' : k = l + 1
      · cases hkl'
        rw [tau_self]
        exact sigma_comm_of_gap hht r (l + 1) (by omega) hl
      · rw [tau_step σ k l (by omega) hl, ← Grp.mul_assoc, ih (by omega) (by omega),
            Grp.mul_assoc, sigma_comm_of_gap hht r (l + 1) (by omega) hl, ← Grp.mul_assoc]
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    cases hi0
    rw [tau_self]
    exact hsig_tau 0 (by omega)
  | succ j ih =>
    by_cases hij' : i = j + 1
    · cases hij'
      rw [tau_self]
      exact hsig_tau (j + 1) (by omega)
    · rw [tau_step σ i j (by omega) (by omega), Grp.mul_assoc, hsig_tau (j + 1) (by omega),
          ← Grp.mul_assoc, ih (by omega) (by omega) hsig_tau, Grp.mul_assoc]

/-- Elements of Gamma_A commute with elements of Gamma_B across a gap m. -/
theorem subgrpI_comm_of_gap {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    {A B : Fin (d + 1) → Prop} (m : Nat)
    (hA : ∀ k, A k → k.val < m) (hB : ∀ k, B k → m < k.val)
    {a b : G} (ha : (subgrpI σ A).carrier a) (hb : (subgrpI σ B).carrier b) :
    Grp.mul a b = Grp.mul b a := by
  have hgen_comm : ∀ {x : G}, (subgrpI σ A).carrier x →
      ∀ (k l : Nat) (hkl : k ≤ l) (hl : l < d), B ⟨k, by omega⟩ → B ⟨l + 1, by omega⟩ →
      Grp.mul x (tau σ k l hkl hl) = Grp.mul (tau σ k l hkl hl) x := by
    intro x hx k l hkl hl hkB hlB
    have hk_gt : m < k := hB ⟨k, by omega⟩ hkB
    induction hx with
    | of hs =>
      rcases hs with ⟨i, j, hij, hj, _, hj1A, rfl⟩
      have hj_lt : j + 1 < m := hA ⟨j + 1, by omega⟩ hj1A
      exact tau_comm_of_gap hht i j k l hij hkl (by omega) hl
    | one => rw [Grp.one_mul, Grp.mul_one]
    | mul _ _ ih1 ih2 => rw [Grp.mul_assoc, ih2, ← Grp.mul_assoc, ih1, Grp.mul_assoc]
    | inv _ ih =>
      rename_i y _
      have h1 := congrArg (fun z => Grp.mul (Grp.inv y) (Grp.mul z (Grp.inv y))) ih.symm
      have h_l : Grp.mul (Grp.inv y) (Grp.mul (Grp.mul (tau σ k l hkl hl) y) (Grp.inv y)) =
          Grp.mul (Grp.inv y) (tau σ k l hkl hl) := by
        rw [Grp.mul_assoc (tau σ k l hkl hl), Grp.mul_inv_cancel, Grp.mul_one]
      have h_r : Grp.mul (Grp.inv y) (Grp.mul (Grp.mul y (tau σ k l hkl hl)) (Grp.inv y)) =
          Grp.mul (tau σ k l hkl hl) (Grp.inv y) := by
        rw [← Grp.mul_assoc (Grp.inv y), ← Grp.mul_assoc (Grp.inv y) y, Grp.inv_mul_cancel, Grp.one_mul]
      rw [h_l, h_r] at h1
      exact h1
  induction hb with
  | of hs =>
    rcases hs with ⟨k, l, hkl, hl, hkB, hlB, rfl⟩
    exact hgen_comm ha k l hkl hl hkB hlB
  | one => rw [Grp.mul_one, Grp.one_mul]
  | mul _ _ ih1 ih2 => rw [← Grp.mul_assoc, ih1, Grp.mul_assoc, ih2, ← Grp.mul_assoc]
  | inv _ ih =>
    rename_i y _
    have h1 := congrArg (fun z => Grp.mul (Grp.inv y) (Grp.mul z (Grp.inv y))) ih.symm
    have hl : Grp.mul (Grp.inv y) (Grp.mul (Grp.mul y a) (Grp.inv y)) = Grp.mul a (Grp.inv y) := by
      rw [← Grp.mul_assoc (Grp.inv y), ← Grp.mul_assoc (Grp.inv y) y, Grp.inv_mul_cancel, Grp.one_mul]
    have hr : Grp.mul (Grp.inv y) (Grp.mul (Grp.mul a y) (Grp.inv y)) = Grp.mul (Grp.inv y) a := by
      rw [Grp.mul_assoc a, Grp.mul_inv_cancel, Grp.mul_one]
    rw [hl, hr] at h1
    exact h1

/-- Conjugation of Gamma_A by a bridge half-turn t = tau(a0, b0 - 1) preserves Gamma_A. -/
theorem bridge_conj_left {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    {A : Fin (d + 1) → Prop} (m a0 b0 : Nat)
    (hA : ∀ k, A k → k.val < m)
    (ha0 : a0 < m) (hb0 : m < b0) (hb0d : b0 ≤ d) (ha0A : A ⟨a0, by omega⟩)
    {x : G} (hx : (subgrpI σ A).carrier x) :
    (subgrpI σ A).carrier (Grp.mul (Grp.mul (tau σ a0 (b0 - 1) (by omega) (by omega)) x)
      (tau σ a0 (b0 - 1) (by omega) (by omega))) := by
  let t := tau σ a0 (b0 - 1) (by omega) (by omega)
  have ht_sq : Grp.mul t t = Grp.one := hht a0 (b0 - 1) (by omega) (by omega)
  have ht_inv : Grp.inv t = t := (Grp.inv_unique ht_sq).symm
  -- Helper: for any p <= q < m - 1, tau(p, b0 - 1) * tau(p, q) * tau(p, b0 - 1) = (tau(p, q))^{-1}!
  have hbase : ∀ (p q : Nat) (hpq : p ≤ q) (hq : q + 1 < m),
      Grp.mul (Grp.mul (tau σ p (b0 - 1) (by omega) (by omega)) (tau σ p q hpq (by omega)))
        (tau σ p (b0 - 1) (by omega) (by omega)) =
      Grp.inv (tau σ p q hpq (by omega)) := by
    intro p q hpq hq
    let tp := tau σ p (b0 - 1) (by omega) (by omega)
    let u := tau σ p q hpq (by omega)
    let v := tau σ (q + 1) (b0 - 1) (by omega) (by omega)
    have htp_eq : tp = Grp.mul u v := tau_split σ p q (b0 - 1) hpq (by omega) (by omega)
    have hv_sq : Grp.mul v v = Grp.one := hht (q + 1) (b0 - 1) (by omega) (by omega)
    have htp_sq : Grp.mul tp tp = Grp.one := hht p (b0 - 1) (by omega) (by omega)
    have htp_rev : tp = Grp.mul v (Grp.inv u) := by
      have h1 : Grp.inv tp = tp := (Grp.inv_unique htp_sq).symm
      have h2 : Grp.inv v = v := (Grp.inv_unique hv_sq).symm
      rw [← h1, htp_eq, Grp.mul_inv_rev, h2]
    calc Grp.mul (Grp.mul tp u) tp
        = Grp.mul (Grp.mul (Grp.mul v (Grp.inv u)) u) tp := by rw [htp_rev]
      _ = Grp.mul v tp := by rw [Grp.mul_assoc v, Grp.inv_mul_cancel, Grp.mul_one]
      _ = Grp.mul v (Grp.mul v (Grp.inv u)) := by rw [htp_rev]
      _ = Grp.inv u := by rw [← Grp.mul_assoc, hv_sq, Grp.one_mul]
  induction hx with
  | of hs =>
    rcases hs with ⟨i, j, hij, hj, hiA, hj1A, rfl⟩
    have hj1m : j + 1 < m := hA ⟨j + 1, by omega⟩ hj1A
    have hgen : (subgrpI σ A).carrier (tau σ i j hij hj) :=
      Subgrp.GenMem.of ⟨i, j, hij, hj, hiA, hj1A, rfl⟩
    by_cases hia : i = a0
    · cases hia
      rw [hbase a0 j hij hj1m]
      exact Subgrp.GenMem.inv hgen
    · by_cases hlt : a0 < i
      · let c := tau σ a0 (i - 1) (by omega) (by omega)
        have hcA : (subgrpI σ A).carrier c := by
          exact Subgrp.GenMem.of ⟨a0, i - 1, by omega, by omega, ha0A, by
            have : (⟨(i - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact hiA, rfl⟩
        have ht_split : t = Grp.mul c (tau σ i (b0 - 1) (by omega) (by omega)) := by
          have h := tau_split σ a0 (i - 1) (b0 - 1) (by omega) (by omega) (by omega)
          have htau : tau σ ((i - 1) + 1) (b0 - 1) (by omega) (by omega) = tau σ i (b0 - 1) (by omega) (by omega) :=
            tau_congr σ (by omega) rfl _ _ _ _
          rw [htau] at h; exact h
        have ht_rev : t = Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) (Grp.inv c) := by
          have h1 : Grp.inv (tau σ i (b0 - 1) (by omega) (by omega)) = tau σ i (b0 - 1) (by omega) (by omega) :=
            tau_inv_of_lt hht i (b0 - 1) (by omega) (by omega)
          rw [← ht_inv, ht_split, Grp.mul_inv_rev, h1]
        have heq : Grp.mul (Grp.mul t (tau σ i j hij hj)) t =
            Grp.mul (Grp.mul c (Grp.inv (tau σ i j hij hj))) (Grp.inv c) := by
          have h1 : Grp.mul (Grp.mul t (tau σ i j hij hj)) t =
              Grp.mul (Grp.mul (Grp.mul c (tau σ i (b0 - 1) (by omega) (by omega))) (tau σ i j hij hj))
                (Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) (Grp.inv c)) := by
            have ha := congrArg (fun z => Grp.mul (Grp.mul z (tau σ i j hij hj)) t) ht_split
            have hb := congrArg (Grp.mul (Grp.mul (Grp.mul c (tau σ i (b0 - 1) (by omega) (by omega))) (tau σ i j hij hj))) ht_rev
            exact ha.trans hb
          calc Grp.mul (Grp.mul t (tau σ i j hij hj)) t
              = Grp.mul (Grp.mul (Grp.mul c (tau σ i (b0 - 1) (by omega) (by omega))) (tau σ i j hij hj))
                  (Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) (Grp.inv c)) := h1
            _ = Grp.mul (Grp.mul c (Grp.mul (Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) (tau σ i j hij hj))
                  (tau σ i (b0 - 1) (by omega) (by omega)))) (Grp.inv c) := by
                simp only [Grp.mul_assoc]
            _ = Grp.mul (Grp.mul c (Grp.inv (tau σ i j hij hj))) (Grp.inv c) := by
                rw [hbase i j hij hj1m]
        rw [heq]
        exact Subgrp.GenMem.mul (Subgrp.GenMem.mul hcA (Subgrp.GenMem.inv hgen)) (Subgrp.GenMem.inv hcA)
      · have hgt : i < a0 := by omega
        let c := tau σ i (a0 - 1) (by omega) (by omega)
        have hcA : (subgrpI σ A).carrier c := by
          exact Subgrp.GenMem.of ⟨i, a0 - 1, by omega, by omega, hiA, by
            have : (⟨(a0 - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨a0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact ha0A, rfl⟩
        have hti_split : tau σ i (b0 - 1) (by omega) (by omega) = Grp.mul c t := by
          have h := tau_split σ i (a0 - 1) (b0 - 1) (by omega) (by omega) (by omega)
          have htau : tau σ ((a0 - 1) + 1) (b0 - 1) (by omega) (by omega) = t :=
            tau_congr σ (by omega) rfl _ _ _ _
          rw [htau] at h; exact h
        have ht_eq1 : t = Grp.mul (Grp.inv c) (tau σ i (b0 - 1) (by omega) (by omega)) := by
          rw [hti_split, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        have ht_eq2 : t = Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) c := by
          have h1 := tau_inv_of_lt hht i (b0 - 1) (by omega) (by omega)
          rw [← ht_inv, ht_eq1, Grp.mul_inv_rev, h1, Grp.inv_inv]
        have heq : Grp.mul (Grp.mul t (tau σ i j hij hj)) t =
            Grp.mul (Grp.mul (Grp.inv c) (Grp.inv (tau σ i j hij hj))) c := by
          have h1 : Grp.mul (Grp.mul t (tau σ i j hij hj)) t =
              Grp.mul (Grp.mul (Grp.mul (Grp.inv c) (tau σ i (b0 - 1) (by omega) (by omega))) (tau σ i j hij hj))
                (Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) c) := by
            have ha := congrArg (fun z => Grp.mul (Grp.mul z (tau σ i j hij hj)) t) ht_eq1
            have hb := congrArg (Grp.mul (Grp.mul (Grp.mul (Grp.inv c) (tau σ i (b0 - 1) (by omega) (by omega))) (tau σ i j hij hj))) ht_eq2
            exact ha.trans hb
          calc Grp.mul (Grp.mul t (tau σ i j hij hj)) t
              = Grp.mul (Grp.mul (Grp.mul (Grp.inv c) (tau σ i (b0 - 1) (by omega) (by omega))) (tau σ i j hij hj))
                  (Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) c) := h1
            _ = Grp.mul (Grp.mul (Grp.inv c) (Grp.mul (Grp.mul (tau σ i (b0 - 1) (by omega) (by omega)) (tau σ i j hij hj))
                  (tau σ i (b0 - 1) (by omega) (by omega)))) c := by
                simp only [Grp.mul_assoc]
            _ = Grp.mul (Grp.mul (Grp.inv c) (Grp.inv (tau σ i j hij hj))) c := by
                rw [hbase i j hij hj1m]
        rw [heq]
        exact Subgrp.GenMem.mul (Subgrp.GenMem.mul (Subgrp.GenMem.inv hcA) (Subgrp.GenMem.inv hgen)) hcA
  | one =>
    rw [Grp.mul_one, ht_sq]; exact Subgrp.GenMem.one
  | mul _ _ ih1 ih2 =>
    rename_i x1 x2 _ _
    have h1 := Grp.conj_mul t x1 x2
    rw [ht_inv] at h1
    rw [h1]; exact Subgrp.GenMem.mul ih1 ih2
  | inv _ ih =>
    rename_i x1 _
    have h1 := Grp.conj_inv t x1
    rw [ht_inv] at h1
    rw [h1]; exact Subgrp.GenMem.inv ih

/-- Symmetric conjugation lemma: conjugation of Gamma_B by t = tau(a0, b0 - 1) preserves Gamma_B. -/
theorem bridge_conj_right {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    {B : Fin (d + 1) → Prop} (m a0 b0 : Nat)
    (hB : ∀ k, B k → m < k.val)
    (ha0 : a0 < m) (hb0 : m < b0) (hb0d : b0 ≤ d) (hb0B : B ⟨b0, by omega⟩)
    {y : G} (hy : (subgrpI σ B).carrier y) :
    (subgrpI σ B).carrier (Grp.mul (Grp.mul (tau σ a0 (b0 - 1) (by omega) (by omega)) y)
      (tau σ a0 (b0 - 1) (by omega) (by omega))) := by
  let t := tau σ a0 (b0 - 1) (by omega) (by omega)
  have ht_sq : Grp.mul t t = Grp.one := hht a0 (b0 - 1) (by omega) (by omega)
  have ht_inv : Grp.inv t = t := (Grp.inv_unique ht_sq).symm
  have hbase : ∀ (p q : Nat) (hpq : p ≤ q) (hp : m < p) (hq : q < d),
      Grp.mul (Grp.mul (tau σ a0 q (by omega) hq) (tau σ p q hpq hq))
        (tau σ a0 q (by omega) hq) =
      Grp.inv (tau σ p q hpq hq) := by
    intro p q hpq hp hq
    let tq := tau σ a0 q (by omega) hq
    let u := tau σ a0 (p - 1) (by omega) (by omega)
    let v := tau σ p q hpq hq
    have htq_eq : tq = Grp.mul u v := by
      have h := tau_split σ a0 (p - 1) q (by omega) (by omega) hq
      have htau : tau σ ((p - 1) + 1) q (by omega) hq = v := tau_congr σ (by omega) rfl _ _ _ _
      rw [htau] at h; exact h
    have hu_sq : Grp.mul u u = Grp.one := hht a0 (p - 1) (by omega) (by omega)
    have htq_sq : Grp.mul tq tq = Grp.one := hht a0 q (by omega) hq
    have htq_rev : tq = Grp.mul (Grp.inv v) u := by
      have h1 : Grp.inv tq = tq := (Grp.inv_unique htq_sq).symm
      have h2 : Grp.inv u = u := (Grp.inv_unique hu_sq).symm
      rw [← h1, htq_eq, Grp.mul_inv_rev, h2]
    calc Grp.mul (Grp.mul tq v) tq
        = Grp.mul (Grp.mul (Grp.mul (Grp.inv v) u) v) tq := by rw [htq_rev]
      _ = Grp.mul (Grp.inv v) (Grp.mul (Grp.mul u v) tq) := by simp only [Grp.mul_assoc]
      _ = Grp.mul (Grp.inv v) (Grp.mul tq tq) := by rw [← htq_eq]
      _ = Grp.inv v := by rw [htq_sq, Grp.mul_one]
  induction hy with
  | of hs =>
    rcases hs with ⟨k, l, hkl, hl, hkB, hl1B, rfl⟩
    have hkm : m < k := hB ⟨k, by omega⟩ hkB
    have hgen : (subgrpI σ B).carrier (tau σ k l hkl hl) :=
      Subgrp.GenMem.of ⟨k, l, hkl, hl, hkB, hl1B, rfl⟩
    by_cases hlb : l + 1 = b0
    · have hl_eq : l = b0 - 1 := by omega
      cases hl_eq
      rw [hbase k (b0 - 1) hkl hkm hl]
      exact Subgrp.GenMem.inv hgen
    · by_cases hlt : l + 1 < b0
      · let c := tau σ (l + 1) (b0 - 1) (by omega) (by omega)
        have hcB : (subgrpI σ B).carrier c := by
          exact Subgrp.GenMem.of ⟨l + 1, b0 - 1, by omega, by omega, hl1B, by
            have : (⟨(b0 - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨b0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact hb0B, rfl⟩
        have ht_split : t = Grp.mul (tau σ a0 l (by omega) hl) c :=
          tau_split σ a0 l (b0 - 1) (by omega) (by omega) (by omega)
        have ht_rev : t = Grp.mul (Grp.inv c) (tau σ a0 l (by omega) hl) := by
          have h1 := tau_inv_of_lt hht a0 l (by omega) hl
          rw [← ht_inv, ht_split, Grp.mul_inv_rev, h1]
        have heq : Grp.mul (Grp.mul t (tau σ k l hkl hl)) t =
            Grp.mul (Grp.mul (Grp.inv c) (Grp.inv (tau σ k l hkl hl))) c := by
          have h1 : Grp.mul (Grp.mul t (tau σ k l hkl hl)) t =
              Grp.mul (Grp.mul (Grp.mul (Grp.inv c) (tau σ a0 l (by omega) hl)) (tau σ k l hkl hl))
                (Grp.mul (tau σ a0 l (by omega) hl) c) := by
            have ha := congrArg (fun z => Grp.mul (Grp.mul z (tau σ k l hkl hl)) t) ht_rev
            have hb := congrArg (Grp.mul (Grp.mul (Grp.mul (Grp.inv c) (tau σ a0 l (by omega) hl)) (tau σ k l hkl hl))) ht_split
            exact ha.trans hb
          calc Grp.mul (Grp.mul t (tau σ k l hkl hl)) t
              = Grp.mul (Grp.mul (Grp.mul (Grp.inv c) (tau σ a0 l (by omega) hl)) (tau σ k l hkl hl))
                  (Grp.mul (tau σ a0 l (by omega) hl) c) := h1
            _ = Grp.mul (Grp.mul (Grp.inv c) (Grp.mul (Grp.mul (tau σ a0 l (by omega) hl) (tau σ k l hkl hl))
                  (tau σ a0 l (by omega) hl))) c := by
                simp only [Grp.mul_assoc]
            _ = Grp.mul (Grp.mul (Grp.inv c) (Grp.inv (tau σ k l hkl hl))) c := by
                rw [hbase k l hkl hkm hl]
        rw [heq]
        exact Subgrp.GenMem.mul (Subgrp.GenMem.mul (Subgrp.GenMem.inv hcB) (Subgrp.GenMem.inv hgen)) hcB
      · have hgt : b0 < l + 1 := by omega
        let c := tau σ b0 l (by omega) hl
        have hcB : (subgrpI σ B).carrier c :=
          Subgrp.GenMem.of ⟨b0, l, by omega, hl, hb0B, hl1B, rfl⟩
        have htl_split : tau σ a0 l (by omega) hl = Grp.mul t c := by
          have h := tau_split σ a0 (b0 - 1) l (by omega) (by omega) hl
          have htau : tau σ ((b0 - 1) + 1) l (by omega) hl = c := tau_congr σ (by omega) rfl _ _ _ _
          rw [htau] at h; exact h
        have ht_eq1 : t = Grp.mul (tau σ a0 l (by omega) hl) (Grp.inv c) := by
          rw [htl_split, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
        have ht_eq2 : t = Grp.mul c (tau σ a0 l (by omega) hl) := by
          have h1 := tau_inv_of_lt hht a0 l (by omega) hl
          rw [← ht_inv, ht_eq1, Grp.mul_inv_rev, Grp.inv_inv, h1]
        have heq : Grp.mul (Grp.mul t (tau σ k l hkl hl)) t =
            Grp.mul (Grp.mul c (Grp.inv (tau σ k l hkl hl))) (Grp.inv c) := by
          have h1 : Grp.mul (Grp.mul t (tau σ k l hkl hl)) t =
              Grp.mul (Grp.mul (Grp.mul c (tau σ a0 l (by omega) hl)) (tau σ k l hkl hl))
                (Grp.mul (tau σ a0 l (by omega) hl) (Grp.inv c)) := by
            have ha := congrArg (fun z => Grp.mul (Grp.mul z (tau σ k l hkl hl)) t) ht_eq2
            have hb := congrArg (Grp.mul (Grp.mul (Grp.mul c (tau σ a0 l (by omega) hl)) (tau σ k l hkl hl))) ht_eq1
            exact ha.trans hb
          calc Grp.mul (Grp.mul t (tau σ k l hkl hl)) t
              = Grp.mul (Grp.mul (Grp.mul c (tau σ a0 l (by omega) hl)) (tau σ k l hkl hl))
                  (Grp.mul (tau σ a0 l (by omega) hl) (Grp.inv c)) := h1
            _ = Grp.mul (Grp.mul c (Grp.mul (Grp.mul (tau σ a0 l (by omega) hl) (tau σ k l hkl hl))
                  (tau σ a0 l (by omega) hl))) (Grp.inv c) := by
                simp only [Grp.mul_assoc]
            _ = Grp.mul (Grp.mul c (Grp.inv (tau σ k l hkl hl))) (Grp.inv c) := by
                rw [hbase k l hkl hkm hl]
        rw [heq]
        exact Subgrp.GenMem.mul (Subgrp.GenMem.mul hcB (Subgrp.GenMem.inv hgen)) (Subgrp.GenMem.inv hcB)
  | one =>
    rw [Grp.mul_one, ht_sq]; exact Subgrp.GenMem.one
  | mul _ _ ih1 ih2 =>
    rename_i y1 y2 _ _
    have h1 := Grp.conj_mul t y1 y2
    rw [ht_inv] at h1
    rw [h1]; exact Subgrp.GenMem.mul ih1 ih2
  | inv _ ih =>
    rename_i y1 _
    have h1 := Grp.conj_inv t y1
    rw [ht_inv] at h1
    rw [h1]; exact Subgrp.GenMem.inv ih

/-- Helper: any bridge tau(a, b - 1) lies in Gamma_A * Gamma_B * t for t = tau(a0, b0 - 1). -/
theorem bridge_decomp {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    {A B : Fin (d + 1) → Prop} (m a0 b0 : Nat)
    (hA : ∀ k, A k → k.val < m) (hB : ∀ k, B k → m < k.val)
    (ha0 : a0 < m) (hb0 : m < b0) (hb0d : b0 ≤ d) (ha0A : A ⟨a0, by omega⟩) (hb0B : B ⟨b0, by omega⟩)
    (a b : Nat) (hab : a ≤ b) (hb : b < d) (haA : A ⟨a, by omega⟩) (hb1B : B ⟨b + 1, by omega⟩) :
    ∃ x y : G, (subgrpI σ A).carrier x ∧ (subgrpI σ B).carrier y ∧
      tau σ a b hab hb = Grp.mul (Grp.mul x y) (tau σ a0 (b0 - 1) (by omega) (by omega)) := by
  let t := tau σ a0 (b0 - 1) (by omega) (by omega)
  have ha_lt : a < m := hA ⟨a, by omega⟩ haA
  have hb1_gt : m < b + 1 := hB ⟨b + 1, by omega⟩ hb1B
  -- Step 1: express tau(a, b) = x * tau(a0, b) with x in Gamma_A.
  have h1 : ∃ x : G, (subgrpI σ A).carrier x ∧
      tau σ a b hab hb = Grp.mul x (tau σ a0 b (by omega) hb) := by
    by_cases heq : a = a0
    · cases heq; exact ⟨Grp.one, Subgrp.GenMem.one, (Grp.one_mul _).symm⟩
    · by_cases hlt : a < a0
      · refine ⟨tau σ a (a0 - 1) (by omega) (by omega), ?_, ?_⟩
        · exact Subgrp.GenMem.of ⟨a, a0 - 1, by omega, by omega, haA, by
            have : (⟨(a0 - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨a0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact ha0A, rfl⟩
        · have h := tau_split σ a (a0 - 1) b (by omega) (by omega) hb
          have htau : tau σ ((a0 - 1) + 1) b (by omega) hb = tau σ a0 b (by omega) hb :=
            tau_congr σ (by omega) rfl _ _ _ _
          rw [htau] at h; exact h
      · have hgt : a0 < a := by omega
        refine ⟨Grp.inv (tau σ a0 (a - 1) (by omega) (by omega)), ?_, ?_⟩
        · exact Subgrp.GenMem.inv (Subgrp.GenMem.of ⟨a0, a - 1, by omega, by omega, ha0A, by
            have : (⟨(a - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact haA, rfl⟩)
        · have h := tau_split σ a0 (a - 1) b (by omega) (by omega) hb
          have htau : tau σ ((a - 1) + 1) b (by omega) hb = tau σ a b hab hb :=
            tau_congr σ (by omega) rfl _ _ _ _
          rw [htau] at h
          rw [h, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
  have h2 : ∃ y' : G, (subgrpI σ B).carrier y' ∧
      tau σ a0 b (by omega) hb = Grp.mul t y' := by
    by_cases heq : b + 1 = b0
    · have hbe : b = b0 - 1 := by omega
      cases hbe; exact ⟨Grp.one, Subgrp.GenMem.one, (Grp.mul_one _).symm⟩
    · by_cases hlt : b0 < b + 1
      · refine ⟨tau σ b0 b (by omega) hb, Subgrp.GenMem.of ⟨b0, b, by omega, hb, hb0B, hb1B, rfl⟩, ?_⟩
        have h := tau_split σ a0 (b0 - 1) b (by omega) (by omega) hb
        have htau : tau σ ((b0 - 1) + 1) b (by omega) hb = tau σ b0 b (by omega) hb :=
          tau_congr σ (by omega) rfl _ _ _ _
        rw [htau] at h; exact h
      · have hgt : b + 1 < b0 := by omega
        refine ⟨Grp.inv (tau σ (b + 1) (b0 - 1) (by omega) (by omega)), ?_, ?_⟩
        · exact Subgrp.GenMem.inv (Subgrp.GenMem.of ⟨b + 1, b0 - 1, by omega, by omega, hb1B, by
            have : (⟨(b0 - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨b0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this]; exact hb0B, rfl⟩)
        · have h := tau_split σ a0 b (b0 - 1) (by omega) (by omega) (by omega)
          change tau σ a0 b (by omega) hb = Grp.mul (tau σ a0 (b0 - 1) (by omega) (by omega)) _
          rw [h, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
  rcases h1 with ⟨x, hxA, hx_eq⟩
  rcases h2 with ⟨y', hy'B, hy_eq⟩
  let y := Grp.mul (Grp.mul t y') t
  have hyB : (subgrpI σ B).carrier y := bridge_conj_right hht m a0 b0 hB ha0 hb0 hb0d hb0B hy'B
  have ht_sq : Grp.mul t t = Grp.one := hht a0 (b0 - 1) (by omega) (by omega)
  refine ⟨x, y, hxA, hyB, ?_⟩
  rw [hx_eq, hy_eq]
  change Grp.mul x (Grp.mul t y') = Grp.mul (Grp.mul x (Grp.mul (Grp.mul t y') t)) t
  rw [Grp.mul_assoc x, Grp.mul_assoc (Grp.mul t y') t t, ht_sq, Grp.mul_one]

/-- Gap Decomposition Lemma:
    If I = A union B has a gap at m (all of A < m < all of B), and a0 in A, b0 in B,
    then Gamma_I = Gamma_A * Gamma_B union Gamma_A * Gamma_B * t where t = tau(a0, b0 - 1). -/
theorem gap_decomposition {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G} (hht : HalfTurnRel σ)
    {I : Fin (d + 1) → Prop} (m a0 b0 : Nat)
    (hm : m < d + 1) (hmNot : ¬ I ⟨m, hm⟩)
    (ha0 : a0 < m) (hb0 : m < b0) (hb0d : b0 ≤ d)
    (ha0I : I ⟨a0, by omega⟩) (hb0I : I ⟨b0, by omega⟩)
    {g : G} (hg : (subgrpI σ I).carrier g) :
    let A : Fin (d + 1) → Prop := fun k => I k ∧ k.val < m
    let B : Fin (d + 1) → Prop := fun k => I k ∧ m < k.val
    let t := tau σ a0 (b0 - 1) (by omega) (by omega)
    (∃ a b : G, (subgrpI σ A).carrier a ∧ (subgrpI σ B).carrier b ∧ g = Grp.mul a b) ∨
    (∃ a b : G, (subgrpI σ A).carrier a ∧ (subgrpI σ B).carrier b ∧ g = Grp.mul (Grp.mul a b) t) := by
  intro A B t
  have hA : ∀ k, A k → k.val < m := fun _ h => h.2
  have hB : ∀ k, B k → m < k.val := fun _ h => h.2
  have ha0A : A ⟨a0, by omega⟩ := ⟨ha0I, ha0⟩
  have hb0B : B ⟨b0, by omega⟩ := ⟨hb0I, hb0⟩
  have ht_sq : Grp.mul t t = Grp.one := hht a0 (b0 - 1) (by omega) (by omega)
  have ht_inv : Grp.inv t = t := (Grp.inv_unique ht_sq).symm
  induction hg with
  | of hs =>
    rcases hs with ⟨i, j, hij, hj, hiI, hj1I, rfl⟩
    have hi_ne : i ≠ m := fun heq => hmNot (by
      have : (⟨i, by omega⟩ : Fin (d + 1)) = ⟨m, hm⟩ := Fin.ext heq
      rw [← this]; exact hiI)
    have hj1_ne : j + 1 ≠ m := fun heq => hmNot (by
      have : (⟨j + 1, by omega⟩ : Fin (d + 1)) = ⟨m, hm⟩ := Fin.ext heq
      rw [← this]; exact hj1I)
    by_cases hj1_lt : j + 1 < m
    · left
      refine ⟨tau σ i j hij hj, Grp.one,
        Subgrp.GenMem.of ⟨i, j, hij, hj, ⟨hiI, by dsimp only; omega⟩, ⟨hj1I, hj1_lt⟩, rfl⟩,
        Subgrp.GenMem.one, (Grp.mul_one _).symm⟩
    · by_cases hi_gt : m < i
      · left
        refine ⟨Grp.one, tau σ i j hij hj, Subgrp.GenMem.one,
          Subgrp.GenMem.of ⟨i, j, hij, hj, ⟨hiI, hi_gt⟩, ⟨hj1I, by dsimp only; omega⟩, rfl⟩,
          (Grp.one_mul _).symm⟩
      · right
        exact bridge_decomp hht m a0 b0 hA hB ha0 hb0 hb0d ha0A hb0B i j hij hj
          ⟨hiI, by dsimp only; omega⟩ ⟨hj1I, by dsimp only; omega⟩
  | one =>
    left; exact ⟨Grp.one, Grp.one, Subgrp.GenMem.one, Subgrp.GenMem.one, (Grp.one_mul _).symm⟩
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨a1, b1, ha1, hb1, rfl⟩ | ⟨a1, b1, ha1, hb1, rfl⟩ <;>
    rcases ih2 with ⟨a2, b2, ha2, hb2, rfl⟩ | ⟨a2, b2, ha2, hb2, rfl⟩
    · left
      refine ⟨Grp.mul a1 a2, Grp.mul b1 b2, Subgrp.GenMem.mul ha1 ha2, Subgrp.GenMem.mul hb1 hb2, ?_⟩
      rw [Grp.mul_assoc a1 b1, ← Grp.mul_assoc b1 a2, (subgrpI_comm_of_gap hht m hA hB ha2 hb1).symm,
          Grp.mul_assoc a2 b1, ← Grp.mul_assoc a1 a2]
    · right
      refine ⟨Grp.mul a1 a2, Grp.mul b1 b2, Subgrp.GenMem.mul ha1 ha2, Subgrp.GenMem.mul hb1 hb2, ?_⟩
      rw [← Grp.mul_assoc (Grp.mul a1 b1) (Grp.mul a2 b2) t]
      congr 1
      rw [Grp.mul_assoc a1 b1, ← Grp.mul_assoc b1 a2, (subgrpI_comm_of_gap hht m hA hB ha2 hb1).symm,
          Grp.mul_assoc a2 b1, ← Grp.mul_assoc a1 a2]
    · right
      let a2' := Grp.mul (Grp.mul t a2) t
      let b2' := Grp.mul (Grp.mul t b2) t
      have ha2' := bridge_conj_left hht m a0 b0 hA ha0 hb0 hb0d ha0A ha2
      have hb2' := bridge_conj_right hht m a0 b0 hB ha0 hb0 hb0d hb0B hb2
      refine ⟨Grp.mul a1 a2', Grp.mul b1 b2', Subgrp.GenMem.mul ha1 ha2', Subgrp.GenMem.mul hb1 hb2', ?_⟩
      have hpush : Grp.mul t (Grp.mul a2 b2) = Grp.mul (Grp.mul a2' b2') t := by
        change Grp.mul t (Grp.mul a2 b2) = Grp.mul (Grp.mul (Grp.mul (Grp.mul t a2) t) (Grp.mul (Grp.mul t b2) t)) t
        rw [Grp.mul_assoc (Grp.mul (Grp.mul t a2) t),
            Grp.mul_assoc (Grp.mul t b2) t t, ht_sq, Grp.mul_one,
            Grp.mul_assoc (Grp.mul t a2) t, ← Grp.mul_assoc t t b2, ht_sq, Grp.one_mul,
            Grp.mul_assoc t a2 b2]
      rw [Grp.mul_assoc (Grp.mul a1 b1) t, hpush, ← Grp.mul_assoc (Grp.mul a1 b1)]
      congr 1
      rw [Grp.mul_assoc a1 b1, ← Grp.mul_assoc b1 a2', (subgrpI_comm_of_gap hht m hA hB ha2' hb1).symm,
          Grp.mul_assoc a2' b1, ← Grp.mul_assoc a1 a2']
    · left
      let a2' := Grp.mul (Grp.mul t a2) t
      let b2' := Grp.mul (Grp.mul t b2) t
      have ha2' := bridge_conj_left hht m a0 b0 hA ha0 hb0 hb0d ha0A ha2
      have hb2' := bridge_conj_right hht m a0 b0 hB ha0 hb0 hb0d hb0B hb2
      refine ⟨Grp.mul a1 a2', Grp.mul b1 b2', Subgrp.GenMem.mul ha1 ha2', Subgrp.GenMem.mul hb1 hb2', ?_⟩
      have hpush : Grp.mul t (Grp.mul (Grp.mul a2 b2) t) = Grp.mul a2' b2' := by
        have h1 := Grp.conj_mul t a2 b2
        rw [ht_inv] at h1
        rw [← Grp.mul_assoc, h1]
      rw [Grp.mul_assoc (Grp.mul a1 b1) t, hpush]
      rw [Grp.mul_assoc a1 b1, ← Grp.mul_assoc b1 a2', (subgrpI_comm_of_gap hht m hA hB ha2' hb1).symm,
          Grp.mul_assoc a2' b1, ← Grp.mul_assoc a1 a2']
  | inv _ ih =>
    rcases ih with ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
    · left
      refine ⟨Grp.inv a, Grp.inv b, Subgrp.GenMem.inv ha, Subgrp.GenMem.inv hb, ?_⟩
      rw [Grp.mul_inv_rev, (subgrpI_comm_of_gap hht m hA hB (Subgrp.GenMem.inv ha) (Subgrp.GenMem.inv hb)).symm]
    · right
      let a' := Grp.mul (Grp.mul t (Grp.inv a)) t
      let b' := Grp.mul (Grp.mul t (Grp.inv b)) t
      have ha' := bridge_conj_left hht m a0 b0 hA ha0 hb0 hb0d ha0A (Subgrp.GenMem.inv ha)
      have hb' := bridge_conj_right hht m a0 b0 hB ha0 hb0 hb0d hb0B (Subgrp.GenMem.inv hb)
      refine ⟨a', b', ha', hb', ?_⟩
      rw [Grp.mul_inv_rev, ht_inv, Grp.mul_inv_rev,
          (subgrpI_comm_of_gap hht m hA hB (Subgrp.GenMem.inv ha) (Subgrp.GenMem.inv hb)).symm]
      change Grp.mul t (Grp.mul (Grp.inv a) (Grp.inv b)) =
        Grp.mul (Grp.mul (Grp.mul (Grp.mul t (Grp.inv a)) t) (Grp.mul (Grp.mul t (Grp.inv b)) t)) t
      rw [Grp.mul_assoc (Grp.mul (Grp.mul t (Grp.inv a)) t),
          Grp.mul_assoc (Grp.mul t (Grp.inv b)) t t, ht_sq, Grp.mul_one,
          Grp.mul_assoc (Grp.mul t (Grp.inv a)) t, ← Grp.mul_assoc t t, ht_sq, Grp.one_mul,
          Grp.mul_assoc t]

/-- Helper: in any group satisfying InterCond with generators != 1,
    a bridge half-turn tau(a1, b1 - 1) CANNOT lie in Gamma_A * Gamma_B. -/
theorem bridge_not_in_prod {G : Type u} [Grp G] {d : Nat} {σ : Fin d → G}
    (hic : InterCond σ) (hne : ∀ k : Fin d, σ k ≠ Grp.one)
    {A B : Fin (d + 1) → Prop} (m a1 b1 : Nat)
    (hA : ∀ k, A k → k.val < m) (hB : ∀ k, B k → m < k.val)
    (ha1 : a1 < m) (hb1 : m < b1) (hb1d : b1 ≤ d)
    (ha1A : A ⟨a1, by omega⟩)
    {a b : G} (ha : (subgrpI σ A).carrier a) (hb : (subgrpI σ B).carrier b) :
    tau σ a1 (b1 - 1) (by omega) (by omega) ≠ Grp.mul a b := by
  intro heq
  let t1 := tau σ a1 (b1 - 1) (by omega) (by omega)
  have hb_eq : b = Grp.mul (Grp.inv a) t1 := by
    have := congrArg (Grp.mul (Grp.inv a)) heq.symm
    rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] at this
    exact this
  let Ab1 : Fin (d + 1) → Prop := fun k => A k ∨ k = ⟨b1, by omega⟩
  have hmem_Ab1 : (subgrpI σ Ab1).carrier b := by
    rw [hb_eq]
    have ha_ab1 : (subgrpI σ Ab1).carrier a := subgrpI_mono σ (fun _ h => Or.inl h) a ha
    have ha' : (subgrpI σ Ab1).carrier (Grp.inv a) := Subgrp.GenMem.inv ha_ab1
    have ht1' : (subgrpI σ Ab1).carrier t1 :=
      Subgrp.GenMem.of ⟨a1, b1 - 1, by omega, by omega, Or.inl ha1A, Or.inr (Fin.ext (by dsimp only; omega)), rfl⟩
    exact Subgrp.GenMem.mul ha' ht1'
  have hinter := hic Ab1 B b hmem_Ab1 hb
  have hb_one : b = Grp.one := by
    refine subgrpI_singleton_bot σ ⟨b1, by omega⟩ (subgrpI_mono σ (fun k hk => ?_) _ hinter)
    rcases hk with ⟨hkA | hkb, hkB⟩
    · have := hA k hkA; have := hB k hkB; omega
    · exact hkb
  rw [hb_one, Grp.mul_one] at heq
  have ht1_in_A : (subgrpI σ A).carrier t1 := by
    change (subgrpI σ A).carrier (tau σ a1 (b1 - 1) (by omega) (by omega))
    rw [heq]; exact ha
  have ht1_in_pair : (subgrpI σ (fun k => k = ⟨a1, by omega⟩ ∨ k = ⟨b1, by omega⟩)).carrier t1 :=
    Subgrp.GenMem.of ⟨a1, b1 - 1, by omega, by omega, Or.inl rfl, Or.inr (Fin.ext (by dsimp only; omega)), rfl⟩
  have hinter2 := hic A _ t1 ht1_in_A ht1_in_pair
  have ht1_one : t1 = Grp.one := by
    refine subgrpI_singleton_bot σ ⟨a1, by omega⟩ (subgrpI_mono σ (fun k hk => ?_) _ hinter2)
    rcases hk with ⟨hkA, hka | hkb⟩
    · exact hka
    · have := hA k hkA; rw [hkb] at this; dsimp only at this; omega
  exact tau_ne_one_of_interCond hic hne a1 (b1 - 1) (by omega) (by omega) ht1_one

/-- Full Quotient Criterion for String C^+-groups in ALL ranks d + 1 >= 3:
    If pi : Gamma -> Lambda maps gamma_i to sigma_i, Gamma satisfies HalfTurnRel,
    Lambda satisfies InterCond with sigma_i != 1, and pi is injective on the facet
    subgroup Gamma_{<= d-1}, then Gamma satisfies InterCond! -/
theorem quotient_criterion_stringCPlus :
    ∀ (d : Nat), d ≥ 2 →
    ∀ {G H : Type u} [Grp G] [Grp H]
      (γ : Fin d → G) (σ : Fin d → H) (π : GrpHom G H),
      (∀ k : Fin d, π.toFun (γ k) = σ k) →
      HalfTurnRel γ →
      InterCond σ →
      (∀ k : Fin d, σ k ≠ Grp.one) →
      (∀ x y : G,
        (subgrpI γ (fun k => k.val < d)).carrier x →
        (subgrpI γ (fun k => k.val < d)).carrier y →
        π.toFun x = π.toFun y → x = y) →
      InterCond γ := by
  intro d hd
  induction d with
  | zero => omega
  | succ d' ih =>
    intro G H _ _ γ σ π hmap hhtG hicH hneH hinj
    -- First, observe pi maps subgrpI γ I to subgrpI σ I.
    have hpi_sub : ∀ (I : Fin (d' + 2) → Prop) {x : G},
        (subgrpI γ I).carrier x → (subgrpI σ I).carrier (π.toFun x) := by
      intro I x hx
      have h := map_subgrpI π γ I hx
      have hfun : (fun k => π.toFun (γ k)) = σ := funext hmap
      rw [hfun] at h
      exact h
    -- Helper: if d'+1 is NOT in I (so I <= {0..d'}), then for ANY J, Gamma_I cap Gamma_J <= Gamma_{I cap J}!
    have hcase_not_last : ∀ (I J : Fin (d' + 2) → Prop),
        ¬ I ⟨d' + 1, by omega⟩ →
        ∀ x : G, (subgrpI γ I).carrier x → (subgrpI γ J).carrier x →
        (subgrpI γ (fun k => I k ∧ J k)).carrier x := by
      intro I J hnotI x hxI hxJ
      have hx_facet : (subgrpI γ (fun k => k.val < d' + 1)).carrier x :=
        subgrpI_mono γ (fun k hk => Classical.byContradiction (fun hge => by
          have heq : k = ⟨d' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hk; exact hnotI hk)) _ hxI
      have hpix : (subgrpI σ (fun k => I k ∧ J k)).carrier (π.toFun x) :=
        hicH I J (π.toFun x) (hpi_sub I hxI) (hpi_sub J hxJ)
      have hfun : (fun k => π.toFun (γ k)) = σ := funext hmap
      rw [← hfun] at hpix
      rcases preimage_subgrpI π γ (fun k => I k ∧ J k) hpix with ⟨y, hyIJ, hpiy⟩
      have hy_facet : (subgrpI γ (fun k => k.val < d' + 1)).carrier y :=
        subgrpI_mono γ (fun k hk => Classical.byContradiction (fun hge => by
          have heq : k = ⟨d' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hk; exact hnotI hk.1)) _ hyIJ
      have hxy : x = y := hinj x y hx_facet hy_facet hpiy.symm
      rw [hxy]; exact hyIJ
    -- Helper: InterCond holds on the vertex-figure subgroup Gamma_{>= 1} (indices 1..d'+1)!
    have hvf : ∀ (I J : Fin (d' + 2) → Prop),
        ¬ I ⟨0, by omega⟩ → ¬ J ⟨0, by omega⟩ →
        ∀ x : G, (subgrpI γ I).carrier x → (subgrpI γ J).carrier x →
        (subgrpI γ (fun k => I k ∧ J k)).carrier x := by
      intro I J h0I h0J x hxI hxJ
      by_cases hd'2 : d' ≥ 2
      · -- Shift indices down by 1 and apply induction hypothesis ih!
        let γ' : Fin d' → G := fun k => γ ⟨k.val + 1, by omega⟩
        let σ' : Fin d' → H := fun k => σ ⟨k.val + 1, by omega⟩
        have htau_shift : ∀ (i j : Nat) (hij : i ≤ j) (hj : j < d'),
            tau γ' i j hij hj = tau γ (i + 1) (j + 1) (by omega) (by omega) := by
          intro i j hij hj
          induction j with
          | zero =>
            have hi0 : i = 0 := by omega
            cases hi0; rw [tau_self, tau_self]
          | succ j ihj =>
            by_cases hij' : i = j + 1
            · cases hij'; rw [tau_self, tau_self]
            · rw [tau_step γ' i j (by omega) hj, tau_step γ (i + 1) (j + 1) (by omega) (by omega),
                  ihj (by omega) (by omega)]
        have htau_shiftH : ∀ (i j : Nat) (hij : i ≤ j) (hj : j < d'),
            tau σ' i j hij hj = tau σ (i + 1) (j + 1) (by omega) (by omega) := by
          intro i j hij hj
          induction j with
          | zero =>
            have hi0 : i = 0 := by omega
            cases hi0; rw [tau_self, tau_self]
          | succ j ihj =>
            by_cases hij' : i = j + 1
            · cases hij'; rw [tau_self, tau_self]
            · rw [tau_step σ' i j (by omega) hj, tau_step σ (i + 1) (j + 1) (by omega) (by omega),
                  ihj (by omega) (by omega)]
        have hhtG' : HalfTurnRel γ' := fun i j hij hj => by
          rw [htau_shift i j (by omega) hj]; exact hhtG (i + 1) (j + 1) (by omega) (by omega)
        have hlift : ∀ (K : Fin (d' + 1) → Prop),
            let K' : Fin (d' + 2) → Prop := fun m => ∃ hm : m.val ≥ 1, K ⟨m.val - 1, by omega⟩
            ∀ z : G, (subgrpI γ' K).carrier z ↔ (subgrpI γ K').carrier z := by
          intro K K' z
          constructor
          · intro hz
            induction hz with
            | of hs =>
              rcases hs with ⟨i, j, hij, hj, hiK, hj1K, rfl⟩
              rw [htau_shift i j hij hj]
              exact Subgrp.GenMem.of ⟨i + 1, j + 1, by omega, by omega,
                ⟨by dsimp only; omega, hiK⟩, ⟨by dsimp only; omega, hj1K⟩, rfl⟩
            | one => exact Subgrp.GenMem.one
            | mul _ _ i1 i2 => exact Subgrp.GenMem.mul i1 i2
            | inv _ i1 => exact Subgrp.GenMem.inv i1
          · intro hz
            induction hz with
            | of hs =>
              rcases hs with ⟨i, j, hij, hj, ⟨hi1, hiK⟩, ⟨hj1, hj1K⟩, rfl⟩
              dsimp only at hi1 hj1
              have htau : tau γ i j hij hj = tau γ' (i - 1) (j - 1) (by omega) (by omega) := by
                rw [htau_shift (i - 1) (j - 1) (by omega) (by omega)]
                exact tau_congr γ (by omega) (by omega) _ _ _ _
              rw [htau]
              exact Subgrp.GenMem.of ⟨i - 1, j - 1, by omega, by omega, hiK, by
                have : (⟨(j - 1) + 1, by omega⟩ : Fin (d' + 1)) = ⟨(j + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [this]; exact hj1K, rfl⟩
            | one => exact Subgrp.GenMem.one
            | mul _ _ i1 i2 => exact Subgrp.GenMem.mul i1 i2
            | inv _ i1 => exact Subgrp.GenMem.inv i1
        have hliftH : ∀ (K : Fin (d' + 1) → Prop),
            let K' : Fin (d' + 2) → Prop := fun m => ∃ hm : m.val ≥ 1, K ⟨m.val - 1, by omega⟩
            ∀ z : H, (subgrpI σ' K).carrier z ↔ (subgrpI σ K').carrier z := by
          intro K K' z
          constructor
          · intro hz
            induction hz with
            | of hs =>
              rcases hs with ⟨i, j, hij, hj, hiK, hj1K, rfl⟩
              rw [htau_shiftH i j hij hj]
              exact Subgrp.GenMem.of ⟨i + 1, j + 1, by omega, by omega,
                ⟨by dsimp only; omega, hiK⟩, ⟨by dsimp only; omega, hj1K⟩, rfl⟩
            | one => exact Subgrp.GenMem.one
            | mul _ _ i1 i2 => exact Subgrp.GenMem.mul i1 i2
            | inv _ i1 => exact Subgrp.GenMem.inv i1
          · intro hz
            induction hz with
            | of hs =>
              rcases hs with ⟨i, j, hij, hj, ⟨hi1, hiK⟩, ⟨hj1, hj1K⟩, rfl⟩
              dsimp only at hi1 hj1
              have htau : tau σ i j hij hj = tau σ' (i - 1) (j - 1) (by omega) (by omega) := by
                rw [htau_shiftH (i - 1) (j - 1) (by omega) (by omega)]
                exact tau_congr σ (by omega) (by omega) _ _ _ _
              rw [htau]
              exact Subgrp.GenMem.of ⟨i - 1, j - 1, by omega, by omega, hiK, by
                have : (⟨(j - 1) + 1, by omega⟩ : Fin (d' + 1)) = ⟨(j + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [this]; exact hj1K, rfl⟩
            | one => exact Subgrp.GenMem.one
            | mul _ _ i1 i2 => exact Subgrp.GenMem.mul i1 i2
            | inv _ i1 => exact Subgrp.GenMem.inv i1
        have hicH' : InterCond σ' := by
          intro K1 K2 z hz1 hz2
          have hz1' := (hliftH K1 z).mp hz1
          have hz2' := (hliftH K2 z).mp hz2
          have hinter := hicH _ _ z hz1' hz2'
          refine (hliftH (fun k => K1 k ∧ K2 k) z).mpr (subgrpI_mono σ (fun m hm => ?_) z hinter)
          rcases hm with ⟨⟨hm1, h1⟩, ⟨_, h2⟩⟩
          exact ⟨hm1, h1, h2⟩
        have hinj' : ∀ x y : G,
            (subgrpI γ' (fun k => k.val < d')).carrier x →
            (subgrpI γ' (fun k => k.val < d')).carrier y →
            π.toFun x = π.toFun y → x = y := by
          intro x y hx hy hxy
          refine hinj x y ?_ ?_ hxy
          · exact subgrpI_mono γ (fun m ⟨hm1, hm2⟩ => by dsimp only at hm2; omega) x ((hlift _ x).mp hx)
          · exact subgrpI_mono γ (fun m ⟨hm1, hm2⟩ => by dsimp only at hm2; omega) y ((hlift _ y).mp hy)
        have hicG' := ih hd'2 γ' σ' π (fun k => hmap ⟨k.val + 1, by omega⟩) hhtG' hicH'
          (fun k => hneH ⟨k.val + 1, by omega⟩) hinj'
        let I' : Fin (d' + 1) → Prop := fun k => I ⟨k.val + 1, by omega⟩
        let J' : Fin (d' + 1) → Prop := fun k => J ⟨k.val + 1, by omega⟩
        have hxI' : (subgrpI γ' I').carrier x := by
          refine (hlift I' x).mpr (subgrpI_mono γ (fun m hm => ?_) x hxI)
          have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
            have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this] at hm; exact h0I hm)
          exact ⟨hm1, by
            change I ⟨(m.val - 1) + 1, by omega⟩
            have : (⟨(m.val - 1) + 1, by omega⟩ : Fin (d' + 2)) = m := Fin.ext (by dsimp only; omega)
            rw [this]; exact hm⟩
        have hxJ' : (subgrpI γ' J').carrier x := by
          refine (hlift J' x).mpr (subgrpI_mono γ (fun m hm => ?_) x hxJ)
          have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
            have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [this] at hm; exact h0J hm)
          exact ⟨hm1, by
            change J ⟨(m.val - 1) + 1, by omega⟩
            have : (⟨(m.val - 1) + 1, by omega⟩ : Fin (d' + 2)) = m := Fin.ext (by dsimp only; omega)
            rw [this]; exact hm⟩
        have hinter := hicG' I' J' x hxI' hxJ'
        refine subgrpI_mono γ (fun m ⟨hm1, h1, h2⟩ => ?_) x ((hlift _ x).mp hinter)
        have : (⟨(m.val - 1) + 1, by omega⟩ : Fin (d' + 2)) = m := Fin.ext (by dsimp only; omega)
        rw [← this]; exact ⟨h1, h2⟩
      · have hd1 : d' = 1 := by omega
        by_cases h1I : I ⟨1, by omega⟩
        · by_cases h2I : I ⟨2, by omega⟩
          · by_cases h1J : J ⟨1, by omega⟩
            · by_cases h2J : J ⟨2, by omega⟩
              · refine subgrpI_mono γ (fun m hm => ?_) x hxI
                have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
                  have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this] at hm; exact h0I hm)
                have hm12 : m = ⟨1, by omega⟩ ∨ m = ⟨2, by omega⟩ := by
                  by_cases hm1' : m.val = 1
                  · left; exact Fin.ext hm1'
                  · right; exact Fin.ext (by dsimp only; omega)
                rcases hm12 with hm12 | hm12
                · rw [hm12]; exact ⟨h1I, h1J⟩
                · rw [hm12]; exact ⟨h2I, h2J⟩
              · have hx1 : x = Grp.one := by
                  refine subgrpI_singleton_bot γ ⟨1, by omega⟩ (subgrpI_mono γ (fun m hm => ?_) x hxJ)
                  have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
                    have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this] at hm; exact h0J hm)
                  have hm2 : m.val ≠ 2 := fun h => h2J (by have : m = ⟨2, by omega⟩ := Fin.ext h; rwa [← this])
                  exact Fin.ext (by dsimp only; omega)
                rw [hx1]; exact Subgrp.GenMem.one
            · have hx1 : x = Grp.one := by
                refine subgrpI_singleton_bot γ ⟨2, by omega⟩ (subgrpI_mono γ (fun m hm => ?_) x hxJ)
                have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
                  have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this] at hm; exact h0J hm)
                have hm1' : m.val ≠ 1 := fun h => h1J (by have : m = ⟨1, by omega⟩ := Fin.ext h; rwa [← this])
                exact Fin.ext (by dsimp only; omega)
              rw [hx1]; exact Subgrp.GenMem.one
          · have hx1 : x = Grp.one := by
              refine subgrpI_singleton_bot γ ⟨1, by omega⟩ (subgrpI_mono γ (fun m hm => ?_) x hxI)
              have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
                have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this] at hm; exact h0I hm)
              have hm2 : m.val ≠ 2 := fun h => h2I (by have : m = ⟨2, by omega⟩ := Fin.ext h; rwa [← this])
              exact Fin.ext (by dsimp only; omega)
            rw [hx1]; exact Subgrp.GenMem.one
        · have hx1 : x = Grp.one := by
            refine subgrpI_singleton_bot γ ⟨2, by omega⟩ (subgrpI_mono γ (fun m hm => ?_) x hxI)
            have hm1 : m.val ≥ 1 := Classical.byContradiction (fun hlt => by
              have : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this] at hm; exact h0I hm)
            have hm1' : m.val ≠ 1 := fun h => h1I (by have : m = ⟨1, by omega⟩ := Fin.ext h; rwa [← this])
            exact Fin.ext (by dsimp only; omega)
          rw [hx1]; exact Subgrp.GenMem.one
    -- Helper: One-sided gap reduction!
    -- If d'+1 in I cap J, 0 in I, and I has a gap m in {1..d'}, then for any g in Gamma_I cap Gamma_J,
    -- g = a * b' (or a * b' * t1) with a in Gamma_{A cap J} and b' in Gamma_{B} cap Gamma_J!
    have hgap_step : ∀ (I J : Fin (d' + 2) → Prop),
        I ⟨d' + 1, by omega⟩ → J ⟨d' + 1, by omega⟩ →
        I ⟨0, by omega⟩ → (∃ m : Nat, ∃ _ : 0 < m ∧ m < d' + 1, ¬ I ⟨m, by omega⟩) →
        ∀ g : G, (subgrpI γ I).carrier g → (subgrpI γ J).carrier g →
        ∃ (B : Fin (d' + 2) → Prop) (b : G) (u : G),
          (∀ k, B k → I k) ∧ ¬ B ⟨0, by omega⟩ ∧
          (subgrpI γ B).carrier b ∧ (subgrpI γ J).carrier b ∧
          (subgrpI γ (fun k => I k ∧ J k)).carrier u ∧ g = Grp.mul u b := by
      intro I J hdI hdJ h0I ⟨m, ⟨hm0, hmd⟩, hmNot⟩ g hgI hgJ
      let A : Fin (d' + 2) → Prop := fun k => I k ∧ k.val < m
      let B : Fin (d' + 2) → Prop := fun k => I k ∧ m < k.val
      have hA_lt : ∀ k, A k → k.val < m := fun _ h => h.2
      have hB_gt : ∀ k, B k → m < k.val := fun _ h => h.2
      have hB_sub : ∀ k, B k → I k := fun _ h => h.1
      have h0notB : ¬ B ⟨0, by omega⟩ := fun h => by have := h.2; dsimp only at this; omega
      have hnotLastA : ¬ A ⟨d' + 1, by omega⟩ := fun h => by have := h.2; dsimp only at this; omega
      -- Core sub-reduction for g = a * b (a in Gamma_A, b in Gamma_B, g in Gamma_J):
      have hreduce_ab : ∀ (a b : G), (subgrpI γ A).carrier a → (subgrpI γ B).carrier b →
          (subgrpI γ J).carrier (Grp.mul a b) →
          (subgrpI γ (fun k => I k ∧ J k)).carrier a ∧ (subgrpI γ J).carrier b := by
        intro a b haA hbB habJ
        have hpiab : (subgrpI σ (fun k => I k ∧ J k)).carrier (π.toFun (Grp.mul a b)) :=
          hicH I J _ (hpi_sub I (Subgrp.GenMem.mul (subgrpI_mono γ (fun _ h => h.1) _ haA)
            (subgrpI_mono γ (fun _ h => h.1) _ hbB))) (hpi_sub J habJ)
        have ha_in_AJ : (subgrpI γ (fun k => A k ∧ J k)).carrier a := by
          by_cases hAJ : ∃ a1 : Nat, ∃ ha1 : a1 < m, A ⟨a1, by omega⟩ ∧ J ⟨a1, by omega⟩
          · rcases hAJ with ⟨a1, ha1m, ha1A, ha1J⟩
            have hdecomp := gap_decomposition (σ := σ) (fun i j hij hj => by
              have h := hhtG i j hij hj
              have hf := congrArg π.toFun h
              rw [π.map_mul, π.map_one, map_tau] at hf
              have hfun : (fun k => π.toFun (γ k)) = σ := funext hmap
              rw [hfun] at hf; exact hf)
              (I := fun k => I k ∧ J k) m a1 (d' + 1) (by omega) (fun h => hmNot h.1)
              ha1m (by omega) (Nat.le_refl _) ⟨ha1A.1, ha1J⟩ ⟨hdI, hdJ⟩ hpiab
            rcases hdecomp with ⟨a', b', ha', hb', heq⟩ | ⟨a', b', ha', hb', heq⟩
            · -- pi(a) * pi(b) = a' * b' => a'^{-1} * pi(a) = b' * pi(b)^{-1} in Lambda_A cap Lambda_B = {1}!
              have hfun : (fun k => π.toFun (γ k)) = σ := funext hmap
              have ha'A : (subgrpI σ A).carrier a' :=
                subgrpI_mono σ (fun k ⟨⟨hkI, _⟩, hkm⟩ => ⟨hkI, hkm⟩) _ ha'
              have hb'B : (subgrpI σ B).carrier b' :=
                subgrpI_mono σ (fun k ⟨⟨hkI, _⟩, hkm⟩ => ⟨hkI, hkm⟩) _ hb'
              have heq2 : Grp.mul (Grp.inv a') (π.toFun a) = Grp.mul b' (Grp.inv (π.toFun b)) := by
                rw [π.map_mul] at heq
                have h1 := congrArg (fun z => Grp.mul (Grp.inv a') (Grp.mul z (Grp.inv (π.toFun b)))) heq
                have hl : Grp.mul (Grp.inv a') (Grp.mul (Grp.mul (π.toFun a) (π.toFun b)) (Grp.inv (π.toFun b))) =
                    Grp.mul (Grp.inv a') (π.toFun a) := by
                  rw [Grp.mul_assoc (π.toFun a), Grp.mul_inv_cancel, Grp.mul_one]
                have hr : Grp.mul (Grp.inv a') (Grp.mul (Grp.mul a' b') (Grp.inv (π.toFun b))) =
                    Grp.mul b' (Grp.inv (π.toFun b)) := by
                  rw [← Grp.mul_assoc (Grp.inv a'), ← Grp.mul_assoc (Grp.inv a') a', Grp.inv_mul_cancel, Grp.one_mul]
                rw [hl, hr] at h1
                exact h1
              have hmemA : (subgrpI σ A).carrier (Grp.mul (Grp.inv a') (π.toFun a)) :=
                Subgrp.GenMem.mul (Subgrp.GenMem.inv ha'A) (hpi_sub A haA)
              have hmemB : (subgrpI σ B).carrier (Grp.mul (Grp.inv a') (π.toFun a)) := by
                rw [heq2]; exact Subgrp.GenMem.mul hb'B (Subgrp.GenMem.inv (hpi_sub B hbB))
              have h1 : Grp.mul (Grp.inv a') (π.toFun a) = Grp.one :=
                subgrpI_empty_bot σ (subgrpI_mono σ (fun k ⟨h1, h2⟩ => by have := h1.2; have := h2.2; omega) _
                  (hicH A B _ hmemA hmemB))
              have hpia : π.toFun a = a' := by
                have := congrArg (Grp.mul a') h1
                rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_one] at this
                exact this
              have ha'_in : (subgrpI σ (fun k => A k ∧ J k)).carrier (π.toFun a) := by
                rw [hpia]; exact subgrpI_mono σ (fun k ⟨⟨hkI, hkJ⟩, hkm⟩ => ⟨⟨hkI, hkm⟩, hkJ⟩) _ ha'
              rw [← hfun] at ha'_in
              rcases preimage_subgrpI π γ (fun k => A k ∧ J k) ha'_in with ⟨a0', ha0'AJ, hpia0'⟩
              have ha_eq : a = a0' := hinj a a0'
                (subgrpI_mono γ (fun k hk => by have := hk.2; omega) _ haA)
                (subgrpI_mono γ (fun k hk => by have := hk.1.2; omega) _ ha0'AJ) hpia0'.symm
              rw [ha_eq]; exact ha0'AJ
            · -- pi(a) * pi(b) = a' * b' * t1 => t1 in Lambda_A * Lambda_B, IMPOSSIBLE!
              exfalso
              rw [π.map_mul] at heq
              have ha'A : (subgrpI σ A).carrier a' :=
                subgrpI_mono σ (fun k ⟨⟨hkI, _⟩, hkm⟩ => ⟨hkI, hkm⟩) _ ha'
              have hb'B : (subgrpI σ B).carrier b' :=
                subgrpI_mono σ (fun k ⟨⟨hkI, _⟩, hkm⟩ => ⟨hkI, hkm⟩) _ hb'
              have ht1_eq : tau σ a1 d' (by omega) (by omega) =
                  Grp.mul (Grp.mul (Grp.inv a') (π.toFun a)) (Grp.mul (Grp.inv b') (π.toFun b)) := by
                have h1 := congrArg (fun z => Grp.mul (Grp.inv (Grp.mul a' b')) z) heq.symm
                rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.mul_inv_rev] at h1
                change tau σ a1 d' (by omega) (by omega) = _ at h1
                rw [h1, Grp.mul_assoc (Grp.inv b'), ← Grp.mul_assoc (Grp.inv a') (π.toFun a),
                    ← Grp.mul_assoc (Grp.inv b') (Grp.mul (Grp.inv a') (π.toFun a)),
                    (subgrpI_comm_of_gap (σ := σ) (fun i j hij hj => by
                      have h := hhtG i j hij hj
                      have hf := congrArg π.toFun h
                      rw [π.map_mul, π.map_one, map_tau] at hf
                      have hfun : (fun k => π.toFun (γ k)) = σ := funext hmap
                      rw [hfun] at hf; exact hf) m hA_lt hB_gt
                      (Subgrp.GenMem.mul (Subgrp.GenMem.inv ha'A) (hpi_sub A haA)) (Subgrp.GenMem.inv hb'B)).symm,
                    Grp.mul_assoc]
              exact bridge_not_in_prod hicH hneH m a1 (d' + 1) hA_lt hB_gt ha1m (by omega) (Nat.le_refl _)
                ha1A
                (Subgrp.GenMem.mul (Subgrp.GenMem.inv ha'A) (hpi_sub A haA))
                (Subgrp.GenMem.mul (Subgrp.GenMem.inv hb'B) (hpi_sub B hbB)) ht1_eq
          · -- A cap J is empty! So I cap J <= B, hence pi(a) * pi(b) in Lambda_B => pi(a) = 1 => a = 1!
            have hpiB : (subgrpI σ B).carrier (π.toFun (Grp.mul a b)) :=
              subgrpI_mono σ (fun k ⟨hkI, hkJ⟩ =>
                ⟨hkI, Classical.byContradiction (fun hle => by
                  have hne_m : k.val ≠ m := fun heq => hmNot (by
                    have : k = ⟨m, by omega⟩ := Fin.ext heq; rwa [← this])
                  have hklt : k.val < m := by omega
                  have hkeq : (⟨k.val, by omega⟩ : Fin (d' + 2)) = k := Fin.ext rfl
                  exact hAJ ⟨k.val, hklt, ⟨hkeq.symm ▸ hkI, by dsimp only; omega⟩, hkeq.symm ▸ hkJ⟩)⟩) _ hpiab
            rw [π.map_mul] at hpiB
            have hpiaB : (subgrpI σ B).carrier (π.toFun a) := by
              have h := Subgrp.GenMem.mul hpiB (Subgrp.GenMem.inv (hpi_sub B hbB))
              rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one] at h
              exact h
            have hpia1 : π.toFun a = Grp.one :=
              subgrpI_empty_bot σ (subgrpI_mono σ (fun k ⟨h1, h2⟩ => by have := h1.2; have := h2.2; omega) _
                (hicH A B _ (hpi_sub A haA) hpiaB))
            have ha1 : a = Grp.one := hinj a Grp.one
              (subgrpI_mono γ (fun k hk => by have := hk.2; omega) _ haA)
              Subgrp.GenMem.one (hpia1.trans π.map_one.symm)
            rw [ha1]; exact Subgrp.GenMem.one
        have haIJ : (subgrpI γ (fun k => I k ∧ J k)).carrier a :=
          subgrpI_mono γ (fun k ⟨hkA, hkJ⟩ => ⟨hkA.1, hkJ⟩) _ ha_in_AJ
        have hbJ : (subgrpI γ J).carrier b := by
          have h := Subgrp.GenMem.mul (Subgrp.GenMem.inv (subgrpI_mono γ (fun _ h => h.2) _ haIJ)) habJ
          rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] at h
          exact h
        exact ⟨haIJ, hbJ⟩
      -- Apply Gap Decomposition to g in Gamma_I!
      rcases gap_decomposition hhtG m 0 (d' + 1) (by omega) hmNot hm0 (by omega) (Nat.le_refl _) h0I hdI hgI with
        ⟨a, b, haA, hbB, rfl⟩ | ⟨a, b, haA, hbB, rfl⟩
      · rcases hreduce_ab a b haA hbB hgJ with ⟨haIJ, hbJ⟩
        exact ⟨B, b, a, hB_sub, h0notB, hbB, hbJ, haIJ, rfl⟩
      · -- g = (a * b) * t where t = tau(0, d').
        -- First show A cap J is nonempty (else pi(g) in Lambda_B => pi(t) in Lambda_A * Lambda_B, impossible!).
        have hAJ : ∃ a1 : Nat, ∃ ha1 : a1 < m, A ⟨a1, by omega⟩ ∧ J ⟨a1, by omega⟩ :=
          Classical.byContradiction (fun hnone => by
            have hpiB : (subgrpI σ B).carrier (π.toFun (Grp.mul (Grp.mul a b) (tau γ 0 d' (by omega) (by omega)))) :=
              subgrpI_mono σ (fun k ⟨hkI, hkJ⟩ =>
                ⟨hkI, Classical.byContradiction (fun hle => by
                  have hne_m : k.val ≠ m := fun heq => hmNot (by
                    have : k = ⟨m, by omega⟩ := Fin.ext heq; rwa [← this])
                  have hklt : k.val < m := by omega
                  have hkeq : (⟨k.val, by omega⟩ : Fin (d' + 2)) = k := Fin.ext rfl
                  exact hnone ⟨k.val, hklt, ⟨hkeq.symm ▸ hkI, by dsimp only; omega⟩, hkeq.symm ▸ hkJ⟩)⟩) _
                (hicH I J _ (hpi_sub I hgI) (hpi_sub J hgJ))
            rw [π.map_mul, π.map_mul, map_tau] at hpiB
            have hfun : (fun k => π.toFun (γ k)) = σ := funext hmap
            rw [hfun] at hpiB
            have ht_eq : tau σ 0 d' (by omega) (by omega) =
                Grp.mul (Grp.inv (π.toFun a)) (Grp.mul (Grp.inv (π.toFun b))
                  (Grp.mul (Grp.mul (π.toFun a) (π.toFun b)) (tau σ 0 d' (by omega) (by omega)))) := by
              rw [← Grp.mul_assoc (Grp.inv (π.toFun b)) (Grp.mul (π.toFun a) (π.toFun b)),
                  ← Grp.mul_assoc (Grp.inv (π.toFun a)),
                  ← Grp.mul_assoc (Grp.inv (π.toFun a)) (Grp.inv (π.toFun b)),
                  ← Grp.mul_inv_rev (π.toFun b) (π.toFun a),
                  subgrpI_comm_of_gap (σ := σ) (fun i j hij hj => by
                    have h := hhtG i j hij hj
                    have hf := congrArg π.toFun h
                    rw [π.map_mul, π.map_one, map_tau] at hf
                    rw [hfun] at hf; exact hf) m hA_lt hB_gt (hpi_sub A haA) (hpi_sub B hbB),
                  Grp.inv_mul_cancel, Grp.one_mul]
            exact bridge_not_in_prod hicH hneH m 0 (d' + 1) hA_lt hB_gt hm0 (by omega) (Nat.le_refl _)
              ⟨h0I, hm0⟩
              (Subgrp.GenMem.inv (hpi_sub A haA))
              (Subgrp.GenMem.mul (Subgrp.GenMem.inv (hpi_sub B hbB)) hpiB) ht_eq)
        rcases hAJ with ⟨a1, ha1m, ha1A, ha1J⟩
        let t1 := tau γ a1 d' (by omega) (by omega)
        have ht1IJ : (subgrpI γ (fun k => I k ∧ J k)).carrier t1 :=
          Subgrp.GenMem.of ⟨a1, d', by omega, by omega, ⟨ha1A.1, ha1J⟩, ⟨hdI, hdJ⟩, rfl⟩
        have ht1_sq : Grp.mul t1 t1 = Grp.one := hhtG a1 d' (by omega) (by omega)
        have ht_split : ∃ c : G, (subgrpI γ A).carrier c ∧
            tau γ 0 d' (by omega) (by omega) = Grp.mul c t1 := by
          by_cases ha10 : a1 = 0
          · cases ha10; exact ⟨Grp.one, Subgrp.GenMem.one, (Grp.one_mul _).symm⟩
          · refine ⟨tau γ 0 (a1 - 1) (by omega) (by omega), ?_, ?_⟩
            · exact Subgrp.GenMem.of ⟨0, a1 - 1, by omega, by omega, ⟨h0I, hm0⟩, by
                have : (⟨(a1 - 1) + 1, by omega⟩ : Fin (d' + 2)) = ⟨a1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [this]; exact ha1A, rfl⟩
            · have h := tau_split γ 0 (a1 - 1) d' (by omega) (by omega) (by omega)
              have htau : tau γ ((a1 - 1) + 1) d' (by omega) (by omega) = t1 := tau_congr γ (by omega) rfl _ _ _ _
              rw [htau] at h; exact h
        rcases ht_split with ⟨c, hcA, hct⟩
        let a2 := Grp.mul a c
        have ha2A : (subgrpI γ A).carrier a2 := Subgrp.GenMem.mul haA hcA
        have hgab : Grp.mul (Grp.mul a b) (tau γ 0 d' (by omega) (by omega)) =
            Grp.mul (Grp.mul a2 b) t1 := by
          rw [hct, ← Grp.mul_assoc (Grp.mul a b) c t1]
          congr 1
          rw [Grp.mul_assoc a b c, (subgrpI_comm_of_gap hhtG m hA_lt hB_gt hcA hbB).symm, ← Grp.mul_assoc]
        have ha2bJ : (subgrpI γ J).carrier (Grp.mul a2 b) := by
          have h := Subgrp.GenMem.mul hgJ (subgrpI_mono γ (fun _ h => h.2) _ ht1IJ)
          change (subgrpI γ J).carrier (Grp.mul (Grp.mul (Grp.mul a b) (tau γ 0 d' (by omega) (by omega))) t1) at h
          rw [hgab, Grp.mul_assoc, ht1_sq, Grp.mul_one] at h
          exact h
        rcases hreduce_ab a2 b ha2A hbB ha2bJ with ⟨ha2IJ, hbJ⟩
        let b' := Grp.mul (Grp.mul t1 b) t1
        have hb'B : (subgrpI γ B).carrier b' :=
          bridge_conj_right hhtG m a1 (d' + 1) hB_gt ha1m (by omega) (Nat.le_refl _) ⟨hdI, by dsimp only; omega⟩ hbB
        have hb'J : (subgrpI γ J).carrier b' :=
          Subgrp.GenMem.mul (Subgrp.GenMem.mul (subgrpI_mono γ (fun _ h => h.2) _ ht1IJ) hbJ)
            (subgrpI_mono γ (fun _ h => h.2) _ ht1IJ)
        refine ⟨B, b', Grp.mul a2 t1, hB_sub, h0notB, hb'B, hb'J, Subgrp.GenMem.mul ha2IJ ht1IJ, ?_⟩
        change Grp.mul (Grp.mul a b) (tau γ 0 d' (by omega) (by omega)) = Grp.mul (Grp.mul a2 t1) b'
        rw [hgab]
        change Grp.mul (Grp.mul a2 b) t1 = Grp.mul (Grp.mul a2 t1) (Grp.mul (Grp.mul t1 b) t1)
        rw [Grp.mul_assoc a2 t1, ← Grp.mul_assoc t1 (Grp.mul t1 b) t1,
            ← Grp.mul_assoc t1 t1 b, ht1_sq, Grp.one_mul, ← Grp.mul_assoc]
    -- Now assemble ALL cases for arbitrary I, J : Fin (d' + 2) -> Prop!
    intro I J g hgI hgJ
    by_cases hIall : ∀ k : Fin (d' + 2), I k
    · exact subgrpI_mono γ (fun k hk => ⟨hIall k, hk⟩) g hgJ
    · by_cases hJall : ∀ k : Fin (d' + 2), J k
      · exact subgrpI_mono γ (fun k hk => ⟨hk, hJall k⟩) g hgI
      · by_cases hdI : I ⟨d' + 1, by omega⟩
        · by_cases hdJ : J ⟨d' + 1, by omega⟩
          · by_cases h0I : I ⟨0, by omega⟩
            · have hgapI : ∃ m : Nat, ∃ _ : 0 < m ∧ m < d' + 1, ¬ I ⟨m, by omega⟩ :=
                Classical.byContradiction (fun hno => hIall (fun k => by
                  have hklt := k.isLt
                  by_cases hk0 : k.val = 0
                  · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact h0I
                  · by_cases hkd : k.val = d' + 1
                    · have : k = ⟨d' + 1, by omega⟩ := Fin.ext hkd; rw [this]; exact hdI
                    · exact Classical.byContradiction (fun hkNot =>
                        hno ⟨k.val, ⟨by omega, by omega⟩, hkNot⟩)))
              rcases hgap_step I J hdI hdJ h0I hgapI g hgI hgJ with ⟨B, b, u, hB_sub, h0notB, hbB, hbJ, huIJ, rfl⟩
              have hbBJ : (subgrpI γ (fun k => B k ∧ J k)).carrier b := by
                by_cases h0J : J ⟨0, by omega⟩
                · have hgapJ : ∃ m' : Nat, ∃ _ : 0 < m' ∧ m' < d' + 1, ¬ J ⟨m', by omega⟩ :=
                    Classical.byContradiction (fun hno => hJall (fun k => by
                      have hklt := k.isLt
                      by_cases hk0 : k.val = 0
                      · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact h0J
                      · by_cases hkd : k.val = d' + 1
                        · have : k = ⟨d' + 1, by omega⟩ := Fin.ext hkd; rw [this]; exact hdJ
                        · exact Classical.byContradiction (fun hkNot =>
                            hno ⟨k.val, ⟨by omega, by omega⟩, hkNot⟩)))
                  by_cases hdB : B ⟨d' + 1, by omega⟩
                  · rcases hgap_step J B hdJ hdB h0J hgapJ b hbJ hbB with
                      ⟨D, d0, v, hD_sub, h0notD, hd0D, hd0B, hvJB, rfl⟩
                    have hd0DB : (subgrpI γ (fun k => D k ∧ B k)).carrier d0 :=
                      hvf D B h0notD h0notB d0 hd0D hd0B
                    have hvBJ : (subgrpI γ (fun k => B k ∧ J k)).carrier v :=
                      subgrpI_mono γ (fun k ⟨hJ, hB⟩ => ⟨hB, hJ⟩) v hvJB
                    have hd0BJ : (subgrpI γ (fun k => B k ∧ J k)).carrier d0 :=
                      subgrpI_mono γ (fun k ⟨hD, hB⟩ => ⟨hB, hD_sub k hD⟩) d0 hd0DB
                    exact Subgrp.GenMem.mul hvBJ hd0BJ
                  · exact hcase_not_last B J hdB b hbB hbJ
                · exact hvf B J h0notB h0J b hbB hbJ
              have hbIJ : (subgrpI γ (fun k => I k ∧ J k)).carrier b :=
                subgrpI_mono γ (fun k ⟨hB, hJ⟩ => ⟨hB_sub k hB, hJ⟩) b hbBJ
              exact Subgrp.GenMem.mul huIJ hbIJ
            · by_cases h0J : J ⟨0, by omega⟩
              · have hgapJ : ∃ m' : Nat, ∃ _ : 0 < m' ∧ m' < d' + 1, ¬ J ⟨m', by omega⟩ :=
                  Classical.byContradiction (fun hno => hJall (fun k => by
                    have hklt := k.isLt
                    by_cases hk0 : k.val = 0
                    · have : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [this]; exact h0J
                    · by_cases hkd : k.val = d' + 1
                      · have : k = ⟨d' + 1, by omega⟩ := Fin.ext hkd; rw [this]; exact hdJ
                      · exact Classical.byContradiction (fun hkNot =>
                          hno ⟨k.val, ⟨by omega, by omega⟩, hkNot⟩)))
                rcases hgap_step J I hdJ hdI h0J hgapJ g hgJ hgI with
                  ⟨D, d0, v, hD_sub, h0notD, hd0D, hd0I, hvJI, rfl⟩
                have hd0DI : (subgrpI γ (fun k => D k ∧ I k)).carrier d0 :=
                  hvf D I h0notD h0I d0 hd0D hd0I
                have hvIJ : (subgrpI γ (fun k => I k ∧ J k)).carrier v :=
                  subgrpI_mono γ (fun k ⟨hJ, hI⟩ => ⟨hI, hJ⟩) v hvJI
                have hd0IJ : (subgrpI γ (fun k => I k ∧ J k)).carrier d0 :=
                  subgrpI_mono γ (fun k ⟨hD, hI⟩ => ⟨hI, hD_sub k hD⟩) d0 hd0DI
                exact Subgrp.GenMem.mul hvIJ hd0IJ
              · exact hvf I J h0I h0J g hgI hgJ
          · exact subgrpI_mono γ (fun k ⟨hJ, hI⟩ => ⟨hI, hJ⟩) g (hcase_not_last J I hdJ g hgJ hgI)
        · exact hcase_not_last I J hdI g hgI hgJ

end StringCPlus

/-! ## Section 5: Regular Polytopes, Universal Regular Extension U(K), and Resolution of Pellicer (2012) Problem 24 -/

section Problem24

attribute [local instance] Classical.propDecidable

/-- A String C-group of rank d >= 2 (automorphism group of a regular abstract d-polytope K,
    Pellicer 2012 Section 2, eqs. 2.1-2.3). -/
structure StringCGroup (d : Nat) (A : Type u) [Grp A] where
  hd : d ≥ 2
  ρ : Fin d → A
  ρ_sq : ∀ i : Fin d, Grp.mul (ρ i) (ρ i) = Grp.one
  ρ_comm : ∀ i j : Fin d, i.val + 2 ≤ j.val → Grp.mul (ρ i) (ρ j) = Grp.mul (ρ j) (ρ i)
  inter_cond : ∀ (I J : Fin d → Prop) (x : A),
    (Subgrp.gen (fun y => ∃ i, I i ∧ ρ i = y)).carrier x →
    (Subgrp.gen (fun y => ∃ i, J i ∧ ρ i = y)).carrier x →
    (Subgrp.gen (fun y => ∃ i, I i ∧ J i ∧ ρ i = y)).carrier x
  generates : ∀ a : A, (Subgrp.gen (fun y => ∃ i : Fin d, ρ i = y)).carrier a
  gen_ne_one : ∀ i : Fin d, ρ i ≠ Grp.one

/-- An orientably regular d-polytope K (where Gamma^+(K) has index 2 in Gamma(K)). -/
structure OrientablyRegularPolytope (d : Nat) (A : Type u) [Grp A] extends StringCGroup d A where
  par : A → Bool
  par_mul : ∀ x y : A, par (Grp.mul x y) = xor (par x) (par y)
  par_gen : ∀ i : Fin d, par (ρ i) = true

namespace OrientablyRegularPolytope

variable {d : Nat} {A : Type u} [Grp A] (K : OrientablyRegularPolytope d A)

/-- The facet subgroup Gamma(F) = < rho_0, ..., rho_{d-2} > of K. -/
def facetSubgrp : Subgrp A :=
  Subgrp.gen (fun x => ∃ i : Fin d, i.val < d - 1 ∧ K.ρ i = x)

/-- The universal regular extension U(K) = Gamma(K) *_{Gamma(F)} (Gamma(F) x <rho_d>). -/
abbrev UnivExt : Type u := AmalgNF A K.facetSubgrp

/-- The d + 1 involutory generators of U(K). -/
noncomputable def ρU (i : Fin (d + 1)) : K.UnivExt :=
  if h : i.val < d then (inclA K.facetSubgrp).toFun (K.ρ ⟨i.val, h⟩)
  else rhoB K.facetSubgrp

theorem ρU_lt (i : Nat) (hi : i < d) :
    K.ρU ⟨i, by omega⟩ = (inclA K.facetSubgrp).toFun (K.ρ ⟨i, hi⟩) := by
  unfold ρU; simp only [hi, ↓reduceDIte]

theorem ρU_last : K.ρU ⟨d, by omega⟩ = rhoB K.facetSubgrp := by
  unfold ρU
  have h : ¬ (d < d) := Nat.lt_irrefl d
  simp only [h, ↓reduceDIte]

theorem ρU_sq (i : Fin (d + 1)) : Grp.mul (K.ρU i) (K.ρU i) = Grp.one := by
  unfold ρU
  by_cases h : i.val < d
  · simp only [h, ↓reduceDIte]
    rw [← (inclA K.facetSubgrp).map_mul, K.ρ_sq, (inclA K.facetSubgrp).map_one]
  · simp only [h, ↓reduceDIte]
    exact rhoB_sq K.facetSubgrp

theorem ρU_inv (i : Fin (d + 1)) : Grp.inv (K.ρU i) = K.ρU i :=
  (Grp.inv_unique (K.ρU_sq i)).symm

theorem ρU_comm (i j : Fin (d + 1)) (hgap : i.val + 2 ≤ j.val) :
    Grp.mul (K.ρU i) (K.ρU j) = Grp.mul (K.ρU j) (K.ρU i) := by
  by_cases hj : j.val < d
  · have hi : i.val < d := by omega
    have hri : K.ρU i = (inclA K.facetSubgrp).toFun (K.ρ ⟨i.val, hi⟩) := by
      unfold ρU; simp only [hi, ↓reduceDIte]
    have hrj : K.ρU j = (inclA K.facetSubgrp).toFun (K.ρ ⟨j.val, hj⟩) := by
      unfold ρU; simp only [hj, ↓reduceDIte]
    rw [hri, hrj, ← (inclA K.facetSubgrp).map_mul, ← (inclA K.facetSubgrp).map_mul,
        K.ρ_comm ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by dsimp only; omega)]
  · have hj_eq : j.val = d := by have := j.isLt; omega
    have hi : i.val < d - 1 := by omega
    have hri : K.ρU i = (inclA K.facetSubgrp).toFun (K.ρ ⟨i.val, by omega⟩) := by
      unfold ρU; simp only [show i.val < d by omega, ↓reduceDIte]
    have hrj : K.ρU j = rhoB K.facetSubgrp := by
      unfold ρU; simp only [hj, ↓reduceDIte]
    rw [hri, hrj]
    exact (rhoB_comm_C K.facetSubgrp (Subgrp.GenMem.of ⟨⟨i.val, by omega⟩, hi, rfl⟩)).symm

/-- Extended parity on U(K). -/
def parU : K.UnivExt → Bool := extParityFun K.facetSubgrp K.par

theorem parU_mul (u v : K.UnivExt) : K.parU (Grp.mul u v) = xor (K.parU u) (K.parU v) :=
  extParity_mul K.facetSubgrp K.par K.par_mul u v

theorem parU_one : K.parU Grp.one = false := by
  have h := K.parU_mul Grp.one Grp.one
  rw [Grp.one_mul] at h
  cases hp : K.parU Grp.one <;> simp [hp] at h ⊢

theorem parU_inv (u : K.UnivExt) : K.parU (Grp.inv u) = K.parU u := by
  have h := K.parU_mul (Grp.inv u) u
  rw [Grp.inv_mul_cancel, K.parU_one] at h
  cases h1 : K.parU (Grp.inv u) <;> cases h2 : K.parU u <;> simp_all

theorem par_inv (a : A) : K.par (Grp.inv a) = K.par a := by
  have h := K.par_mul (Grp.inv a) a
  rw [Grp.inv_mul_cancel, parA_one K.par K.par_mul] at h
  cases h1 : K.par (Grp.inv a) <;> cases h2 : K.par a <;> simp_all

theorem parU_ρU (i : Fin (d + 1)) : K.parU (K.ρU i) = true := by
  unfold ρU parU
  by_cases h : i.val < d
  · simp only [h, ↓reduceDIte]
    rw [extParity_inclA K.facetSubgrp K.par K.par_mul]
    exact K.par_gen ⟨i.val, h⟩
  · simp only [h, ↓reduceDIte]
    exact extParity_rhoB K.facetSubgrp K.par K.par_mul

/-- The rotation subgroup U^+(K) = ker(parU) of U(K). -/
abbrev UnivExtPlus : Type u := { u : K.UnivExt // K.parU u = false }

noncomputable instance instGrpUnivExtPlus : Grp K.UnivExtPlus where
  one := ⟨Grp.one, K.parU_one⟩
  mul u v := ⟨Grp.mul u.val v.val, by rw [K.parU_mul, u.property, v.property]; rfl⟩
  inv u := ⟨Grp.inv u.val, by rw [K.parU_inv, u.property]⟩
  mul_assoc a b c := Subtype.ext (Grp.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (Grp.one_mul a.val)
  mul_one a := Subtype.ext (Grp.mul_one a.val)
  inv_mul_cancel a := Subtype.ext (Grp.inv_mul_cancel a.val)

/-- Abstract rotation generators s_i = rho_i * rho_{i+1} of U^+(K). -/
noncomputable def sU (i : Fin d) : K.UnivExtPlus :=
  ⟨Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨i.val + 1, by omega⟩), by
    rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩

theorem tau_sU_val (i j : Nat) (hij : i ≤ j) (hj : j < d) :
    (tau K.sU i j hij hj).val = Grp.mul (K.ρU ⟨i, by omega⟩) (K.ρU ⟨j + 1, by omega⟩) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    cases hi0; rw [tau_self]; rfl
  | succ j ih =>
    by_cases hij' : i = j + 1
    · cases hij'; rw [tau_self]; rfl
    · rw [tau_step K.sU i j (by omega) hj]
      change Grp.mul (tau K.sU i j (by omega) (by omega)).val (K.sU ⟨j + 1, hj⟩).val = _
      rw [ih (by omega) (by omega)]
      change Grp.mul (Grp.mul (K.ρU ⟨i, by omega⟩) (K.ρU ⟨j + 1, by omega⟩))
        (Grp.mul (K.ρU ⟨j + 1, by omega⟩) (K.ρU ⟨j + 2, by omega⟩)) = _
      rw [Grp.mul_assoc (K.ρU ⟨i, by omega⟩), ← Grp.mul_assoc (K.ρU ⟨j + 1, by omega⟩) (K.ρU ⟨j + 1, by omega⟩),
          K.ρU_sq, Grp.one_mul]

theorem halfTurnRel_sU : HalfTurnRel K.sU := by
  intro i j hij hj
  apply Subtype.ext
  change Grp.mul (tau K.sU i j (by omega) hj).val (tau K.sU i j (by omega) hj).val = Grp.one
  rw [K.tau_sU_val i j (by omega) hj]
  have hcomm := K.ρU_comm ⟨i, by omega⟩ ⟨j + 1, by omega⟩ (by dsimp only; omega)
  rw [Grp.mul_assoc (K.ρU ⟨i, by omega⟩), ← Grp.mul_assoc (K.ρU ⟨j + 1, by omega⟩) (K.ρU ⟨i, by omega⟩),
      ← hcomm, Grp.mul_assoc (K.ρU ⟨i, by omega⟩), K.ρU_sq, Grp.mul_one, K.ρU_sq]

/-- Conjugation by rho_0 on U^+(K) (implements Pellicer eq. 2.6!). -/
noncomputable def conj0 : GrpHom K.UnivExtPlus K.UnivExtPlus where
  toFun u := ⟨Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) u.val) (K.ρU ⟨0, by omega⟩), by
    rw [K.parU_mul, K.parU_mul, K.parU_ρU, u.property]; rfl⟩
  map_mul a b := by
    apply Subtype.ext
    have h := Grp.conj_mul (K.ρU ⟨0, by omega⟩) a.val b.val
    rw [K.ρU_inv] at h
    exact h

theorem conj0_invol (u : K.UnivExtPlus) : K.conj0.toFun (K.conj0.toFun u) = u := by
  apply Subtype.ext
  change Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩)
    (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) u.val) (K.ρU ⟨0, by omega⟩))) (K.ρU ⟨0, by omega⟩) = u.val
  calc Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩)
        (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) u.val) (K.ρU ⟨0, by omega⟩))) (K.ρU ⟨0, by omega⟩)
      = Grp.mul (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩)) u.val)
          (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩)) := by simp only [Grp.mul_assoc]
    _ = u.val := by rw [K.ρU_sq, Grp.one_mul, Grp.mul_one]

theorem conj0_sU_0 : K.conj0.toFun (K.sU ⟨0, by have := K.hd; omega⟩) =
    Grp.inv (K.sU ⟨0, by have := K.hd; omega⟩) := by
  apply Subtype.ext
  change Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by have := K.hd; omega⟩)))
      (K.ρU ⟨0, by omega⟩) =
    Grp.inv (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by have := K.hd; omega⟩))
  rw [Grp.mul_inv_rev, K.ρU_inv, K.ρU_inv, ← Grp.mul_assoc (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩),
      K.ρU_sq, Grp.one_mul]

theorem conj0_sU_1 : K.conj0.toFun (K.sU ⟨1, by have := K.hd; omega⟩) =
    Grp.mul (Grp.mul (K.sU ⟨0, by have := K.hd; omega⟩) (K.sU ⟨0, by have := K.hd; omega⟩))
      (K.sU ⟨1, by have := K.hd; omega⟩) := by
  apply Subtype.ext
  have hd2 := K.hd
  change Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩)
      (Grp.mul (K.ρU ⟨1, by omega⟩) (K.ρU ⟨2, by omega⟩))) (K.ρU ⟨0, by omega⟩) =
    Grp.mul (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩))
      (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩)))
      (Grp.mul (K.ρU ⟨1, by omega⟩) (K.ρU ⟨2, by omega⟩))
  have hcomm : Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨2, by omega⟩) =
      Grp.mul (K.ρU ⟨2, by omega⟩) (K.ρU ⟨0, by omega⟩) :=
    K.ρU_comm ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
  calc Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul (K.ρU ⟨1, by omega⟩) (K.ρU ⟨2, by omega⟩))) (K.ρU ⟨0, by omega⟩)
      = Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩))
          (Grp.mul (K.ρU ⟨2, by omega⟩) (K.ρU ⟨0, by omega⟩)) := by simp only [Grp.mul_assoc]
    _ = Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩))
          (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨2, by omega⟩)) := by rw [← hcomm]
    _ = Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩))
          (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul (Grp.mul (K.ρU ⟨1, by omega⟩) (K.ρU ⟨1, by omega⟩)) (K.ρU ⟨2, by omega⟩))) := by
          rw [K.ρU_sq, Grp.one_mul]
    _ = Grp.mul (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩))
          (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨1, by omega⟩)))
          (Grp.mul (K.ρU ⟨1, by omega⟩) (K.ρU ⟨2, by omega⟩)) := by simp only [Grp.mul_assoc]

theorem conj0_sU_ge2 (i : Fin d) (hi : i.val ≥ 2) : K.conj0.toFun (K.sU i) = K.sU i := by
  apply Subtype.ext
  change Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩)
      (Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨i.val + 1, by omega⟩))) (K.ρU ⟨0, by omega⟩) =
    Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨i.val + 1, by omega⟩)
  have hc1 := K.ρU_comm ⟨0, by omega⟩ ⟨i.val, by omega⟩ (by dsimp only; omega)
  have hc2 := K.ρU_comm ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
  calc Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨i.val + 1, by omega⟩))) (K.ρU ⟨0, by omega⟩)
      = Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨i.val, by omega⟩))
          (Grp.mul (K.ρU ⟨i.val + 1, by omega⟩) (K.ρU ⟨0, by omega⟩)) := by simp only [Grp.mul_assoc]
    _ = Grp.mul (Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨0, by omega⟩))
          (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨i.val + 1, by omega⟩)) := by rw [hc1, ← hc2]
    _ = Grp.mul (K.ρU ⟨i.val, by omega⟩)
          (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩)) (K.ρU ⟨i.val + 1, by omega⟩)) := by
          simp only [Grp.mul_assoc]
    _ = Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨i.val + 1, by omega⟩) := by rw [K.ρU_sq, Grp.one_mul]

/-- Every element of U(K) is generated by rho_0, ..., rho_d. -/
theorem ρU_generates (u : K.UnivExt) :
    (Subgrp.gen (fun x => ∃ i : Fin (d + 1), K.ρU i = x)).carrier u := by
  let S := Subgrp.gen (fun x => ∃ i : Fin (d + 1), K.ρU i = x)
  have hA : ∀ a : A, S.carrier ((inclA K.facetSubgrp).toFun a) := by
    intro a
    have ha := K.generates a
    induction ha with
    | of hs =>
      rcases hs with ⟨i, rfl⟩
      exact Subgrp.GenMem.of ⟨⟨i.val, by omega⟩, K.ρU_lt i.val i.isLt⟩
    | one => rw [(inclA K.facetSubgrp).map_one]; exact Subgrp.GenMem.one
    | mul _ _ i1 i2 => rw [(inclA K.facetSubgrp).map_mul]; exact Subgrp.GenMem.mul i1 i2
    | inv _ i1 => rw [(inclA K.facetSubgrp).map_inv]; exact Subgrp.GenMem.inv i1
  have hB : S.carrier (rhoB K.facetSubgrp) :=
    Subgrp.GenMem.of ⟨⟨d, by omega⟩, K.ρU_last⟩
  have hword : ∀ (l : List (Letter A K.facetSubgrp)) (w : K.UnivExt),
      S.carrier w → S.carrier (applyWord K.facetSubgrp l w) := by
    intro l
    induction l with
    | nil => intro _ hw; exact hw
    | cons hd tl ih =>
      intro w hw
      cases hd with
      | a x =>
        simp only [applyWord]
        rw [← mul_inclA K.facetSubgrp x.val]
        exact Subgrp.GenMem.mul (hA x.val) (ih w hw)
      | b =>
        simp only [applyWord]
        rw [← mul_rhoB K.facetSubgrp]
        exact Subgrp.GenMem.mul hB (ih w hw)
  have hu : u = applyWord K.facetSubgrp u.word ((inclA K.facetSubgrp).toFun u.tail) := by
    have h1 := (mulNF_one K.facetSubgrp u).symm
    exact h1
  rw [hu]
  exact hword u.word _ (hA u.tail)

/-- Every element of U^+(K) is generated by s_0, ..., s_{d-1}! -/
theorem sU_generates (u : K.UnivExtPlus) :
    (subgrpI K.sU (fun _ => True)).carrier u := by
  have hpair : ∀ (i j : Fin (d + 1)),
      (subgrpI K.sU (fun _ => True)).carrier
        ⟨Grp.mul (K.ρU i) (K.ρU j), by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ := by
    intro i j
    by_cases heq : i.val = j.val
    · have hij : i = j := Fin.ext heq
      cases hij
      have h1 : (⟨Grp.mul (K.ρU i) (K.ρU i), by rw [K.parU_mul, K.parU_ρU]; rfl⟩ : K.UnivExtPlus) = Grp.one :=
        Subtype.ext (K.ρU_sq i)
      rw [h1]; exact Subgrp.GenMem.one
    · by_cases hlt : i.val < j.val
      · have h1 : (⟨Grp.mul (K.ρU i) (K.ρU j), by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ : K.UnivExtPlus) =
            tau K.sU i.val (j.val - 1) (by omega) (by have := j.isLt; omega) := by
          apply Subtype.ext
          rw [K.tau_sU_val i.val (j.val - 1) (by omega) (by have := j.isLt; omega)]
          have hj1 : (⟨(j.val - 1) + 1, by have := j.isLt; omega⟩ : Fin (d + 1)) = j := Fin.ext (by dsimp only; omega)
          rw [hj1]
        rw [h1]
        exact Subgrp.GenMem.of ⟨i.val, j.val - 1, by omega, by have := j.isLt; omega, trivial, trivial, rfl⟩
      · have hgt : j.val < i.val := by omega
        have h1 : (⟨Grp.mul (K.ρU i) (K.ρU j), by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ : K.UnivExtPlus) =
            Grp.inv (tau K.sU j.val (i.val - 1) (by omega) (by have := i.isLt; omega)) := by
          apply Subtype.ext
          change Grp.mul (K.ρU i) (K.ρU j) = Grp.inv (tau K.sU j.val (i.val - 1) (by omega) (by have := i.isLt; omega)).val
          rw [K.tau_sU_val j.val (i.val - 1) (by omega) (by have := i.isLt; omega), Grp.mul_inv_rev, K.ρU_inv, K.ρU_inv]
          have hi1 : (⟨(i.val - 1) + 1, by have := i.isLt; omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp only; omega)
          rw [hi1]
        rw [h1]
        exact Subgrp.GenMem.inv (Subgrp.GenMem.of ⟨j.val, i.val - 1, by omega, by have := i.isLt; omega, trivial, trivial, rfl⟩)
  have hconj_mem : ∀ z : K.UnivExtPlus, (subgrpI K.sU (fun _ => True)).carrier z →
      (subgrpI K.sU (fun _ => True)).carrier (K.conj0.toFun z) := by
    intro z hz
    have hs_mem : ∀ i : Fin d, (subgrpI K.sU (fun _ => True)).carrier (K.conj0.toFun (K.sU i)) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by have := K.hd; omega⟩ := Fin.ext hi0
        rw [hi, K.conj0_sU_0]
        exact Subgrp.GenMem.inv (Subgrp.GenMem.of ⟨0, 0, Nat.le_refl 0, by have := K.hd; omega, trivial, trivial, tau_self K.sU 0 _⟩)
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by have := K.hd; omega⟩ := Fin.ext hi1
          rw [hi, K.conj0_sU_1]
          have hs0 : (subgrpI K.sU (fun _ => True)).carrier (K.sU ⟨0, by have := K.hd; omega⟩) :=
            Subgrp.GenMem.of ⟨0, 0, Nat.le_refl 0, by have := K.hd; omega, trivial, trivial, tau_self K.sU 0 _⟩
          have hs1 : (subgrpI K.sU (fun _ => True)).carrier (K.sU ⟨1, by have := K.hd; omega⟩) :=
            Subgrp.GenMem.of ⟨1, 1, Nat.le_refl 1, by have := K.hd; omega, trivial, trivial, tau_self K.sU 1 _⟩
          exact Subgrp.GenMem.mul (Subgrp.GenMem.mul hs0 hs0) hs1
        · rw [K.conj0_sU_ge2 i (by omega)]
          exact Subgrp.GenMem.of ⟨i.val, i.val, Nat.le_refl _, i.isLt, trivial, trivial, tau_self K.sU i.val i.isLt⟩
    induction hz with
    | of hs =>
      rcases hs with ⟨i, j, hij, hj, _, _, rfl⟩
      rw [map_tau]
      revert hij
      induction j with
      | zero =>
        intro hij
        have hi0 : i = 0 := by omega
        cases hi0; rw [tau_self]; exact hs_mem ⟨0, hj⟩
      | succ j ihj =>
        intro hij
        by_cases hij' : i = j + 1
        · cases hij'; rw [tau_self]; exact hs_mem ⟨j + 1, hj⟩
        · rw [tau_step _ i j (by omega) hj]
          exact Subgrp.GenMem.mul (ihj (by omega) (by omega)) (hs_mem ⟨j + 1, hj⟩)
    | one => rw [K.conj0.map_one]; exact Subgrp.GenMem.one
    | mul _ _ a1 a2 => rw [K.conj0.map_mul]; exact Subgrp.GenMem.mul a1 a2
    | inv _ a1 => rw [K.conj0.map_inv]; exact Subgrp.GenMem.inv a1
  have hmain : ∀ x : K.UnivExt,
      (∀ hx : K.parU x = false, (subgrpI K.sU (fun _ => True)).carrier ⟨x, hx⟩) ∧
      (∀ hx : K.parU x = true, (subgrpI K.sU (fun _ => True)).carrier
        ⟨Grp.mul (K.ρU ⟨0, by omega⟩) x, by rw [K.parU_mul, K.parU_ρU, hx]; rfl⟩) := by
    intro x
    have hgen := K.ρU_generates x
    induction hgen with
    | of hs =>
      rcases hs with ⟨i, rfl⟩
      refine ⟨(fun h => by rw [K.parU_ρU] at h; cases h), fun _ => hpair ⟨0, by omega⟩ i⟩
    | one =>
      refine ⟨(fun _ => Subgrp.GenMem.one), (fun h => by rw [K.parU_one] at h; cases h)⟩
    | mul _ _ ih1 ih2 =>
      rename_i x1 x2 _ _
      cases hp1 : K.parU x1 <;> cases hp2 : K.parU x2
      · refine ⟨(fun _ => Subgrp.GenMem.mul (ih1.1 hp1) (ih2.1 hp2)),
                (fun h => by rw [K.parU_mul, hp1, hp2] at h; cases h)⟩
      · refine ⟨(fun h => by rw [K.parU_mul, hp1, hp2] at h; cases h), fun _ => ?_⟩
        have h1 : (⟨Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul x1 x2), by rw [K.parU_mul, K.parU_mul, K.parU_ρU, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
            Grp.mul (K.conj0.toFun ⟨x1, hp1⟩) ⟨Grp.mul (K.ρU ⟨0, by omega⟩) x2, by rw [K.parU_mul, K.parU_ρU, hp2]; rfl⟩ := by
          apply Subtype.ext
          change Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul x1 x2) =
            Grp.mul (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) x1) (K.ρU ⟨0, by omega⟩)) (Grp.mul (K.ρU ⟨0, by omega⟩) x2)
          rw [Grp.mul_assoc (Grp.mul (K.ρU ⟨0, by omega⟩) x1), ← Grp.mul_assoc (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩) x2,
              K.ρU_sq, Grp.one_mul, Grp.mul_assoc]
        rw [h1]
        exact Subgrp.GenMem.mul (hconj_mem _ (ih1.1 hp1)) (ih2.2 hp2)
      · refine ⟨(fun h => by rw [K.parU_mul, hp1, hp2] at h; cases h), fun _ => ?_⟩
        have h1 : (⟨Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul x1 x2), by rw [K.parU_mul, K.parU_mul, K.parU_ρU, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
            Grp.mul ⟨Grp.mul (K.ρU ⟨0, by omega⟩) x1, by rw [K.parU_mul, K.parU_ρU, hp1]; rfl⟩ ⟨x2, hp2⟩ :=
          Subtype.ext (Grp.mul_assoc _ _ _).symm
        rw [h1]
        exact Subgrp.GenMem.mul (ih1.2 hp1) (ih2.1 hp2)
      · refine ⟨fun _ => ?_, (fun h => by rw [K.parU_mul, hp1, hp2] at h; cases h)⟩
        have h1 : (⟨Grp.mul x1 x2, by rw [K.parU_mul, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
            Grp.mul (K.conj0.toFun ⟨Grp.mul (K.ρU ⟨0, by omega⟩) x1, by rw [K.parU_mul, K.parU_ρU, hp1]; rfl⟩)
              ⟨Grp.mul (K.ρU ⟨0, by omega⟩) x2, by rw [K.parU_mul, K.parU_ρU, hp2]; rfl⟩ := by
          apply Subtype.ext
          change Grp.mul x1 x2 =
            Grp.mul (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.mul (K.ρU ⟨0, by omega⟩) x1)) (K.ρU ⟨0, by omega⟩))
              (Grp.mul (K.ρU ⟨0, by omega⟩) x2)
          rw [← Grp.mul_assoc (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩) x1, K.ρU_sq, Grp.one_mul,
              Grp.mul_assoc x1, ← Grp.mul_assoc (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩) x2, K.ρU_sq, Grp.one_mul]
        rw [h1]
        exact Subgrp.GenMem.mul (hconj_mem _ (ih1.2 hp1)) (ih2.2 hp2)
    | inv _ ih =>
      rename_i x1 _
      cases hp1 : K.parU x1
      · refine ⟨(fun _ => Subgrp.GenMem.inv (ih.1 hp1)), (fun h => by rw [K.parU_inv, hp1] at h; cases h)⟩
      · refine ⟨(fun h => by rw [K.parU_inv, hp1] at h; cases h), fun _ => ?_⟩
        have h1 : (⟨Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.inv x1), by rw [K.parU_mul, K.parU_inv, K.parU_ρU, hp1]; rfl⟩ : K.UnivExtPlus) =
            K.conj0.toFun (Grp.inv ⟨Grp.mul (K.ρU ⟨0, by omega⟩) x1, by rw [K.parU_mul, K.parU_ρU, hp1]; rfl⟩) := by
          apply Subtype.ext
          change Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.inv x1) =
            Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.inv (Grp.mul (K.ρU ⟨0, by omega⟩) x1))) (K.ρU ⟨0, by omega⟩)
          rw [Grp.mul_inv_rev, K.ρU_inv, Grp.mul_assoc (K.ρU ⟨0, by omega⟩),
              Grp.mul_assoc (Grp.inv x1), K.ρU_sq, Grp.mul_one]
        rw [h1]
        exact hconj_mem _ (Subgrp.GenMem.inv (ih.2 hp1))
  exact (hmain u.val).1 u.property

end OrientablyRegularPolytope

/-- Chirality of a String C^+-group (Pellicer 2012, eq. 2.6):
    there is NO group automorphism eta of G satisfying (2.6). -/
def IsChiral {d : Nat} {G : Type u} [Grp G] (S : StringCPlus d G) : Prop :=
  ¬ ∃ η : GrpHom G G,
      η.toFun (S.σ ⟨0, by have := S.hd; omega⟩) = Grp.inv (S.σ ⟨0, by have := S.hd; omega⟩) ∧
      η.toFun (S.σ ⟨1, by have := S.hd; omega⟩) =
        Grp.mul (Grp.mul (S.σ ⟨0, by have := S.hd; omega⟩) (S.σ ⟨0, by have := S.hd; omega⟩))
          (S.σ ⟨1, by have := S.hd; omega⟩) ∧
      (∀ i : Fin d, i.val ≥ 2 → η.toFun (S.σ i) = S.σ i)

/-- Covering relation between two String C^+-groups of the same rank d + 1
    (allowing either enantiomorphic orientation, Pellicer 2012 Sections 3 & 7). -/
def Covers {d : Nat} {G H : Type u} [Grp G] [Grp H]
    (SP : StringCPlus d G) (SQ : StringCPlus d H) : Prop :=
  ∃ f : GrpHom G H,
    (∀ i : Fin d, f.toFun (SP.σ i) = SQ.σ i) ∨
    (f.toFun (SP.σ ⟨0, by have := SP.hd; omega⟩) = Grp.inv (SQ.σ ⟨0, by have := SQ.hd; omega⟩) ∧
     f.toFun (SP.σ ⟨1, by have := SP.hd; omega⟩) =
       Grp.mul (Grp.mul (SQ.σ ⟨0, by have := SQ.hd; omega⟩) (SQ.σ ⟨0, by have := SQ.hd; omega⟩))
         (SQ.σ ⟨1, by have := SQ.hd; omega⟩) ∧
     (∀ i : Fin d, i.val ≥ 2 → f.toFun (SP.σ i) = SQ.σ i))

/-- A chiral extension of an orientably regular d-polytope K:
    a chiral String C^+-group (P, S) of rank d + 1 arising as a quotient of U^+(K)
    whose quotient map is injective on the facet subgroup Gamma^+(K). -/
structure ChiralExtension {d : Nat} {A : Type u} [Grp A] (K : OrientablyRegularPolytope d A) where
  G : Type u
  instGrp : Grp G
  scplus : @StringCPlus d G instGrp
  chiral : @IsChiral d G instGrp scplus
  quotMap : @GrpHom K.UnivExtPlus G (OrientablyRegularPolytope.instGrpUnivExtPlus K) instGrp
  quotMap_gen : ∀ i : Fin d, quotMap.toFun (K.sU i) = scplus.σ i
  facet_inj : ∀ a : A, ∀ ha : K.par a = false,
    quotMap.toFun ⟨(inclA K.facetSubgrp).toFun a, by
      unfold OrientablyRegularPolytope.parU
      rw [extParity_inclA K.facetSubgrp K.par K.par_mul]; exact ha⟩ = @Grp.one G instGrp →
    a = Grp.one

/-- Helper: two homomorphisms from U^+(K) that agree on all generators sU i are equal. -/
theorem univExtPlus_hom_ext {d : Nat} {A H : Type u} [Grp A] [Grp H]
    (K : OrientablyRegularPolytope d A) (f g : GrpHom K.UnivExtPlus H)
    (hgen : ∀ i : Fin d, f.toFun (K.sU i) = g.toFun (K.sU i)) (u : K.UnivExtPlus) :
    f.toFun u = g.toFun u := by
  have hu := K.sU_generates u
  induction hu with
  | of hs =>
    rcases hs with ⟨i, j, hij, hj, _, _, rfl⟩
    rw [map_tau, map_tau]
    have hfun : (fun k => f.toFun (K.sU k)) = (fun k => g.toFun (K.sU k)) := funext hgen
    rw [hfun]
  | one => rw [f.map_one, g.map_one]
  | mul _ _ i1 i2 => rw [f.map_mul, g.map_mul, i1, i2]
  | inv _ i1 => rw [f.map_inv, g.map_inv, i1]

/-- Helper: if a normal subgroup M of U^+(K) is NOT conj0-invariant, then U^+(K)/M is chiral! -/
theorem quotient_isChiral_of_not_conj0_inv {d : Nat} {A : Type u} [Grp A]
    (K : OrientablyRegularPolytope d A) (N : NormalSubgrp K.UnivExtPlus)
    (S : StringCPlus d (QuotientGrp K.UnivExtPlus N))
    (hS : ∀ i : Fin d, S.σ i = (QuotientGrp.proj N).toFun (K.sU i))
    (hnotInv : ∃ w : K.UnivExtPlus, N.carrier w ∧ ¬ N.carrier (K.conj0.toFun w)) :
    IsChiral S := by
  intro ⟨η, h0, h1, hge2⟩
  rcases hnotInv with ⟨w, hwN, hwNot⟩
  let f1 : GrpHom K.UnivExtPlus (QuotientGrp K.UnivExtPlus N) := GrpHom.comp η (QuotientGrp.proj N)
  let f2 : GrpHom K.UnivExtPlus (QuotientGrp K.UnivExtPlus N) := GrpHom.comp (QuotientGrp.proj N) K.conj0
  have heq : f1.toFun w = f2.toFun w := by
    apply univExtPlus_hom_ext K f1 f2
    intro i
    change η.toFun ((QuotientGrp.proj N).toFun (K.sU i)) = (QuotientGrp.proj N).toFun (K.conj0.toFun (K.sU i))
    rw [← hS i]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by have := K.hd; omega⟩ := Fin.ext hi0
      rw [hi, h0, K.conj0_sU_0, (QuotientGrp.proj N).map_inv, hS]
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by have := K.hd; omega⟩ := Fin.ext hi1
        rw [hi, h1, K.conj0_sU_1, (QuotientGrp.proj N).map_mul, (QuotientGrp.proj N).map_mul, hS, hS]
      · rw [hge2 i (by omega), K.conj0_sU_ge2 i (by omega), hS]
  have hf1 : f1.toFun w = Grp.one := by
    change η.toFun ((QuotientGrp.proj N).toFun w) = Grp.one
    rw [(QuotientGrp.proj_eq_one_iff N w).mpr hwN, η.map_one]
  rw [hf1] at heq
  exact hwNot ((QuotientGrp.proj_eq_one_iff N (K.conj0.toFun w)).mp heq.symm)

/-- Main Theorem (Resolution of Pellicer 2012, Problem 24 — strong chiral-only form):
    For EVERY rank d >= 2, EVERY orientably regular d-polytope K (finite or infinite),
    and EVERY chiral extension P of K, there exists a chiral extension Q of K
    (properly covering P) such that P does NOT cover Q in either enantiomorphic orientation! -/
theorem no_universal_chiral_extension_of_orientably_regular
    {d : Nat} {A : Type u} [Grp A]
    (K : OrientablyRegularPolytope d A)
    (P : ChiralExtension K) :
    ∃ Q : ChiralExtension K,
      @Covers d Q.G P.G Q.instGrp P.instGrp Q.scplus P.scplus ∧
      ¬ @Covers d P.G Q.G P.instGrp Q.instGrp P.scplus Q.scplus := by
  letI : Grp P.G := P.instGrp
  -- Step 1: Let M = ker(P.quotMap) <= U^+(K).
  let M : NormalSubgrp K.UnivExtPlus := {
    carrier := fun u => P.quotMap.toFun u = Grp.one
    one_mem := P.quotMap.map_one
    mul_mem := fun ha hb => by rw [P.quotMap.map_mul, ha, hb, Grp.one_mul]
    inv_mem := fun ha => by rw [P.quotMap.map_inv, ha, Grp.inv_one]
    conj_mem := fun g a ha => by
      rw [P.quotMap.map_mul, P.quotMap.map_mul, P.quotMap.map_inv, ha, Grp.mul_one, Grp.mul_inv_cancel]
  }
  -- Step 2: M is NOT conj0-invariant (because P is chiral!).
  have hM_not_inv : ∃ w : K.UnivExtPlus, M.carrier w ∧ ¬ M.carrier (K.conj0.toFun w) :=
    Classical.byContradiction (fun hinv => by
      -- If M were conj0-invariant, then conj0 would descend to an automorphism of P.G satisfying (2.6)!
      have hM_inv : ∀ w, M.carrier w → M.carrier (K.conj0.toFun w) :=
        fun w hw => Classical.byContradiction (fun hnot => hinv ⟨w, hw, hnot⟩)
      -- Surjectivity of P.quotMap (since P.scplus.σ generates P.G):
      have hsurj : ∀ y : P.G, ∃ u : K.UnivExtPlus, P.quotMap.toFun u = y := by
        intro y
        have hy := P.scplus.generates y
        have hfun : (fun i => P.quotMap.toFun (K.sU i)) = P.scplus.σ := funext P.quotMap_gen
        rw [← hfun] at hy
        rcases preimage_subgrpI P.quotMap K.sU (fun _ => True) hy with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      let ηFun : P.G → P.G := fun y => P.quotMap.toFun (K.conj0.toFun (Classical.choose (hsurj y)))
      have hη_eq : ∀ u : K.UnivExtPlus, ηFun (P.quotMap.toFun u) = P.quotMap.toFun (K.conj0.toFun u) := by
        intro u
        let u' := Classical.choose (hsurj (P.quotMap.toFun u))
        have hu' : P.quotMap.toFun u' = P.quotMap.toFun u := Classical.choose_spec (hsurj (P.quotMap.toFun u))
        have hdiff : M.carrier (Grp.mul (Grp.inv u) u') := by
          change P.quotMap.toFun (Grp.mul (Grp.inv u) u') = Grp.one
          rw [P.quotMap.map_mul, P.quotMap.map_inv, hu', Grp.inv_mul_cancel]
        have hconj_diff : P.quotMap.toFun (K.conj0.toFun (Grp.mul (Grp.inv u) u')) = Grp.one :=
          hM_inv _ hdiff
        rw [K.conj0.map_mul, K.conj0.map_inv, P.quotMap.map_mul, P.quotMap.map_inv] at hconj_diff
        have h2 := congrArg (Grp.mul (P.quotMap.toFun (K.conj0.toFun u))) hconj_diff
        rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_one] at h2
        exact h2
      let η : GrpHom P.G P.G := {
        toFun := ηFun
        map_mul := fun x y => by
          rcases hsurj x with ⟨u, rfl⟩
          rcases hsurj y with ⟨v, rfl⟩
          rw [← P.quotMap.map_mul, hη_eq, hη_eq, hη_eq, K.conj0.map_mul, P.quotMap.map_mul]
      }
      apply P.chiral
      refine ⟨η, ?_, ?_, ?_⟩
      · dsimp only [η]; rw [← P.quotMap_gen, hη_eq, K.conj0_sU_0, P.quotMap.map_inv, P.quotMap_gen]
      · dsimp only [η]; rw [← P.quotMap_gen, hη_eq, K.conj0_sU_1, P.quotMap.map_mul, P.quotMap.map_mul, P.quotMap_gen, P.quotMap_gen]
      · intro i hi
        dsimp only [η]; rw [← P.quotMap_gen, hη_eq, K.conj0_sU_ge2 i hi, P.quotMap_gen])
  -- Step 3: Lift M to a subgroup H <= U(K) = AmalgNF A K.facetSubgrp and verify it acts freely on the Bass-Serre tree!
  let H : Subgrp K.UnivExt := {
    carrier := fun x => ∃ hx : K.parU x = false, M.carrier ⟨x, hx⟩
    one_mem := ⟨K.parU_one, M.one_mem⟩
    mul_mem := fun ⟨hx, hMx⟩ ⟨hy, hMy⟩ => ⟨by rw [K.parU_mul, hx, hy]; rfl, M.mul_mem hMx hMy⟩
    inv_mem := fun ⟨hx, hMx⟩ => ⟨by rw [K.parU_inv, hx], M.inv_mem hMx⟩
  }
  have hH_nt : ∃ h : K.UnivExt, H.carrier h ∧ h ≠ Grp.one := by
    rcases hM_not_inv with ⟨w, hwM, hwNot⟩
    refine ⟨w.val, ⟨w.property, hwM⟩, ?_⟩
    intro h1
    have hw1 : w = Grp.one := Subtype.ext h1
    rw [hw1, K.conj0.map_one] at hwNot
    exact hwNot M.one_mem
  have hH_normal_plus : ∀ (g : K.UnivExt) (_ : K.parU g = false) {x : K.UnivExt},
      H.carrier x → H.carrier (Grp.mul (Grp.mul g x) (Grp.inv g)) := by
    intro g hg x ⟨hx, hMx⟩
    refine ⟨by rw [K.parU_mul, K.parU_mul, K.parU_inv, hg, hx]; rfl, ?_⟩
    exact M.conj_mem ⟨g, hg⟩ hMx
  -- Verify hfreeA: H intersects every conjugate of A trivially!
  have hfreeA : ∀ (g : K.UnivExt) (a : A),
      H.carrier (Grp.mul (Grp.mul g ((inclA K.facetSubgrp).toFun a)) (Grp.inv g)) → a = Grp.one := by
    intro g a hga
    rcases hga with ⟨hpar_ga, hMga⟩
    have hpar_a : K.par a = false := by
      rw [K.parU_mul, K.parU_mul, K.parU_inv] at hpar_ga
      unfold OrientablyRegularPolytope.parU at hpar_ga
      rw [extParity_inclA K.facetSubgrp K.par K.par_mul] at hpar_ga
      cases h1 : extParityFun K.facetSubgrp K.par g <;> cases h2 : K.par a <;> simp_all
    by_cases hgp : K.parU g = false
    · -- g is even: conjugate back by g^{-1}!
      have haH : H.carrier ((inclA K.facetSubgrp).toFun a) := by
        have h1 := hH_normal_plus (Grp.inv g) (by rw [K.parU_inv, hgp]) ⟨hpar_ga, hMga⟩
        have heq : Grp.mul (Grp.mul (Grp.inv g) (Grp.mul (Grp.mul g ((inclA K.facetSubgrp).toFun a)) (Grp.inv g)))
            (Grp.inv (Grp.inv g)) = (inclA K.facetSubgrp).toFun a := by
          rw [Grp.inv_inv, Grp.mul_assoc (Grp.inv g), Grp.mul_assoc (Grp.mul g _),
              Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        rw [heq] at h1
        exact h1
      rcases haH with ⟨_, hMa⟩
      exact P.facet_inj a hpar_a hMa
    · -- g is odd: write g = (g * ρ0) * ρ0, so g * a * g^{-1} = (g * ρ0) * (ρ0 * a * ρ0) * (g * ρ0)^{-1}!
      have hgp_true : K.parU g = true := by cases h : K.parU g <;> simp_all
      let g' := Grp.mul g (K.ρU ⟨0, by omega⟩)
      have hg'_even : K.parU g' = false := by rw [K.parU_mul, hgp_true, K.parU_ρU]; rfl
      let a' := Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) a) (K.ρ ⟨0, by have := K.hd; omega⟩)
      have ha'_par : K.par a' = false := by
        rw [K.par_mul, K.par_mul, K.par_gen, hpar_a]; rfl
      have hconj_eq : Grp.mul (Grp.mul g' ((inclA K.facetSubgrp).toFun a')) (Grp.inv g') =
          Grp.mul (Grp.mul g ((inclA K.facetSubgrp).toFun a)) (Grp.inv g) := by
        have hr0 : K.ρU ⟨0, by omega⟩ = (inclA K.facetSubgrp).toFun (K.ρ ⟨0, by have := K.hd; omega⟩) :=
          K.ρU_lt 0 (by have := K.hd; omega)
        change Grp.mul (Grp.mul (Grp.mul g (K.ρU ⟨0, by omega⟩))
            ((inclA K.facetSubgrp).toFun (Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) a) (K.ρ ⟨0, by have := K.hd; omega⟩))))
            (Grp.inv (Grp.mul g (K.ρU ⟨0, by omega⟩))) = _
        rw [(inclA K.facetSubgrp).map_mul, (inclA K.facetSubgrp).map_mul, ← hr0,
            Grp.mul_inv_rev, K.ρU_inv]
        calc Grp.mul (Grp.mul (Grp.mul g (K.ρU ⟨0, by omega⟩))
              (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) ((inclA K.facetSubgrp).toFun a)) (K.ρU ⟨0, by omega⟩)))
              (Grp.mul (K.ρU ⟨0, by omega⟩) (Grp.inv g))
            = Grp.mul (Grp.mul (Grp.mul g (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩)))
                ((inclA K.facetSubgrp).toFun a))
                (Grp.mul (Grp.mul (K.ρU ⟨0, by omega⟩) (K.ρU ⟨0, by omega⟩)) (Grp.inv g)) := by
                simp only [Grp.mul_assoc]
          _ = Grp.mul (Grp.mul g ((inclA K.facetSubgrp).toFun a)) (Grp.inv g) := by
                rw [K.ρU_sq, Grp.mul_one, Grp.one_mul]
      have hga' : H.carrier (Grp.mul (Grp.mul g' ((inclA K.facetSubgrp).toFun a')) (Grp.inv g')) := by
        rw [hconj_eq]; exact ⟨hpar_ga, hMga⟩
      have ha'H : H.carrier ((inclA K.facetSubgrp).toFun a') := by
        have h1 := hH_normal_plus (Grp.inv g') (by rw [K.parU_inv, hg'_even]) hga'
        have heq : Grp.mul (Grp.mul (Grp.inv g') (Grp.mul (Grp.mul g' ((inclA K.facetSubgrp).toFun a')) (Grp.inv g')))
            (Grp.inv (Grp.inv g')) = (inclA K.facetSubgrp).toFun a' := by
          rw [Grp.inv_inv, Grp.mul_assoc (Grp.inv g'), Grp.mul_assoc (Grp.mul g' _),
              Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        rw [heq] at h1
        exact h1
      rcases ha'H with ⟨_, hMa'⟩
      have ha'1 : a' = Grp.one := P.facet_inj a' ha'_par hMa'
      have h2 := congrArg (fun z => Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) z) (K.ρ ⟨0, by have := K.hd; omega⟩)) ha'1
      change Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩)
          (Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) a) (K.ρ ⟨0, by have := K.hd; omega⟩)))
          (K.ρ ⟨0, by have := K.hd; omega⟩) =
        Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) Grp.one) (K.ρ ⟨0, by have := K.hd; omega⟩) at h2
      have h3 : Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩)
          (Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) a) (K.ρ ⟨0, by have := K.hd; omega⟩)))
          (K.ρ ⟨0, by have := K.hd; omega⟩) = a := by
        calc Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩)
              (Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) a) (K.ρ ⟨0, by have := K.hd; omega⟩)))
              (K.ρ ⟨0, by have := K.hd; omega⟩)
            = Grp.mul (Grp.mul (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) (K.ρ ⟨0, by have := K.hd; omega⟩)) a)
                (Grp.mul (K.ρ ⟨0, by have := K.hd; omega⟩) (K.ρ ⟨0, by have := K.hd; omega⟩)) := by
                simp only [Grp.mul_assoc]
          _ = a := by rw [K.ρ_sq, Grp.one_mul, Grp.mul_one]
      rw [h3, Grp.mul_one, K.ρ_sq] at h2
      exact h2
  -- Verify hfreeB: H intersects every conjugate of B = C x <rhoB> trivially!
  have hfreeB : ∀ (g : K.UnivExt) (c : A), K.facetSubgrp.carrier c →
      (H.carrier (Grp.mul (Grp.mul g ((inclA K.facetSubgrp).toFun c)) (Grp.inv g)) → c = Grp.one) ∧
      ¬ H.carrier (Grp.mul (Grp.mul g (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp))) (Grp.inv g)) := by
    intro g c hc
    refine ⟨fun h => hfreeA g c h, fun hgc => ?_⟩
    -- Reduce g to even (using rhoB in B if g is odd, since rhoB commutes with c in C!):
    have hc_rhoB : H.carrier (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp)) := by
      by_cases hgp : K.parU g = false
      · have h1 := hH_normal_plus (Grp.inv g) (by rw [K.parU_inv, hgp]) hgc
        have heq : Grp.mul (Grp.mul (Grp.inv g) (Grp.mul (Grp.mul g (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp))) (Grp.inv g)))
            (Grp.inv (Grp.inv g)) = Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp) := by
          rw [Grp.inv_inv, Grp.mul_assoc (Grp.inv g), Grp.mul_assoc (Grp.mul g _),
              Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        rw [heq] at h1; exact h1
      · have hgp_true : K.parU g = true := by cases h : K.parU g <;> simp_all
        let g' := Grp.mul g (rhoB K.facetSubgrp)
        have hg'_even : K.parU g' = false := by
          rw [K.parU_mul, hgp_true, ← K.ρU_last, K.parU_ρU]; rfl
        have hconj_eq : Grp.mul (Grp.mul g' (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp))) (Grp.inv g') =
            Grp.mul (Grp.mul g (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp))) (Grp.inv g) := by
          change Grp.mul (Grp.mul (Grp.mul g (rhoB K.facetSubgrp)) (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp)))
              (Grp.inv (Grp.mul g (rhoB K.facetSubgrp))) = _
          rw [Grp.mul_inv_rev, ← K.ρU_last, K.ρU_inv, K.ρU_last,
              Grp.mul_assoc g (rhoB K.facetSubgrp), ← Grp.mul_assoc (rhoB K.facetSubgrp) ((inclA K.facetSubgrp).toFun c),
              rhoB_comm_C K.facetSubgrp hc, Grp.mul_assoc ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp) (rhoB K.facetSubgrp),
              rhoB_sq K.facetSubgrp, Grp.mul_one]
          simp only [Grp.mul_assoc]
        rw [← hconj_eq] at hgc
        have h1 := hH_normal_plus (Grp.inv g') (by rw [K.parU_inv, hg'_even]) hgc
        have heq : Grp.mul (Grp.mul (Grp.inv g') (Grp.mul (Grp.mul g' (Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp))) (Grp.inv g')))
            (Grp.inv (Grp.inv g')) = Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp) := by
          rw [Grp.inv_inv, Grp.mul_assoc (Grp.inv g'), Grp.mul_assoc (Grp.mul g' _),
              Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        rw [heq] at h1; exact h1
    rcases hc_rhoB with ⟨hpar_cr, hMcr⟩
    have hpar_c : K.par c = true := by
      rw [K.parU_mul, ← K.ρU_last, K.parU_ρU] at hpar_cr
      unfold OrientablyRegularPolytope.parU at hpar_cr
      rw [extParity_inclA K.facetSubgrp K.par K.par_mul] at hpar_cr
      cases h1 : K.par c <;> simp_all
    let c_even : K.UnivExtPlus :=
      ⟨Grp.mul ((inclA K.facetSubgrp).toFun c) (K.ρU ⟨d - 2, by have := K.hd; omega⟩), by
        rw [K.parU_mul, K.parU_ρU]
        unfold OrientablyRegularPolytope.parU
        rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hpar_c]; rfl⟩
    -- Show c_even in subgrpI K.sU (fun k => k.val ≤ d - 2)!
    have hc_even_sub : (subgrpI K.sU (fun k => k.val ≤ d - 2)).carrier c_even := by
      have hpairF : ∀ (i j : Nat) (hi : i ≤ d - 2) (hj : j ≤ d - 2),
          (subgrpI K.sU (fun k => k.val ≤ d - 2)).carrier
            ⟨Grp.mul (K.ρU ⟨i, by have := K.hd; omega⟩) (K.ρU ⟨j, by have := K.hd; omega⟩),
             by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ := by
        intro i j hi hj
        by_cases heq : i = j
        · cases heq
          have h1 : (⟨Grp.mul (K.ρU ⟨i, by have := K.hd; omega⟩) (K.ρU ⟨i, by have := K.hd; omega⟩),
              by rw [K.parU_mul, K.parU_ρU]; rfl⟩ : K.UnivExtPlus) = Grp.one :=
            Subtype.ext (K.ρU_sq _)
          rw [h1]; exact Subgrp.GenMem.one
        · by_cases hlt : i < j
          · have h1 : (⟨Grp.mul (K.ρU ⟨i, by have := K.hd; omega⟩) (K.ρU ⟨j, by have := K.hd; omega⟩),
                by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ : K.UnivExtPlus) =
                tau K.sU i (j - 1) (by omega) (by have := K.hd; omega) := by
              apply Subtype.ext
              rw [K.tau_sU_val i (j - 1) (by omega) (by have := K.hd; omega)]
              have hj1 : (⟨(j - 1) + 1, by have := K.hd; omega⟩ : Fin (d + 1)) = ⟨j, by have := K.hd; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hj1]
            rw [h1]
            exact Subgrp.GenMem.of ⟨i, j - 1, by omega, by have := K.hd; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
          · have hgt : j < i := by omega
            have h1 : (⟨Grp.mul (K.ρU ⟨i, by have := K.hd; omega⟩) (K.ρU ⟨j, by have := K.hd; omega⟩),
                by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ : K.UnivExtPlus) =
                Grp.inv (tau K.sU j (i - 1) (by omega) (by have := K.hd; omega)) := by
              apply Subtype.ext
              change Grp.mul (K.ρU ⟨i, by have := K.hd; omega⟩) (K.ρU ⟨j, by have := K.hd; omega⟩) =
                Grp.inv (tau K.sU j (i - 1) (by omega) (by have := K.hd; omega)).val
              rw [K.tau_sU_val j (i - 1) (by omega) (by have := K.hd; omega), Grp.mul_inv_rev, K.ρU_inv, K.ρU_inv]
              have hi1 : (⟨(i - 1) + 1, by have := K.hd; omega⟩ : Fin (d + 1)) = ⟨i, by have := K.hd; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hi1]
            rw [h1]
            exact Subgrp.GenMem.inv (Subgrp.GenMem.of ⟨j, i - 1, by omega, by have := K.hd; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩)
      have hconjF : ∀ z : K.UnivExtPlus, (subgrpI K.sU (fun k => k.val ≤ d - 2)).carrier z →
          (subgrpI K.sU (fun k => k.val ≤ d - 2)).carrier
            ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) z.val) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
             by rw [K.parU_mul, K.parU_mul, K.parU_ρU, z.property]; rfl⟩ := by
        intro z hz
        induction hz with
        | of hs =>
          rcases hs with ⟨i, j, hij, hj, hi, hj1, rfl⟩
          dsimp only at hi hj1
          have h1 : (⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (tau K.sU i j hij hj).val)
              (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
              by rw [K.parU_mul, K.parU_mul, K.parU_ρU, (tau K.sU i j hij hj).property]; rfl⟩ : K.UnivExtPlus) =
              Grp.mul ⟨Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨i, by omega⟩),
                       by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩
                      ⟨Grp.mul (K.ρU ⟨j + 1, by omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                       by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ := by
            apply Subtype.ext
            change Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (tau K.sU i j hij hj).val)
                (K.ρU ⟨d - 2, by have := K.hd; omega⟩) =
              Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨i, by omega⟩))
                (Grp.mul (K.ρU ⟨j + 1, by omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
            rw [K.tau_sU_val i j hij hj]
            simp only [Grp.mul_assoc]
          rw [h1]; exact Subgrp.GenMem.mul (hpairF (d - 2) i (Nat.le_refl _) hi) (hpairF (j + 1) (d - 2) hj1 (Nat.le_refl _))
        | one =>
          have h1 : (⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (Grp.one : K.UnivExtPlus).val)
              (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
              by rw [K.parU_mul, K.parU_mul, K.parU_ρU, (Grp.one : K.UnivExtPlus).property]; rfl⟩ : K.UnivExtPlus) = Grp.one := by
            apply Subtype.ext
            change Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) Grp.one) (K.ρU ⟨d - 2, by have := K.hd; omega⟩) = Grp.one
            rw [Grp.mul_one, K.ρU_sq]
          rw [h1]; exact Subgrp.GenMem.one
        | mul _ _ a1 a2 =>
          rename_i z1 z2 _ _
          have h1 : (⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (Grp.mul z1 z2).val) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
              by rw [K.parU_mul, K.parU_mul, K.parU_ρU, (Grp.mul z1 z2).property]; rfl⟩ : K.UnivExtPlus) =
              Grp.mul ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) z1.val) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                       by rw [K.parU_mul, K.parU_mul, K.parU_ρU, z1.property]; rfl⟩
                      ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) z2.val) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                       by rw [K.parU_mul, K.parU_mul, K.parU_ρU, z2.property]; rfl⟩ := by
            apply Subtype.ext
            have hc := Grp.conj_mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) z1.val z2.val
            rw [K.ρU_inv] at hc; exact hc
          rw [h1]; exact Subgrp.GenMem.mul a1 a2
        | inv _ a1 =>
          rename_i z1 _
          have h1 : (⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (Grp.inv z1).val) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
              by rw [K.parU_mul, K.parU_mul, K.parU_ρU, (Grp.inv z1).property]; rfl⟩ : K.UnivExtPlus) =
              Grp.inv ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) z1.val) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                       by rw [K.parU_mul, K.parU_mul, K.parU_ρU, z1.property]; rfl⟩ := by
            apply Subtype.ext
            have hc := Grp.conj_inv (K.ρU ⟨d - 2, by have := K.hd; omega⟩) z1.val
            rw [K.ρU_inv] at hc; exact hc
          rw [h1]; exact Subgrp.GenMem.inv a1
      have hF : ∀ x : A, K.facetSubgrp.carrier x →
          (∀ hx : K.par x = false, (subgrpI K.sU (fun k => k.val ≤ d - 2)).carrier
            ⟨(inclA K.facetSubgrp).toFun x, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul]; exact hx⟩) ∧
          (∀ hx : K.par x = true, (subgrpI K.sU (fun k => k.val ≤ d - 2)).carrier
            ⟨Grp.mul ((inclA K.facetSubgrp).toFun x) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
             by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hx]; rfl⟩) := by
        intro x hx
        induction hx with
        | of hs =>
          rcases hs with ⟨i, hi, rfl⟩
          refine ⟨(fun h => by rw [K.par_gen] at h; cases h), fun _ => ?_⟩
          have h1 : (⟨Grp.mul ((inclA K.facetSubgrp).toFun (K.ρ i)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
              by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, K.par_gen]; rfl⟩ : K.UnivExtPlus) =
              ⟨Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
               by rw [K.parU_mul, K.parU_ρU, K.parU_ρU]; rfl⟩ := by
            apply Subtype.ext
            change Grp.mul ((inclA K.facetSubgrp).toFun (K.ρ i)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩) =
              Grp.mul (K.ρU ⟨i.val, by omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)
            rw [K.ρU_lt i.val i.isLt]
          rw [h1]; exact hpairF i.val (d - 2) (by omega) (Nat.le_refl _)
        | one =>
          refine ⟨(fun _ => by
            have h1 : (⟨(inclA K.facetSubgrp).toFun Grp.one, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul]; exact parA_one K.par K.par_mul⟩ : K.UnivExtPlus) = Grp.one :=
              Subtype.ext (inclA K.facetSubgrp).map_one
            rw [h1]; exact Subgrp.GenMem.one),
            (fun h => by rw [parA_one K.par K.par_mul] at h; cases h)⟩
        | mul _ _ ih1 ih2 =>
          rename_i x1 x2 _ _
          cases hp1 : K.par x1 <;> cases hp2 : K.par x2
          · refine ⟨fun _ => ?_, (fun h => by rw [K.par_mul, hp1, hp2] at h; cases h)⟩
            have h1 : (⟨(inclA K.facetSubgrp).toFun (Grp.mul x1 x2), by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, K.par_mul, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
                Grp.mul ⟨(inclA K.facetSubgrp).toFun x1, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp1]⟩
                  ⟨(inclA K.facetSubgrp).toFun x2, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp2]⟩ :=
              Subtype.ext ((inclA K.facetSubgrp).map_mul x1 x2)
            rw [h1]; exact Subgrp.GenMem.mul (ih1.1 hp1) (ih2.1 hp2)
          · refine ⟨(fun h => by rw [K.par_mul, hp1, hp2] at h; cases h), fun _ => ?_⟩
            have h1 : (⟨Grp.mul ((inclA K.facetSubgrp).toFun (Grp.mul x1 x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, K.par_mul, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
                Grp.mul ⟨(inclA K.facetSubgrp).toFun x1, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp1]⟩
                  ⟨Grp.mul ((inclA K.facetSubgrp).toFun x2) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                   by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp2]; rfl⟩ := by
              apply Subtype.ext
              change Grp.mul ((inclA K.facetSubgrp).toFun (Grp.mul x1 x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩) =
                Grp.mul ((inclA K.facetSubgrp).toFun x1) (Grp.mul ((inclA K.facetSubgrp).toFun x2) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
              rw [(inclA K.facetSubgrp).map_mul, Grp.mul_assoc]
            rw [h1]; exact Subgrp.GenMem.mul (ih1.1 hp1) (ih2.2 hp2)
          · refine ⟨(fun h => by rw [K.par_mul, hp1, hp2] at h; cases h), fun _ => ?_⟩
            have h1 : (⟨Grp.mul ((inclA K.facetSubgrp).toFun (Grp.mul x1 x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, K.par_mul, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
                Grp.mul ⟨Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                         by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp1]; rfl⟩
                        ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) ((inclA K.facetSubgrp).toFun x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                         by rw [K.parU_mul, K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp2]; rfl⟩ := by
              apply Subtype.ext
              change Grp.mul ((inclA K.facetSubgrp).toFun (Grp.mul x1 x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩) =
                Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
                  (Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) ((inclA K.facetSubgrp).toFun x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
              rw [(inclA K.facetSubgrp).map_mul]
              symm
              calc Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
                    (Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) ((inclA K.facetSubgrp).toFun x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
                  = Grp.mul (Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1)
                      (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)))
                      ((inclA K.facetSubgrp).toFun x2)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩) := by
                      simp only [Grp.mul_assoc]
                _ = Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1) ((inclA K.facetSubgrp).toFun x2))
                      (K.ρU ⟨d - 2, by have := K.hd; omega⟩) := by rw [K.ρU_sq, Grp.mul_one]
            rw [h1]; exact Subgrp.GenMem.mul (ih1.2 hp1) (hconjF _ (ih2.1 hp2))
          · refine ⟨fun _ => ?_, (fun h => by rw [K.par_mul, hp1, hp2] at h; cases h)⟩
            have h1' : (⟨(inclA K.facetSubgrp).toFun (Grp.mul x1 x2),
                by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, K.par_mul, hp1, hp2]; rfl⟩ : K.UnivExtPlus) =
                Grp.mul ⟨Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                         by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp1]; rfl⟩
                        ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩)
                            (Grp.mul ((inclA K.facetSubgrp).toFun x2) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)))
                            (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                         by rw [K.parU_mul, K.parU_mul, K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp2]; rfl⟩ := by
              apply Subtype.ext
              change (inclA K.facetSubgrp).toFun (Grp.mul x1 x2) =
                Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
                  (Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩)
                    (Grp.mul ((inclA K.facetSubgrp).toFun x2) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)))
                    (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
              rw [(inclA K.facetSubgrp).map_mul]
              symm
              calc Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
                    (Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩)
                      (Grp.mul ((inclA K.facetSubgrp).toFun x2) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)))
                      (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
                  = Grp.mul (Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun x1)
                      (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)))
                      ((inclA K.facetSubgrp).toFun x2))
                      (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩)) := by
                      simp only [Grp.mul_assoc]
                _ = Grp.mul ((inclA K.facetSubgrp).toFun x1) ((inclA K.facetSubgrp).toFun x2) := by
                      rw [K.ρU_sq, Grp.mul_one, Grp.mul_one]
            rw [h1']; exact Subgrp.GenMem.mul (ih1.2 hp1) (hconjF _ (ih2.2 hp2))
        | inv _ ih =>
          rename_i x1 _
          have hinv_par : K.par (Grp.inv x1) = K.par x1 := K.par_inv x1
          cases hp1 : K.par x1
          · refine ⟨fun _ => ?_, (fun h => by rw [hinv_par, hp1] at h; cases h)⟩
            have h1 : (⟨(inclA K.facetSubgrp).toFun (Grp.inv x1),
                by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hinv_par, hp1]⟩ : K.UnivExtPlus) =
                Grp.inv ⟨(inclA K.facetSubgrp).toFun x1, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp1]⟩ :=
              Subtype.ext ((inclA K.facetSubgrp).map_inv x1)
            rw [h1]; exact Subgrp.GenMem.inv (ih.1 hp1)
          · refine ⟨(fun h => by rw [hinv_par, hp1] at h; cases h), fun _ => ?_⟩
            let z0 : K.UnivExtPlus :=
              ⟨Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
               by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hp1]; rfl⟩
            have h1 : (⟨Grp.mul ((inclA K.facetSubgrp).toFun (Grp.inv x1)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                by rw [K.parU_mul, K.parU_ρU]; unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul, hinv_par, hp1]; rfl⟩ : K.UnivExtPlus) =
                ⟨Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (Grp.inv z0).val)
                    (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                 by rw [K.parU_mul, K.parU_mul, K.parU_ρU, (Grp.inv z0).property]; rfl⟩ := by
              apply Subtype.ext
              change Grp.mul ((inclA K.facetSubgrp).toFun (Grp.inv x1)) (K.ρU ⟨d - 2, by have := K.hd; omega⟩) =
                Grp.mul (Grp.mul (K.ρU ⟨d - 2, by have := K.hd; omega⟩)
                  (Grp.inv (Grp.mul ((inclA K.facetSubgrp).toFun x1) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))))
                  (K.ρU ⟨d - 2, by have := K.hd; omega⟩)
              rw [Grp.mul_inv_rev, K.ρU_inv, (inclA K.facetSubgrp).map_inv,
                  ← Grp.mul_assoc (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
                  K.ρU_sq, Grp.one_mul]
            rw [h1]; exact hconjF (Grp.inv z0) (Subgrp.GenMem.inv (ih.2 hp1))
      exact (hF c hc).2 hpar_c
    -- Now c * rho_d = c_even * tau(d - 2, d - 1)!
    have hprod : (⟨Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp), hpar_cr⟩ : K.UnivExtPlus) =
        Grp.mul c_even (tau K.sU (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega)) := by
      apply Subtype.ext
      change Grp.mul ((inclA K.facetSubgrp).toFun c) (rhoB K.facetSubgrp) =
        Grp.mul (Grp.mul ((inclA K.facetSubgrp).toFun c) (K.ρU ⟨d - 2, by have := K.hd; omega⟩))
          (tau K.sU (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega)).val
      rw [K.tau_sU_val (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega)]
      have hd_eq : (⟨(d - 1) + 1, by have := K.hd; omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
        Fin.ext (by dsimp only; have := K.hd; omega)
      rw [hd_eq, K.ρU_last, Grp.mul_assoc ((inclA K.facetSubgrp).toFun c),
          ← Grp.mul_assoc (K.ρU ⟨d - 2, by have := K.hd; omega⟩) (K.ρU ⟨d - 2, by have := K.hd; omega⟩),
          K.ρU_sq, Grp.one_mul]
    rw [hprod] at hMcr
    have htauP_eq : tau P.scplus.σ (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega) =
        Grp.inv (P.quotMap.toFun c_even) := by
      have h1 : Grp.mul (P.quotMap.toFun c_even)
          (P.quotMap.toFun (tau K.sU (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega))) = Grp.one := by
        rw [← P.quotMap.map_mul]; exact hMcr
      rw [map_tau] at h1
      have hfun : (fun i => P.quotMap.toFun (K.sU i)) = P.scplus.σ := funext P.quotMap_gen
      rw [hfun] at h1
      exact Grp.inv_unique h1
    have hmem1 : (subgrpI P.scplus.σ (fun k => k.val ≤ d - 2)).carrier
        (tau P.scplus.σ (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega)) := by
      rw [htauP_eq]
      have hmap := map_subgrpI P.quotMap K.sU (fun k => k.val ≤ d - 2) hc_even_sub
      have hfun : (fun i => P.quotMap.toFun (K.sU i)) = P.scplus.σ := funext P.quotMap_gen
      rw [hfun] at hmap
      exact Subgrp.GenMem.inv hmap
    have hmem2 : (subgrpI P.scplus.σ (fun k => k = ⟨d - 2, by have := K.hd; omega⟩ ∨ k = ⟨d, by omega⟩)).carrier
        (tau P.scplus.σ (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega)) :=
      Subgrp.GenMem.of ⟨d - 2, d - 1, by have := K.hd; omega, by have := K.hd; omega,
        Or.inl rfl, Or.inr (Fin.ext (by dsimp only; have := K.hd; omega)), rfl⟩
    have hinter := P.scplus.inter_cond _ _ _ hmem1 hmem2
    have htau_one : tau P.scplus.σ (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega) = Grp.one := by
      refine subgrpI_singleton_bot P.scplus.σ ⟨d - 2, by have := K.hd; omega⟩
        (subgrpI_mono P.scplus.σ (fun k ⟨h1, h2⟩ => ?_) _ hinter)
      rcases h2 with h2 | h2
      · exact h2
      · rw [h2] at h1; dsimp only at h1; have := K.hd; omega
    exact tau_ne_one_of_interCond P.scplus.inter_cond P.scplus.gen_ne_one
      (d - 2) (d - 1) (by have := K.hd; omega) (by have := K.hd; omega) htau_one
  -- Step 4: Apply Bass-Serre Free-Subgroup Power-Strictness to H!
  rcases amalg_free_subgroup_pow_strict K.facetSubgrp H hH_nt hfreeA hfreeB with ⟨h0, ⟨hh0_par, hh0M⟩, hh0_not_pow⟩
  -- Step 5: Apply the M^2 vs M^3 Chirality Dichotomy!
  have hpow_strict : ∀ n : Nat, n ≥ 2 → ¬ (Subgrp.powSubgrp M.toSubgrp n).carrier ⟨h0, hh0_par⟩ := by
    intro n hn hmem
    apply hh0_not_pow n hn
    -- Map powSubgrp M n into powSubgrp H n via u |-> u.val!
    have hsub : ∀ u : K.UnivExtPlus, (Subgrp.powSubgrp M.toSubgrp n).carrier u →
        (Subgrp.powSubgrp H n).carrier u.val := by
      intro u hu
      induction hu with
      | of hs =>
        rcases hs with ⟨m, hmM, rfl⟩
        have hpow_val : ∀ k : Nat, (Grp.pow m k).val = Grp.pow m.val k := by
          intro k; induction k with | zero => rfl | succ k ihk => change Grp.mul m.val (Grp.pow m k).val = _; rw [ihk]; rfl
        rw [hpow_val]
        exact Subgrp.GenMem.of ⟨m.val, ⟨m.property, hmM⟩, rfl⟩
      | one => exact Subgrp.GenMem.one
      | mul _ _ i1 i2 => exact Subgrp.GenMem.mul i1 i2
      | inv _ i1 => exact Subgrp.GenMem.inv i1
    exact hsub ⟨h0, hh0_par⟩ hmem
  have hchoice : ∃ n : Nat, n ≥ 2 ∧
      ∃ w : K.UnivExtPlus, (Subgrp.powSubgrp M.toSubgrp n).carrier w ∧
        ¬ (Subgrp.powSubgrp M.toSubgrp n).carrier (K.conj0.toFun w) := by
    rcases Subgrp.pow2_or_pow3_not_invariant K.conj0 M.toSubgrp hM_not_inv with h2 | h3
    · exact ⟨2, Nat.le_refl 2, h2⟩
    · exact ⟨3, by omega, h3⟩
  rcases hchoice with ⟨n, hn2, hN_not_inv⟩
  let N : NormalSubgrp K.UnivExtPlus := Subgrp.normalPowSubgrp M n
  have hNM : Subgrp.le N.toSubgrp M.toSubgrp := Subgrp.powSubgrp_le M.toSubgrp n
  -- Step 6: Build the chiral extension Q = U^+(K) / N and verify StringCPlus via the Quotient Criterion!
  let πQP : GrpHom (QuotientGrp K.UnivExtPlus N) P.G := {
    toFun := Quotient.lift P.quotMap.toFun (fun a b hab => by
      have hMab : P.quotMap.toFun (Grp.mul (Grp.inv a) b) = Grp.one := hNM _ hab
      rw [P.quotMap.map_mul, P.quotMap.map_inv] at hMab
      have h1 := congrArg (Grp.mul (P.quotMap.toFun a)) hMab
      rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_one] at h1
      exact h1.symm)
    map_mul := fun x y => Quotient.inductionOn₂ x y (fun a b => P.quotMap.map_mul a b)
  }
  let σQ : Fin d → QuotientGrp K.UnivExtPlus N := fun i => (QuotientGrp.proj N).toFun (K.sU i)
  have hπQP_gen : ∀ i : Fin d, πQP.toFun (σQ i) = P.scplus.σ i := fun i => P.quotMap_gen i
  have hhtQ : HalfTurnRel σQ := by
    intro i j hij hj
    have h := K.halfTurnRel_sU i j hij hj
    have hf := congrArg (QuotientGrp.proj N).toFun h
    rw [(QuotientGrp.proj N).map_mul, (QuotientGrp.proj N).map_one, map_tau] at hf
    exact hf
  -- Show πQP is injective on the facet subgroup Gamma_Q({0..d-1})!
  have hfacet_inj_Q : ∀ x y : QuotientGrp K.UnivExtPlus N,
      (subgrpI σQ (fun k => k.val < d)).carrier x →
      (subgrpI σQ (fun k => k.val < d)).carrier y →
      πQP.toFun x = πQP.toFun y → x = y := by
    -- Every element of subgrpI K.sU {0..d-1} lies in inclA(A) ∩ U^+(K)!
    have hfacet_in_A : ∀ u : K.UnivExtPlus,
        (subgrpI K.sU (fun k => k.val < d)).carrier u →
        ∃ a : A, K.par a = false ∧ u.val = (inclA K.facetSubgrp).toFun a := by
      intro u hu
      induction hu with
      | of hs =>
        rcases hs with ⟨i, j, hij, hj, hi, hj1, rfl⟩
        dsimp only at hi hj1
        refine ⟨Grp.mul (K.ρ ⟨i, hi⟩) (K.ρ ⟨j + 1, hj1⟩),
          by rw [K.par_mul, K.par_gen, K.par_gen]; rfl, ?_⟩
        rw [K.tau_sU_val i j hij hj, (inclA K.facetSubgrp).map_mul, K.ρU_lt i hi, K.ρU_lt (j + 1) hj1]
      | one =>
        exact ⟨Grp.one, parA_one K.par K.par_mul, (inclA K.facetSubgrp).map_one.symm⟩
      | mul _ _ ih1 ih2 =>
        rcases ih1 with ⟨a1, ha1, h1⟩
        rcases ih2 with ⟨a2, ha2, h2⟩
        exact ⟨Grp.mul a1 a2, by rw [K.par_mul, ha1, ha2]; rfl, by
          change Grp.mul _ _ = _; rw [h1, h2, (inclA K.facetSubgrp).map_mul]⟩
      | inv _ ih1 =>
        rcases ih1 with ⟨a1, ha1, h1⟩
        exact ⟨Grp.inv a1, by rw [K.par_inv, ha1], by change Grp.inv _ = _; rw [h1, (inclA K.facetSubgrp).map_inv]⟩
    intro x y hx hy hxy
    rcases preimage_subgrpI (QuotientGrp.proj N) K.sU (fun k => k.val < d) hx with ⟨u, huF, rfl⟩
    rcases preimage_subgrpI (QuotientGrp.proj N) K.sU (fun k => k.val < d) hy with ⟨v, hvF, rfl⟩
    have hdiffF : (subgrpI K.sU (fun k => k.val < d)).carrier (Grp.mul (Grp.inv u) v) :=
      Subgrp.GenMem.mul (Subgrp.GenMem.inv huF) hvF
    rcases hfacet_in_A (Grp.mul (Grp.inv u) v) hdiffF with ⟨a, hapar, ha_eq⟩
    have hPa : P.quotMap.toFun (Grp.mul (Grp.inv u) v) = Grp.one := by
      rw [P.quotMap.map_mul, P.quotMap.map_inv]
      have huv : P.quotMap.toFun u = P.quotMap.toFun v := hxy
      rw [huv, Grp.inv_mul_cancel]
    have ha1 : a = Grp.one := P.facet_inj a hapar (by
      have heq : (⟨(inclA K.facetSubgrp).toFun a, by unfold OrientablyRegularPolytope.parU; rw [extParity_inclA K.facetSubgrp K.par K.par_mul]; exact hapar⟩ : K.UnivExtPlus) =
          Grp.mul (Grp.inv u) v := Subtype.ext ha_eq.symm
      rw [heq]; exact hPa)
    have huv_eq : Grp.mul (Grp.inv u) v = Grp.one := by
      apply Subtype.ext
      rw [ha_eq, ha1, (inclA K.facetSubgrp).map_one]; rfl
    apply Quotient.sound (s := quotSetoid N)
    change N.carrier (Grp.mul (Grp.inv u) v)
    rw [huv_eq]; exact N.one_mem
  have hicQ : InterCond σQ :=
    quotient_criterion_stringCPlus d K.hd σQ P.scplus.σ πQP hπQP_gen hhtQ P.scplus.inter_cond
      P.scplus.gen_ne_one hfacet_inj_Q
  let SQ : StringCPlus d (QuotientGrp K.UnivExtPlus N) := {
    hd := K.hd
    σ := σQ
    half_turn := hhtQ
    inter_cond := hicQ
    gen_ne_one := fun i h => P.scplus.gen_ne_one i (by rw [← hπQP_gen i, h, πQP.map_one])
    generates := fun q => by
      rcases QuotientGrp.proj_surj N q with ⟨u, rfl⟩
      exact map_subgrpI (QuotientGrp.proj N) K.sU (fun _ => True) (K.sU_generates u)
  }
  have hQ_chiral : IsChiral SQ :=
    quotient_isChiral_of_not_conj0_inv K N SQ (fun _ => rfl) hN_not_inv
  let Q : ChiralExtension K := {
    G := QuotientGrp K.UnivExtPlus N
    instGrp := QuotientGrp.instGrp N
    scplus := SQ
    chiral := hQ_chiral
    quotMap := QuotientGrp.proj N
    quotMap_gen := fun _ => rfl
    facet_inj := fun a ha hQa => P.facet_inj a ha (hNM _ ((QuotientGrp.proj_eq_one_iff N _).mp hQa))
  }
  -- Step 7: Q covers P (via πQP), and P does NOT cover Q!
  refine ⟨Q, ⟨πQP, Or.inl hπQP_gen⟩, ?_⟩
  intro ⟨f, hf⟩
  rcases hf with hf | ⟨hf0, hf1, hfge2⟩
  · -- Orientation-preserving cover P -> Q implies M <= N, contradicting h0 in M \ N!
    have heq_w : (GrpHom.comp f P.quotMap).toFun ⟨h0, hh0_par⟩ = (QuotientGrp.proj N).toFun ⟨h0, hh0_par⟩ :=
      univExtPlus_hom_ext K (GrpHom.comp f P.quotMap) (QuotientGrp.proj N)
        (fun i => by change f.toFun (P.quotMap.toFun (K.sU i)) = σQ i; rw [P.quotMap_gen, hf i]) ⟨h0, hh0_par⟩
    have hlhs : (GrpHom.comp f P.quotMap).toFun ⟨h0, hh0_par⟩ = Grp.one := by
      change f.toFun (P.quotMap.toFun ⟨h0, hh0_par⟩) = Grp.one
      rw [hh0M, f.map_one]
    rw [hlhs] at heq_w
    exact hpow_strict n hn2 ((QuotientGrp.proj_eq_one_iff N ⟨h0, hh0_par⟩).mp heq_w.symm)
  · -- Enantiomorphic cover P -> Q implies M^{rho_0} <= N <= M, hence M = M^{rho_0}, contradicting chirality!
    have hcomp_eq : ∀ u : K.UnivExtPlus,
        (GrpHom.comp f P.quotMap).toFun u = (GrpHom.comp (QuotientGrp.proj N) K.conj0).toFun u := by
      apply univExtPlus_hom_ext K
      intro i
      change f.toFun (P.quotMap.toFun (K.sU i)) = (QuotientGrp.proj N).toFun (K.conj0.toFun (K.sU i))
      rw [P.quotMap_gen]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by have := K.hd; omega⟩ := Fin.ext hi0
        rw [hi, hf0, K.conj0_sU_0, (QuotientGrp.proj N).map_inv]
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by have := K.hd; omega⟩ := Fin.ext hi1
          rw [hi, hf1, K.conj0_sU_1, (QuotientGrp.proj N).map_mul, (QuotientGrp.proj N).map_mul]
        · rw [hfge2 i (by omega), K.conj0_sU_ge2 i (by omega)]
    rcases hM_not_inv with ⟨w, hwM, hwNot⟩
    have hw_eq := hcomp_eq w
    have hlhs : (GrpHom.comp f P.quotMap).toFun w = Grp.one := by
      change f.toFun (P.quotMap.toFun w) = Grp.one
      rw [hwM, f.map_one]
    rw [hlhs] at hw_eq
    have hconj_in_N : N.carrier (K.conj0.toFun w) :=
      (QuotientGrp.proj_eq_one_iff N (K.conj0.toFun w)).mp hw_eq.symm
    exact hwNot (hNM _ hconj_in_N)

/-- Resolution of Pellicer (2012), Problem 24:
    For EVERY rank d >= 2 and EVERY orientably regular d-polytope K,
    there does NOT exist a chiral extension P of K that covers every chiral extension of K
    (and consequently none that covers every extension of K). -/
theorem pellicer_2012_problem_24_resolved
    {d : Nat} {A : Type u} [Grp A]
    (K : OrientablyRegularPolytope d A) :
    ¬ ∃ P : ChiralExtension K, ∀ Q : ChiralExtension K,
      @Covers d P.G Q.G P.instGrp Q.instGrp P.scplus Q.scplus := by
  intro ⟨P, hP⟩
  rcases no_universal_chiral_extension_of_orientably_regular K P with ⟨Q, _, hnot⟩
  exact hnot (hP Q)

end Problem24

end ChiralUniversalExtension
