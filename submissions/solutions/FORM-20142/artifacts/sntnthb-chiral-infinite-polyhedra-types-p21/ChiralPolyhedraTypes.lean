/-
  Complete Resolution of Pellicer (2012), Problem 21:
  Infinite Chiral Maps and Polyhedra of Prescribed Schlafli Type {p, q}.

  Paper: Daniel Pellicer, "Developments and open problems on chiral polytopes",
  Ars Mathematica Contemporanea, Vol. 5, No. 2 (2012), pp. 333-354.
  DOI: 10.26493/1855-3974.183.8a2

  Main Theorem (`pellicer_problem_21`):
  For all p, q in {3, 4, ...} U {infty}:
  (1) If 1/p + 1/q < 1/2 (hyperbolic), there exists an infinite chiral polyhedron
      (and hence an infinite chiral map) of Schlafli type {p, q}.
  (2) If 1/p + 1/q >= 1/2 (spherical or Euclidean), there is no infinite chiral map
      (and hence no infinite chiral polyhedron) of Schlafli type {p, q}.

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, standard axioms only.
-/

namespace PellicerProblem21

-- ============================================================================
-- Section 1: Exact Definitions (Pellicer 2012, Sections 2 and 6)
-- ============================================================================

/-- Schlafli entries p, q in {3, 4, ...} U {infty}. -/
inductive SchlafliVal where
  | fin (n : Nat) (h : n ≥ 3)
  | infty
  deriving DecidableEq

/-- Hyperbolicity condition 1/p + 1/q < 1/2 (with 1/infty = 0). -/
def isHyperbolic : SchlafliVal → SchlafliVal → Prop
  | .fin p _, .fin q _ => 2 * p + 2 * q < p * q
  | .infty, _ => True
  | _, .infty => True

/-- Self-contained group class (Init-only). -/
class Grp (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

infixl:70 " ⋆ " => Grp.mul
postfix:max "⁻¹ᵍ" => Grp.inv

section GrpLemmas
variable {G : Type u} [Grp G]

theorem g_inv_inv (a : G) : (a⁻¹ᵍ)⁻¹ᵍ = a := by
  have h1 : (a⁻¹ᵍ)⁻¹ᵍ ⋆ (a⁻¹ᵍ ⋆ a) = (a⁻¹ᵍ)⁻¹ᵍ ⋆ Grp.one := by
    rw [Grp.mul_left_inv]
  rw [← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h1
  exact h1.symm

theorem g_mul_inv_rev (a b : G) : (a ⋆ b)⁻¹ᵍ = b⁻¹ᵍ ⋆ a⁻¹ᵍ := by
  have h1 : (a ⋆ b)⁻¹ᵍ ⋆ ((a ⋆ b) ⋆ (b⁻¹ᵍ ⋆ a⁻¹ᵍ)) = (a ⋆ b)⁻¹ᵍ ⋆ Grp.one := by
    have h2 : (a ⋆ b) ⋆ (b⁻¹ᵍ ⋆ a⁻¹ᵍ) = Grp.one := by
      rw [Grp.mul_assoc, ← Grp.mul_assoc b, Grp.mul_right_inv, Grp.one_mul, Grp.mul_right_inv]
    rw [h2]
  rw [← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h1
  exact h1.symm

theorem g_inv_one : (Grp.one : G)⁻¹ᵍ = Grp.one := by
  have h := Grp.mul_one (Grp.one : G)⁻¹ᵍ
  rw [Grp.mul_left_inv] at h
  exact h.symm

theorem g_mul_left_cancel {a b c : G} (h : a ⋆ b = a ⋆ c) : b = c := by
  have h1 := congrArg (Grp.mul a⁻¹ᵍ) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.one_mul] at h1
  exact h1

theorem g_mul_right_cancel {a b c : G} (h : b ⋆ a = c ⋆ a) : b = c := by
  have h1 := congrArg (fun x => x ⋆ a⁻¹ᵍ) h
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one, Grp.mul_one] at h1
  exact h1

/-- Natural power in a group. -/
def gpow (a : G) : Nat → G
  | 0 => Grp.one
  | n + 1 => gpow a n ⋆ a

theorem gpow_zero (a : G) : gpow a 0 = Grp.one := rfl
theorem gpow_one (a : G) : gpow a 1 = a := Grp.one_mul a

theorem gpow_add (a : G) (m n : Nat) : gpow a (m + n) = gpow a m ⋆ gpow a n := by
  induction n with
  | zero => simp [gpow, Grp.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, gpow, ih, gpow, Grp.mul_assoc]

theorem gpow_mul (a : G) (m n : Nat) : gpow a (m * n) = gpow (gpow a m) n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [Nat.mul_succ, gpow_add, ih, gpow]

theorem gpow_comm_self (a : G) (n : Nat) : a ⋆ gpow a n = gpow a n ⋆ a := by
  induction n with
  | zero => simp [gpow, Grp.one_mul, Grp.mul_one]
  | succ n ih =>
    rw [gpow, ← Grp.mul_assoc, ih, Grp.mul_assoc]

theorem gpow_inv (a : G) (n : Nat) : gpow a⁻¹ᵍ n = (gpow a n)⁻¹ᵍ := by
  induction n with
  | zero => exact g_inv_one.symm
  | succ n ih =>
    rw [gpow, gpow, g_mul_inv_rev, ← ih, gpow_comm_self]

theorem gpow_one_base (n : Nat) : gpow (Grp.one : G) n = Grp.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gpow, ih, Grp.mul_one]

/-- Integer power in a group. -/
def zpow (a : G) : Int → G
  | .ofNat n => gpow a n
  | .negSucc n => (gpow a (n + 1))⁻¹ᵍ

theorem zpow_zero (a : G) : zpow a 0 = Grp.one := rfl
theorem zpow_one (a : G) : zpow a 1 = a := Grp.one_mul a
theorem zpow_neg_one (a : G) : zpow a (-1) = a⁻¹ᵍ := by
  change (gpow a 1)⁻¹ᵍ = a⁻¹ᵍ
  rw [gpow_one]

theorem zpow_neg (a : G) (k : Int) : zpow a (-k) = (zpow a k)⁻¹ᵍ := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact g_inv_one.symm
    | succ m => rfl
  | negSucc n =>
    change gpow a (n + 1) = ((gpow a (n + 1))⁻¹ᵍ)⁻¹ᵍ
    exact (g_inv_inv _).symm

theorem zpow_inv_base (a : G) (k : Int) : zpow a⁻¹ᵍ k = (zpow a k)⁻¹ᵍ := by
  cases k with
  | ofNat n => exact gpow_inv a n
  | negSucc n =>
    change (gpow a⁻¹ᵍ (n + 1))⁻¹ᵍ = ((gpow a (n + 1))⁻¹ᵍ)⁻¹ᵍ
    rw [gpow_inv]

theorem gpow_sub_of_le (a : G) {m n : Nat} (h : n ≤ m) :
    gpow a m ⋆ (gpow a n)⁻¹ᵍ = gpow a (m - n) := by
  have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
  calc gpow a m ⋆ (gpow a n)⁻¹ᵍ
      = gpow a ((m - n) + n) ⋆ (gpow a n)⁻¹ᵍ := by rw [← hm]
    _ = (gpow a (m - n) ⋆ gpow a n) ⋆ (gpow a n)⁻¹ᵍ := by rw [gpow_add]
    _ = gpow a (m - n) ⋆ (gpow a n ⋆ (gpow a n)⁻¹ᵍ) := by rw [Grp.mul_assoc]
    _ = gpow a (m - n) := by rw [Grp.mul_right_inv, Grp.mul_one]

theorem gpow_inv_mul_of_le (a : G) {m n : Nat} (h : m ≤ n) :
    (gpow a m)⁻¹ᵍ ⋆ gpow a n = gpow a (n - m) := by
  have hn : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  calc (gpow a m)⁻¹ᵍ ⋆ gpow a n
      = (gpow a m)⁻¹ᵍ ⋆ gpow a (m + (n - m)) := by rw [← hn]
    _ = (gpow a m)⁻¹ᵍ ⋆ (gpow a m ⋆ gpow a (n - m)) := by rw [gpow_add]
    _ = ((gpow a m)⁻¹ᵍ ⋆ gpow a m) ⋆ gpow a (n - m) := by rw [← Grp.mul_assoc]
    _ = gpow a (n - m) := by rw [Grp.mul_left_inv, Grp.one_mul]

theorem zpow_add (a : G) (m n : Int) : zpow a (m + n) = zpow a m ⋆ zpow a n := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      exact gpow_add a m n
    | negSucc n =>
      change zpow a ((m : Int) - (n + 1 : Nat)) = gpow a m ⋆ (gpow a (n + 1))⁻¹ᵍ
      by_cases h : n + 1 ≤ m
      · have h1 : (m : Int) - (n + 1 : Nat) = ((m - (n + 1) : Nat) : Int) := by omega
        rw [h1]
        exact (gpow_sub_of_le a h).symm
      · have hlt : m < n + 1 := Nat.lt_of_not_le h
        have h1 : (m : Int) - (n + 1 : Nat) = Int.negSucc (n - m) := by omega
        rw [h1]
        change (gpow a (n - m + 1))⁻¹ᵍ = gpow a m ⋆ (gpow a (n + 1))⁻¹ᵍ
        have h2 : n - m + 1 = (n + 1) - m := by omega
        rw [h2, ← gpow_inv_mul_of_le a (Nat.le_of_lt hlt), g_mul_inv_rev, g_inv_inv]
        have hcomm : (gpow a (n + 1))⁻¹ᵍ ⋆ gpow a m = gpow a m ⋆ (gpow a (n + 1))⁻¹ᵍ := by
          have := gpow_comm_self a m
          have h3 : gpow a (n + 1) ⋆ gpow a m = gpow a m ⋆ gpow a (n + 1) := by
            rw [← gpow_add, ← gpow_add, Nat.add_comm]
          have h4 := congrArg (fun x => (gpow a (n + 1))⁻¹ᵍ ⋆ x ⋆ (gpow a (n + 1))⁻¹ᵍ) h3
          simp only [Grp.mul_assoc] at h4
          rw [← Grp.mul_assoc (gpow a (n + 1))⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul] at h4
          rw [Grp.mul_right_inv, Grp.mul_one] at h4
          exact h4.symm
        exact hcomm
  | negSucc m =>
    cases n with
    | ofNat n =>
      change zpow a ((n : Int) - (m + 1 : Nat)) = (gpow a (m + 1))⁻¹ᵍ ⋆ gpow a n
      by_cases h : m + 1 ≤ n
      · have h1 : (n : Int) - (m + 1 : Nat) = ((n - (m + 1) : Nat) : Int) := by omega
        rw [h1]
        exact (gpow_inv_mul_of_le a h).symm
      · have hlt : n < m + 1 := Nat.lt_of_not_le h
        have h1 : (n : Int) - (m + 1 : Nat) = Int.negSucc (m - n) := by omega
        rw [h1]
        change (gpow a (m - n + 1))⁻¹ᵍ = (gpow a (m + 1))⁻¹ᵍ ⋆ gpow a n
        have h2 : m - n + 1 = (m + 1) - n := by omega
        rw [h2, ← gpow_sub_of_le a (Nat.le_of_lt hlt), g_mul_inv_rev, g_inv_inv]
        have h3 : gpow a (m + 1) ⋆ gpow a n = gpow a n ⋆ gpow a (m + 1) := by
          rw [← gpow_add, ← gpow_add, Nat.add_comm]
        have h4 := congrArg (fun x => (gpow a (m + 1))⁻¹ᵍ ⋆ x ⋆ (gpow a (m + 1))⁻¹ᵍ) h3
        simp only [Grp.mul_assoc] at h4
        rw [← Grp.mul_assoc (gpow a (m + 1))⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul] at h4
        rw [Grp.mul_right_inv, Grp.mul_one] at h4
        exact h4
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      change (gpow a (m + n + 1 + 1))⁻¹ᵍ = (gpow a (m + 1))⁻¹ᵍ ⋆ (gpow a (n + 1))⁻¹ᵍ
      have h2 : m + n + 1 + 1 = (n + 1) + (m + 1) := by omega
      rw [h2, gpow_add, g_mul_inv_rev]

end GrpLemmas

/-- Group isomorphism. -/
structure GrpEquiv (G : Type u) (H : Type v) [Grp G] [Grp H] where
  toFun : G → H
  invFun : H → G
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (x ⋆ y) = toFun x ⋆ toFun y

infixl:25 " ≃* " => GrpEquiv

theorem GrpEquiv.map_one {G : Type u} {H : Type v} [Grp G] [Grp H] (e : G ≃* H) :
    e.toFun Grp.one = Grp.one := by
  have h : e.toFun Grp.one ⋆ e.toFun Grp.one = e.toFun Grp.one ⋆ Grp.one := by
    rw [← e.map_mul, Grp.one_mul, Grp.mul_one]
  exact g_mul_left_cancel h

theorem GrpEquiv.map_inv {G : Type u} {H : Type v} [Grp G] [Grp H] (e : G ≃* H) (x : G) :
    e.toFun x⁻¹ᵍ = (e.toFun x)⁻¹ᵍ := by
  have h : e.toFun x ⋆ e.toFun x⁻¹ᵍ = e.toFun x ⋆ (e.toFun x)⁻¹ᵍ := by
    rw [← e.map_mul, Grp.mul_right_inv, e.map_one, Grp.mul_right_inv]
  exact g_mul_left_cancel h

theorem GrpEquiv.map_gpow {G : Type u} {H : Type v} [Grp G] [Grp H] (e : G ≃* H) (x : G) (n : Nat) :
    e.toFun (gpow x n) = gpow (e.toFun x) n := by
  induction n with
  | zero => exact e.map_one
  | succ n ih => rw [gpow, e.map_mul, ih, gpow]

/-- Inductive membership in the subgroup generated by s1 and s2. -/
inductive InSubgroup2 {G : Type u} [Grp G] (s1 s2 : G) : G → Prop where
  | one : InSubgroup2 s1 s2 Grp.one
  | gen1 : InSubgroup2 s1 s2 s1
  | gen2 : InSubgroup2 s1 s2 s2
  | mul {a b : G} : InSubgroup2 s1 s2 a → InSubgroup2 s1 s2 b → InSubgroup2 s1 s2 (a ⋆ b)
  | inv {a : G} : InSubgroup2 s1 s2 a → InSubgroup2 s1 s2 a⁻¹ᵍ

def IsGeneratedBy (G : Type u) [Grp G] (s1 s2 : G) : Prop :=
  ∀ g : G, InSubgroup2 s1 s2 g

/-- Exact order of an element in a group. -/
def HasOrder {G : Type u} [Grp G] (g : G) : SchlafliVal → Prop
  | .fin n _ => gpow g n = Grp.one ∧ ∀ m, 0 < m → m < n → gpow g m ≠ Grp.one
  | .infty => ∀ m, 0 < m → gpow g m ≠ Grp.one

/-- Rank-3 intersection condition (Pellicer 2012, eq. 2.5): <s1> cap <s2> = {1}. -/
def SatisfiesIntersection {G : Type u} [Grp G] (s1 s2 : G) : Prop :=
  ∀ a b : Int, zpow s1 a = zpow s2 b → zpow s1 a = Grp.one

/-- Equivalence with the full rank-3 intersection condition (all three pairs). -/
theorem intersection_implies_half_turn_disjoint {G : Type u} [Grp G] {s1 s2 : G}
    {p q : SchlafliVal} (hp : HasOrder s1 p) (hq : HasOrder s2 q)
    (hinter : SatisfiesIntersection s1 s2) :
    (∀ a : Int, zpow s1 a = s1 ⋆ s2 → False) ∧
    (∀ b : Int, zpow s2 b = s1 ⋆ s2 → False) := by
  constructor
  · intro a ha
    have h2 : zpow s1 (a - 1) = s2 := by
      have hsub : a - 1 = -1 + a := by omega
      rw [hsub, zpow_add, zpow_neg_one, ha, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul]
    have h1 : zpow s1 (a - 1) = zpow s2 1 := by rw [h2, zpow_one]
    have hs2 : s2 = Grp.one := by rw [← h2]; exact hinter (a - 1) 1 h1
    cases q with
    | fin n hn =>
      have hne := hq.2 1 (by omega) (by omega)
      rw [gpow_one] at hne
      exact hne hs2
    | infty =>
      have hne := hq 1 (by omega)
      rw [gpow_one] at hne
      exact hne hs2
  · intro b hb
    have h2 : zpow s2 (b - 1) = s1 := by
      have hsub : b - 1 = b + (-1) := by omega
      rw [hsub, zpow_add, zpow_neg_one, hb, Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
    have h1 : zpow s1 1 = zpow s2 (b - 1) := by rw [zpow_one, h2]
    have hs1 : s1 = Grp.one := by
      have := hinter 1 (b - 1) h1
      rwa [zpow_one] at this
    cases p with
    | fin n hn =>
      have hne := hp.2 1 (by omega) (by omega)
      rw [gpow_one] at hne
      exact hne hs1
    | infty =>
      have hne := hp 1 (by omega)
      rw [gpow_one] at hne
      exact hne hs1

/-- Reflection automorphism condition (Pellicer 2012, eq. 2.6 for d = 3). -/
def HasReflectionAut (G : Type u) [Grp G] (s1 s2 : G) : Prop :=
  ∃ η : G ≃* G, η.toFun s1 = s1⁻¹ᵍ ∧ η.toFun s2 = s1 ⋆ s1 ⋆ s2

/-- Equivalence with the symmetric reflection automorphism s1 |-> s1^-1, s2 |-> s2^-1. -/
theorem hasReflectionAut_iff_inv (G : Type u) [Grp G] {s1 s2 : G}
    (ht : (s1 ⋆ s2) ⋆ (s1 ⋆ s2) = Grp.one) :
    HasReflectionAut G s1 s2 ↔
    (∃ η' : G ≃* G, η'.toFun s1 = s1⁻¹ᵍ ∧ η'.toFun s2 = s2⁻¹ᵍ) := by
  have h12 : s1 ⋆ s2 = s2⁻¹ᵍ ⋆ s1⁻¹ᵍ := by
    have hinv : (s1 ⋆ s2)⁻¹ᵍ = s1 ⋆ s2 := by
      have h := congrArg (Grp.mul (s1 ⋆ s2)⁻¹ᵍ) ht
      rw [← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
      exact h.symm
    rw [← hinv, g_mul_inv_rev]
  constructor
  · rintro ⟨η, h1, h2⟩
    refine ⟨{
      toFun := fun x => s1⁻¹ᵍ ⋆ η.toFun x ⋆ s1
      invFun := fun y => η.invFun (s1 ⋆ y ⋆ s1⁻¹ᵍ)
      left_inv := fun x => by
        have : s1 ⋆ (s1⁻¹ᵍ ⋆ η.toFun x ⋆ s1) ⋆ s1⁻¹ᵍ = η.toFun x := by
          simp only [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
          rw [← Grp.mul_assoc s1, Grp.mul_right_inv, Grp.one_mul]
        rw [this, η.left_inv]
      right_inv := fun y => by
        rw [η.right_inv]
        simp only [Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one]
        rw [← Grp.mul_assoc s1⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul]
      map_mul := fun x y => by
        rw [η.map_mul]
        simp only [Grp.mul_assoc]
        rw [← Grp.mul_assoc s1 s1⁻¹ᵍ, Grp.mul_right_inv, Grp.one_mul]
    }, ?_, ?_⟩
    · simp only [h1, Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one]
    · simp only [h2, Grp.mul_assoc]
      rw [← Grp.mul_assoc s1⁻¹ᵍ s1, Grp.mul_left_inv, Grp.one_mul]
      rw [← Grp.mul_assoc s1 s2, h12, Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one]
  · rintro ⟨η', h1, h2⟩
    refine ⟨{
      toFun := fun x => s1 ⋆ η'.toFun x ⋆ s1⁻¹ᵍ
      invFun := fun y => η'.invFun (s1⁻¹ᵍ ⋆ y ⋆ s1)
      left_inv := fun x => by
        have : s1⁻¹ᵍ ⋆ (s1 ⋆ η'.toFun x ⋆ s1⁻¹ᵍ) ⋆ s1 = η'.toFun x := by
          simp only [Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one]
          rw [← Grp.mul_assoc s1⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul]
        rw [this, η'.left_inv]
      right_inv := fun y => by
        rw [η'.right_inv]
        simp only [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
        rw [← Grp.mul_assoc s1, Grp.mul_right_inv, Grp.one_mul]
      map_mul := fun x y => by
        rw [η'.map_mul]
        simp only [Grp.mul_assoc]
        rw [← Grp.mul_assoc s1⁻¹ᵍ s1, Grp.mul_left_inv, Grp.one_mul]
    }, ?_, ?_⟩
    · simp only [h1, Grp.mul_right_inv, Grp.one_mul]
    · simp only [h2, Grp.mul_assoc]
      rw [← h12]

/-- Infinitude of a type: has no surjection from any finite set Fin N. -/
def IsInfinite (α : Type u) : Prop :=
  ∀ (N : Nat) (f : Fin N → α), ¬ Function.Surjective f

/-- An injection from Nat implies IsInfinite. -/
theorem isInfinite_of_nat_inj {α : Type u} (g : Nat → α) (hg : Function.Injective g) :
    IsInfinite α := by
  intro N f hf
  -- By pigeonhole, some two indices in 0..N map to the same Fin N preimage.
  have hpre : ∀ k : Nat, ∃ i : Fin N, f i = g k := fun k => hf (g k)
  let p : Nat → Fin N := fun k => Classical.choose (hpre k)
  have hp : ∀ k, f (p k) = g k := fun k => Classical.choose_spec (hpre k)
  -- Prove by induction on N that no function Nat → Fin N can be injective.
  have hinj : Function.Injective p := by
    intro a b hab
    apply hg
    rw [← hp a, ← hp b, hab]
  have hpig : ∀ (m : Nat) (q : Nat → Fin m), ¬ Function.Injective q := by
    intro m
    induction m with
    | zero =>
      intro q _
      exact Fin.elim0 (q 0)
    | succ m ih =>
      intro q hq
      -- Check if any k has q k = ⟨m, _⟩
      by_cases hex : ∃ k, (q k).val = m
      · rcases hex with ⟨k0, hk0⟩
        -- Shift all indices > k0 down to Fin m
        let q' : Nat → Fin m := fun n =>
          let idx := if n < k0 then n else n + 1
          have hne : (q idx).val ≠ m := by
            intro heq
            have hidx : idx = k0 := hq (Fin.ext (by omega))
            by_cases hlt : n < k0
            · simp [idx, hlt] at hidx; omega
            · simp [idx, hlt] at hidx; omega
          ⟨(q idx).val, by have := (q idx).isLt; omega⟩
        apply ih q'
        intro a b hab
        have hval : (q (if a < k0 then a else a + 1)).val = (q (if b < k0 then b else b + 1)).val := by
          have := congrArg Fin.val hab
          exact this
        have heq := hq (Fin.ext hval)
        by_cases ha : a < k0 <;> by_cases hb : b < k0 <;> simp [ha, hb] at heq <;> omega
      · let q' : Nat → Fin m := fun n =>
          have hne : (q n).val ≠ m := fun h => hex ⟨n, h⟩
          ⟨(q n).val, by have := (q n).isLt; omega⟩
        apply ih q'
        intro a b hab
        have hval : (q a).val = (q b).val := by
          have := congrArg Fin.val hab
          exact this
        exact hq (Fin.ext hval)
  exact hpig N p hinj

/-- An infinite chiral map of Schlafli type {p, q}. -/
structure InfiniteChiralMap (p q : SchlafliVal) where
  G : Type
  grp : Grp G
  s1 : G
  s2 : G
  gen : @IsGeneratedBy G grp s1 s2
  ord1 : @HasOrder G grp s1 p
  ord2 : @HasOrder G grp s2 q
  halfTurn : @Grp.mul G grp (@Grp.mul G grp s1 s2) (@Grp.mul G grp s1 s2) = @Grp.one G grp
  inf : IsInfinite G
  chiral : ¬ @HasReflectionAut G grp s1 s2

/-- An infinite chiral polyhedron of Schlafli type {p, q}. -/
structure InfiniteChiralPolyhedron (p q : SchlafliVal) extends InfiniteChiralMap p q where
  inter : @SatisfiesIntersection G grp s1 s2

/-- Duality swaps {p, q} and {q, p} via (s1, s2) |-> (s2^-1, s1^-1). -/
def dualMap {p q : SchlafliVal} (M : InfiniteChiralMap p q) : InfiniteChiralMap q p := by
  letI := M.grp
  refine {
    G := M.G
    grp := M.grp
    s1 := M.s2⁻¹ᵍ
    s2 := M.s1⁻¹ᵍ
    gen := ?_
    ord1 := ?_
    ord2 := ?_
    halfTurn := ?_
    inf := M.inf
    chiral := ?_
  }
  · intro g
    have hg := M.gen g
    induction hg with
    | one => exact .one
    | gen1 =>
      have h : InSubgroup2 M.s2⁻¹ᵍ M.s1⁻¹ᵍ (M.s1⁻¹ᵍ)⁻¹ᵍ := .inv .gen2
      rwa [g_inv_inv] at h
    | gen2 =>
      have h : InSubgroup2 M.s2⁻¹ᵍ M.s1⁻¹ᵍ (M.s2⁻¹ᵍ)⁻¹ᵍ := .inv .gen1
      rwa [g_inv_inv] at h
    | mul _ _ iha ihb => exact .mul iha ihb
    | inv _ ih => exact .inv ih
  · cases q with
    | fin n hn =>
      refine ⟨?_, ?_⟩
      · rw [gpow_inv, M.ord2.1, g_inv_one]
      · intro m hm1 hm2 heq
        rw [gpow_inv] at heq
        have : gpow M.s2 m = Grp.one := by
          have := congrArg Grp.inv heq
          rw [g_inv_inv, g_inv_one] at this; exact this
        exact M.ord2.2 m hm1 hm2 this
    | infty =>
      intro m hm heq
      rw [gpow_inv] at heq
      have : gpow M.s2 m = Grp.one := by
        have := congrArg Grp.inv heq
        rw [g_inv_inv, g_inv_one] at this; exact this
      exact M.ord2 m hm this
  · cases p with
    | fin n hn =>
      refine ⟨?_, ?_⟩
      · rw [gpow_inv, M.ord1.1, g_inv_one]
      · intro m hm1 hm2 heq
        rw [gpow_inv] at heq
        have : gpow M.s1 m = Grp.one := by
          have := congrArg Grp.inv heq
          rw [g_inv_inv, g_inv_one] at this; exact this
        exact M.ord1.2 m hm1 hm2 this
    | infty =>
      intro m hm heq
      rw [gpow_inv] at heq
      have : gpow M.s1 m = Grp.one := by
        have := congrArg Grp.inv heq
        rw [g_inv_inv, g_inv_one] at this; exact this
      exact M.ord1 m hm this
  · have hrev : M.s2⁻¹ᵍ ⋆ M.s1⁻¹ᵍ = (M.s1 ⋆ M.s2)⁻¹ᵍ := (g_mul_inv_rev M.s1 M.s2).symm
    rw [hrev, ← g_mul_inv_rev, M.halfTurn, g_inv_one]
  · intro h
    have hht : (M.s2⁻¹ᵍ ⋆ M.s1⁻¹ᵍ) ⋆ (M.s2⁻¹ᵍ ⋆ M.s1⁻¹ᵍ) = Grp.one := by
      have hrev : M.s2⁻¹ᵍ ⋆ M.s1⁻¹ᵍ = (M.s1 ⋆ M.s2)⁻¹ᵍ := (g_mul_inv_rev M.s1 M.s2).symm
      rw [hrev, ← g_mul_inv_rev, M.halfTurn, g_inv_one]
    rw [hasReflectionAut_iff_inv M.G hht] at h
    rcases h with ⟨η', h1, h2⟩
    apply M.chiral
    rw [hasReflectionAut_iff_inv M.G M.halfTurn]
    refine ⟨η', ?_, ?_⟩
    · have := η'.map_inv M.s1⁻¹ᵍ
      rw [g_inv_inv, h2, g_inv_inv] at this
      have h3 := congrArg Grp.inv (η'.map_inv M.s1)
      rw [g_inv_inv] at h3
      rw [← h3]; rw [h2, g_inv_inv]
    · have h3 := congrArg Grp.inv (η'.map_inv M.s2)
      rw [g_inv_inv] at h3
      rw [← h3, h1, g_inv_inv]

def dualPolyhedron {p q : SchlafliVal} (P : InfiniteChiralPolyhedron p q) :
    InfiniteChiralPolyhedron q p := by
  letI := P.grp
  refine { dualMap P.toInfiniteChiralMap with inter := ?_ }
  intro a b hab
  change zpow P.s2⁻¹ᵍ a = zpow P.s1⁻¹ᵍ b at hab
  change zpow P.s2⁻¹ᵍ a = Grp.one
  have h1 : zpow P.s1 (-b) = zpow P.s2 (-a) := by
    rw [zpow_inv_base, zpow_inv_base] at hab
    rw [zpow_neg, zpow_neg]
    exact hab.symm
  have h3 := P.inter (-b) (-a) h1
  rw [zpow_inv_base]
  have h4 : zpow P.s2 (-a) = Grp.one := by rw [← h1]; exact h3
  rw [zpow_neg] at h4
  exact h4

-- ============================================================================
-- Section 2: Non-Existence for All Non-Hyperbolic Pairs (1/p + 1/q >= 1/2)
-- ============================================================================

section NonExistence

/-- Helper: finite right-coset closure yields a surjection from Fin (q * C), contradicting IsInfinite. -/
theorem not_infinite_of_right_cosets {G : Type} [Grp G] {a b : G} {p q C : Nat}
    (hp : p ≥ 1) (hq : q ≥ 1) (hC : C ≥ 1)
    (ha : gpow a p = Grp.one) (hb : gpow b q = Grp.one)
    (hgen : IsGeneratedBy G a b)
    (rep : Fin C → G) (hrep0 : rep ⟨0, hC⟩ = Grp.one)
    (hmulA : ∀ c : Fin C, ∃ (s : Nat) (c' : Fin C), rep c ⋆ a = gpow b s ⋆ rep c')
    (hmulB : ∀ c : Fin C, ∃ (s : Nat) (c' : Fin C), rep c ⋆ b = gpow b s ⋆ rep c') :
    ¬ IsInfinite G := by
  intro hinf
  -- Note: a^-1 = a^(p-1) and b^-1 = b^(q-1), so closure under right *a and *b implies closure under *a^-1 and *b^-1.
  have hpow_mod : ∀ n : Nat, gpow b n = gpow b (n % q) := by
    intro n
    have hdiv := Nat.div_add_mod n q
    calc gpow b n = gpow b (q * (n / q) + n % q) := by rw [hdiv]
      _ = gpow b (q * (n / q)) ⋆ gpow b (n % q) := gpow_add b _ _
      _ = gpow (gpow b q) (n / q) ⋆ gpow b (n % q) := by rw [gpow_mul]
      _ = gpow b (n % q) := by rw [hb, gpow_one_base, Grp.one_mul]
  have hclosed_mul : ∀ (g : G),
      (∀ (r : Nat) (c : Fin C), ∃ (r' : Nat) (c' : Fin C), (gpow b r ⋆ rep c) ⋆ g = gpow b r' ⋆ rep c') →
      ∀ (k : Nat) (r : Nat) (c : Fin C), ∃ (r' : Nat) (c' : Fin C), (gpow b r ⋆ rep c) ⋆ gpow g k = gpow b r' ⋆ rep c' := by
    intro g hg k
    induction k with
    | zero => intro r c; exact ⟨r, c, Grp.mul_one _⟩
    | succ k ih =>
      intro r c
      rcases ih r c with ⟨r1, c1, h1⟩
      rcases hg r1 c1 with ⟨r2, c2, h2⟩
      exact ⟨r2, c2, by rw [gpow, ← Grp.mul_assoc, h1, h2]⟩
  have hstepA : ∀ (r : Nat) (c : Fin C), ∃ (r' : Nat) (c' : Fin C), (gpow b r ⋆ rep c) ⋆ a = gpow b r' ⋆ rep c' := by
    intro r c
    rcases hmulA c with ⟨s, c', hs⟩
    exact ⟨r + s, c', by rw [Grp.mul_assoc, hs, ← Grp.mul_assoc, ← gpow_add]⟩
  have hstepB : ∀ (r : Nat) (c : Fin C), ∃ (r' : Nat) (c' : Fin C), (gpow b r ⋆ rep c) ⋆ b = gpow b r' ⋆ rep c' := by
    intro r c
    rcases hmulB c with ⟨s, c', hs⟩
    exact ⟨r + s, c', by rw [Grp.mul_assoc, hs, ← Grp.mul_assoc, ← gpow_add]⟩
  have ha_inv : a⁻¹ᵍ = gpow a (p - 1) := by
    have h1 : gpow a (p - 1) ⋆ a = Grp.one := by
      change gpow a (p - 1 + 1) = Grp.one
      rw [Nat.sub_add_cancel hp]; exact ha
    have h2 := congrArg (fun x => x ⋆ a⁻¹ᵍ) h1
    rw [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one, Grp.one_mul] at h2
    exact h2.symm
  have hb_inv : b⁻¹ᵍ = gpow b (q - 1) := by
    have h1 : gpow b (q - 1) ⋆ b = Grp.one := by
      change gpow b (q - 1 + 1) = Grp.one
      rw [Nat.sub_add_cancel hq]; exact hb
    have h2 := congrArg (fun x => x ⋆ b⁻¹ᵍ) h1
    rw [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one, Grp.one_mul] at h2
    exact h2.symm
  -- Any g in <a, b> preserves the set {b^r * rep c} under right multiplication (and so does g^-1).
  have hboth : ∀ g : G, InSubgroup2 a b g →
      (∀ (r : Nat) (c : Fin C), ∃ (r' : Nat) (c' : Fin C), (gpow b r ⋆ rep c) ⋆ g = gpow b r' ⋆ rep c') ∧
      (∀ (r : Nat) (c : Fin C), ∃ (r' : Nat) (c' : Fin C), (gpow b r ⋆ rep c) ⋆ g⁻¹ᵍ = gpow b r' ⋆ rep c') := by
    intro g hg
    induction hg with
    | one =>
      exact ⟨fun r c => ⟨r, c, Grp.mul_one _⟩, fun r c => ⟨r, c, by rw [g_inv_one, Grp.mul_one]⟩⟩
    | gen1 =>
      exact ⟨hstepA, fun r c => by rw [ha_inv]; exact hclosed_mul a hstepA (p - 1) r c⟩
    | gen2 =>
      exact ⟨hstepB, fun r c => by rw [hb_inv]; exact hclosed_mul b hstepB (q - 1) r c⟩
    | mul _ _ iha ihb =>
      constructor
      · intro r c
        rcases iha.1 r c with ⟨r1, c1, h1⟩
        rcases ihb.1 r1 c1 with ⟨r2, c2, h2⟩
        exact ⟨r2, c2, by rw [← Grp.mul_assoc, h1, h2]⟩
      · intro r c
        rw [g_mul_inv_rev]
        rcases ihb.2 r c with ⟨r1, c1, h1⟩
        rcases iha.2 r1 c1 with ⟨r2, c2, h2⟩
        exact ⟨r2, c2, by rw [← Grp.mul_assoc, h1, h2]⟩
    | inv _ ih =>
      exact ⟨ih.2, fun r c => by rw [g_inv_inv]; exact ih.1 r c⟩
  -- Build surjection Fin (q * C) → G
  let surj : Fin (q * C) → G := fun idx =>
    gpow b (idx.val % q) ⋆ rep ⟨idx.val / q, Nat.div_lt_of_lt_mul idx.isLt⟩
  apply hinf (q * C) surj
  intro g
  rcases (hboth g (hgen g)).1 0 ⟨0, hC⟩ with ⟨r', c', hr'⟩
  have hg_eq : g = gpow b (r' % q) ⋆ rep c' := by
    rw [gpow_zero, hrep0, Grp.one_mul, Grp.one_mul] at hr'
    rw [hr', hpow_mod]
  let idxVal := c'.val * q + r' % q
  have hmod : r' % q < q := Nat.mod_lt r' (by omega)
  have hlt : idxVal < q * C := by
    have hc : c'.val + 1 ≤ C := c'.isLt
    have h1 : c'.val * q + r' % q < (c'.val + 1) * q := by
      rw [Nat.succ_mul]; omega
    have h2 : (c'.val + 1) * q ≤ C * q := Nat.mul_le_mul_right q hc
    rw [Nat.mul_comm C q] at h2; omega
  refine ⟨⟨idxVal, hlt⟩, ?_⟩
  simp only [surj]
  have h1 : idxVal % q = r' % q := by
    show (c'.val * q + r' % q) % q = r' % q
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
  have h2 : idxVal / q = c'.val := by
    show (c'.val * q + r' % q) / q = c'.val
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
  rw [h1]
  have hc_eq : (⟨idxVal / q, Nat.div_lt_of_lt_mul hlt⟩ : Fin C) = c' :=
    Fin.ext h2
  rw [hc_eq, ← hg_eq]

/-- Helper algebraic identities for a^3 = 1, b^q = 1, (a*b)^2 = 1. -/
theorem spherical_ab_inv {G : Type} [Grp G] {a b : G}
    (ht : (a ⋆ b) ⋆ (a ⋆ b) = Grp.one) : a ⋆ b = b⁻¹ᵍ ⋆ a⁻¹ᵍ := by
  have h := congrArg (Grp.mul (a ⋆ b)⁻¹ᵍ) ht
  rw [← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
  rw [h, g_mul_inv_rev]

theorem spherical_ba_inv {G : Type} [Grp G] {a b : G}
    (ht : (a ⋆ b) ⋆ (a ⋆ b) = Grp.one) : b ⋆ a = a⁻¹ᵍ ⋆ b⁻¹ᵍ := by
  have h3 : (b ⋆ a) ⋆ (b ⋆ a) = Grp.one := by
    have h4 := congrArg (fun z => a⁻¹ᵍ ⋆ z ⋆ a) ht
    calc (b ⋆ a) ⋆ (b ⋆ a)
        = (a⁻¹ᵍ ⋆ a) ⋆ (b ⋆ (a ⋆ b) ⋆ a) := by rw [Grp.mul_left_inv, Grp.one_mul]; simp only [Grp.mul_assoc]
      _ = a⁻¹ᵍ ⋆ ((a ⋆ b) ⋆ (a ⋆ b)) ⋆ a := by simp only [Grp.mul_assoc]
      _ = a⁻¹ᵍ ⋆ Grp.one ⋆ a := by rw [ht]
      _ = Grp.one := by rw [Grp.mul_one, Grp.mul_left_inv]
  have h5 := congrArg (Grp.mul (b ⋆ a)⁻¹ᵍ) h3
  rw [← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h5
  rw [h5, g_mul_inv_rev]

/-- Non-existence for {3, 3} (order <= 12). -/
theorem no_map_3_3 : ¬ Nonempty (InfiniteChiralMap (.fin 3 (by omega)) (.fin 3 (by omega))) := by
  rintro ⟨M⟩
  letI := M.grp
  let a := M.s1; let b := M.s2
  have ha3 : a ⋆ a ⋆ a = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord1.1
  have hb3 : b ⋆ b ⋆ b = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord2.1
  have ha_inv : a⁻¹ᵍ = a ⋆ a := by
    have h := congrArg (fun x => a⁻¹ᵍ ⋆ x) ha3
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
    exact h.symm
  have hb_inv : b⁻¹ᵍ = b ⋆ b := by
    have h := congrArg (fun x => b⁻¹ᵍ ⋆ x) hb3
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
    exact h.symm
  have hab : a ⋆ b = b ⋆ b ⋆ (a ⋆ a) := by
    have := spherical_ab_inv M.halfTurn; rwa [ha_inv, hb_inv] at this
  have hba : b ⋆ a = a ⋆ a ⋆ (b ⋆ b) := by
    have := spherical_ba_inv M.halfTurn; rwa [ha_inv, hb_inv] at this
  let rep : Fin 4 → M.G := fun
    | ⟨0, _⟩ => Grp.one
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => a ⋆ a
    | ⟨3, _⟩ => a ⋆ a ⋆ b
  apply not_infinite_of_right_cosets (a := a) (b := b) (p := 3) (q := 3) (C := 4)
    (by omega) (by omega) (by omega) M.ord1.1 M.ord2.1 M.gen rep rfl ?_ ?_ M.inf
  · intro ⟨c, hc⟩
    match c, hc with
    | 0, _ => exact ⟨0, ⟨1, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 1, _ => exact ⟨0, ⟨2, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 2, _ => exact ⟨0, ⟨0, by omega⟩, by simp [rep, gpow, Grp.one_mul, ha3]⟩
    | 3, _ =>
      refine ⟨2, ⟨3, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a = (Grp.one ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b)
      rw [Grp.one_mul]
      calc a ⋆ a ⋆ b ⋆ a
          = a ⋆ a ⋆ (b ⋆ a) := by rw [Grp.mul_assoc]
        _ = a ⋆ a ⋆ (a ⋆ a ⋆ (b ⋆ b)) := by rw [hba]
        _ = (a ⋆ a ⋆ a) ⋆ a ⋆ (b ⋆ b) := by simp only [Grp.mul_assoc]
        _ = a ⋆ b ⋆ b := by rw [ha3, Grp.one_mul, Grp.mul_assoc]
        _ = (b ⋆ b ⋆ (a ⋆ a)) ⋆ b := by rw [hab]
        _ = b ⋆ b ⋆ (a ⋆ a ⋆ b) := by simp only [Grp.mul_assoc]
  · intro ⟨c, hc⟩
    match c, hc with
    | 0, _ => exact ⟨1, ⟨0, by omega⟩, by simp [rep, gpow, Grp.one_mul, Grp.mul_one]⟩
    | 1, _ =>
      refine ⟨2, ⟨2, by omega⟩, ?_⟩
      change a ⋆ b = (Grp.one ⋆ b ⋆ b) ⋆ (a ⋆ a)
      rw [Grp.one_mul]; exact hab
    | 2, _ => exact ⟨0, ⟨3, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 3, _ =>
      refine ⟨1, ⟨1, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ b = (Grp.one ⋆ b) ⋆ a
      rw [Grp.one_mul, hba, Grp.mul_assoc]

/-- Non-existence for {3, 4} (order <= 24). -/
theorem no_map_3_4 : ¬ Nonempty (InfiniteChiralMap (.fin 3 (by omega)) (.fin 4 (by omega))) := by
  rintro ⟨M⟩
  letI := M.grp
  let a := M.s1; let b := M.s2
  have ha3 : a ⋆ a ⋆ a = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord1.1
  have hb4 : b ⋆ b ⋆ b ⋆ b = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord2.1
  have ha_inv : a⁻¹ᵍ = a ⋆ a := by
    have h := congrArg (fun x => a⁻¹ᵍ ⋆ x) ha3
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
    exact h.symm
  have hb_inv : b⁻¹ᵍ = b ⋆ b ⋆ b := by
    have h := congrArg (fun x => b⁻¹ᵍ ⋆ x) hb4
    simp only [← Grp.mul_assoc] at h
    rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
    exact h.symm
  have hab : a ⋆ b = b ⋆ b ⋆ b ⋆ (a ⋆ a) := by
    have := spherical_ab_inv M.halfTurn; rwa [ha_inv, hb_inv] at this
  have hba : b ⋆ a = a ⋆ a ⋆ (b ⋆ b ⋆ b) := by
    have := spherical_ba_inv M.halfTurn; rwa [ha_inv, hb_inv] at this
  have hba_b : a ⋆ a ⋆ b ⋆ a ⋆ b = a := by
    calc a ⋆ a ⋆ b ⋆ a ⋆ b
        = a ⋆ a ⋆ (b ⋆ (a ⋆ b)) := by simp only [Grp.mul_assoc]
      _ = a ⋆ a ⋆ (b ⋆ (b ⋆ b ⋆ b ⋆ (a ⋆ a))) := by rw [hab]
      _ = a ⋆ a ⋆ ((b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a)) := by simp only [Grp.mul_assoc]
      _ = (a ⋆ a ⋆ a) ⋆ a := by rw [hb4, Grp.one_mul]; simp only [Grp.mul_assoc]
      _ = a := by rw [ha3, Grp.one_mul]
  let rep : Fin 6 → M.G := fun
    | ⟨0, _⟩ => Grp.one
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => a ⋆ a
    | ⟨3, _⟩ => a ⋆ a ⋆ b
    | ⟨4, _⟩ => a ⋆ a ⋆ b ⋆ a
    | ⟨5, _⟩ => a ⋆ a ⋆ b ⋆ a ⋆ a
  apply not_infinite_of_right_cosets (a := a) (b := b) (p := 3) (q := 4) (C := 6)
    (by omega) (by omega) (by omega) M.ord1.1 M.ord2.1 M.gen rep rfl ?_ ?_ M.inf
  · intro ⟨c, hc⟩
    match c, hc with
    | 0, _ => exact ⟨0, ⟨1, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 1, _ => exact ⟨0, ⟨2, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 2, _ => exact ⟨0, ⟨0, by omega⟩, by simp [rep, gpow, Grp.one_mul, ha3]⟩
    | 3, _ => exact ⟨0, ⟨4, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 4, _ => exact ⟨0, ⟨5, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 5, _ =>
      refine ⟨0, ⟨3, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ a = Grp.one ⋆ (a ⋆ a ⋆ b)
      rw [Grp.one_mul]
      calc a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ a
          = a ⋆ a ⋆ b ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b := by rw [ha3, Grp.mul_one]
  · intro ⟨c, hc⟩
    match c, hc with
    | 0, _ => exact ⟨1, ⟨0, by omega⟩, by simp [rep, gpow, Grp.one_mul, Grp.mul_one]⟩
    | 1, _ =>
      refine ⟨3, ⟨2, by omega⟩, ?_⟩
      change a ⋆ b = (Grp.one ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a)
      rw [Grp.one_mul]; exact hab
    | 2, _ => exact ⟨0, ⟨3, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 3, _ =>
      refine ⟨1, ⟨4, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ b = (Grp.one ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a)
      rw [Grp.one_mul]
      have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a) = a ⋆ a ⋆ b ⋆ b := by
        calc b ⋆ (a ⋆ a ⋆ b ⋆ a)
            = (b ⋆ a) ⋆ (a ⋆ b ⋆ a) := by simp only [Grp.mul_assoc]
          _ = (a ⋆ a ⋆ (b ⋆ b ⋆ b)) ⋆ ((b ⋆ b ⋆ b ⋆ (a ⋆ a)) ⋆ a) := by rw [hba, hab]
          _ = a ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
          _ = a ⋆ a ⋆ ((b ⋆ b ⋆ b ⋆ b) ⋆ b ⋆ b) := by rw [ha3, Grp.mul_one]
          _ = a ⋆ a ⋆ b ⋆ b := by rw [hb4, Grp.one_mul]; simp only [Grp.mul_assoc]
      exact h1.symm
    | 4, _ =>
      refine ⟨0, ⟨1, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ b = Grp.one ⋆ a
      rw [Grp.one_mul]; exact hba_b
    | 5, _ =>
      refine ⟨3, ⟨5, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b = (Grp.one ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a)
      rw [Grp.one_mul]
      have h1 : a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b = a ⋆ a ⋆ b ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ (a ⋆ a)) := by
        rw [← hab]; simp only [Grp.mul_assoc]
      have h2 : b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b) = a ⋆ a ⋆ b ⋆ a ⋆ a := by
        calc b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b)
            = (b ⋆ (a ⋆ a ⋆ b ⋆ a)) ⋆ (a ⋆ b) := by simp only [Grp.mul_assoc]
          _ = (a ⋆ a ⋆ b ⋆ b) ⋆ (b ⋆ b ⋆ b ⋆ (a ⋆ a)) := by
              have h3 : b ⋆ (a ⋆ a ⋆ b ⋆ a) = a ⋆ a ⋆ b ⋆ b := by
                calc b ⋆ (a ⋆ a ⋆ b ⋆ a)
                    = (b ⋆ a) ⋆ (a ⋆ b ⋆ a) := by simp only [Grp.mul_assoc]
                  _ = (a ⋆ a ⋆ (b ⋆ b ⋆ b)) ⋆ ((b ⋆ b ⋆ b ⋆ (a ⋆ a)) ⋆ a) := by rw [hba, hab]
                  _ = a ⋆ a ⋆ ((b ⋆ b ⋆ b ⋆ b) ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
                  _ = a ⋆ a ⋆ b ⋆ b := by rw [hb4, Grp.one_mul, ha3, Grp.mul_one]; simp only [Grp.mul_assoc]
              rw [h3, hab]
          _ = a ⋆ a ⋆ b ⋆ (b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a) := by simp only [Grp.mul_assoc]
          _ = a ⋆ a ⋆ b ⋆ a ⋆ a := by rw [hb4, Grp.mul_one]; simp only [Grp.mul_assoc]
      have h3 := congrArg (fun x => (b ⋆ b ⋆ b) ⋆ x) h2
      rw [← Grp.mul_assoc, hb4, Grp.one_mul] at h3
      exact h3

/-- Non-existence for {3, 5} (order <= 60). -/
theorem no_map_3_5 : ¬ Nonempty (InfiniteChiralMap (.fin 3 (by omega)) (.fin 5 (by omega))) := by
  rintro ⟨M⟩
  letI := M.grp
  let a := M.s1; let b := M.s2
  have ha3 : a ⋆ a ⋆ a = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord1.1
  have hb5 : b ⋆ b ⋆ b ⋆ b ⋆ b = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord2.1
  have ha_inv : a⁻¹ᵍ = a ⋆ a := by
    have h := congrArg (fun x => a⁻¹ᵍ ⋆ x) ha3
    rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
    exact h.symm
  have hb_inv : b⁻¹ᵍ = b ⋆ b ⋆ b ⋆ b := by
    have h := congrArg (fun x => b⁻¹ᵍ ⋆ x) hb5
    simp only [← Grp.mul_assoc] at h
    rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
    exact h.symm
  have hab : a ⋆ b = b ⋆ b ⋆ b ⋆ b ⋆ (a ⋆ a) := by
    have := spherical_ab_inv M.halfTurn; rwa [ha_inv, hb_inv] at this
  have hba : b ⋆ a = a ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ b) := by
    have := spherical_ba_inv M.halfTurn; rwa [ha_inv, hb_inv] at this
  -- Derived rewrite lemmas for A_5:
  have haab_a_b : a ⋆ a ⋆ b ⋆ a ⋆ b = a := by
    calc a ⋆ a ⋆ b ⋆ a ⋆ b
        = a ⋆ a ⋆ (b ⋆ (a ⋆ b)) := by simp only [Grp.mul_assoc]
      _ = a ⋆ a ⋆ (b ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ (a ⋆ a))) := by rw [hab]
      _ = a ⋆ a ⋆ ((b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a)) := by simp only [Grp.mul_assoc]
      _ = (a ⋆ a ⋆ a) ⋆ a := by rw [hb5, Grp.one_mul]; simp only [Grp.mul_assoc]
      _ = a := by rw [ha3, Grp.one_mul]
  have hc5_b : a ⋆ a ⋆ b ⋆ b ⋆ b = b ⋆ (a ⋆ a ⋆ b ⋆ a) := by
    have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a) = a ⋆ a ⋆ b ⋆ b ⋆ b := by
      calc b ⋆ (a ⋆ a ⋆ b ⋆ a)
          = (b ⋆ a) ⋆ (a ⋆ b) ⋆ a := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ b)) ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ (a ⋆ a)) ⋆ a := by rw [hba, hab]
        _ = a ⋆ a ⋆ ((b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ b := by rw [hb5, Grp.one_mul, ha3, Grp.mul_one]; simp only [Grp.mul_assoc]
    exact h1.symm
  have hc7_b : a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b = a ⋆ a ⋆ b ⋆ a ⋆ a := by
    calc a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b
        = a ⋆ a ⋆ b ⋆ (b ⋆ (a ⋆ b)) := by simp only [Grp.mul_assoc]
      _ = a ⋆ a ⋆ b ⋆ (b ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ (a ⋆ a))) := by rw [hab]
      _ = a ⋆ a ⋆ b ⋆ ((b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a)) := by simp only [Grp.mul_assoc]
      _ = a ⋆ a ⋆ b ⋆ a ⋆ a := by rw [hb5, Grp.one_mul]; simp only [Grp.mul_assoc]
  have hc7_a : a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a = b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b) := by
    have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b) = a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a := by
      calc b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b)
          = (b ⋆ (a ⋆ a ⋆ b ⋆ a)) ⋆ (a ⋆ b) := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ b ⋆ b ⋆ b) ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ (a ⋆ a)) := by rw [← hc5_b, hab]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a := by rw [hb5, Grp.mul_one]; simp only [Grp.mul_assoc]
    exact h1.symm
  have hc8_a : a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ a = (b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ b) := by
    have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ a) = a ⋆ a ⋆ b ⋆ b := by
      calc b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ a)
          = (b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b)) ⋆ a := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a) ⋆ a := by rw [← hc7_a]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ b := by rw [ha3, Grp.mul_one]
    have h2 := congrArg (fun x => (b ⋆ b ⋆ b ⋆ b) ⋆ x) h1
    rw [← Grp.mul_assoc, hb5, Grp.one_mul] at h2
    exact h2
  have hc9_b : a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ b = b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a) := by
    have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a) = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ b := by
      calc b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a)
          = (b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b)) ⋆ (b ⋆ a) := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a) ⋆ (a ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ b)) := by rw [← hc7_a, hba]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ (a ⋆ a ⋆ a) ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ b) := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b) ⋆ (b ⋆ b ⋆ b) := by rw [ha3, Grp.mul_one]; simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ b := by rw [hc7_b]; simp only [Grp.mul_assoc]
    exact h1.symm
  have hc10_b : a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b = (b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ b ⋆ a) := by
    have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b) = a ⋆ a ⋆ b ⋆ b ⋆ a := by
      calc b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b)
          = (b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a)) ⋆ b := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ b) ⋆ b := by rw [← hc9_b]
        _ = (a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b) ⋆ (b ⋆ b ⋆ b ⋆ b) := by rw [hc7_b]; simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ b) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ b ⋆ a := by rw [hb5, Grp.mul_one]
    have h2 := congrArg (fun x => (b ⋆ b ⋆ b ⋆ b) ⋆ x) h1
    rw [← Grp.mul_assoc, hb5, Grp.one_mul] at h2
    exact h2
  have hc11_b : a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a ⋆ b = (b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a) := by
    have h1 : b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a ⋆ b) = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a := by
      calc b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a ⋆ b)
          = (b ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a)) ⋆ (a ⋆ b) := by simp only [Grp.mul_assoc]
        _ = (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ b) ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ (a ⋆ a)) := by rw [← hc9_b, hab]
        _ = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a := by rw [hb5, Grp.mul_one]; simp only [Grp.mul_assoc]
    have h2 := congrArg (fun x => (b ⋆ b ⋆ b ⋆ b) ⋆ x) h1
    rw [← Grp.mul_assoc, hb5, Grp.one_mul] at h2
    exact h2
  let rep : Fin 12 → M.G := fun
    | ⟨0, _⟩ => Grp.one
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => a ⋆ a
    | ⟨3, _⟩ => a ⋆ a ⋆ b
    | ⟨4, _⟩ => a ⋆ a ⋆ b ⋆ a
    | ⟨5, _⟩ => a ⋆ a ⋆ b ⋆ b
    | ⟨6, _⟩ => a ⋆ a ⋆ b ⋆ a ⋆ a
    | ⟨7, _⟩ => a ⋆ a ⋆ b ⋆ b ⋆ a
    | ⟨8, _⟩ => a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b
    | ⟨9, _⟩ => a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b
    | ⟨10, _⟩ => a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a
    | ⟨11, _⟩ => a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a
  apply not_infinite_of_right_cosets (a := a) (b := b) (p := 3) (q := 5) (C := 12)
    (by omega) (by omega) (by omega) M.ord1.1 M.ord2.1 M.gen rep rfl ?_ ?_ M.inf
  · intro ⟨c, hc⟩
    match c, hc with
    | 0, _ => exact ⟨0, ⟨1, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 1, _ => exact ⟨0, ⟨2, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 2, _ => exact ⟨0, ⟨0, by omega⟩, by simp [rep, gpow, Grp.one_mul, ha3]⟩
    | 3, _ => exact ⟨0, ⟨4, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 4, _ => exact ⟨0, ⟨6, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 5, _ => exact ⟨0, ⟨7, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 6, _ =>
      refine ⟨0, ⟨3, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ a = Grp.one ⋆ (a ⋆ a ⋆ b)
      rw [Grp.one_mul]; calc a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ a = a ⋆ a ⋆ b ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b := by rw [ha3, Grp.mul_one]
    | 7, _ =>
      refine ⟨1, ⟨8, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a = (Grp.one ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b)
      rw [Grp.one_mul]; exact hc7_a
    | 8, _ =>
      refine ⟨4, ⟨5, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ a = (Grp.one ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ b)
      rw [Grp.one_mul]; exact hc8_a
    | 9, _ => exact ⟨0, ⟨10, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 10, _ => exact ⟨0, ⟨11, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 11, _ =>
      refine ⟨0, ⟨9, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a ⋆ a = Grp.one ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b)
      rw [Grp.one_mul]
      calc a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a ⋆ a
          = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ (a ⋆ a ⋆ a) := by simp only [Grp.mul_assoc]
        _ = a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b := by rw [ha3, Grp.mul_one]
  · intro ⟨c, hc⟩
    match c, hc with
    | 0, _ => exact ⟨1, ⟨0, by omega⟩, by simp [rep, gpow, Grp.one_mul, Grp.mul_one]⟩
    | 1, _ =>
      refine ⟨4, ⟨2, by omega⟩, ?_⟩
      change a ⋆ b = (Grp.one ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a)
      rw [Grp.one_mul]; exact hab
    | 2, _ => exact ⟨0, ⟨3, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 3, _ => exact ⟨0, ⟨5, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 4, _ =>
      refine ⟨0, ⟨1, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ b = Grp.one ⋆ a
      rw [Grp.one_mul]; exact haab_a_b
    | 5, _ =>
      refine ⟨1, ⟨4, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ b ⋆ b = (Grp.one ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a)
      rw [Grp.one_mul]; exact hc5_b
    | 6, _ => exact ⟨0, ⟨8, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 7, _ =>
      refine ⟨0, ⟨6, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b = Grp.one ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a)
      rw [Grp.one_mul]; exact hc7_b
    | 8, _ => exact ⟨0, ⟨9, by omega⟩, by simp [rep, gpow, Grp.one_mul]⟩
    | 9, _ =>
      refine ⟨1, ⟨10, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ b = (Grp.one ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a)
      rw [Grp.one_mul]; exact hc9_b
    | 10, _ =>
      refine ⟨4, ⟨7, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ b = (Grp.one ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ b ⋆ a)
      rw [Grp.one_mul]; exact hc10_b
    | 11, _ =>
      refine ⟨4, ⟨11, by omega⟩, ?_⟩
      change a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a ⋆ b = (Grp.one ⋆ b ⋆ b ⋆ b ⋆ b) ⋆ (a ⋆ a ⋆ b ⋆ a ⋆ a ⋆ b ⋆ b ⋆ a ⋆ a)
      rw [Grp.one_mul]; exact hc11_b

/-- Helper: if an abelian normal subgroup <x, y> of index K satisfies x^D = 1 and y^D = 1 (D >= 1),
    then G is finite (contradicting IsInfinite G). -/
theorem not_infinite_of_bounded_semidirect {G : Type} [Grp G] {x y r : G} {K D : Nat}
    (hK : K ≥ 1) (hD : D ≥ 1)
    (hxD : gpow x D = Grp.one) (hyD : gpow y D = Grp.one)
    (hsurj : ∀ g : G, ∃ (m n : Int) (k : Fin K), g = zpow x m ⋆ zpow y n ⋆ gpow r k.val) :
    ¬ IsInfinite G := by
  intro hinf
  have hzpow_mod : ∀ (u : G), gpow u D = Grp.one → ∀ z : Int, ∃ j : Nat, j < D ∧ zpow u z = gpow u j := by
    intro u huD z
    have hD_pos : (D : Int) > 0 := by omega
    let q := z / (D : Int)
    let rem := z % (D : Int)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (by omega)
    have hrem_lt : rem < (D : Int) := Int.emod_lt_of_pos z hD_pos
    have hdiv : (D : Int) * q + rem = z := Int.mul_ediv_add_emod z (D : Int)
    have hq_pow : zpow u ((D : Int) * q) = Grp.one := by
      have hmul : ∀ (k : Int), zpow u ((D : Int) * k) = zpow (gpow u D) k := by
        intro k
        cases k with
        | ofNat k =>
          change gpow u (D * k) = gpow (gpow u D) k
          exact gpow_mul u D k
        | negSucc k =>
          have hpos : D * (k + 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
          have heq : (D : Int) * Int.negSucc k = Int.negSucc (D * (k + 1) - 1) := by
            have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
            have h2 : Int.negSucc (D * (k + 1) - 1) = -((D * (k + 1) - 1 + 1 : Nat) : Int) := rfl
            rw [h1, h2, Nat.sub_add_cancel hpos, Int.mul_neg]
            rfl
          rw [heq]
          change (gpow u (D * (k + 1) - 1 + 1))⁻¹ᵍ = (gpow (gpow u D) (k + 1))⁻¹ᵍ
          rw [Nat.sub_add_cancel hpos, gpow_mul]
      rw [hmul, huD]
      cases q with
      | ofNat k => exact gpow_one_base k
      | negSucc k => change (gpow Grp.one (k + 1))⁻¹ᵍ = Grp.one; rw [gpow_one_base, g_inv_one]
    refine ⟨rem.toNat, by omega, ?_⟩
    rw [← hdiv, zpow_add, hq_pow, Grp.one_mul]
    have htoNat : ((rem.toNat : Nat) : Int) = rem := Int.toNat_of_nonneg hrem_nn
    rw [← htoNat]; rfl
  -- Surjection from Fin (D * D * K) → G
  let surj : Fin (D * D * K) → G := fun idx =>
    let k := idx.val % K
    let q1 := idx.val / K
    let j := q1 % D
    let i := q1 / D
    gpow x i ⋆ gpow y j ⋆ gpow r k
  apply hinf (D * D * K) surj
  intro g
  rcases hsurj g with ⟨m, n, k, hg⟩
  rcases hzpow_mod x hxD m with ⟨i, hi, hxm⟩
  rcases hzpow_mod y hyD n with ⟨j, hj, hyn⟩
  let idxVal := (i * D + j) * K + k.val
  have hq1_lt : i * D + j < D * D := by
    have h1 : i + 1 ≤ D := hi
    have h2 : i * D + j < (i + 1) * D := by rw [Nat.succ_mul]; omega
    have h3 : (i + 1) * D ≤ D * D := Nat.mul_le_mul_right D h1
    omega
  have hlt : idxVal < D * D * K := by
    have h1 : (i * D + j) * K + k.val < (i * D + j + 1) * K := by rw [Nat.succ_mul]; have := k.isLt; omega
    have h2 : (i * D + j + 1) * K ≤ D * D * K := Nat.mul_le_mul_right K hq1_lt
    omega
  refine ⟨⟨idxVal, hlt⟩, ?_⟩
  simp only [surj]
  have hk_eq : idxVal % K = k.val := by
    show ((i * D + j) * K + k.val) % K = k.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hq1_eq : idxVal / K = i * D + j := by
    show ((i * D + j) * K + k.val) / K = i * D + j
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt, Nat.add_zero]
  have hj_eq : (idxVal / K) % D = j := by
    rw [hq1_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hi_eq : (idxVal / K) / D = i := by
    rw [hq1_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  rw [hk_eq, hj_eq, hi_eq, ← hxm, ← hyn, ← hg]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_sq_pos {a : Int} (h : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl h
    | succ k =>
      change (0 : Int) < Int.ofNat ((k + 1) * (k + 1))
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc n =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

private def R4 (k : Nat) (v : Int × Int) : Int × Int :=
  match k % 4 with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | _ => (v.2, -v.1)

private def mul44 (u v : (Int × Int) × Fin 4) : (Int × Int) × Fin 4 :=
  let w := R4 u.2.val v.1
  ((u.1.1 + w.1, u.1.2 + w.2), ⟨(u.2.val + v.2.val) % 4, Nat.mod_lt _ (by omega)⟩)

private def inv44 (u : (Int × Int) × Fin 4) : (Int × Int) × Fin 4 :=
  let nk := (4 - u.2.val) % 4
  (R4 nk (-u.1.1, -u.1.2), ⟨nk, Nat.mod_lt _ (by omega)⟩)

private def eta44 (u : (Int × Int) × Fin 4) : (Int × Int) × Fin 4 :=
  ((u.1.2, u.1.1), ⟨(4 - u.2.val) % 4, Nat.mod_lt _ (by omega)⟩)

private theorem mul44_inv_left (u : (Int × Int) × Fin 4) :
    mul44 (inv44 u) u = ((0, 0), ⟨0, by omega⟩) := by
  rcases u with ⟨⟨m, n⟩, ⟨k, hk⟩⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply Prod.ext
    · apply Prod.ext <;> (simp [mul44, inv44, R4]; try omega)
    · exact Fin.ext (by simp [mul44, inv44]; try decide)

private theorem eta44_invol (u : (Int × Int) × Fin 4) : eta44 (eta44 u) = u := by
  rcases u with ⟨⟨m, n⟩, ⟨k, hk⟩⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply Prod.ext
    · rfl
    · exact Fin.ext (by simp [eta44]; try decide)

private theorem eta44_hom (u v : (Int × Int) × Fin 4) :
    eta44 (mul44 u v) = mul44 (eta44 u) (eta44 v) := by
  rcases u with ⟨⟨m1, n1⟩, ⟨k1, hk1⟩⟩
  rcases v with ⟨⟨m2, n2⟩, ⟨k2, hk2⟩⟩
  match k1, hk1, k2, hk2 with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
    apply Prod.ext
    · apply Prod.ext <;> (simp [eta44, mul44, R4]; try omega)
    · exact Fin.ext (by simp [eta44, mul44]; try decide)

/-- Non-existence for {4, 4}: every infinite quotient of Delta+(4, 4, 2) is isomorphic to Z^2 x| Z_4, which is regular. -/
theorem no_map_4_4 : ¬ Nonempty (InfiniteChiralMap (.fin 4 (by omega)) (.fin 4 (by omega))) := by
  rintro ⟨M⟩
  letI := M.grp
  let a := M.s1; let b := M.s2
  have ha4 : a ⋆ a ⋆ a ⋆ a = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord1.1
  have hb4 : b ⋆ b ⋆ b ⋆ b = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord2.1
  have ha_inv : a⁻¹ᵍ = a ⋆ a ⋆ a := by
    have h := congrArg (fun x => a⁻¹ᵍ ⋆ x) ha4
    simp only [← Grp.mul_assoc] at h
    rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h; exact h.symm
  have hb_inv : b⁻¹ᵍ = b ⋆ b ⋆ b := by
    have h := congrArg (fun x => b⁻¹ᵍ ⋆ x) hb4
    simp only [← Grp.mul_assoc] at h
    rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h; exact h.symm
  have hab : a ⋆ b = b⁻¹ᵍ ⋆ a⁻¹ᵍ := spherical_ab_inv M.halfTurn
  have hba : b ⋆ a = a⁻¹ᵍ ⋆ b⁻¹ᵍ := spherical_ba_inv M.halfTurn
  -- Translations x = b * a^-1, y = a * x * a^-1
  let x := b ⋆ a⁻¹ᵍ
  let y := a ⋆ x ⋆ a⁻¹ᵍ
  have hax : a ⋆ x ⋆ a⁻¹ᵍ = y := rfl
  have hay : a ⋆ y ⋆ a⁻¹ᵍ = x⁻¹ᵍ := by
    calc a ⋆ y ⋆ a⁻¹ᵍ
        = a ⋆ a ⋆ (b ⋆ a⁻¹ᵍ) ⋆ a⁻¹ᵍ ⋆ a⁻¹ᵍ := by simp only [y, x, Grp.mul_assoc]
      _ = a ⋆ a ⋆ b ⋆ (a⁻¹ᵍ ⋆ a⁻¹ᵍ ⋆ a⁻¹ᵍ) := by simp only [Grp.mul_assoc]
      _ = a ⋆ a ⋆ b ⋆ a := by
          have ha3_inv : a⁻¹ᵍ ⋆ a⁻¹ᵍ ⋆ a⁻¹ᵍ = a := by
            have h := congrArg Grp.inv ha_inv
            rw [g_inv_inv, g_mul_inv_rev, g_mul_inv_rev] at h
            rw [← Grp.mul_assoc] at h; exact h.symm
          rw [ha3_inv]
      _ = a ⋆ a ⋆ (a⁻¹ᵍ ⋆ b⁻¹ᵍ) := by rw [Grp.mul_assoc, hba]
      _ = a ⋆ (a ⋆ a⁻¹ᵍ) ⋆ b⁻¹ᵍ := by simp only [Grp.mul_assoc]
      _ = a ⋆ b⁻¹ᵍ := by rw [Grp.mul_right_inv, Grp.mul_one]
      _ = (b ⋆ a⁻¹ᵍ)⁻¹ᵍ := by rw [g_mul_inv_rev, g_inv_inv]
  have hxy : x ⋆ y = y ⋆ x := by
    have h1 : x ⋆ y = b ⋆ b ⋆ (a ⋆ a) := by
      calc x ⋆ y
          = (b ⋆ a⁻¹ᵍ) ⋆ (a ⋆ (b ⋆ a⁻¹ᵍ) ⋆ a⁻¹ᵍ) := rfl
        _ = b ⋆ (a⁻¹ᵍ ⋆ a) ⋆ b ⋆ (a⁻¹ᵍ ⋆ a⁻¹ᵍ) := by simp only [Grp.mul_assoc]
        _ = b ⋆ b ⋆ (a⁻¹ᵍ ⋆ a⁻¹ᵍ) := by rw [Grp.mul_left_inv, Grp.mul_one]
        _ = b ⋆ b ⋆ (a ⋆ a) := by
            have ha2 : a⁻¹ᵍ ⋆ a⁻¹ᵍ = a ⋆ a := by
              have h := congrArg (fun z => a⁻¹ᵍ ⋆ a⁻¹ᵍ ⋆ z) ha4
              simp only [← Grp.mul_assoc] at h
              rw [Grp.mul_assoc a⁻¹ᵍ a⁻¹ᵍ a, Grp.mul_left_inv, Grp.mul_one, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
              exact h.symm
            rw [ha2]
    have h2 : y ⋆ x = b ⋆ b ⋆ (a ⋆ a) := by
      calc y ⋆ x
          = a ⋆ (b ⋆ a⁻¹ᵍ) ⋆ a⁻¹ᵍ ⋆ (b ⋆ a⁻¹ᵍ) := rfl
        _ = a ⋆ b ⋆ (a⁻¹ᵍ ⋆ a⁻¹ᵍ) ⋆ b ⋆ a⁻¹ᵍ := by simp only [Grp.mul_assoc]
        _ = a ⋆ (b ⋆ a) ⋆ (a ⋆ b) ⋆ a⁻¹ᵍ := by
            have ha2 : a⁻¹ᵍ ⋆ a⁻¹ᵍ = a ⋆ a := by
              have h := congrArg (fun z => a⁻¹ᵍ ⋆ a⁻¹ᵍ ⋆ z) ha4
              simp only [← Grp.mul_assoc] at h
              rw [Grp.mul_assoc a⁻¹ᵍ a⁻¹ᵍ a, Grp.mul_left_inv, Grp.mul_one, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
              exact h.symm
            rw [ha2]; simp only [Grp.mul_assoc]
        _ = a ⋆ (a⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ (b⁻¹ᵍ ⋆ a⁻¹ᵍ) ⋆ a⁻¹ᵍ := by rw [hba, hab]
        _ = (a ⋆ a⁻¹ᵍ) ⋆ (b⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ (a⁻¹ᵍ ⋆ a⁻¹ᵍ) := by simp only [Grp.mul_assoc]
        _ = (b⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ (a⁻¹ᵍ ⋆ a⁻¹ᵍ) := by rw [Grp.mul_right_inv, Grp.one_mul]
        _ = b ⋆ b ⋆ (a ⋆ a) := by
            have ha2 : a⁻¹ᵍ ⋆ a⁻¹ᵍ = a ⋆ a := by
              have h := congrArg (fun z => a⁻¹ᵍ ⋆ a⁻¹ᵍ ⋆ z) ha4
              simp only [← Grp.mul_assoc] at h
              rw [Grp.mul_assoc a⁻¹ᵍ a⁻¹ᵍ a, Grp.mul_left_inv, Grp.mul_one, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
              exact h.symm
            have hb2 : b⁻¹ᵍ ⋆ b⁻¹ᵍ = b ⋆ b := by
              have h := congrArg (fun z => b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ z) hb4
              simp only [← Grp.mul_assoc] at h
              rw [Grp.mul_assoc b⁻¹ᵍ b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one, Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
              exact h.symm
            rw [ha2, hb2]
    rw [h1, h2]
  -- Commutativity of zpow x m and zpow y n
  have hxy_zpow : ∀ m n : Int, zpow x m ⋆ zpow y n = zpow y n ⋆ zpow x m := by
    have hx_y : ∀ n : Int, x ⋆ zpow y n = zpow y n ⋆ x := by
      have hnat : ∀ k : Nat, x ⋆ gpow y k = gpow y k ⋆ x := by
        intro k; induction k with
        | zero => simp [gpow, Grp.one_mul, Grp.mul_one]
        | succ k ih => rw [gpow, ← Grp.mul_assoc, ih, Grp.mul_assoc, hxy, ← Grp.mul_assoc]
      intro n; cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        have h := congrArg (fun z => (gpow y (k + 1))⁻¹ᵍ ⋆ z ⋆ (gpow y (k + 1))⁻¹ᵍ) (hnat (k + 1))
        have hl : (gpow y (k + 1))⁻¹ᵍ ⋆ (x ⋆ gpow y (k + 1)) ⋆ (gpow y (k + 1))⁻¹ᵍ = (gpow y (k + 1))⁻¹ᵍ ⋆ x := by
          simp only [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
        have hr : (gpow y (k + 1))⁻¹ᵍ ⋆ (gpow y (k + 1) ⋆ x) ⋆ (gpow y (k + 1))⁻¹ᵍ = x ⋆ (gpow y (k + 1))⁻¹ᵍ := by
          rw [← Grp.mul_assoc (gpow y (k + 1))⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul]
        rw [hl, hr] at h; exact h.symm
    intro m n
    cases m with
    | ofNat k =>
      induction k with
      | zero => simp [zpow, gpow, Grp.one_mul, Grp.mul_one]
      | succ k ih =>
        change gpow x k ⋆ zpow y n = zpow y n ⋆ gpow x k at ih
        change (gpow x k ⋆ x) ⋆ zpow y n = zpow y n ⋆ (gpow x k ⋆ x)
        rw [Grp.mul_assoc, hx_y, ← Grp.mul_assoc, ih, Grp.mul_assoc]
    | negSucc k =>
      have hpos : gpow x (k + 1) ⋆ zpow y n = zpow y n ⋆ gpow x (k + 1) := by
        induction (k + 1) with
        | zero => simp [gpow, Grp.one_mul, Grp.mul_one]
        | succ r ih => rw [gpow, Grp.mul_assoc, hx_y, ← Grp.mul_assoc, ih, Grp.mul_assoc]
      have h := congrArg (fun z => (gpow x (k + 1))⁻¹ᵍ ⋆ z ⋆ (gpow x (k + 1))⁻¹ᵍ) hpos
      have hl : (gpow x (k + 1))⁻¹ᵍ ⋆ (gpow x (k + 1) ⋆ zpow y n) ⋆ (gpow x (k + 1))⁻¹ᵍ = zpow y n ⋆ (gpow x (k + 1))⁻¹ᵍ := by
        rw [← Grp.mul_assoc (gpow x (k + 1))⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul]
      have hr : (gpow x (k + 1))⁻¹ᵍ ⋆ (zpow y n ⋆ gpow x (k + 1)) ⋆ (gpow x (k + 1))⁻¹ᵍ = (gpow x (k + 1))⁻¹ᵍ ⋆ zpow y n := by
        simp only [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
      rw [hl, hr] at h; exact h.symm
  -- Action of a on zpow x m * zpow y n: a * (x^m * y^n) * a^-1 = x^(-n) * y^m
  have hconj_zpow : ∀ (u v : M.G), a ⋆ u ⋆ a⁻¹ᵍ = v → ∀ m : Int, a ⋆ zpow u m ⋆ a⁻¹ᵍ = zpow v m := by
    intro u v huv m
    have hnat : ∀ k : Nat, a ⋆ gpow u k ⋆ a⁻¹ᵍ = gpow v k := by
      intro k; induction k with
      | zero => simp [gpow, Grp.mul_one, Grp.mul_right_inv]
      | succ k ih =>
        calc a ⋆ (gpow u k ⋆ u) ⋆ a⁻¹ᵍ
            = (a ⋆ gpow u k ⋆ a⁻¹ᵍ) ⋆ (a ⋆ u ⋆ a⁻¹ᵍ) := by
              simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc a⁻¹ᵍ a, Grp.mul_left_inv, Grp.one_mul]
          _ = gpow v k ⋆ v := by rw [ih, huv]
    cases m with
    | ofNat k => exact hnat k
    | negSucc k =>
      have h := congrArg Grp.inv (hnat (k + 1))
      rw [g_mul_inv_rev, g_mul_inv_rev, g_inv_inv] at h
      simpa [zpow, Grp.mul_assoc] using h
  have hconj_pair : ∀ m n : Int, a ⋆ (zpow x m ⋆ zpow y n) ⋆ a⁻¹ᵍ = zpow x (-n) ⋆ zpow y m := by
    intro m n
    calc a ⋆ (zpow x m ⋆ zpow y n) ⋆ a⁻¹ᵍ
        = (a ⋆ zpow x m ⋆ a⁻¹ᵍ) ⋆ (a ⋆ zpow y n ⋆ a⁻¹ᵍ) := by
          simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc a⁻¹ᵍ a, Grp.mul_left_inv, Grp.one_mul]
      _ = zpow y m ⋆ zpow x⁻¹ᵍ n := by rw [hconj_zpow x y hax m, hconj_zpow y x⁻¹ᵍ hay n]
      _ = zpow y m ⋆ zpow x (-n) := by rw [zpow_inv_base, zpow_neg]
      _ = zpow x (-n) ⋆ zpow y m := (hxy_zpow (-n) m).symm
  -- Rotation R4^k on Z^2
  let phi : (Int × Int) × Fin 4 → M.G := fun ((m, n), k) => zpow x m ⋆ zpow y n ⋆ gpow a k.val
  have hconj_k : ∀ (k : Nat) (m n : Int),
      gpow a k ⋆ (zpow x m ⋆ zpow y n) =
      (zpow x (R4 k (m, n)).1 ⋆ zpow y (R4 k (m, n)).2) ⋆ gpow a k := by
    intro k
    induction k with
    | zero => intro m n; simp [gpow, R4, Grp.one_mul, Grp.mul_one]
    | succ k ih =>
      intro m n
      have hstep : a ⋆ (zpow x m ⋆ zpow y n) = (zpow x (-n) ⋆ zpow y m) ⋆ a := by
        have h := congrArg (fun z => z ⋆ a) (hconj_pair m n)
        rw [Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one] at h; exact h
      have hcomm : gpow a (k + 1) = gpow a k ⋆ a := rfl
      rw [hcomm, Grp.mul_assoc, hstep, ← Grp.mul_assoc, ih (-n) m, Grp.mul_assoc]
      have hR : R4 k (-n, m) = R4 (k + 1) (m, n) := by
        simp only [R4]
        have hm : k % 4 < 4 := Nat.mod_lt k (by omega)
        have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
        rw [h1]
        match h : k % 4 with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | 3 => simp
        | r + 4 => omega
      rw [hR]
  -- Semidirect product multiplication on (Int × Int) × Fin 4
  have hphi_mul : ∀ u v, phi (mul44 u v) = phi u ⋆ phi v := by
    intro ⟨⟨m1, n1⟩, k1⟩ ⟨⟨m2, n2⟩, k2⟩
    simp only [phi, mul44]
    have hpow_mod : gpow a ((k1.val + k2.val) % 4) = gpow a (k1.val + k2.val) := by
      have hdiv := Nat.div_add_mod (k1.val + k2.val) 4
      symm
      calc gpow a (k1.val + k2.val) = gpow a (4 * ((k1.val + k2.val) / 4) + (k1.val + k2.val) % 4) := by rw [hdiv]
        _ = gpow a (4 * ((k1.val + k2.val) / 4)) ⋆ gpow a ((k1.val + k2.val) % 4) := gpow_add a _ _
        _ = gpow (gpow a 4) ((k1.val + k2.val) / 4) ⋆ gpow a ((k1.val + k2.val) % 4) := by rw [gpow_mul]
        _ = gpow a ((k1.val + k2.val) % 4) := by rw [M.ord1.1, gpow_one_base, Grp.one_mul]
    rw [hpow_mod, gpow_add]
    have hc := hconj_k k1.val m2 n2
    calc zpow x (m1 + (R4 k1.val (m2, n2)).1) ⋆ zpow y (n1 + (R4 k1.val (m2, n2)).2) ⋆ (gpow a k1.val ⋆ gpow a k2.val)
        = (zpow x m1 ⋆ zpow x (R4 k1.val (m2, n2)).1) ⋆ (zpow y n1 ⋆ zpow y (R4 k1.val (m2, n2)).2) ⋆ (gpow a k1.val ⋆ gpow a k2.val) := by
          rw [zpow_add, zpow_add]
      _ = (zpow x m1 ⋆ zpow y n1) ⋆ ((zpow x (R4 k1.val (m2, n2)).1 ⋆ zpow y (R4 k1.val (m2, n2)).2) ⋆ gpow a k1.val) ⋆ gpow a k2.val := by
          simp only [Grp.mul_assoc]
          apply congrArg (Grp.mul (zpow x m1))
          rw [← Grp.mul_assoc (zpow x (R4 k1.val (m2, n2)).1) (zpow y n1),
              hxy_zpow, Grp.mul_assoc]
      _ = (zpow x m1 ⋆ zpow y n1) ⋆ (gpow a k1.val ⋆ (zpow x m2 ⋆ zpow y n2)) ⋆ gpow a k2.val := by rw [← hc]
      _ = (zpow x m1 ⋆ zpow y n1 ⋆ gpow a k1.val) ⋆ (zpow x m2 ⋆ zpow y n2 ⋆ gpow a k2.val) := by simp only [Grp.mul_assoc]
  -- phi is surjective (image contains 1, a, b and is closed under mul and inv)
  have hphi_one : phi ((0, 0), ⟨0, by omega⟩) = Grp.one := by simp [phi, zpow, gpow, Grp.one_mul]
  have hphi_inv : ∀ u, phi (inv44 u) = (phi u)⁻¹ᵍ := by
    intro u
    have h1 : phi (inv44 u) ⋆ phi u = Grp.one := by
      rw [← hphi_mul (inv44 u) u, mul44_inv_left u, hphi_one]
    have h2 := congrArg (fun z => z ⋆ (phi u)⁻¹ᵍ) h1
    rw [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one, Grp.one_mul] at h2
    exact h2
  have hphi_a : phi ((0, 0), ⟨1, by omega⟩) = a := by simp [phi, zpow, gpow, Grp.one_mul]
  have hphi_b : phi ((1, 0), ⟨1, by omega⟩) = b := by
    simp only [phi, zpow_one, zpow_zero, gpow_one, Grp.mul_one, x]
    rw [Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one]
  have hphi_surj : Function.Surjective phi := by
    intro g
    have hg := M.gen g
    induction hg with
    | one => exact ⟨((0, 0), ⟨0, by omega⟩), hphi_one⟩
    | gen1 => exact ⟨((0, 0), ⟨1, by omega⟩), hphi_a⟩
    | gen2 => exact ⟨((1, 0), ⟨1, by omega⟩), hphi_b⟩
    | mul _ _ iha ihb =>
      rcases iha with ⟨u, hu⟩; rcases ihb with ⟨v, hv⟩
      exact ⟨mul44 u v, by rw [hphi_mul, hu, hv]⟩
    | inv _ ih =>
      rcases ih with ⟨u, hu⟩
      exact ⟨inv44 u, by rw [hphi_inv, hu]⟩
  -- Because G is infinite, phi MUST be injective!
  have hphi_ker : ∀ u, phi u = Grp.one → u = ((0, 0), ⟨0, by omega⟩) := by
    have htrans_zero : ∀ m n : Int, zpow x m ⋆ zpow y n = Grp.one → m = 0 ∧ n = 0 := by
      intro m n hmn
      apply Classical.byContradiction
      intro hne
      have hD_pos : (m * m + n * n).toNat ≥ 1 := by
        have h1 : m * m + n * n > 0 := by
          by_cases hm : m = 0
          · have hn : n ≠ 0 := fun h => hne ⟨hm, h⟩
            have h1 : n * n > 0 := int_sq_pos hn
            have h2 : m * m ≥ 0 := int_sq_nonneg m
            omega
          · have h2 : m * m > 0 := int_sq_pos hm
            have h3 : n * n ≥ 0 := int_sq_nonneg n
            omega
        omega
      let D := (m * m + n * n).toNat
      have hD_eq : (D : Int) = m * m + n * n := by
        have : m * m + n * n ≥ 0 := by
          have := int_sq_nonneg m; have := int_sq_nonneg n; omega
        exact Int.toNat_of_nonneg this
      have hrot : zpow x (-n) ⋆ zpow y m = Grp.one := by
        rw [← hconj_pair m n, hmn, Grp.mul_one, Grp.mul_right_inv]
      -- Linear combinations: (m,n)*m + (-n,m)*(-n) = (D, 0), and (m,n)*n + (-n,m)*m = (0, D)
      have hzpow_mul_pair : ∀ (p q c : Int), zpow x p ⋆ zpow y q = Grp.one → zpow x (p * c) ⋆ zpow y (q * c) = Grp.one := by
        intro p q c hpq
        have hnat : ∀ k : Nat, zpow x (p * k) ⋆ zpow y (q * k) = Grp.one := by
          intro k; induction k with
          | zero => simp [zpow, gpow, Grp.one_mul]
          | succ k ih =>
            have h1 : p * ((k + 1 : Nat) : Int) = p * (k : Int) + p := by
              rw [Int.natCast_add, Int.mul_add]; change p * (k : Int) + p * 1 = p * (k : Int) + p; rw [Int.mul_one]
            have h2 : q * ((k + 1 : Nat) : Int) = q * (k : Int) + q := by
              rw [Int.natCast_add, Int.mul_add]; change q * (k : Int) + q * 1 = q * (k : Int) + q; rw [Int.mul_one]
            rw [h1, h2, zpow_add, zpow_add]
            calc (zpow x (p * k) ⋆ zpow x p) ⋆ (zpow y (q * k) ⋆ zpow y q)
                = (zpow x (p * k) ⋆ zpow y (q * k)) ⋆ (zpow x p ⋆ zpow y q) := by
                  simp only [Grp.mul_assoc]; apply congrArg (Grp.mul (zpow x (p * k)))
                  rw [← Grp.mul_assoc (zpow x p), hxy_zpow, Grp.mul_assoc]
              _ = Grp.one := by rw [ih, hpq, Grp.one_mul]
        cases c with
        | ofNat k => exact hnat k
        | negSucc k =>
          have hpos := hnat (k + 1)
          have hinv := congrArg Grp.inv hpos
          rw [g_mul_inv_rev, g_inv_one, ← zpow_neg, ← zpow_neg, ← hxy_zpow] at hinv
          have h1 : -(p * ((k + 1 : Nat) : Int)) = p * Int.negSucc k := by
            rw [Int.negSucc_eq, Int.mul_neg]; rfl
          have h2 : -(q * ((k + 1 : Nat) : Int)) = q * Int.negSucc k := by
            rw [Int.negSucc_eq, Int.mul_neg]; rfl
          rwa [h1, h2] at hinv
      have hxD : gpow x D = Grp.one := by
        have h1 := hzpow_mul_pair m n m hmn
        have h2 := hzpow_mul_pair (-n) m (-n) hrot
        have h3 : (zpow x (m * m) ⋆ zpow y (n * m)) ⋆ (zpow x ((-n) * (-n)) ⋆ zpow y (m * (-n))) = Grp.one := by
          rw [h1, h2, Grp.one_mul]
        have h4 : zpow x (m * m + (-n) * (-n)) ⋆ zpow y (n * m + m * (-n)) = Grp.one := by
          rw [zpow_add, zpow_add]
          calc (zpow x (m * m) ⋆ zpow x ((-n) * (-n))) ⋆ (zpow y (n * m) ⋆ zpow y (m * (-n)))
              = (zpow x (m * m) ⋆ zpow y (n * m)) ⋆ (zpow x ((-n) * (-n)) ⋆ zpow y (m * (-n))) := by
                simp only [Grp.mul_assoc]; apply congrArg (Grp.mul (zpow x (m * m)))
                rw [← Grp.mul_assoc (zpow x ((-n) * (-n))), hxy_zpow, Grp.mul_assoc]
            _ = Grp.one := h3
        have h5 : m * m + (-n) * (-n) = (D : Int) := by
          have : (-n) * (-n) = n * n := Int.neg_mul_neg n n
          omega
        have h6 : n * m + m * (-n) = 0 := by
          have : m * (-n) = -(m * n) := Int.mul_neg m n
          have : n * m = m * n := Int.mul_comm n m
          omega
        rw [h5, h6, zpow_zero, Grp.mul_one] at h4
        exact h4
      have hyD : gpow y D = Grp.one := by
        have h1 := hzpow_mul_pair m n n hmn
        have h2 := hzpow_mul_pair (-n) m m hrot
        have h3 : (zpow x (m * n) ⋆ zpow y (n * n)) ⋆ (zpow x ((-n) * m) ⋆ zpow y (m * m)) = Grp.one := by
          rw [h1, h2, Grp.one_mul]
        have h4 : zpow x (m * n + (-n) * m) ⋆ zpow y (n * n + m * m) = Grp.one := by
          rw [zpow_add, zpow_add]
          calc (zpow x (m * n) ⋆ zpow x ((-n) * m)) ⋆ (zpow y (n * n) ⋆ zpow y (m * m))
              = (zpow x (m * n) ⋆ zpow y (n * n)) ⋆ (zpow x ((-n) * m) ⋆ zpow y (m * m)) := by
                simp only [Grp.mul_assoc]; apply congrArg (Grp.mul (zpow x (m * n)))
                rw [← Grp.mul_assoc (zpow x ((-n) * m)), hxy_zpow, Grp.mul_assoc]
            _ = Grp.one := h3
        have h5 : m * n + (-n) * m = 0 := by
          have : (-n) * m = -(n * m) := Int.neg_mul n m
          have : n * m = m * n := Int.mul_comm n m
          omega
        have h6 : n * n + m * m = (D : Int) := by omega
        rw [h5, h6, zpow_zero, Grp.one_mul] at h4
        exact h4
      exact not_infinite_of_bounded_semidirect (x := x) (y := y) (r := a) (K := 4) (D := D)
        (by omega) hD_pos hxD hyD (fun g => by rcases hphi_surj g with ⟨⟨⟨m', n'⟩, k'⟩, hg⟩; exact ⟨m', n', k', hg.symm⟩) M.inf
    intro ⟨⟨m, n⟩, k⟩ hu
    rcases k with ⟨kv, hk⟩
    match kv, hk with
    | 0, _ =>
      have hmn : zpow x m ⋆ zpow y n = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hu
      rcases htrans_zero m n hmn with ⟨hm, hn⟩
      subst hm; subst hn; rfl
    | 1, _ =>
      exfalso
      -- Conjugate ((m, n), 1) by ((1, 0), 0) and multiply by inverse: gives ((1, -1), 0) in ker(phi)!
      have hcomm : phi (mul44 (mul44 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨1, by omega⟩))
                        (mul44 ((-1, 0), ⟨0, by omega⟩) (inv44 ((m, n), ⟨1, by omega⟩)))) = Grp.one := by
        rw [hphi_mul _ _, hphi_mul _ _, hphi_mul _ _, hphi_inv _, hu, g_inv_one, Grp.mul_one, Grp.mul_one]
        rw [← hphi_mul ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩)]
        have h0 : mul44 ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩) = ((0, 0), ⟨0, by omega⟩) := by
          simp [mul44, R4]
        rw [h0, hphi_one]
      have hcalc : mul44 (mul44 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨1, by omega⟩))
                         (mul44 ((-1, 0), ⟨0, by omega⟩) (inv44 ((m, n), ⟨1, by omega⟩))) = ((1, -1), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp [mul44, inv44, R4]; omega)
        · exact Fin.ext (by simp [mul44, inv44]; try decide)
      rw [hcalc] at hcomm
      have hmn : zpow x 1 ⋆ zpow y (-1) = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hcomm
      have ⟨h1, _⟩ := htrans_zero 1 (-1) hmn
      omega
    | 2, _ =>
      exfalso
      have hcomm : phi (mul44 (mul44 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨2, by omega⟩))
                        (mul44 ((-1, 0), ⟨0, by omega⟩) (inv44 ((m, n), ⟨2, by omega⟩)))) = Grp.one := by
        rw [hphi_mul _ _, hphi_mul _ _, hphi_mul _ _, hphi_inv _, hu, g_inv_one, Grp.mul_one, Grp.mul_one]
        rw [← hphi_mul ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩)]
        have h0 : mul44 ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩) = ((0, 0), ⟨0, by omega⟩) := by
          simp [mul44, R4]
        rw [h0, hphi_one]
      have hcalc : mul44 (mul44 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨2, by omega⟩))
                         (mul44 ((-1, 0), ⟨0, by omega⟩) (inv44 ((m, n), ⟨2, by omega⟩))) = ((2, 0), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp [mul44, inv44, R4]; omega)
        · exact Fin.ext (by simp [mul44, inv44]; try decide)
      rw [hcalc] at hcomm
      have hmn : zpow x 2 ⋆ zpow y 0 = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hcomm
      have ⟨h1, _⟩ := htrans_zero 2 0 hmn
      omega
    | 3, _ =>
      exfalso
      have hcomm : phi (mul44 (mul44 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨3, by omega⟩))
                        (mul44 ((-1, 0), ⟨0, by omega⟩) (inv44 ((m, n), ⟨3, by omega⟩)))) = Grp.one := by
        rw [hphi_mul _ _, hphi_mul _ _, hphi_mul _ _, hphi_inv _, hu, g_inv_one, Grp.mul_one, Grp.mul_one]
        rw [← hphi_mul ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩)]
        have h0 : mul44 ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩) = ((0, 0), ⟨0, by omega⟩) := by
          simp [mul44, R4]
        rw [h0, hphi_one]
      have hcalc : mul44 (mul44 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨3, by omega⟩))
                         (mul44 ((-1, 0), ⟨0, by omega⟩) (inv44 ((m, n), ⟨3, by omega⟩))) = ((1, 1), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp [mul44, inv44, R4]; omega)
        · exact Fin.ext (by simp [mul44, inv44]; try decide)
      rw [hcalc] at hcomm
      have hmn : zpow x 1 ⋆ zpow y 1 = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hcomm
      have ⟨h1, _⟩ := htrans_zero 1 1 hmn
      omega
  have hphi_inj : Function.Injective phi := by
    intro u v huv
    have h1 : phi (mul44 (inv44 v) u) = Grp.one := by
      rw [hphi_mul, hphi_inv, huv, Grp.mul_left_inv]
    have h2 := hphi_ker (mul44 (inv44 v) u) h1
    -- mul44 (inv44 v) u = 1 implies u = v
    rcases u with ⟨⟨m1, n1⟩, ⟨k1, hk1⟩⟩
    rcases v with ⟨⟨m2, n2⟩, ⟨k2, hk2⟩⟩
    simp only [mul44, inv44, R4] at h2
    match k1, hk1, k2, hk2 with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ =>
      simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, Prod.mk.injEq] at h2
      have hm : m1 = m2 := by omega
      have hn : n1 = n2 := by omega
      subst hm; subst hn; rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
      simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, Prod.mk.injEq, Fin.mk.injEq] at h2; omega
  -- Construct the reflection automorphism eta44((m, n), k) = ((n, m), (4 - k) % 4) on G!
  let phiInv : M.G → (Int × Int) × Fin 4 := fun g => Classical.choose (hphi_surj g)
  have hphi_phiInv : ∀ g, phi (phiInv g) = g := fun g => Classical.choose_spec (hphi_surj g)
  have hphiInv_phi : ∀ u, phiInv (phi u) = u := fun u => hphi_inj (hphi_phiInv (phi u))
  apply M.chiral
  rw [hasReflectionAut_iff_inv M.G M.halfTurn]
  refine ⟨{
    toFun := fun g => phi (eta44 (phiInv g))
    invFun := fun g => phi (eta44 (phiInv g))
    left_inv := fun g => by rw [hphiInv_phi, eta44_invol, hphi_phiInv]
    right_inv := fun g => by rw [hphiInv_phi, eta44_invol, hphi_phiInv]
    map_mul := fun g1 g2 => by
      have hm : phiInv (g1 ⋆ g2) = mul44 (phiInv g1) (phiInv g2) := by
        apply hphi_inj
        rw [hphi_phiInv, hphi_mul, hphi_phiInv, hphi_phiInv]
      rw [hm, eta44_hom, hphi_mul]
  }, ?_, ?_⟩
  · change phi (eta44 (phiInv a)) = a⁻¹ᵍ
    have h1 : phiInv a = ((0, 0), ⟨1, by omega⟩) := by rw [← hphi_a]; exact hphiInv_phi ((0, 0), ⟨1, by omega⟩)
    rw [h1]
    have h2 : eta44 ((0, 0), ⟨1, by omega⟩) = inv44 ((0, 0), ⟨1, by omega⟩) := by decide
    rw [h2, hphi_inv, hphi_a]
  · change phi (eta44 (phiInv b)) = b⁻¹ᵍ
    have h1 : phiInv b = ((1, 0), ⟨1, by omega⟩) := by rw [← hphi_b]; exact hphiInv_phi ((1, 0), ⟨1, by omega⟩)
    rw [h1]
    have h2 : eta44 ((1, 0), ⟨1, by omega⟩) = inv44 ((1, 0), ⟨1, by omega⟩) := by decide
    rw [h2, hphi_inv, hphi_b]

private def R6 (k : Nat) (v : Int × Int) : Int × Int :=
  match k % 6 with
  | 0 => v
  | 1 => (-v.2, v.1 + v.2)
  | 2 => (-v.1 - v.2, v.1)
  | 3 => (-v.1, -v.2)
  | 4 => (v.2, -v.1 - v.2)
  | _ => (v.1 + v.2, -v.1)

private def mul36 (u v : (Int × Int) × Fin 6) : (Int × Int) × Fin 6 :=
  let w := R6 u.2.val v.1
  ((u.1.1 + w.1, u.1.2 + w.2), ⟨(u.2.val + v.2.val) % 6, Nat.mod_lt _ (by omega)⟩)

private def inv36 (u : (Int × Int) × Fin 6) : (Int × Int) × Fin 6 :=
  let nk := (6 - u.2.val) % 6
  (R6 nk (-u.1.1, -u.1.2), ⟨nk, Nat.mod_lt _ (by omega)⟩)

private def eta36 (u : (Int × Int) × Fin 6) : (Int × Int) × Fin 6 :=
  ((u.1.2, u.1.1), ⟨(6 - u.2.val) % 6, Nat.mod_lt _ (by omega)⟩)

private theorem mul36_inv_left (u : (Int × Int) × Fin 6) :
    mul36 (inv36 u) u = ((0, 0), ⟨0, by omega⟩) := by
  rcases u with ⟨⟨m, n⟩, ⟨k, hk⟩⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    apply Prod.ext
    · apply Prod.ext <;> (simp only [mul36, inv36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
    · exact Fin.ext (by simp [mul36, inv36]; try decide)

private theorem eta36_invol (u : (Int × Int) × Fin 6) : eta36 (eta36 u) = u := by
  rcases u with ⟨⟨m, n⟩, ⟨k, hk⟩⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    apply Prod.ext
    · rfl
    · exact Fin.ext (by simp [eta36]; try decide)

private theorem eta36_hom (u v : (Int × Int) × Fin 6) :
    eta36 (mul36 u v) = mul36 (eta36 u) (eta36 v) := by
  rcases u with ⟨⟨m1, n1⟩, ⟨k1, hk1⟩⟩
  rcases v with ⟨⟨m2, n2⟩, ⟨k2, hk2⟩⟩
  match k1, hk1, k2, hk2 with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ =>
    apply Prod.ext
    · apply Prod.ext <;> (simp only [eta36, mul36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
    · exact Fin.ext (by simp only [eta36, mul36]; try decide)

/-- Non-existence for {3, 6}: every infinite quotient of Delta+(3, 6, 2) is isomorphic to Z^2 x| Z_6, which is regular. -/
theorem no_map_3_6 : ¬ Nonempty (InfiniteChiralMap (.fin 3 (by omega)) (.fin 6 (by omega))) := by
  rintro ⟨M⟩
  letI := M.grp
  let a := M.s1; let b := M.s2
  have ha3 : a ⋆ a ⋆ a = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord1.1
  have hb6 : b ⋆ b ⋆ b ⋆ b ⋆ b ⋆ b = Grp.one := by simpa [gpow, Grp.one_mul] using M.ord2.1
  have ha_inv : a⁻¹ᵍ = a ⋆ a := by
    have h := congrArg (fun z => a⁻¹ᵍ ⋆ z) ha3
    simp only [← Grp.mul_assoc] at h
    rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h; exact h.symm
  have hb_inv : b⁻¹ᵍ = b ⋆ b ⋆ b ⋆ b ⋆ b := by
    have h := congrArg (fun z => b⁻¹ᵍ ⋆ z) hb6
    simp only [← Grp.mul_assoc] at h
    rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h; exact h.symm
  have hab : a ⋆ b = b⁻¹ᵍ ⋆ a⁻¹ᵍ := spherical_ab_inv M.halfTurn
  have hba : b ⋆ a = a⁻¹ᵍ ⋆ b⁻¹ᵍ := spherical_ba_inv M.halfTurn
  -- Translations x = a * b^-2, y = b * x * b^-1
  let x := a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ
  let y := b ⋆ x ⋆ b⁻¹ᵍ
  have hbx : b ⋆ x ⋆ b⁻¹ᵍ = y := rfl
  have hby : b ⋆ y ⋆ b⁻¹ᵍ = y ⋆ x⁻¹ᵍ := by
    -- Compute b^2 * a * b^-4 = b * a * b^-3 * b^2 * a^-1 = y * x^-1
    have h1 : y ⋆ x⁻¹ᵍ = b ⋆ a ⋆ b⁻¹ᵍ ⋆ a⁻¹ᵍ := by
      calc y ⋆ x⁻¹ᵍ
          = (b ⋆ (a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ b⁻¹ᵍ) ⋆ (b ⋆ b ⋆ a⁻¹ᵍ) := by
            simp only [y, x, g_mul_inv_rev, g_inv_inv, Grp.mul_assoc]
        _ = b ⋆ a ⋆ b⁻¹ᵍ ⋆ (b⁻¹ᵍ ⋆ (b⁻¹ᵍ ⋆ b) ⋆ b) ⋆ a⁻¹ᵍ := by simp only [Grp.mul_assoc]
        _ = b ⋆ a ⋆ b⁻¹ᵍ ⋆ a⁻¹ᵍ := by
            rw [Grp.mul_left_inv, Grp.mul_one, Grp.mul_left_inv, Grp.mul_one]
    have h2 : b ⋆ y ⋆ b⁻¹ᵍ = b ⋆ b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by
      simp only [y, x, Grp.mul_assoc]
    have h3 : b ⋆ a ⋆ b⁻¹ᵍ ⋆ a⁻¹ᵍ = b ⋆ b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by
      have ha_eq : a⁻¹ᵍ = b ⋆ a ⋆ b := by
        have h := congrArg (fun z => z ⋆ b) hba
        rw [Grp.mul_assoc a⁻¹ᵍ b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h; exact h.symm
      have hb4_inv : b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ = b ⋆ b := by
        have h := congrArg (fun z => b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ z) hb6
        simp only [← Grp.mul_assoc] at h
        rw [Grp.mul_assoc (b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ) b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h
        rw [Grp.mul_assoc (b⁻¹ᵍ ⋆ b⁻¹ᵍ) b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h
        rw [Grp.mul_assoc b⁻¹ᵍ b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h
        rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
        exact h.symm
      rw [show b ⋆ b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ = b ⋆ b ⋆ a ⋆ (b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ) by simp only [Grp.mul_assoc], hb4_inv]
      calc b ⋆ a ⋆ b⁻¹ᵍ ⋆ a⁻¹ᵍ
          = (b ⋆ a) ⋆ b⁻¹ᵍ ⋆ (a ⋆ a) := by rw [ha_inv]
        _ = (a⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ b⁻¹ᵍ ⋆ a ⋆ a := by rw [hba]; simp only [Grp.mul_assoc]
        _ = a⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ (b⁻¹ᵍ ⋆ a) ⋆ a := by simp only [Grp.mul_assoc]
        _ = (b ⋆ a ⋆ b) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ a ⋆ a := by rw [ha_eq]; simp only [Grp.mul_assoc]
        _ = b ⋆ a ⋆ (b ⋆ b⁻¹ᵍ) ⋆ b⁻¹ᵍ ⋆ a ⋆ a := by simp only [Grp.mul_assoc]
        _ = b ⋆ a ⋆ b⁻¹ᵍ ⋆ a ⋆ a := by rw [Grp.mul_right_inv, Grp.mul_one]
        _ = b ⋆ (a ⋆ (b⁻¹ᵍ ⋆ a ⋆ a)) := by simp only [Grp.mul_assoc]
        _ = b ⋆ (a ⋆ (b⁻¹ᵍ ⋆ a⁻¹ᵍ)) := by rw [Grp.mul_assoc b⁻¹ᵍ a a, ← ha_inv]
        _ = b ⋆ (a ⋆ (a ⋆ b)) := by rw [← hab]
        _ = b ⋆ (a⁻¹ᵍ ⋆ b) := by rw [← Grp.mul_assoc a a b, ← ha_inv]
        _ = b ⋆ ((b ⋆ a ⋆ b) ⋆ b) := by rw [ha_eq]
        _ = b ⋆ b ⋆ a ⋆ (b ⋆ b) := by simp only [Grp.mul_assoc]
    rw [h1, h2, h3]
  have hxy : x ⋆ y = y ⋆ x := by
    have h1 : x ⋆ y = a ⋆ b⁻¹ᵍ ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by
      calc x ⋆ y
          = (a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ (b ⋆ (a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ b⁻¹ᵍ) := rfl
        _ = a ⋆ b⁻¹ᵍ ⋆ (b⁻¹ᵍ ⋆ b) ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by simp only [Grp.mul_assoc]
        _ = a ⋆ b⁻¹ᵍ ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [Grp.mul_left_inv, Grp.mul_one]
    have hb3_inv : b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ = b ⋆ b ⋆ b := by
      have h := congrArg (fun z => b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ z) hb6
      simp only [← Grp.mul_assoc] at h
      rw [Grp.mul_assoc (b⁻¹ᵍ ⋆ b⁻¹ᵍ) b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h
      rw [Grp.mul_assoc b⁻¹ᵍ b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h
      rw [Grp.mul_left_inv, Grp.one_mul, Grp.mul_one] at h
      exact h.symm
    -- y * x = b * a * b^-3 * a * b^-2 = x * y
    have hyx : y ⋆ x = b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by
      simp only [y, x, Grp.mul_assoc]
    rw [h1, hyx]
    -- Re-use hyx_eq directly:
    have ha_eq : a⁻¹ᵍ = b ⋆ a ⋆ b := by
      have h := congrArg (fun z => z ⋆ b) hba
      rw [Grp.mul_assoc a⁻¹ᵍ b⁻¹ᵍ b, Grp.mul_left_inv, Grp.mul_one] at h; exact h.symm
    symm
    calc b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ
        = b ⋆ a ⋆ (b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by simp only [Grp.mul_assoc]
      _ = b ⋆ a ⋆ (b ⋆ b ⋆ b) ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [hb3_inv]
      _ = (b ⋆ a ⋆ b) ⋆ b ⋆ (b ⋆ a) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by simp only [Grp.mul_assoc]
      _ = a⁻¹ᵍ ⋆ b ⋆ (a⁻¹ᵍ ⋆ b⁻¹ᵍ) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [← ha_eq, hba]
      _ = a⁻¹ᵍ ⋆ (b ⋆ (b ⋆ a ⋆ b)) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [ha_eq]; simp only [Grp.mul_assoc]
      _ = (a ⋆ a) ⋆ b ⋆ b ⋆ a ⋆ (b ⋆ b⁻¹ᵍ) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [ha_inv]; simp only [Grp.mul_assoc]
      _ = a ⋆ (a ⋆ b) ⋆ b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [Grp.mul_right_inv, Grp.mul_one]; simp only [Grp.mul_assoc]
      _ = a ⋆ (b⁻¹ᵍ ⋆ a⁻¹ᵍ) ⋆ b ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [hab]
      _ = a ⋆ b⁻¹ᵍ ⋆ (a ⋆ (a ⋆ b) ⋆ a) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [ha_inv]; simp only [Grp.mul_assoc]
      _ = a ⋆ b⁻¹ᵍ ⋆ (a ⋆ (b⁻¹ᵍ ⋆ a⁻¹ᵍ) ⋆ a) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [hab]
      _ = a ⋆ b⁻¹ᵍ ⋆ (a ⋆ b⁻¹ᵍ ⋆ (a⁻¹ᵍ ⋆ a)) ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by simp only [Grp.mul_assoc]
      _ = a ⋆ b⁻¹ᵍ ⋆ a ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ ⋆ b⁻¹ᵍ := by rw [Grp.mul_left_inv, Grp.mul_one]; simp only [Grp.mul_assoc]
  -- Commutativity of zpow x m and zpow y n
  have hxy_zpow : ∀ m n : Int, zpow x m ⋆ zpow y n = zpow y n ⋆ zpow x m := by
    have hx_y : ∀ n : Int, x ⋆ zpow y n = zpow y n ⋆ x := by
      have hnat : ∀ k : Nat, x ⋆ gpow y k = gpow y k ⋆ x := by
        intro k; induction k with
        | zero => simp [gpow, Grp.one_mul, Grp.mul_one]
        | succ k ih => rw [gpow, ← Grp.mul_assoc, ih, Grp.mul_assoc, hxy, ← Grp.mul_assoc]
      intro n; cases n with
      | ofNat k => exact hnat k
      | negSucc k =>
        have h := congrArg (fun z => (gpow y (k + 1))⁻¹ᵍ ⋆ z ⋆ (gpow y (k + 1))⁻¹ᵍ) (hnat (k + 1))
        have hl : (gpow y (k + 1))⁻¹ᵍ ⋆ (x ⋆ gpow y (k + 1)) ⋆ (gpow y (k + 1))⁻¹ᵍ = (gpow y (k + 1))⁻¹ᵍ ⋆ x := by
          simp only [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
        have hr : (gpow y (k + 1))⁻¹ᵍ ⋆ (gpow y (k + 1) ⋆ x) ⋆ (gpow y (k + 1))⁻¹ᵍ = x ⋆ (gpow y (k + 1))⁻¹ᵍ := by
          rw [← Grp.mul_assoc (gpow y (k + 1))⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul]
        rw [hl, hr] at h; exact h.symm
    intro m n
    cases m with
    | ofNat k =>
      induction k with
      | zero => simp [zpow, gpow, Grp.one_mul, Grp.mul_one]
      | succ k ih =>
        change gpow x k ⋆ zpow y n = zpow y n ⋆ gpow x k at ih
        change (gpow x k ⋆ x) ⋆ zpow y n = zpow y n ⋆ (gpow x k ⋆ x)
        rw [Grp.mul_assoc, hx_y, ← Grp.mul_assoc, ih, Grp.mul_assoc]
    | negSucc k =>
      have hpos : gpow x (k + 1) ⋆ zpow y n = zpow y n ⋆ gpow x (k + 1) := by
        induction (k + 1) with
        | zero => simp [gpow, Grp.one_mul, Grp.mul_one]
        | succ r ih => rw [gpow, Grp.mul_assoc, hx_y, ← Grp.mul_assoc, ih, Grp.mul_assoc]
      have h := congrArg (fun z => (gpow x (k + 1))⁻¹ᵍ ⋆ z ⋆ (gpow x (k + 1))⁻¹ᵍ) hpos
      have hl : (gpow x (k + 1))⁻¹ᵍ ⋆ (gpow x (k + 1) ⋆ zpow y n) ⋆ (gpow x (k + 1))⁻¹ᵍ = zpow y n ⋆ (gpow x (k + 1))⁻¹ᵍ := by
        rw [← Grp.mul_assoc (gpow x (k + 1))⁻¹ᵍ, Grp.mul_left_inv, Grp.one_mul]
      have hr : (gpow x (k + 1))⁻¹ᵍ ⋆ (zpow y n ⋆ gpow x (k + 1)) ⋆ (gpow x (k + 1))⁻¹ᵍ = (gpow x (k + 1))⁻¹ᵍ ⋆ zpow y n := by
        simp only [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one]
      rw [hl, hr] at h; exact h.symm
  -- Action of b on zpow x m * zpow y n: b * (x^m * y^n) * b^-1 = x^(-n) * y^(m + n)
  have hconj_zpow : ∀ (u v : M.G), b ⋆ u ⋆ b⁻¹ᵍ = v → ∀ m : Int, b ⋆ zpow u m ⋆ b⁻¹ᵍ = zpow v m := by
    intro u v huv m
    have hnat : ∀ k : Nat, b ⋆ gpow u k ⋆ b⁻¹ᵍ = gpow v k := by
      intro k; induction k with
      | zero => simp [gpow, Grp.mul_one, Grp.mul_right_inv]
      | succ k ih =>
        calc b ⋆ (gpow u k ⋆ u) ⋆ b⁻¹ᵍ
            = (b ⋆ gpow u k ⋆ b⁻¹ᵍ) ⋆ (b ⋆ u ⋆ b⁻¹ᵍ) := by
              simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc b⁻¹ᵍ b, Grp.mul_left_inv, Grp.one_mul]
          _ = gpow v k ⋆ v := by rw [ih, huv]
    cases m with
    | ofNat k => exact hnat k
    | negSucc k =>
      have h := congrArg Grp.inv (hnat (k + 1))
      rw [g_mul_inv_rev, g_mul_inv_rev, g_inv_inv] at h
      simpa [zpow, Grp.mul_assoc] using h
  have hpow_yxinv : ∀ n : Int, zpow (y ⋆ x⁻¹ᵍ) n = zpow x (-n) ⋆ zpow y n := by
    have hcomm : y ⋆ x⁻¹ᵍ = x⁻¹ᵍ ⋆ y := by
      have := hxy_zpow (-1) 1; simpa [zpow_one, zpow_neg_one] using this.symm
    have hnat : ∀ k : Nat, gpow (y ⋆ x⁻¹ᵍ) k = gpow x⁻¹ᵍ k ⋆ gpow y k := by
      intro k; induction k with
      | zero => simp [gpow, Grp.one_mul]
      | succ k ih =>
        rw [gpow, ih, gpow, gpow]
        have hsw : gpow y k ⋆ (y ⋆ x⁻¹ᵍ) = x⁻¹ᵍ ⋆ (gpow y k ⋆ y) := by
          have := hxy_zpow (-1) (Int.ofNat (k + 1))
          rw [zpow_neg_one] at this
          have hk : zpow y (Int.ofNat (k + 1)) = gpow y k ⋆ y := rfl
          rw [hk] at this
          calc gpow y k ⋆ (y ⋆ x⁻¹ᵍ) = (gpow y k ⋆ y) ⋆ x⁻¹ᵍ := by rw [← Grp.mul_assoc]
            _ = x⁻¹ᵍ ⋆ (gpow y k ⋆ y) := this.symm
        rw [Grp.mul_assoc, hsw, ← Grp.mul_assoc]
    intro n; cases n with
    | ofNat k =>
      change gpow (y ⋆ x⁻¹ᵍ) k = zpow x (-Int.ofNat k) ⋆ gpow y k
      rw [hnat, zpow_neg]
      change gpow x⁻¹ᵍ k ⋆ gpow y k = (gpow x k)⁻¹ᵍ ⋆ gpow y k
      rw [gpow_inv]
    | negSucc k =>
      change (gpow (y ⋆ x⁻¹ᵍ) (k + 1))⁻¹ᵍ = zpow x (-Int.negSucc k) ⋆ (gpow y (k + 1))⁻¹ᵍ
      rw [hnat, g_mul_inv_rev, gpow_inv, g_inv_inv]
      have h1 : -Int.negSucc k = Int.ofNat (k + 1) := rfl
      rw [h1]
      exact (hxy_zpow (Int.ofNat (k + 1)) (Int.negSucc k)).symm
  have hconj_pair : ∀ m n : Int, b ⋆ (zpow x m ⋆ zpow y n) ⋆ b⁻¹ᵍ = zpow x (-n) ⋆ zpow y (m + n) := by
    intro m n
    calc b ⋆ (zpow x m ⋆ zpow y n) ⋆ b⁻¹ᵍ
        = (b ⋆ zpow x m ⋆ b⁻¹ᵍ) ⋆ (b ⋆ zpow y n ⋆ b⁻¹ᵍ) := by
          simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc b⁻¹ᵍ b, Grp.mul_left_inv, Grp.one_mul]
      _ = zpow y m ⋆ zpow (y ⋆ x⁻¹ᵍ) n := by rw [hconj_zpow x y hbx m, hconj_zpow y (y ⋆ x⁻¹ᵍ) hby n]
      _ = zpow y m ⋆ (zpow x (-n) ⋆ zpow y n) := by rw [hpow_yxinv]
      _ = zpow x (-n) ⋆ (zpow y m ⋆ zpow y n) := by rw [← Grp.mul_assoc, ← hxy_zpow (-n) m, Grp.mul_assoc]
      _ = zpow x (-n) ⋆ zpow y (m + n) := by rw [zpow_add]
  -- Rotation R6^k on Z^2
  let phi : (Int × Int) × Fin 6 → M.G := fun ((m, n), k) => zpow x m ⋆ zpow y n ⋆ gpow b k.val
  have hconj_k : ∀ (k : Nat) (m n : Int),
      gpow b k ⋆ (zpow x m ⋆ zpow y n) =
      (zpow x (R6 k (m, n)).1 ⋆ zpow y (R6 k (m, n)).2) ⋆ gpow b k := by
    intro k
    induction k with
    | zero => intro m n; simp [gpow, R6, Grp.one_mul, Grp.mul_one]
    | succ k ih =>
      intro m n
      have hstep : b ⋆ (zpow x m ⋆ zpow y n) = (zpow x (-n) ⋆ zpow y (m + n)) ⋆ b := by
        have h := congrArg (fun z => z ⋆ b) (hconj_pair m n)
        rw [Grp.mul_assoc, Grp.mul_left_inv, Grp.mul_one] at h; exact h
      have hcomm : gpow b (k + 1) = gpow b k ⋆ b := rfl
      rw [hcomm, Grp.mul_assoc, hstep, ← Grp.mul_assoc, ih (-n) (m + n), Grp.mul_assoc]
      have hR : R6 k (-n, m + n) = R6 (k + 1) (m, n) := by
        simp only [R6]
        have hm : k % 6 < 6 := Nat.mod_lt k (by omega)
        have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
        rw [h1]
        match h : k % 6 with
        | 0 => simp
        | 1 => simp; omega
        | 2 => simp; omega
        | 3 => simp; omega
        | 4 => simp; omega
        | 5 => simp; omega
        | r + 6 => omega
      rw [hR]
  have hphi_mul : ∀ u v, phi (mul36 u v) = phi u ⋆ phi v := by
    intro ⟨⟨m1, n1⟩, k1⟩ ⟨⟨m2, n2⟩, k2⟩
    simp only [phi, mul36]
    have hpow_mod : gpow b ((k1.val + k2.val) % 6) = gpow b (k1.val + k2.val) := by
      have hdiv := Nat.div_add_mod (k1.val + k2.val) 6
      symm
      calc gpow b (k1.val + k2.val) = gpow b (6 * ((k1.val + k2.val) / 6) + (k1.val + k2.val) % 6) := by rw [hdiv]
        _ = gpow b (6 * ((k1.val + k2.val) / 6)) ⋆ gpow b ((k1.val + k2.val) % 6) := gpow_add b _ _
        _ = gpow (gpow b 6) ((k1.val + k2.val) / 6) ⋆ gpow b ((k1.val + k2.val) % 6) := by rw [gpow_mul]
        _ = gpow b ((k1.val + k2.val) % 6) := by rw [M.ord2.1, gpow_one_base, Grp.one_mul]
    rw [hpow_mod, gpow_add]
    have hc := hconj_k k1.val m2 n2
    calc zpow x (m1 + (R6 k1.val (m2, n2)).1) ⋆ zpow y (n1 + (R6 k1.val (m2, n2)).2) ⋆ (gpow b k1.val ⋆ gpow b k2.val)
        = (zpow x m1 ⋆ zpow x (R6 k1.val (m2, n2)).1) ⋆ (zpow y n1 ⋆ zpow y (R6 k1.val (m2, n2)).2) ⋆ (gpow b k1.val ⋆ gpow b k2.val) := by
          rw [zpow_add, zpow_add]
      _ = (zpow x m1 ⋆ zpow y n1) ⋆ ((zpow x (R6 k1.val (m2, n2)).1 ⋆ zpow y (R6 k1.val (m2, n2)).2) ⋆ gpow b k1.val) ⋆ gpow b k2.val := by
          simp only [Grp.mul_assoc]
          apply congrArg (Grp.mul (zpow x m1))
          rw [← Grp.mul_assoc (zpow x (R6 k1.val (m2, n2)).1) (zpow y n1),
              hxy_zpow, Grp.mul_assoc]
      _ = (zpow x m1 ⋆ zpow y n1) ⋆ (gpow b k1.val ⋆ (zpow x m2 ⋆ zpow y n2)) ⋆ gpow b k2.val := by rw [← hc]
      _ = (zpow x m1 ⋆ zpow y n1 ⋆ gpow b k1.val) ⋆ (zpow x m2 ⋆ zpow y n2 ⋆ gpow b k2.val) := by simp only [Grp.mul_assoc]
  have hphi_one : phi ((0, 0), ⟨0, by omega⟩) = Grp.one := by simp [phi, zpow, gpow, Grp.one_mul]
  have hphi_inv : ∀ u, phi (inv36 u) = (phi u)⁻¹ᵍ := by
    intro u
    have h1 : phi (inv36 u) ⋆ phi u = Grp.one := by
      rw [← hphi_mul (inv36 u) u, mul36_inv_left u, hphi_one]
    have h2 := congrArg (fun z => z ⋆ (phi u)⁻¹ᵍ) h1
    rw [Grp.mul_assoc, Grp.mul_right_inv, Grp.mul_one, Grp.one_mul] at h2
    exact h2
  have hphi_b : phi ((0, 0), ⟨1, by omega⟩) = b := by simp [phi, zpow, gpow, Grp.one_mul]
  have hphi_a : phi ((1, 0), ⟨2, by omega⟩) = a := by
    simp only [phi, zpow_one, zpow_zero, gpow, Grp.one_mul, Grp.mul_one, x]
    rw [Grp.mul_assoc, Grp.mul_assoc, ← Grp.mul_assoc b⁻¹ᵍ b, Grp.mul_left_inv, Grp.one_mul, Grp.mul_left_inv, Grp.mul_one]
  have hphi_surj : Function.Surjective phi := by
    intro g
    have hg := M.gen g
    induction hg with
    | one => exact ⟨((0, 0), ⟨0, by omega⟩), hphi_one⟩
    | gen1 => exact ⟨((1, 0), ⟨2, by omega⟩), hphi_a⟩
    | gen2 => exact ⟨((0, 0), ⟨1, by omega⟩), hphi_b⟩
    | mul _ _ iha ihb =>
      rcases iha with ⟨u, hu⟩; rcases ihb with ⟨v, hv⟩
      exact ⟨mul36 u v, by rw [hphi_mul, hu, hv]⟩
    | inv _ ih =>
      rcases ih with ⟨u, hu⟩
      exact ⟨inv36 u, by rw [hphi_inv, hu]⟩
  -- Because G is infinite, phi MUST be injective!
  have hphi_ker : ∀ u, phi u = Grp.one → u = ((0, 0), ⟨0, by omega⟩) := by
    have htrans_zero : ∀ m n : Int, zpow x m ⋆ zpow y n = Grp.one → m = 0 ∧ n = 0 := by
      intro m n hmn
      apply Classical.byContradiction
      intro hne
      have hquad_pos : m * m + m * n + n * n > 0 := by
        have h4 : 4 * (m * m + m * n + n * n) = (2 * m + n) * (2 * m + n) + 3 * (n * n) := by
          have h1 : (2 * m + n) * (2 * m + n) = 4 * (m * m) + 4 * (m * n) + n * n := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have : 2 * m * (2 * m) = 4 * (m * m) := by
              rw [Int.mul_assoc 2 m (2 * m), Int.mul_comm m (2 * m), Int.mul_assoc 2 m m, ← Int.mul_assoc 2 2 (m * m)]; rfl
            have : 2 * m * n = 2 * (m * n) := Int.mul_assoc 2 m n
            have : n * (2 * m) = 2 * (m * n) := by
              rw [Int.mul_comm n (2 * m), Int.mul_assoc 2 m n]
            omega
          omega
        have hs1 : (2 * m + n) * (2 * m + n) ≥ 0 := int_sq_nonneg _
        have hs2 : n * n ≥ 0 := int_sq_nonneg _
        by_cases hn : n = 0
        · have hm : m ≠ 0 := fun h => hne ⟨h, hn⟩
          have : m * m > 0 := int_sq_pos hm
          subst hn; omega
        · have : n * n > 0 := int_sq_pos hn
          omega
      let D := (m * m + m * n + n * n).toNat
      have hD_pos : D ≥ 1 := by omega
      have hD_eq : (D : Int) = m * m + m * n + n * n := Int.toNat_of_nonneg (by omega)
      have hrot : zpow x (-n) ⋆ zpow y (m + n) = Grp.one := by
        rw [← hconj_pair m n, hmn, Grp.mul_one, Grp.mul_right_inv]
      have hzpow_mul_pair : ∀ (p q c : Int), zpow x p ⋆ zpow y q = Grp.one → zpow x (p * c) ⋆ zpow y (q * c) = Grp.one := by
        intro p q c hpq
        have hnat : ∀ k : Nat, zpow x (p * k) ⋆ zpow y (q * k) = Grp.one := by
          intro k; induction k with
          | zero => simp [zpow, gpow, Grp.one_mul]
          | succ k ih =>
            have h1 : p * ((k + 1 : Nat) : Int) = p * (k : Int) + p := by
              rw [Int.natCast_add, Int.mul_add]; change p * (k : Int) + p * 1 = p * (k : Int) + p; rw [Int.mul_one]
            have h2 : q * ((k + 1 : Nat) : Int) = q * (k : Int) + q := by
              rw [Int.natCast_add, Int.mul_add]; change q * (k : Int) + q * 1 = q * (k : Int) + q; rw [Int.mul_one]
            rw [h1, h2, zpow_add, zpow_add]
            calc (zpow x (p * k) ⋆ zpow x p) ⋆ (zpow y (q * k) ⋆ zpow y q)
                = (zpow x (p * k) ⋆ zpow y (q * k)) ⋆ (zpow x p ⋆ zpow y q) := by
                  simp only [Grp.mul_assoc]; apply congrArg (Grp.mul (zpow x (p * k)))
                  rw [← Grp.mul_assoc (zpow x p), hxy_zpow, Grp.mul_assoc]
              _ = Grp.one := by rw [ih, hpq, Grp.one_mul]
        cases c with
        | ofNat k => exact hnat k
        | negSucc k =>
          have hpos := hnat (k + 1)
          have hinv := congrArg Grp.inv hpos
          rw [g_mul_inv_rev, g_inv_one, ← zpow_neg, ← zpow_neg, ← hxy_zpow] at hinv
          have h1 : -(p * ((k + 1 : Nat) : Int)) = p * Int.negSucc k := by
            rw [Int.negSucc_eq, Int.mul_neg]; rfl
          have h2 : -(q * ((k + 1 : Nat) : Int)) = q * Int.negSucc k := by
            rw [Int.negSucc_eq, Int.mul_neg]; rfl
          rwa [h1, h2] at hinv
      have hxD : gpow x D = Grp.one := by
        -- (m, n)*(m + n) + (-n, m + n)*(-n) = (m^2 + mn + n^2, 0) = (D, 0)
        have h1 := hzpow_mul_pair m n (m + n) hmn
        have h2 := hzpow_mul_pair (-n) (m + n) (-n) hrot
        have h3 : (zpow x (m * (m + n)) ⋆ zpow y (n * (m + n))) ⋆ (zpow x ((-n) * (-n)) ⋆ zpow y ((m + n) * (-n))) = Grp.one := by
          rw [h1, h2, Grp.one_mul]
        have h4 : zpow x (m * (m + n) + (-n) * (-n)) ⋆ zpow y (n * (m + n) + (m + n) * (-n)) = Grp.one := by
          rw [zpow_add, zpow_add]
          calc (zpow x (m * (m + n)) ⋆ zpow x ((-n) * (-n))) ⋆ (zpow y (n * (m + n)) ⋆ zpow y ((m + n) * (-n)))
              = (zpow x (m * (m + n)) ⋆ zpow y (n * (m + n))) ⋆ (zpow x ((-n) * (-n)) ⋆ zpow y ((m + n) * (-n))) := by
                simp only [Grp.mul_assoc]; apply congrArg (Grp.mul (zpow x (m * (m + n))))
                rw [← Grp.mul_assoc (zpow x ((-n) * (-n))), hxy_zpow, Grp.mul_assoc]
            _ = Grp.one := h3
        have h5 : m * (m + n) + (-n) * (-n) = (D : Int) := by
          rw [Int.mul_add, Int.neg_mul_neg]; omega
        have h6 : n * (m + n) + (m + n) * (-n) = 0 := by
          rw [Int.mul_neg, Int.mul_comm (m + n) n]; omega
        rw [h5, h6, zpow_zero, Grp.mul_one] at h4
        exact h4
      have hyD : gpow y D = Grp.one := by
        -- (m, n)*n + (-n, m + n)*m = (0, n^2 + m^2 + mn) = (0, D)
        have h1 := hzpow_mul_pair m n n hmn
        have h2 := hzpow_mul_pair (-n) (m + n) m hrot
        have h3 : (zpow x (m * n) ⋆ zpow y (n * n)) ⋆ (zpow x ((-n) * m) ⋆ zpow y ((m + n) * m)) = Grp.one := by
          rw [h1, h2, Grp.one_mul]
        have h4 : zpow x (m * n + (-n) * m) ⋆ zpow y (n * n + (m + n) * m) = Grp.one := by
          rw [zpow_add, zpow_add]
          calc (zpow x (m * n) ⋆ zpow x ((-n) * m)) ⋆ (zpow y (n * n) ⋆ zpow y ((m + n) * m))
              = (zpow x (m * n) ⋆ zpow y (n * n)) ⋆ (zpow x ((-n) * m) ⋆ zpow y ((m + n) * m)) := by
                simp only [Grp.mul_assoc]; apply congrArg (Grp.mul (zpow x (m * n)))
                rw [← Grp.mul_assoc (zpow x ((-n) * m)), hxy_zpow, Grp.mul_assoc]
            _ = Grp.one := h3
        have h5 : m * n + (-n) * m = 0 := by
          rw [Int.neg_mul, Int.mul_comm n m]; omega
        have h6 : n * n + (m + n) * m = (D : Int) := by
          rw [Int.add_mul, Int.mul_comm n m]; omega
        rw [h5, h6, zpow_zero, Grp.one_mul] at h4
        exact h4
      exact not_infinite_of_bounded_semidirect (x := x) (y := y) (r := b) (K := 6) (D := D)
        (by omega) hD_pos hxD hyD (fun g => by rcases hphi_surj g with ⟨⟨⟨m', n'⟩, k'⟩, hg⟩; exact ⟨m', n', k', hg.symm⟩) M.inf
    intro ⟨⟨m, n⟩, k⟩ hu
    have hcomm_fn : ∀ (k0 : Fin 6), phi ((m, n), k0) = Grp.one →
        phi (mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), k0))
                   (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), k0)))) = Grp.one := by
      intro k0 hu0
      rw [hphi_mul _ _, hphi_mul _ _, hphi_mul _ _, hphi_inv _, hu0, g_inv_one, Grp.mul_one, Grp.mul_one]
      rw [← hphi_mul ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩)]
      have h0 : mul36 ((1, 0), ⟨0, by omega⟩) ((-1, 0), ⟨0, by omega⟩) = ((0, 0), ⟨0, by omega⟩) := by
        simp [mul36, R6]
      rw [h0, hphi_one]
    have hcalc_fn : ∀ (k0 : Fin 6),
        (mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), k0))
               (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), k0)))).2 = ⟨0, by omega⟩ := by
      intro ⟨kv, hk⟩
      match kv, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact Fin.ext (by simp only [mul36, inv36]; try decide)
    rcases k with ⟨kv, hk⟩
    match kv, hk with
    | 0, _ =>
      have hmn : zpow x m ⋆ zpow y n = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hu
      rcases htrans_zero m n hmn with ⟨hm, hn⟩
      subst hm; subst hn; rfl
    | 1, _ =>
      exfalso
      have hc := hcomm_fn ⟨1, by omega⟩ hu
      have hcalc : mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨1, by omega⟩))
                         (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), ⟨1, by omega⟩))) = ((1, -1), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp only [mul36, inv36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
        · exact hcalc_fn ⟨1, by omega⟩
      rw [hcalc] at hc
      have hmn : zpow x 1 ⋆ zpow y (-1) = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hc
      have ⟨h1, _⟩ := htrans_zero 1 (-1) hmn; omega
    | 2, _ =>
      exfalso
      have hc := hcomm_fn ⟨2, by omega⟩ hu
      have hcalc : mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨2, by omega⟩))
                         (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), ⟨2, by omega⟩))) = ((2, -1), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp only [mul36, inv36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
        · exact hcalc_fn ⟨2, by omega⟩
      rw [hcalc] at hc
      have hmn : zpow x 2 ⋆ zpow y (-1) = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hc
      have ⟨h1, _⟩ := htrans_zero 2 (-1) hmn; omega
    | 3, _ =>
      exfalso
      have hc := hcomm_fn ⟨3, by omega⟩ hu
      have hcalc : mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨3, by omega⟩))
                         (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), ⟨3, by omega⟩))) = ((2, 0), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp only [mul36, inv36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
        · exact hcalc_fn ⟨3, by omega⟩
      rw [hcalc] at hc
      have hmn : zpow x 2 ⋆ zpow y 0 = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hc
      have ⟨h1, _⟩ := htrans_zero 2 0 hmn; omega
    | 4, _ =>
      exfalso
      have hc := hcomm_fn ⟨4, by omega⟩ hu
      have hcalc : mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨4, by omega⟩))
                         (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), ⟨4, by omega⟩))) = ((1, 1), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp only [mul36, inv36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
        · exact hcalc_fn ⟨4, by omega⟩
      rw [hcalc] at hc
      have hmn : zpow x 1 ⋆ zpow y 1 = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hc
      have ⟨h1, _⟩ := htrans_zero 1 1 hmn; omega
    | 5, _ =>
      exfalso
      have hc := hcomm_fn ⟨5, by omega⟩ hu
      have hcalc : mul36 (mul36 ((1, 0), ⟨0, by omega⟩) ((m, n), ⟨5, by omega⟩))
                         (mul36 ((-1, 0), ⟨0, by omega⟩) (inv36 ((m, n), ⟨5, by omega⟩))) = ((0, 1), ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Prod.ext <;> (simp only [mul36, inv36, R6, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd]; try omega)
        · exact hcalc_fn ⟨5, by omega⟩
      rw [hcalc] at hc
      have hmn : zpow x 0 ⋆ zpow y 1 = Grp.one := by simpa [phi, gpow, Grp.mul_one] using hc
      have ⟨_, h2⟩ := htrans_zero 0 1 hmn; omega
  have hphi_inj : Function.Injective phi := by
    intro u v huv
    have h1 : phi (mul36 (inv36 v) u) = Grp.one := by
      rw [hphi_mul, hphi_inv, huv, Grp.mul_left_inv]
    have h2 := hphi_ker (mul36 (inv36 v) u) h1
    rcases u with ⟨⟨m1, n1⟩, ⟨k1, hk1⟩⟩
    rcases v with ⟨⟨m2, n2⟩, ⟨k2, hk2⟩⟩
    simp only [mul36, inv36, R6] at h2
    match k1, hk1, k2, hk2 with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ =>
      simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, Prod.mk.injEq] at h2
      have hm : m1 = m2 := by omega
      have hn : n1 = n2 := by omega
      subst hm; subst hn; rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ =>
      simp only [Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, Prod.mk.injEq, Fin.mk.injEq] at h2; omega
  let phiInv : M.G → (Int × Int) × Fin 6 := fun g => Classical.choose (hphi_surj g)
  have hphi_phiInv : ∀ g, phi (phiInv g) = g := fun g => Classical.choose_spec (hphi_surj g)
  have hphiInv_phi : ∀ u, phiInv (phi u) = u := fun u => hphi_inj (hphi_phiInv (phi u))
  apply M.chiral
  rw [hasReflectionAut_iff_inv M.G M.halfTurn]
  refine ⟨{
    toFun := fun g => phi (eta36 (phiInv g))
    invFun := fun g => phi (eta36 (phiInv g))
    left_inv := fun g => by rw [hphiInv_phi, eta36_invol, hphi_phiInv]
    right_inv := fun g => by rw [hphiInv_phi, eta36_invol, hphi_phiInv]
    map_mul := fun g1 g2 => by
      have hm : phiInv (g1 ⋆ g2) = mul36 (phiInv g1) (phiInv g2) := by
        apply hphi_inj
        rw [hphi_phiInv, hphi_mul, hphi_phiInv, hphi_phiInv]
      rw [hm, eta36_hom, hphi_mul]
  }, ?_, ?_⟩
  · change phi (eta36 (phiInv a)) = a⁻¹ᵍ
    have h1 : phiInv a = ((1, 0), ⟨2, by omega⟩) := by rw [← hphi_a]; exact hphiInv_phi ((1, 0), ⟨2, by omega⟩)
    rw [h1]
    have h2 : eta36 ((1, 0), ⟨2, by omega⟩) = inv36 ((1, 0), ⟨2, by omega⟩) := by decide
    rw [h2, hphi_inv, hphi_a]
  · change phi (eta36 (phiInv b)) = b⁻¹ᵍ
    have h1 : phiInv b = ((0, 0), ⟨1, by omega⟩) := by rw [← hphi_b]; exact hphiInv_phi ((0, 0), ⟨1, by omega⟩)
    rw [h1]
    have h2 : eta36 ((0, 0), ⟨1, by omega⟩) = inv36 ((0, 0), ⟨1, by omega⟩) := by decide
    rw [h2, hphi_inv, hphi_b]

/-- Complete non-existence theorem: no infinite chiral map exists for any non-hyperbolic {p, q}. -/
theorem no_infinite_chiral_map_non_hyperbolic (p q : SchlafliVal)
    (h : ¬ isHyperbolic p q) : ¬ Nonempty (InfiniteChiralMap p q) := by
  cases p with
  | infty => exact False.elim (h trivial)
  | fin pn hpn =>
    cases q with
    | infty => exact False.elim (h trivial)
    | fin qn hqn =>
      have hle : pn * qn ≤ 2 * pn + 2 * qn := Nat.le_of_not_lt h
      have hcases : (pn = 3 ∧ qn = 3) ∨ (pn = 3 ∧ qn = 4) ∨ (pn = 4 ∧ qn = 3) ∨
                    (pn = 3 ∧ qn = 5) ∨ (pn = 5 ∧ qn = 3) ∨ (pn = 4 ∧ qn = 4) ∨
                    (pn = 3 ∧ qn = 6) ∨ (pn = 6 ∧ qn = 3) := by
        have h1 : (pn - 2) * (qn - 2) ≤ 4 := by
          have hpa : pn = (pn - 2) + 2 := (Nat.sub_add_cancel (by omega)).symm
          have hqa : qn = (qn - 2) + 2 := (Nat.sub_add_cancel (by omega)).symm
          have hexp : pn * qn + 4 = (pn - 2) * (qn - 2) + 2 * pn + 2 * qn := by
            calc pn * qn + 4
                = ((pn - 2) + 2) * ((qn - 2) + 2) + 4 := by rw [← hpa, ← hqa]
              _ = (pn - 2) * (qn - 2) + 2 * (pn - 2) + 2 * (qn - 2) + 8 := by
                  simp only [Nat.add_mul, Nat.mul_add]; omega
              _ = (pn - 2) * (qn - 2) + 2 * pn + 2 * qn := by omega
          omega
        by_cases hp3 : pn = 3
        · subst hp3; simp at h1; omega
        · by_cases hp4 : pn = 4
          · subst hp4; simp at h1; omega
          · by_cases hp5 : pn = 5
            · subst hp5; simp at h1; omega
            · by_cases hp6 : pn = 6
              · subst hp6; simp at h1; omega
              · have hp7 : pn - 2 ≥ 5 := by omega
                have hq1 : qn - 2 ≥ 1 := by omega
                have := Nat.mul_le_mul hp7 hq1
                omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no_map_3_3
      · exact no_map_3_4
      · exact fun ⟨M⟩ => no_map_3_4 ⟨dualMap M⟩
      · exact no_map_3_5
      · exact fun ⟨M⟩ => no_map_3_5 ⟨dualMap M⟩
      · exact no_map_4_4
      · exact no_map_3_6
      · exact fun ⟨M⟩ => no_map_3_6 ⟨dualMap M⟩

end NonExistence

/-! ## Section 3: Voltage-Graph Permutation Groups `ZPerm k`, Generated Subgroups, and Core Criteria -/

section ZPermFramework

/-- Elements of the wreath-like semidirect product `Z^k ⋊ S_k` acting on `Z × Fin k`
    via `g · (z, i) = (z + g.v i, g.f i)`. -/
structure ZPerm (k : Nat) where
  f : Fin k → Fin k
  fInv : Fin k → Fin k
  left_inv : ∀ i, fInv (f i) = i
  right_inv : ∀ i, f (fInv i) = i
  v : Fin k → Int

theorem ZPerm.ext {k : Nat} {g h : ZPerm k} (hf : ∀ i, g.f i = h.f i) (hv : ∀ i, g.v i = h.v i) :
    g = h := by
  have hf_eq : g.f = h.f := funext hf
  have hv_eq : g.v = h.v := funext hv
  have hfinv_eq : g.fInv = h.fInv := by
    funext i
    have h1 := g.left_inv (h.fInv i)
    rw [hf_eq, h.right_inv] at h1
    exact h1
  cases g; cases h; simp only at hf_eq hv_eq hfinv_eq
  subst hf_eq; subst hv_eq; subst hfinv_eq; rfl

def ZPerm.one (k : Nat) : ZPerm k where
  f := id
  fInv := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  v := fun _ => 0

def ZPerm.mul {k : Nat} (g h : ZPerm k) : ZPerm k where
  f := fun i => g.f (h.f i)
  fInv := fun i => h.fInv (g.fInv i)
  left_inv := fun i => by rw [g.left_inv, h.left_inv]
  right_inv := fun i => by rw [h.right_inv, g.right_inv]
  v := fun i => h.v i + g.v (h.f i)

def ZPerm.inv {k : Nat} (g : ZPerm k) : ZPerm k where
  f := g.fInv
  fInv := g.f
  left_inv := g.right_inv
  right_inv := g.left_inv
  v := fun i => -g.v (g.fInv i)

instance instGrpZPerm (k : Nat) : Grp (ZPerm k) where
  mul := ZPerm.mul
  one := ZPerm.one k
  inv := ZPerm.inv
  mul_assoc := fun a b c => by
    apply ZPerm.ext
    · intro i; rfl
    · intro i; change c.v i + (b.v (c.f i) + a.v (b.f (c.f i))) = (c.v i + b.v (c.f i)) + a.v (b.f (c.f i))
      omega
  one_mul := fun a => by
    apply ZPerm.ext
    · intro i; rfl
    · intro i; change a.v i + 0 = a.v i; omega
  mul_one := fun a => by
    apply ZPerm.ext
    · intro i; rfl
    · intro i; change 0 + a.v i = a.v i; omega
  mul_left_inv := fun a => by
    apply ZPerm.ext
    · intro i; exact a.left_inv i
    · intro i; change a.v i + (-a.v (a.fInv (a.f i))) = 0
      rw [a.left_inv]; omega
  mul_right_inv := fun a => by
    apply ZPerm.ext
    · intro i; exact a.right_inv i
    · intro i; change -a.v (a.fInv i) + a.v (a.fInv i) = 0
      omega

theorem zperm_one_f {k : Nat} (i : Fin k) : (Grp.one : ZPerm k).f i = i := rfl
theorem zperm_one_v {k : Nat} (i : Fin k) : (Grp.one : ZPerm k).v i = 0 := rfl
theorem zperm_mul_f {k : Nat} (g h : ZPerm k) (i : Fin k) : (g ⋆ h).f i = g.f (h.f i) := rfl
theorem zperm_mul_v {k : Nat} (g h : ZPerm k) (i : Fin k) : (g ⋆ h).v i = h.v i + g.v (h.f i) := rfl
theorem zperm_inv_f {k : Nat} (g : ZPerm k) (i : Fin k) : (g⁻¹ᵍ).f i = g.fInv i := rfl
theorem zperm_inv_v {k : Nat} (g : ZPerm k) (i : Fin k) : (g⁻¹ᵍ).v i = -g.v (g.fInv i) := rfl

/-- If `g.f i0 = i0` and `g.v i0 = d`, then `(g^n).f i0 = i0` and `(g^n).v i0 = n * d`. -/
theorem zperm_gpow_fix {k : Nat} (g : ZPerm k) (i0 : Fin k) (d : Int)
    (hf : g.f i0 = i0) (hv : g.v i0 = d) :
    ∀ n : Nat, (gpow g n).f i0 = i0 ∧ (gpow g n).v i0 = (n : Int) * d := by
  intro n
  induction n with
  | zero => exact ⟨rfl, by simp [gpow, zperm_one_v]⟩
  | succ n ih =>
    constructor
    · change (gpow g n).f (g.f i0) = i0
      rw [hf, ih.1]
    · change g.v i0 + (gpow g n).v (g.f i0) = ((n + 1 : Nat) : Int) * d
      rw [hf, hv, ih.2, Int.natCast_add, Int.add_mul]
      change d + (n : Int) * d = (n : Int) * d + 1 * d
      rw [Int.one_mul]; omega

/-- If `(g^L).f i0 = i0` and `(g^L).v i0 = d ≠ 0` (`L ≥ 1`), then `g` has infinite order. -/
theorem zperm_hasOrder_infty {k : Nat} (g : ZPerm k) (L : Nat) (i0 : Fin k) (d : Int)
    (hd : d ≠ 0) (hf : (gpow g L).f i0 = i0) (hv : (gpow g L).v i0 = d) :
    HasOrder g .infty := by
  intro n hn heq
  have h1 : gpow (gpow g L) n = Grp.one := by
    rw [← gpow_mul, Nat.mul_comm, gpow_mul, heq, gpow_one_base]
  have h2 := (zperm_gpow_fix (gpow g L) i0 d hf hv n).2
  rw [h1, zperm_one_v] at h2
  have hmul : (n : Int) * d = 0 := h2.symm
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact hd h0

/-- Elements with trivial permutation part commute in `ZPerm k`. -/
theorem zperm_comm_of_id_perm {k : Nat} (x y : ZPerm k)
    (hx : ∀ i, x.f i = i) (hy : ∀ i, y.f i = i) : x ⋆ y = y ⋆ x := by
  apply ZPerm.ext
  · intro i; simp only [zperm_mul_f, hx, hy]
  · intro i; simp only [zperm_mul_v, hx, hy]; omega

/-- Subgroup generated by `s1, s2` inside any ambient group `G`. -/
abbrev GenSubgroup {G : Type} [Grp G] (s1 s2 : G) : Type :=
  { g : G // InSubgroup2 s1 s2 g }

instance instGrpGenSubgroup {G : Type} [Grp G] (s1 s2 : G) : Grp (GenSubgroup s1 s2) where
  mul := fun a b => ⟨a.1 ⋆ b.1, InSubgroup2.mul a.2 b.2⟩
  one := ⟨Grp.one, InSubgroup2.one⟩
  inv := fun a => ⟨a.1⁻¹ᵍ, InSubgroup2.inv a.2⟩
  mul_assoc := fun a b c => Subtype.ext (Grp.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (Grp.one_mul a.1)
  mul_one := fun a => Subtype.ext (Grp.mul_one a.1)
  mul_left_inv := fun a => Subtype.ext (Grp.mul_left_inv a.1)
  mul_right_inv := fun a => Subtype.ext (Grp.mul_right_inv a.1)

theorem genSubgroup_val_gpow {G : Type} [Grp G] {s1 s2 : G} (x : GenSubgroup s1 s2) (n : Nat) :
    (gpow x n).val = gpow x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⋆ x.val) ih

theorem genSubgroup_val_zpow {G : Type} [Grp G] {s1 s2 : G} (x : GenSubgroup s1 s2) (n : Int) :
    (zpow x n).val = zpow x.val n := by
  cases n with
  | ofNat k => exact genSubgroup_val_gpow x k
  | negSucc k => exact congrArg Grp.inv (genSubgroup_val_gpow x (k + 1))

theorem genSubgroup_isGeneratedBy {G : Type} [Grp G] (s1 s2 : G) :
    IsGeneratedBy (GenSubgroup s1 s2) ⟨s1, InSubgroup2.gen1⟩ ⟨s2, InSubgroup2.gen2⟩ := by
  intro ⟨g, hg⟩
  induction hg with
  | one => exact InSubgroup2.one
  | gen1 => exact InSubgroup2.gen1
  | gen2 => exact InSubgroup2.gen2
  | mul _ _ iha ihb => exact InSubgroup2.mul iha ihb
  | inv _ ih => exact InSubgroup2.inv ih

theorem genSubgroup_hasOrder {G : Type} [Grp G] {s1 s2 : G} (x : GenSubgroup s1 s2)
    (o : SchlafliVal) (h : HasOrder x.val o) : HasOrder x o := by
  cases o with
  | fin n hn =>
    refine ⟨Subtype.ext (by rw [genSubgroup_val_gpow]; exact h.1), ?_⟩
    intro m hm1 hm2 heq
    apply h.2 m hm1 hm2
    rw [← genSubgroup_val_gpow]; exact congrArg Subtype.val heq
  | infty =>
    intro n hn heq
    apply h n hn
    rw [← genSubgroup_val_gpow]; exact congrArg Subtype.val heq

theorem genSubgroup_intersection {G : Type} [Grp G] {s1 s2 : G}
    (h : SatisfiesIntersection s1 s2) :
    SatisfiesIntersection (⟨s1, InSubgroup2.gen1⟩ : GenSubgroup s1 s2) ⟨s2, InSubgroup2.gen2⟩ := by
  intro a b hab
  apply Subtype.ext
  rw [genSubgroup_val_zpow]
  apply h a b
  have := congrArg Subtype.val hab
  simpa only [genSubgroup_val_zpow] using this

/-- If an element `u` of `GenSubgroup s1 s2` in `ZPerm k` has `(u^L).f i0 = i0` and `(u^L).v i0 = d ≠ 0`,
    then `GenSubgroup s1 s2` is infinite. -/
theorem genSubgroup_isInfinite_of_shift {k : Nat} {s1 s2 : ZPerm k}
    (u : GenSubgroup s1 s2) (L : Nat) (i0 : Fin k) (d : Int)
    (hd : d ≠ 0) (hf : (gpow u.val L).f i0 = i0) (hv : (gpow u.val L).v i0 = d) :
    IsInfinite (GenSubgroup s1 s2) := by
  apply isInfinite_of_nat_inj (fun n => gpow u (n * L))
  intro n1 n2 heq
  have hv_eq : (gpow u.val (n1 * L)).v i0 = (gpow u.val (n2 * L)).v i0 := by
    have h1 := congrArg (fun x => x.val.v i0) heq
    simpa only [genSubgroup_val_gpow] using h1
  have h1 := (zperm_gpow_fix (gpow u.val L) i0 d hf hv n1).2
  have h2 := (zperm_gpow_fix (gpow u.val L) i0 d hf hv n2).2
  rw [← gpow_mul, Nat.mul_comm L n1] at h1
  rw [← gpow_mul, Nat.mul_comm L n2] at h2
  rw [h1, h2] at hv_eq
  have hsub : ((n1 : Int) - (n2 : Int)) * d = 0 := by
    rw [Int.sub_mul]; omega
  rcases Int.mul_eq_zero.mp hsub with h0 | h0
  · omega
  · exact absurd h0 hd

/-- Symbolic word steps over `{a, a⁻¹, b, b⁻¹}`. -/
inductive WordStep where
  | a | ia | b | ib
  deriving DecidableEq

def flipStep : WordStep → WordStep
  | .a => .ia
  | .ia => .a
  | .b => .ib
  | .ib => .b

def flipSteps (w : List WordStep) : List WordStep := w.map flipStep

def evalStep {G : Type} [Grp G] (a b : G) : WordStep → G
  | .a => a
  | .ia => a⁻¹ᵍ
  | .b => b
  | .ib => b⁻¹ᵍ

/-- Left-multiplying step evaluation matching `build_all_data.py`:
    `evalSteps a b (s :: rest)` applies `s` first, then `rest` on the left. -/
def evalStepsAux {G : Type} [Grp G] (a b : G) (acc : G) : List WordStep → G
  | [] => acc
  | s :: rest => evalStepsAux a b (evalStep a b s ⋆ acc) rest

def evalSteps {G : Type} [Grp G] (a b : G) (w : List WordStep) : G :=
  evalStepsAux a b Grp.one w

theorem evalStepsAux_inSubgroup {G : Type} [Grp G] {a b : G} (w : List WordStep)
    (acc : G) (hacc : InSubgroup2 a b acc) : InSubgroup2 a b (evalStepsAux a b acc w) := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
    apply ih
    apply InSubgroup2.mul _ hacc
    cases s with
    | a => exact InSubgroup2.gen1
    | ia => exact InSubgroup2.inv InSubgroup2.gen1
    | b => exact InSubgroup2.gen2
    | ib => exact InSubgroup2.inv InSubgroup2.gen2

theorem evalSteps_inSubgroup {G : Type} [Grp G] (a b : G) (w : List WordStep) :
    InSubgroup2 a b (evalSteps a b w) :=
  evalStepsAux_inSubgroup w Grp.one InSubgroup2.one

theorem evalStepsAux_val {G : Type} [Grp G] {s1 s2 : G} (w : List WordStep)
    (acc : GenSubgroup s1 s2) :
    (evalStepsAux (⟨s1, InSubgroup2.gen1⟩ : GenSubgroup s1 s2) ⟨s2, InSubgroup2.gen2⟩ acc w).val =
    evalStepsAux s1 s2 acc.val w := by
  induction w generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    simp only [evalStepsAux]
    rw [ih]
    cases s <;> rfl

theorem evalSteps_val {G : Type} [Grp G] {s1 s2 : G} (w : List WordStep) :
    (evalSteps (⟨s1, InSubgroup2.gen1⟩ : GenSubgroup s1 s2) ⟨s2, InSubgroup2.gen2⟩ w).val =
    evalSteps s1 s2 w :=
  evalStepsAux_val w ⟨Grp.one, InSubgroup2.one⟩

theorem evalStepsAux_hom {G : Type} [Grp G] {a b : G} (φ : G ≃* G)
    (ha : φ.toFun a = a⁻¹ᵍ) (hb : φ.toFun b = b⁻¹ᵍ) (w : List WordStep) (acc : G) :
    φ.toFun (evalStepsAux a b acc w) = evalStepsAux a b (φ.toFun acc) (flipSteps w) := by
  induction w generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    simp only [evalStepsAux, flipSteps, List.map]
    rw [ih, φ.map_mul]
    have hs : φ.toFun (evalStep a b s) = evalStep a b (flipStep s) := by
      cases s with
      | a => exact ha
      | ia => rw [evalStep, φ.map_inv, ha, g_inv_inv]; rfl
      | b => exact hb
      | ib => rw [evalStep, φ.map_inv, hb, g_inv_inv]; rfl
    rw [hs]; rfl

theorem evalSteps_hom {G : Type} [Grp G] {a b : G} (φ : G ≃* G)
    (ha : φ.toFun a = a⁻¹ᵍ) (hb : φ.toFun b = b⁻¹ᵍ) (w : List WordStep) :
    φ.toFun (evalSteps a b w) = evalSteps a b (flipSteps w) := by
  simp only [evalSteps]
  rw [evalStepsAux_hom φ ha hb w Grp.one, φ.map_one]

/-- Criterion 1 (Finite-vs-Infinite Order):
    If `W = evalSteps s1 s2 w` has `W^m = 1` (`m ≥ 1`), while `Wr = evalSteps s1 s2 (flipSteps w)`
    has `(Wr^L).f i0 = i0` and `(Wr^L).v i0 = d ≠ 0`, then `GenSubgroup s1 s2` is chiral and infinite! -/
theorem chiral_of_finite_vs_infinite {k : Nat} {s1 s2 : ZPerm k}
    (ht : (s1 ⋆ s2) ⋆ (s1 ⋆ s2) = Grp.one)
    (w : List WordStep) (m L : Nat) (i0 : Fin k) (d : Int)
    (hm : m ≥ 1) (hd : d ≠ 0)
    (hWm : gpow (evalSteps s1 s2 w) m = Grp.one)
    (hWrf : (gpow (evalSteps s1 s2 (flipSteps w)) L).f i0 = i0)
    (hWrv : (gpow (evalSteps s1 s2 (flipSteps w)) L).v i0 = d) :
    ¬ HasReflectionAut (GenSubgroup s1 s2) ⟨s1, InSubgroup2.gen1⟩ ⟨s2, InSubgroup2.gen2⟩ := by
  have ht_sub : ((⟨s1, InSubgroup2.gen1⟩ : GenSubgroup s1 s2) ⋆ ⟨s2, InSubgroup2.gen2⟩) ⋆
                (⟨s1, InSubgroup2.gen1⟩ ⋆ ⟨s2, InSubgroup2.gen2⟩) = Grp.one := Subtype.ext ht
  rw [hasReflectionAut_iff_inv _ ht_sub]
  rintro ⟨φ, hφ1, hφ2⟩
  let g1 : GenSubgroup s1 s2 := ⟨s1, InSubgroup2.gen1⟩
  let g2 : GenSubgroup s1 s2 := ⟨s2, InSubgroup2.gen2⟩
  have h1 : gpow (evalSteps g1 g2 w) m = Grp.one := by
    apply Subtype.ext
    rw [genSubgroup_val_gpow, evalSteps_val]; exact hWm
  have h2 : gpow (evalSteps g1 g2 (flipSteps w)) m = Grp.one := by
    have h := congrArg φ.toFun h1
    rw [φ.map_gpow, evalSteps_hom φ hφ1 hφ2 w, φ.map_one] at h
    exact h
  have h3 : gpow (evalSteps s1 s2 (flipSteps w)) m = Grp.one := by
    have h := congrArg Subtype.val h2
    dsimp only [g1, g2] at h
    rwa [genSubgroup_val_gpow, evalSteps_val] at h
  exact zperm_hasOrder_infty (evalSteps s1 s2 (flipSteps w)) L i0 d hd hWrf hWrv m hm h3

/-- Criterion 2 (Universal Infinite Chiral Lift Lemma):
    If `W^m` has trivial permutation part (`(W^m).f = id`), while the commutator
    `[Wr^m, s1 * Wr^m * s1⁻¹]` has nontrivial permutation part at `i0`, then `GenSubgroup s1 s2` is chiral! -/
theorem chiral_of_lift_commutator {k : Nat} {s1 s2 : ZPerm k}
    (ht : (s1 ⋆ s2) ⋆ (s1 ⋆ s2) = Grp.one)
    (w : List WordStep) (m : Nat) (i0 : Fin k)
    (hWf : ∀ i, (gpow (evalSteps s1 s2 w) m).f i = i)
    (hComm : let Wrm := gpow (evalSteps s1 s2 (flipSteps w)) m
             let C := s1 ⋆ Wrm ⋆ s1⁻¹ᵍ
             (Wrm ⋆ C ⋆ Wrm⁻¹ᵍ ⋆ C⁻¹ᵍ).f i0 ≠ i0) :
    ¬ HasReflectionAut (GenSubgroup s1 s2) ⟨s1, InSubgroup2.gen1⟩ ⟨s2, InSubgroup2.gen2⟩ := by
  have ht_sub : ((⟨s1, InSubgroup2.gen1⟩ : GenSubgroup s1 s2) ⋆ ⟨s2, InSubgroup2.gen2⟩) ⋆
                (⟨s1, InSubgroup2.gen1⟩ ⋆ ⟨s2, InSubgroup2.gen2⟩) = Grp.one := Subtype.ext ht
  rw [hasReflectionAut_iff_inv _ ht_sub]
  rintro ⟨φ, hφ1, hφ2⟩
  let g1 : GenSubgroup s1 s2 := ⟨s1, InSubgroup2.gen1⟩
  let g2 : GenSubgroup s1 s2 := ⟨s2, InSubgroup2.gen2⟩
  let Wm_val := gpow (evalSteps s1 s2 w) m
  let Conj_val := s1⁻¹ᵍ ⋆ Wm_val ⋆ s1
  have hConj_f : ∀ i, Conj_val.f i = i := by
    intro i
    change s1.fInv (Wm_val.f (s1.f i)) = i
    rw [hWf, s1.left_inv]
  have hcomm_val : Wm_val ⋆ Conj_val ⋆ Wm_val⁻¹ᵍ ⋆ Conj_val⁻¹ᵍ = Grp.one := by
    rw [zperm_comm_of_id_perm Wm_val Conj_val hWf hConj_f]
    calc Conj_val ⋆ Wm_val ⋆ Wm_val⁻¹ᵍ ⋆ Conj_val⁻¹ᵍ
        = Conj_val ⋆ (Wm_val ⋆ Wm_val⁻¹ᵍ) ⋆ Conj_val⁻¹ᵍ := by simp only [Grp.mul_assoc]
      _ = Conj_val ⋆ Conj_val⁻¹ᵍ := by rw [Grp.mul_right_inv, Grp.mul_one]
      _ = Grp.one := Grp.mul_right_inv _
  let Wm_sub := gpow (evalSteps g1 g2 w) m
  let Conj_sub := g1⁻¹ᵍ ⋆ Wm_sub ⋆ g1
  have hcomm_sub : Wm_sub ⋆ Conj_sub ⋆ Wm_sub⁻¹ᵍ ⋆ Conj_sub⁻¹ᵍ = Grp.one := by
    apply Subtype.ext
    have hWm_val : Wm_sub.val = Wm_val := by
      simp only [Wm_sub, Wm_val, g1, g2, genSubgroup_val_gpow, evalSteps_val]
    have hConj_val : Conj_sub.val = Conj_val := by
      change (s1⁻¹ᵍ ⋆ Wm_sub.val ⋆ s1) = Conj_val
      rw [hWm_val]
    change Wm_sub.val ⋆ Conj_sub.val ⋆ Wm_sub.val⁻¹ᵍ ⋆ Conj_sub.val⁻¹ᵍ = Grp.one
    rw [hWm_val, hConj_val]
    exact hcomm_val
  have hφ_Wm : φ.toFun Wm_sub = gpow (evalSteps g1 g2 (flipSteps w)) m := by
    simp only [Wm_sub]
    rw [φ.map_gpow, evalSteps_hom φ hφ1 hφ2 w]
  have hφ_Conj : φ.toFun Conj_sub = g1 ⋆ gpow (evalSteps g1 g2 (flipSteps w)) m ⋆ g1⁻¹ᵍ := by
    simp only [Conj_sub]
    rw [φ.map_mul, φ.map_mul, φ.map_inv, hφ1, g_inv_inv, hφ_Wm]
  have hφ_eq := congrArg φ.toFun hcomm_sub
  rw [φ.map_mul, φ.map_mul, φ.map_mul, φ.map_inv, φ.map_inv, hφ_Wm, hφ_Conj, φ.map_one] at hφ_eq
  have hval := congrArg (fun x => x.val.f i0) hφ_eq
  have hWrm_val : (gpow (evalSteps g1 g2 (flipSteps w)) m).val = gpow (evalSteps s1 s2 (flipSteps w)) m := by
    simp only [g1, g2, genSubgroup_val_gpow, evalSteps_val]
  change ((gpow (evalSteps g1 g2 (flipSteps w)) m).val ⋆
          (s1 ⋆ (gpow (evalSteps g1 g2 (flipSteps w)) m).val ⋆ s1⁻¹ᵍ) ⋆
          ((gpow (evalSteps g1 g2 (flipSteps w)) m).val)⁻¹ᵍ ⋆
          (s1 ⋆ (gpow (evalSteps g1 g2 (flipSteps w)) m).val ⋆ s1⁻¹ᵍ)⁻¹ᵍ).f i0 = i0 at hval
  rw [hWrm_val] at hval
  exact hComm hval

theorem zpow_one_base {G : Type} [Grp G] (k : Int) : zpow (Grp.one : G) k = Grp.one := by
  cases k with
  | ofNat n => exact gpow_one_base n
  | negSucc n => change (gpow (Grp.one : G) (n + 1))⁻¹ᵍ = Grp.one; rw [gpow_one_base, g_inv_one]

theorem zpow_mul {G : Type} [Grp G] (a : G) (m n : Int) : zpow a (m * n) = zpow (zpow a m) n := by
  have hnat : ∀ (k : Nat), zpow a (m * (k : Int)) = gpow (zpow a m) k := by
    intro k
    induction k with
    | zero => simp [zpow, gpow]
    | succ k ih =>
      rw [Int.natCast_add, Int.mul_add]
      change zpow a (m * (k : Int) + m * 1) = gpow (zpow a m) k ⋆ zpow a m
      rw [Int.mul_one, zpow_add, ih]
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    have h1 : m * Int.negSucc k = -(m * ((k + 1 : Nat) : Int)) := by
      rw [Int.negSucc_eq, Int.mul_neg]; rfl
    rw [h1, zpow_neg, hnat (k + 1)]; rfl

/-- Criterion 3 (Finite-vs-Infinite Intersection):
    If `s1^p = 1` (`p ≥ 1`) and `HasOrder s2 .infty`, then `⟨s1⟩ ∩ ⟨s2⟩ = {1}`. -/
theorem fin_inf_intersection {G : Type} [Grp G] {s1 s2 : G} {p : Nat}
    (hp : p ≥ 1) (hs1 : gpow s1 p = Grp.one) (hs2 : HasOrder s2 .infty) :
    SatisfiesIntersection s1 s2 := by
  intro a b hab
  have hpow : zpow s1 (a * (p : Int)) = zpow s2 (b * (p : Int)) := by
    rw [zpow_mul, zpow_mul, hab]
  have hs1_ap : zpow s1 (a * (p : Int)) = Grp.one := by
    rw [Int.mul_comm, zpow_mul]
    have h1 : zpow s1 (p : Int) = Grp.one := hs1
    rw [h1, zpow_one_base]
  rw [hs1_ap] at hpow
  have hb0 : b = 0 := by
    cases b with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
        exfalso
        have hnp : (m + 1) * p ≥ 1 := Nat.mul_pos (Nat.succ_pos m) (by omega)
        have h2 : gpow s2 ((m + 1) * p) = Grp.one := by
          change zpow s2 (Int.ofNat ((m + 1) * p)) = Grp.one
          exact hpow.symm
        exact hs2 ((m + 1) * p) hnp h2
    | negSucc m =>
      exfalso
      have hnp : (m + 1) * p ≥ 1 := Nat.mul_pos (Nat.succ_pos m) (by omega)
      have hneg : Int.negSucc m * (p : Int) = -Int.ofNat ((m + 1) * p) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [hneg, zpow_neg] at hpow
      have hinv := congrArg Grp.inv hpow
      rw [g_inv_inv, g_inv_one] at hinv
      exact hs2 ((m + 1) * p) hnp hinv.symm
  subst hb0
  rw [hab, zpow_zero]

/-- Criterion 4 (Fixed-Point Intersection for `(∞, ∞)`):
    If `s2.f i0 = i0`, `s2.v i0 = 0`, and `s1` has a cycle of length `L ≥ 1` through `i0`
    (`(s1^L).f i0 = i0`, `(s1^L).v i0 = d ≠ 0`, and `(s1^r).f i0 ≠ i0` for `1 ≤ r < L`),
    then `⟨s1⟩ ∩ ⟨s2⟩ = {1}`. -/
theorem fixed_point_intersection {k : Nat} {s1 s2 : ZPerm k} (i0 : Fin k) (L : Nat) (d : Int)
    (hd : d ≠ 0)
    (h2f : s2.f i0 = i0) (h2v : s2.v i0 = 0)
    (h1f : (gpow s1 L).f i0 = i0) (h1v : (gpow s1 L).v i0 = d) :
    SatisfiesIntersection s1 s2 := by
  intro a b hab
  have h2z : ∀ z : Int, (zpow s2 z).f i0 = i0 ∧ (zpow s2 z).v i0 = 0 := by
    intro z
    cases z with
    | ofNat n =>
      have h := zperm_gpow_fix s2 i0 0 h2f h2v n
      exact ⟨h.1, by change (gpow s2 n).v i0 = 0; rw [h.2]; omega⟩
    | negSucc n =>
      have h := zperm_gpow_fix s2 i0 0 h2f h2v (n + 1)
      have hfinv : (gpow s2 (n + 1)).fInv i0 = i0 := by
        have := (gpow s2 (n + 1)).left_inv i0; rwa [h.1] at this
      exact ⟨hfinv, by change -(gpow s2 (n + 1)).v ((gpow s2 (n + 1)).fInv i0) = 0; rw [hfinv, h.2]; omega⟩
  have hpow : zpow s1 (a * (L : Int)) = zpow s2 (b * (L : Int)) := by
    rw [zpow_mul, zpow_mul, hab]
  have h2_0 := (h2z (b * (L : Int))).2
  rw [← hpow] at h2_0
  have ha0 : a = 0 := by
    cases a with
    | ofNat n =>
      have h1 := (zperm_gpow_fix (gpow s1 L) i0 d h1f h1v n).2
      rw [← gpow_mul, Nat.mul_comm L n] at h1
      have h1' : (zpow s1 (Int.ofNat n * (L : Int))).v i0 = (n : Int) * d := h1
      rw [h1'] at h2_0
      rcases Int.mul_eq_zero.mp h2_0 with h0 | h0
      · omega
      · exact absurd h0 hd
    | negSucc n =>
      have h1 := zperm_gpow_fix (gpow s1 L) i0 d h1f h1v (n + 1)
      rw [← gpow_mul, Nat.mul_comm L (n + 1)] at h1
      have hfinv : (gpow s1 ((n + 1) * L)).fInv i0 = i0 := by
        have := (gpow s1 ((n + 1) * L)).left_inv i0; rwa [h1.1] at this
      have hneg : Int.negSucc n * (L : Int) = -Int.ofNat ((n + 1) * L) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [hneg, zpow_neg] at h2_0
      change -(gpow s1 ((n + 1) * L)).v ((gpow s1 ((n + 1) * L)).fInv i0) = 0 at h2_0
      rw [hfinv, h1.2] at h2_0
      have hmul : ((n + 1 : Nat) : Int) * d = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with h0 | h0
      · omega
      · exact absurd h0 hd
  subst ha0; exact zpow_zero s1

/-- Helper: voltage of `gpow s r` at `c j` on a cycle `c` of length `q` equals the window sum. -/
def cycleWindowSum {k : Nat} (v : Fin k → Int) (c : Nat → Fin k) (j : Nat) : Nat → Int
  | 0 => 0
  | r + 1 => cycleWindowSum v c j r + v (c (j + r))

theorem zperm_gpow_cycle_v {k : Nat} (s : ZPerm k) (c : Nat → Fin k)
    (hstep : ∀ t, s.f (c t) = c (t + 1)) :
    ∀ r j, (gpow s r).f (c j) = c (j + r) ∧ (gpow s r).v (c j) = cycleWindowSum s.v c j r := by
  intro r
  induction r with
  | zero => intro j; exact ⟨rfl, rfl⟩
  | succ r ih =>
    intro j
    have hprev := ih (j + 1)
    constructor
    · change (gpow s r).f (s.f (c j)) = c (j + (r + 1))
      rw [hstep j, hprev.1, Nat.add_assoc, Nat.add_comm 1 r]
    · have hsum : ∀ r0 j0, s.v (c j0) + cycleWindowSum s.v c (j0 + 1) r0 = cycleWindowSum s.v c j0 (r0 + 1) := by
        intro r0
        induction r0 with
        | zero => intro j0; simp [cycleWindowSum]
        | succ r' ihr =>
          intro j0
          simp only [cycleWindowSum]
          rw [← Int.add_assoc, ihr j0]
          have hidx : j0 + 1 + r' = j0 + (r' + 1) := by omega
          rw [hidx]; rfl
      change s.v (c j) + (gpow s r).v (s.f (c j)) = cycleWindowSum s.v c j (r + 1)
      rw [hstep j, hprev.2, hsum r j]

/-- Criterion 5 (Automatic 2-Bridge Intersection Lemma):
    If `s1.v = 0`, `s2^q = 1` (`q ≥ 3`), and `s2` has a cycle `c : Nat → Fin k` of period `q`
    carrying exactly one `+1` at `j1`, one `-1` at `j2` (`0 ≤ j1 < j2 < q`), and `0` elsewhere,
    then `⟨s1⟩ ∩ ⟨s2⟩ = {1}`! -/
theorem two_bridge_intersection {k : Nat} {s1 s2 : ZPerm k} {q : Nat}
    (hq : q ≥ 3) (hv1 : ∀ i, s1.v i = 0) (hs2q : gpow s2 q = Grp.one)
    (c : Nat → Fin k) (hc_per : ∀ t, c (t + q) = c t) (hc_step : ∀ t, s2.f (c t) = c (t + 1))
    (j1 j2 : Nat) (hj1 : j1 < j2) (hj2 : j2 < q)
    (hv_j1 : s2.v (c j1) = 1) (hv_j2 : s2.v (c j2) = -1)
    (hv_other : ∀ t, t < q → t ≠ j1 → t ≠ j2 → s2.v (c t) = 0) :
    SatisfiesIntersection s1 s2 := by
  have hc_mod : ∀ t, c t = c (t % q) := by
    intro t
    have hdiv := Nat.div_add_mod t q
    have hper_mul : ∀ m r, c (q * m + r) = c r := by
      intro m
      induction m with
      | zero => intro r; simp
      | succ m ih =>
        intro r
        have : q * (m + 1) + r = (q * m + r) + q := by rw [Nat.mul_succ]; omega
        rw [this, hc_per, ih]
    calc c t = c (q * (t / q) + t % q) := by rw [hdiv]
      _ = c (t % q) := hper_mul (t / q) (t % q)
  have hv_mod : ∀ t, s2.v (c t) = if t % q = j1 then 1 else if t % q = j2 then -1 else 0 := by
    intro t
    rw [hc_mod t]
    have hlt : t % q < q := Nat.mod_lt t (by omega)
    split
    · rename_i h; rw [h]; exact hv_j1
    · split
      · rename_i _ h; rw [h]; exact hv_j2
      · rename_i h1 h2; exact hv_other (t % q) hlt h1 h2
  have hs1_zpow_v : ∀ a i, (zpow s1 a).v i = 0 := by
    have hnat : ∀ n i, (gpow s1 n).v i = 0 := by
      intro n
      induction n with
      | zero => intro i; rfl
      | succ n ih => intro i; change s1.v i + (gpow s1 n).v (s1.f i) = 0; rw [hv1, ih]; omega
    intro a i
    cases a with
    | ofNat n => exact hnat n i
    | negSucc n => change -(gpow s1 (n + 1)).v ((gpow s1 (n + 1)).fInv i) = 0; rw [hnat]; omega
  have hmod_cancel : ∀ j t t0, t < q → t0 < q → (j + t) % q = (j + t0) % q → t = t0 := by
    intro j t t0 ht ht0 hmod
    have d1 := Nat.div_add_mod (j + t) q
    have d2 := Nat.div_add_mod (j + t0) q
    by_cases hlt : (j + t) / q < (j + t0) / q
    · have : q * ((j + t) / q + 1) ≤ q * ((j + t0) / q) := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_succ] at this; omega
    · by_cases hgt : (j + t0) / q < (j + t) / q
      · have : q * ((j + t0) / q + 1) ≤ q * ((j + t) / q) := Nat.mul_le_mul_left q hgt
        rw [Nat.mul_succ] at this; omega
      · have heq : (j + t) / q = (j + t0) / q := by omega
        rw [heq, hmod] at d1; omega
  -- Window sum on an interval of length r containing j1 (mod q) and avoiding j2 (mod q) is 1
  have hwin_one : ∀ j r, r ≤ q →
      (∃ t0, t0 < r ∧ (j + t0) % q = j1) →
      (∀ t, t < r → (j + t) % q ≠ j2) →
      cycleWindowSum s2.v c j r = 1 := by
    intro j r hr ⟨t0, ht0_lt, ht0_eq⟩ hno2
    have huniq : ∀ t, t < r → (j + t) % q = j1 → t = t0 := fun t ht heq =>
      hmod_cancel j t t0 (by omega) (by omega) (heq.trans ht0_eq.symm)
    have haux : ∀ m, m ≤ r →
        cycleWindowSum s2.v c j m = if t0 < m then 1 else 0 := by
      intro m hm
      induction m with
      | zero => simp [cycleWindowSum]
      | succ m ih =>
        simp only [cycleWindowSum, ih (by omega), hv_mod]
        have hne2 : (j + m) % q ≠ j2 := hno2 m (by omega)
        by_cases hmt : m = t0
        · subst hmt
          have h1 : ¬ (m < m) := by omega
          have h2 : m < m + 1 := by omega
          simp [h1, h2, ht0_eq]
        · have hne1 : (j + m) % q ≠ j1 := fun h => hmt (huniq m (by omega) h)
          have hlt_iff : (t0 < m) ↔ (t0 < m + 1) := by omega
          by_cases hlt : t0 < m
          · have hlt' : t0 < m + 1 := by omega
            simp [hlt, hlt', hne1, hne2]
          · have hlt' : ¬ (t0 < m + 1) := by omega
            simp [hlt, hlt', hne1, hne2]
    have := haux r (Nat.le_refl r)
    simpa [ht0_lt] using this
  have hwin_neg : ∀ j r, r ≤ q →
      (∃ t0, t0 < r ∧ (j + t0) % q = j2) →
      (∀ t, t < r → (j + t) % q ≠ j1) →
      cycleWindowSum s2.v c j r = -1 := by
    intro j r hr ⟨t0, ht0_lt, ht0_eq⟩ hno1
    have huniq : ∀ t, t < r → (j + t) % q = j2 → t = t0 := fun t ht heq =>
      hmod_cancel j t t0 (by omega) (by omega) (heq.trans ht0_eq.symm)
    have haux : ∀ m, m ≤ r →
        cycleWindowSum s2.v c j m = if t0 < m then -1 else 0 := by
      intro m hm
      induction m with
      | zero => simp [cycleWindowSum]
      | succ m ih =>
        simp only [cycleWindowSum, ih (by omega), hv_mod]
        have hne1 : (j + m) % q ≠ j1 := hno1 m (by omega)
        by_cases hmt : m = t0
        · subst hmt
          have h1 : ¬ (m < m) := by omega
          have h2 : m < m + 1 := by omega
          have hne : j2 ≠ j1 := by omega
          simp [h1, h2, ht0_eq, hne]
        · have hne2 : (j + m) % q ≠ j2 := fun h => hmt (huniq m (by omega) h)
          by_cases hlt : t0 < m
          · have hlt' : t0 < m + 1 := by omega
            simp [hlt, hlt', hne1, hne2]
          · have hlt' : ¬ (t0 < m + 1) := by omega
            simp [hlt, hlt', hne1, hne2]
    have := haux r (Nat.le_refl r)
    simpa [ht0_lt] using this
  -- Helper for modular arithmetic with symbolic q
  have hmod_lt_q : ∀ x, x < q → x % q = x := fun x hx => Nat.mod_eq_of_lt hx
  have hmod_sub_q : ∀ x, q ≤ x → x < 2 * q → x % q = x - q := by
    intro x hx1 hx2
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  -- For any 1 ≤ r < q, gpow s2 r has nonzero voltage somewhere on the cycle c!
  have hnonzero_r : ∀ r, 1 ≤ r → r < q → ∃ j, (gpow s2 r).v (c j) ≠ 0 := by
    intro r hr1 hrq
    by_cases hcase1 : r ≤ j2 - j1
    · refine ⟨j1, ?_⟩
      rw [(zperm_gpow_cycle_v s2 c hc_step r j1).2]
      have h1 := hwin_one j1 r (by omega)
        ⟨0, by omega, by rw [Nat.add_zero, hmod_lt_q j1 (by omega)]⟩
        (fun t ht => by rw [hmod_lt_q (j1 + t) (by omega)]; omega)
      omega
    · by_cases hcase2 : r ≤ q - (j2 - j1)
      · refine ⟨j2, ?_⟩
        rw [(zperm_gpow_cycle_v s2 c hc_step r j2).2]
        have h2 := hwin_neg j2 r (by omega)
          ⟨0, by omega, by rw [Nat.add_zero, hmod_lt_q j2 (by omega)]⟩
          (fun t ht => by
            by_cases hlt : j2 + t < q
            · rw [hmod_lt_q (j2 + t) hlt]; omega
            · rw [hmod_sub_q (j2 + t) (by omega) (by omega)]; omega)
        omega
      · -- Complement: s2^r = (s2^(q-r))⁻¹, and q - r < j2 - j1!
        let r' := q - r
        have hr'1 : 1 ≤ r' := by omega
        have hr'2 : r' ≤ j2 - j1 := by omega
        have hcomp : gpow s2 r ⋆ gpow s2 r' = Grp.one := by
          rw [← gpow_add, show r + r' = q by omega, hs2q]
        have hsum0 := congrArg (fun g => g.v (c j1)) hcomp
        simp only [zperm_mul_v, zperm_one_v] at hsum0
        have h1 : (gpow s2 r').v (c j1) = 1 := by
          rw [(zperm_gpow_cycle_v s2 c hc_step r' j1).2]
          exact hwin_one j1 r' (by omega)
            ⟨0, by omega, by rw [Nat.add_zero, hmod_lt_q j1 (by omega)]⟩
            (fun t ht => by rw [hmod_lt_q (j1 + t) (by omega)]; omega)
        have h2 : (gpow s2 r').f (c j1) = c (j1 + r') := (zperm_gpow_cycle_v s2 c hc_step r' j1).1
        rw [h1, h2] at hsum0
        exact ⟨j1 + r', by omega⟩
  -- Now prove SatisfiesIntersection s1 s2!
  intro a b hab
  have hdiv := Int.mul_ediv_add_emod b (q : Int)
  have hmod_nn : 0 ≤ b % (q : Int) := Int.emod_nonneg b (by omega)
  have hmod_lt : b % (q : Int) < (q : Int) := Int.emod_lt_of_pos b (by omega)
  let r := (b % (q : Int)).toNat
  have hr_eq : (r : Int) = b % (q : Int) := Int.toNat_of_nonneg hmod_nn
  have hr_lt : r < q := by omega
  have hb_eq : zpow s2 b = gpow s2 r := by
    calc zpow s2 b = zpow s2 ((q : Int) * (b / (q : Int)) + (r : Int)) := by rw [hr_eq, hdiv]
      _ = zpow s2 ((q : Int) * (b / (q : Int))) ⋆ zpow s2 (r : Int) := zpow_add s2 _ _
      _ = zpow (zpow s2 (q : Int)) (b / (q : Int)) ⋆ gpow s2 r := by rw [zpow_mul]; rfl
      _ = gpow s2 r := by
          have hq1 : zpow s2 (q : Int) = Grp.one := hs2q
          rw [hq1, zpow_one_base, Grp.one_mul]
  rw [hab, hb_eq]
  by_cases hr0 : r = 0
  · rw [hr0]; rfl
  · exfalso
    rcases hnonzero_r r (by omega) hr_lt with ⟨j, hj⟩
    have hv0 : (gpow s2 r).v (c j) = 0 := by
      rw [← hb_eq, ← hab]
      exact hs1_zpow_v a (c j)
    exact hj hv0

end ZPermFramework

/-! ## Section 3B: Computable `List`-Based Sound Checkers for Finite Voltage-Graph Witnesses -/

section FiniteWitnessCheckers

/-- Safe list indexing with default 0. -/
def getNat (l : List Nat) (i : Nat) : Nat := l.getD i 0
def getInt (l : List Int) (i : Nat) : Int := l.getD i 0

/-- Check that `f` and `fInv` are mutually inverse permutations on `Fin k`. -/
def isPermPair (k : Nat) (f fInv : List Nat) : Bool :=
  f.length == k && fInv.length == k &&
  (List.range k).all fun i =>
    let fi := getNat f i
    let gi := getNat fInv i
    fi < k && gi < k && getNat fInv fi == i && getNat f gi == i

theorem List.all_range_iff {k : Nat} {P : Nat → Bool} :
    (List.range k).all P = true ↔ ∀ i, i < k → P i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi; exact h i (List.mem_range.mpr hi)
  · intro h i hi; exact h i (List.mem_range.mp hi)

theorem isPermPair_sound {k : Nat} {f fInv : List Nat} (h : isPermPair k f fInv = true) :
    ∀ i, i < k → getNat f i < k ∧ getNat fInv i < k ∧
      getNat fInv (getNat f i) = i ∧ getNat f (getNat fInv i) = i := by
  simp only [isPermPair, Bool.and_eq_true, beq_iff_eq, List.all_range_iff] at h
  intro i hi
  have h1 := h.2 i hi
  simp only [decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- Build a `ZPerm k` from verified lists `f, fInv, v`. -/
def mkZPerm (k : Nat) (f fInv : List Nat) (v : List Int) (h : isPermPair k f fInv = true) : ZPerm k where
  f := fun i => ⟨getNat f i.val, (isPermPair_sound h i.val i.isLt).1⟩
  fInv := fun i => ⟨getNat fInv i.val, (isPermPair_sound h i.val i.isLt).2.1⟩
  left_inv := fun i => Fin.ext (isPermPair_sound h i.val i.isLt).2.2.1
  right_inv := fun i => Fin.ext (isPermPair_sound h i.val i.isLt).2.2.2
  v := fun i => getInt v i.val

/-- Raw computable `ZPerm` representation (for fast kernel reduction). -/
structure RawZP where
  f : List Nat
  fInv : List Nat
  v : List Int

def RawZP.valid (k : Nat) (r : RawZP) : Bool :=
  isPermPair k r.f r.fInv && r.v.length == k

def RawZP.toZPerm (k : Nat) (r : RawZP) (h : r.valid k = true) : ZPerm k :=
  mkZPerm k r.f r.fInv r.v (by simp only [RawZP.valid, Bool.and_eq_true] at h; exact h.1)

def RawZP.one (k : Nat) : RawZP :=
  ⟨List.range k, List.range k, List.replicate k 0⟩

def RawZP.mul (k : Nat) (a b : RawZP) : RawZP :=
  ⟨(List.range k).map fun i => getNat a.f (getNat b.f i),
   (List.range k).map fun i => getNat b.fInv (getNat a.fInv i),
   (List.range k).map fun i => getInt b.v i + getInt a.v (getNat b.f i)⟩

def RawZP.inv (k : Nat) (a : RawZP) : RawZP :=
  ⟨a.fInv, a.f, (List.range k).map fun i => -getInt a.v (getNat a.fInv i)⟩

theorem getNat_map_range {k : Nat} (g : Nat → Nat) (i : Nat) (hi : i < k) :
    getNat ((List.range k).map g) i = g i := by
  simp only [getNat, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

theorem getInt_map_range {k : Nat} (g : Nat → Int) (i : Nat) (hi : i < k) :
    getInt ((List.range k).map g) i = g i := by
  simp only [getInt, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

theorem getNat_range {k i : Nat} (hi : i < k) : getNat (List.range k) i = i := by
  simp only [getNat, List.getD, List.getElem?_range hi, Option.getD_some]

theorem getInt_replicate {k i : Nat} (c : Int) (hi : i < k) : getInt (List.replicate k c) i = c := by
  simp only [getInt, List.getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]

theorem RawZP.one_valid (k : Nat) : (RawZP.one k).valid k = true := by
  simp only [RawZP.valid, RawZP.one, isPermPair, List.length_range, List.length_replicate,
    beq_self_eq_true, Bool.true_and, Bool.and_true, List.all_range_iff]
  intro i hi
  simp only [getNat_range hi, hi, decide_true, beq_self_eq_true, Bool.and_self]

theorem RawZP.one_toZPerm (k : Nat) : (RawZP.one k).toZPerm k (RawZP.one_valid k) = Grp.one := by
  apply ZPerm.ext
  · intro i; exact Fin.ext (getNat_range i.isLt)
  · intro i; exact getInt_replicate 0 i.isLt

theorem RawZP.mul_valid {k : Nat} {a b : RawZP} (ha : a.valid k = true) (hb : b.valid k = true) :
    (RawZP.mul k a b).valid k = true := by
  simp only [RawZP.valid, Bool.and_eq_true, beq_iff_eq] at ha hb
  have ha' := isPermPair_sound ha.1
  have hb' := isPermPair_sound hb.1
  simp only [RawZP.valid, RawZP.mul, isPermPair, List.length_map, List.length_range,
    beq_self_eq_true, Bool.true_and, Bool.and_true, List.all_range_iff]
  intro i hi
  have hbi := hb' i hi
  have habi := ha' (getNat b.f i) hbi.1
  have hai := ha' i hi
  have hbai := hb' (getNat a.fInv i) hai.2.1
  simp only [getNat_map_range _ i hi, getNat_map_range _ _ habi.1, getNat_map_range _ _ hbai.2.1,
    habi.1, hbai.2.1, habi.2.2.1, hbi.2.2.1, hbai.2.2.2, hai.2.2.2,
    decide_true, beq_self_eq_true, Bool.and_self]

theorem RawZP.mul_toZPerm {k : Nat} {a b : RawZP} (ha : a.valid k = true) (hb : b.valid k = true) :
    (RawZP.mul k a b).toZPerm k (RawZP.mul_valid ha hb) = a.toZPerm k ha ⋆ b.toZPerm k hb := by
  apply ZPerm.ext
  · intro i; exact Fin.ext (getNat_map_range _ i.val i.isLt)
  · intro i; exact getInt_map_range _ i.val i.isLt

theorem RawZP.inv_valid {k : Nat} {a : RawZP} (ha : a.valid k = true) :
    (RawZP.inv k a).valid k = true := by
  simp only [RawZP.valid, Bool.and_eq_true, beq_iff_eq] at ha
  have ha' := isPermPair_sound ha.1
  simp only [RawZP.valid, RawZP.inv, isPermPair, List.length_map, List.length_range,
    beq_self_eq_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  simp only [isPermPair, Bool.and_eq_true, beq_iff_eq] at ha
  refine ⟨⟨ha.1.1.2, ha.1.1.1⟩, ?_⟩
  rw [List.all_range_iff]
  intro i hi
  have hai := ha' i hi
  simp only [hai.2.1, hai.1, hai.2.2.2, hai.2.2.1, decide_true, beq_self_eq_true, Bool.and_self]

theorem RawZP.inv_toZPerm {k : Nat} {a : RawZP} (ha : a.valid k = true) :
    (RawZP.inv k a).toZPerm k (RawZP.inv_valid ha) = (a.toZPerm k ha)⁻¹ᵍ := by
  apply ZPerm.ext
  · intro i; rfl
  · intro i; exact getInt_map_range _ i.val i.isLt

def RawZP.evalStep (k : Nat) (a b : RawZP) : WordStep → RawZP
  | .a => a
  | .ia => RawZP.inv k a
  | .b => b
  | .ib => RawZP.inv k b

def RawZP.evalStepsAux (k : Nat) (a b acc : RawZP) : List WordStep → RawZP
  | [] => acc
  | s :: rest => RawZP.evalStepsAux k a b (RawZP.mul k (RawZP.evalStep k a b s) acc) rest

def RawZP.evalSteps (k : Nat) (a b : RawZP) (w : List WordStep) : RawZP :=
  RawZP.evalStepsAux k a b (RawZP.one k) w

theorem RawZP.evalStepsAux_valid {k : Nat} {a b acc : RawZP}
    (ha : a.valid k = true) (hb : b.valid k = true) (hacc : acc.valid k = true)
    (w : List WordStep) : (RawZP.evalStepsAux k a b acc w).valid k = true := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
    apply ih
    apply RawZP.mul_valid _ hacc
    cases s with
    | a => exact ha
    | ia => exact RawZP.inv_valid ha
    | b => exact hb
    | ib => exact RawZP.inv_valid hb

theorem RawZP.evalSteps_valid {k : Nat} {a b : RawZP}
    (ha : a.valid k = true) (hb : b.valid k = true) (w : List WordStep) :
    (RawZP.evalSteps k a b w).valid k = true :=
  RawZP.evalStepsAux_valid ha hb (RawZP.one_valid k) w

theorem RawZP.evalStep_valid {k : Nat} {a b : RawZP}
    (ha : a.valid k = true) (hb : b.valid k = true) (s : WordStep) :
    (RawZP.evalStep k a b s).valid k = true := by
  cases s with
  | a => exact ha
  | ia => exact RawZP.inv_valid ha
  | b => exact hb
  | ib => exact RawZP.inv_valid hb

theorem RawZP.evalStepsAux_toZPerm {k : Nat} {a b acc : RawZP}
    (ha : a.valid k = true) (hb : b.valid k = true) (hacc : acc.valid k = true)
    (w : List WordStep) :
    (RawZP.evalStepsAux k a b acc w).toZPerm k (RawZP.evalStepsAux_valid ha hb hacc w) =
    PellicerProblem21.evalStepsAux (a.toZPerm k ha) (b.toZPerm k hb) (acc.toZPerm k hacc) w := by
  induction w generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    simp only [RawZP.evalStepsAux, PellicerProblem21.evalStepsAux]
    have hs_val := RawZP.evalStep_valid ha hb s
    rw [ih (RawZP.mul_valid hs_val hacc), RawZP.mul_toZPerm hs_val hacc]
    have hs : (RawZP.evalStep k a b s).toZPerm k hs_val =
              PellicerProblem21.evalStep (a.toZPerm k ha) (b.toZPerm k hb) s := by
      cases s with
      | a => rfl
      | ia => exact RawZP.inv_toZPerm ha
      | b => rfl
      | ib => exact RawZP.inv_toZPerm hb
    rw [hs]

theorem RawZP.evalSteps_toZPerm {k : Nat} {a b : RawZP}
    (ha : a.valid k = true) (hb : b.valid k = true) (w : List WordStep) :
    (RawZP.evalSteps k a b w).toZPerm k (RawZP.evalSteps_valid ha hb w) =
    PellicerProblem21.evalSteps (a.toZPerm k ha) (b.toZPerm k hb) w := by
  simp only [RawZP.evalSteps, PellicerProblem21.evalSteps]
  rw [RawZP.evalStepsAux_toZPerm ha hb (RawZP.one_valid k), RawZP.one_toZPerm]

/-- Orbit stepper on `RawZP`: returns `(g^n.f x, g^n.v x)`. -/
def orbitStep (r : RawZP) (x : Nat) (s : Int) : Nat → Nat × Int
  | 0 => (x, s)
  | n + 1 => orbitStep r (getNat r.f x) (s + getInt r.v x) n

theorem orbitStep_sound {k : Nat} {r : RawZP} (hr : r.valid k = true) (n : Nat) :
    ∀ (x : Fin k) (s : Int),
      orbitStep r x.val s n = (((gpow (r.toZPerm k hr) n).f x).val, s + (gpow (r.toZPerm k hr) n).v x) := by
  induction n with
  | zero => intro x s; simp [orbitStep, gpow, zperm_one_f, zperm_one_v]
  | succ n ih =>
    intro x s
    simp only [orbitStep]
    have hfx : (r.toZPerm k hr).f x = ⟨getNat r.f x.val, (isPermPair_sound (by simp only [RawZP.valid, Bool.and_eq_true] at hr; exact hr.1) x.val x.isLt).1⟩ := rfl
    have h1 := ih ((r.toZPerm k hr).f x) (s + getInt r.v x.val)
    have hstep : gpow (r.toZPerm k hr) (n + 1) = gpow (r.toZPerm k hr) n ⋆ (r.toZPerm k hr) := rfl
    rw [hstep, zperm_mul_f, zperm_mul_v]
    change orbitStep r ((r.toZPerm k hr).f x).val (s + getInt r.v x.val) n = _
    rw [h1]
    apply Prod.ext
    · rfl
    · change s + (r.toZPerm k hr).v x + (gpow (r.toZPerm k hr) n).v ((r.toZPerm k hr).f x) =
             s + ((r.toZPerm k hr).v x + (gpow (r.toZPerm k hr) n).v ((r.toZPerm k hr).f x))
      omega

/-- Check `g^n = 1` in `O(k * n)` steps. -/
def checkPowOne (k : Nat) (r : RawZP) (n : Nat) : Bool :=
  (List.range k).all fun i =>
    let p := orbitStep r i 0 n
    p.1 == i && p.2 == 0

theorem checkPowOne_sound {k : Nat} {r : RawZP} (hr : r.valid k = true) {n : Nat}
    (hc : checkPowOne k r n = true) : gpow (r.toZPerm k hr) n = Grp.one := by
  simp only [checkPowOne, List.all_range_iff, Bool.and_eq_true, beq_iff_eq] at hc
  apply ZPerm.ext
  · intro i
    have h := hc i.val i.isLt
    rw [orbitStep_sound hr n i 0] at h
    exact Fin.ext h.1
  · intro i
    have h := hc i.val i.isLt
    rw [orbitStep_sound hr n i 0] at h
    simpa [zperm_one_v] using h.2

/-- Check that `g` has exact finite order `n` using a single witness `x0` of cycle length `n`
    (i.e. `g^n = 1` and `g^m.f x0 ≠ x0` for `1 ≤ m < n`). -/
def checkExactOrder (k : Nat) (r : RawZP) (n x0 : Nat) : Bool :=
  x0 < k && checkPowOne k r n &&
  (List.range (n - 1)).all fun j => (orbitStep r x0 0 (j + 1)).1 != x0

theorem checkExactOrder_sound {k : Nat} {r : RawZP} (hr : r.valid k = true)
    {n x0 : Nat} (hn : n ≥ 3) (hc : checkExactOrder k r n x0 = true) :
    HasOrder (r.toZPerm k hr) (.fin n hn) := by
  simp only [checkExactOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_range_iff, bne_iff_ne] at hc
  refine ⟨checkPowOne_sound hr hc.1.2, ?_⟩
  intro m hm1 hm2 heq
  have hlt : m - 1 < n - 1 := by omega
  have hne := hc.2 (m - 1) hlt
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hm_eq, orbitStep_sound hr m ⟨x0, hc.1.1⟩ 0, heq, zperm_one_f] at hne
  exact hne rfl

/-- Walk one cycle from `cur` until returning to `start` (at most `fuel` steps, `O(k)` per vertex!). -/
def walkCycle (r : RawZP) (start cur : Nat) (tot : Int) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let nxt := getNat r.f cur
    let ntot := tot + getInt r.v cur
    if nxt == start then ntot == 0
    else walkCycle r start nxt ntot fuel

theorem walkCycle_sound (r : RawZP) (start : Nat) :
    ∀ fuel cur tot, walkCycle r start cur tot fuel = true →
      ∃ L, 1 ≤ L ∧ L ≤ fuel ∧ orbitStep r cur tot L = (start, 0) := by
  intro fuel
  induction fuel with
  | zero => intro cur tot h; cases h
  | succ fuel ih =>
    intro cur tot h
    unfold walkCycle at h
    dsimp only at h
    split at h
    · rename_i hhit
      have h1 : getNat r.f cur = start := beq_iff_eq.mp hhit
      have h2 : tot + getInt r.v cur = 0 := beq_iff_eq.mp h
      exact ⟨1, by omega, by omega, by simp [orbitStep, h1, h2]⟩
    · rcases ih (getNat r.f cur) (tot + getInt r.v cur) h with ⟨L, hL1, hLf, hstep⟩
      exact ⟨L + 1, by omega, by omega, by simpa [orbitStep] using hstep⟩

/-- Check that `g` has SOME finite order (`g^(k!) = 1`) in `O(k²)` steps:
    every `x < k` returns to `(x, 0)` within `1..k` steps! -/
def checkSomeFiniteOrder (k : Nat) (r : RawZP) : Bool :=
  (List.range k).all fun i => walkCycle r i i 0 k

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos : ∀ n, natFact n ≥ 1
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

theorem nat_dvd_natFact : ∀ {L k : Nat}, 1 ≤ L → L ≤ k → L ∣ natFact k := by
  intro L k hL hLk
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [natFact]
    by_cases h : L = k + 1
    · subst h; exact Nat.dvd_mul_right _ _
    · rcases ih (by omega) with ⟨q, hq⟩
      exact ⟨(k + 1) * q, by rw [hq, Nat.mul_left_comm]⟩

theorem checkSomeFiniteOrder_sound {k : Nat} {r : RawZP} (hr : r.valid k = true)
    (hc : checkSomeFiniteOrder k r = true) :
    gpow (r.toZPerm k hr) (natFact k) = Grp.one := by
  simp only [checkSomeFiniteOrder, List.all_range_iff] at hc
  have hfac_one : ∀ (i : Fin k),
      (gpow (r.toZPerm k hr) (natFact k)).f i = i ∧
      (gpow (r.toZPerm k hr) (natFact k)).v i = 0 := by
    intro i
    rcases walkCycle_sound r i.val k i.val 0 (hc i.val i.isLt) with ⟨L, hL1, hLk, hstep⟩
    rw [orbitStep_sound hr L i 0] at hstep
    have hpair := Prod.mk.inj hstep
    have hf : (gpow (r.toZPerm k hr) L).f i = i := Fin.ext hpair.1
    have hv : (gpow (r.toZPerm k hr) L).v i = 0 := by simpa using hpair.2
    rcases nat_dvd_natFact (L := L) (k := k) hL1 hLk with ⟨q, hq⟩
    have hpow := zperm_gpow_fix (gpow (r.toZPerm k hr) L) i 0 hf hv q
    rw [← gpow_mul, ← hq] at hpow
    exact ⟨hpow.1, by rw [hpow.2]; omega⟩
  apply ZPerm.ext
  · intro i; exact (hfac_one i).1
  · intro i; exact (hfac_one i).2

/-- Check `two_bridge_intersection` in `O(k + q)` steps:
    `v1 = 0`, `s2^q = 1`, and starting at `c0` the `s2`-orbit has length `q`,
    voltage `1` at step `0`, `-1` at step `j2`, and `0` elsewhere! -/
def checkTwoBridge (k q c0 j2 : Nat) (s1 s2 : RawZP) : Bool :=
  c0 < k && 0 < j2 && j2 < q &&
  (List.range k).all (fun i => getInt s1.v i == 0) &&
  checkPowOne k s2 q &&
  ((orbitStep s2 c0 0 q).1 == c0) &&
  (List.range q).all fun t =>
    let x := (orbitStep s2 c0 0 t).1
    let vx := getInt s2.v x
    if t == 0 then vx == 1 else if t == j2 then vx == -1 else vx == 0

theorem checkTwoBridge_sound {k q c0 j2 : Nat} {s1 s2 : RawZP}
    (hs1 : s1.valid k = true) (hs2 : s2.valid k = true) (hq : q ≥ 3)
    (hc : checkTwoBridge k q c0 j2 s1 s2 = true) :
    SatisfiesIntersection (s1.toZPerm k hs1) (s2.toZPerm k hs2) := by
  simp only [checkTwoBridge, Bool.and_eq_true, decide_eq_true_eq, List.all_range_iff, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hc0, hj2_pos⟩, hj2_lt⟩, hv1⟩, hs2q⟩, hclose⟩, hcyc⟩
  let g1 := s1.toZPerm k hs1
  let g2 := s2.toZPerm k hs2
  let c : Nat → Fin k := fun t => (gpow g2 t).f ⟨c0, hc0⟩
  have hc_step : ∀ t, g2.f (c t) = c (t + 1) := by
    intro t
    have hcomm : gpow g2 (t + 1) = g2 ⋆ gpow g2 t := by
      calc gpow g2 (t + 1) = gpow g2 (1 + t) := by rw [Nat.add_comm]
        _ = gpow g2 1 ⋆ gpow g2 t := gpow_add g2 1 t
        _ = g2 ⋆ gpow g2 t := by rw [gpow_one]
    change g2.f ((gpow g2 t).f ⟨c0, hc0⟩) = (gpow g2 (t + 1)).f ⟨c0, hc0⟩
    rw [hcomm]; rfl
  have hc_per : ∀ t, c (t + q) = c t := by
    intro t
    change (gpow g2 (t + q)).f ⟨c0, hc0⟩ = (gpow g2 t).f ⟨c0, hc0⟩
    rw [gpow_add, zperm_mul_f]
    have hq_c0 : (gpow g2 q).f ⟨c0, hc0⟩ = ⟨c0, hc0⟩ := by
      rw [orbitStep_sound hs2 q ⟨c0, hc0⟩ 0] at hclose
      exact Fin.ext hclose
    rw [hq_c0]
  have hv_at : ∀ t, t < q → g2.v (c t) = if t = 0 then 1 else if t = j2 then -1 else 0 := by
    intro t ht
    have h := hcyc t ht
    rw [orbitStep_sound hs2 t ⟨c0, hc0⟩ 0] at h
    dsimp only at h
    by_cases h0 : t = 0
    · subst h0; simp at h; exact h
    · by_cases h2 : t = j2
      · subst h2; simp [h0] at h; simp [h0]; exact h
      · simp [h0, h2] at h; simp [h0, h2]; exact h
  exact two_bridge_intersection hq
    (fun i => hv1 i.val i.isLt)
    (checkPowOne_sound hs2 hs2q)
    c hc_per hc_step 0 j2 hj2_pos hj2_lt
    (by simpa using hv_at 0 (by omega))
    (by have h := hv_at j2 hj2_lt; have hne : j2 ≠ 0 := (by omega); simp only [hne, ↓reduceIte] at h; exact h)
    (fun t ht h0 h2 => by have h := hv_at t ht; simp [h0, h2] at h; exact h)

/-- Master computable checker for finite `(p, q)` via Finite-vs-Infinite Order! -/
def checkFiniteChiral (k p q x1 x2 c0 j2 iWr LWr : Nat)
    (w : List WordStep) (s1 s2 : RawZP) : Bool :=
  s1.valid k && s2.valid k &&
  checkExactOrder k s1 p x1 &&
  checkExactOrder k s2 q x2 &&
  checkPowOne k (RawZP.mul k s1 s2) 2 &&
  checkTwoBridge k q c0 j2 s1 s2 &&
  checkSomeFiniteOrder k (RawZP.evalSteps k s1 s2 w) &&
  iWr < k &&
  let pWr := orbitStep (RawZP.evalSteps k s1 s2 (flipSteps w)) iWr 0 LWr
  pWr.1 == iWr && pWr.2 != 0

theorem checkFiniteChiral_sound {k p q x1 x2 c0 j2 iWr LWr : Nat}
    (hp : p ≥ 3) (hq : q ≥ 3) (w : List WordStep) (s1 s2 : RawZP)
    (hc : checkFiniteChiral k p q x1 x2 c0 j2 iWr LWr w s1 s2 = true) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q hq)) := by
  unfold checkFiniteChiral at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hc
  rcases hc with ⟨hs1, hs2, ho1, ho2, ht2, hinter, hWfin, hiWr, hWrf, hWrv⟩
  let g1 := s1.toZPerm k hs1
  let g2 := s2.toZPerm k hs2
  have hht : (g1 ⋆ g2) ⋆ (g1 ⋆ g2) = Grp.one := by
    have h := checkPowOne_sound (RawZP.mul_valid hs1 hs2) ht2
    rw [RawZP.mul_toZPerm] at h
    simpa [gpow, Grp.one_mul] using h
  have hWm : gpow (evalSteps g1 g2 w) (natFact k) = Grp.one := by
    have h := checkSomeFiniteOrder_sound (RawZP.evalSteps_valid hs1 hs2 w) hWfin
    rwa [RawZP.evalSteps_toZPerm] at h
  have hWr_step := orbitStep_sound (RawZP.evalSteps_valid hs1 hs2 (flipSteps w)) LWr ⟨iWr, hiWr⟩ 0
  rw [RawZP.evalSteps_toZPerm] at hWr_step
  have hWrf' : (gpow (evalSteps g1 g2 (flipSteps w)) LWr).f ⟨iWr, hiWr⟩ = ⟨iWr, hiWr⟩ := by
    rw [hWr_step] at hWrf; exact Fin.ext hWrf
  have hWrv' : (gpow (evalSteps g1 g2 (flipSteps w)) LWr).v ⟨iWr, hiWr⟩ ≠ 0 := by
    rw [hWr_step] at hWrv; simpa using hWrv
  exact ⟨{
    G := GenSubgroup g1 g2
    grp := instGrpGenSubgroup g1 g2
    s1 := ⟨g1, InSubgroup2.gen1⟩
    s2 := ⟨g2, InSubgroup2.gen2⟩
    gen := genSubgroup_isGeneratedBy g1 g2
    ord1 := genSubgroup_hasOrder ⟨g1, InSubgroup2.gen1⟩ (.fin p hp) (checkExactOrder_sound hs1 hp ho1)
    ord2 := genSubgroup_hasOrder ⟨g2, InSubgroup2.gen2⟩ (.fin q hq) (checkExactOrder_sound hs2 hq ho2)
    halfTurn := Subtype.ext hht
    chiral := chiral_of_finite_vs_infinite hht w (natFact k) LWr ⟨iWr, hiWr⟩ _
      (natFact_pos k) hWrv' hWm hWrf' rfl
    inf := genSubgroup_isInfinite_of_shift ⟨evalSteps g1 g2 (flipSteps w), evalSteps_inSubgroup g1 g2 _⟩
      LWr ⟨iWr, hiWr⟩ _ hWrv' hWrf' rfl
    inter := genSubgroup_intersection (checkTwoBridge_sound hs1 hs2 hq hinter)
  }⟩

/-- Binary-exponentiation composition of permutations on `0..k-1` (depth `O(log m)`). -/
def permComp (k : Nat) (a b : List Nat) : List Nat :=
  (List.range k).map fun i => getNat a (getNat b i)

theorem getNat_permComp {k : Nat} (a b : List Nat) (i : Nat) (hi : i < k) :
    getNat (permComp k a b) i = getNat a (getNat b i) := by
  unfold permComp getNat
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

/-- Structurally recursive binary-exponentiation permutation power `f^n` on `0..k-1`. -/
def permPowFuel (k : Nat) (f : List Nat) : Nat → Nat → List Nat
  | _, 0 => List.range k
  | n, fuel + 1 =>
    if n == 0 then List.range k
    else if n % 2 == 0 then
      let h := permPowFuel k f (n / 2) fuel
      permComp k h h
    else
      permComp k f (permPowFuel k f (n - 1) fuel)

def permPowList (k : Nat) (f : List Nat) (n : Nat) : List Nat :=
  permPowFuel k f n n

theorem permPowFuel_sound {k : Nat} {r : RawZP} (hr : r.valid k = true) :
    ∀ (fuel n : Nat), n ≤ fuel →
      ∀ (x : Fin k), getNat (permPowFuel k r.f n fuel) x.val = ((gpow (r.toZPerm k hr) n).f x).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn x
    have h0 : n = 0 := by omega
    subst h0
    simp only [permPowFuel, gpow, zperm_one_f]
    unfold getNat; rw [List.getD_eq_getElem?_getD, List.getElem?_range x.isLt]; rfl
  | succ fuel ih =>
    intro n hn x
    unfold permPowFuel
    by_cases h0 : n = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, gpow, zperm_one_f]
      unfold getNat; rw [List.getD_eq_getElem?_getD, List.getElem?_range x.isLt]; rfl
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hev : n % 2 = 0
      · have hevb : (n % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hevb, ↓reduceIte]
        rw [getNat_permComp _ _ x.val x.isLt]
        have h1 := ih (n / 2) (by omega) x
        have h2 := ih (n / 2) (by omega) ((gpow (r.toZPerm k hr) (n / 2)).f x)
        rw [h1, h2]
        have hadd : n / 2 + n / 2 = n := by omega
        have hgp : gpow (r.toZPerm k hr) n = gpow (r.toZPerm k hr) (n / 2) ⋆ gpow (r.toZPerm k hr) (n / 2) := by
          rw [← gpow_add, hadd]
        rw [hgp, zperm_mul_f]
      · have hevb : (n % 2 == 0) = false := beq_false_of_ne hev
        simp only [hevb, Bool.false_eq_true, ↓reduceIte]
        rw [getNat_permComp _ _ x.val x.isLt]
        have h1 := ih (n - 1) (by omega) x
        rw [h1]
        have hsub : n = 1 + (n - 1) := by omega
        have hgp : gpow (r.toZPerm k hr) n = (r.toZPerm k hr) ⋆ gpow (r.toZPerm k hr) (n - 1) := by
          conv => lhs; rw [hsub, gpow_add, gpow_one]
        rw [hgp, zperm_mul_f]; rfl

theorem permPowList_sound {k : Nat} {r : RawZP} (hr : r.valid k = true) (n : Nat) :
    ∀ (x : Fin k), getNat (permPowList k r.f n) x.val = ((gpow (r.toZPerm k hr) n).f x).val :=
  permPowFuel_sound hr n n (Nat.le_refl n)

/-- Fast `O(k^2 log m)` check that `(g^m).f = id`. -/
def checkPermPowId (k : Nat) (r : RawZP) (m : Nat) : Bool :=
  let pm := permPowList k r.f m
  (List.range k).all fun i => getNat pm i == i

theorem checkPermPowId_sound {k : Nat} {r : RawZP} (hr : r.valid k = true) {m : Nat}
    (hc : checkPermPowId k r m = true) : ∀ i, (gpow (r.toZPerm k hr) m).f i = i := by
  simp only [checkPermPowId, List.all_range_iff, beq_iff_eq] at hc
  intro i
  have h := hc i.val i.isLt
  rw [permPowList_sound hr m i] at h
  exact Fin.ext h

/-- Fast `O(k^2 log m)` check that `[Wr^m, s1 * Wr^m * s1⁻¹].f i0 ≠ i0`. -/
def checkLiftCommNe (k : Nat) (s1 Wr : RawZP) (m i0 : Nat) : Bool :=
  let pf := permPowList k Wr.f m
  let pi := permPowList k Wr.fInv m
  let C_inv := fun x => getNat s1.f (getNat pi (getNat s1.fInv x))
  let C_fwd := fun x => getNat s1.f (getNat pf (getNat s1.fInv x))
  let x1 := C_inv i0
  let x2 := getNat pi x1
  let x3 := C_fwd x2
  let x4 := getNat pf x3
  x4 != i0

theorem checkLiftCommNe_sound {k : Nat} {s1 Wr : RawZP}
    (hs1 : s1.valid k = true) (hWr : Wr.valid k = true) {m i0 : Nat} (hi0 : i0 < k)
    (hc : checkLiftCommNe k s1 Wr m i0 = true) :
    let g1 := s1.toZPerm k hs1
    let Wrm := gpow (Wr.toZPerm k hWr) m
    let C := g1 ⋆ Wrm ⋆ g1⁻¹ᵍ
    (Wrm ⋆ C ⋆ Wrm⁻¹ᵍ ⋆ C⁻¹ᵍ).f ⟨i0, hi0⟩ ≠ ⟨i0, hi0⟩ := by
  simp only [checkLiftCommNe, bne_iff_ne] at hc
  let g1 := s1.toZPerm k hs1
  let gWr := Wr.toZPerm k hWr
  have hinv_step : ∀ (x : Fin k), getNat (permPowList k Wr.fInv m) x.val = ((gpow gWr m)⁻¹ᵍ.f x).val := by
    intro x
    have h1 := permPowList_sound (RawZP.inv_valid hWr) m x
    rw [RawZP.inv_toZPerm, gpow_inv] at h1
    exact h1
  have hfwd_step : ∀ (x : Fin k), getNat (permPowList k Wr.f m) x.val = ((gpow gWr m).f x).val :=
    permPowList_sound hWr m
  have hC_inv : ∀ (x : Fin k),
      getNat s1.f (getNat (permPowList k Wr.fInv m) (getNat s1.fInv x.val)) =
      ((g1 ⋆ gpow gWr m ⋆ g1⁻¹ᵍ)⁻¹ᵍ.f x).val := by
    intro x
    have h1 : (g1 ⋆ gpow gWr m ⋆ g1⁻¹ᵍ)⁻¹ᵍ = g1 ⋆ (gpow gWr m)⁻¹ᵍ ⋆ g1⁻¹ᵍ := by
      rw [g_mul_inv_rev, g_mul_inv_rev, g_inv_inv, Grp.mul_assoc]
    rw [h1, zperm_mul_f, zperm_mul_f]
    have h2 := hinv_step (g1⁻¹ᵍ.f x)
    exact congrArg (getNat s1.f) h2
  have hC_fwd : ∀ (x : Fin k),
      getNat s1.f (getNat (permPowList k Wr.f m) (getNat s1.fInv x.val)) =
      ((g1 ⋆ gpow gWr m ⋆ g1⁻¹ᵍ).f x).val := by
    intro x
    rw [zperm_mul_f, zperm_mul_f]
    have h2 := hfwd_step (g1⁻¹ᵍ.f x)
    exact congrArg (getNat s1.f) h2
  dsimp only
  intro heq
  apply hc
  have hval := congrArg Fin.val heq
  simp only [zperm_mul_f] at hval
  rw [hC_inv ⟨i0, hi0⟩, hinv_step, hC_fwd, hfwd_step]
  exact hval

/-- Master computable checker for `(p, ∞)` via Universal Infinite Chiral Lift Lemma! -/
def checkPInfLift (k p x1 i2 L2 m i0 : Nat) (w : List WordStep) (s1 s2 : RawZP) : Bool :=
  s1.valid k && s2.valid k &&
  checkExactOrder k s1 p x1 &&
  i2 < k &&
  (let p2 := orbitStep s2 i2 0 L2; p2.1 == i2 && p2.2 != 0) &&
  checkPowOne k (RawZP.mul k s1 s2) 2 &&
  checkPermPowId k (RawZP.evalSteps k s1 s2 w) m &&
  i0 < k &&
  checkLiftCommNe k s1 (RawZP.evalSteps k s1 s2 (flipSteps w)) m i0

theorem checkPInfLift_sound {k p x1 i2 L2 m i0 : Nat} (hp : p ≥ 3)
    (w : List WordStep) (s1 s2 : RawZP)
    (hc : checkPInfLift k p x1 i2 L2 m i0 w s1 s2 = true) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) .infty) := by
  unfold checkPInfLift at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hc
  rcases hc with ⟨hs1, hs2, ho1, hi2, h2f, h2v, ht2, hWmid, hi0, hcomm⟩
  let g1 := s1.toZPerm k hs1
  let g2 := s2.toZPerm k hs2
  have hht : (g1 ⋆ g2) ⋆ (g1 ⋆ g2) = Grp.one := by
    have h := checkPowOne_sound (RawZP.mul_valid hs1 hs2) ht2
    rw [RawZP.mul_toZPerm] at h
    simpa [gpow, Grp.one_mul] using h
  have h2step := orbitStep_sound hs2 L2 ⟨i2, hi2⟩ 0
  have h2f' : (gpow g2 L2).f ⟨i2, hi2⟩ = ⟨i2, hi2⟩ := by rw [h2step] at h2f; exact Fin.ext h2f
  have h2v' : (gpow g2 L2).v ⟨i2, hi2⟩ ≠ 0 := by rw [h2step] at h2v; simpa using h2v
  have ho2 : HasOrder g2 .infty := zperm_hasOrder_infty g2 L2 ⟨i2, hi2⟩ _ h2v' h2f' rfl
  have ho1' := checkExactOrder_sound hs1 hp ho1
  have hWf : ∀ i, (gpow (evalSteps g1 g2 w) m).f i = i := by
    have h := checkPermPowId_sound (RawZP.evalSteps_valid hs1 hs2 w) hWmid
    rwa [RawZP.evalSteps_toZPerm] at h
  have hComm' := checkLiftCommNe_sound hs1 (RawZP.evalSteps_valid hs1 hs2 (flipSteps w)) hi0 hcomm
  rw [RawZP.evalSteps_toZPerm hs1 hs2] at hComm'
  exact ⟨{
    G := GenSubgroup g1 g2
    grp := instGrpGenSubgroup g1 g2
    s1 := ⟨g1, InSubgroup2.gen1⟩
    s2 := ⟨g2, InSubgroup2.gen2⟩
    gen := genSubgroup_isGeneratedBy g1 g2
    ord1 := genSubgroup_hasOrder ⟨g1, InSubgroup2.gen1⟩ (.fin p hp) ho1'
    ord2 := genSubgroup_hasOrder ⟨g2, InSubgroup2.gen2⟩ .infty ho2
    halfTurn := Subtype.ext hht
    chiral := chiral_of_lift_commutator hht w m ⟨i0, hi0⟩ hWf hComm'
    inf := genSubgroup_isInfinite_of_shift ⟨g2, InSubgroup2.gen2⟩ L2 ⟨i2, hi2⟩ _ h2v' h2f' rfl
    inter := genSubgroup_intersection (fin_inf_intersection (by omega) ho1'.1 ho2)
  }⟩

/-- Master computable checker for `(∞, ∞)` via Lift Lemma + Fixed-Point Intersection! -/
def checkInfInfLift (k i1 L1 i2 L2 ifix m i0 : Nat) (w : List WordStep) (s1 s2 : RawZP) : Bool :=
  s1.valid k && s2.valid k &&
  i1 < k && (let p1 := orbitStep s1 i1 0 L1; p1.1 == i1 && p1.2 != 0) &&
  i2 < k && (let p2 := orbitStep s2 i2 0 L2; p2.1 == i2 && p2.2 != 0) &&
  ifix < k && getNat s2.f ifix == ifix && getInt s2.v ifix == 0 &&
  (let pf := orbitStep s1 ifix 0 L1; pf.1 == ifix && pf.2 != 0) &&
  checkPowOne k (RawZP.mul k s1 s2) 2 &&
  checkPermPowId k (RawZP.evalSteps k s1 s2 w) m &&
  i0 < k &&
  checkLiftCommNe k s1 (RawZP.evalSteps k s1 s2 (flipSteps w)) m i0

theorem checkInfInfLift_sound {k i1 L1 i2 L2 ifix m i0 : Nat}
    (w : List WordStep) (s1 s2 : RawZP)
    (hc : checkInfInfLift k i1 L1 i2 L2 ifix m i0 w s1 s2 = true) :
    Nonempty (InfiniteChiralPolyhedron .infty .infty) := by
  unfold checkInfInfLift at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hc
  rcases hc with ⟨hs1, hs2, hi1, h1f, h1v, hi2, h2f, h2v, hifix, h2fixf, h2fixv, h1fixf, h1fixv, ht2, hWmid, hi0, hcomm⟩
  let g1 := s1.toZPerm k hs1
  let g2 := s2.toZPerm k hs2
  have hht : (g1 ⋆ g2) ⋆ (g1 ⋆ g2) = Grp.one := by
    have h := checkPowOne_sound (RawZP.mul_valid hs1 hs2) ht2
    rw [RawZP.mul_toZPerm] at h
    simpa [gpow, Grp.one_mul] using h
  have h1step := orbitStep_sound hs1 L1 ⟨i1, hi1⟩ 0
  have h1f' : (gpow g1 L1).f ⟨i1, hi1⟩ = ⟨i1, hi1⟩ := by rw [h1step] at h1f; exact Fin.ext h1f
  have h1v' : (gpow g1 L1).v ⟨i1, hi1⟩ ≠ 0 := by rw [h1step] at h1v; simpa using h1v
  have h2step := orbitStep_sound hs2 L2 ⟨i2, hi2⟩ 0
  have h2f' : (gpow g2 L2).f ⟨i2, hi2⟩ = ⟨i2, hi2⟩ := by rw [h2step] at h2f; exact Fin.ext h2f
  have h2v' : (gpow g2 L2).v ⟨i2, hi2⟩ ≠ 0 := by rw [h2step] at h2v; simpa using h2v
  have hfstep := orbitStep_sound hs1 L1 ⟨ifix, hifix⟩ 0
  have h1fixf' : (gpow g1 L1).f ⟨ifix, hifix⟩ = ⟨ifix, hifix⟩ := by rw [hfstep] at h1fixf; exact Fin.ext h1fixf
  have h1fixv' : (gpow g1 L1).v ⟨ifix, hifix⟩ ≠ 0 := by rw [hfstep] at h1fixv; simpa using h1fixv
  have hWf : ∀ i, (gpow (evalSteps g1 g2 w) m).f i = i := by
    have h := checkPermPowId_sound (RawZP.evalSteps_valid hs1 hs2 w) hWmid
    rwa [RawZP.evalSteps_toZPerm] at h
  have hComm' := checkLiftCommNe_sound hs1 (RawZP.evalSteps_valid hs1 hs2 (flipSteps w)) hi0 hcomm
  rw [RawZP.evalSteps_toZPerm hs1 hs2] at hComm'
  exact ⟨{
    G := GenSubgroup g1 g2
    grp := instGrpGenSubgroup g1 g2
    s1 := ⟨g1, InSubgroup2.gen1⟩
    s2 := ⟨g2, InSubgroup2.gen2⟩
    gen := genSubgroup_isGeneratedBy g1 g2
    ord1 := genSubgroup_hasOrder ⟨g1, InSubgroup2.gen1⟩ .infty (zperm_hasOrder_infty g1 L1 ⟨i1, hi1⟩ _ h1v' h1f' rfl)
    ord2 := genSubgroup_hasOrder ⟨g2, InSubgroup2.gen2⟩ .infty (zperm_hasOrder_infty g2 L2 ⟨i2, hi2⟩ _ h2v' h2f' rfl)
    halfTurn := Subtype.ext hht
    chiral := chiral_of_lift_commutator hht w m ⟨i0, hi0⟩ hWf hComm'
    inf := genSubgroup_isInfinite_of_shift ⟨g2, InSubgroup2.gen2⟩ L2 ⟨i2, hi2⟩ _ h2v' h2f' rfl
    inter := genSubgroup_intersection (fixed_point_intersection ⟨ifix, hifix⟩ L1 _ h1fixv' (Fin.ext h2fixf) h2fixv h1fixf' rfl)
  }⟩

/-- Master computable checker for `(3, 7)` (or any finite `(p, q)` via Lift Lemma + 2-Bridge Intersection!). -/
def checkFiniteLift (k p q x1 x2 c0 j2 iU LU m i0 : Nat)
    (w u : List WordStep) (s1 s2 : RawZP) : Bool :=
  s1.valid k && s2.valid k &&
  checkExactOrder k s1 p x1 &&
  checkExactOrder k s2 q x2 &&
  checkPowOne k (RawZP.mul k s1 s2) 2 &&
  checkTwoBridge k q c0 j2 s1 s2 &&
  checkPermPowId k (RawZP.evalSteps k s1 s2 w) m &&
  i0 < k &&
  checkLiftCommNe k s1 (RawZP.evalSteps k s1 s2 (flipSteps w)) m i0 &&
  iU < k &&
  (let pU := orbitStep (RawZP.evalSteps k s1 s2 u) iU 0 LU; pU.1 == iU && pU.2 != 0)

theorem checkFiniteLift_sound {k p q x1 x2 c0 j2 iU LU m i0 : Nat}
    (hp : p ≥ 3) (hq : q ≥ 3) (w u : List WordStep) (s1 s2 : RawZP)
    (hc : checkFiniteLift k p q x1 x2 c0 j2 iU LU m i0 w u s1 s2 = true) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q hq)) := by
  unfold checkFiniteLift at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hc
  rcases hc with ⟨hs1, hs2, ho1, ho2, ht2, hinter, hWmid, hi0, hcomm, hiU, hUf, hUv⟩
  let g1 := s1.toZPerm k hs1
  let g2 := s2.toZPerm k hs2
  have hht : (g1 ⋆ g2) ⋆ (g1 ⋆ g2) = Grp.one := by
    have h := checkPowOne_sound (RawZP.mul_valid hs1 hs2) ht2
    rw [RawZP.mul_toZPerm] at h
    simpa [gpow, Grp.one_mul] using h
  have hWf : ∀ i, (gpow (evalSteps g1 g2 w) m).f i = i := by
    have h := checkPermPowId_sound (RawZP.evalSteps_valid hs1 hs2 w) hWmid
    rwa [RawZP.evalSteps_toZPerm] at h
  have hComm' := checkLiftCommNe_sound hs1 (RawZP.evalSteps_valid hs1 hs2 (flipSteps w)) hi0 hcomm
  rw [RawZP.evalSteps_toZPerm hs1 hs2] at hComm'
  have hUstep := orbitStep_sound (RawZP.evalSteps_valid hs1 hs2 u) LU ⟨iU, hiU⟩ 0
  rw [RawZP.evalSteps_toZPerm] at hUstep
  have hUf' : (gpow (evalSteps g1 g2 u) LU).f ⟨iU, hiU⟩ = ⟨iU, hiU⟩ := by rw [hUstep] at hUf; exact Fin.ext hUf
  have hUv' : (gpow (evalSteps g1 g2 u) LU).v ⟨iU, hiU⟩ ≠ 0 := by rw [hUstep] at hUv; simpa using hUv
  exact ⟨{
    G := GenSubgroup g1 g2
    grp := instGrpGenSubgroup g1 g2
    s1 := ⟨g1, InSubgroup2.gen1⟩
    s2 := ⟨g2, InSubgroup2.gen2⟩
    gen := genSubgroup_isGeneratedBy g1 g2
    ord1 := genSubgroup_hasOrder ⟨g1, InSubgroup2.gen1⟩ (.fin p hp) (checkExactOrder_sound hs1 hp ho1)
    ord2 := genSubgroup_hasOrder ⟨g2, InSubgroup2.gen2⟩ (.fin q hq) (checkExactOrder_sound hs2 hq ho2)
    halfTurn := Subtype.ext hht
    chiral := chiral_of_lift_commutator hht w m ⟨i0, hi0⟩ hWf hComm'
    inf := genSubgroup_isInfinite_of_shift ⟨evalSteps g1 g2 u, evalSteps_inSubgroup g1 g2 u⟩
      LU ⟨iU, hiU⟩ _ hUv' hUf' rfl
    inter := genSubgroup_intersection (checkTwoBridge_sound hs1 hs2 hq hinter)
  }⟩

end FiniteWitnessCheckers

/-! ## Section 4: Universal Isolated-Core Growth Engine & Symbolic 6-Pair Family -/

section IsolatedCoreEngine

/-- Evaluate the first `j` steps of `w` on `x` (returning the vertex and accumulated voltage). -/
def traceWord {k : Nat} (s1 s2 : ZPerm k) : List WordStep → Fin k → Fin k × Int
  | [], x => (x, 0)
  | s :: rest, x =>
    let g := evalStep s1 s2 s
    let (y, vy) := traceWord s1 s2 rest (g.f x)
    (y, g.v x + vy)

theorem traceWord_eq_evalSteps {k : Nat} (s1 s2 : ZPerm k) (w : List WordStep) :
    ∀ x : Fin k, traceWord s1 s2 w x = ((evalSteps s1 s2 w).f x, (evalSteps s1 s2 w).v x) := by
  have haux : ∀ (w : List WordStep) (acc : ZPerm k) (x : Fin k),
      let (y, vy) := traceWord s1 s2 w (acc.f x)
      (y, acc.v x + vy) = ((evalStepsAux s1 s2 acc w).f x, (evalStepsAux s1 s2 acc w).v x) := by
    intro w
    induction w with
    | nil =>
      intro acc x
      simp only [traceWord, evalStepsAux, Int.add_zero]
    | cons s rest ih =>
      intro acc x
      simp only [traceWord, evalStepsAux]
      have h1 := ih (evalStep s1 s2 s ⋆ acc) x
      simp only [zperm_mul_f, zperm_mul_v] at h1
      have h2 : acc.v x + ((evalStep s1 s2 s).v (acc.f x) + (traceWord s1 s2 rest ((evalStep s1 s2 s).f (acc.f x))).2) =
                acc.v x + (evalStep s1 s2 s).v (acc.f x) + (traceWord s1 s2 rest ((evalStep s1 s2 s).f (acc.f x))).2 := by
        omega
      rw [← h1]
      apply Prod.ext
      · rfl
      · exact h2
  intro x
  have h := haux w Grp.one x
  simpa only [evalSteps, zperm_one_f, zperm_one_v, Int.zero_add] using h

/-- Predicate: starting at `x`, the word `w` hits a nonzero `s2`-voltage at some step. -/
def ReachesSupp {k : Nat} (s1 s2 : ZPerm k) : List WordStep → Fin k → Prop
  | [], _ => False
  | s :: rest, x =>
    (match s with
     | .b => s2.v x ≠ 0
     | .ib => s2.v (s2.fInv x) ≠ 0
     | _ => False) ∨
    ReachesSupp s1 s2 rest ((evalStep s1 s2 s).f x)

/-- If `¬ ReachesSupp s1 s2 w x`, then `traceWord s1 s2 w x` has voltage `0` (assuming `s1.v = 0`). -/
theorem traceWord_v_zero_of_not_reaches {k : Nat} {s1 s2 : ZPerm k}
    (hv1 : ∀ i, s1.v i = 0) (w : List WordStep) :
    ∀ x, ¬ ReachesSupp s1 s2 w x → (traceWord s1 s2 w x).2 = 0 := by
  induction w with
  | nil => intro x _; rfl
  | cons s rest ih =>
    intro x hnr
    simp only [ReachesSupp, not_or] at hnr
    have hrest := ih ((evalStep s1 s2 s).f x) hnr.2
    simp only [traceWord]
    have hstep0 : (evalStep s1 s2 s).v x = 0 := by
      cases s with
      | a => exact hv1 x
      | ia => change -s1.v (s1.fInv x) = 0; rw [hv1]; omega
      | b => exact Classical.byContradiction hnr.1
      | ib =>
        change -s2.v (s2.fInv x) = 0
        have h0 : s2.v (s2.fInv x) = 0 := Classical.byContradiction hnr.1
        rw [h0]; omega
    rw [hstep0, hrest]; omega

/-- Predicate: every `b`-step and `ib`-step of `w` from `x` stays inside `(bad_b, bad_ib)`. -/
def WordStaysIn {k : Nat} (s1 s2 : ZPerm k) (bad_b bad_ib : Fin k → Prop) : List WordStep → Fin k → Prop
  | [], _ => True
  | s :: rest, x =>
    (match s with
     | .b => bad_b x
     | .ib => bad_ib x
     | _ => True) ∧
    WordStaysIn s1 s2 bad_b bad_ib rest ((evalStep s1 s2 s).f x)

/-- Predicate: backward cone of `supp(s2.v)` under `w` is contained in `(bad_b, bad_ib)`. -/
def BackwardConeIn {k : Nat} (s1 s2 : ZPerm k) (bad_b bad_ib : Fin k → Prop) : List WordStep → Prop
  | [] => True
  | s :: rest =>
    (∀ x, ReachesSupp s1 s2 (s :: rest) x →
      match s with
      | .b => bad_b x
      | .ib => bad_ib x
      | _ => True) ∧
    BackwardConeIn s1 s2 bad_b bad_ib rest

/-- Pigeonhole principle: no injection `Fin (k + 1) → Fin k`. -/
theorem fin_no_inj_succ : ∀ (k : Nat) (f : Fin (k + 1) → Fin k), ¬ Function.Injective f := by
  intro k
  induction k with
  | zero => intro f _; exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ k ih =>
    intro f hf
    by_cases hex : ∃ a : Fin (k + 2), (f a).val = k
    · rcases hex with ⟨a0, ha0⟩
      let f' : Fin (k + 1) → Fin k := fun b =>
        let idx : Fin (k + 2) := if h : b.val < a0.val then ⟨b.val, by omega⟩ else ⟨b.val + 1, by omega⟩
        have hne : (f idx).val ≠ k := by
          intro heq
          have hidx : idx = a0 := hf (Fin.ext (by omega))
          by_cases hlt : b.val < a0.val
          · simp [idx, hlt] at hidx; have hv := congrArg Fin.val hidx; dsimp only at hv; omega
          · simp [idx, hlt] at hidx; have hv := congrArg Fin.val hidx; dsimp only at hv; omega
        ⟨(f idx).val, by have := (f idx).isLt; omega⟩
      apply ih f'
      intro b1 b2 hab
      have hval := congrArg Fin.val hab
      dsimp only [f'] at hval
      have heq := hf (Fin.ext hval)
      have hv := congrArg Fin.val heq
      by_cases h1 : b1.val < a0.val <;> by_cases h2 : b2.val < a0.val <;>
        simp [h1, h2] at hv <;> exact Fin.ext (by omega)
    · let f' : Fin (k + 1) → Fin k := fun b =>
        have hne : (f ⟨b.val, by omega⟩).val ≠ k := fun h => hex ⟨⟨b.val, by omega⟩, h⟩
        ⟨(f ⟨b.val, by omega⟩).val, by have := (f ⟨b.val, by omega⟩).isLt; omega⟩
      apply ih f'
      intro b1 b2 hab
      have hval := congrArg Fin.val hab
      have heq := hf (Fin.ext hval)
      have hv : b1.val = b2.val := Fin.mk.inj heq
      exact Fin.ext hv

/-- Every permutation `f` of `Fin k` satisfies `f^(k!) = id`. -/
theorem zperm_fin_perm_pow_fact {k : Nat} (g : ZPerm k) :
    ∀ x : Fin k, (gpow g (natFact k)).f x = x := by
  intro x
  -- By pigeonhole on Fin (k + 1) -> Fin k, ∃ i < j ≤ k with g^i(x) = g^j(x)
  have hcol : ∃ i j : Nat, i < j ∧ j ≤ k ∧ (gpow g i).f x = (gpow g j).f x := by
    apply Classical.byContradiction
    intro hno
    have hinj : ∀ a b : Fin (k + 1), (gpow g a.val).f x = (gpow g b.val).f x → a = b := by
      intro a b hab
      apply Fin.ext
      by_cases hlt : a.val < b.val
      · exact False.elim (hno ⟨a.val, b.val, hlt, by omega, hab⟩)
      · by_cases hgt : b.val < a.val
        · exact False.elim (hno ⟨b.val, a.val, hgt, by omega, hab.symm⟩)
        · omega
    exact fin_no_inj_succ k (fun a => (gpow g a.val).f x) hinj
  rcases hcol with ⟨i, j, hij, hjk, heq⟩
  -- Cancel g^i from the left: g^(j - i).f x = x!
  have hret : (gpow g (j - i)).f x = x := by
    have h1 : (gpow g j).f x = (gpow g i).f ((gpow g (j - i)).f x) := by
      have hj : j = i + (j - i) := by omega
      calc (gpow g j).f x = (gpow g (i + (j - i))).f x := by rw [← hj]
        _ = (gpow g i ⋆ gpow g (j - i)).f x := by rw [gpow_add]
        _ = (gpow g i).f ((gpow g (j - i)).f x) := rfl
    rw [← heq] at h1
    have h2 := congrArg (gpow g i).fInv h1
    rw [(gpow g i).left_inv, (gpow g i).left_inv] at h2
    exact h2.symm
  have hdvd : (j - i) ∣ natFact k := nat_dvd_natFact (by omega) (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hfix : ∀ n, (gpow (gpow g (j - i)) n).f x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (gpow (gpow g (j - i)) n).f ((gpow g (j - i)).f x) = x
      rw [hret, ih]
  rw [hq, gpow_mul]
  exact hfix q

/-- An `IsolatedState p` packages a `ZPerm k` voltage graph with two `s2`-cycles `c0, c1`
    (of lengths `q0, q1 ≥ 3`) covering all vertices, plus chirality isolation sets
    `(S_set, bad_b, bad_ib)` enabling arbitrary `1`-block and `p`-block insertions! -/
structure IsolatedState (p : Nat) (hp : p ≥ 3) where
  k : Nat
  s1 : ZPerm k
  s2 : ZPerm k
  t : Fin k → Fin k
  t_invol : ∀ i, t (t i) = i
  s1_v0 : ∀ i, s1.v i = 0
  s1_mul_s2_f : ∀ i, s1.f (s2.f i) = t i
  vt_skew : ∀ i, s2.v (t i) = -s2.v i
  s1_ord : HasOrder s1 (.fin p hp)
  q0 : Nat
  q1 : Nat
  hq0 : q0 ≥ 3
  hq1 : q1 ≥ 3
  c0 : Nat → Fin k
  c1 : Nat → Fin k
  c0_step : ∀ n, s2.f (c0 n) = c0 (n + 1)
  c1_step : ∀ n, s2.f (c1 n) = c1 (n + 1)
  c0_per : ∀ n, c0 (n + q0) = c0 n
  c1_per : ∀ n, c1 (n + q1) = c1 n
  c0_inj : ∀ a b, a < q0 → b < q0 → c0 a = c0 b → a = b
  c1_inj : ∀ a b, a < q1 → b < q1 → c1 a = c1 b → a = b
  c0_c1_disj : ∀ a b, c0 a ≠ c1 b
  cover : ∀ x : Fin k, (∃ a, a < q0 ∧ c0 a = x) ∨ (∃ b, b < q1 ∧ c1 b = x)
  -- 2-bridge on c0 (at j1 < j2 < q0) and zero-sum on c1:
  j1 : Nat
  j2 : Nat
  hj1 : j1 < j2
  hj2 : j2 < q0
  c0_vj1 : s2.v (c0 j1) = 1
  c0_vj2 : s2.v (c0 j2) = -1
  c0_vother : ∀ n, n < q0 → n ≠ j1 → n ≠ j2 → s2.v (c0 n) = 0
  c1_vsum : cycleWindowSum s2.v c1 0 q1 = 0
  -- Chirality isolation data for word w:
  w : List WordStep
  S_set : Fin k → Prop
  m_S : Nat
  hm_S : m_S ≥ 1
  S_inv : ∀ x, S_set x ↔ S_set ((evalSteps s1 s2 w).f x)
  S_fin : ∀ x, S_set x →
    (gpow (evalSteps s1 s2 w) m_S).f x = x ∧ (gpow (evalSteps s1 s2 w) m_S).v x = 0
  bad_b : Fin k → Prop
  bad_ib : Fin k → Prop
  supp_in_bad : ∀ u, s2.v u ≠ 0 → bad_b u ∧ bad_ib (s2.f u)
  reaches_in_S : ∀ x, ReachesSupp s1 s2 w x → S_set x
  S_stays : ∀ x, S_set x → WordStaysIn s1 s2 bad_b bad_ib w x
  bcone : BackwardConeIn s1 s2 bad_b bad_ib w
  -- Infinite Wr-cycle:
  iWr : Fin k
  LWr : Nat
  dWr : Int
  hdWr : dWr ≠ 0
  hWr_f : (gpow (evalSteps s1 s2 (flipSteps w)) LWr).f iWr = iWr
  hWr_v : (gpow (evalSteps s1 s2 (flipSteps w)) LWr).v iWr = dWr
  Wr_stays : ∀ r, r < LWr →
    WordStaysIn s1 s2 bad_b bad_ib (flipSteps w) ((gpow (evalSteps s1 s2 (flipSteps w)) r).f iWr)

/-- Any `IsolatedState p` with `q0 = q1 = q` yields an `InfiniteChiralPolyhedron {p, q}`! -/
theorem IsolatedState.toPolyhedron {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (heq : S.q0 = S.q1) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin S.q0 S.hq0)) := by
  have hht : (S.s1 ⋆ S.s2) ⋆ (S.s1 ⋆ S.s2) = Grp.one := by
    apply ZPerm.ext
    · intro i
      change S.s1.f (S.s2.f (S.s1.f (S.s2.f i))) = i
      rw [S.s1_mul_s2_f, S.s1_mul_s2_f, S.t_invol]
    · intro i
      change (S.s2.v i + S.s1.v (S.s2.f i)) + (S.s2.v (S.s1.f (S.s2.f i)) + S.s1.v (S.s2.f (S.s1.f (S.s2.f i)))) = 0
      rw [S.s1_v0, S.s1_v0, S.s1_mul_s2_f, S.vt_skew]; omega
  -- Helper: cycleWindowSum on a periodic cycle shifted by j equals cycleWindowSum from 0
  have hper_sum : ∀ (c : Nat → Fin S.k) (q : Nat),
      (∀ n, S.s2.f (c n) = c (n + 1)) → (∀ n, c (n + q) = c n) →
      cycleWindowSum S.s2.v c 0 q = 0 →
      ∀ j, cycleWindowSum S.s2.v c j q = 0 := by
    intro c q hst hper h0 j
    induction j with
    | zero => exact h0
    | succ j ih =>
      have h1 : S.s2.v (c j) + cycleWindowSum S.s2.v c (j + 1) q =
                cycleWindowSum S.s2.v c j q + S.s2.v (c (j + q)) := by
        have hstep := (zperm_gpow_cycle_v S.s2 c hst q (j + 1)).2
        have hstep0 := (zperm_gpow_cycle_v S.s2 c hst q j).2
        have hcomm : gpow S.s2 (q + 1) = S.s2 ⋆ gpow S.s2 q := by
          calc gpow S.s2 (q + 1) = gpow S.s2 (1 + q) := by rw [Nat.add_comm]
            _ = gpow S.s2 1 ⋆ gpow S.s2 q := gpow_add S.s2 1 q
            _ = S.s2 ⋆ gpow S.s2 q := by rw [gpow_one]
        have hv_eq := congrArg (fun g => g.v (c j)) hcomm
        have hL : (gpow S.s2 (q + 1)).v (c j) = S.s2.v (c j) + (gpow S.s2 q).v (c (j + 1)) := by
          change S.s2.v (c j) + (gpow S.s2 q).v (S.s2.f (c j)) = _
          rw [hst j]
        have hR : (S.s2 ⋆ gpow S.s2 q).v (c j) = (gpow S.s2 q).v (c j) + S.s2.v (c (j + q)) := by
          change (gpow S.s2 q).v (c j) + S.s2.v ((gpow S.s2 q).f (c j)) = _
          rw [(zperm_gpow_cycle_v S.s2 c hst q j).1]
        rw [hL, hR, hstep, hstep0] at hv_eq
        exact hv_eq
      rw [hper j, ih] at h1; omega
  have hc0_vsum : cycleWindowSum S.s2.v S.c0 0 S.q0 = 0 := by
    have haux : ∀ m, m ≤ S.q0 →
        cycleWindowSum S.s2.v S.c0 0 m =
        (if S.j1 < m then (1 : Int) else 0) + (if S.j2 < m then (-1 : Int) else 0) := by
      intro m hm
      induction m with
      | zero => simp [cycleWindowSum]
      | succ m ih =>
        simp only [cycleWindowSum, ih (by omega), Nat.zero_add]
        have hj12 := S.hj1
        by_cases h1 : m = S.j1
        · rw [h1, S.c0_vj1]
          have hne1 : ¬ (S.j1 < S.j1) := by omega
          have hlt1 : S.j1 < S.j1 + 1 := by omega
          have hj2a : ¬ (S.j2 < S.j1) := by omega
          have hj2b : ¬ (S.j2 < S.j1 + 1) := by omega
          simp [hne1, hlt1, hj2a, hj2b]
        · by_cases h2 : m = S.j2
          · rw [h2, S.c0_vj2]
            have hj1a : S.j1 < S.j2 := hj12
            have hj1b : S.j1 < S.j2 + 1 := by omega
            have hne2 : ¬ (S.j2 < S.j2) := by omega
            have hlt2 : S.j2 < S.j2 + 1 := by omega
            simp [hj1a, hj1b, hne2, hlt2]
          · rw [S.c0_vother m (by omega) h1 h2]
            have h1iff : (S.j1 < m) ↔ (S.j1 < m + 1) := by omega
            have h2iff : (S.j2 < m) ↔ (S.j2 < m + 1) := by omega
            simp only [h1iff, h2iff]; omega
    have h := haux S.q0 (Nat.le_refl S.q0)
    have h1 : S.j1 < S.q0 := Nat.lt_trans S.hj1 S.hj2
    have h2 : S.j2 < S.q0 := S.hj2
    simp [h1, h2] at h; exact h
  have hs2_q0 : gpow S.s2 S.q0 = Grp.one := by
    apply ZPerm.ext
    · intro x
      rcases S.cover x with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
      · rw [(zperm_gpow_cycle_v S.s2 S.c0 S.c0_step S.q0 a).1, S.c0_per]; rfl
      · rw [heq, (zperm_gpow_cycle_v S.s2 S.c1 S.c1_step S.q1 b).1, S.c1_per]; rfl
    · intro x
      rcases S.cover x with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
      · rw [(zperm_gpow_cycle_v S.s2 S.c0 S.c0_step S.q0 a).2]
        exact hper_sum S.c0 S.q0 S.c0_step S.c0_per hc0_vsum a
      · rw [heq, (zperm_gpow_cycle_v S.s2 S.c1 S.c1_step S.q1 b).2]
        exact hper_sum S.c1 S.q1 S.c1_step S.c1_per S.c1_vsum b
  have hs2_ord : HasOrder S.s2 (.fin S.q0 S.hq0) := by
    refine ⟨hs2_q0, ?_⟩
    intro m hm1 hm2 heq_m
    have h1 := congrArg (fun g => g.f (S.c0 0)) heq_m
    rw [(zperm_gpow_cycle_v S.s2 S.c0 S.c0_step m 0).1, Nat.zero_add, zperm_one_f] at h1
    have h2 := S.c0_inj m 0 hm2 (by omega) h1
    omega
  -- W^(m_S * natFact k) = 1!
  let W := evalSteps S.s1 S.s2 S.w
  let M := S.m_S * natFact S.k
  have hM_pos : M ≥ 1 := Nat.mul_pos S.hm_S (natFact_pos S.k)
  have hWM : gpow W M = Grp.one := by
    apply ZPerm.ext
    · intro x
      by_cases hx : S.S_set x
      · have hfix := (zperm_gpow_fix (gpow W S.m_S) x 0 (S.S_fin x hx).1 (S.S_fin x hx).2 (natFact S.k)).1
        rwa [← gpow_mul] at hfix
      · have h1 : (gpow W (natFact S.k)).f x = x := zperm_fin_perm_pow_fact W x
        have hfix : ∀ n, (gpow (gpow W (natFact S.k)) n).f x = x := by
          intro n; induction n with
          | zero => rfl
          | succ n ih => change (gpow (gpow W (natFact S.k)) n).f ((gpow W (natFact S.k)).f x) = x; rw [h1, ih]
        rw [show M = natFact S.k * S.m_S from Nat.mul_comm _ _, gpow_mul]
        exact hfix S.m_S
    · intro x
      by_cases hx : S.S_set x
      · have hfix := (zperm_gpow_fix (gpow W S.m_S) x 0 (S.S_fin x hx).1 (S.S_fin x hx).2 (natFact S.k)).2
        rw [← gpow_mul] at hfix; rw [hfix, zperm_one_v]; omega
      · -- For x ∉ S_set, every iterate W^n x is outside S_set, hence has W.v = 0!
        have hout : ∀ n, ¬ S.S_set ((gpow W n).f x) := by
          intro n; induction n with
          | zero => exact hx
          | succ n ih =>
            have hcomm : gpow W (n + 1) = W ⋆ gpow W n := by
              rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
            rw [hcomm, zperm_mul_f]
            intro hmem
            exact ih ((S.S_inv _).mpr hmem)
        have hv0 : ∀ n, (gpow W n).v x = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            have hcomm : gpow W (n + 1) = W ⋆ gpow W n := by
              rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
            rw [hcomm, zperm_mul_v, ih, Int.zero_add]
            have hnr : ¬ ReachesSupp S.s1 S.s2 S.w ((gpow W n).f x) :=
              fun hr => hout n (S.reaches_in_S _ hr)
            have ht := traceWord_v_zero_of_not_reaches S.s1_v0 S.w ((gpow W n).f x) hnr
            rwa [traceWord_eq_evalSteps] at ht
        exact hv0 M
  exact ⟨{
    G := GenSubgroup S.s1 S.s2
    grp := instGrpGenSubgroup S.s1 S.s2
    s1 := ⟨S.s1, InSubgroup2.gen1⟩
    s2 := ⟨S.s2, InSubgroup2.gen2⟩
    gen := genSubgroup_isGeneratedBy S.s1 S.s2
    ord1 := genSubgroup_hasOrder ⟨S.s1, InSubgroup2.gen1⟩ (.fin p hp) S.s1_ord
    ord2 := genSubgroup_hasOrder ⟨S.s2, InSubgroup2.gen2⟩ (.fin S.q0 S.hq0) hs2_ord
    halfTurn := Subtype.ext hht
    chiral := chiral_of_finite_vs_infinite hht S.w M S.LWr S.iWr S.dWr hM_pos S.hdWr hWM S.hWr_f S.hWr_v
    inf := genSubgroup_isInfinite_of_shift ⟨evalSteps S.s1 S.s2 (flipSteps S.w), evalSteps_inSubgroup _ _ _⟩
      S.LWr S.iWr S.dWr S.hdWr S.hWr_f S.hWr_v
    inter := genSubgroup_intersection
      (two_bridge_intersection S.hq0 S.s1_v0 hs2_q0 S.c0 S.c0_per S.c0_step
        S.j1 S.j2 S.hj1 S.hj2 S.c0_vj1 S.c0_vj2 S.c0_vother)
  }⟩

/-- Safe fixed point predicate for an `IsolatedState`. -/
def IsolatedState.IsSafe {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp) (a : Fin S.k) : Prop :=
  S.t a = a ∧ ¬ S.bad_b a ∧ ¬ S.bad_ib (S.s2.f a)

/-- Helper: embed `Fin k` into `Fin (k + d)`. -/
def embedFin {k d : Nat} (x : Fin k) : Fin (k + d) := ⟨x.val, by omega⟩

theorem embedFin_inj {k d : Nat} {x y : Fin k} (h : (embedFin x : Fin (k + d)) = embedFin y) : x = y :=
  Fin.ext (Fin.mk.inj h)

/-- Construct the extended `(s1', s2', t')` on `Fin (k + d)` by splicing a `d`-block after `a`. -/
def spliceS1 {k : Nat} (s1 : ZPerm k) (d : Nat) (hd : d ≥ 1) : ZPerm (k + d) where
  f := fun x =>
    if hx : x.val < k then embedFin (s1.f ⟨x.val, hx⟩)
    else if x.val = k then ⟨k + d - 1, by omega⟩
    else ⟨x.val - 1, by have := x.isLt; omega⟩
  fInv := fun x =>
    if hx : x.val < k then embedFin (s1.fInv ⟨x.val, hx⟩)
    else if hxe : x.val = k + d - 1 then ⟨k, by omega⟩
    else ⟨x.val + 1, by have := x.isLt; omega⟩
  left_inv := fun x => by
    apply Fin.ext
    by_cases hx : x.val < k
    · have hlt : (s1.f ⟨x.val, hx⟩).val < k := (s1.f ⟨x.val, hx⟩).isLt
      simp [hx, embedFin, hlt, s1.left_inv]
    · by_cases hxk : x.val = k
      · simp [hxk, show ¬ (k + d - 1 < k) by omega]
      · have hxlt := x.isLt
        have h1 : ¬ (x.val - 1 < k) := by omega
        have h2 : ¬ (x.val - 1 = k + d - 1) := by omega
        simp [hx, hxk, h1, h2]; omega
  right_inv := fun x => by
    apply Fin.ext
    by_cases hx : x.val < k
    · have hlt : (s1.fInv ⟨x.val, hx⟩).val < k := (s1.fInv ⟨x.val, hx⟩).isLt
      simp [hx, embedFin, hlt, s1.right_inv]
    · by_cases hxe : x.val = k + d - 1
      · simp [hxe, show ¬ (k + d - 1 < k) by omega, show ¬ (k < k) by omega]
      · have hxlt := x.isLt
        have h1 : ¬ (x.val + 1 < k) := by omega
        have h2 : ¬ (x.val + 1 = k) := by omega
        simp [hx, hxe, h1, h2]
  v := fun _ => 0

def spliceS2 {k : Nat} (s2 : ZPerm k) (a : Fin k) (d : Nat) (hd : d ≥ 1) : ZPerm (k + d) where
  f := fun x =>
    if hx : x.val < k then
      if x.val = a.val then ⟨k, by omega⟩ else embedFin (s2.f ⟨x.val, hx⟩)
    else if hlt : x.val + 1 < k + d then ⟨x.val + 1, hlt⟩
    else embedFin (s2.f a)
  fInv := fun x =>
    if hx : x.val < k then
      if x.val = (s2.f a).val then ⟨k + d - 1, by omega⟩ else embedFin (s2.fInv ⟨x.val, hx⟩)
    else if x.val = k then embedFin a
    else ⟨x.val - 1, by omega⟩
  left_inv := fun x => by
    apply Fin.ext
    by_cases hx : x.val < k
    · by_cases hxa : x.val = a.val
      · simp [hxa, show ¬ (k < k) by omega, embedFin]
      · have hne : (s2.f ⟨x.val, hx⟩).val ≠ (s2.f a).val := by
          intro heq
          have := congrArg s2.fInv (Fin.ext heq)
          rw [s2.left_inv, s2.left_inv] at this
          exact hxa (congrArg Fin.val this)
        have hlt : (s2.f ⟨x.val, hx⟩).val < k := (s2.f ⟨x.val, hx⟩).isLt
        simp [hx, hxa, embedFin, hlt, hne, s2.left_inv]
    · by_cases hlt : x.val + 1 < k + d
      · have h1 : ¬ (x.val + 1 < k) := by omega
        have h2 : ¬ (x.val + 1 = k) := by omega
        simp [hx, hlt, h1, h2]
      · have hlt2 : (s2.f a).val < k := (s2.f a).isLt
        simp [hx, hlt, embedFin, hlt2]; omega
  right_inv := fun x => by
    apply Fin.ext
    by_cases hx : x.val < k
    · by_cases hxs : x.val = (s2.f a).val
      · simp [hxs, show ¬ (k + d - 1 < k) by omega, show ¬ (k + d - 1 + 1 < k + d) by omega, embedFin]
      · have hne : (s2.fInv ⟨x.val, hx⟩).val ≠ a.val := by
          intro heq
          have := congrArg s2.f (Fin.ext heq)
          rw [s2.right_inv] at this
          exact hxs (congrArg Fin.val this)
        have hlt : (s2.fInv ⟨x.val, hx⟩).val < k := (s2.fInv ⟨x.val, hx⟩).isLt
        simp [hx, hxs, embedFin, hlt, hne, s2.right_inv]
    · by_cases hxk : x.val = k
      · simp [hxk, embedFin, a.isLt]
      · have h1 : ¬ (x.val - 1 < k) := by omega
        have h2 : x.val - 1 + 1 < k + d := by omega
        simp [hx, hxk, h1, h2]; omega
  v := fun x => if hx : x.val < k then s2.v ⟨x.val, hx⟩ else 0

def spliceT {k : Nat} (t : Fin k → Fin k) (a : Fin k) (d : Nat) (hd : d ≥ 1) (x : Fin (k + d)) : Fin (k + d) :=
  if hx : x.val < k then
    if x.val = a.val then ⟨k + d - 1, by omega⟩ else embedFin (t ⟨x.val, hx⟩)
  else if x.val = k + d - 1 then embedFin a
  else x

/-- Spliced cycle of length `q + d` obtained by inserting `d` new vertices `{k..k+d-1}` after `pos < q`. -/
def spliceCycle {k : Nat} (q : Nat) (c : Nat → Fin k) (pos d : Nat) (hd : d ≥ 1) (n : Nat) : Fin (k + d) :=
  let r := n % (q + d)
  if r ≤ pos then embedFin (c r)
  else if hr : r ≤ pos + d then ⟨k + (r - pos - 1), by omega⟩
  else embedFin (c (r - d))

/-- Shared preservation lemmas for `spliceS1`, `spliceS2`, `spliceT`. -/
theorem spliceS1_gpow_old {k d : Nat} (s1 : ZPerm k) (hd : d ≥ 1) (n : Nat) (x : Fin k) :
    (gpow (spliceS1 s1 d hd) n).f (embedFin x) = embedFin ((gpow s1 n).f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hcomm : gpow (spliceS1 s1 d hd) (n + 1) = spliceS1 s1 d hd ⋆ gpow (spliceS1 s1 d hd) n := by
      rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
    have hcomm2 : gpow s1 (n + 1) = s1 ⋆ gpow s1 n := by
      rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
    rw [hcomm, hcomm2, zperm_mul_f, zperm_mul_f, ih]
    apply Fin.ext
    simp [spliceS1, embedFin, ((gpow s1 n).f x).isLt]

theorem spliceS1_gpow_new {k d : Nat} (s1 : ZPerm k) (hd : d ≥ 1) (n : Nat) (j : Nat) (hj : j < d) :
    (gpow (spliceS1 s1 d hd) n).f ⟨k + j, by omega⟩ =
    ⟨k + (j + d - (n % d)) % d, by have := Nat.mod_lt (j + d - (n % d)) (by omega : d > 0); omega⟩ := by
  induction n with
  | zero =>
    apply Fin.ext
    simp only [gpow, zperm_one_f, Nat.zero_mod, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  | succ n ih =>
    have hcomm : gpow (spliceS1 s1 d hd) (n + 1) = spliceS1 s1 d hd ⋆ gpow (spliceS1 s1 d hd) n := by
      rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
    rw [hcomm, zperm_mul_f, ih]
    apply Fin.ext
    let cur := (j + d - (n % d)) % d
    have hcur_lt : cur < d := Nat.mod_lt _ (by omega)
    have hge : ¬ (k + cur < k) := by omega
    change (if hx : k + cur < k then embedFin (s1.f ⟨k + cur, hx⟩)
            else if k + cur = k then ⟨k + d - 1, by omega⟩
            else ⟨k + cur - 1, by omega⟩).val = k + (j + d - (n + 1) % d) % d
    simp only [hge, ↓reduceDIte]
    by_cases h0 : cur = 0
    · have hk : k + cur = k := by omega
      simp only [hk, ↓reduceIte]
      have h1 : (j + d - (n + 1) % d) % d = d - 1 := by
        have hm := Nat.mod_lt n (by omega : d > 0)
        by_cases hwrap : n % d + 1 < d
        · have hmod : (n + 1) % d = n % d + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt hwrap]
          rw [hmod]
          have hcur0 : (j + d - n % d) % d = 0 := h0
          by_cases hjlt : j < n % d
          · have : j + d - n % d < d := by omega
            rw [Nat.mod_eq_of_lt this] at hcur0; omega
          · have : j + d - n % d = d + (j - n % d) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j - n % d < d)] at hcur0
            have : j + d - (n % d + 1) = d - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        · have hne : n % d = d - 1 := by omega
          have hmod : (n + 1) % d = 0 := by
            have hdiv := Nat.div_add_mod n d
            have : n + 1 = d * (n / d + 1) := by rw [Nat.mul_succ]; omega
            rw [this, Nat.mul_mod_right]
          rw [hmod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          have hcur0 : (j + d - (d - 1)) % d = 0 := by rw [← hne]; exact h0
          have : j + d - (d - 1) = j + 1 := by omega
          rw [this] at hcur0
          by_cases hjd : j + 1 < d
          · rw [Nat.mod_eq_of_lt hjd] at hcur0; omega
          · omega
      omega
    · have hk : k + cur ≠ k := by omega
      simp only [hk, ↓reduceIte]
      have h1 : (j + d - (n + 1) % d) % d = cur - 1 := by
        have hm := Nat.mod_lt n (by omega : d > 0)
        by_cases hwrap : n % d + 1 < d
        · have hmod : (n + 1) % d = n % d + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt hwrap]
          rw [hmod]
          by_cases hjlt : j < n % d
          · have hcur_eq : cur = j + d - n % d := Nat.mod_eq_of_lt (by omega)
            have : j + d - (n % d + 1) = cur - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have hcur_eq : cur = j - n % d := by
              show (j + d - n % d) % d = j - n % d
              have : j + d - n % d = d + (j - n % d) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have : j + d - (n % d + 1) = d + (cur - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hne : n % d = d - 1 := by omega
          have hmod : (n + 1) % d = 0 := by
            have hdiv := Nat.div_add_mod n d
            have : n + 1 = d * (n / d + 1) := by rw [Nat.mul_succ]; omega
            rw [this, Nat.mul_mod_right]
          rw [hmod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          have hcur_eq : cur = j + 1 := by
            show (j + d - n % d) % d = j + 1
            have : j + d - n % d = j + 1 := by omega
            rw [this]
            by_cases hjd : j + 1 < d
            · exact Nat.mod_eq_of_lt hjd
            · have : j + 1 = d := by omega
              have h0' : cur = 0 := by show (j + d - n % d) % d = 0; rw [show j + d - n % d = d by omega, Nat.mod_self]
              exact absurd h0' h0
          omega
      omega

theorem spliceS1_hasOrder {k p d : Nat} {hp : p ≥ 3} {s1 : ZPerm k}
    (hs1_v0 : ∀ i, s1.v i = 0) (hs1_ord : HasOrder s1 (.fin p hp))
    (hd : d = 1 ∨ d = p) :
    HasOrder (spliceS1 s1 d (by omega)) (.fin p hp) := by
  have hd1 : d ≥ 1 := by omega
  have hv0 : ∀ n x, (gpow (spliceS1 s1 d hd1) n).v x = 0 := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; change (spliceS1 s1 d hd1).v x + (gpow (spliceS1 s1 d hd1) n).v _ = 0; rw [ih]; rfl
  refine ⟨?_, ?_⟩
  · apply ZPerm.ext
    · intro x
      by_cases hx : x.val < k
      · have h := spliceS1_gpow_old s1 hd1 p ⟨x.val, hx⟩
        rw [hs1_ord.1, zperm_one_f] at h
        exact h
      · have hxlt := x.isLt
        have h := spliceS1_gpow_new s1 hd1 p (x.val - k) (by omega)
        have hx_eq : (⟨k + (x.val - k), by omega⟩ : Fin (k + d)) = x := Fin.ext (by dsimp only; omega)
        rw [hx_eq] at h
        rw [h]; apply Fin.ext
        change k + (x.val - k + d - p % d) % d = x.val
        rcases hd with h1 | h1
        · subst h1; simp only [Nat.mod_one, Nat.sub_zero, Nat.mod_one]; omega
        · subst h1; rw [Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - k < d)]; omega
    · intro x; exact hv0 p x
  · intro m hm1 hm2 heq
    apply hs1_ord.2 m hm1 hm2
    apply ZPerm.ext
    · intro x
      have h := congrArg (fun g => g.f (embedFin x)) heq
      rw [spliceS1_gpow_old, zperm_one_f] at h
      exact embedFin_inj h
    · intro x
      have hnat : ∀ n y, (gpow s1 n).v y = 0 := by
        intro n; induction n with
        | zero => intro y; rfl
        | succ n ih => intro y; change s1.v y + (gpow s1 n).v _ = 0; rw [hs1_v0, ih]; omega
      exact hnat m x

/-- Word evaluation on `S` and `S'` agrees completely whenever `WordStaysIn S.s1 S.s2 S.bad_b S.bad_ib w x` holds! -/
theorem traceWord_splice_agree {k d : Nat} {s1 s2 : ZPerm k} {a : Fin k} {bad_b bad_ib : Fin k → Prop}
    (hv1 : ∀ i, s1.v i = 0) (hd : d ≥ 1) (hnb : ¬ bad_b a) (hnib : ¬ bad_ib (s2.f a))
    (w : List WordStep) :
    ∀ x : Fin k, WordStaysIn s1 s2 bad_b bad_ib w x →
      let (y, vy) := traceWord s1 s2 w x
      traceWord (spliceS1 s1 d hd) (spliceS2 s2 a d hd) w (embedFin x) = (embedFin y, vy) := by
  induction w with
  | nil => intro x _; rfl
  | cons s rest ih =>
    intro x ⟨hs, hrest⟩
    simp only [traceWord]
    have hstep_f : (evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) s).f (embedFin x) =
                   embedFin ((evalStep s1 s2 s).f x) := by
      cases s with
      | a => apply Fin.ext; simp [evalStep, spliceS1, embedFin, x.isLt]
      | ia => apply Fin.ext; simp [evalStep, spliceS1, embedFin, x.isLt, zperm_inv_f]
      | b =>
        have hne : x.val ≠ a.val := fun h => hnb (by rwa [← Fin.ext h])
        apply Fin.ext; simp [evalStep, spliceS2, embedFin, x.isLt, hne]
      | ib =>
        have hne : x.val ≠ (s2.f a).val := fun h => hnib (by rwa [← Fin.ext h])
        apply Fin.ext; simp [evalStep, spliceS2, embedFin, x.isLt, hne, zperm_inv_f]
    have hstep_v : (evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) s).v (embedFin x) =
                   (evalStep s1 s2 s).v x := by
      cases s with
      | a => change 0 = s1.v x; rw [hv1]
      | ia => change -(0 : Int) = -s1.v (s1.fInv x); rw [hv1]
      | b => simp [evalStep, spliceS2, embedFin, x.isLt]
      | ib =>
        have hne : x.val ≠ (s2.f a).val := fun h => hnib (by rwa [← Fin.ext h])
        change -(spliceS2 s2 a d hd).v ((spliceS2 s2 a d hd).fInv (embedFin x)) = -s2.v (s2.fInv x)
        have hfInv : (spliceS2 s2 a d hd).fInv (embedFin x) = embedFin (s2.fInv x) := by
          apply Fin.ext; simp [spliceS2, embedFin, x.isLt, hne]
        rw [hfInv]
        simp [spliceS2, embedFin, (s2.fInv x).isLt]
    rw [hstep_f, hstep_v, ih ((evalStep s1 s2 s).f x) hrest]

/-- Backward-cone preservation: any vertex reaching `supp(s2'.v)` in the spliced graph is an old vertex `< k`
    reaching `supp(s2.v)` in the original graph! -/
theorem reachesSupp_splice {k d : Nat} {s1 s2 : ZPerm k} {a : Fin k} {bad_b bad_ib : Fin k → Prop}
    (hd : d ≥ 1) (hnb : ¬ bad_b a) (hnib : ¬ bad_ib (s2.f a))
    (hsupp : ∀ u, s2.v u ≠ 0 → bad_b u ∧ bad_ib (s2.f u))
    (w : List WordStep) (hbcone : BackwardConeIn s1 s2 bad_b bad_ib w) :
    ∀ x : Fin (k + d), ReachesSupp (spliceS1 s1 d hd) (spliceS2 s2 a d hd) w x →
      ∃ hx : x.val < k, ReachesSupp s1 s2 w ⟨x.val, hx⟩ := by
  induction w with
  | nil => intro x h; exact False.elim h
  | cons s rest ih =>
    rcases hbcone with ⟨hhead, htail⟩
    intro x hr
    simp only [ReachesSupp] at hr
    rcases hr with hnow | hnext
    · -- Case A: step s itself hits supp(s2'.v)
      cases s with
      | a => exact False.elim hnow
      | ia => exact False.elim hnow
      | b =>
        by_cases hx : x.val < k
        · refine ⟨hx, Or.inl ?_⟩
          simpa [spliceS2, hx] using hnow
        · simp [spliceS2, hx] at hnow
      | ib =>
        let u := (spliceS2 s2 a d hd).fInv x
        have hu_v : (spliceS2 s2 a d hd).v u ≠ 0 := hnow
        by_cases hu_lt : u.val < k
        · have hu_old : s2.v ⟨u.val, hu_lt⟩ ≠ 0 := by simpa [spliceS2, hu_lt] using hu_v
          have hu_nea : u.val ≠ a.val := fun h => by
            have hb := (hsupp ⟨u.val, hu_lt⟩ hu_old).1
            have hu_eq : (⟨u.val, hu_lt⟩ : Fin k) = a := Fin.ext h
            rw [hu_eq] at hb; exact hnb hb
          have hx_eq : x = (spliceS2 s2 a d hd).f u := ((spliceS2 s2 a d hd).right_inv x).symm
          have hx_old : x = embedFin (s2.f ⟨u.val, hu_lt⟩) := by
            rw [hx_eq]; apply Fin.ext; simp [spliceS2, hu_lt, hu_nea, embedFin]
          have hx_lt : x.val < k := by rw [hx_old]; exact (s2.f ⟨u.val, hu_lt⟩).isLt
          refine ⟨hx_lt, Or.inl ?_⟩
          have hfinv : s2.fInv ⟨x.val, hx_lt⟩ = ⟨u.val, hu_lt⟩ := by
            have h1 : (⟨x.val, hx_lt⟩ : Fin k) = s2.f ⟨u.val, hu_lt⟩ := embedFin_inj (by exact hx_old)
            rw [h1, s2.left_inv]
          rwa [hfinv]
        · simp [spliceS2, hu_lt] at hu_v
    · -- Case B: next step reaches supp
      rcases ih htail _ hnext with ⟨hy_lt, hy_r⟩
      cases s with
      | a =>
        by_cases hx : x.val < k
        · refine ⟨hx, Or.inr ?_⟩
          have hfeq : (⟨((evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) .a).f x).val, hy_lt⟩ : Fin k) =
                      (evalStep s1 s2 .a).f ⟨x.val, hx⟩ := by
            apply Fin.ext; simp [evalStep, spliceS1, hx, embedFin]
          rwa [← hfeq]
        · exfalso
          have hxlt := x.isLt
          simp only [evalStep, spliceS1, hx, ↓reduceDIte] at hy_lt
          split at hy_lt <;> (dsimp only at hy_lt; omega)
      | ia =>
        by_cases hx : x.val < k
        · refine ⟨hx, Or.inr ?_⟩
          have hfeq : (⟨((evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) .ia).f x).val, hy_lt⟩ : Fin k) =
                      (evalStep s1 s2 .ia).f ⟨x.val, hx⟩ := by
            apply Fin.ext; simp [evalStep, zperm_inv_f, spliceS1, hx, embedFin]
          rwa [← hfeq]
        · exfalso
          have hxlt := x.isLt
          simp only [evalStep, zperm_inv_f, spliceS1, hx, ↓reduceDIte] at hy_lt
          split at hy_lt <;> (dsimp only at hy_lt; omega)
      | b =>
        by_cases hx : x.val < k
        · by_cases hxa : x.val = a.val
          · exfalso; simp [evalStep, spliceS2, hxa] at hy_lt
          · refine ⟨hx, Or.inr ?_⟩
            have hfeq : (⟨((evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) .b).f x).val, hy_lt⟩ : Fin k) =
                        (evalStep s1 s2 .b).f ⟨x.val, hx⟩ := by
              apply Fin.ext; simp [evalStep, spliceS2, hx, hxa, embedFin]
            rwa [← hfeq]
        · exfalso
          by_cases hlt : x.val + 1 < k + d
          · simp [evalStep, spliceS2, hx, hlt] at hy_lt; omega
          · have hfeq : (⟨((evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) .b).f x).val, hy_lt⟩ : Fin k) =
                        (evalStep s1 s2 .b).f a := by
              apply Fin.ext; simp [evalStep, spliceS2, hx, hlt, embedFin]
            rw [hfeq] at hy_r
            exact hnb (hhead a (Or.inr hy_r))
      | ib =>
        by_cases hx : x.val < k
        · by_cases hxs : x.val = (s2.f a).val
          · exfalso; simp [evalStep, zperm_inv_f, spliceS2, hxs] at hy_lt; omega
          · refine ⟨hx, Or.inr ?_⟩
            have hfeq : (⟨((evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) .ib).f x).val, hy_lt⟩ : Fin k) =
                        (evalStep s1 s2 .ib).f ⟨x.val, hx⟩ := by
              apply Fin.ext; simp [evalStep, zperm_inv_f, spliceS2, hx, hxs, embedFin]
            rwa [← hfeq]
        · exfalso
          by_cases hxk : x.val = k
          · have hfeq : (⟨((evalStep (spliceS1 s1 d hd) (spliceS2 s2 a d hd) .ib).f x).val, hy_lt⟩ : Fin k) = a := by
              apply Fin.ext; simp [evalStep, zperm_inv_f, spliceS2, hxk, embedFin]
            rw [hfeq] at hy_r
            have ha_eq : (evalStep s1 s2 .ib).f (s2.f a) = a := s2.left_inv a
            exact hnib (hhead (s2.f a) (Or.inr (by rw [ha_eq]; exact hy_r)))
          · simp [evalStep, zperm_inv_f, spliceS2, hx, hxk] at hy_lt; omega

/-- Splice cycle step, period, injectivity, and window-sum lemmas. -/
theorem spliceCycle_per {k : Nat} (q : Nat) (c : Nat → Fin k) (pos d : Nat) (hd : d ≥ 1) (n : Nat) :
    spliceCycle q c pos d hd (n + (q + d)) = spliceCycle q c pos d hd n := by
  simp only [spliceCycle, Nat.add_mod_right]

theorem spliceCycle_step {k : Nat} (q : Nat) {s2 : ZPerm k} {c : Nat → Fin k}
    (hc_step : ∀ n, s2.f (c n) = c (n + 1)) (hc_per : ∀ n, c (n + q) = c n)
    (hc_inj : ∀ a b, a < q → b < q → c a = c b → a = b)
    (pos d : Nat) (hpos : pos < q) (hd : d ≥ 1) (n : Nat) :
    (spliceS2 s2 (c pos) d hd).f (spliceCycle q c pos d hd n) = spliceCycle q c pos d hd (n + 1) := by
  let r := n % (q + d)
  have hr_lt : r < q + d := Nat.mod_lt n (by omega)
  have hr1 : (n + 1) % (q + d) = if r + 1 < q + d then r + 1 else 0 := by
    by_cases h : r + 1 < q + d
    · simp only [h, ↓reduceIte]
      have hdiv := Nat.div_add_mod n (q + d)
      calc (n + 1) % (q + d) = ((q + d) * (n / (q + d)) + (r + 1)) % (q + d) := by rw [show (q + d) * (n / (q + d)) + (r + 1) = n + 1 by omega]
        _ = (r + 1) % (q + d) := Nat.mul_add_mod _ _ _
        _ = r + 1 := Nat.mod_eq_of_lt h
    · simp only [h, ↓reduceIte]
      have hdiv := Nat.div_add_mod n (q + d)
      have : n + 1 = (q + d) * (n / (q + d) + 1) := by rw [Nat.mul_succ]; omega
      rw [this, Nat.mul_mod_right]
  simp only [spliceCycle, hr1]
  change (spliceS2 s2 (c pos) d hd).f
    (if r ≤ pos then embedFin (c r) else if hr : r ≤ pos + d then ⟨k + (r - pos - 1), by omega⟩ else embedFin (c (r - d))) = _
  by_cases h1 : r < pos
  · have hle : r ≤ pos := by omega
    have hlt1 : r + 1 < q + d := by omega
    have hle1 : r + 1 ≤ pos := by omega
    have hne : (c r).val ≠ (c pos).val := fun heq => by have := hc_inj r pos (by omega) hpos (Fin.ext heq); omega
    simp only [hle, hlt1, hle1, ↓reduceIte]
    apply Fin.ext; simp [spliceS2, embedFin, (c r).isLt, hne, hc_step r]
  · by_cases h2 : r = pos
    · have hle : r ≤ pos := by omega
      have hlt1 : r + 1 < q + d := by omega
      have hgt1 : ¬ (r + 1 ≤ pos) := by omega
      have hle2 : r + 1 ≤ pos + d := by omega
      simp only [hle, hlt1, hgt1, hle2, ↓reduceIte, ↓reduceDIte]
      apply Fin.ext; simp [spliceS2, embedFin, h2]
    · by_cases h3 : r < pos + d
      · have hgt : ¬ (r ≤ pos) := by omega
        have hle : r ≤ pos + d := by omega
        have hlt1 : r + 1 < q + d := by omega
        have hgt1 : ¬ (r + 1 ≤ pos) := by omega
        have hle1 : r + 1 ≤ pos + d := by omega
        simp only [hgt, hle, hlt1, hgt1, hle1, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext
        have hnk : ¬ (k + (r - pos - 1) < k) := by omega
        have hnxt : k + (r - pos - 1) + 1 < k + d := by omega
        simp [spliceS2, hnk, hnxt]; omega
      · by_cases h4 : r = pos + d
        · have hgt : ¬ (r ≤ pos) := by omega
          have hle : r ≤ pos + d := by omega
          simp only [hgt, hle, ↓reduceIte, ↓reduceDIte]
          have hnk : ¬ (k + (r - pos - 1) < k) := by omega
          have hnxt : ¬ (k + (r - pos - 1) + 1 < k + d) := by omega
          by_cases hlt1 : r + 1 < q + d
          · have hgt1 : ¬ (r + 1 ≤ pos) := by omega
            have hgt2 : ¬ (r + 1 ≤ pos + d) := by omega
            simp only [hlt1, hgt1, hgt2, ↓reduceIte, ↓reduceDIte]
            apply Fin.ext
            simp [spliceS2, hnk, hnxt, embedFin, hc_step pos, show r + 1 - d = pos + 1 by omega]
          · have hq_eq : pos + 1 = q := by omega
            simp only [hlt1, Nat.zero_le, ↓reduceIte]
            apply Fin.ext
            have hc0 : s2.f (c pos) = c 0 := by rw [hc_step pos, hq_eq, show q = 0 + q by omega, hc_per 0]
            simp [spliceS2, hnk, hnxt, embedFin, hc0]
        · have hgt : ¬ (r ≤ pos) := by omega
          have hgt2 : ¬ (r ≤ pos + d) := by omega
          have hne : (c (r - d)).val ≠ (c pos).val := fun heq => by
            have := hc_inj (r - d) pos (by omega) hpos (Fin.ext heq); omega
          simp only [hgt, hgt2, ↓reduceIte, ↓reduceDIte]
          by_cases hlt1 : r + 1 < q + d
          · have hgt1 : ¬ (r + 1 ≤ pos) := by omega
            have hgt3 : ¬ (r + 1 ≤ pos + d) := by omega
            simp only [hlt1, hgt1, hgt3, ↓reduceIte, ↓reduceDIte]
            apply Fin.ext
            simp [spliceS2, embedFin, (c (r - d)).isLt, hne, hc_step (r - d), show r - d + 1 = r + 1 - d by omega]
          · have hq_eq : r - d + 1 = q := by omega
            simp only [hlt1, Nat.zero_le, ↓reduceIte]
            apply Fin.ext
            have hc0 : s2.f (c (r - d)) = c 0 := by rw [hc_step (r - d), hq_eq, show q = 0 + q by omega, hc_per 0]
            simp [spliceS2, embedFin, (c (r - d)).isLt, hne, hc0]

theorem spliceCycle_inj {k : Nat} (q : Nat) {c : Nat → Fin k}
    (hc_inj : ∀ a b, a < q → b < q → c a = c b → a = b)
    (pos d : Nat) (hpos : pos < q) (hd : d ≥ 1) :
    ∀ a b, a < q + d → b < q + d → spliceCycle q c pos d hd a = spliceCycle q c pos d hd b → a = b := by
  intro a b ha hb heq
  simp only [spliceCycle, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  by_cases ha1 : a ≤ pos <;> by_cases hb1 : b ≤ pos
  · simp only [ha1, hb1, ↓reduceIte] at heq
    exact hc_inj a b (by omega) (by omega) (embedFin_inj heq)
  · by_cases hb2 : b ≤ pos + d
    · simp only [ha1, hb1, hb2, ↓reduceIte, ↓reduceDIte] at heq
      have h1 := congrArg Fin.val heq; have h2 := (c a).isLt; dsimp only [embedFin] at h1; omega
    · simp only [ha1, hb1, hb2, ↓reduceIte, ↓reduceDIte] at heq
      have := hc_inj a (b - d) (by omega) (by omega) (embedFin_inj heq); omega
  · by_cases ha2 : a ≤ pos + d
    · simp only [ha1, ha2, hb1, ↓reduceIte, ↓reduceDIte] at heq
      have h1 := congrArg Fin.val heq; have h2 := (c b).isLt; dsimp only [embedFin] at h1; omega
    · simp only [ha1, ha2, hb1, ↓reduceIte, ↓reduceDIte] at heq
      have := hc_inj (a - d) b (by omega) (by omega) (embedFin_inj heq); omega
  · by_cases ha2 : a ≤ pos + d <;> by_cases hb2 : b ≤ pos + d
    · simp only [ha1, ha2, hb1, hb2, ↓reduceIte, ↓reduceDIte] at heq
      have h1 := congrArg Fin.val heq; dsimp only at h1; omega
    · simp only [ha1, ha2, hb1, hb2, ↓reduceIte, ↓reduceDIte] at heq
      have h1 := congrArg Fin.val heq; have h2 := (c (b - d)).isLt; dsimp only [embedFin] at h1; omega
    · simp only [ha1, ha2, hb1, hb2, ↓reduceIte, ↓reduceDIte] at heq
      have h1 := congrArg Fin.val heq; have h2 := (c (a - d)).isLt; dsimp only [embedFin] at h1; omega
    · simp only [ha1, ha2, hb1, hb2, ↓reduceIte, ↓reduceDIte] at heq
      have := hc_inj (a - d) (b - d) (by omega) (by omega) (embedFin_inj heq); omega

theorem spliceCycle_vsum {k : Nat} (q : Nat) {s2 : ZPerm k} {c : Nat → Fin k}
    (a : Fin k) (pos d : Nat) (hpos : pos < q) (hd : d ≥ 1) :
    cycleWindowSum (spliceS2 s2 a d hd).v (spliceCycle q c pos d hd) 0 (q + d) =
    cycleWindowSum s2.v c 0 q := by
  have hpart1 : ∀ m, m ≤ pos + 1 →
      cycleWindowSum (spliceS2 s2 a d hd).v (spliceCycle q c pos d hd) 0 m =
      cycleWindowSum s2.v c 0 m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [cycleWindowSum, Nat.zero_add]
      rw [ih (by omega)]
      have hle : m ≤ pos := by omega
      simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : m < q + d), hle, ↓reduceIte, spliceS2, embedFin, (c m).isLt, ↓reduceDIte]
  have hpart2 : ∀ m, m ≤ d →
      cycleWindowSum (spliceS2 s2 a d hd).v (spliceCycle q c pos d hd) 0 (pos + 1 + m) =
      cycleWindowSum s2.v c 0 (pos + 1) := by
    intro m hm
    induction m with
    | zero => exact hpart1 (pos + 1) (Nat.le_refl _)
    | succ m ih =>
      have heq : pos + 1 + (m + 1) = (pos + 1 + m) + 1 := by omega
      rw [heq]
      change cycleWindowSum (spliceS2 s2 a d hd).v (spliceCycle q c pos d hd) 0 (pos + 1 + m) +
             (spliceS2 s2 a d hd).v (spliceCycle q c pos d hd (0 + (pos + 1 + m))) = _
      rw [ih (by omega), Nat.zero_add]
      have hgt : ¬ (pos + 1 + m ≤ pos) := by omega
      have hle : pos + 1 + m ≤ pos + d := by omega
      have hnk : ¬ (k + (pos + 1 + m - pos - 1) < k) := by omega
      simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : pos + 1 + m < q + d), hgt, hle, ↓reduceIte, ↓reduceDIte, spliceS2, hnk, Int.add_zero]
  have hpart3 : ∀ m, m ≤ q - (pos + 1) →
      cycleWindowSum (spliceS2 s2 a d hd).v (spliceCycle q c pos d hd) 0 (pos + 1 + d + m) =
      cycleWindowSum s2.v c 0 (pos + 1 + m) := by
    intro m hm
    induction m with
    | zero => exact hpart2 d (Nat.le_refl _)
    | succ m ih =>
      have heq1 : pos + 1 + d + (m + 1) = (pos + 1 + d + m) + 1 := by omega
      have heq2 : pos + 1 + (m + 1) = (pos + 1 + m) + 1 := by omega
      rw [heq1, heq2]
      simp only [cycleWindowSum, Nat.zero_add]
      rw [ih (by omega)]
      have hgt1 : ¬ (pos + 1 + d + m ≤ pos) := by omega
      have hgt2 : ¬ (pos + 1 + d + m ≤ pos + d) := by omega
      have hsub : pos + 1 + d + m - d = pos + 1 + m := by omega
      simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : pos + 1 + d + m < q + d), hgt1, hgt2, ↓reduceIte, ↓reduceDIte, hsub, spliceS2, embedFin, (c (pos + 1 + m)).isLt]
  have h := hpart3 (q - (pos + 1)) (Nat.le_refl _)
  have h1 : pos + 1 + d + (q - (pos + 1)) = q + d := by omega
  have h2 : pos + 1 + (q - (pos + 1)) = q := by omega
  rwa [h1, h2] at h

/-- Insert a `d`-block (`d = 1` or `d = p`) into Cycle 0 at a safe fixed point `c0 pos` (`pos < q0`). -/
def IsolatedState.insertBlock0 {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q0) (hd : d = 1 ∨ d = p)
    (hsafe : S.IsSafe (S.c0 pos)) : IsolatedState p hp :=
  have hd1 : d ≥ 1 := by omega
  let a := S.c0 pos
  let s1' := spliceS1 S.s1 d hd1
  let s2' := spliceS2 S.s2 a d hd1
  let t' := spliceT S.t a d hd1
  let S_set' : Fin (S.k + d) → Prop := fun x => ∃ hx : x.val < S.k, S.S_set ⟨x.val, hx⟩
  let bad_b' : Fin (S.k + d) → Prop := fun x => ∃ hx : x.val < S.k, S.bad_b ⟨x.val, hx⟩
  let bad_ib' : Fin (S.k + d) → Prop := fun x => ∃ hx : x.val < S.k, S.bad_ib ⟨x.val, hx⟩
  have hva0 : S.s2.v a = 0 := Classical.byContradiction fun hne => hsafe.2.1 (S.supp_in_bad a hne).1
  have hW_agree : ∀ x : Fin S.k, S.S_set x →
      (evalSteps s1' s2' S.w).f (embedFin x) = embedFin ((evalSteps S.s1 S.s2 S.w).f x) ∧
      (evalSteps s1' s2' S.w).v (embedFin x) = (evalSteps S.s1 S.s2 S.w).v x := by
    intro x hx
    have h := traceWord_splice_agree S.s1_v0 hd1 hsafe.2.1 hsafe.2.2 S.w x (S.S_stays x hx)
    rw [traceWord_eq_evalSteps, traceWord_eq_evalSteps] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hW_pow_agree : ∀ n (x : Fin S.k), S.S_set x →
      (gpow (evalSteps s1' s2' S.w) n).f (embedFin x) = embedFin ((gpow (evalSteps S.s1 S.s2 S.w) n).f x) ∧
      (gpow (evalSteps s1' s2' S.w) n).v (embedFin x) = (gpow (evalSteps S.s1 S.s2 S.w) n).v x := by
    intro n
    induction n with
    | zero => intro x _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro x hx
      have hcomm1 : gpow (evalSteps s1' s2' S.w) (n + 1) = evalSteps s1' s2' S.w ⋆ gpow (evalSteps s1' s2' S.w) n := by
        rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
      have hcomm2 : gpow (evalSteps S.s1 S.s2 S.w) (n + 1) = evalSteps S.s1 S.s2 S.w ⋆ gpow (evalSteps S.s1 S.s2 S.w) n := by
        rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
      have hmem_n : ∀ m (y : Fin S.k), S.S_set y → S.S_set ((gpow (evalSteps S.s1 S.s2 S.w) m).f y) := by
        intro m; induction m with
        | zero => intro y hy; exact hy
        | succ m ihm =>
          intro y hy
          have hc : gpow (evalSteps S.s1 S.s2 S.w) (m + 1) = evalSteps S.s1 S.s2 S.w ⋆ gpow (evalSteps S.s1 S.s2 S.w) m := by
            rw [show m + 1 = 1 + m by omega, gpow_add, gpow_one]
          rw [hc, zperm_mul_f]; exact (S.S_inv _).mp (ihm y hy)
      have h1 := ih x hx
      have h2 := hW_agree _ (hmem_n n x hx)
      rw [hcomm1, hcomm2, zperm_mul_f, zperm_mul_f, zperm_mul_v, zperm_mul_v, h1.1, h1.2, h2.1, h2.2]
      exact ⟨rfl, rfl⟩
  have hWr_pow_agree : ∀ r, r ≤ S.LWr →
      (gpow (evalSteps s1' s2' (flipSteps S.w)) r).f (embedFin S.iWr) =
        embedFin ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr) ∧
      (gpow (evalSteps s1' s2' (flipSteps S.w)) r).v (embedFin S.iWr) =
        (gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).v S.iWr := by
    intro r hr
    induction r with
    | zero => exact ⟨rfl, rfl⟩
    | succ r ih =>
      have hcomm1 : gpow (evalSteps s1' s2' (flipSteps S.w)) (r + 1) =
          evalSteps s1' s2' (flipSteps S.w) ⋆ gpow (evalSteps s1' s2' (flipSteps S.w)) r := by
        rw [show r + 1 = 1 + r by omega, gpow_add, gpow_one]
      have hcomm2 : gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) (r + 1) =
          evalSteps S.s1 S.s2 (flipSteps S.w) ⋆ gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r := by
        rw [show r + 1 = 1 + r by omega, gpow_add, gpow_one]
      have h1 := ih (by omega)
      have h2 := traceWord_splice_agree S.s1_v0 hd1 hsafe.2.1 hsafe.2.2 (flipSteps S.w) _ (S.Wr_stays r (by omega))
      rw [traceWord_eq_evalSteps, traceWord_eq_evalSteps] at h2
      have h2f : (evalSteps s1' s2' (flipSteps S.w)).f (embedFin ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr)) =
                 embedFin ((evalSteps S.s1 S.s2 (flipSteps S.w)).f ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr)) :=
        congrArg Prod.fst h2
      have h2v : (evalSteps s1' s2' (flipSteps S.w)).v (embedFin ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr)) =
                 (evalSteps S.s1 S.s2 (flipSteps S.w)).v ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr) :=
        congrArg Prod.snd h2
      rw [hcomm1, hcomm2, zperm_mul_f, zperm_mul_f, zperm_mul_v, zperm_mul_v, h1.1, h1.2, h2f, h2v]
      exact ⟨rfl, rfl⟩
  have hstays_lift : ∀ (w0 : List WordStep) (x : Fin S.k),
      WordStaysIn S.s1 S.s2 S.bad_b S.bad_ib w0 x →
      WordStaysIn s1' s2' bad_b' bad_ib' w0 (embedFin x) := by
    intro w0
    induction w0 with
    | nil => intro x _; trivial
    | cons s rest ih =>
      intro x ⟨hs, hrest⟩
      constructor
      · cases s with
        | a => trivial
        | ia => trivial
        | b => exact ⟨x.isLt, hs⟩
        | ib => exact ⟨x.isLt, hs⟩
      · have hstep_f : (evalStep s1' s2' s).f (embedFin x) = embedFin ((evalStep S.s1 S.s2 s).f x) := by
          cases s with
          | a => apply Fin.ext; simp [s1', evalStep, spliceS1, embedFin, x.isLt]
          | ia => apply Fin.ext; simp [s1', evalStep, spliceS1, embedFin, x.isLt, zperm_inv_f]
          | b =>
            have hne : x.val ≠ a.val := fun h => by
              have hxe : x = a := Fin.ext h; rw [hxe] at hs; exact hsafe.2.1 hs
            apply Fin.ext; simp [s2', evalStep, spliceS2, embedFin, x.isLt, hne]
          | ib =>
            have hne : x.val ≠ (S.s2.f a).val := fun h => by
              have hxe : x = S.s2.f a := Fin.ext h; rw [hxe] at hs; exact hsafe.2.2 hs
            apply Fin.ext; simp [s2', evalStep, spliceS2, embedFin, x.isLt, hne, zperm_inv_f]
        rw [hstep_f]; exact ih _ hrest
  {
    k := S.k + d
    s1 := s1'
    s2 := s2'
    t := t'
    t_invol := fun x => by
      apply Fin.ext
      by_cases hx : x.val < S.k
      · by_cases hxa : x.val = a.val
        · simp [t', spliceT, hxa, show ¬ (S.k + d - 1 < S.k) by omega, embedFin]
        · have hne : (S.t ⟨x.val, hx⟩).val ≠ a.val := fun heq => by
            have := congrArg S.t (Fin.ext heq); rw [S.t_invol, hsafe.1] at this; exact hxa (congrArg Fin.val this)
          simp [t', spliceT, hx, hxa, embedFin, (S.t ⟨x.val, hx⟩).isLt, hne, S.t_invol]
      · by_cases hxe : x.val = S.k + d - 1
        · have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          simp [t', spliceT, hxe, h1, embedFin, a.isLt]
        · simp [t', spliceT, hx, hxe]
    s1_v0 := fun _ => rfl
    s1_mul_s2_f := fun x => by
      apply Fin.ext
      by_cases hx : x.val < S.k
      · by_cases hxa : x.val = a.val
        · simp [s1', s2', t', spliceS1, spliceS2, spliceT, hxa, show ¬ (S.k < S.k) by omega]
        · simp [s1', s2', t', spliceS1, spliceS2, spliceT, hx, hxa, embedFin, (S.s2.f ⟨x.val, hx⟩).isLt, S.s1_mul_s2_f]
      · by_cases hlt : x.val + 1 < S.k + d
        · have h1 : ¬ (x.val + 1 < S.k) := by omega
          have h2 : ¬ (x.val + 1 = S.k) := by omega
          have h3 : ¬ (x.val = S.k + d - 1) := by omega
          simp [s1', s2', t', spliceS1, spliceS2, spliceT, hx, hlt, h1, h2, h3]
        · have hxlt := x.isLt
          have heq : x.val = S.k + d - 1 := by omega
          have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          have h2 : ¬ (S.k + d - 1 + 1 < S.k + d) := by omega
          simp [s1', s2', t', spliceS1, spliceS2, spliceT, heq, h1, h2, embedFin, (S.s2.f a).isLt, S.s1_mul_s2_f]
          exact congrArg Fin.val hsafe.1
    vt_skew := fun x => by
      by_cases hx : x.val < S.k
      · by_cases hxa : x.val = a.val
        · have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          have hx_eq : (⟨x.val, hx⟩ : Fin S.k) = a := Fin.ext hxa
          simp [s2', t', spliceS2, spliceT, hxa, h1, hva0]
        · have hne : (S.t ⟨x.val, hx⟩).val ≠ a.val := fun heq => by
            have := congrArg S.t (Fin.ext heq); rw [S.t_invol, hsafe.1] at this; exact hxa (congrArg Fin.val this)
          simp [s2', t', spliceS2, spliceT, hx, hxa, embedFin, (S.t ⟨x.val, hx⟩).isLt, S.vt_skew]
      · by_cases hxe : x.val = S.k + d - 1
        · have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          simp [s2', t', spliceS2, spliceT, hxe, h1, embedFin, a.isLt, hva0]
        · simp [s2', t', spliceS2, spliceT, hx, hxe]
    s1_ord := spliceS1_hasOrder S.s1_v0 S.s1_ord hd
    q0 := S.q0 + d
    q1 := S.q1
    hq0 := by have := S.hq0; omega
    hq1 := S.hq1
    c0 := spliceCycle S.q0 S.c0 pos d hd1
    c1 := fun n => embedFin (S.c1 n)
    c0_step := spliceCycle_step S.q0 S.c0_step S.c0_per S.c0_inj pos d hpos hd1
    c1_step := fun n => by
      have hne : (S.c1 n).val ≠ a.val := fun heq => S.c0_c1_disj pos n (Fin.ext heq.symm)
      apply Fin.ext; simp [s2', spliceS2, embedFin, (S.c1 n).isLt, hne, S.c1_step n]
    c0_per := spliceCycle_per S.q0 S.c0 pos d hd1
    c1_per := fun n => congrArg embedFin (S.c1_per n)
    c0_inj := spliceCycle_inj S.q0 S.c0_inj pos d hpos hd1
    c1_inj := fun x y hx hy heq => S.c1_inj x y hx hy (embedFin_inj heq)
    c0_c1_disj := fun x y heq => by
      simp only [spliceCycle] at heq
      split at heq
      · exact S.c0_c1_disj _ y (embedFin_inj heq)
      · split at heq
        · have h1 := congrArg Fin.val heq; have h2 := (S.c1 y).isLt; dsimp only [embedFin] at h1; omega
        · exact S.c0_c1_disj _ y (embedFin_inj heq)
    cover := fun x => by
      by_cases hx : x.val < S.k
      · rcases S.cover ⟨x.val, hx⟩ with ⟨u, hu, hcu⟩ | ⟨v, hv, hcv⟩
        · by_cases hle : u ≤ pos
          · left; refine ⟨u, by omega, ?_⟩
            simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : u < S.q0 + d), hle, ↓reduceIte, hcu]
            exact Fin.ext rfl
          · left; refine ⟨u + d, by omega, ?_⟩
            simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : u + d < S.q0 + d),
              show ¬ (u + d ≤ pos) by omega, show ¬ (u + d ≤ pos + d) by omega, ↓reduceIte, ↓reduceDIte,
              show u + d - d = u by omega, hcu]
            exact Fin.ext rfl
        · right; exact ⟨v, hv, Fin.ext (by simp [embedFin, hcv])⟩
      · left; refine ⟨pos + 1 + (x.val - S.k), by omega, ?_⟩
        simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : pos + 1 + (x.val - S.k) < S.q0 + d),
          show ¬ (pos + 1 + (x.val - S.k) ≤ pos) by omega,
          show pos + 1 + (x.val - S.k) ≤ pos + d by omega, ↓reduceIte, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
    j1 := if S.j1 ≤ pos then S.j1 else S.j1 + d
    j2 := if S.j2 ≤ pos then S.j2 else S.j2 + d
    hj1 := by have := S.hj1; split <;> split <;> omega
    hj2 := by have := S.hj2; split <;> omega
    c0_vj1 := by
      have hj1_lt : S.j1 < S.q0 := Nat.lt_trans S.hj1 S.hj2
      by_cases hle : S.j1 ≤ pos
      · simp only [hle, ↓reduceIte, spliceCycle, Nat.mod_eq_of_lt (by omega : S.j1 < S.q0 + d),
          s2', spliceS2, embedFin, (S.c0 S.j1).isLt, ↓reduceDIte, S.c0_vj1]
      · simp only [hle, ↓reduceIte, spliceCycle, Nat.mod_eq_of_lt (by omega : S.j1 + d < S.q0 + d),
          show ¬ (S.j1 + d ≤ pos) by omega, show ¬ (S.j1 + d ≤ pos + d) by omega, ↓reduceDIte,
          show S.j1 + d - d = S.j1 by omega, s2', spliceS2, embedFin, (S.c0 S.j1).isLt, S.c0_vj1]
    c0_vj2 := by
      have hj2_lt : S.j2 < S.q0 := S.hj2
      by_cases hle : S.j2 ≤ pos
      · simp only [hle, ↓reduceIte, spliceCycle, Nat.mod_eq_of_lt (by omega : S.j2 < S.q0 + d),
          s2', spliceS2, embedFin, (S.c0 S.j2).isLt, ↓reduceDIte, S.c0_vj2]
      · simp only [hle, ↓reduceIte, spliceCycle, Nat.mod_eq_of_lt (by omega : S.j2 + d < S.q0 + d),
          show ¬ (S.j2 + d ≤ pos) by omega, show ¬ (S.j2 + d ≤ pos + d) by omega, ↓reduceDIte,
          show S.j2 + d - d = S.j2 by omega, s2', spliceS2, embedFin, (S.c0 S.j2).isLt, S.c0_vj2]
    c0_vother := fun n hn hne1 hne2 => by
      simp only [spliceCycle, Nat.mod_eq_of_lt hn]
      by_cases h1 : n ≤ pos
      · simp only [h1, ↓reduceIte, s2', spliceS2, embedFin, (S.c0 n).isLt, ↓reduceDIte]
        apply S.c0_vother n (by omega)
        · intro heq; subst heq; simp [h1] at hne1
        · intro heq; subst heq; simp [h1] at hne2
      · by_cases h2 : n ≤ pos + d
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, s2', spliceS2, show ¬ (S.k + (n - pos - 1) < S.k) by omega]
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, s2', spliceS2, embedFin, (S.c0 (n - d)).isLt]
          apply S.c0_vother (n - d) (by omega)
          · intro heq; have hgt : ¬ (S.j1 ≤ pos) := by omega
            simp [hgt] at hne1; omega
          · intro heq; have hgt : ¬ (S.j2 ≤ pos) := by omega
            simp [hgt] at hne2; omega
    c1_vsum := by
      have haux : ∀ m, cycleWindowSum s2'.v (fun n => embedFin (S.c1 n)) 0 m = cycleWindowSum S.s2.v S.c1 0 m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          simp only [cycleWindowSum, Nat.zero_add]
          rw [ih]
          simp only [s2', spliceS2, embedFin, (S.c1 m).isLt, ↓reduceDIte]
      rw [haux, S.c1_vsum]
    w := S.w
    S_set := S_set'
    m_S := S.m_S
    hm_S := S.hm_S
    S_inv := fun x => by
      constructor
      · rintro ⟨hx, hmem⟩
        have h := hW_agree ⟨x.val, hx⟩ hmem
        have hx_eq : x = embedFin ⟨x.val, hx⟩ := Fin.ext rfl
        rw [hx_eq, h.1]
        exact ⟨((evalSteps S.s1 S.s2 S.w).f ⟨x.val, hx⟩).isLt, (S.S_inv _).mp hmem⟩
      · intro hmem_fx
        -- By bijectivity of W' on Fin (k + d): let y = W.fInv (W'.f x); since S_set is W-invariant, y ∈ S_set, so W' y = W y = W' x, hence x = y ∈ S_set'!
        rcases hmem_fx with ⟨hfx_lt, hfx_mem⟩
        let y : Fin S.k := (evalSteps S.s1 S.s2 S.w).fInv ⟨((evalSteps s1' s2' S.w).f x).val, hfx_lt⟩
        have hy_mem : S.S_set y := (S.S_inv y).mpr (by simpa [y, (evalSteps S.s1 S.s2 S.w).right_inv] using hfx_mem)
        have hWy := (hW_agree y hy_mem).1
        have hWy_eq : (evalSteps s1' s2' S.w).f (embedFin y) = (evalSteps s1' s2' S.w).f x := by
          rw [hWy]; apply Fin.ext; simp [y, embedFin, (evalSteps S.s1 S.s2 S.w).right_inv]
        have hx_eq : x = embedFin y := by
          have := congrArg (evalSteps s1' s2' S.w).fInv hWy_eq
          rw [(evalSteps s1' s2' S.w).left_inv, (evalSteps s1' s2' S.w).left_inv] at this
          exact this.symm
        rw [hx_eq]; exact ⟨y.isLt, hy_mem⟩
    S_fin := fun x ⟨hx, hmem⟩ => by
      have hx_eq : x = embedFin ⟨x.val, hx⟩ := Fin.ext rfl
      have h := hW_pow_agree S.m_S ⟨x.val, hx⟩ hmem
      rw [hx_eq, h.1, h.2, (S.S_fin _ hmem).1, (S.S_fin _ hmem).2]
      exact ⟨rfl, rfl⟩
    bad_b := bad_b'
    bad_ib := bad_ib'
    supp_in_bad := fun u hu => by
      by_cases hu_lt : u.val < S.k
      · have hu_old : S.s2.v ⟨u.val, hu_lt⟩ ≠ 0 := by simpa [s2', spliceS2, hu_lt] using hu
        have h := S.supp_in_bad ⟨u.val, hu_lt⟩ hu_old
        have hne : u.val ≠ a.val := fun heq => by
          have hu_eq : (⟨u.val, hu_lt⟩ : Fin S.k) = a := Fin.ext heq
          rw [hu_eq] at h; exact hsafe.2.1 h.1
        have hf : s2'.f u = embedFin (S.s2.f ⟨u.val, hu_lt⟩) := by
          apply Fin.ext; simp [s2', spliceS2, hu_lt, hne, embedFin]
        rw [hf]
        exact ⟨⟨hu_lt, h.1⟩, ⟨(S.s2.f ⟨u.val, hu_lt⟩).isLt, h.2⟩⟩
      · exfalso; simp [s2', spliceS2, hu_lt] at hu
    reaches_in_S := fun x hr => by
      rcases reachesSupp_splice hd1 hsafe.2.1 hsafe.2.2 S.supp_in_bad S.w S.bcone x hr with ⟨hx, hrold⟩
      exact ⟨hx, S.reaches_in_S ⟨x.val, hx⟩ hrold⟩
    S_stays := fun x ⟨hx, hmem⟩ => by
      have hx_eq : x = embedFin ⟨x.val, hx⟩ := Fin.ext rfl
      rw [hx_eq]; exact hstays_lift S.w ⟨x.val, hx⟩ (S.S_stays ⟨x.val, hx⟩ hmem)
    bcone := by
      have haux : ∀ (w0 : List WordStep), BackwardConeIn S.s1 S.s2 S.bad_b S.bad_ib w0 →
          BackwardConeIn s1' s2' bad_b' bad_ib' w0 := by
        intro w0
        induction w0 with
        | nil => intro _; trivial
        | cons s rest ih =>
          rintro ⟨hhead, htail⟩
          refine ⟨?_, ih htail⟩
          intro x hr
          rcases reachesSupp_splice hd1 hsafe.2.1 hsafe.2.2 S.supp_in_bad (s :: rest) ⟨hhead, htail⟩ x hr with ⟨hx, hrold⟩
          have h1 := hhead ⟨x.val, hx⟩ hrold
          cases s with
          | a => trivial
          | ia => trivial
          | b => exact ⟨hx, h1⟩
          | ib => exact ⟨hx, h1⟩
      exact haux S.w S.bcone
    iWr := embedFin S.iWr
    LWr := S.LWr
    dWr := S.dWr
    hdWr := S.hdWr
    hWr_f := by rw [(hWr_pow_agree S.LWr (Nat.le_refl _)).1, S.hWr_f]
    hWr_v := by rw [(hWr_pow_agree S.LWr (Nat.le_refl _)).2, S.hWr_v]
    Wr_stays := fun r hr => by
      rw [(hWr_pow_agree r (by omega)).1]
      exact hstays_lift (flipSteps S.w) _ (S.Wr_stays r hr)
  }

/-- Insert a `d`-block (`d = 1` or `d = p`) into Cycle 1 at a safe fixed point `c1 pos` (`pos < q1`). -/
def IsolatedState.insertBlock1 {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q1) (hd : d = 1 ∨ d = p)
    (hsafe : S.IsSafe (S.c1 pos)) : IsolatedState p hp :=
  have hd1 : d ≥ 1 := by omega
  let a := S.c1 pos
  let s1' := spliceS1 S.s1 d hd1
  let s2' := spliceS2 S.s2 a d hd1
  let t' := spliceT S.t a d hd1
  let S_set' : Fin (S.k + d) → Prop := fun x => ∃ hx : x.val < S.k, S.S_set ⟨x.val, hx⟩
  let bad_b' : Fin (S.k + d) → Prop := fun x => ∃ hx : x.val < S.k, S.bad_b ⟨x.val, hx⟩
  let bad_ib' : Fin (S.k + d) → Prop := fun x => ∃ hx : x.val < S.k, S.bad_ib ⟨x.val, hx⟩
  have hva0 : S.s2.v a = 0 := Classical.byContradiction fun hne => hsafe.2.1 (S.supp_in_bad a hne).1
  have hW_agree : ∀ x : Fin S.k, S.S_set x →
      (evalSteps s1' s2' S.w).f (embedFin x) = embedFin ((evalSteps S.s1 S.s2 S.w).f x) ∧
      (evalSteps s1' s2' S.w).v (embedFin x) = (evalSteps S.s1 S.s2 S.w).v x := by
    intro x hx
    have h := traceWord_splice_agree S.s1_v0 hd1 hsafe.2.1 hsafe.2.2 S.w x (S.S_stays x hx)
    rw [traceWord_eq_evalSteps, traceWord_eq_evalSteps] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hW_pow_agree : ∀ n (x : Fin S.k), S.S_set x →
      (gpow (evalSteps s1' s2' S.w) n).f (embedFin x) = embedFin ((gpow (evalSteps S.s1 S.s2 S.w) n).f x) ∧
      (gpow (evalSteps s1' s2' S.w) n).v (embedFin x) = (gpow (evalSteps S.s1 S.s2 S.w) n).v x := by
    intro n
    induction n with
    | zero => intro x _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro x hx
      have hcomm1 : gpow (evalSteps s1' s2' S.w) (n + 1) = evalSteps s1' s2' S.w ⋆ gpow (evalSteps s1' s2' S.w) n := by
        rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
      have hcomm2 : gpow (evalSteps S.s1 S.s2 S.w) (n + 1) = evalSteps S.s1 S.s2 S.w ⋆ gpow (evalSteps S.s1 S.s2 S.w) n := by
        rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
      have hmem_n : ∀ m (y : Fin S.k), S.S_set y → S.S_set ((gpow (evalSteps S.s1 S.s2 S.w) m).f y) := by
        intro m; induction m with
        | zero => intro y hy; exact hy
        | succ m ihm =>
          intro y hy
          have hc : gpow (evalSteps S.s1 S.s2 S.w) (m + 1) = evalSteps S.s1 S.s2 S.w ⋆ gpow (evalSteps S.s1 S.s2 S.w) m := by
            rw [show m + 1 = 1 + m by omega, gpow_add, gpow_one]
          rw [hc, zperm_mul_f]; exact (S.S_inv _).mp (ihm y hy)
      have h1 := ih x hx
      have h2 := hW_agree _ (hmem_n n x hx)
      rw [hcomm1, hcomm2, zperm_mul_f, zperm_mul_f, zperm_mul_v, zperm_mul_v, h1.1, h1.2, h2.1, h2.2]
      exact ⟨rfl, rfl⟩
  have hWr_pow_agree : ∀ r, r ≤ S.LWr →
      (gpow (evalSteps s1' s2' (flipSteps S.w)) r).f (embedFin S.iWr) =
        embedFin ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr) ∧
      (gpow (evalSteps s1' s2' (flipSteps S.w)) r).v (embedFin S.iWr) =
        (gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).v S.iWr := by
    intro r hr
    induction r with
    | zero => exact ⟨rfl, rfl⟩
    | succ r ih =>
      have hcomm1 : gpow (evalSteps s1' s2' (flipSteps S.w)) (r + 1) =
          evalSteps s1' s2' (flipSteps S.w) ⋆ gpow (evalSteps s1' s2' (flipSteps S.w)) r := by
        rw [show r + 1 = 1 + r by omega, gpow_add, gpow_one]
      have hcomm2 : gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) (r + 1) =
          evalSteps S.s1 S.s2 (flipSteps S.w) ⋆ gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r := by
        rw [show r + 1 = 1 + r by omega, gpow_add, gpow_one]
      have h1 := ih (by omega)
      have h2 := traceWord_splice_agree S.s1_v0 hd1 hsafe.2.1 hsafe.2.2 (flipSteps S.w) _ (S.Wr_stays r (by omega))
      rw [traceWord_eq_evalSteps, traceWord_eq_evalSteps] at h2
      have h2f : (evalSteps s1' s2' (flipSteps S.w)).f (embedFin ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr)) =
                 embedFin ((evalSteps S.s1 S.s2 (flipSteps S.w)).f ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr)) :=
        congrArg Prod.fst h2
      have h2v : (evalSteps s1' s2' (flipSteps S.w)).v (embedFin ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr)) =
                 (evalSteps S.s1 S.s2 (flipSteps S.w)).v ((gpow (evalSteps S.s1 S.s2 (flipSteps S.w)) r).f S.iWr) :=
        congrArg Prod.snd h2
      rw [hcomm1, hcomm2, zperm_mul_f, zperm_mul_f, zperm_mul_v, zperm_mul_v, h1.1, h1.2, h2f, h2v]
      exact ⟨rfl, rfl⟩
  have hstays_lift : ∀ (w0 : List WordStep) (x : Fin S.k),
      WordStaysIn S.s1 S.s2 S.bad_b S.bad_ib w0 x →
      WordStaysIn s1' s2' bad_b' bad_ib' w0 (embedFin x) := by
    intro w0
    induction w0 with
    | nil => intro x _; trivial
    | cons s rest ih =>
      intro x ⟨hs, hrest⟩
      constructor
      · cases s with
        | a => trivial
        | ia => trivial
        | b => exact ⟨x.isLt, hs⟩
        | ib => exact ⟨x.isLt, hs⟩
      · have hstep_f : (evalStep s1' s2' s).f (embedFin x) = embedFin ((evalStep S.s1 S.s2 s).f x) := by
          cases s with
          | a => apply Fin.ext; simp [s1', evalStep, spliceS1, embedFin, x.isLt]
          | ia => apply Fin.ext; simp [s1', evalStep, spliceS1, embedFin, x.isLt, zperm_inv_f]
          | b =>
            have hne : x.val ≠ a.val := fun h => by
              have hxe : x = a := Fin.ext h; rw [hxe] at hs; exact hsafe.2.1 hs
            apply Fin.ext; simp [s2', evalStep, spliceS2, embedFin, x.isLt, hne]
          | ib =>
            have hne : x.val ≠ (S.s2.f a).val := fun h => by
              have hxe : x = S.s2.f a := Fin.ext h; rw [hxe] at hs; exact hsafe.2.2 hs
            apply Fin.ext; simp [s2', evalStep, spliceS2, embedFin, x.isLt, hne, zperm_inv_f]
        rw [hstep_f]; exact ih _ hrest
  {
    k := S.k + d
    s1 := s1'
    s2 := s2'
    t := t'
    t_invol := fun x => by
      apply Fin.ext
      by_cases hx : x.val < S.k
      · by_cases hxa : x.val = a.val
        · simp [t', spliceT, hxa, show ¬ (S.k + d - 1 < S.k) by omega, embedFin]
        · have hne : (S.t ⟨x.val, hx⟩).val ≠ a.val := fun heq => by
            have := congrArg S.t (Fin.ext heq); rw [S.t_invol, hsafe.1] at this; exact hxa (congrArg Fin.val this)
          simp [t', spliceT, hx, hxa, embedFin, (S.t ⟨x.val, hx⟩).isLt, hne, S.t_invol]
      · by_cases hxe : x.val = S.k + d - 1
        · have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          simp [t', spliceT, hxe, h1, embedFin, a.isLt]
        · simp [t', spliceT, hx, hxe]
    s1_v0 := fun _ => rfl
    s1_mul_s2_f := fun x => by
      apply Fin.ext
      by_cases hx : x.val < S.k
      · by_cases hxa : x.val = a.val
        · simp [s1', s2', t', spliceS1, spliceS2, spliceT, hxa, show ¬ (S.k < S.k) by omega]
        · simp [s1', s2', t', spliceS1, spliceS2, spliceT, hx, hxa, embedFin, (S.s2.f ⟨x.val, hx⟩).isLt, S.s1_mul_s2_f]
      · by_cases hlt : x.val + 1 < S.k + d
        · have h1 : ¬ (x.val + 1 < S.k) := by omega
          have h2 : ¬ (x.val + 1 = S.k) := by omega
          have h3 : ¬ (x.val = S.k + d - 1) := by omega
          simp [s1', s2', t', spliceS1, spliceS2, spliceT, hx, hlt, h1, h2, h3]
        · have hxlt := x.isLt
          have heq : x.val = S.k + d - 1 := by omega
          have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          have h2 : ¬ (S.k + d - 1 + 1 < S.k + d) := by omega
          simp [s1', s2', t', spliceS1, spliceS2, spliceT, heq, h1, h2, embedFin, (S.s2.f a).isLt, S.s1_mul_s2_f]
          exact congrArg Fin.val hsafe.1
    vt_skew := fun x => by
      by_cases hx : x.val < S.k
      · by_cases hxa : x.val = a.val
        · have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          have hx_eq : (⟨x.val, hx⟩ : Fin S.k) = a := Fin.ext hxa
          simp [s2', t', spliceS2, spliceT, hxa, h1, hva0]
        · have hne : (S.t ⟨x.val, hx⟩).val ≠ a.val := fun heq => by
            have := congrArg S.t (Fin.ext heq); rw [S.t_invol, hsafe.1] at this; exact hxa (congrArg Fin.val this)
          simp [s2', t', spliceS2, spliceT, hx, hxa, embedFin, (S.t ⟨x.val, hx⟩).isLt, S.vt_skew]
      · by_cases hxe : x.val = S.k + d - 1
        · have h1 : ¬ (S.k + d - 1 < S.k) := by omega
          simp [s2', t', spliceS2, spliceT, hxe, h1, embedFin, a.isLt, hva0]
        · simp [s2', t', spliceS2, spliceT, hx, hxe]
    s1_ord := spliceS1_hasOrder S.s1_v0 S.s1_ord hd
    q0 := S.q0
    q1 := S.q1 + d
    hq0 := S.hq0
    hq1 := by have := S.hq1; omega
    c0 := fun n => embedFin (S.c0 n)
    c1 := spliceCycle S.q1 S.c1 pos d hd1
    c0_step := fun n => by
      have hne : (S.c0 n).val ≠ a.val := fun heq => S.c0_c1_disj n pos (Fin.ext heq)
      apply Fin.ext; simp [s2', spliceS2, embedFin, (S.c0 n).isLt, hne, S.c0_step n]
    c1_step := spliceCycle_step S.q1 S.c1_step S.c1_per S.c1_inj pos d hpos hd1
    c0_per := fun n => congrArg embedFin (S.c0_per n)
    c1_per := spliceCycle_per S.q1 S.c1 pos d hd1
    c0_inj := fun x y hx hy heq => S.c0_inj x y hx hy (embedFin_inj heq)
    c1_inj := spliceCycle_inj S.q1 S.c1_inj pos d hpos hd1
    c0_c1_disj := fun x y heq => by
      simp only [spliceCycle] at heq
      split at heq
      · exact S.c0_c1_disj x _ (embedFin_inj heq)
      · split at heq
        · have h1 := congrArg Fin.val heq; have h2 := (S.c0 x).isLt; dsimp only [embedFin] at h1; omega
        · exact S.c0_c1_disj x _ (embedFin_inj heq)
    cover := fun x => by
      by_cases hx : x.val < S.k
      · rcases S.cover ⟨x.val, hx⟩ with ⟨u, hu, hcu⟩ | ⟨v, hv, hcv⟩
        · left; exact ⟨u, hu, Fin.ext (by simp [embedFin, hcu])⟩
        · by_cases hle : v ≤ pos
          · right; refine ⟨v, by omega, ?_⟩
            simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : v < S.q1 + d), hle, ↓reduceIte, hcv]
            exact Fin.ext rfl
          · right; refine ⟨v + d, by omega, ?_⟩
            simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : v + d < S.q1 + d),
              show ¬ (v + d ≤ pos) by omega, show ¬ (v + d ≤ pos + d) by omega, ↓reduceIte, ↓reduceDIte,
              show v + d - d = v by omega, hcv]
            exact Fin.ext rfl
      · right; refine ⟨pos + 1 + (x.val - S.k), by omega, ?_⟩
        simp only [spliceCycle, Nat.mod_eq_of_lt (by omega : pos + 1 + (x.val - S.k) < S.q1 + d),
          show ¬ (pos + 1 + (x.val - S.k) ≤ pos) by omega,
          show pos + 1 + (x.val - S.k) ≤ pos + d by omega, ↓reduceIte, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
    j1 := S.j1
    j2 := S.j2
    hj1 := S.hj1
    hj2 := S.hj2
    c0_vj1 := by simp [s2', spliceS2, embedFin, (S.c0 S.j1).isLt, S.c0_vj1]
    c0_vj2 := by simp [s2', spliceS2, embedFin, (S.c0 S.j2).isLt, S.c0_vj2]
    c0_vother := fun n hn hne1 hne2 => by
      simp [s2', spliceS2, embedFin, (S.c0 n).isLt, S.c0_vother n hn hne1 hne2]
    c1_vsum := by rw [spliceCycle_vsum S.q1 a pos d hpos hd1, S.c1_vsum]
    w := S.w
    S_set := S_set'
    m_S := S.m_S
    hm_S := S.hm_S
    S_inv := fun x => by
      constructor
      · rintro ⟨hx, hmem⟩
        have h := hW_agree ⟨x.val, hx⟩ hmem
        have hx_eq : x = embedFin ⟨x.val, hx⟩ := Fin.ext rfl
        rw [hx_eq, h.1]
        exact ⟨((evalSteps S.s1 S.s2 S.w).f ⟨x.val, hx⟩).isLt, (S.S_inv _).mp hmem⟩
      · intro hmem_fx
        rcases hmem_fx with ⟨hfx_lt, hfx_mem⟩
        let y : Fin S.k := (evalSteps S.s1 S.s2 S.w).fInv ⟨((evalSteps s1' s2' S.w).f x).val, hfx_lt⟩
        have hy_mem : S.S_set y := (S.S_inv y).mpr (by simpa [y, (evalSteps S.s1 S.s2 S.w).right_inv] using hfx_mem)
        have hWy := (hW_agree y hy_mem).1
        have hWy_eq : (evalSteps s1' s2' S.w).f (embedFin y) = (evalSteps s1' s2' S.w).f x := by
          rw [hWy]; apply Fin.ext; simp [y, embedFin, (evalSteps S.s1 S.s2 S.w).right_inv]
        have hx_eq : x = embedFin y := by
          have := congrArg (evalSteps s1' s2' S.w).fInv hWy_eq
          rw [(evalSteps s1' s2' S.w).left_inv, (evalSteps s1' s2' S.w).left_inv] at this
          exact this.symm
        rw [hx_eq]; exact ⟨y.isLt, hy_mem⟩
    S_fin := fun x ⟨hx, hmem⟩ => by
      have hx_eq : x = embedFin ⟨x.val, hx⟩ := Fin.ext rfl
      have h := hW_pow_agree S.m_S ⟨x.val, hx⟩ hmem
      rw [hx_eq, h.1, h.2, (S.S_fin _ hmem).1, (S.S_fin _ hmem).2]
      exact ⟨rfl, rfl⟩
    bad_b := bad_b'
    bad_ib := bad_ib'
    supp_in_bad := fun u hu => by
      by_cases hu_lt : u.val < S.k
      · have hu_old : S.s2.v ⟨u.val, hu_lt⟩ ≠ 0 := by simpa [s2', spliceS2, hu_lt] using hu
        have h := S.supp_in_bad ⟨u.val, hu_lt⟩ hu_old
        have hne : u.val ≠ a.val := fun heq => by
          have hu_eq : (⟨u.val, hu_lt⟩ : Fin S.k) = a := Fin.ext heq
          rw [hu_eq] at h; exact hsafe.2.1 h.1
        have hf : s2'.f u = embedFin (S.s2.f ⟨u.val, hu_lt⟩) := by
          apply Fin.ext; simp [s2', spliceS2, hu_lt, hne, embedFin]
        rw [hf]
        exact ⟨⟨hu_lt, h.1⟩, ⟨(S.s2.f ⟨u.val, hu_lt⟩).isLt, h.2⟩⟩
      · exfalso; simp [s2', spliceS2, hu_lt] at hu
    reaches_in_S := fun x hr => by
      rcases reachesSupp_splice hd1 hsafe.2.1 hsafe.2.2 S.supp_in_bad S.w S.bcone x hr with ⟨hx, hrold⟩
      exact ⟨hx, S.reaches_in_S ⟨x.val, hx⟩ hrold⟩
    S_stays := fun x ⟨hx, hmem⟩ => by
      have hx_eq : x = embedFin ⟨x.val, hx⟩ := Fin.ext rfl
      rw [hx_eq]; exact hstays_lift S.w ⟨x.val, hx⟩ (S.S_stays ⟨x.val, hx⟩ hmem)
    bcone := by
      have haux : ∀ (w0 : List WordStep), BackwardConeIn S.s1 S.s2 S.bad_b S.bad_ib w0 →
          BackwardConeIn s1' s2' bad_b' bad_ib' w0 := by
        intro w0
        induction w0 with
        | nil => intro _; trivial
        | cons s rest ih =>
          rintro ⟨hhead, htail⟩
          refine ⟨?_, ih htail⟩
          intro x hr
          rcases reachesSupp_splice hd1 hsafe.2.1 hsafe.2.2 S.supp_in_bad (s :: rest) ⟨hhead, htail⟩ x hr with ⟨hx, hrold⟩
          have h1 := hhead ⟨x.val, hx⟩ hrold
          cases s with
          | a => trivial
          | ia => trivial
          | b => exact ⟨hx, h1⟩
          | ib => exact ⟨hx, h1⟩
      exact haux S.w S.bcone
    iWr := embedFin S.iWr
    LWr := S.LWr
    dWr := S.dWr
    hdWr := S.hdWr
    hWr_f := by rw [(hWr_pow_agree S.LWr (Nat.le_refl _)).1, S.hWr_f]
    hWr_v := by rw [(hWr_pow_agree S.LWr (Nat.le_refl _)).2, S.hWr_v]
    Wr_stays := fun r hr => by
      rw [(hWr_pow_agree r (by omega)).1]
      exact hstays_lift (flipSteps S.w) _ (S.Wr_stays r hr)
  }

/-- Safety preservation for `insertBlock0`: new interior vertices `pos + 1 .. pos + d - 1` are safe,
    and all old safe vertices `u ≠ pos` in `c0` and all old safe vertices in `c1` stay safe! -/
theorem insertBlock0_new_safe {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q0) (hd : d = 1 ∨ d = p) (hsafe : S.IsSafe (S.c0 pos))
    (j : Nat) (hj : j + 1 < d) :
    (S.insertBlock0 pos d hpos hd hsafe).IsSafe ((S.insertBlock0 pos d hpos hd hsafe).c0 (pos + 1 + j)) := by
  have hd1 : d ≥ 1 := by omega
  have hval : ((S.insertBlock0 pos d hpos hd hsafe).c0 (pos + 1 + j)).val = S.k + j := by
    simp only [IsolatedState.insertBlock0, spliceCycle,
      Nat.mod_eq_of_lt (by omega : pos + 1 + j < S.q0 + d),
      show ¬ (pos + 1 + j ≤ pos) by omega, show pos + 1 + j ≤ pos + d by omega, ↓reduceIte, ↓reduceDIte]
    omega
  have hc_eq : (S.insertBlock0 pos d hpos hd hsafe).c0 (pos + 1 + j) = ⟨S.k + j, by omega⟩ := Fin.ext hval
  rw [hc_eq]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [IsolatedState.insertBlock0, spliceT,
      show ¬ (S.k + j < S.k) by omega, show ¬ (S.k + j = S.k + d - 1) by omega, ↓reduceDIte, ↓reduceIte]
  · rintro ⟨hlt, _⟩; dsimp only at hlt; omega
  · rintro ⟨hlt, _⟩
    have hstep : ((S.insertBlock0 pos d hpos hd hsafe).s2.f ⟨S.k + j, by omega⟩).val = S.k + j + 1 := by
      simp only [IsolatedState.insertBlock0, spliceS2,
        show ¬ (S.k + j < S.k) by omega, show S.k + j + 1 < S.k + d by omega, ↓reduceDIte]
    omega

theorem insertBlock0_old_c0_safe {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q0) (hd : d = 1 ∨ d = p) (hsafe : S.IsSafe (S.c0 pos))
    (u : Nat) (hu : u < S.q0) (hne : u ≠ pos) (hu_safe : S.IsSafe (S.c0 u)) :
    let S' := S.insertBlock0 pos d hpos hd hsafe
    S'.IsSafe (S'.c0 (if u < pos then u else u + d)) := by
  have hd1 : d ≥ 1 := by omega
  have hne_val : (S.c0 u).val ≠ (S.c0 pos).val := fun h => hne (S.c0_inj u pos hu hpos (Fin.ext h))
  have hc_eq : (S.insertBlock0 pos d hpos hd hsafe).c0 (if u < pos then u else u + d) = embedFin (S.c0 u) := by
    by_cases hlt : u < pos
    · simp only [hlt, ↓reduceIte, IsolatedState.insertBlock0, spliceCycle,
        Nat.mod_eq_of_lt (by omega : u < S.q0 + d), show u ≤ pos by omega]
    · simp only [hlt, ↓reduceIte, IsolatedState.insertBlock0, spliceCycle,
        Nat.mod_eq_of_lt (by omega : u + d < S.q0 + d),
        show ¬ (u + d ≤ pos) by omega, show ¬ (u + d ≤ pos + d) by omega, ↓reduceDIte,
        show u + d - d = u by omega]
  dsimp only
  rw [hc_eq]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp [IsolatedState.insertBlock0, spliceT, embedFin, (S.c0 u).isLt, hne_val, hu_safe.1]
  · rintro ⟨_, hb⟩; exact hu_safe.2.1 hb
  · have hsf : (S.insertBlock0 pos d hpos hd hsafe).s2.f (embedFin (S.c0 u)) = embedFin (S.s2.f (S.c0 u)) := by
      apply Fin.ext; simp [IsolatedState.insertBlock0, spliceS2, embedFin, (S.c0 u).isLt, hne_val]
    rw [hsf]; rintro ⟨_, hib⟩; exact hu_safe.2.2 hib

theorem insertBlock0_old_c1_safe {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q0) (hd : d = 1 ∨ d = p) (hsafe : S.IsSafe (S.c0 pos))
    (v : Nat) (hv_safe : S.IsSafe (S.c1 v)) :
    let S' := S.insertBlock0 pos d hpos hd hsafe
    S'.IsSafe (S'.c1 v) := by
  have hne_val : (S.c1 v).val ≠ (S.c0 pos).val := fun h => S.c0_c1_disj pos v (Fin.ext h.symm)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp [IsolatedState.insertBlock0, spliceT, embedFin, (S.c1 v).isLt, hne_val, hv_safe.1]
  · rintro ⟨_, hb⟩; exact hv_safe.2.1 hb
  · have hsf : (S.insertBlock0 pos d hpos hd hsafe).s2.f (embedFin (S.c1 v)) = embedFin (S.s2.f (S.c1 v)) := by
      apply Fin.ext; simp [IsolatedState.insertBlock0, spliceS2, embedFin, (S.c1 v).isLt, hne_val]
    change ¬ (S.insertBlock0 pos d hpos hd hsafe).bad_ib ((S.insertBlock0 pos d hpos hd hsafe).s2.f (embedFin (S.c1 v)))
    rw [hsf]; rintro ⟨_, hib⟩; exact hv_safe.2.2 hib

theorem insertBlock1_new_safe {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q1) (hd : d = 1 ∨ d = p) (hsafe : S.IsSafe (S.c1 pos))
    (j : Nat) (hj : j + 1 < d) :
    (S.insertBlock1 pos d hpos hd hsafe).IsSafe ((S.insertBlock1 pos d hpos hd hsafe).c1 (pos + 1 + j)) := by
  have hd1 : d ≥ 1 := by omega
  have hval : ((S.insertBlock1 pos d hpos hd hsafe).c1 (pos + 1 + j)).val = S.k + j := by
    simp only [IsolatedState.insertBlock1, spliceCycle,
      Nat.mod_eq_of_lt (by omega : pos + 1 + j < S.q1 + d),
      show ¬ (pos + 1 + j ≤ pos) by omega, show pos + 1 + j ≤ pos + d by omega, ↓reduceIte, ↓reduceDIte]
    omega
  have hc_eq : (S.insertBlock1 pos d hpos hd hsafe).c1 (pos + 1 + j) = ⟨S.k + j, by omega⟩ := Fin.ext hval
  rw [hc_eq]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [IsolatedState.insertBlock1, spliceT,
      show ¬ (S.k + j < S.k) by omega, show ¬ (S.k + j = S.k + d - 1) by omega, ↓reduceDIte, ↓reduceIte]
  · rintro ⟨hlt, _⟩; dsimp only at hlt; omega
  · rintro ⟨hlt, _⟩
    have hstep : ((S.insertBlock1 pos d hpos hd hsafe).s2.f ⟨S.k + j, by omega⟩).val = S.k + j + 1 := by
      simp only [IsolatedState.insertBlock1, spliceS2,
        show ¬ (S.k + j < S.k) by omega, show S.k + j + 1 < S.k + d by omega, ↓reduceDIte]
    omega

theorem insertBlock1_old_c1_safe {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos d : Nat) (hpos : pos < S.q1) (hd : d = 1 ∨ d = p) (hsafe : S.IsSafe (S.c1 pos))
    (v : Nat) (hv : v < S.q1) (hne : v ≠ pos) (hv_safe : S.IsSafe (S.c1 v)) :
    let S' := S.insertBlock1 pos d hpos hd hsafe
    S'.IsSafe (S'.c1 (if v < pos then v else v + d)) := by
  have hd1 : d ≥ 1 := by omega
  have hne_val : (S.c1 v).val ≠ (S.c1 pos).val := fun h => hne (S.c1_inj v pos hv hpos (Fin.ext h))
  have hc_eq : (S.insertBlock1 pos d hpos hd hsafe).c1 (if v < pos then v else v + d) = embedFin (S.c1 v) := by
    by_cases hlt : v < pos
    · simp only [hlt, ↓reduceIte, IsolatedState.insertBlock1, spliceCycle,
        Nat.mod_eq_of_lt (by omega : v < S.q1 + d), show v ≤ pos by omega]
    · simp only [hlt, ↓reduceIte, IsolatedState.insertBlock1, spliceCycle,
        Nat.mod_eq_of_lt (by omega : v + d < S.q1 + d),
        show ¬ (v + d ≤ pos) by omega, show ¬ (v + d ≤ pos + d) by omega, ↓reduceDIte,
        show v + d - d = v by omega]
  dsimp only
  rw [hc_eq]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    simp [IsolatedState.insertBlock1, spliceT, embedFin, (S.c1 v).isLt, hne_val, hv_safe.1]
  · rintro ⟨_, hb⟩; exact hv_safe.2.1 hb
  · have hsf : (S.insertBlock1 pos d hpos hd hsafe).s2.f (embedFin (S.c1 v)) = embedFin (S.s2.f (S.c1 v)) := by
      apply Fin.ext; simp [IsolatedState.insertBlock1, spliceS2, embedFin, (S.c1 v).isLt, hne_val]
    rw [hsf]; rintro ⟨_, hib⟩; exact hv_safe.2.2 hib

theorem list_nodup_map_inj_on {α β : Type} {f : α → β} :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: rest, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, list_nodup_map_inj_on hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
    subst this; exact hnd.1 hx

/-- Grow Cycle 0 by `+r` using `r` pairwise distinct safe positions in `c0`,
    preserving `q1` and all safe positions in `c1`. -/
theorem grow0_by_list {p : Nat} {hp : p ≥ 3} :
    ∀ (n : Nat) (L : List Nat) (S : IsolatedState p hp),
      L.length = n →
      (∀ u ∈ L, u < S.q0 ∧ S.IsSafe (S.c0 u)) →
      L.Nodup →
      ∃ S' : IsolatedState p hp, S'.q0 = S.q0 + n ∧ S'.q1 = S.q1 ∧
        (∀ v, S.IsSafe (S.c1 v) → S'.IsSafe (S'.c1 v)) := by
  intro n
  induction n with
  | zero =>
    intro L S hlen _ _
    exact ⟨S, by omega, rfl, fun _ h => h⟩
  | succ n ih =>
    intro L S hlen hsafe hnd
    cases L with
    | nil => simp at hlen
    | cons a rest =>
      rw [List.nodup_cons] at hnd
      have ha := hsafe a (List.mem_cons_self ..)
      let S1 := S.insertBlock0 a 1 ha.1 (Or.inl rfl) ha.2
      let rest' := rest.map fun u => if u < a then u else u + 1
      have hsafe' : ∀ u' ∈ rest', u' < S1.q0 ∧ S1.IsSafe (S1.c0 u') := by
        intro u' hu'
        rcases List.mem_map.mp hu' with ⟨u, hu_mem, rfl⟩
        have hu := hsafe u (List.mem_cons_of_mem a hu_mem)
        have hne : u ≠ a := fun h => hnd.1 (h ▸ hu_mem)
        exact ⟨by show (if u < a then u else u + 1) < S.q0 + 1; split <;> omega,
               insertBlock0_old_c0_safe S a 1 ha.1 (Or.inl rfl) ha.2 u hu.1 hne hu.2⟩
      have hnd' : rest'.Nodup :=
        list_nodup_map_inj_on hnd.2 fun u hu v hv heq => by
          have hua : u ≠ a := fun h => hnd.1 (h ▸ hu)
          have hva : v ≠ a := fun h => hnd.1 (h ▸ hv)
          by_cases h1 : u < a <;> by_cases h2 : v < a <;> simp [h1, h2] at heq <;> omega
      have hlen' : rest'.length = n := by simp [rest']; simp at hlen; omega
      rcases ih rest' S1 hlen' hsafe' hnd' with ⟨S', hq0', hq1', hc1'⟩
      have hS1q0 : S1.q0 = S.q0 + 1 := rfl
      refine ⟨S', by omega, hq1', fun v hv => hc1' v (insertBlock0_old_c1_safe S a 1 ha.1 (Or.inl rfl) ha.2 v hv)⟩

/-- Grow Cycle 1 by `+r` using `r` pairwise distinct safe positions in `c1`, preserving `q0`. -/
theorem grow1_by_list {p : Nat} {hp : p ≥ 3} :
    ∀ (n : Nat) (L : List Nat) (S : IsolatedState p hp),
      L.length = n →
      (∀ v ∈ L, v < S.q1 ∧ S.IsSafe (S.c1 v)) →
      L.Nodup →
      ∃ S' : IsolatedState p hp, S'.q0 = S.q0 ∧ S'.q1 = S.q1 + n := by
  intro n
  induction n with
  | zero =>
    intro L S hlen _ _
    exact ⟨S, rfl, by omega⟩
  | succ n ih =>
    intro L S hlen hsafe hnd
    cases L with
    | nil => simp at hlen
    | cons a rest =>
      rw [List.nodup_cons] at hnd
      have ha := hsafe a (List.mem_cons_self ..)
      let S1 := S.insertBlock1 a 1 ha.1 (Or.inl rfl) ha.2
      let rest' := rest.map fun v => if v < a then v else v + 1
      have hsafe' : ∀ v' ∈ rest', v' < S1.q1 ∧ S1.IsSafe (S1.c1 v') := by
        intro v' hv'
        rcases List.mem_map.mp hv' with ⟨v, hv_mem, rfl⟩
        have hv := hsafe v (List.mem_cons_of_mem a hv_mem)
        have hne : v ≠ a := fun h => hnd.1 (h ▸ hv_mem)
        exact ⟨by show (if v < a then v else v + 1) < S.q1 + 1; split <;> omega,
               insertBlock1_old_c1_safe S a 1 ha.1 (Or.inl rfl) ha.2 v hv.1 hne hv.2⟩
      have hnd' : rest'.Nodup :=
        list_nodup_map_inj_on hnd.2 fun u hu v hv heq => by
          have hua : u ≠ a := fun h => hnd.1 (h ▸ hu)
          have hva : v ≠ a := fun h => hnd.1 (h ▸ hv)
          by_cases h1 : u < a <;> by_cases h2 : v < a <;> simp [h1, h2] at heq <;> omega
      have hlen' : rest'.length = n := by simp [rest']; simp at hlen; omega
      rcases ih rest' S1 hlen' hsafe' hnd' with ⟨S', hq0', hq1'⟩
      have hS1q1 : S1.q1 = S.q1 + 1 := rfl
      exact ⟨S', hq0', by omega⟩

/-- Grow Cycle 0 by `c * p + r` (`c ≥ 1`, `r < p`) from a SINGLE safe position `pos` in `c0`! -/
theorem grow0_pblocks {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos : Nat) (hpos : pos < S.q0) (hsafe : S.IsSafe (S.c0 pos))
    (c r : Nat) (hc : c ≥ 1) (hr : r < p) :
    ∃ S' : IsolatedState p hp, S'.q0 = S.q0 + c * p + r ∧ S'.q1 = S.q1 ∧
      (∀ v, S.IsSafe (S.c1 v) → S'.IsSafe (S'.c1 v)) := by
  -- First insert c chained p-blocks, keeping track of the last block's start position!
  have hchain : ∀ m, m ≥ 1 → ∃ (Sm : IsolatedState p hp) (start : Nat),
      Sm.q0 = S.q0 + m * p ∧ Sm.q1 = S.q1 ∧
      start + (p - 1) ≤ Sm.q0 ∧
      (∀ j, j + 1 < p → Sm.IsSafe (Sm.c0 (start + j))) ∧
      (∀ v, S.IsSafe (S.c1 v) → Sm.IsSafe (Sm.c1 v)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        let S1 := S.insertBlock0 pos p hpos (Or.inr rfl) hsafe
        exact ⟨S1, pos + 1, by change S.q0 + p = S.q0 + 1 * p; omega, rfl,
          by change pos + 1 + (p - 1) ≤ S.q0 + p; omega,
          fun j hj => insertBlock0_new_safe S pos p hpos (Or.inr rfl) hsafe j hj,
          fun v hv => insertBlock0_old_c1_safe S pos p hpos (Or.inr rfl) hsafe v hv⟩
      · rcases ih (by omega) with ⟨Sm, st, hq0m, hq1m, hst_le, hst_safe, hc1m⟩
        have hst_lt : st < Sm.q0 := by omega
        have hst0 : Sm.IsSafe (Sm.c0 st) := by simpa using hst_safe 0 (by omega)
        let Sm1 := Sm.insertBlock0 st p hst_lt (Or.inr rfl) hst0
        refine ⟨Sm1, st + 1, ?_, hq1m, ?_, ?_, fun v hv => insertBlock0_old_c1_safe Sm st p hst_lt (Or.inr rfl) hst0 v (hc1m v hv)⟩
        · change Sm.q0 + p = S.q0 + (m + 1) * p; rw [hq0m, Nat.succ_mul]; omega
        · change st + 1 + (p - 1) ≤ Sm.q0 + p; omega
        · intro j hj; exact insertBlock0_new_safe Sm st p hst_lt (Or.inr rfl) hst0 j hj
  rcases hchain c hc with ⟨Sc, st, hq0c, hq1c, hst_le, hst_safe, hc1c⟩
  let L := (List.range r).map (fun j => st + j)
  have hsafeL : ∀ u ∈ L, u < Sc.q0 ∧ Sc.IsSafe (Sc.c0 u) := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨j, hj_mem, rfl⟩
    have hj : j < r := List.mem_range.mp hj_mem
    exact ⟨by omega, hst_safe j (by omega)⟩
  have hndL : L.Nodup :=
    list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega
  have hlen : L.length = r := by simp [L]
  rcases grow0_by_list r L Sc hlen hsafeL hndL with ⟨S', hq0', hq1', hc1'⟩
  exact ⟨S', by omega, by omega, fun v hv => hc1' v (hc1c v hv)⟩

/-- Grow Cycle 1 by `c * p + r` (`c ≥ 1`, `r < p`) from a SINGLE safe position `pos` in `c1`! -/
theorem grow1_pblocks {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (pos : Nat) (hpos : pos < S.q1) (hsafe : S.IsSafe (S.c1 pos))
    (c r : Nat) (hc : c ≥ 1) (hr : r < p) :
    ∃ S' : IsolatedState p hp, S'.q0 = S.q0 ∧ S'.q1 = S.q1 + c * p + r := by
  have hchain : ∀ m, m ≥ 1 → ∃ (Sm : IsolatedState p hp) (start : Nat),
      Sm.q0 = S.q0 ∧ Sm.q1 = S.q1 + m * p ∧
      start + (p - 1) ≤ Sm.q1 ∧
      (∀ j, j + 1 < p → Sm.IsSafe (Sm.c1 (start + j))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        let S1 := S.insertBlock1 pos p hpos (Or.inr rfl) hsafe
        exact ⟨S1, pos + 1, rfl, by change S.q1 + p = S.q1 + 1 * p; omega,
          by change pos + 1 + (p - 1) ≤ S.q1 + p; omega,
          fun j hj => insertBlock1_new_safe S pos p hpos (Or.inr rfl) hsafe j hj⟩
      · rcases ih (by omega) with ⟨Sm, st, hq0m, hq1m, hst_le, hst_safe⟩
        have hst_lt : st < Sm.q1 := by omega
        have hst0 : Sm.IsSafe (Sm.c1 st) := by simpa using hst_safe 0 (by omega)
        let Sm1 := Sm.insertBlock1 st p hst_lt (Or.inr rfl) hst0
        refine ⟨Sm1, st + 1, hq0m, ?_, ?_, ?_⟩
        · change Sm.q1 + p = S.q1 + (m + 1) * p; rw [hq1m, Nat.succ_mul]; omega
        · change st + 1 + (p - 1) ≤ Sm.q1 + p; omega
        · intro j hj; exact insertBlock1_new_safe Sm st p hst_lt (Or.inr rfl) hst0 j hj
  rcases hchain c hc with ⟨Sc, st, hq0c, hq1c, hst_le, hst_safe⟩
  let L := (List.range r).map (fun j => st + j)
  have hsafeL : ∀ v ∈ L, v < Sc.q1 ∧ Sc.IsSafe (Sc.c1 v) := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨j, hj_mem, rfl⟩
    have hj : j < r := List.mem_range.mp hj_mem
    exact ⟨by omega, hst_safe j (by omega)⟩
  have hndL : L.Nodup :=
    list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega
  have hlen : L.length = r := by simp [L]
  rcases grow1_by_list r L Sc hlen hsafeL hndL with ⟨S', hq0', hq1'⟩
  exact ⟨S', by omega, by omega⟩

/-- Corollary 1: From `S` with `L0` safe in `c0` and `L1` safe in `c1`, obtain EVERY `q`
    with `S.q0 ≤ q ≤ S.q0 + L0.length` and `S.q1 ≤ q ≤ S.q1 + L1.length`! -/
theorem IsolatedState.exists_in_range {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (L0 L1 : List Nat)
    (h0 : ∀ u ∈ L0, u < S.q0 ∧ S.IsSafe (S.c0 u)) (hnd0 : L0.Nodup)
    (h1 : ∀ v ∈ L1, v < S.q1 ∧ S.IsSafe (S.c1 v)) (hnd1 : L1.Nodup)
    (q : Nat) (hq : q ≥ 3) (hq0_lo : S.q0 ≤ q) (hq0_hi : q ≤ S.q0 + L0.length)
    (hq1_lo : S.q1 ≤ q) (hq1_hi : q ≤ S.q1 + L1.length) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q hq)) := by
  let L0' := L0.take (q - S.q0)
  have h0' : ∀ u ∈ L0', u < S.q0 ∧ S.IsSafe (S.c0 u) := fun u hu => h0 u (List.mem_of_mem_take hu)
  have hnd0' : L0'.Nodup := List.Nodup.sublist (List.take_sublist _ _) hnd0
  have hlen0 : L0'.length = q - S.q0 := by simp [L0', List.length_take]; omega
  rcases grow0_by_list (q - S.q0) L0' S hlen0 h0' hnd0' with ⟨S1, hS1q0, hS1q1, hS1c1⟩
  let L1' := L1.take (q - S.q1)
  have h1' : ∀ v ∈ L1', v < S1.q1 ∧ S1.IsSafe (S1.c1 v) := fun v hv => by
    have hv1 := h1 v (List.mem_of_mem_take hv)
    exact ⟨by omega, hS1c1 v hv1.2⟩
  have hnd1' : L1'.Nodup := List.Nodup.sublist (List.take_sublist _ _) hnd1
  have hlen1 : L1'.length = q - S.q1 := by simp [L1', List.length_take]; omega
  rcases grow1_by_list (q - S.q1) L1' S1 hlen1 h1' hnd1' with ⟨S2, hS2q0, hS2q1⟩
  have hq_eq0 : S2.q0 = q := by omega
  have hq_eq1 : S2.q1 = q := by omega
  have hpoly := S2.toPolyhedron (by omega)
  subst hq_eq0
  exact hpoly

/-- Corollary 2: From `S` with `S.q0 = S.q1` and 1 safe position in each cycle,
    obtain ALL `q ≥ S.q0 + p`! -/
theorem IsolatedState.exists_ge_add_p {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (heq : S.q0 = S.q1)
    (pos0 pos1 : Nat) (hpos0 : pos0 < S.q0) (hsafe0 : S.IsSafe (S.c0 pos0))
    (hpos1 : pos1 < S.q1) (hsafe1 : S.IsSafe (S.c1 pos1))
    (q : Nat) (hq : q ≥ 3) (hge : q ≥ S.q0 + p) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q hq)) := by
  let diff := q - S.q0
  let c := diff / p
  let r := diff % p
  have hc : c ≥ 1 := by
    have : diff ≥ p := by omega
    exact Nat.div_pos this (by omega)
  have hr : r < p := Nat.mod_lt diff (by omega)
  have hdiv : p * c + r = diff := Nat.div_add_mod diff p
  rcases grow0_pblocks S pos0 hpos0 hsafe0 c r hc hr with ⟨S1, hS1q0, hS1q1, hS1c1⟩
  rcases grow1_pblocks S1 pos1 (by omega) (hS1c1 pos1 hsafe1) c r hc hr with ⟨S2, hS2q0, hS2q1⟩
  have hq_eq0 : S2.q0 = q := by rw [hS2q0, hS1q0, Nat.mul_comm c p]; omega
  have hq_eq1 : S2.q1 = q := by rw [hS2q1, hS1q1, Nat.mul_comm c p]; omega
  have hpoly := S2.toPolyhedron (by omega)
  subst hq_eq0
  exact hpoly

/-- Corollary 3: From `S` with `S.q0 = S.q1` and `p - 1` distinct safe positions in each cycle,
    obtain ALL `q ≥ S.q0`! -/
theorem IsolatedState.exists_all_ge {p : Nat} {hp : p ≥ 3} (S : IsolatedState p hp)
    (heq : S.q0 = S.q1)
    (L0 L1 : List Nat) (hL0 : L0.length ≥ p - 1) (hL1 : L1.length ≥ p - 1)
    (h0 : ∀ u ∈ L0, u < S.q0 ∧ S.IsSafe (S.c0 u)) (hnd0 : L0.Nodup)
    (h1 : ∀ v ∈ L1, v < S.q1 ∧ S.IsSafe (S.c1 v)) (hnd1 : L1.Nodup)
    (q : Nat) (hq : q ≥ 3) (hge : q ≥ S.q0) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q hq)) := by
  by_cases hsmall : q < S.q0 + p
  · exact S.exists_in_range L0 L1 h0 hnd0 h1 hnd1 q hq hge (by omega) (by omega) (by omega)
  · cases L0 with
    | nil => simp at hL0; omega
    | cons a0 _ =>
      cases L1 with
      | nil => simp at hL1; omega
      | cons a1 _ =>
        have ha0 := h0 a0 (List.mem_cons_self ..)
        have ha1 := h1 a1 (List.mem_cons_self ..)
        exact S.exists_ge_add_p heq a0 a1 ha0.1 ha0.2 ha1.1 ha1.2 q hq (by omega)

end IsolatedCoreEngine

/-! ## Section 4B: Computable Sound Checker for Finite Isolated Cores -/

section IsolatedCoreChecker

def getBool (l : List Bool) (i : Nat) : Bool := l.getD i false

def reachesSuppBool (s1 s2 : RawZP) : List WordStep → Nat → Bool
  | [], _ => false
  | s :: rest, x =>
    (match s with
     | .b => getInt s2.v x != 0
     | .ib => getInt s2.v (getNat s2.fInv x) != 0
     | _ => false) ||
    reachesSuppBool s1 s2 rest (getNat (RawZP.evalStep 0 s1 s2 s).f x)

def evalStepNat (s1 s2 : RawZP) : WordStep → Nat → Nat
  | .a, x => getNat s1.f x
  | .ia, x => getNat s1.fInv x
  | .b, x => getNat s2.f x
  | .ib, x => getNat s2.fInv x

def reachesSuppB (s1 s2 : RawZP) : List WordStep → Nat → Bool
  | [], _ => false
  | s :: rest, x =>
    (match s with
     | .b => getInt s2.v x != 0
     | .ib => getInt s2.v (getNat s2.fInv x) != 0
     | _ => false) ||
    reachesSuppB s1 s2 rest (evalStepNat s1 s2 s x)

def wordStaysInB (s1 s2 : RawZP) (bb bib : List Bool) : List WordStep → Nat → Bool
  | [], _ => true
  | s :: rest, x =>
    (match s with
     | .b => getBool bb x
     | .ib => getBool bib x
     | _ => true) &&
    wordStaysInB s1 s2 bb bib rest (evalStepNat s1 s2 s x)

def backwardConeInB (k : Nat) (s1 s2 : RawZP) (bb bib : List Bool) : List WordStep → Bool
  | [] => true
  | s :: rest =>
    ((List.range k).all fun x =>
      !reachesSuppB s1 s2 (s :: rest) x ||
      match s with
      | .b => getBool bb x
      | .ib => getBool bib x
      | _ => true) &&
    backwardConeInB k s1 s2 bb bib rest

def nodupB : List Nat → Bool
  | [] => true
  | x :: rest => !rest.contains x && nodupB rest

theorem nodupB_sound : ∀ {L : List Nat}, nodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, nodupB_sound h.2⟩
    have hc : rest.contains x = true := List.elem_eq_true_of_mem hmem
    rw [h.1] at hc; contradiction

theorem evalStepNat_sound {k : Nat} {s1 s2 : RawZP}
    (hs1 : s1.valid k = true) (hs2 : s2.valid k = true) (s : WordStep) (x : Fin k) :
    evalStepNat s1 s2 s x.val = ((evalStep (s1.toZPerm k hs1) (s2.toZPerm k hs2) s).f x).val := by
  cases s <;> rfl

theorem reachesSuppB_iff {k : Nat} {s1 s2 : RawZP}
    (hs1 : s1.valid k = true) (hs2 : s2.valid k = true) (w : List WordStep) :
    ∀ x : Fin k, reachesSuppB s1 s2 w x.val = true ↔
      ReachesSupp (s1.toZPerm k hs1) (s2.toZPerm k hs2) w x := by
  induction w with
  | nil => intro x; simp [reachesSuppB, ReachesSupp]
  | cons s rest ih =>
    intro x
    simp only [reachesSuppB, ReachesSupp, Bool.or_eq_true, evalStepNat_sound hs1 hs2 s x, ih]
    constructor
    · rintro (h | h)
      · left; cases s with
        | a => simp at h
        | ia => simp at h
        | b => exact bne_iff_ne.mp h
        | ib => exact bne_iff_ne.mp h
      · exact Or.inr h
    · rintro (h | h)
      · left; cases s with
        | a => exact False.elim h
        | ia => exact False.elim h
        | b => exact bne_iff_ne.mpr h
        | ib => exact bne_iff_ne.mpr h
      · exact Or.inr h

theorem wordStaysInB_sound {k : Nat} {s1 s2 : RawZP}
    (hs1 : s1.valid k = true) (hs2 : s2.valid k = true) (bb bib : List Bool) (w : List WordStep) :
    ∀ x : Fin k, wordStaysInB s1 s2 bb bib w x.val = true →
      WordStaysIn (s1.toZPerm k hs1) (s2.toZPerm k hs2)
        (fun i => getBool bb i.val = true) (fun i => getBool bib i.val = true) w x := by
  induction w with
  | nil => intro x _; trivial
  | cons s rest ih =>
    intro x h
    simp only [wordStaysInB, Bool.and_eq_true, evalStepNat_sound hs1 hs2 s x] at h
    refine ⟨?_, ih _ h.2⟩
    cases s with
    | a => trivial
    | ia => trivial
    | b => exact h.1
    | ib => exact h.1

theorem backwardConeInB_sound {k : Nat} {s1 s2 : RawZP}
    (hs1 : s1.valid k = true) (hs2 : s2.valid k = true) (bb bib : List Bool) (w : List WordStep) :
    backwardConeInB k s1 s2 bb bib w = true →
      BackwardConeIn (s1.toZPerm k hs1) (s2.toZPerm k hs2)
        (fun i => getBool bb i.val = true) (fun i => getBool bib i.val = true) w := by
  induction w with
  | nil => intro _; trivial
  | cons s rest ih =>
    intro h
    simp only [backwardConeInB, Bool.and_eq_true, List.all_range_iff, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, ih h.2⟩
    intro x hr
    have h1 := h.1 x.val x.isLt
    have hrb : reachesSuppB s1 s2 (s :: rest) x.val = true := (reachesSuppB_iff hs1 hs2 (s :: rest) x).mpr hr
    rcases h1 with hfalse | hgood
    · rw [hrb] at hfalse; contradiction
    · cases s with
      | a => trivial
      | ia => trivial
      | b => exact hgood
      | ib => exact hgood

/-- Pigeonhole on `Fin k`: if `f : Fin k → Fin k` is surjective, then `f` is injective! -/
theorem fin_inj_of_surj {k : Nat} (f : Fin k → Fin k) (hsurj : Function.Surjective f) :
    Function.Injective f := by
  let g : Fin k → Fin k := fun y => Classical.choose (hsurj y)
  have hfg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  -- g is injective; if f x1 = f x2 with x1 ≠ x2, then x1 and x2 can't both be in range(g),
  -- wait: g : Fin k → Fin k is injective, so if ∃ z not in range(g), we get Fin (k+1) → Fin k!
  have hg_inj : Function.Injective g := fun y1 y2 heq => by
    have := congrArg f heq; rwa [hfg, hfg] at this
  have hg_surj : Function.Surjective g := by
    intro z
    apply Classical.byContradiction
    intro hnot
    -- Build injection Fin (k + 1) → Fin k sending k ↦ z and i < k ↦ g i (wait: g : Fin k → Fin k misses z!)
    -- Actually easier: swap z with k-1 via an injection Fin (k+1) → Fin k?
    -- Wait: if z ∉ range(g), then Fin (k + 1) → Fin k is NOT directly from g; instead Fin k → Fin (k - 1) if k ≥ 1!
    cases k with
    | zero => exact Fin.elim0 z
    | succ m =>
      let g' : Fin (m + 1) → Fin m := fun i =>
        have hne : (g i).val ≠ z.val := fun heq => hnot ⟨i, Fin.ext heq⟩
        if hlt : (g i).val < z.val then ⟨(g i).val, by have := z.isLt; omega⟩
        else ⟨(g i).val - 1, by have := (g i).isLt; omega⟩
      apply fin_no_inj_succ m g'
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp only [g'] at hval
      have hnea : (g a).val ≠ z.val := fun heq => hnot ⟨a, Fin.ext heq⟩
      have hneb : (g b).val ≠ z.val := fun heq => hnot ⟨b, Fin.ext heq⟩
      by_cases ha : (g a).val < z.val <;> by_cases hb : (g b).val < z.val <;>
        simp [ha, hb] at hval
      · exact hg_inj (Fin.ext hval)
      · omega
      · omega
      · exact hg_inj (Fin.ext (by omega))
  intro x1 x2 heq
  rcases hg_surj x1 with ⟨y1, rfl⟩
  rcases hg_surj x2 with ⟨y2, rfl⟩
  rw [hfg, hfg] at heq
  rw [heq]

/-- Master computable checker for an isolated core of type `(p, q0)` covering ALL `q ≥ q0`! -/
def checkIsolatedCore (k p q0 x1 c0_start c1_start j1 j2 m_S iWr LWr : Nat)
    (w : List WordStep) (s1 s2 : RawZP) (t : List Nat)
    (S_mask bb bib : List Bool) (L0 L1 : List Nat) : Bool :=
  s1.valid k && s2.valid k && t.length == k &&
  q0 + q0 == k && q0 >= 3 &&
  checkExactOrder k s1 p x1 &&
  ((List.range k).all fun i =>
    getInt s1.v i == 0 &&
    getNat t i < k &&
    getNat t (getNat t i) == i &&
    getNat s1.f (getNat s2.f i) == getNat t i &&
    getInt s2.v (getNat t i) == -getInt s2.v i) &&
  c0_start < k && c1_start < k &&
  (let p0 := orbitStep s2 c0_start 0 q0; p0.1 == c0_start) &&
  (let p1 := orbitStep s2 c1_start 0 q0; p1.1 == c1_start && p1.2 == 0) &&
  ((List.range k).all fun x =>
    (List.range q0).any (fun a => (orbitStep s2 c0_start 0 a).1 == x) ||
    (List.range q0).any (fun b => (orbitStep s2 c1_start 0 b).1 == x)) &&
  j1 < j2 && j2 < q0 &&
  ((List.range q0).all fun n =>
    let vx := getInt s2.v (orbitStep s2 c0_start 0 n).1
    if n == j1 then vx == 1 else if n == j2 then vx == -1 else vx == 0) &&
  m_S >= 1 &&
  (let W := RawZP.evalSteps k s1 s2 w
   (List.range k).all fun i =>
     (getBool S_mask i == getBool S_mask (getNat W.f i)) &&
     (!getBool S_mask i || (let pw := orbitStep W i 0 m_S; pw.1 == i && pw.2 == 0))) &&
  ((List.range k).all fun i =>
    (getInt s2.v i == 0 || (getBool bb i && getBool bib (getNat s2.f i))) &&
    (!reachesSuppB s1 s2 w i || getBool S_mask i) &&
    (!getBool S_mask i || wordStaysInB s1 s2 bb bib w i)) &&
  backwardConeInB k s1 s2 bb bib w &&
  iWr < k &&
  (let Wr := RawZP.evalSteps k s1 s2 (flipSteps w)
   let pWr := orbitStep Wr iWr 0 LWr
   pWr.1 == iWr && pWr.2 != 0 &&
   (List.range LWr).all fun r => wordStaysInB s1 s2 bb bib (flipSteps w) (orbitStep Wr iWr 0 r).1) &&
  L0.length >= p - 1 && L1.length >= p - 1 &&
  nodupB L0 && nodupB L1 &&
  L0.all (fun u => u < q0 &&
    let x := (orbitStep s2 c0_start 0 u).1
    getNat t x == x && !getBool bb x && !getBool bib (getNat s2.f x)) &&
  L1.all (fun v => v < q0 &&
    let x := (orbitStep s2 c1_start 0 v).1
    getNat t x == x && !getBool bb x && !getBool bib (getNat s2.f x))

theorem checkIsolatedCore_sound {k p q0 x1 c0_start c1_start j1 j2 m_S iWr LWr : Nat}
    (hp : p ≥ 3) (w : List WordStep) (s1 s2 : RawZP) (t : List Nat)
    (S_mask bb bib : List Bool) (L0 L1 : List Nat)
    (hc : checkIsolatedCore k p q0 x1 c0_start c1_start j1 j2 m_S iWr LWr w s1 s2 t S_mask bb bib L0 L1 = true) :
    ∀ q, q ≥ q0 → (hq : q ≥ 3) → Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q hq)) := by
  unfold checkIsolatedCore at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc] at hc
  rcases hc with ⟨hs1, hs2, htlen, h2q0, hq0, ho1, hbasic, hc0s, hc1s, hc0_close, hc1_close, hc1_v0,
    hcov, hj12, hj2q, hbridge, hmS, hWprops, hSprops, hbcone, hiWr, hWrf, hWrv, hWr_stays,
    hL0len, hL1len, hnd0, hnd1, hL0safe, hL1safe⟩
  let g1 := s1.toZPerm k hs1
  let g2 := s2.toZPerm k hs2
  rw [List.all_range_iff] at hbasic hcov hbridge hWprops hSprops hWr_stays
  have ht_lt : ∀ i : Fin k, getNat t i.val < k := fun i => by
    have h := hbasic i.val i.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
    exact h.2.1
  let tf : Fin k → Fin k := fun i => ⟨getNat t i.val, ht_lt i⟩
  let c0f : Nat → Fin k := fun n => (gpow g2 n).f ⟨c0_start, hc0s⟩
  let c1f : Nat → Fin k := fun n => (gpow g2 n).f ⟨c1_start, hc1s⟩
  have hc0_step : ∀ n, g2.f (c0f n) = c0f (n + 1) := fun n => by
    have hcomm : gpow g2 (n + 1) = g2 ⋆ gpow g2 n := by rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
    change g2.f ((gpow g2 n).f _) = (gpow g2 (n + 1)).f _; rw [hcomm]; rfl
  have hc1_step : ∀ n, g2.f (c1f n) = c1f (n + 1) := fun n => by
    have hcomm : gpow g2 (n + 1) = g2 ⋆ gpow g2 n := by rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
    change g2.f ((gpow g2 n).f _) = (gpow g2 (n + 1)).f _; rw [hcomm]; rfl
  have hc0_per : ∀ n, c0f (n + q0) = c0f n := fun n => by
    change (gpow g2 (n + q0)).f _ = (gpow g2 n).f _
    rw [gpow_add, zperm_mul_f]
    rw [orbitStep_sound hs2 q0 ⟨c0_start, hc0s⟩ 0] at hc0_close
    have hq : (gpow g2 q0).f ⟨c0_start, hc0s⟩ = ⟨c0_start, hc0s⟩ := Fin.ext hc0_close
    rw [hq]
  have hc1_per : ∀ n, c1f (n + q0) = c1f n := fun n => by
    change (gpow g2 (n + q0)).f _ = (gpow g2 n).f _
    rw [gpow_add, zperm_mul_f]
    rw [orbitStep_sound hs2 q0 ⟨c1_start, hc1s⟩ 0] at hc1_close
    have hq : (gpow g2 q0).f ⟨c1_start, hc1s⟩ = ⟨c1_start, hc1s⟩ := Fin.ext hc1_close
    rw [hq]
  -- Surjection Fin k → Fin k sending [0..q0-1] to c0 and [q0..2q0-1] to c1 is injective by pigeonhole!
  let coverMap : Fin k → Fin k := fun idx =>
    if idx.val < q0 then c0f idx.val else c1f (idx.val - q0)
  have hcov_surj : Function.Surjective coverMap := by
    intro x
    have hx := hcov x.val x.isLt
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at hx
    rcases hx with ⟨a, ha, hca⟩ | ⟨b, hb, hcb⟩
    · rw [orbitStep_sound hs2 a ⟨c0_start, hc0s⟩ 0] at hca
      exact ⟨⟨a, by omega⟩, by simp only [coverMap, ha, ↓reduceIte]; exact Fin.ext hca⟩
    · rw [orbitStep_sound hs2 b ⟨c1_start, hc1s⟩ 0] at hcb
      exact ⟨⟨q0 + b, by omega⟩, by simp only [coverMap, show ¬ (q0 + b < q0) by omega, ↓reduceIte, show q0 + b - q0 = b by omega]; exact Fin.ext hcb⟩
  have hcov_inj := fin_inj_of_surj coverMap hcov_surj
  have hc0_mod : ∀ n, c0f n = c0f (n % q0) := fun n => by
    have hdiv := Nat.div_add_mod n q0
    have hmul : ∀ m r, c0f (q0 * m + r) = c0f r := fun m => by
      induction m with
      | zero => intro r; simp
      | succ m ih => intro r; rw [show q0 * (m + 1) + r = (q0 * m + r) + q0 by rw [Nat.mul_succ]; omega, hc0_per, ih]
    calc c0f n = c0f (q0 * (n / q0) + n % q0) := by rw [hdiv]
      _ = c0f (n % q0) := hmul _ _
  have hc1_mod : ∀ n, c1f n = c1f (n % q0) := fun n => by
    have hdiv := Nat.div_add_mod n q0
    have hmul : ∀ m r, c1f (q0 * m + r) = c1f r := fun m => by
      induction m with
      | zero => intro r; simp
      | succ m ih => intro r; rw [show q0 * (m + 1) + r = (q0 * m + r) + q0 by rw [Nat.mul_succ]; omega, hc1_per, ih]
    calc c1f n = c1f (q0 * (n / q0) + n % q0) := by rw [hdiv]
      _ = c1f (n % q0) := hmul _ _
  let W_raw := RawZP.evalSteps k s1 s2 w
  let Wr_raw := RawZP.evalSteps k s1 s2 (flipSteps w)
  have hW_val := RawZP.evalSteps_valid hs1 hs2 w
  have hWr_val := RawZP.evalSteps_valid hs1 hs2 (flipSteps w)
  have hW_eq : W_raw.toZPerm k hW_val = evalSteps g1 g2 w := RawZP.evalSteps_toZPerm hs1 hs2 w
  have hWr_eq : Wr_raw.toZPerm k hWr_val = evalSteps g1 g2 (flipSteps w) := RawZP.evalSteps_toZPerm hs1 hs2 (flipSteps w)
  let S : IsolatedState p hp := {
    k := k
    s1 := g1
    s2 := g2
    t := tf
    t_invol := fun i => by
      have h := hbasic i.val i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
      exact Fin.ext h.2.2.1
    s1_v0 := fun i => by
      have h := hbasic i.val i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
      exact h.1
    s1_mul_s2_f := fun i => by
      have h := hbasic i.val i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
      exact Fin.ext h.2.2.2.1
    vt_skew := fun i => by
      have h := hbasic i.val i.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
      exact h.2.2.2.2
    s1_ord := checkExactOrder_sound hs1 hp ho1
    q0 := q0
    q1 := q0
    hq0 := hq0
    hq1 := hq0
    c0 := c0f
    c1 := c1f
    c0_step := hc0_step
    c1_step := hc1_step
    c0_per := hc0_per
    c1_per := hc1_per
    c0_inj := fun a b ha hb heq => by
      have h := hcov_inj (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) (by simp only [coverMap, ha, hb, ↓reduceIte]; exact heq)
      exact Fin.mk.inj h
    c1_inj := fun a b ha hb heq => by
      have h := hcov_inj (a₁ := ⟨q0 + a, by omega⟩) (a₂ := ⟨q0 + b, by omega⟩)
        (by simp only [coverMap, show ¬ (q0 + a < q0) by omega, show ¬ (q0 + b < q0) by omega, ↓reduceIte,
          show q0 + a - q0 = a by omega, show q0 + b - q0 = b by omega]; exact heq)
      have hv := Fin.mk.inj h; omega
    c0_c1_disj := fun a b heq => by
      rw [hc0_mod a, hc1_mod b] at heq
      have ha : a % q0 < q0 := Nat.mod_lt a (by omega)
      have hb : b % q0 < q0 := Nat.mod_lt b (by omega)
      have h := hcov_inj (a₁ := ⟨a % q0, by omega⟩) (a₂ := ⟨q0 + b % q0, by omega⟩)
        (by simp only [coverMap, ha, show ¬ (q0 + b % q0 < q0) by omega, ↓reduceIte, show q0 + b % q0 - q0 = b % q0 by omega]; exact heq)
      have hv := Fin.mk.inj h; omega
    cover := fun x => by
      rcases hcov_surj x with ⟨idx, rfl⟩
      by_cases hlt : idx.val < q0
      · left; exact ⟨idx.val, hlt, by simp [coverMap, hlt]⟩
      · right; exact ⟨idx.val - q0, by omega, by simp [coverMap, hlt]⟩
    j1 := j1
    j2 := j2
    hj1 := hj12
    hj2 := hj2q
    c0_vj1 := by
      have h := hbridge j1 (by omega)
      rw [orbitStep_sound hs2 j1 ⟨c0_start, hc0s⟩ 0] at h
      simp at h; exact h
    c0_vj2 := by
      have h := hbridge j2 hj2q
      rw [orbitStep_sound hs2 j2 ⟨c0_start, hc0s⟩ 0] at h
      have hne : j2 ≠ j1 := by omega
      simp [hne] at h; exact h
    c0_vother := fun n hn h1 h2 => by
      have h := hbridge n hn
      rw [orbitStep_sound hs2 n ⟨c0_start, hc0s⟩ 0] at h
      simp [h1, h2] at h; exact h
    c1_vsum := by
      rw [orbitStep_sound hs2 q0 ⟨c1_start, hc1s⟩ 0] at hc1_v0
      have hv := (zperm_gpow_cycle_v g2 c1f hc1_step q0 0).2
      change (gpow g2 q0).v (c1f 0) = cycleWindowSum g2.v c1f 0 q0 at hv
      have hc10 : c1f 0 = ⟨c1_start, hc1s⟩ := rfl
      rw [hc10] at hv
      simp only [Int.zero_add] at hc1_v0
      rw [← hv]; exact hc1_v0
    w := w
    S_set := fun x => getBool S_mask x.val = true
    m_S := m_S
    hm_S := hmS
    S_inv := fun x => by
      have h := hWprops x.val x.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hfx : getNat W_raw.f x.val = ((evalSteps g1 g2 w).f x).val := by rw [← hW_eq]; rfl
      rw [← hfx, h.1]
    S_fin := fun x hx => by
      have h := hWprops x.val x.isLt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      rcases h.2 with hfalse | hgood
      · rw [hx] at hfalse; contradiction
      · rw [orbitStep_sound hW_val m_S x 0, hW_eq] at hgood
        exact ⟨Fin.ext hgood.1, by simpa using hgood.2⟩
    bad_b := fun x => getBool bb x.val = true
    bad_ib := fun x => getBool bib x.val = true
    supp_in_bad := fun u hu => by
      have h := hSprops u.val u.isLt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h.1.1 with h0 | hgood
      · exact absurd h0 hu
      · exact hgood
    reaches_in_S := fun x hr => by
      have h := hSprops x.val x.isLt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h.1.2 with hfalse | hgood
      · rw [(reachesSuppB_iff hs1 hs2 w x).mpr hr] at hfalse; contradiction
      · exact hgood
    S_stays := fun x hx => by
      have h := hSprops x.val x.isLt
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h.2 with hfalse | hgood
      · rw [hx] at hfalse; contradiction
      · exact wordStaysInB_sound hs1 hs2 bb bib w x hgood
    bcone := backwardConeInB_sound hs1 hs2 bb bib w hbcone
    iWr := ⟨iWr, hiWr⟩
    LWr := LWr
    dWr := (gpow (evalSteps g1 g2 (flipSteps w)) LWr).v ⟨iWr, hiWr⟩
    hdWr := by
      rw [orbitStep_sound hWr_val LWr ⟨iWr, hiWr⟩ 0, hWr_eq] at hWrv
      simpa using hWrv
    hWr_f := by
      rw [orbitStep_sound hWr_val LWr ⟨iWr, hiWr⟩ 0, hWr_eq] at hWrf
      exact Fin.ext hWrf
    hWr_v := rfl
    Wr_stays := fun r hr => by
      have h := hWr_stays r hr
      rw [orbitStep_sound hWr_val r ⟨iWr, hiWr⟩ 0, hWr_eq] at h
      exact wordStaysInB_sound hs1 hs2 bb bib (flipSteps w) _ h
  }
  have hL0' : ∀ u ∈ L0, u < S.q0 ∧ S.IsSafe (S.c0 u) := by
    rw [List.all_eq_true] at hL0safe
    intro u hu
    have h := hL0safe u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', and_assoc] at h
    rcases h with ⟨hu_lt, ht_eq, hnb, hnib⟩
    rw [orbitStep_sound hs2 u ⟨c0_start, hc0s⟩ 0] at ht_eq hnb hnib
    refine ⟨hu_lt, Fin.ext ht_eq, ?_, ?_⟩
    · intro hb; change getBool bb (c0f u).val = true at hb; rw [hb] at hnb; contradiction
    · intro hib; change getBool bib (getNat s2.f (c0f u).val) = true at hib; dsimp only at hnib; rw [hib] at hnib; contradiction
  have hL1' : ∀ v ∈ L1, v < S.q1 ∧ S.IsSafe (S.c1 v) := by
    rw [List.all_eq_true] at hL1safe
    intro v hv
    have h := hL1safe v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', and_assoc] at h
    rcases h with ⟨hv_lt, ht_eq, hnb, hnib⟩
    rw [orbitStep_sound hs2 v ⟨c1_start, hc1s⟩ 0] at ht_eq hnb hnib
    refine ⟨hv_lt, Fin.ext ht_eq, ?_, ?_⟩
    · intro hb; change getBool bb (c1f v).val = true at hb; rw [hb] at hnb; contradiction
    · intro hib; change getBool bib (getNat s2.f (c1f v).val) = true at hib; dsimp only at hnib; rw [hib] at hnib; contradiction
  intro q hq_ge hq
  exact S.exists_all_ge rfl L0 L1 hL0len hL1len hL0' (nodupB_sound hnd0) hL1' (nodupB_sound hnd1) q hq hq_ge

end IsolatedCoreChecker

/-! ## Section 4C: Symbolic 6-Pair Family (`p ≥ 8` for `(p, ∞)`, `p ≥ 12` for finite `(p, q)`) -/

section SymbolicSixPair

def w10Steps : List WordStep := [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a]
def fw10Steps : List WordStep := flipSteps w10Steps

/-- Base `s1` on `Fin (2 * p)`: two `p`-cycles `(0..p-1)` and `(p..2p-1)`. -/
def sixPairS1 (p : Nat) (hp : p ≥ 8) : ZPerm (2 * p) where
  f := fun x =>
    if hx : x.val < p then
      if h1 : x.val + 1 < p then ⟨x.val + 1, by omega⟩ else ⟨0, by omega⟩
    else
      if h2 : x.val + 1 < 2 * p then ⟨x.val + 1, by omega⟩ else ⟨p, by omega⟩
  fInv := fun x =>
    if hx : x.val < p then
      if x.val = 0 then ⟨p - 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else
      if x.val = p then ⟨2 * p - 1, by omega⟩ else ⟨x.val - 1, by omega⟩
  left_inv := fun x => by
    apply Fin.ext; have hxlt := x.isLt
    by_cases hx : x.val < p
    · by_cases h1 : x.val + 1 < p
      · simp [hx, h1]
      · simp [hx, h1, show (0 : Nat) < p by omega]; omega
    · by_cases h2 : x.val + 1 < 2 * p
      · have h3 : ¬ (x.val + 1 < p) := by omega
        have h4 : x.val + 1 ≠ p := by omega
        simp [hx, h2, h3, h4]
      · simp [hx, h2, show ¬ (p < p) by omega]; omega
  right_inv := fun x => by
    apply Fin.ext; have hxlt := x.isLt
    by_cases hx : x.val < p
    · by_cases h0 : x.val = 0
      · simp [h0, show (0 : Nat) < p by omega, show p - 1 < p by omega, show ¬ (p - 1 + 1 < p) by omega]
      · simp [hx, h0, show x.val - 1 < p by omega, show x.val - 1 + 1 < p by omega]; omega
    · by_cases hp0 : x.val = p
      · simp [hp0, show ¬ (2 * p - 1 < p) by omega, show ¬ (2 * p - 1 + 1 < 2 * p) by omega]
      · simp [hx, hp0, show ¬ (x.val - 1 < p) by omega, show x.val - 1 + 1 < 2 * p by omega]; omega
  v := fun _ => 0

/-- Apply the first matching transposition in a list of disjoint pairs. -/
def swapList : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (a, b) :: rest, x => if x = a then b else if x = b then a else swapList rest x

def pairListDisj : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest =>
    a ≠ b ∧ (∀ u ∈ rest, a ≠ u.1 ∧ a ≠ u.2 ∧ b ≠ u.1 ∧ b ≠ u.2) ∧ pairListDisj rest

theorem swapList_ne_of_not_mem : ∀ {L : List (Nat × Nat)} {y x : Nat},
    (∀ u ∈ L, y ≠ u.1 ∧ y ≠ u.2) → x ≠ y → swapList L x ≠ y
  | [], _, _, _, hne => hne
  | (a, b) :: rest, y, x, hall, hne => by
    have h0 := hall (a, b) (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, y ≠ u.1 ∧ y ≠ u.2 := fun u hu => hall u (List.mem_cons_of_mem _ hu)
    simp only [swapList]
    split
    · exact h0.2.symm
    · split
      · exact h0.1.symm
      · exact swapList_ne_of_not_mem hrest hne

theorem swapList_invol : ∀ {L : List (Nat × Nat)}, pairListDisj L → ∀ x, swapList L (swapList L x) = x
  | [], _, _ => rfl
  | (a, b) :: rest, ⟨hab, hdisj, hrest⟩, x => by
    simp only [swapList]
    by_cases h1 : x = a
    · subst h1; simp [hab.symm]
    · by_cases h2 : x = b
      · subst h2; simp [h1]
      · simp only [h1, h2, ↓reduceIte]
        have ha_ne : swapList rest x ≠ a := swapList_ne_of_not_mem (fun u hu => ⟨(hdisj u hu).1, (hdisj u hu).2.1⟩) h1
        have hb_ne : swapList rest x ≠ b := swapList_ne_of_not_mem (fun u hu => ⟨(hdisj u hu).2.2.1, (hdisj u hu).2.2.2⟩) h2
        simp only [ha_ne, hb_ne, ↓reduceIte]
        exact swapList_invol hrest x

theorem swapList_lt : ∀ {L : List (Nat × Nat)} {M x : Nat},
    (∀ u ∈ L, u.1 < M ∧ u.2 < M) → x < M → swapList L x < M
  | [], _, _, _, hx => hx
  | (a, b) :: rest, M, x, hall, hx => by
    have h0 := hall (a, b) (List.mem_cons_self ..)
    simp only [swapList]
    split
    · exact h0.2
    · split
      · exact h0.1
      · exact swapList_lt (fun u hu => hall u (List.mem_cons_of_mem _ hu)) hx

def sixPairPairs (p : Nat) : List (Nat × Nat) :=
  [(0, p + 3), (1, p + 1), (2, 4), (3, p), (5, p + 5), (p + 2, p + 4)]

def sixPairTNat (p x : Nat) : Nat := swapList (sixPairPairs p) x

theorem sixPairTNat_lt (p x : Nat) (hp : p ≥ 8) (hx : x < 2 * p) : sixPairTNat p x < 2 * p :=
  swapList_lt (by intro u hu; simp only [sixPairPairs, List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩) hx

theorem sixPairTNat_invol (p x : Nat) (hp : p ≥ 8) : sixPairTNat p (sixPairTNat p x) = x :=
  swapList_invol (by
    simp only [sixPairPairs, pairListDisj, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl; omega,
            by omega, fun u hu => False.elim hu, trivial⟩) x

def sixPairT (p : Nat) (hp : p ≥ 8) (x : Fin (2 * p)) : Fin (2 * p) :=
  ⟨sixPairTNat p x.val, sixPairTNat_lt p x.val hp x.isLt⟩

theorem sixPairT_invol (p : Nat) (hp : p ≥ 8) (x : Fin (2 * p)) :
    sixPairT p hp (sixPairT p hp x) = x :=
  Fin.ext (sixPairTNat_invol p x.val hp)

def sixPairV (p : Nat) (tb : Bool) (x : Nat) : Int :=
  if x = p + 1 then 1
  else if x = 1 then -1
  else if tb && x == 5 then -1
  else if tb && x == p + 5 then 1
  else 0

def sixPairS2 (p : Nat) (hp : p ≥ 8) (tb : Bool) : ZPerm (2 * p) where
  f := fun x => (sixPairS1 p hp).fInv (sixPairT p hp x)
  fInv := fun x => sixPairT p hp ((sixPairS1 p hp).f x)
  left_inv := fun x => by rw [(sixPairS1 p hp).right_inv, sixPairT_invol]
  right_inv := fun x => by rw [sixPairT_invol, (sixPairS1 p hp).left_inv]
  v := fun x => sixPairV p tb x.val

theorem sixPairS1_gpow_f (p : Nat) (hp : p ≥ 8) (n : Nat) (x : Fin (2 * p)) :
    ((gpow (sixPairS1 p hp) n).f x).val =
    if x.val < p then (x.val + n) % p else p + (x.val - p + n) % p := by
  induction n with
  | zero =>
    simp only [gpow, zperm_one_f, Nat.add_zero]
    by_cases hx : x.val < p
    · simp [hx, Nat.mod_eq_of_lt hx]
    · have hxlt := x.isLt
      simp [hx, Nat.mod_eq_of_lt (by omega : x.val - p < p)]; omega
  | succ n ih =>
    have hcomm : gpow (sixPairS1 p hp) (n + 1) = sixPairS1 p hp ⋆ gpow (sixPairS1 p hp) n := by
      rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
    rw [hcomm, zperm_mul_f]
    have hcur := ih
    let cur := ((gpow (sixPairS1 p hp) n).f x).val
    by_cases hx : x.val < p
    · simp only [hx, ↓reduceIte] at hcur ⊢
      have hcur_lt : cur < p := by rw [show cur = (x.val + n) % p from hcur]; exact Nat.mod_lt _ (by omega)
      change ((if h : cur < p then if h1 : cur + 1 < p then ⟨cur + 1, by omega⟩ else ⟨0, by omega⟩
              else if h2 : cur + 1 < 2 * p then ⟨cur + 1, by omega⟩ else ⟨p, by omega⟩) : Fin (2 * p)).val = (x.val + (n + 1)) % p
      simp only [hcur_lt, ↓reduceDIte]
      by_cases h1 : cur + 1 < p
      · simp only [h1, ↓reduceDIte]
        have hdiv := Nat.div_add_mod (x.val + n) p
        have hcur' : (x.val + n) % p = cur := hcur.symm
        calc cur + 1 = (cur + 1) % p := (Nat.mod_eq_of_lt h1).symm
          _ = (p * ((x.val + n) / p) + (cur + 1)) % p := (Nat.mul_add_mod _ _ _).symm
          _ = (x.val + (n + 1)) % p := by rw [show p * ((x.val + n) / p) + (cur + 1) = x.val + (n + 1) by omega]
      · simp only [h1, ↓reduceDIte]
        have hdiv := Nat.div_add_mod (x.val + n) p
        have hcur' : (x.val + n) % p = cur := hcur.symm
        have heq : x.val + (n + 1) = p * ((x.val + n) / p + 1) := by rw [Nat.mul_succ]; omega
        rw [heq, Nat.mul_mod_right]
    · simp only [hx, ↓reduceIte] at hcur ⊢
      have hmod_lt : (x.val - p + n) % p < p := Nat.mod_lt _ (by omega)
      have hcur_ge : ¬ (cur < p) := by rw [show cur = p + (x.val - p + n) % p from hcur]; omega
      change ((if h : cur < p then if h1 : cur + 1 < p then ⟨cur + 1, by omega⟩ else ⟨0, by omega⟩
              else if h2 : cur + 1 < 2 * p then ⟨cur + 1, by omega⟩ else ⟨p, by omega⟩) : Fin (2 * p)).val = p + (x.val - p + (n + 1)) % p
      simp only [hcur_ge, ↓reduceDIte]
      by_cases h2 : cur + 1 < 2 * p
      · simp only [h2, ↓reduceDIte]
        have hdiv := Nat.div_add_mod (x.val - p + n) p
        have hcur' : p + (x.val - p + n) % p = cur := hcur.symm
        have hlt1 : (x.val - p + n) % p + 1 < p := by omega
        have hmod1 : (x.val - p + (n + 1)) % p = (x.val - p + n) % p + 1 := by
          calc (x.val - p + (n + 1)) % p = (p * ((x.val - p + n) / p) + ((x.val - p + n) % p + 1)) % p := by
                rw [show p * ((x.val - p + n) / p) + ((x.val - p + n) % p + 1) = x.val - p + (n + 1) by omega]
            _ = ((x.val - p + n) % p + 1) % p := Nat.mul_add_mod _ _ _
            _ = (x.val - p + n) % p + 1 := Nat.mod_eq_of_lt hlt1
        omega
      · simp only [h2, ↓reduceDIte]
        have hdiv := Nat.div_add_mod (x.val - p + n) p
        have hcur' : p + (x.val - p + n) % p = cur := hcur.symm
        have heq : x.val - p + (n + 1) = p * ((x.val - p + n) / p + 1) := by rw [Nat.mul_succ]; omega
        rw [heq, Nat.mul_mod_right]; omega

theorem sixPairS1_hasOrder (p : Nat) (hp : p ≥ 8) :
    HasOrder (sixPairS1 p hp) (.fin p (by omega)) := by
  have hv0 : ∀ n x, (gpow (sixPairS1 p hp) n).v x = 0 := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; change (sixPairS1 p hp).v x + (gpow (sixPairS1 p hp) n).v _ = 0; rw [ih]; rfl
  refine ⟨?_, ?_⟩
  · apply ZPerm.ext
    · intro x
      apply Fin.ext
      rw [sixPairS1_gpow_f]
      by_cases hx : x.val < p
      · simp [hx, zperm_one_f, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · have hxlt := x.isLt
        simp [hx, zperm_one_f, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - p < p)]; omega
    · intro x; exact hv0 p x
  · intro m hm1 hm2 heq
    have h := congrArg (fun g => (g.f ⟨0, by omega⟩).val) heq
    rw [sixPairS1_gpow_f, zperm_one_f] at h
    simp [show (0 : Nat) < p by omega, Nat.mod_eq_of_lt hm2] at h
    omega

/-- Cycle 0 of `sixPairS2 p`: `0 → p+2 → p+3 → p-1 → p-2 → ... → 6 → 5 → p+4 → p+1 → 0`. -/
def sixPairC0 (p : Nat) (hp : p ≥ 8) (n : Nat) : Fin (2 * p) :=
  let r := n % p
  if r = 0 then ⟨0, by omega⟩
  else if r = 1 then ⟨p + 2, by omega⟩
  else if r = 2 then ⟨p + 3, by omega⟩
  else if r ≤ p - 3 then ⟨p + 2 - r, by omega⟩
  else if r = p - 2 then ⟨p + 4, by omega⟩
  else ⟨p + 1, by omega⟩

/-- Cycle 1 of `sixPairS2 p`: `1 → p → 2 → 3 → 2p-1 → 2p-2 → ... → p+6 → p+5 → 4 → 1`. -/
def sixPairC1 (p : Nat) (hp : p ≥ 8) (n : Nat) : Fin (2 * p) :=
  let r := n % p
  if h0 : r = 0 then ⟨1, by omega⟩
  else if h1 : r = 1 then ⟨p, by omega⟩
  else if h2 : r = 2 then ⟨2, by omega⟩
  else if h3 : r = 3 then ⟨3, by omega⟩
  else if r ≤ p - 2 then ⟨2 * p + 3 - r, by omega⟩
  else ⟨4, by omega⟩

/-- Exact step lemmas for `sixPairS1` and `sixPairS2` on any `ZPerm k` agreeing on the core! -/
structure SixPairAgree (p k : Nat) (hp : p ≥ 8) (hk : k ≥ 2 * p) (tb : Bool) (s1 s2 : ZPerm k) : Prop where
  s1_v0 : ∀ i, s1.v i = 0
  s1_f_low : ∀ x : Nat, (hx : x ≤ 7 ∨ x = p - 3 ∨ x = p - 2 ∨ x = p - 1) →
    (s1.f ⟨x, by omega⟩).val = if x + 1 < p then x + 1 else 0
  s1_f_hi : ∀ x : Nat, (hx : (p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 3 ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) →
    (s1.f ⟨x, by omega⟩).val = if x + 1 < 2 * p then x + 1 else p
  s1_fInv_low : ∀ x : Nat, (hx : x ≤ 7 ∨ x = p - 2 ∨ x = p - 1) →
    (s1.fInv ⟨x, by omega⟩).val = if x = 0 then p - 1 else x - 1
  s1_fInv_hi : ∀ x : Nat, (hx : (p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) →
    (s1.fInv ⟨x, by omega⟩).val = if x = p then 2 * p - 1 else x - 1
  s2_f_core : ∀ x : Nat, (hx : x ≤ 7 ∨ x = p - 2 ∨ x = p - 1 ∨ (p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) →
    (s2.f ⟨x, by omega⟩).val = ((sixPairS2 p hp tb).f ⟨x, by omega⟩).val
  s2_v_eq : ∀ x : Fin k, s2.v x = sixPairV p tb x.val

theorem sixPair_agree_base (p : Nat) (hp : p ≥ 8) (tb : Bool) :
    SixPairAgree p (2 * p) hp (Nat.le_refl _) tb (sixPairS1 p hp) (sixPairS2 p hp tb) where
  s1_v0 := fun _ => rfl
  s1_f_low := fun x hx => by simp [sixPairS1, show x < p by omega]; split <;> rfl
  s1_f_hi := fun x hx => by simp [sixPairS1, show ¬ (x < p) by omega]; split <;> rfl
  s1_fInv_low := fun x hx => by simp [sixPairS1, show x < p by omega]; split <;> rfl
  s1_fInv_hi := fun x hx => by simp [sixPairS1, show ¬ (x < p) by omega]; split <;> rfl
  s2_f_core := fun _ _ => rfl
  s2_v_eq := fun _ => rfl

/-- Core 16-vertex set `S_set` and 18-vertex set `bad` for `sixPair`. -/
def sixPairS (p : Nat) (x : Nat) : Prop :=
  x ≤ 6 ∨ x = p - 1 ∨ (p ≤ x ∧ x ≤ p + 6) ∨ x = 2 * p - 1

def sixPairBad (p : Nat) (x : Nat) : Prop :=
  x ≤ 6 ∨ x = p - 2 ∨ x = p - 1 ∨ (p ≤ x ∧ x ≤ p + 6) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1

/-- Exact value of `sixPairS2.f` on a core vertex. -/
theorem sixPairS2_f_eq (p : Nat) (hp : p ≥ 8) (tb : Bool) (x : Nat) (hx : x < 2 * p) :
    ((sixPairS2 p hp tb).f ⟨x, hx⟩).val =
      let y := sixPairTNat p x
      if y < p then (if y = 0 then p - 1 else y - 1)
      else (if y = p then 2 * p - 1 else y - 1) := by
  change ((sixPairS1 p hp).fInv (sixPairT p hp ⟨x, hx⟩)).val = _
  simp only [sixPairS1, sixPairT]
  split <;> split <;> rfl

/-- Exact value of `sixPairS2.fInv` on a core vertex. -/
theorem sixPairS2_fInv_eq (p : Nat) (hp : p ≥ 8) (tb : Bool) (x : Nat) (hx : x < 2 * p) :
    ((sixPairS2 p hp tb).fInv ⟨x, hx⟩).val =
      sixPairTNat p (if x < p then (if x + 1 < p then x + 1 else 0)
                     else (if x + 1 < 2 * p then x + 1 else p)) := by
  change sixPairTNat p ((sixPairS1 p hp).f ⟨x, hx⟩).val = _
  simp only [sixPairS1]
  split <;> split <;> rfl

/-- Helper: evaluate a single `sixPairTNat` on an expression when all inequalities are linear. -/
private theorem sixPairTNat_eval (p x : Nat) :
    sixPairTNat p x =
      if x = 0 then p + 3
      else if x = p + 3 then 0
      else if x = 1 then p + 1
      else if x = p + 1 then 1
      else if x = 2 then 4
      else if x = 4 then 2
      else if x = 3 then p
      else if x = p then 3
      else if x = 5 then p + 5
      else if x = p + 5 then 5
      else if x = p + 2 then p + 4
      else if x = p + 4 then p + 2
      else x := rfl

private theorem swapList_hit1 {a b x : Nat} {rest : List (Nat × Nat)} (h : x = a) :
    swapList ((a, b) :: rest) x = b := by
  simp only [swapList, h, ↓reduceIte]

private theorem swapList_hit2 {a b x : Nat} {rest : List (Nat × Nat)} (h1 : x ≠ a) (h2 : x = b) :
    swapList ((a, b) :: rest) x = a := by
  subst h2; simp only [swapList, h1, ↓reduceIte]

private theorem swapList_skip {a b x : Nat} {rest : List (Nat × Nat)} (h1 : x ≠ a) (h2 : x ≠ b) :
    swapList ((a, b) :: rest) x = swapList rest x := by
  simp only [swapList, h1, h2, ↓reduceIte]

private theorem sp_t_eq (p x y : Nat)
    (h : sixPairTNat p x = y) :
    (let z := sixPairTNat p x
     if z < p then (if z = 0 then p - 1 else z - 1)
     else (if z = p then 2 * p - 1 else z - 1)) =
    (if y < p then (if y = 0 then p - 1 else y - 1)
     else (if y = p then 2 * p - 1 else y - 1)) := by
  dsimp only; rw [h]

private theorem sixPairTNat_fixed (p x : Nat) (hp : p ≥ 8)
    (hx : (6 ≤ x ∧ x ≤ p - 1) ∨ (p + 6 ≤ x ∧ x ≤ 2 * p - 1) ∨ x ≥ 2 * p) :
    sixPairTNat p x = x := by
  unfold sixPairTNat sixPairPairs
  rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
      swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
      swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; rfl

/-- Flat structure of the 20 core `s2.f` values under `SixPairAgree` (O(1) projections). -/
private structure SpCoreF {p k : Nat} (hp : p ≥ 8) (hk : k ≥ 2 * p) (s2 : ZPerm k) : Prop where
  f0 : (s2.f ⟨0, by omega⟩).val = p + 2
  f1 : (s2.f ⟨1, by omega⟩).val = p
  f2 : (s2.f ⟨2, by omega⟩).val = 3
  f3 : (s2.f ⟨3, by omega⟩).val = 2 * p - 1
  f4 : (s2.f ⟨4, by omega⟩).val = 1
  f5 : (s2.f ⟨5, by omega⟩).val = p + 4
  f6 : (s2.f ⟨6, by omega⟩).val = 5
  f7 : (s2.f ⟨7, by omega⟩).val = 6
  fpm2 : (s2.f ⟨p - 2, by omega⟩).val = p - 3
  fpm1 : (s2.f ⟨p - 1, by omega⟩).val = p - 2
  fp : (s2.f ⟨p, by omega⟩).val = 2
  fp1 : (s2.f ⟨p + 1, by omega⟩).val = 0
  fp2 : (s2.f ⟨p + 2, by omega⟩).val = p + 3
  fp3 : (s2.f ⟨p + 3, by omega⟩).val = p - 1
  fp4 : (s2.f ⟨p + 4, by omega⟩).val = p + 1
  fp5 : (s2.f ⟨p + 5, by omega⟩).val = 4
  fp6 : (s2.f ⟨p + 6, by omega⟩).val = p + 5
  fp7 : (s2.f ⟨p + 7, by omega⟩).val = p + 6
  f2m2 : (s2.f ⟨2 * p - 2, by omega⟩).val = 2 * p - 3
  f2m1 : (s2.f ⟨2 * p - 1, by omega⟩).val = 2 * p - 2

private theorem sp_s2f {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) : SpCoreF hp hk s2 := by
  have step : ∀ x y (hc : x ≤ 7 ∨ x = p - 2 ∨ x = p - 1 ∨ (p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1),
      sixPairTNat p x = y →
      (s2.f ⟨x, by omega⟩).val =
        (if y < p then (if y = 0 then p - 1 else y - 1)
         else (if y = p then 2 * p - 1 else y - 1)) := fun x y hc ht =>
    ((ha.s2_f_core x hc).trans (sixPairS2_f_eq p hp tb x (by omega))).trans (sp_t_eq p x y ht)
  have ht0 : sixPairTNat p 0 = p + 3 := swapList_hit1 rfl
  have ht1 : sixPairTNat p 1 = p + 1 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have ht2 : sixPairTNat p 2 = 4 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have ht3 : sixPairTNat p 3 = p := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have ht4 : sixPairTNat p 4 = 2 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  have ht5 : sixPairTNat p 5 = p + 5 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have htp : sixPairTNat p p = 3 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  have htp1 : sixPairTNat p (p + 1) = 1 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  have htp2 : sixPairTNat p (p + 2) = p + 4 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have htp3 : sixPairTNat p (p + 3) = 0 := swapList_hit2 (by omega) rfl
  have htp4 : sixPairTNat p (p + 4) = p + 2 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  have htp5 : sixPairTNat p (p + 5) = 5 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  exact {
    f0 := by rw [step 0 (p + 3) (by omega) ht0]; simp only [show ¬ (p + 3 < p) by omega, show p + 3 ≠ p by omega, ↓reduceIte]; omega
    f1 := by rw [step 1 (p + 1) (by omega) ht1]; simp only [show ¬ (p + 1 < p) by omega, show p + 1 ≠ p by omega, ↓reduceIte]; omega
    f2 := by rw [step 2 4 (by omega) ht2]; simp only [show 4 < p by omega, show (4 : Nat) ≠ 0 by omega, ↓reduceIte]
    f3 := by rw [step 3 p (by omega) ht3]; simp only [show ¬ (p < p) by omega, ↓reduceIte]
    f4 := by rw [step 4 2 (by omega) ht4]; simp only [show 2 < p by omega, show (2 : Nat) ≠ 0 by omega, ↓reduceIte]
    f5 := by rw [step 5 (p + 5) (by omega) ht5]; simp only [show ¬ (p + 5 < p) by omega, show p + 5 ≠ p by omega, ↓reduceIte]; omega
    f6 := by rw [step 6 6 (by omega) (sixPairTNat_fixed p 6 hp (by omega))]; simp only [show 6 < p by omega, show (6 : Nat) ≠ 0 by omega, ↓reduceIte]
    f7 := by rw [step 7 7 (by omega) (sixPairTNat_fixed p 7 hp (by omega))]; simp only [show 7 < p by omega, show (7 : Nat) ≠ 0 by omega, ↓reduceIte]
    fpm2 := by rw [step (p - 2) (p - 2) (by omega) (sixPairTNat_fixed p (p - 2) hp (by omega))]; simp only [show p - 2 < p by omega, show p - 2 ≠ 0 by omega, ↓reduceIte]; omega
    fpm1 := by rw [step (p - 1) (p - 1) (by omega) (sixPairTNat_fixed p (p - 1) hp (by omega))]; simp only [show p - 1 < p by omega, show p - 1 ≠ 0 by omega, ↓reduceIte]; omega
    fp := by rw [step p 3 (by omega) htp]; simp only [show 3 < p by omega, show (3 : Nat) ≠ 0 by omega, ↓reduceIte]
    fp1 := by rw [step (p + 1) 1 (by omega) htp1]; simp only [show 1 < p by omega, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
    fp2 := by rw [step (p + 2) (p + 4) (by omega) htp2]; simp only [show ¬ (p + 4 < p) by omega, show p + 4 ≠ p by omega, ↓reduceIte]; omega
    fp3 := by rw [step (p + 3) 0 (by omega) htp3]; simp only [show 0 < p by omega, ↓reduceIte]
    fp4 := by rw [step (p + 4) (p + 2) (by omega) htp4]; simp only [show ¬ (p + 2 < p) by omega, show p + 2 ≠ p by omega, ↓reduceIte]; omega
    fp5 := by rw [step (p + 5) 5 (by omega) htp5]; simp only [show 5 < p by omega, show (5 : Nat) ≠ 0 by omega, ↓reduceIte]
    fp6 := by rw [step (p + 6) (p + 6) (by omega) (sixPairTNat_fixed p (p + 6) hp (by omega))]; simp only [show ¬ (p + 6 < p) by omega, show p + 6 ≠ p by omega, ↓reduceIte]; omega
    fp7 := by rw [step (p + 7) (p + 7) (by omega) (sixPairTNat_fixed p (p + 7) hp (by omega))]; simp only [show ¬ (p + 7 < p) by omega, show p + 7 ≠ p by omega, ↓reduceIte]; omega
    f2m2 := by rw [step (2 * p - 2) (2 * p - 2) (by omega) (sixPairTNat_fixed p (2 * p - 2) hp (by omega))]; simp only [show ¬ (2 * p - 2 < p) by omega, show 2 * p - 2 ≠ p by omega, ↓reduceIte]; omega
    f2m1 := by rw [step (2 * p - 1) (2 * p - 1) (by omega) (sixPairTNat_fixed p (2 * p - 1) hp (by omega))]; simp only [show ¬ (2 * p - 1 < p) by omega, show 2 * p - 1 ≠ p by omega, ↓reduceIte]; omega
  }

/-- Flat structure of the 18 core `s2.fInv` values under `SixPairAgree` (O(1) projections). -/
private structure SpCoreI {p k : Nat} (hp : p ≥ 8) (hk : k ≥ 2 * p) (s2 : ZPerm k) : Prop where
  i0 : (s2.fInv ⟨0, by omega⟩).val = p + 1
  i1 : (s2.fInv ⟨1, by omega⟩).val = 4
  i2 : (s2.fInv ⟨2, by omega⟩).val = p
  i3 : (s2.fInv ⟨3, by omega⟩).val = 2
  i4 : (s2.fInv ⟨4, by omega⟩).val = p + 5
  i5 : (s2.fInv ⟨5, by omega⟩).val = 6
  i6 : (s2.fInv ⟨6, by omega⟩).val = 7
  ipm2 : (s2.fInv ⟨p - 2, by omega⟩).val = p - 1
  ipm1 : (s2.fInv ⟨p - 1, by omega⟩).val = p + 3
  ip : (s2.fInv ⟨p, by omega⟩).val = 1
  ip1 : (s2.fInv ⟨p + 1, by omega⟩).val = p + 4
  ip2 : (s2.fInv ⟨p + 2, by omega⟩).val = 0
  ip3 : (s2.fInv ⟨p + 3, by omega⟩).val = p + 2
  ip4 : (s2.fInv ⟨p + 4, by omega⟩).val = 5
  ip5 : (s2.fInv ⟨p + 5, by omega⟩).val = p + 6
  ip6 : (s2.fInv ⟨p + 6, by omega⟩).val = p + 7
  i2m2 : (s2.fInv ⟨2 * p - 2, by omega⟩).val = 2 * p - 1
  i2m1 : (s2.fInv ⟨2 * p - 1, by omega⟩).val = 3

private theorem sp_s2i {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) : SpCoreI hp hk s2 := by
  have F := sp_s2f ha
  have inv_of : ∀ x y (hx : x < k) (hy : y < k), (s2.f ⟨y, hy⟩).val = x → (s2.fInv ⟨x, hx⟩).val = y := by
    intro x y hx hy h
    have h1 : s2.f ⟨y, hy⟩ = ⟨x, hx⟩ := Fin.ext h
    have h2 := congrArg s2.fInv h1; rw [s2.left_inv] at h2
    exact (congrArg Fin.val h2).symm
  exact {
    i0 := inv_of _ _ _ _ F.fp1
    i1 := inv_of _ _ _ _ F.f4
    i2 := inv_of _ _ _ _ F.fp
    i3 := inv_of _ _ _ _ F.f2
    i4 := inv_of _ _ _ _ F.fp5
    i5 := inv_of _ _ _ _ F.f6
    i6 := inv_of _ _ _ _ F.f7
    ipm2 := inv_of _ _ _ _ F.fpm1
    ipm1 := inv_of _ _ _ _ F.fp3
    ip := inv_of _ _ _ _ F.f1
    ip1 := inv_of _ _ _ _ F.fp4
    ip2 := inv_of _ _ _ _ F.f0
    ip3 := inv_of _ _ _ _ F.fp2
    ip4 := inv_of _ _ _ _ F.f5
    ip5 := inv_of _ _ _ _ F.fp6
    ip6 := inv_of _ _ _ _ F.fp7
    i2m2 := inv_of _ _ _ _ F.f2m1
    i2m1 := inv_of _ _ _ _ F.f3
  }

/-- Helper: trace one step of `traceWord` when we know the step's `f` and `v`. -/
private theorem trace_cons {k : Nat} {s1 s2 : ZPerm k} {s : WordStep} {rest : List WordStep}
    {x y z : Fin k} {v1 v2 : Int}
    (hf : (evalStep s1 s2 s).f x = y) (hv : (evalStep s1 s2 s).v x = v1)
    (hr : traceWord s1 s2 rest y = (z, v2)) :
    traceWord s1 s2 (s :: rest) x = (z, v1 + v2) := by
  simp only [traceWord, hf, hv, hr]

private theorem stays_cons {k : Nat} {s1 s2 : ZPerm k} {bb bib : Fin k → Prop}
    {s : WordStep} {rest : List WordStep} {x y : Fin k}
    (hf : (evalStep s1 s2 s).f x = y)
    (hs : match s with | .b => bb x | .ib => bib x | _ => True)
    (hr : WordStaysIn s1 s2 bb bib rest y) :
    WordStaysIn s1 s2 bb bib (s :: rest) x := by
  cases s <;> exact ⟨hs, hf ▸ hr⟩

/-- Helper: `sixPairV` values on core vertices. -/
private theorem sp_v_zero {p : Nat} (tb : Bool) (x : Nat)
    (h1 : x ≠ 1) (h2 : x ≠ 5) (h3 : x ≠ p + 1) (h4 : x ≠ p + 5) :
    sixPairV p tb x = 0 := by
  simp only [sixPairV, h1, h3, ↓reduceIte]
  cases tb <;> simp [h2, h4]

private theorem sp_v_1 {p : Nat} (hp : p ≥ 8) (tb : Bool) : sixPairV p tb 1 = -1 := by
  unfold sixPairV; simp only [show (1 : Nat) ≠ p + 1 by omega, ↓reduceIte]

private theorem sp_v_p1 {p : Nat} (tb : Bool) : sixPairV p tb (p + 1) = 1 := by
  unfold sixPairV; simp only [↓reduceIte]

private theorem sp_v_5 {p : Nat} (hp : p ≥ 8) (tb : Bool) :
    sixPairV p tb 5 = if tb then -1 else 0 := by
  cases tb <;> (unfold sixPairV; simp only [show (5 : Nat) ≠ p + 1 by omega, show (5 : Nat) ≠ 1 by omega, ↓reduceIte]; rfl)

private theorem sp_v_p5 {p : Nat} (hp : p ≥ 8) (tb : Bool) :
    sixPairV p tb (p + 5) = if tb then 1 else 0 := by
  cases tb
  · unfold sixPairV; simp only [show p + 5 ≠ p + 1 by omega, show p + 5 ≠ 1 by omega, ↓reduceIte]; rfl
  · unfold sixPairV; simp only [show p + 5 ≠ p + 1 by omega, show p + 5 ≠ 1 by omega, ↓reduceIte]
    have hne5 : (p + 5 == 5) = false := by simp [show p ≠ 0 by omega]
    simp [hne5]

/-- Skew-symmetry of `sixPairV` under `sixPairTNat` for both `tb = false` and `tb = true`. -/
theorem sixPairV_skew (p : Nat) (hp : p ≥ 8) (tb : Bool) (x : Nat) :
    sixPairV p tb x + sixPairV p tb (sixPairTNat p x) = 0 := by
  have ht1 : sixPairTNat p 1 = p + 1 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have htp1 : sixPairTNat p (p + 1) = 1 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  have ht5 : sixPairTNat p 5 = p + 5 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit1 rfl
  have htp5 : sixPairTNat p (p + 5) = 5 := by unfold sixPairTNat sixPairPairs; rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]; exact swapList_hit2 (by omega) rfl
  by_cases h1 : x = 1
  · subst h1; rw [ht1, sp_v_1 hp tb, sp_v_p1 tb]; omega
  · by_cases h2 : x = p + 1
    · subst h2; rw [htp1, sp_v_p1 tb, sp_v_1 hp tb]; omega
    · by_cases h3 : x = 5
      · subst h3; rw [ht5, sp_v_5 hp tb, sp_v_p5 hp tb]; cases tb <;> decide
      · by_cases h4 : x = p + 5
        · subst h4; rw [htp5, sp_v_p5 hp tb, sp_v_5 hp tb]; cases tb <;> decide
        · have hvx : sixPairV p tb x = 0 := sp_v_zero tb x h1 h3 h2 h4
          have hne : sixPairTNat p x ≠ 1 ∧ sixPairTNat p x ≠ 5 ∧ sixPairTNat p x ≠ p + 1 ∧ sixPairTNat p x ≠ p + 5 := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro heq; have := congrArg (sixPairTNat p) heq; rw [sixPairTNat_invol p x hp, ht1] at this; exact h2 this
            · intro heq; have := congrArg (sixPairTNat p) heq; rw [sixPairTNat_invol p x hp, ht5] at this; exact h4 this
            · intro heq; have := congrArg (sixPairTNat p) heq; rw [sixPairTNat_invol p x hp, htp1] at this; exact h1 this
            · intro heq; have := congrArg (sixPairTNat p) heq; rw [sixPairTNat_invol p x hp, htp5] at this; exact h3 this
          rw [hvx, sp_v_zero tb _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]; omega

/-- Exact trace of `w10Steps` on vertex `4` under `SixPairAgree`. -/
theorem sixPairCore_Wr4 {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    (evalSteps s1 s2 w10Steps).f ⟨4, by omega⟩ = ⟨4, by omega⟩ ∧
    (evalSteps s1 s2 w10Steps).v ⟨4, by omega⟩ = (if tb then -2 else -1) ∧
    WordStaysIn s1 s2 (fun x => sixPairBad p x.val) (fun x => sixPairBad p x.val) w10Steps ⟨4, by omega⟩ := by
  have F := sp_s2f ha
  have I := sp_s2i ha
  have s_ib4 : (evalStep s1 s2 .ib).f ⟨4, by omega⟩ = ⟨p + 5, by omega⟩ := Fin.ext I.i4
  have v_ib4 : (evalStep s1 s2 .ib).v ⟨4, by omega⟩ = -(if tb then 1 else 0) := by
    change -s2.v (s2.fInv ⟨4, by omega⟩) = _; rw [show s2.fInv ⟨4, by omega⟩ = ⟨p + 5, by omega⟩ from Fin.ext I.i4, ha.s2_v_eq, sp_v_p5 hp tb]
  have s_iap5 : (evalStep s1 s2 .ia).f ⟨p + 5, by omega⟩ = ⟨p + 4, by omega⟩ :=
    Fin.ext (by change (s1.fInv ⟨p + 5, by omega⟩).val = p + 4; rw [ha.s1_fInv_hi (p + 5) (by omega)]; simp only [show p + 5 ≠ p by omega, ↓reduceIte]; omega)
  have v_iap5 : (evalStep s1 s2 .ia).v ⟨p + 5, by omega⟩ = 0 := by change -s1.v _ = 0; rw [ha.s1_v0]; omega
  have s_bp4 : (evalStep s1 s2 .b).f ⟨p + 4, by omega⟩ = ⟨p + 1, by omega⟩ := Fin.ext F.fp4
  have v_bp4 : (evalStep s1 s2 .b).v ⟨p + 4, by omega⟩ = 0 := by
    change s2.v _ = 0; rw [ha.s2_v_eq]; exact sp_v_zero tb (p + 4) (by omega) (by omega) (by omega) (by omega)
  have s_ap1 : (evalStep s1 s2 .a).f ⟨p + 1, by omega⟩ = ⟨p + 2, by omega⟩ :=
    Fin.ext (by change (s1.f ⟨p + 1, by omega⟩).val = p + 2; rw [ha.s1_f_hi (p + 1) (by omega)]; simp only [show p + 1 + 1 < 2 * p by omega, ↓reduceIte])
  have v_ap1 : (evalStep s1 s2 .a).v ⟨p + 1, by omega⟩ = 0 := ha.s1_v0 _
  have s_ibp2 : (evalStep s1 s2 .ib).f ⟨p + 2, by omega⟩ = ⟨0, by omega⟩ := Fin.ext I.ip2
  have v_ibp2 : (evalStep s1 s2 .ib).v ⟨p + 2, by omega⟩ = 0 := by
    change -s2.v (s2.fInv ⟨p + 2, by omega⟩) = 0; rw [show s2.fInv ⟨p + 2, by omega⟩ = ⟨0, by omega⟩ from Fin.ext I.ip2, ha.s2_v_eq, sp_v_zero tb 0 (by omega) (by omega) (by omega) (by omega)]; omega
  have s_ib0 : (evalStep s1 s2 .ib).f ⟨0, by omega⟩ = ⟨p + 1, by omega⟩ := Fin.ext I.i0
  have v_ib0 : (evalStep s1 s2 .ib).v ⟨0, by omega⟩ = -1 := by
    change -s2.v (s2.fInv ⟨0, by omega⟩) = -1; rw [show s2.fInv ⟨0, by omega⟩ = ⟨p + 1, by omega⟩ from Fin.ext I.i0, ha.s2_v_eq, sp_v_p1 tb]
  have s_iap1 : (evalStep s1 s2 .ia).f ⟨p + 1, by omega⟩ = ⟨p, by omega⟩ :=
    Fin.ext (by change (s1.fInv ⟨p + 1, by omega⟩).val = p; rw [ha.s1_fInv_hi (p + 1) (by omega)]; simp only [show p + 1 ≠ p by omega, ↓reduceIte]; omega)
  have v_iap1 : (evalStep s1 s2 .ia).v ⟨p + 1, by omega⟩ = 0 := by change -s1.v _ = 0; rw [ha.s1_v0]; omega
  have s_bp : (evalStep s1 s2 .b).f ⟨p, by omega⟩ = ⟨2, by omega⟩ := Fin.ext F.fp
  have v_bp : (evalStep s1 s2 .b).v ⟨p, by omega⟩ = 0 := by
    change s2.v _ = 0; rw [ha.s2_v_eq]; exact sp_v_zero tb p (by omega) (by omega) (by omega) (by omega)
  have s_b2 : (evalStep s1 s2 .b).f ⟨2, by omega⟩ = ⟨3, by omega⟩ := Fin.ext F.f2
  have v_b2 : (evalStep s1 s2 .b).v ⟨2, by omega⟩ = 0 := by
    change s2.v _ = 0; rw [ha.s2_v_eq]; exact sp_v_zero tb 2 (by omega) (by omega) (by omega) (by omega)
  have s_a3 : (evalStep s1 s2 .a).f ⟨3, by omega⟩ = ⟨4, by omega⟩ :=
    Fin.ext (by change (s1.f ⟨3, by omega⟩).val = 4; rw [ha.s1_f_low 3 (by omega)]; simp only [show 3 + 1 < p by omega, ↓reduceIte])
  have v_a3 : (evalStep s1 s2 .a).v ⟨3, by omega⟩ = 0 := ha.s1_v0 _
  have htr : traceWord s1 s2 w10Steps ⟨4, by omega⟩ = (⟨4, by omega⟩, if tb then -2 else -1) := by
    have hnil : traceWord s1 s2 [] ⟨4, by omega⟩ = (⟨4, by omega⟩, 0) := rfl
    have h := trace_cons s_ib4 v_ib4 (trace_cons s_iap5 v_iap5 (trace_cons s_bp4 v_bp4
      (trace_cons s_ap1 v_ap1 (trace_cons s_ibp2 v_ibp2 (trace_cons s_ib0 v_ib0
      (trace_cons s_iap1 v_iap1 (trace_cons s_bp v_bp (trace_cons s_b2 v_b2
      (trace_cons s_a3 v_a3 hnil)))))))))
    change traceWord s1 s2 [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨4, by omega⟩ = _
    rw [h]; exact Prod.ext rfl (by dsimp only; cases tb <;> decide)
  rw [traceWord_eq_evalSteps] at htr
  refine ⟨congrArg Prod.fst htr, congrArg Prod.snd htr, ?_⟩
  exact stays_cons s_ib4 (by unfold sixPairBad; dsimp only; omega)
    (stays_cons s_iap5 trivial
    (stays_cons s_bp4 (by unfold sixPairBad; dsimp only; omega)
    (stays_cons s_ap1 trivial
    (stays_cons s_ibp2 (by unfold sixPairBad; dsimp only; omega)
    (stays_cons s_ib0 (by unfold sixPairBad; dsimp only; omega)
    (stays_cons s_iap1 trivial
    (stays_cons s_bp (by unfold sixPairBad; dsimp only; omega)
    (stays_cons s_b2 (by unfold sixPairBad; dsimp only; omega)
    (stays_cons s_a3 trivial trivial)))))))))

/-- Helper: evaluate `fw10Steps` along an explicit 10-step chain. -/
private theorem fw10_chain {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Nat)
    (h0 : x0 < k) (h1 : x1 < k) (h2 : x2 < k) (h3 : x3 < k) (h4 : x4 < k)
    (h5 : x5 < k) (h6 : x6 < k) (h7 : x7 < k) (h8 : x8 < k) (h9 : x9 < k) (h10 : x10 < k)
    (e0 : (s2.f ⟨x0, h0⟩).val = x1) (b0 : sixPairBad p x0)
    (e1 : (s1.f ⟨x1, h1⟩).val = x2)
    (e2 : (s2.fInv ⟨x2, h2⟩).val = x3) (b2 : sixPairBad p x2)
    (e3 : (s1.fInv ⟨x3, h3⟩).val = x4)
    (e4 : (s2.f ⟨x4, h4⟩).val = x5) (b4 : sixPairBad p x4)
    (e5 : (s2.f ⟨x5, h5⟩).val = x6) (b5 : sixPairBad p x5)
    (e6 : (s1.f ⟨x6, h6⟩).val = x7)
    (e7 : (s2.fInv ⟨x7, h7⟩).val = x8) (b7 : sixPairBad p x7)
    (e8 : (s2.fInv ⟨x8, h8⟩).val = x9) (b8 : sixPairBad p x8)
    (e9 : (s1.fInv ⟨x9, h9⟩).val = x10) :
    (evalSteps s1 s2 fw10Steps).f ⟨x0, h0⟩ = ⟨x10, h10⟩ ∧
    (evalSteps s1 s2 fw10Steps).v ⟨x0, h0⟩ =
      sixPairV p tb x0 - sixPairV p tb x3 + sixPairV p tb x4 + sixPairV p tb x5 - sixPairV p tb x8 - sixPairV p tb x9 ∧
    WordStaysIn s1 s2 (fun x => sixPairBad p x.val) (fun x => sixPairBad p x.val) fw10Steps ⟨x0, h0⟩ := by
  have f0 : (evalStep s1 s2 .b).f ⟨x0, h0⟩ = ⟨x1, h1⟩ := Fin.ext e0
  have f1 : (evalStep s1 s2 .a).f ⟨x1, h1⟩ = ⟨x2, h2⟩ := Fin.ext e1
  have f2 : (evalStep s1 s2 .ib).f ⟨x2, h2⟩ = ⟨x3, h3⟩ := Fin.ext e2
  have f3 : (evalStep s1 s2 .ia).f ⟨x3, h3⟩ = ⟨x4, h4⟩ := Fin.ext e3
  have f4 : (evalStep s1 s2 .b).f ⟨x4, h4⟩ = ⟨x5, h5⟩ := Fin.ext e4
  have f5 : (evalStep s1 s2 .b).f ⟨x5, h5⟩ = ⟨x6, h6⟩ := Fin.ext e5
  have f6 : (evalStep s1 s2 .a).f ⟨x6, h6⟩ = ⟨x7, h7⟩ := Fin.ext e6
  have f7 : (evalStep s1 s2 .ib).f ⟨x7, h7⟩ = ⟨x8, h8⟩ := Fin.ext e7
  have f8 : (evalStep s1 s2 .ib).f ⟨x8, h8⟩ = ⟨x9, h9⟩ := Fin.ext e8
  have f9 : (evalStep s1 s2 .ia).f ⟨x9, h9⟩ = ⟨x10, h10⟩ := Fin.ext e9
  have v0 : (evalStep s1 s2 .b).v ⟨x0, h0⟩ = sixPairV p tb x0 := ha.s2_v_eq _
  have v1 : (evalStep s1 s2 .a).v ⟨x1, h1⟩ = 0 := ha.s1_v0 _
  have v2 : (evalStep s1 s2 .ib).v ⟨x2, h2⟩ = -sixPairV p tb x3 := by
    change -s2.v (s2.fInv ⟨x2, h2⟩) = _; rw [show s2.fInv ⟨x2, h2⟩ = ⟨x3, h3⟩ from Fin.ext e2, ha.s2_v_eq]
  have v3 : (evalStep s1 s2 .ia).v ⟨x3, h3⟩ = 0 := by change -s1.v _ = 0; rw [ha.s1_v0]; omega
  have v4 : (evalStep s1 s2 .b).v ⟨x4, h4⟩ = sixPairV p tb x4 := ha.s2_v_eq _
  have v5 : (evalStep s1 s2 .b).v ⟨x5, h5⟩ = sixPairV p tb x5 := ha.s2_v_eq _
  have v6 : (evalStep s1 s2 .a).v ⟨x6, h6⟩ = 0 := ha.s1_v0 _
  have v7 : (evalStep s1 s2 .ib).v ⟨x7, h7⟩ = -sixPairV p tb x8 := by
    change -s2.v (s2.fInv ⟨x7, h7⟩) = _; rw [show s2.fInv ⟨x7, h7⟩ = ⟨x8, h8⟩ from Fin.ext e7, ha.s2_v_eq]
  have v8 : (evalStep s1 s2 .ib).v ⟨x8, h8⟩ = -sixPairV p tb x9 := by
    change -s2.v (s2.fInv ⟨x8, h8⟩) = _; rw [show s2.fInv ⟨x8, h8⟩ = ⟨x9, h9⟩ from Fin.ext e8, ha.s2_v_eq]
  have v9 : (evalStep s1 s2 .ia).v ⟨x9, h9⟩ = 0 := by change -s1.v _ = 0; rw [ha.s1_v0]; omega
  have htr : traceWord s1 s2 fw10Steps ⟨x0, h0⟩ =
      (⟨x10, h10⟩, sixPairV p tb x0 - sixPairV p tb x3 + sixPairV p tb x4 + sixPairV p tb x5 - sixPairV p tb x8 - sixPairV p tb x9) := by
    have hnil : traceWord s1 s2 [] ⟨x10, h10⟩ = (⟨x10, h10⟩, 0) := rfl
    have h := trace_cons f0 v0 (trace_cons f1 v1 (trace_cons f2 v2 (trace_cons f3 v3
      (trace_cons f4 v4 (trace_cons f5 v5 (trace_cons f6 v6 (trace_cons f7 v7
      (trace_cons f8 v8 (trace_cons f9 v9 hnil)))))))))
    change traceWord s1 s2 [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨x0, h0⟩ = _
    rw [h]; exact Prod.ext rfl (by omega)
  rw [traceWord_eq_evalSteps] at htr
  refine ⟨congrArg Prod.fst htr, congrArg Prod.snd htr, ?_⟩
  exact stays_cons f0 b0 (stays_cons f1 trivial (stays_cons f2 b2 (stays_cons f3 trivial
    (stays_cons f4 b4 (stays_cons f5 b5 (stays_cons f6 trivial (stays_cons f7 b7
    (stays_cons f8 b8 (stays_cons f9 trivial trivial)))))))))

/-- Helper: evaluate `s1.f` and `s1.fInv` on core vertices via `SixPairAgree`. -/
private theorem sp_s1f {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) (x y : Nat) (hx : x < k)
    (hc : (x ≤ 7 ∨ x = p - 3 ∨ x = p - 2 ∨ x = p - 1) ∧ y = (if x + 1 < p then x + 1 else 0) ∨
          ((p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 3 ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) ∧ y = (if x + 1 < 2 * p then x + 1 else p)) :
    (s1.f ⟨x, hx⟩).val = y := by
  rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ha.s1_f_low x h
  · exact ha.s1_f_hi x h

private theorem sp_s1i {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) (x y : Nat) (hx : x < k)
    (hc : (x ≤ 7 ∨ x = p - 2 ∨ x = p - 1) ∧ y = (if x = 0 then p - 1 else x - 1) ∨
          ((p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) ∧ y = (if x = p then 2 * p - 1 else x - 1)) :
    (s1.fInv ⟨x, hx⟩).val = y := by
  rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ha.s1_fInv_low x h
  · exact ha.s1_fInv_hi x h

/-- Low 8 vertices of `W = evalSteps s1 s2 fw10Steps` on `sixPairS`. -/
private structure SpWTableLo {p k : Nat} (hp : p ≥ 8) (hk : k ≥ 2 * p) (tb : Bool) (s1 s2 W : ZPerm k) : Prop where
  w0 : W.f ⟨0, by omega⟩ = ⟨p - 1, by omega⟩ ∧ W.v ⟨0, by omega⟩ = 1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨0, by omega⟩
  w1 : W.f ⟨1, by omega⟩ = ⟨p + 1, by omega⟩ ∧ W.v ⟨1, by omega⟩ = -1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨1, by omega⟩
  w2 : W.f ⟨2, by omega⟩ = ⟨p + 4, by omega⟩ ∧ W.v ⟨2, by omega⟩ = (if tb then -1 else 1) ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨2, by omega⟩
  w3 : W.f ⟨3, by omega⟩ = ⟨5, by omega⟩ ∧ W.v ⟨3, by omega⟩ = (if tb then 2 else 1) ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨3, by omega⟩
  w4 : W.f ⟨4, by omega⟩ = ⟨2, by omega⟩ ∧ W.v ⟨4, by omega⟩ = 0 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨4, by omega⟩
  w5 : W.f ⟨5, by omega⟩ = ⟨0, by omega⟩ ∧ W.v ⟨5, by omega⟩ = 1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨5, by omega⟩
  w6 : W.f ⟨6, by omega⟩ = ⟨p + 6, by omega⟩ ∧ W.v ⟨6, by omega⟩ = (if tb then -1 else 0) ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨6, by omega⟩
  wpm1 : W.f ⟨p - 1, by omega⟩ = ⟨p + 3, by omega⟩ ∧ W.v ⟨p - 1, by omega⟩ = -1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p - 1, by omega⟩

/-- High 8 vertices of `W = evalSteps s1 s2 fw10Steps` on `sixPairS`. -/
private structure SpWTableHi {p k : Nat} (hp : p ≥ 8) (hk : k ≥ 2 * p) (tb : Bool) (s1 s2 W : ZPerm k) : Prop where
  wp0 : W.f ⟨p, by omega⟩ = ⟨2 * p - 1, by omega⟩ ∧ W.v ⟨p, by omega⟩ = -1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p, by omega⟩
  wp1 : W.f ⟨p + 1, by omega⟩ = ⟨1, by omega⟩ ∧ W.v ⟨p + 1, by omega⟩ = 1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p + 1, by omega⟩
  wp2 : W.f ⟨p + 2, by omega⟩ = ⟨4, by omega⟩ ∧ W.v ⟨p + 2, by omega⟩ = (if tb then 1 else -1) ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p + 2, by omega⟩
  wp3 : W.f ⟨p + 3, by omega⟩ = ⟨p + 5, by omega⟩ ∧ W.v ⟨p + 3, by omega⟩ = (if tb then -2 else -1) ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p + 3, by omega⟩
  wp4 : W.f ⟨p + 4, by omega⟩ = ⟨p + 2, by omega⟩ ∧ W.v ⟨p + 4, by omega⟩ = 0 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p + 4, by omega⟩
  wp5 : W.f ⟨p + 5, by omega⟩ = ⟨p, by omega⟩ ∧ W.v ⟨p + 5, by omega⟩ = -1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p + 5, by omega⟩
  wp6 : W.f ⟨p + 6, by omega⟩ = ⟨6, by omega⟩ ∧ W.v ⟨p + 6, by omega⟩ = (if tb then 1 else 0) ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p + 6, by omega⟩
  w2m1 : W.f ⟨2 * p - 1, by omega⟩ = ⟨3, by omega⟩ ∧ W.v ⟨2 * p - 1, by omega⟩ = 1 ∧ WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨2 * p - 1, by omega⟩

private theorem sixPairCore_W_6 {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    let W := evalSteps s1 s2 fw10Steps
    W.f ⟨6, by omega⟩ = ⟨p + 6, by omega⟩ ∧ W.v ⟨6, by omega⟩ = (if tb then -1 else 0) ∧
    WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨6, by omega⟩ := by
  have F := sp_s2f ha; have I := sp_s2i ha
  have v5 := sp_v_5 hp tb; have vz := sp_v_zero (p := p) tb
  have ⟨hf, hv, hs⟩ := fw10_chain ha 6 5 6 7 6 5 (p+4) (p+5) (p+6) (p+7) (p+6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    F.f6 (by unfold sixPairBad; omega) (sp_s1f ha _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
    I.i6 (by unfold sixPairBad; omega) (sp_s1i ha _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
    F.f6 (by unfold sixPairBad; omega) F.f5 (by unfold sixPairBad; omega)
    (sp_s1f ha _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
    I.ip5 (by unfold sixPairBad; omega) I.ip6 (by unfold sixPairBad; omega)
    (sp_s1i ha _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
  refine ⟨hf, ?_, hs⟩
  rw [hv, vz 6 (by omega) (by omega) (by omega) (by omega), vz 7 (by omega) (by omega) (by omega) (by omega), v5,
      vz (p+6) (by omega) (by omega) (by omega) (by omega), vz (p+7) (by omega) (by omega) (by omega) (by omega)]
  cases tb <;> decide

private theorem sixPairCore_W_pm1 {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    let W := evalSteps s1 s2 fw10Steps
    W.f ⟨p - 1, by omega⟩ = ⟨p + 3, by omega⟩ ∧ W.v ⟨p - 1, by omega⟩ = -1 ∧
    WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps ⟨p - 1, by omega⟩ := by
  have F := sp_s2f ha; have I := sp_s2i ha
  have vp1 := sp_v_p1 (p := p) tb; have vz := sp_v_zero (p := p) tb
  have ⟨hf, hv, hs⟩ := fw10_chain ha (p-1) (p-2) (p-1) (p+3) (p+2) (p+3) (p-1) 0 (p+1) (p+4) (p+3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    F.fpm1 (by unfold sixPairBad; omega) (sp_s1f ha _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
    I.ipm1 (by unfold sixPairBad; omega) (sp_s1i ha _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
    F.fp2 (by unfold sixPairBad; omega) F.fp3 (by unfold sixPairBad; omega)
    (sp_s1f ha _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
    I.i0 (by unfold sixPairBad; omega) I.ip1 (by unfold sixPairBad; omega)
    (sp_s1i ha _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
  refine ⟨hf, ?_, hs⟩
  rw [hv, vz (p-1) (by omega) (by omega) (by omega) (by omega), vz (p+3) (by omega) (by omega) (by omega) (by omega),
      vz (p+2) (by omega) (by omega) (by omega) (by omega), vp1, vz (p+4) (by omega) (by omega) (by omega) (by omega)]; omega

private theorem sixPairCore_W_table_lo {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    SpWTableLo hp hk tb s1 s2 (evalSteps s1 s2 fw10Steps) := by
  have F := sp_s2f ha
  have I := sp_s2i ha
  have v1 := sp_v_1 hp tb
  have vp1 := sp_v_p1 (p := p) tb
  have v5 := sp_v_5 hp tb
  have vp5 := sp_v_p5 hp tb
  have vz := sp_v_zero (p := p) tb
  have a_step : ∀ x y (hx : x < k),
      ((x ≤ 7 ∨ x = p - 3 ∨ x = p - 2 ∨ x = p - 1) ∧ y = (if x + 1 < p then x + 1 else 0) ∨
       ((p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 3 ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) ∧ y = (if x + 1 < 2 * p then x + 1 else p)) →
      (s1.f ⟨x, hx⟩).val = y := sp_s1f ha
  have ia_step : ∀ x y (hx : x < k),
      ((x ≤ 7 ∨ x = p - 2 ∨ x = p - 1) ∧ y = (if x = 0 then p - 1 else x - 1) ∨
       ((p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) ∧ y = (if x = p then 2 * p - 1 else x - 1)) →
      (s1.fInv ⟨x, hx⟩).val = y := sp_s1i ha
  have bad : ∀ x, x ≤ 6 ∨ x = p - 2 ∨ x = p - 1 ∨ (p ≤ x ∧ x ≤ p + 6) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1 → sixPairBad p x :=
    fun _ h => h
  exact {
    w0 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha 0 (p+2) (p+3) (p+2) (p+1) 0 (p+2) (p+3) (p+2) 0 (p-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f0 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip3 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fp1 (bad _ (by omega)) F.f0 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip3 (bad _ (by omega)) I.ip2 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz 0 (by omega) (by omega) (by omega) (by omega), vz (p+2) (by omega) (by omega) (by omega) (by omega), vp1]; omega
    w1 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha 1 p (p+1) (p+4) (p+3) (p-1) (p-2) (p-1) (p+3) (p+2) (p+1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f1 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip1 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fp3 (bad _ (by omega)) F.fpm1 (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ipm1 (bad _ (by omega)) I.ip3 (bad _ (by omega))
        (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, v1, vz (p+4) (by omega) (by omega) (by omega) (by omega), vz (p+3) (by omega) (by omega) (by omega) (by omega),
          vz (p-1) (by omega) (by omega) (by omega) (by omega), vz (p+2) (by omega) (by omega) (by omega) (by omega)]; omega
    w2 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha 2 3 4 (p+5) (p+4) (p+1) 0 1 4 (p+5) (p+4)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f2 (bad _ (by omega)) (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i4 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fp4 (bad _ (by omega)) F.fp1 (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i1 (bad _ (by omega)) I.i4 (bad _ (by omega))
        (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz 2 (by omega) (by omega) (by omega) (by omega), vp5, vz (p+4) (by omega) (by omega) (by omega) (by omega),
          vp1, vz 4 (by omega) (by omega) (by omega) (by omega)]; cases tb <;> decide
    w3 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha 3 (2*p-1) p 1 0 (p+2) (p+3) (p+4) 5 6 5
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f3 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f0 (bad _ (by omega)) F.fp2 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip4 (bad _ (by omega)) I.i5 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz 3 (by omega) (by omega) (by omega) (by omega), v1, vz 0 (by omega) (by omega) (by omega) (by omega),
          vz (p+2) (by omega) (by omega) (by omega) (by omega), v5, vz 6 (by omega) (by omega) (by omega) (by omega)]
      cases tb <;> decide
    w4 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha 4 1 2 p (2*p-1) (2*p-2) (2*p-3) (2*p-2) (2*p-1) 3 2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f4 (bad _ (by omega)) (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i2 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f2m1 (bad _ (by omega)) F.f2m2 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i2m2 (bad _ (by omega)) I.i2m1 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz 4 (by omega) (by omega) (by omega) (by omega), vz p (by omega) (by omega) (by omega) (by omega),
          vz (2*p-1) (by omega) (by omega) (by omega) (by omega), vz (2*p-2) (by omega) (by omega) (by omega) (by omega),
          vz 3 (by omega) (by omega) (by omega) (by omega)]; omega
    w5 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha 5 (p+4) (p+5) (p+6) (p+5) 4 1 2 p 1 0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f5 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip5 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fp5 (bad _ (by omega)) F.f4 (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i2 (bad _ (by omega)) I.ip (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, v5, vz (p+6) (by omega) (by omega) (by omega) (by omega), vp5,
          vz 4 (by omega) (by omega) (by omega) (by omega), vz p (by omega) (by omega) (by omega) (by omega), v1]
      cases tb <;> decide
    w6 := sixPairCore_W_6 ha
    wpm1 := sixPairCore_W_pm1 ha
  }

private theorem sixPairCore_W_table_hi {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    SpWTableHi hp hk tb s1 s2 (evalSteps s1 s2 fw10Steps) := by
  have F := sp_s2f ha
  have I := sp_s2i ha
  have v1 := sp_v_1 hp tb
  have vp1 := sp_v_p1 (p := p) tb
  have v5 := sp_v_5 hp tb
  have vp5 := sp_v_p5 hp tb
  have vz := sp_v_zero (p := p) tb
  have a_step : ∀ x y (hx : x < k),
      ((x ≤ 7 ∨ x = p - 3 ∨ x = p - 2 ∨ x = p - 1) ∧ y = (if x + 1 < p then x + 1 else 0) ∨
       ((p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 3 ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) ∧ y = (if x + 1 < 2 * p then x + 1 else p)) →
      (s1.f ⟨x, hx⟩).val = y := sp_s1f ha
  have ia_step : ∀ x y (hx : x < k),
      ((x ≤ 7 ∨ x = p - 2 ∨ x = p - 1) ∧ y = (if x = 0 then p - 1 else x - 1) ∨
       ((p ≤ x ∧ x ≤ p + 7) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1) ∧ y = (if x = p then 2 * p - 1 else x - 1)) →
      (s1.fInv ⟨x, hx⟩).val = y := sp_s1i ha
  have bad : ∀ x, x ≤ 6 ∨ x = p - 2 ∨ x = p - 1 ∨ (p ≤ x ∧ x ≤ p + 6) ∨ x = 2 * p - 2 ∨ x = 2 * p - 1 → sixPairBad p x :=
    fun _ h => h
  exact {
    wp0 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha p 2 3 2 1 p 2 3 2 p (2*p-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp (bad _ (by omega)) (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i3 (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f1 (bad _ (by omega)) F.fp (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i3 (bad _ (by omega)) I.i2 (bad _ (by omega))
        (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz p (by omega) (by omega) (by omega) (by omega), vz 2 (by omega) (by omega) (by omega) (by omega), v1]; omega
    wp1 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (p+1) 0 1 4 3 (2*p-1) (2*p-2) (2*p-1) 3 2 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp1 (bad _ (by omega)) (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i1 (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f3 (bad _ (by omega)) F.f2m1 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i2m1 (bad _ (by omega)) I.i3 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vp1, vz 4 (by omega) (by omega) (by omega) (by omega), vz 3 (by omega) (by omega) (by omega) (by omega),
          vz (2*p-1) (by omega) (by omega) (by omega) (by omega), vz 2 (by omega) (by omega) (by omega) (by omega)]; omega
    wp2 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (p+2) (p+3) (p+4) 5 4 1 p (p+1) (p+4) 5 4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp2 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip4 (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f4 (bad _ (by omega)) F.f1 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip1 (bad _ (by omega)) I.ip4 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz (p+2) (by omega) (by omega) (by omega) (by omega), v5, vz 4 (by omega) (by omega) (by omega) (by omega),
          v1, vz (p+4) (by omega) (by omega) (by omega) (by omega)]; cases tb <;> decide
    wp3 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (p+3) (p-1) 0 (p+1) p 2 3 4 (p+5) (p+6) (p+5)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp3 (bad _ (by omega)) (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i0 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fp (bad _ (by omega)) F.f2 (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i4 (bad _ (by omega)) I.ip5 (bad _ (by omega))
        (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz (p+3) (by omega) (by omega) (by omega) (by omega), vp1, vz p (by omega) (by omega) (by omega) (by omega),
          vz 2 (by omega) (by omega) (by omega) (by omega), vp5, vz (p+6) (by omega) (by omega) (by omega) (by omega)]
      cases tb <;> decide
    wp4 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (p+4) (p+1) (p+2) 0 (p-1) (p-2) (p-3) (p-2) (p-1) (p+3) (p+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp4 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip2 (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fpm1 (bad _ (by omega)) F.fpm2 (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ipm2 (bad _ (by omega)) I.ipm1 (bad _ (by omega))
        (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz (p+4) (by omega) (by omega) (by omega) (by omega), vz 0 (by omega) (by omega) (by omega) (by omega),
          vz (p-1) (by omega) (by omega) (by omega) (by omega), vz (p-2) (by omega) (by omega) (by omega) (by omega),
          vz (p+3) (by omega) (by omega) (by omega) (by omega)]; omega
    wp5 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (p+5) 4 5 6 5 (p+4) (p+1) (p+2) 0 (p+1) p
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp5 (bad _ (by omega)) (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i5 (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f5 (bad _ (by omega)) F.fp4 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip2 (bad _ (by omega)) I.i0 (bad _ (by omega))
        (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vp5, vz 6 (by omega) (by omega) (by omega) (by omega), v5,
          vz (p+4) (by omega) (by omega) (by omega) (by omega), vz 0 (by omega) (by omega) (by omega) (by omega), vp1]
      cases tb <;> decide
    wp6 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (p+6) (p+5) (p+6) (p+7) (p+6) (p+5) 4 5 6 7 6
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.fp6 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip6 (bad _ (by omega)) (ia_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        F.fp6 (bad _ (by omega)) F.fp5 (bad _ (by omega))
        (a_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i5 (bad _ (by omega)) I.i6 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz (p+6) (by omega) (by omega) (by omega) (by omega), vz (p+7) (by omega) (by omega) (by omega) (by omega), vp5,
          vz 6 (by omega) (by omega) (by omega) (by omega), vz 7 (by omega) (by omega) (by omega) (by omega)]
      cases tb <;> decide
    w2m1 := by
      have ⟨hf, hv, hs⟩ := fw10_chain ha (2*p-1) (2*p-2) (2*p-1) 3 2 3 (2*p-1) p 1 4 3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        F.f2m1 (bad _ (by omega)) (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.i2m1 (bad _ (by omega)) (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
        F.f2 (bad _ (by omega)) F.f3 (bad _ (by omega))
        (a_step _ _ _ (by right; refine ⟨by omega, ?_⟩; split <;> omega))
        I.ip (bad _ (by omega)) I.i1 (bad _ (by omega))
        (ia_step _ _ _ (by left; refine ⟨by omega, ?_⟩; split <;> omega))
      refine ⟨hf, ?_, hs⟩
      rw [hv, vz (2*p-1) (by omega) (by omega) (by omega) (by omega), vz 3 (by omega) (by omega) (by omega) (by omega),
          vz 2 (by omega) (by omega) (by omega) (by omega), v1, vz 4 (by omega) (by omega) (by omega) (by omega)]; omega
  }

/-- `sixPairS` is `W`-invariant, stays in `sixPairBad`, and satisfies `W^8 = (id, 0)` on `sixPairS`. -/
theorem sixPairCore_W8_S {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) (W : ZPerm k) (hW : W = evalSteps s1 s2 fw10Steps) :
    (∀ x : Fin k, sixPairS p x.val ↔ sixPairS p (W.f x).val) ∧
    (∀ x : Fin k, sixPairS p x.val → (gpow W 8).f x = x ∧ (gpow W 8).v x = 0) ∧
    (∀ x : Fin k, sixPairS p x.val →
      WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps x) := by
  have T : SpWTableLo hp hk tb s1 s2 W := by rw [hW]; exact sixPairCore_W_table_lo ha
  have U : SpWTableHi hp hk tb s1 s2 W := by rw [hW]; exact sixPairCore_W_table_hi ha
  have hmem : ∀ x : Fin k, sixPairS p x.val →
      x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ ∨ x = ⟨3, by omega⟩ ∨
      x = ⟨4, by omega⟩ ∨ x = ⟨5, by omega⟩ ∨ x = ⟨6, by omega⟩ ∨ x = ⟨p - 1, by omega⟩ ∨
      x = ⟨p, by omega⟩ ∨ x = ⟨p + 1, by omega⟩ ∨ x = ⟨p + 2, by omega⟩ ∨ x = ⟨p + 3, by omega⟩ ∨
      x = ⟨p + 4, by omega⟩ ∨ x = ⟨p + 5, by omega⟩ ∨ x = ⟨p + 6, by omega⟩ ∨ x = ⟨2 * p - 1, by omega⟩ := by
    intro x hx
    unfold sixPairS at hx
    rcases hx with h | h | ⟨hlo, hhi⟩ | h
    · have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by omega
      rcases this with e | e | e | e | e | e | e
      · left; exact Fin.ext e
      · right; left; exact Fin.ext e
      · right; right; left; exact Fin.ext e
      · right; right; right; left; exact Fin.ext e
      · right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; left; exact Fin.ext e
    · right; right; right; right; right; right; right; left; exact Fin.ext h
    · have : x.val = p ∨ x.val = p + 1 ∨ x.val = p + 2 ∨ x.val = p + 3 ∨ x.val = p + 4 ∨ x.val = p + 5 ∨ x.val = p + 6 := by omega
      rcases this with e | e | e | e | e | e | e
      · right; right; right; right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; right; right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact Fin.ext e
      · right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact Fin.ext e
    · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact Fin.ext h
  have hW8 : ∀ x : Fin k, sixPairS p x.val → (gpow W 8).f x = x ∧ (gpow W 8).v x = 0 := by
    have h2cyc : ∀ (a b : Fin k) (va vb : Int), W.f a = b → W.v a = va → W.f b = a → W.v b = vb → va + vb = 0 →
        (gpow W 8).f a = a ∧ (gpow W 8).v a = 0 := by
      intro a b va vb hfa hva hfb hvb hsum
      have h2 : (gpow W 2).f a = a ∧ (gpow W 2).v a = 0 := by
        change W.f (W.f a) = a ∧ W.v a + (W.v (W.f a) + 0) = 0
        rw [hfa, hfb, hva, hvb]; omega
      have h8 := zperm_gpow_fix (gpow W 2) a 0 h2.1 h2.2 4
      rw [← gpow_mul] at h8; exact ⟨h8.1, by rw [h8.2]; omega⟩
    have h4cyc : ∀ (a b c d : Fin k) (va vb vc vd : Int),
        W.f a = b → W.v a = va → W.f b = c → W.v b = vb →
        W.f c = d → W.v c = vc → W.f d = a → W.v d = vd → va + vb + vc + vd = 0 →
        (gpow W 8).f a = a ∧ (gpow W 8).v a = 0 := by
      intro a b c d va vb vc vd hfa hva hfb hvb hfc hvc hfd hvd hsum
      have h4 : (gpow W 4).f a = a ∧ (gpow W 4).v a = 0 := by
        change W.f (W.f (W.f (W.f a))) = a ∧ W.v a + (W.v (W.f a) + (W.v (W.f (W.f a)) + (W.v (W.f (W.f (W.f a))) + 0))) = 0
        rw [hfa, hfb, hfc, hfd, hva, hvb, hvc, hvd]; omega
      have h8 := zperm_gpow_fix (gpow W 4) a 0 h4.1 h4.2 2
      rw [← gpow_mul] at h8; exact ⟨h8.1, by rw [h8.2]; omega⟩
    have h8cyc : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Fin k) (v0 v1 v2 v3 v4 v5 v6 v7 : Int),
        W.f a0 = a1 → W.v a0 = v0 → W.f a1 = a2 → W.v a1 = v1 →
        W.f a2 = a3 → W.v a2 = v2 → W.f a3 = a4 → W.v a3 = v3 →
        W.f a4 = a5 → W.v a4 = v4 → W.f a5 = a6 → W.v a5 = v5 →
        W.f a6 = a7 → W.v a6 = v6 → W.f a7 = a0 → W.v a7 = v7 →
        v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 = 0 →
        (gpow W 8).f a0 = a0 ∧ (gpow W 8).v a0 = 0 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7 f0 v0' f1 v1' f2 v2' f3 v3' f4 v4' f5 v5' f6 v6' f7 v7' hsum
      change W.f (W.f (W.f (W.f (W.f (W.f (W.f (W.f a0))))))) = a0 ∧
        W.v a0 + (W.v (W.f a0) + (W.v (W.f (W.f a0)) + (W.v (W.f (W.f (W.f a0))) +
        (W.v (W.f (W.f (W.f (W.f a0)))) + (W.v (W.f (W.f (W.f (W.f (W.f a0))))) +
        (W.v (W.f (W.f (W.f (W.f (W.f (W.f a0)))))) + (W.v (W.f (W.f (W.f (W.f (W.f (W.f (W.f a0))))))) + 0))))))) = 0
      rw [f0, f1, f2, f3, f4, f5, f6, f7, v0', v1', v2', v3', v4', v5', v6', v7']; omega
    intro x hx
    rcases hmem x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 (by cases tb <;> decide)
    · exact h2cyc _ _ _ _ T.w1.1 T.w1.2.1 U.wp1.1 U.wp1.2.1 (by omega)
    · exact h4cyc _ _ _ _ _ _ _ _ T.w2.1 T.w2.2.1 U.wp4.1 U.wp4.2.1 U.wp2.1 U.wp2.2.1 T.w4.1 T.w4.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 (by cases tb <;> decide)
    · exact h4cyc _ _ _ _ _ _ _ _ T.w4.1 T.w4.2.1 T.w2.1 T.w2.2.1 U.wp4.1 U.wp4.2.1 U.wp2.1 U.wp2.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 (by cases tb <;> decide)
    · exact h2cyc _ _ _ _ T.w6.1 T.w6.2.1 U.wp6.1 U.wp6.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 (by cases tb <;> decide)
    · exact h2cyc _ _ _ _ U.wp1.1 U.wp1.2.1 T.w1.1 T.w1.2.1 (by omega)
    · exact h4cyc _ _ _ _ _ _ _ _ U.wp2.1 U.wp2.2.1 T.w4.1 T.w4.2.1 T.w2.1 T.w2.2.1 U.wp4.1 U.wp4.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 (by cases tb <;> decide)
    · exact h4cyc _ _ _ _ _ _ _ _ U.wp4.1 U.wp4.2.1 U.wp2.1 U.wp2.2.1 T.w4.1 T.w4.2.1 T.w2.1 T.w2.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 (by cases tb <;> decide)
    · exact h2cyc _ _ _ _ U.wp6.1 U.wp6.2.1 T.w6.1 T.w6.2.1 (by cases tb <;> decide)
    · exact h8cyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U.w2m1.1 U.w2m1.2.1 T.w3.1 T.w3.2.1 T.w5.1 T.w5.2.1 T.w0.1 T.w0.2.1 T.wpm1.1 T.wpm1.2.1 U.wp3.1 U.wp3.2.1 U.wp5.1 U.wp5.2.1 U.wp0.1 U.wp0.2.1 (by cases tb <;> decide)
  have hfwd : ∀ x : Fin k, sixPairS p x.val → sixPairS p (W.f x).val := by
    intro x hx
    rcases hmem x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [T.w0.1]; unfold sixPairS; dsimp only; omega
    · rw [T.w1.1]; unfold sixPairS; dsimp only; omega
    · rw [T.w2.1]; unfold sixPairS; dsimp only; omega
    · rw [T.w3.1]; unfold sixPairS; dsimp only; omega
    · rw [T.w4.1]; unfold sixPairS; dsimp only; omega
    · rw [T.w5.1]; unfold sixPairS; dsimp only; omega
    · rw [T.w6.1]; unfold sixPairS; dsimp only; omega
    · rw [T.wpm1.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp0.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp1.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp2.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp3.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp4.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp5.1]; unfold sixPairS; dsimp only; omega
    · rw [U.wp6.1]; unfold sixPairS; dsimp only; omega
    · rw [U.w2m1.1]; unfold sixPairS; dsimp only; omega
  have hinv : ∀ x : Fin k, sixPairS p x.val ↔ sixPairS p (W.f x).val := by
    intro x
    refine ⟨hfwd x, fun hWx => ?_⟩
    have hpow : ∀ n (y : Fin k), sixPairS p y.val → sixPairS p ((gpow W n).f y).val := by
      intro n; induction n with
      | zero => intro y hy; exact hy
      | succ n ih => intro y hy; exact ih (W.f y) (hfwd y hy)
    have h7 := hpow 7 (W.f x) hWx
    have hW8_Wx := (hW8 (W.f x) hWx).1
    have hcomm : W.f ((gpow W 7).f (W.f x)) = (gpow W 8).f (W.f x) := by
      have : W ⋆ gpow W 7 = gpow W 8 := by
        calc W ⋆ gpow W 7 = gpow W 1 ⋆ gpow W 7 := by rw [gpow_one]
          _ = gpow W 8 := (gpow_add W 1 7).symm
      exact congrArg (fun g => g.f (W.f x)) this
    have hx_eq : (gpow W 7).f (W.f x) = x := by
      have h1 := hcomm.trans hW8_Wx
      have h2 := congrArg W.fInv h1
      rwa [W.left_inv, W.left_inv] at h2
    rwa [hx_eq] at h7
  have hst : ∀ x : Fin k, sixPairS p x.val →
      WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps x := by
    intro x hx
    rcases hmem x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact T.w0.2.2
    · exact T.w1.2.2
    · exact T.w2.2.2
    · exact T.w3.2.2
    · exact T.w4.2.2
    · exact T.w5.2.2
    · exact T.w6.2.2
    · exact T.wpm1.2.2
    · exact U.wp0.2.2
    · exact U.wp1.2.2
    · exact U.wp2.2.2
    · exact U.wp3.2.2
    · exact U.wp4.2.2
    · exact U.wp5.2.2
    · exact U.wp6.2.2
    · exact U.w2m1.2.2
  exact ⟨hinv, hW8, hst⟩

/-- Backward cone and `ReachesSupp → sixPairS` for `fw10Steps` under `SixPairAgree`. -/
theorem sixPairCore_bcone {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    (∀ x : Fin k, ReachesSupp s1 s2 fw10Steps x → sixPairS p x.val) ∧
    BackwardConeIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps := by
  have F := sp_s2f ha
  have I := sp_s2i ha
  have hsupp : ∀ u : Fin k, s2.v u ≠ 0 → u.val = 1 ∨ u.val = 5 ∨ u.val = p + 1 ∨ u.val = p + 5 := by
    intro u hu
    rw [ha.s2_v_eq] at hu
    exact Classical.byContradiction fun h => by
      have h1 : u.val ≠ 1 := fun e => h (Or.inl e)
      have h2 : u.val ≠ 5 := fun e => h (Or.inr (Or.inl e))
      have h3 : u.val ≠ p + 1 := fun e => h (Or.inr (Or.inr (Or.inl e)))
      have h4 : u.val ≠ p + 5 := fun e => h (Or.inr (Or.inr (Or.inr e)))
      exact hu (sp_v_zero tb u.val h1 h2 h3 h4)
  have from_s2f : ∀ (x : Fin k) (y : Nat) (hy : y < k), s2.f x = ⟨y, hy⟩ → x.val = (s2.fInv ⟨y, hy⟩).val := by
    intro x y hy h; rw [← h, s2.left_inv]
  have from_s2i : ∀ (x : Fin k) (y : Nat) (hy : y < k), s2.fInv x = ⟨y, hy⟩ → x.val = (s2.f ⟨y, hy⟩).val := by
    intro x y hy h; rw [← h, s2.right_inv]
  have from_s1f : ∀ (x : Fin k) (y : Nat) (hy : y < k), s1.f x = ⟨y, hy⟩ → x.val = (s1.fInv ⟨y, hy⟩).val := by
    intro x y hy h; rw [← h, s1.left_inv]
  have from_s1i : ∀ (x : Fin k) (y : Nat) (hy : y < k), s1.fInv x = ⟨y, hy⟩ → x.val = (s1.f ⟨y, hy⟩).val := by
    intro x y hy h; rw [← h, s1.right_inv]
  have hsupp_ib : ∀ x : Fin k, s2.v (s2.fInv x) ≠ 0 → x.val = 0 ∨ x.val = 4 ∨ x.val = p ∨ x.val = p + 4 := by
    intro x hx
    rcases hsupp (s2.fInv x) hx with h | h | h | h
    · have := (from_s2i x 1 (by omega) (Fin.ext h)).trans F.f1; omega
    · have := (from_s2i x 5 (by omega) (Fin.ext h)).trans F.f5; omega
    · have := (from_s2i x (p + 1) (by omega) (Fin.ext h)).trans F.fp1; omega
    · have := (from_s2i x (p + 5) (by omega) (Fin.ext h)).trans F.fp5; omega
  have hR9 : ∀ x : Fin k, ReachesSupp s1 s2 [.ia] x → False := by
    intro x hx; rcases hx with h | h <;> exact h
  have hR8 : ∀ x : Fin k, ReachesSupp s1 s2 [.ib, .ia] x →
      x.val = 0 ∨ x.val = 4 ∨ x.val = p ∨ x.val = p + 4 := by
    intro x hx; rcases hx with h | h
    · exact hsupp_ib x h
    · exact False.elim (hR9 _ h)
  have hR7 : ∀ x : Fin k, ReachesSupp s1 s2 [.ib, .ib, .ia] x →
      x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = p ∨ x.val = p + 1 ∨ x.val = p + 2 ∨ x.val = p + 4 := by
    intro x hx; rcases hx with h | h
    · rcases hsupp_ib x h with e | e | e | e <;> omega
    · rcases hR8 _ h with e | e | e | e
      · have := (from_s2i x 0 (by omega) (Fin.ext e)).trans F.f0; omega
      · have := (from_s2i x 4 (by omega) (Fin.ext e)).trans F.f4; omega
      · have := (from_s2i x p (by omega) (Fin.ext e)).trans F.fp; omega
      · have := (from_s2i x (p + 4) (by omega) (Fin.ext e)).trans F.fp4; omega
  have hR6 : ∀ x : Fin k, ReachesSupp s1 s2 [.a, .ib, .ib, .ia] x →
      x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = p - 1 ∨ x.val = p ∨ x.val = p + 1 ∨ x.val = p + 3 ∨ x.val = 2 * p - 1 := by
    intro x hx; rcases hx with h | h
    · exact False.elim h
    · rcases hR7 _ h with e | e | e | e | e | e | e | e
      · have h1 := from_s1f x 0 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 0 (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x 1 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 1 (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x 2 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 2 (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x 4 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 4 (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x p (by omega) (Fin.ext e); rw [ha.s1_fInv_hi p (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x (p + 1) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 1) (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x (p + 2) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 2) (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x (p + 4) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 4) (by omega)] at h1; simp at h1; omega
  have hR5 : ∀ x : Fin k, ReachesSupp s1 s2 [.b, .a, .ib, .ib, .ia] x →
      (1 ≤ x.val ∧ x.val ≤ 5) ∨ (p + 1 ≤ x.val ∧ x.val ≤ p + 5) := by
    intro x hx; rcases hx with h | h
    · rcases hsupp x h with e | e | e | e <;> omega
    · rcases hR6 _ h with e | e | e | e | e | e | e | e
      · have := (from_s2f x 0 (by omega) (Fin.ext e)).trans I.i0; omega
      · have := (from_s2f x 1 (by omega) (Fin.ext e)).trans I.i1; omega
      · have := (from_s2f x 3 (by omega) (Fin.ext e)).trans I.i3; omega
      · have := (from_s2f x (p - 1) (by omega) (Fin.ext e)).trans I.ipm1; omega
      · have := (from_s2f x p (by omega) (Fin.ext e)).trans I.ip; omega
      · have := (from_s2f x (p + 1) (by omega) (Fin.ext e)).trans I.ip1; omega
      · have := (from_s2f x (p + 3) (by omega) (Fin.ext e)).trans I.ip3; omega
      · have := (from_s2f x (2 * p - 1) (by omega) (Fin.ext e)).trans I.i2m1; omega
  have hR4 : ∀ x : Fin k, ReachesSupp s1 s2 [.b, .b, .a, .ib, .ib, .ia] x →
      x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨
      x.val = p ∨ x.val = p + 1 ∨ x.val = p + 2 ∨ x.val = p + 4 ∨ x.val = p + 5 ∨ x.val = p + 6 := by
    intro x hx; rcases hx with h | h
    · rcases hsupp x h with e | e | e | e <;> omega
    · dsimp only [evalStep] at h
      rcases hR5 _ h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have : (s2.f x).val = 1 ∨ (s2.f x).val = 2 ∨ (s2.f x).val = 3 ∨ (s2.f x).val = 4 ∨ (s2.f x).val = 5 := by omega
        rcases this with e | e | e | e | e
        · have := (from_s2f x 1 (by omega) (Fin.ext e)).trans I.i1; omega
        · have := (from_s2f x 2 (by omega) (Fin.ext e)).trans I.i2; omega
        · have := (from_s2f x 3 (by omega) (Fin.ext e)).trans I.i3; omega
        · have := (from_s2f x 4 (by omega) (Fin.ext e)).trans I.i4; omega
        · have := (from_s2f x 5 (by omega) (Fin.ext e)).trans I.i5; omega
      · have : (s2.f x).val = p + 1 ∨ (s2.f x).val = p + 2 ∨ (s2.f x).val = p + 3 ∨ (s2.f x).val = p + 4 ∨ (s2.f x).val = p + 5 := by omega
        rcases this with e | e | e | e | e
        · have := (from_s2f x (p + 1) (by omega) (Fin.ext e)).trans I.ip1; omega
        · have := (from_s2f x (p + 2) (by omega) (Fin.ext e)).trans I.ip2; omega
        · have := (from_s2f x (p + 3) (by omega) (Fin.ext e)).trans I.ip3; omega
        · have := (from_s2f x (p + 4) (by omega) (Fin.ext e)).trans I.ip4; omega
        · have := (from_s2f x (p + 5) (by omega) (Fin.ext e)).trans I.ip5; omega
  have hR3 : ∀ x : Fin k, ReachesSupp s1 s2 [.ia, .b, .b, .a, .ib, .ib, .ia] x →
      x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨
      x.val = p + 1 ∨ x.val = p + 2 ∨ x.val = p + 3 ∨ x.val = p + 5 ∨ x.val = p + 6 ∨ x.val = p + 7 := by
    intro x hx; rcases hx with h | h
    · exact False.elim h
    · rcases hR4 _ h with e | e | e | e | e | e | e | e | e | e | e | e
      · have h1 := from_s1i x 0 (by omega) (Fin.ext e); rw [ha.s1_f_low 0 (by omega)] at h1; simp [show 1 < p by omega] at h1; omega
      · have h1 := from_s1i x 1 (by omega) (Fin.ext e); rw [ha.s1_f_low 1 (by omega)] at h1; simp [show 2 < p by omega] at h1; omega
      · have h1 := from_s1i x 2 (by omega) (Fin.ext e); rw [ha.s1_f_low 2 (by omega)] at h1; simp [show 3 < p by omega] at h1; omega
      · have h1 := from_s1i x 4 (by omega) (Fin.ext e); rw [ha.s1_f_low 4 (by omega)] at h1; simp [show 5 < p by omega] at h1; omega
      · have h1 := from_s1i x 5 (by omega) (Fin.ext e); rw [ha.s1_f_low 5 (by omega)] at h1; simp [show 6 < p by omega] at h1; omega
      · have h1 := from_s1i x 6 (by omega) (Fin.ext e); rw [ha.s1_f_low 6 (by omega)] at h1; simp [show 7 < p by omega] at h1; omega
      · have h1 := from_s1i x p (by omega) (Fin.ext e); rw [ha.s1_f_hi p (by omega)] at h1; simp [show p + 1 < 2 * p by omega] at h1; omega
      · have h1 := from_s1i x (p + 1) (by omega) (Fin.ext e); rw [ha.s1_f_hi (p + 1) (by omega)] at h1; simp [show p + 2 < 2 * p by omega] at h1; omega
      · have h1 := from_s1i x (p + 2) (by omega) (Fin.ext e); rw [ha.s1_f_hi (p + 2) (by omega)] at h1; simp [show p + 3 < 2 * p by omega] at h1; omega
      · have h1 := from_s1i x (p + 4) (by omega) (Fin.ext e); rw [ha.s1_f_hi (p + 4) (by omega)] at h1; simp [show p + 5 < 2 * p by omega] at h1; omega
      · have h1 := from_s1i x (p + 5) (by omega) (Fin.ext e); rw [ha.s1_f_hi (p + 5) (by omega)] at h1; simp [show p + 6 < 2 * p by omega] at h1; omega
      · have h1 := from_s1i x (p + 6) (by omega) (Fin.ext e); rw [ha.s1_f_hi (p + 6) (by omega)] at h1; simp [show p + 7 < 2 * p by omega] at h1; omega
  have hR2 : ∀ x : Fin k, ReachesSupp s1 s2 [.ib, .ia, .b, .b, .a, .ib, .ib, .ia] x →
      x.val = 0 ∨ (3 ≤ x.val ∧ x.val ≤ 6) ∨ x.val = p - 1 ∨
      x.val = p ∨ (p + 3 ≤ x.val ∧ x.val ≤ p + 6) ∨ x.val = 2 * p - 1 := by
    intro x hx; rcases hx with h | h
    · rcases hsupp_ib x h with e | e | e | e <;> omega
    · rcases hR3 _ h with e | e | e | e | e | e | e | e | e | e | e | e
      · have := (from_s2i x 1 (by omega) (Fin.ext e)).trans F.f1; omega
      · have := (from_s2i x 2 (by omega) (Fin.ext e)).trans F.f2; omega
      · have := (from_s2i x 3 (by omega) (Fin.ext e)).trans F.f3; omega
      · have := (from_s2i x 5 (by omega) (Fin.ext e)).trans F.f5; omega
      · have := (from_s2i x 6 (by omega) (Fin.ext e)).trans F.f6; omega
      · have := (from_s2i x 7 (by omega) (Fin.ext e)).trans F.f7; omega
      · have := (from_s2i x (p + 1) (by omega) (Fin.ext e)).trans F.fp1; omega
      · have := (from_s2i x (p + 2) (by omega) (Fin.ext e)).trans F.fp2; omega
      · have := (from_s2i x (p + 3) (by omega) (Fin.ext e)).trans F.fp3; omega
      · have := (from_s2i x (p + 5) (by omega) (Fin.ext e)).trans F.fp5; omega
      · have := (from_s2i x (p + 6) (by omega) (Fin.ext e)).trans F.fp6; omega
      · have := (from_s2i x (p + 7) (by omega) (Fin.ext e)).trans F.fp7; omega
  have hR1 : ∀ x : Fin k, ReachesSupp s1 s2 [.a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] x →
      (2 ≤ x.val ∧ x.val ≤ 5) ∨ x.val = p - 2 ∨ x.val = p - 1 ∨
      (p + 2 ≤ x.val ∧ x.val ≤ p + 5) ∨ x.val = 2 * p - 2 ∨ x.val = 2 * p - 1 := by
    intro x hx; rcases hx with h | h
    · exact False.elim h
    · dsimp only [evalStep] at h
      rcases hR2 _ h with e | ⟨hlo, hhi⟩ | e | e | ⟨hlo, hhi⟩ | e
      · have h1 := from_s1f x 0 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 0 (by omega)] at h1; simp at h1; omega
      · have : (s1.f x).val = 3 ∨ (s1.f x).val = 4 ∨ (s1.f x).val = 5 ∨ (s1.f x).val = 6 := by omega
        rcases this with e | e | e | e
        · have h1 := from_s1f x 3 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 3 (by omega)] at h1; simp at h1; omega
        · have h1 := from_s1f x 4 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 4 (by omega)] at h1; simp at h1; omega
        · have h1 := from_s1f x 5 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 5 (by omega)] at h1; simp at h1; omega
        · have h1 := from_s1f x 6 (by omega) (Fin.ext e); rw [ha.s1_fInv_low 6 (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x (p - 1) (by omega) (Fin.ext e); rw [ha.s1_fInv_low (p - 1) (by omega)] at h1; simp [show p - 1 ≠ 0 by omega] at h1; omega
      · have h1 := from_s1f x p (by omega) (Fin.ext e); rw [ha.s1_fInv_hi p (by omega)] at h1; simp at h1; omega
      · have : (s1.f x).val = p + 3 ∨ (s1.f x).val = p + 4 ∨ (s1.f x).val = p + 5 ∨ (s1.f x).val = p + 6 := by omega
        rcases this with e | e | e | e
        · have h1 := from_s1f x (p + 3) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 3) (by omega)] at h1; simp at h1; omega
        · have h1 := from_s1f x (p + 4) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 4) (by omega)] at h1; simp at h1; omega
        · have h1 := from_s1f x (p + 5) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 5) (by omega)] at h1; simp at h1; omega
        · have h1 := from_s1f x (p + 6) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (p + 6) (by omega)] at h1; simp at h1; omega
      · have h1 := from_s1f x (2 * p - 1) (by omega) (Fin.ext e); rw [ha.s1_fInv_hi (2 * p - 1) (by omega)] at h1; simp [show 2 * p - 1 ≠ p by omega] at h1; omega
  have hR0 : ∀ x : Fin k, ReachesSupp s1 s2 fw10Steps x → sixPairS p x.val := by
    intro x hx; rcases hx with h | h
    · rcases hsupp x h with e | e | e | e <;> (unfold sixPairS; omega)
    · dsimp only [evalStep, flipStep] at h
      rcases hR1 _ h with ⟨hlo, hhi⟩ | e | e | ⟨hlo, hhi⟩ | e | e
      · have : (s2.f x).val = 2 ∨ (s2.f x).val = 3 ∨ (s2.f x).val = 4 ∨ (s2.f x).val = 5 := by omega
        rcases this with e | e | e | e
        · have := (from_s2f x 2 (by omega) (Fin.ext e)).trans I.i2; unfold sixPairS; omega
        · have := (from_s2f x 3 (by omega) (Fin.ext e)).trans I.i3; unfold sixPairS; omega
        · have := (from_s2f x 4 (by omega) (Fin.ext e)).trans I.i4; unfold sixPairS; omega
        · have := (from_s2f x 5 (by omega) (Fin.ext e)).trans I.i5; unfold sixPairS; omega
      · have := (from_s2f x (p - 2) (by omega) (Fin.ext e)).trans I.ipm2; unfold sixPairS; omega
      · have := (from_s2f x (p - 1) (by omega) (Fin.ext e)).trans I.ipm1; unfold sixPairS; omega
      · have : (s2.f x).val = p + 2 ∨ (s2.f x).val = p + 3 ∨ (s2.f x).val = p + 4 ∨ (s2.f x).val = p + 5 := by omega
        rcases this with e | e | e | e
        · have := (from_s2f x (p + 2) (by omega) (Fin.ext e)).trans I.ip2; unfold sixPairS; omega
        · have := (from_s2f x (p + 3) (by omega) (Fin.ext e)).trans I.ip3; unfold sixPairS; omega
        · have := (from_s2f x (p + 4) (by omega) (Fin.ext e)).trans I.ip4; unfold sixPairS; omega
        · have := (from_s2f x (p + 5) (by omega) (Fin.ext e)).trans I.ip5; unfold sixPairS; omega
      · have := (from_s2f x (2 * p - 2) (by omega) (Fin.ext e)).trans I.i2m2; unfold sixPairS; omega
      · have := (from_s2f x (2 * p - 1) (by omega) (Fin.ext e)).trans I.i2m1; unfold sixPairS; omega
  refine ⟨hR0, ?_⟩
  refine ⟨fun x hx => by change sixPairBad p x.val; have := hR0 x hx; unfold sixPairS at this; unfold sixPairBad; omega,
          fun _ _ => trivial,
          fun x hx => by change sixPairBad p x.val; have := hR2 x hx; unfold sixPairBad; omega,
          fun _ _ => trivial,
          fun x hx => by change sixPairBad p x.val; have := hR4 x hx; unfold sixPairBad; omega,
          fun x hx => by change sixPairBad p x.val; have := hR5 x hx; unfold sixPairBad; omega,
          fun _ _ => trivial,
          fun x hx => by change sixPairBad p x.val; have := hR7 x hx; unfold sixPairBad; omega,
          fun x hx => by change sixPairBad p x.val; have := hR8 x hx; unfold sixPairBad; omega,
          fun _ _ => trivial, trivial⟩

/-- Step lemma for `sixPairC0` (shifted to start at `p + 1` so `j1 = 0` has `v = 1`). -/
def sixPairC0ShiftedVal (p n : Nat) : Nat :=
  let r := n % p
  if r = 0 then p + 1
  else if r = 1 then 0
  else if r = 2 then p + 2
  else if r = 3 then p + 3
  else if r ≤ p - 2 then p + 3 - r
  else p + 4

theorem sixPairC0ShiftedVal_lt (p n : Nat) (hp : p ≥ 8) : sixPairC0ShiftedVal p n < 2 * p := by
  unfold sixPairC0ShiftedVal; dsimp only
  repeat (split <;> try omega)

def sixPairC0Shifted (p : Nat) (hp : p ≥ 8) (n : Nat) : Fin (2 * p) :=
  ⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩

theorem sixPairC0Shifted_step (p : Nat) (hp : p ≥ 8) (tb : Bool) (n : Nat) :
    (sixPairS2 p hp tb).f (sixPairC0Shifted p hp n) = sixPairC0Shifted p hp (n + 1) := by
  have F := sp_s2f (sixPair_agree_base p hp tb)
  apply Fin.ext
  let r := n % p
  have hrlt : r < p := Nat.mod_lt n (by omega)
  have hr1 : (n + 1) % p = if r + 1 < p then r + 1 else 0 := by
    by_cases h : r + 1 < p
    · simp only [h, ↓reduceIte]
      have hdiv := Nat.div_add_mod n p
      calc (n + 1) % p = (p * (n / p) + (r + 1)) % p := by rw [show p * (n / p) + (r + 1) = n + 1 by omega]
        _ = (r + 1) % p := Nat.mul_add_mod _ _ _
        _ = r + 1 := Nat.mod_eq_of_lt h
    · simp only [h, ↓reduceIte]
      have hdiv := Nat.div_add_mod n p
      have heq : n + 1 = p * (n / p + 1) := by rw [Nat.mul_succ]; omega
      rw [heq, Nat.mul_mod_right]
  change ((sixPairS2 p hp tb).f ⟨sixPairC0ShiftedVal p n, _⟩).val = sixPairC0ShiftedVal p (n + 1)
  have hval_n : sixPairC0ShiftedVal p n =
      if r = 0 then p + 1 else if r = 1 then 0 else if r = 2 then p + 2
      else if r = 3 then p + 3 else if r ≤ p - 2 then p + 3 - r else p + 4 := rfl
  have hval_n1 : sixPairC0ShiftedVal p (n + 1) =
      if (if r + 1 < p then r + 1 else 0) = 0 then p + 1
      else if (if r + 1 < p then r + 1 else 0) = 1 then 0
      else if (if r + 1 < p then r + 1 else 0) = 2 then p + 2
      else if (if r + 1 < p then r + 1 else 0) = 3 then p + 3
      else if (if r + 1 < p then r + 1 else 0) ≤ p - 2 then p + 3 - (if r + 1 < p then r + 1 else 0)
      else p + 4 := by unfold sixPairC0ShiftedVal; rw [hr1]
  rw [hval_n1]
  by_cases h0 : r = 0
  · have hn : sixPairC0ShiftedVal p n = p + 1 := by simp [hval_n, h0]
    have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨p + 1, by omega⟩ := Fin.ext hn
    rw [hfin, F.fp1]; simp [h0, show 1 < p by omega]
  · by_cases h1 : r = 1
    · have hn : sixPairC0ShiftedVal p n = 0 := by simp [hval_n, h1]
      have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨0, by omega⟩ := Fin.ext hn
      rw [hfin, F.f0]; simp [h1, show 2 < p by omega]
    · by_cases h2 : r = 2
      · have hn : sixPairC0ShiftedVal p n = p + 2 := by simp [hval_n, h2]
        have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨p + 2, by omega⟩ := Fin.ext hn
        rw [hfin, F.fp2]; simp [h2, show 3 < p by omega]
      · by_cases h3 : r = 3
        · have hn : sixPairC0ShiftedVal p n = p + 3 := by simp [hval_n, h3]
          have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨p + 3, by omega⟩ := Fin.ext hn
          rw [hfin, F.fp3]; simp [h3, show 4 < p by omega, show 4 ≤ p - 2 by omega]
        · by_cases hle : r ≤ p - 2
          · have hn : sixPairC0ShiftedVal p n = p + 3 - r := by
              simp only [hval_n, h0, h1, h2, h3, hle, ↓reduceIte]
            by_cases hlast : r = p - 2
            · have hval : ((sixPairS2 p hp tb).f ⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩).val = p + 4 := by
                have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨5, by omega⟩ :=
                  Fin.ext (by dsimp only; rw [hn]; omega)
                rw [hfin]; exact F.f5
              rw [hval]
              simp only [show r + 1 < p by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 2) by omega, ↓reduceIte]
            · have hval : ((sixPairS2 p hp tb).f ⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩).val = p + 3 - (r + 1) := by
                have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨p + 3 - r, by omega⟩ :=
                  Fin.ext (by dsimp only; exact hn)
                rw [hfin, sixPairS2_f_eq]
                have ht : sixPairTNat p (p + 3 - r) = p + 3 - r :=
                  sixPairTNat_fixed p (p + 3 - r) hp (by omega)
                dsimp only; rw [ht]; simp only [show p + 3 - r < p by omega, show p + 3 - r ≠ 0 by omega, ↓reduceIte]; omega
              rw [hval]
              simp only [show r + 1 < p by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show r + 1 ≤ p - 2 by omega, ↓reduceIte]
          · have hlast : r = p - 1 := by omega
            have hn : sixPairC0ShiftedVal p n = p + 4 := by
              simp only [hval_n, h0, h1, h2, h3, hle, ↓reduceIte]
            have hval : ((sixPairS2 p hp tb).f ⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩).val = p + 1 := by
              have hfin : (⟨sixPairC0ShiftedVal p n, sixPairC0ShiftedVal_lt p n hp⟩ : Fin (2 * p)) = ⟨p + 4, by omega⟩ :=
                Fin.ext (by dsimp only; exact hn)
              rw [hfin]; exact F.fp4
            rw [hval]; simp only [show ¬ (r + 1 < p) by omega, ↓reduceIte]

/-- Helper: abstract finite-order lemma for an isolated word `W` (avoids unfolding `evalSteps` inside `gpow`). -/
private theorem isolated_word_fin_order {k : Nat} {s1 s2 W : ZPerm k} {w : List WordStep}
    {S_set : Fin k → Prop} {m : Nat}
    (hW : W = evalSteps s1 s2 w) (hv1 : ∀ i, s1.v i = 0)
    (hinv : ∀ x, S_set x ↔ S_set (W.f x))
    (hWm : ∀ x, S_set x → (gpow W m).f x = x ∧ (gpow W m).v x = 0)
    (hreach : ∀ x, ReachesSupp s1 s2 w x → S_set x) :
    gpow W (m * natFact k) = Grp.one := by
  apply ZPerm.ext
  · intro x
    by_cases hx : S_set x
    · have hfix := (zperm_gpow_fix (gpow W m) x 0 (hWm x hx).1 (hWm x hx).2 (natFact k)).1
      rwa [← gpow_mul] at hfix
    · have h1 : (gpow W (natFact k)).f x = x := zperm_fin_perm_pow_fact W x
      have hfix : ∀ n, (gpow (gpow W (natFact k)) n).f x = x := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => change (gpow (gpow W (natFact k)) n).f ((gpow W (natFact k)).f x) = x; rw [h1, ih]
      rw [show m * natFact k = natFact k * m from Nat.mul_comm _ _, gpow_mul]
      exact hfix m
  · intro x
    by_cases hx : S_set x
    · have hfix := (zperm_gpow_fix (gpow W m) x 0 (hWm x hx).1 (hWm x hx).2 (natFact k)).2
      rw [← gpow_mul] at hfix; rw [hfix, zperm_one_v]; omega
    · have hout : ∀ n, ¬ S_set ((gpow W n).f x) := by
        intro n; induction n with
        | zero => exact hx
        | succ n ih =>
          have hcomm : gpow W (n + 1) = W ⋆ gpow W n := by
            rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
          rw [hcomm, zperm_mul_f]; intro hmem; exact ih ((hinv _).mpr hmem)
      have hv0 : ∀ n, (gpow W n).v x = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          have hcomm : gpow W (n + 1) = W ⋆ gpow W n := by
            rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
          rw [hcomm, zperm_mul_v, ih, Int.zero_add]
          have hnr : ¬ ReachesSupp s1 s2 w ((gpow W n).f x) := fun hr => hout n (hreach _ hr)
          have ht := traceWord_v_zero_of_not_reaches hv1 w ((gpow W n).f x) hnr
          rw [traceWord_eq_evalSteps, ← hW] at ht; exact ht
      exact hv0 (m * natFact k)

/-- Complete proof of `(p, ∞)` for ALL `p ≥ 8`! -/
theorem exists_p_infty_ge_8 (p : Nat) (hp : p ≥ 8) :
    Nonempty (InfiniteChiralPolyhedron (.fin p (by omega)) .infty) := by
  let s1 := sixPairS1 p hp
  let s2 := sixPairS2 p hp false
  have ha := sixPair_agree_base p hp false
  have hht : (s1 ⋆ s2) ⋆ (s1 ⋆ s2) = Grp.one := by
    apply ZPerm.ext
    · intro x
      change s1.f (s1.fInv (sixPairT p hp (s1.f (s1.fInv (sixPairT p hp x))))) = x
      rw [s1.right_inv, s1.right_inv, sixPairT_invol]
    · intro x
      change (s2.v x + 0) + (s2.v (s1.f (s1.fInv (sixPairT p hp x))) + 0) = 0
      rw [s1.right_inv]
      change sixPairV p false x.val + 0 + (sixPairV p false (sixPairTNat p x.val) + 0) = 0
      have hsk := sixPairV_skew p hp false x.val; omega
  have hs1_ord : HasOrder s1 (.fin p (by omega)) := sixPairS1_hasOrder p hp
  have hs2_inf : HasOrder s2 .infty := by
    have hc0_v : ∀ n, n < p → s2.v (sixPairC0Shifted p hp n) = if n = 0 then 1 else 0 := by
      intro n hn
      change sixPairV p false (sixPairC0ShiftedVal p n) = if n = 0 then 1 else 0
      unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt hn]
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte]; exact sp_v_p1 false
      · simp only [h0, ↓reduceIte]
        have hne : (if n = 1 then 0 else if n = 2 then p + 2 else if n = 3 then p + 3
                    else if n ≤ p - 2 then p + 3 - n else p + 4) ≠ 1 ∧
                   (if n = 1 then 0 else if n = 2 then p + 2 else if n = 3 then p + 3
                    else if n ≤ p - 2 then p + 3 - n else p + 4) ≠ p + 1 := by
          repeat (split <;> try exact ⟨by omega, by omega⟩)
        unfold sixPairV; simp only [hne.2, hne.1, ↓reduceIte]; rfl
    have hsum : cycleWindowSum s2.v (sixPairC0Shifted p hp) 0 p = 1 := by
      have haux : ∀ m, m ≤ p → cycleWindowSum s2.v (sixPairC0Shifted p hp) 0 m = if m = 0 then 0 else 1 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [cycleWindowSum, Nat.zero_add]
          rw [ih (by omega), hc0_v m (by omega)]
          cases m <;> simp
      have h := haux p (Nat.le_refl p)
      simp only [show p ≠ 0 by omega, ↓reduceIte] at h; exact h
    have hp_fv := zperm_gpow_cycle_v s2 (sixPairC0Shifted p hp) (sixPairC0Shifted_step p hp false) p 0
    have hfp : (gpow s2 p).f (sixPairC0Shifted p hp 0) = sixPairC0Shifted p hp 0 := by
      rw [hp_fv.1]; apply Fin.ext; simp [sixPairC0Shifted, sixPairC0ShiftedVal]
    have hvp : (gpow s2 p).v (sixPairC0Shifted p hp 0) = 1 := by
      rw [hp_fv.2, hsum]
    intro m hm heq
    have hmp := zperm_gpow_fix (gpow s2 p) (sixPairC0Shifted p hp 0) 1 hfp hvp m
    rw [← gpow_mul, show p * m = m * p from Nat.mul_comm p m, gpow_mul, heq, gpow_one_base] at hmp
    have h0 := hmp.2
    rw [zperm_one_v] at h0; omega
  have hWM_of : ∀ W : ZPerm (2 * p), W = evalSteps s1 s2 fw10Steps → gpow W (8 * natFact (2 * p)) = Grp.one := by
    intro W hW
    have ⟨hS_inv, hW8, _⟩ := sixPairCore_W8_S ha W hW
    have ⟨hreaches, _⟩ := sixPairCore_bcone ha
    exact isolated_word_fin_order hW ha.s1_v0 hS_inv hW8 hreaches
  have hWM : gpow (evalSteps s1 s2 fw10Steps) (8 * natFact (2 * p)) = Grp.one := hWM_of _ rfl
  have ⟨hWr_f, hWr_v, _⟩ := sixPairCore_Wr4 ha
  have hM_pos : 8 * natFact (2 * p) ≥ 1 := Nat.mul_pos (by omega) (natFact_pos (2 * p))
  have hflip : flipSteps fw10Steps = w10Steps := rfl
  exact ⟨{
    G := GenSubgroup s1 s2
    grp := instGrpGenSubgroup s1 s2
    s1 := ⟨s1, InSubgroup2.gen1⟩
    s2 := ⟨s2, InSubgroup2.gen2⟩
    gen := genSubgroup_isGeneratedBy s1 s2
    ord1 := genSubgroup_hasOrder ⟨s1, InSubgroup2.gen1⟩ (.fin p (by omega)) hs1_ord
    ord2 := genSubgroup_hasOrder ⟨s2, InSubgroup2.gen2⟩ .infty hs2_inf
    halfTurn := Subtype.ext hht
    chiral := chiral_of_finite_vs_infinite hht fw10Steps (8 * natFact (2 * p)) 1 ⟨4, by omega⟩ (-1) hM_pos (by omega) hWM
      (by rw [gpow_one, hflip]; exact hWr_f) (by rw [gpow_one, hflip]; exact hWr_v)
    inf := genSubgroup_isInfinite_of_shift ⟨evalSteps s1 s2 w10Steps, evalSteps_inSubgroup _ _ _⟩
      1 ⟨4, by omega⟩ (-1) (by omega) (by rw [gpow_one]; exact hWr_f) (by rw [gpow_one]; exact hWr_v)
    inter := genSubgroup_intersection (fin_inf_intersection (by omega) hs1_ord.1 hs2_inf)
  }⟩

/-- Helper: `(n + 1) % q = if n % q + 1 < q then n % q + 1 else 0` for `q ≥ 1`. -/
private theorem mod_succ_eq (n q : Nat) (hq : q ≥ 1) :
    (n + 1) % q = if n % q + 1 < q then n % q + 1 else 0 := by
  by_cases h : n % q + 1 < q
  · simp only [h, ↓reduceIte]
    have hdiv := Nat.div_add_mod n q
    calc (n + 1) % q = (q * (n / q) + (n % q + 1)) % q := by rw [show q * (n / q) + (n % q + 1) = n + 1 by omega]
      _ = (n % q + 1) % q := Nat.mul_add_mod _ _ _
      _ = n % q + 1 := Nat.mod_eq_of_lt h
  · simp only [h, ↓reduceIte]
    have hdiv := Nat.div_add_mod n q
    have hlt : n % q < q := Nat.mod_lt n (by omega)
    have heq : n + 1 = q * (n / q + 1) := by rw [Nat.mul_succ]; omega
    rw [heq, Nat.mul_mod_right]

/-- Cycle 1 values for `sixPair` (length `p`, starting at `1`). -/
def sixPairC1Val (p n : Nat) : Nat :=
  let r := n % p
  if r = 0 then 1
  else if r = 1 then p
  else if r = 2 then 2
  else if r = 3 then 3
  else if r ≤ p - 2 then 2 * p + 3 - r
  else 4

theorem sixPairC1Val_lt (p n : Nat) (hp : p ≥ 8) : sixPairC1Val p n < 2 * p := by
  unfold sixPairC1Val; dsimp only; repeat (split <;> try omega)

def sixPairC1F (p : Nat) (hp : p ≥ 8) (n : Nat) : Fin (2 * p) :=
  ⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩

theorem sixPairC1F_step (p : Nat) (hp : p ≥ 8) (tb : Bool) (n : Nat) :
    (sixPairS2 p hp tb).f (sixPairC1F p hp n) = sixPairC1F p hp (n + 1) := by
  have F := sp_s2f (sixPair_agree_base p hp tb)
  apply Fin.ext
  let r := n % p
  have hrlt : r < p := Nat.mod_lt n (by omega)
  have hr1 : (n + 1) % p = if r + 1 < p then r + 1 else 0 := mod_succ_eq n p (by omega)
  change ((sixPairS2 p hp tb).f ⟨sixPairC1Val p n, _⟩).val = sixPairC1Val p (n + 1)
  have hval_n : sixPairC1Val p n =
      if r = 0 then 1 else if r = 1 then p else if r = 2 then 2
      else if r = 3 then 3 else if r ≤ p - 2 then 2 * p + 3 - r else 4 := rfl
  have hval_n1 : sixPairC1Val p (n + 1) =
      if (if r + 1 < p then r + 1 else 0) = 0 then 1
      else if (if r + 1 < p then r + 1 else 0) = 1 then p
      else if (if r + 1 < p then r + 1 else 0) = 2 then 2
      else if (if r + 1 < p then r + 1 else 0) = 3 then 3
      else if (if r + 1 < p then r + 1 else 0) ≤ p - 2 then 2 * p + 3 - (if r + 1 < p then r + 1 else 0)
      else 4 := by unfold sixPairC1Val; rw [hr1]
  rw [hval_n1]
  by_cases h0 : r = 0
  · have hn : sixPairC1Val p n = 1 := by simp [hval_n, h0]
    have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨1, by omega⟩ := Fin.ext hn
    rw [hfin, F.f1]; simp [h0, show 1 < p by omega]
  · by_cases h1 : r = 1
    · have hn : sixPairC1Val p n = p := by simp [hval_n, h1]
      have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨p, by omega⟩ := Fin.ext hn
      rw [hfin, F.fp]; simp [h1, show 2 < p by omega]
    · by_cases h2 : r = 2
      · have hn : sixPairC1Val p n = 2 := by simp [hval_n, h2]
        have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨2, by omega⟩ := Fin.ext hn
        rw [hfin, F.f2]; simp [h2, show 3 < p by omega]
      · by_cases h3 : r = 3
        · have hn : sixPairC1Val p n = 3 := by simp [hval_n, h3]
          have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨3, by omega⟩ := Fin.ext hn
          rw [hfin, F.f3]; simp [h3, show 4 < p by omega, show 4 ≤ p - 2 by omega]
        · by_cases hle : r ≤ p - 2
          · have hn : sixPairC1Val p n = 2 * p + 3 - r := by simp only [hval_n, h0, h1, h2, h3, hle, ↓reduceIte]
            by_cases hlast : r = p - 2
            · have hval : ((sixPairS2 p hp tb).f ⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩).val = 4 := by
                have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨p + 5, by omega⟩ :=
                  Fin.ext (by dsimp only; rw [hn]; omega)
                rw [hfin]; exact F.fp5
              rw [hval]
              simp only [show r + 1 < p by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 2) by omega, ↓reduceIte]
            · have hval : ((sixPairS2 p hp tb).f ⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩).val = 2 * p + 3 - (r + 1) := by
                have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨2 * p + 3 - r, by omega⟩ :=
                  Fin.ext (by dsimp only; exact hn)
                rw [hfin, sixPairS2_f_eq]
                have ht : sixPairTNat p (2 * p + 3 - r) = 2 * p + 3 - r :=
                  sixPairTNat_fixed p (2 * p + 3 - r) hp (by omega)
                dsimp only; rw [ht]; simp only [show ¬ (2 * p + 3 - r < p) by omega, show 2 * p + 3 - r ≠ p by omega, ↓reduceIte]; omega
              rw [hval]
              simp only [show r + 1 < p by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show r + 1 ≤ p - 2 by omega, ↓reduceIte]
          · have hlast : r = p - 1 := by omega
            have hn : sixPairC1Val p n = 4 := by simp only [hval_n, h0, h1, h2, h3, hle, ↓reduceIte]
            have hval : ((sixPairS2 p hp tb).f ⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩).val = 1 := by
              have hfin : (⟨sixPairC1Val p n, sixPairC1Val_lt p n hp⟩ : Fin (2 * p)) = ⟨4, by omega⟩ :=
                Fin.ext (by dsimp only; exact hn)
              rw [hfin]; exact F.f4
            rw [hval]; simp only [show ¬ (r + 1 < p) by omega, ↓reduceIte]

/-- Helper: lift `sixPairCore_W8_S` without unfolding `evalSteps` inside `gpow`. -/
private theorem sixPairCore_W8_eval {p k : Nat} {hp : p ≥ 8} {hk : k ≥ 2 * p} {tb : Bool} {s1 s2 : ZPerm k}
    (ha : SixPairAgree p k hp hk tb s1 s2) :
    (∀ x : Fin k, sixPairS p x.val ↔ sixPairS p ((evalSteps s1 s2 fw10Steps).f x).val) ∧
    (∀ x : Fin k, sixPairS p x.val → (gpow (evalSteps s1 s2 fw10Steps) 8).f x = x ∧ (gpow (evalSteps s1 s2 fw10Steps) 8).v x = 0) ∧
    (∀ x : Fin k, sixPairS p x.val →
      WordStaysIn s1 s2 (fun z => sixPairBad p z.val) (fun z => sixPairBad p z.val) fw10Steps x) :=
  sixPairCore_W8_S ha (evalSteps s1 s2 fw10Steps) rfl

/-- Base `IsolatedState p` on `k = 2 * p` vertices (`q0 = q1 = p`) for ALL `p ≥ 8`. -/
def sixPairState (p : Nat) (hp : p ≥ 8) : IsolatedState p (by omega) :=
  have ha := sixPair_agree_base p hp true
  {
    k := 2 * p
    s1 := sixPairS1 p hp
    s2 := sixPairS2 p hp true
    t := sixPairT p hp
    t_invol := sixPairT_invol p hp
    s1_v0 := fun _ => rfl
    s1_mul_s2_f := fun x => (sixPairS1 p hp).right_inv (sixPairT p hp x)
    vt_skew := fun x => by
      have h := sixPairV_skew p hp true x.val
      change sixPairV p true (sixPairTNat p x.val) = -sixPairV p true x.val; omega
    s1_ord := sixPairS1_hasOrder p hp
    q0 := p
    q1 := p
    hq0 := by omega
    hq1 := by omega
    c0 := sixPairC0Shifted p hp
    c1 := sixPairC1F p hp
    c0_step := sixPairC0Shifted_step p hp true
    c1_step := sixPairC1F_step p hp true
    c0_per := fun n => Fin.ext (by unfold sixPairC0Shifted sixPairC0ShiftedVal; simp [Nat.add_mod_right])
    c1_per := fun n => Fin.ext (by unfold sixPairC1F sixPairC1Val; simp [Nat.add_mod_right])
    c0_inj := fun a b ha' hb' heq => by
      have hv := congrArg Fin.val heq
      change sixPairC0ShiftedVal p a = sixPairC0ShiftedVal p b at hv
      unfold sixPairC0ShiftedVal at hv
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
      dsimp only at hv
      repeat (split at hv <;> try omega)
    c1_inj := fun a b ha' hb' heq => by
      have hv := congrArg Fin.val heq
      change sixPairC1Val p a = sixPairC1Val p b at hv
      unfold sixPairC1Val at hv
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hv
      dsimp only at hv
      repeat (split at hv <;> try omega)
    c0_c1_disj := fun a b heq => by
      have hv := congrArg Fin.val heq
      change sixPairC0ShiftedVal p a = sixPairC1Val p b at hv
      unfold sixPairC0ShiftedVal sixPairC1Val at hv
      have ha' := Nat.mod_lt a (by omega : 0 < p)
      have hb' := Nat.mod_lt b (by omega : 0 < p)
      dsimp only at hv
      repeat (split at hv <;> try omega)
    cover := fun x => by
      have hx := x.isLt
      by_cases h0 : x.val = 0
      · left; exact ⟨1, by omega, Fin.ext (by unfold sixPairC0Shifted sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
      · by_cases h1 : x.val = 1
        · right; exact ⟨0, by omega, Fin.ext (by unfold sixPairC1F sixPairC1Val; dsimp only; simp; omega)⟩
        · by_cases h2 : x.val = 2
          · right; exact ⟨2, by omega, Fin.ext (by unfold sixPairC1F sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
          · by_cases h3 : x.val = 3
            · right; exact ⟨3, by omega, Fin.ext (by unfold sixPairC1F sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
            · by_cases h4 : x.val = 4
              · right; exact ⟨p - 1, by omega, Fin.ext (by unfold sixPairC1F sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp [show p - 1 ≠ 0 by omega, show p - 1 ≠ 1 by omega, show p - 1 ≠ 2 by omega, show p - 1 ≠ 3 by omega, show ¬ (p - 1 ≤ p - 2) by omega]; omega)⟩
              · by_cases hlo : x.val < p
                · left; refine ⟨p + 3 - x.val, by omega, Fin.ext ?_⟩
                  change sixPairC0ShiftedVal p (p + 3 - x.val) = x.val
                  unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                  simp only [show p + 3 - x.val ≠ 0 by omega, show p + 3 - x.val ≠ 1 by omega,
                    show p + 3 - x.val ≠ 2 by omega, show p + 3 - x.val ≠ 3 by omega, show p + 3 - x.val ≤ p - 2 by omega, ↓reduceIte]; omega
                · by_cases hp0 : x.val = p
                  · right; exact ⟨1, by omega, Fin.ext (by unfold sixPairC1F sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
                  · by_cases hp1 : x.val = p + 1
                    · left; exact ⟨0, by omega, Fin.ext (by unfold sixPairC0Shifted sixPairC0ShiftedVal; dsimp only; simp; omega)⟩
                    · by_cases hp2 : x.val = p + 2
                      · left; exact ⟨2, by omega, Fin.ext (by unfold sixPairC0Shifted sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
                      · by_cases hp3 : x.val = p + 3
                        · left; exact ⟨3, by omega, Fin.ext (by unfold sixPairC0Shifted sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
                        · by_cases hp4 : x.val = p + 4
                          · left; exact ⟨p - 1, by omega, Fin.ext (by unfold sixPairC0Shifted sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp [show p - 1 ≠ 0 by omega, show p - 1 ≠ 1 by omega, show p - 1 ≠ 2 by omega, show p - 1 ≠ 3 by omega, show ¬ (p - 1 ≤ p - 2) by omega]; omega)⟩
                          · right; refine ⟨2 * p + 3 - x.val, by omega, Fin.ext ?_⟩
                            change sixPairC1Val p (2 * p + 3 - x.val) = x.val
                            unfold sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                            simp only [show 2 * p + 3 - x.val ≠ 0 by omega, show 2 * p + 3 - x.val ≠ 1 by omega,
                              show 2 * p + 3 - x.val ≠ 2 by omega, show 2 * p + 3 - x.val ≠ 3 by omega,
                              show 2 * p + 3 - x.val ≤ p - 2 by omega, ↓reduceIte]; omega
    j1 := 0
    j2 := p - 2
    hj1 := by omega
    hj2 := by omega
    c0_vj1 := by
      change sixPairV p true (sixPairC0ShiftedVal p 0) = 1
      unfold sixPairC0ShiftedVal; dsimp only; simp only [Nat.zero_mod, ↓reduceIte]; exact sp_v_p1 true
    c0_vj2 := by
      change sixPairV p true (sixPairC0ShiftedVal p (p - 2)) = -1
      have h5 : sixPairC0ShiftedVal p (p - 2) = 5 := by
        unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show p - 2 ≠ 0 by omega, show p - 2 ≠ 1 by omega, show p - 2 ≠ 2 by omega,
          show p - 2 ≠ 3 by omega, show p - 2 ≤ p - 2 by omega, ↓reduceIte]; omega
      rw [h5, sp_v_5 hp true]; rfl
    c0_vother := fun n hn hne1 hne2 => by
      change sixPairV p true (sixPairC0ShiftedVal p n) = 0
      have hval : sixPairC0ShiftedVal p n ≠ 1 ∧ sixPairC0ShiftedVal p n ≠ 5 ∧
                  sixPairC0ShiftedVal p n ≠ p + 1 ∧ sixPairC0ShiftedVal p n ≠ p + 5 := by
        unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt hn]
        repeat (split <;> try exact ⟨by omega, by omega, by omega, by omega⟩)
      exact sp_v_zero true _ hval.1 hval.2.1 hval.2.2.1 hval.2.2.2
    c1_vsum := by
      have hv : ∀ n, n < p → (sixPairS2 p hp true).v (sixPairC1F p hp n) = if n = 0 then -1 else if n = p - 2 then 1 else 0 := by
        intro n hn
        change sixPairV p true (sixPairC1Val p n) = _
        by_cases h0 : n = 0
        · subst h0; simp only [↓reduceIte]; unfold sixPairC1Val; dsimp only; simp only [Nat.zero_mod, ↓reduceIte]; exact sp_v_1 hp true
        · by_cases h2 : n = p - 2
          · subst h2; simp only [show p - 2 ≠ 0 by omega, ↓reduceIte]
            have hp5 : sixPairC1Val p (p - 2) = p + 5 := by
              unfold sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
              simp only [show p - 2 ≠ 0 by omega, show p - 2 ≠ 1 by omega, show p - 2 ≠ 2 by omega,
                show p - 2 ≠ 3 by omega, show p - 2 ≤ p - 2 by omega, ↓reduceIte]; omega
            rw [hp5, sp_v_p5 hp true]; rfl
          · simp only [h0, h2, ↓reduceIte]
            have hne : sixPairC1Val p n ≠ 1 ∧ sixPairC1Val p n ≠ 5 ∧ sixPairC1Val p n ≠ p + 1 ∧ sixPairC1Val p n ≠ p + 5 := by
              unfold sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt hn]
              repeat (split <;> try exact ⟨by omega, by omega, by omega, by omega⟩)
            exact sp_v_zero true _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
      have haux : ∀ m, m ≤ p → cycleWindowSum (sixPairS2 p hp true).v (sixPairC1F p hp) 0 m =
          (if 0 < m then -1 else 0) + (if p - 2 < m then 1 else 0) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [cycleWindowSum, Nat.zero_add]
          rw [ih (by omega), hv m (by omega)]
          by_cases h0 : m = 0
          · subst h0; simp [show ¬ (p - 2 < 0) by omega, show ¬ (p - 2 < 1) by omega]
          · by_cases h2 : m = p - 2
            · subst h2; simp [h0, show 0 < p - 2 by omega, show 0 < p - 2 + 1 by omega, show ¬ (p - 2 < p - 2) by omega]
            · have h1 : (0 < m) ↔ (0 < m + 1) := by omega
              have h3 : (p - 2 < m) ↔ (p - 2 < m + 1) := by omega
              simp only [h0, h2, h1, h3, ↓reduceIte]; omega
      have h := haux p (Nat.le_refl p)
      simp only [show 0 < p by omega, show p - 2 < p by omega, ↓reduceIte] at h; exact h
    w := fw10Steps
    S_set := fun x => sixPairS p x.val
    m_S := 8
    hm_S := by omega
    S_inv := (sixPairCore_W8_eval ha).1
    S_fin := (sixPairCore_W8_eval ha).2.1
    bad_b := fun x => sixPairBad p x.val
    bad_ib := fun x => sixPairBad p x.val
    supp_in_bad := fun u hu => by
      have hne : u.val = 1 ∨ u.val = 5 ∨ u.val = p + 1 ∨ u.val = p + 5 :=
        Classical.byContradiction fun h => hu (sp_v_zero true u.val (fun e => h (Or.inl e))
          (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr (Or.inl e)))) (fun e => h (Or.inr (Or.inr (Or.inr e)))))
      have F := sp_s2f ha
      rcases hne with e | e | e | e
      · have hf : ((sixPairS2 p hp true).f u).val = p := by rw [show u = ⟨1, by omega⟩ from Fin.ext e]; exact F.f1
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
      · have hf : ((sixPairS2 p hp true).f u).val = p + 4 := by rw [show u = ⟨5, by omega⟩ from Fin.ext e]; exact F.f5
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
      · have hf : ((sixPairS2 p hp true).f u).val = 0 := by rw [show u = ⟨p + 1, by omega⟩ from Fin.ext e]; exact F.fp1
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
      · have hf : ((sixPairS2 p hp true).f u).val = 4 := by rw [show u = ⟨p + 5, by omega⟩ from Fin.ext e]; exact F.fp5
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
    reaches_in_S := (sixPairCore_bcone ha).1
    S_stays := (sixPairCore_W8_eval ha).2.2
    bcone := (sixPairCore_bcone ha).2
    iWr := ⟨4, by omega⟩
    LWr := 1
    dWr := -2
    hdWr := by omega
    hWr_f := by rw [gpow_one]; exact (sixPairCore_Wr4 ha).1
    hWr_v := by rw [gpow_one]; exact (sixPairCore_Wr4 ha).2.1
    Wr_stays := fun r hr => by
      have hr0 : r = 0 := by omega
      subst hr0; exact (sixPairCore_Wr4 ha).2.2
  }

/-- Direct diagonal `(p, p)` for ALL `p ≥ 8`! -/
theorem exists_p_p_ge_8 (p : Nat) (hp : p ≥ 8) :
    Nonempty (InfiniteChiralPolyhedron (.fin p (by omega)) (.fin p (by omega))) :=
  (sixPairState p hp).toPolyhedron rfl

/-- Range 1 (`p ≤ q ≤ 2 * p - 10`) and Range 2 (`q ≥ 2 * p`) for ALL `p ≥ 12`! -/
theorem exists_sixPair_range1_and_2 (p q : Nat) (hp : p ≥ 12) (hq : q ≥ 3)
    (hrange : (p ≤ q ∧ q ≤ 2 * p - 10) ∨ q ≥ 2 * p) :
    Nonempty (InfiniteChiralPolyhedron (.fin p (by omega)) (.fin q hq)) := by
  let S := sixPairState p (by omega)
  have hsafe0 : ∀ j, j < p - 10 → (6 + j) < S.q0 ∧ S.IsSafe (S.c0 (6 + j)) := by
    intro j hj
    refine ⟨by change 6 + j < p; omega, ?_, ?_, ?_⟩
    · apply Fin.ext
      change sixPairTNat p (sixPairC0ShiftedVal p (6 + j)) = sixPairC0ShiftedVal p (6 + j)
      have hv : sixPairC0ShiftedVal p (6 + j) = p - 3 - j := by
        unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show 6 + j ≠ 0 by omega, show 6 + j ≠ 1 by omega, show 6 + j ≠ 2 by omega,
          show 6 + j ≠ 3 by omega, show 6 + j ≤ p - 2 by omega, ↓reduceIte]; omega
      rw [hv]; exact sixPairTNat_fixed p (p - 3 - j) (by omega) (by omega)
    · change ¬ sixPairBad p (sixPairC0ShiftedVal p (6 + j))
      have hv : sixPairC0ShiftedVal p (6 + j) = p - 3 - j := by
        unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show 6 + j ≠ 0 by omega, show 6 + j ≠ 1 by omega, show 6 + j ≠ 2 by omega,
          show 6 + j ≠ 3 by omega, show 6 + j ≤ p - 2 by omega, ↓reduceIte]; omega
      rw [hv]; unfold sixPairBad; omega
    · change ¬ sixPairBad p (S.s2.f (S.c0 (6 + j))).val
      rw [S.c0_step]
      have hv : sixPairC0ShiftedVal p (6 + j + 1) = p - 4 - j := by
        unfold sixPairC0ShiftedVal; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show 6 + j + 1 ≠ 0 by omega, show 6 + j + 1 ≠ 1 by omega, show 6 + j + 1 ≠ 2 by omega,
          show 6 + j + 1 ≠ 3 by omega, show 6 + j + 1 ≤ p - 2 by omega, ↓reduceIte]; omega
      change ¬ sixPairBad p (sixPairC0ShiftedVal p (6 + j + 1))
      rw [hv]; unfold sixPairBad; omega
  have hsafe1 : ∀ j, j < p - 10 → (6 + j) < S.q1 ∧ S.IsSafe (S.c1 (6 + j)) := by
    intro j hj
    refine ⟨by change 6 + j < p; omega, ?_, ?_, ?_⟩
    · apply Fin.ext
      change sixPairTNat p (sixPairC1Val p (6 + j)) = sixPairC1Val p (6 + j)
      have hv : sixPairC1Val p (6 + j) = 2 * p - 3 - j := by
        unfold sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show 6 + j ≠ 0 by omega, show 6 + j ≠ 1 by omega, show 6 + j ≠ 2 by omega,
          show 6 + j ≠ 3 by omega, show 6 + j ≤ p - 2 by omega, ↓reduceIte]; omega
      rw [hv]; exact sixPairTNat_fixed p (2 * p - 3 - j) (by omega) (by omega)
    · change ¬ sixPairBad p (sixPairC1Val p (6 + j))
      have hv : sixPairC1Val p (6 + j) = 2 * p - 3 - j := by
        unfold sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show 6 + j ≠ 0 by omega, show 6 + j ≠ 1 by omega, show 6 + j ≠ 2 by omega,
          show 6 + j ≠ 3 by omega, show 6 + j ≤ p - 2 by omega, ↓reduceIte]; omega
      rw [hv]; unfold sixPairBad; omega
    · change ¬ sixPairBad p (S.s2.f (S.c1 (6 + j))).val
      rw [S.c1_step]
      have hv : sixPairC1Val p (6 + j + 1) = 2 * p - 4 - j := by
        unfold sixPairC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show 6 + j + 1 ≠ 0 by omega, show 6 + j + 1 ≠ 1 by omega, show 6 + j + 1 ≠ 2 by omega,
          show 6 + j + 1 ≠ 3 by omega, show 6 + j + 1 ≤ p - 2 by omega, ↓reduceIte]; omega
      change ¬ sixPairBad p (sixPairC1Val p (6 + j + 1))
      rw [hv]; unfold sixPairBad; omega
  rcases hrange with ⟨hlo, hhi⟩ | hge
  · let L := (List.range (p - 10)).map (fun j => 6 + j)
    have hnd : L.Nodup := list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega
    have hlen : L.length = p - 10 := by simp [L]
    have h0 : ∀ u ∈ L, u < S.q0 ∧ S.IsSafe (S.c0 u) := by
      intro u hu; rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩; exact hsafe0 j (List.mem_range.mp hj)
    have h1 : ∀ v ∈ L, v < S.q1 ∧ S.IsSafe (S.c1 v) := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩; exact hsafe1 j (List.mem_range.mp hj)
    exact S.exists_in_range L L h0 hnd h1 hnd q hq (by change p ≤ q; omega) (by change q ≤ p + L.length; omega)
      (by change p ≤ q; omega) (by change q ≤ p + L.length; omega)
  · have h0 := hsafe0 0 (by omega)
    have h1 := hsafe1 0 (by omega)
    exact S.exists_ge_add_p rfl 6 6 h0.1 h0.2 h1.1 h1.2 q hq (by change q ≥ p + p; omega)

/-! ### 3-Edge Half-`p` Miracle on `k = 3 * p` for ALL `p ≥ 13` (Range 3: `2p - p/2 ≤ q ≤ 2p - 1`) -/

/-- `s1` on `Fin (3 * p)`: forward `p`-cycles `(0..p-1)` and `(p..2p-1)`, backward `p`-cycle `(2p..3p-1)`. -/
def hpS1 (p : Nat) (hp : p ≥ 13) : ZPerm (3 * p) where
  f := fun x =>
    if hx1 : x.val < p then
      if h1 : x.val + 1 < p then ⟨x.val + 1, by omega⟩ else ⟨0, by omega⟩
    else if hx2 : x.val < 2 * p then
      if h2 : x.val + 1 < 2 * p then ⟨x.val + 1, by omega⟩ else ⟨p, by omega⟩
    else
      if x.val = 2 * p then ⟨3 * p - 1, by omega⟩ else ⟨x.val - 1, by have := x.isLt; omega⟩
  fInv := fun x =>
    if hx1 : x.val < p then
      if x.val = 0 then ⟨p - 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else if hx2 : x.val < 2 * p then
      if x.val = p then ⟨2 * p - 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else
      if h3 : x.val + 1 < 3 * p then ⟨x.val + 1, h3⟩ else ⟨2 * p, by omega⟩
  left_inv := fun x => by
    apply Fin.ext; have hxlt := x.isLt
    by_cases hx1 : x.val < p
    · by_cases h1 : x.val + 1 < p
      · simp [hx1, h1]
      · simp [hx1, h1, show (0 : Nat) < p by omega]; omega
    · by_cases hx2 : x.val < 2 * p
      · by_cases h2 : x.val + 1 < 2 * p
        · simp [hx1, hx2, h2, show ¬ (x.val + 1 < p) by omega, show x.val + 1 ≠ p by omega]
        · simp [hx1, hx2, h2, show ¬ (p < p) by omega, show p < 2 * p by omega]; omega
      · by_cases h2p : x.val = 2 * p
        · simp [h2p, show ¬ (2 * p < p) by omega, show ¬ (3 * p - 1 < p) by omega,
            show ¬ (3 * p - 1 < 2 * p) by omega, show ¬ (3 * p - 1 + 1 < 3 * p) by omega]
        · simp [hx1, hx2, h2p, show ¬ (x.val - 1 < p) by omega, show ¬ (x.val - 1 < 2 * p) by omega, show x.val - 1 + 1 < 3 * p by omega]; omega
  right_inv := fun x => by
    apply Fin.ext; have hxlt := x.isLt
    by_cases hx1 : x.val < p
    · by_cases h0 : x.val = 0
      · simp [h0, show (0 : Nat) < p by omega, show p - 1 < p by omega, show ¬ (p - 1 + 1 < p) by omega]
      · simp [hx1, h0, show x.val - 1 < p by omega, show x.val - 1 + 1 < p by omega]; omega
    · by_cases hx2 : x.val < 2 * p
      · by_cases hp0 : x.val = p
        · simp [hp0, show ¬ (p < p) by omega, show p < 2 * p by omega,
            show ¬ (2 * p - 1 < p) by omega, show 2 * p - 1 < 2 * p by omega, show ¬ (2 * p - 1 + 1 < 2 * p) by omega]
        · simp [hx1, hx2, hp0, show ¬ (x.val - 1 < p) by omega, show x.val - 1 < 2 * p by omega, show x.val - 1 + 1 < 2 * p by omega]; omega
      · by_cases h3 : x.val + 1 < 3 * p
        · simp [hx1, hx2, h3, show ¬ (x.val + 1 < p) by omega, show ¬ (x.val + 1 < 2 * p) by omega, show x.val + 1 ≠ 2 * p by omega]
        · simp [hx1, hx2, h3, show ¬ (2 * p < p) by omega, show ¬ (2 * p < 2 * p) by omega]; omega
  v := fun _ => 0

theorem hpS1_hasOrder (p : Nat) (hp : p ≥ 13) : HasOrder (hpS1 p hp) (.fin p (by omega)) := by
  have hv0 : ∀ n x, (gpow (hpS1 p hp) n).v x = 0 := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; change (hpS1 p hp).v x + (gpow (hpS1 p hp) n).v _ = 0; rw [ih]; rfl
  have hf_pow : ∀ n (x : Fin (3 * p)),
      ((gpow (hpS1 p hp) n).f x).val =
      if x.val < p then (x.val + n) % p
      else if x.val < 2 * p then p + (x.val - p + n) % p
      else 2 * p + (x.val - 2 * p + p - n % p) % p := by
    intro n; induction n with
    | zero =>
      intro x; have hxlt := x.isLt; simp only [gpow, zperm_one_f, Nat.add_zero, Nat.zero_mod, Nat.sub_zero]
      by_cases hx1 : x.val < p
      · simp [hx1, Nat.mod_eq_of_lt hx1]
      · by_cases hx2 : x.val < 2 * p
        · simp [hx1, hx2, Nat.mod_eq_of_lt (by omega : x.val - p < p)]; omega
        · simp [hx1, hx2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - 2 * p < p)]; omega
    | succ n ih =>
      intro x; have hxlt := x.isLt
      have hcomm : gpow (hpS1 p hp) (n + 1) = hpS1 p hp ⋆ gpow (hpS1 p hp) n := by
        rw [show n + 1 = 1 + n by omega, gpow_add, gpow_one]
      rw [hcomm, zperm_mul_f]
      have hcur := ih x
      let cur := ((gpow (hpS1 p hp) n).f x).val
      by_cases hx1 : x.val < p
      · simp only [hx1, ↓reduceIte] at hcur ⊢
        have hcur_lt : cur < p := by rw [show cur = (x.val + n) % p from hcur]; exact Nat.mod_lt _ (by omega)
        change ((if h : cur < p then if h1 : cur + 1 < p then ⟨cur + 1, by omega⟩ else ⟨0, by omega⟩
                else if h2 : cur < 2 * p then if h3 : cur + 1 < 2 * p then ⟨cur + 1, by omega⟩ else ⟨p, by omega⟩
                else if cur = 2 * p then ⟨3 * p - 1, by omega⟩ else ⟨cur - 1, by omega⟩) : Fin (3 * p)).val = (x.val + (n + 1)) % p
        simp only [hcur_lt, ↓reduceDIte]
        have hdiv := Nat.div_add_mod (x.val + n) p
        have hcur' : (x.val + n) % p = cur := hcur.symm
        by_cases h1 : cur + 1 < p
        · simp only [h1, ↓reduceDIte]
          calc cur + 1 = (cur + 1) % p := (Nat.mod_eq_of_lt h1).symm
            _ = (p * ((x.val + n) / p) + (cur + 1)) % p := (Nat.mul_add_mod _ _ _).symm
            _ = (x.val + (n + 1)) % p := by rw [show p * ((x.val + n) / p) + (cur + 1) = x.val + (n + 1) by omega]
        · simp only [h1, ↓reduceDIte]
          have heq : x.val + (n + 1) = p * ((x.val + n) / p + 1) := by rw [Nat.mul_succ]; omega
          rw [heq, Nat.mul_mod_right]
      · by_cases hx2 : x.val < 2 * p
        · simp only [hx1, hx2, ↓reduceIte] at hcur ⊢
          have hmod_lt : (x.val - p + n) % p < p := Nat.mod_lt _ (by omega)
          have hcur1 : ¬ (cur < p) := by rw [show cur = p + (x.val - p + n) % p from hcur]; omega
          have hcur2 : cur < 2 * p := by rw [show cur = p + (x.val - p + n) % p from hcur]; omega
          change ((if h : cur < p then if h1 : cur + 1 < p then ⟨cur + 1, by omega⟩ else ⟨0, by omega⟩
                  else if h2 : cur < 2 * p then if h3 : cur + 1 < 2 * p then ⟨cur + 1, by omega⟩ else ⟨p, by omega⟩
                  else if cur = 2 * p then ⟨3 * p - 1, by omega⟩ else ⟨cur - 1, by omega⟩) : Fin (3 * p)).val = p + (x.val - p + (n + 1)) % p
          simp only [hcur1, hcur2, ↓reduceDIte]
          have hdiv := Nat.div_add_mod (x.val - p + n) p
          have hcur' : p + (x.val - p + n) % p = cur := hcur.symm
          by_cases h3 : cur + 1 < 2 * p
          · simp only [h3, ↓reduceDIte]
            have hmod1 : (x.val - p + (n + 1)) % p = (x.val - p + n) % p + 1 := by
              calc (x.val - p + (n + 1)) % p = (p * ((x.val - p + n) / p) + ((x.val - p + n) % p + 1)) % p := by
                    rw [show p * ((x.val - p + n) / p) + ((x.val - p + n) % p + 1) = x.val - p + (n + 1) by omega]
                _ = ((x.val - p + n) % p + 1) % p := Nat.mul_add_mod _ _ _
                _ = (x.val - p + n) % p + 1 := Nat.mod_eq_of_lt (by omega)
            omega
          · simp only [h3, ↓reduceDIte]
            have heq : x.val - p + (n + 1) = p * ((x.val - p + n) / p + 1) := by rw [Nat.mul_succ]; omega
            rw [heq, Nat.mul_mod_right]; omega
        · simp only [hx1, hx2, ↓reduceIte] at hcur ⊢
          have hmod_lt : (x.val - 2 * p + p - n % p) % p < p := Nat.mod_lt _ (by omega)
          have hcur1 : ¬ (cur < p) := by rw [show cur = 2 * p + (x.val - 2 * p + p - n % p) % p from hcur]; omega
          have hcur2 : ¬ (cur < 2 * p) := by rw [show cur = 2 * p + (x.val - 2 * p + p - n % p) % p from hcur]; omega
          change ((if h : cur < p then if h1 : cur + 1 < p then ⟨cur + 1, by omega⟩ else ⟨0, by omega⟩
                  else if h2 : cur < 2 * p then if h3 : cur + 1 < 2 * p then ⟨cur + 1, by omega⟩ else ⟨p, by omega⟩
                  else if cur = 2 * p then ⟨3 * p - 1, by omega⟩ else ⟨cur - 1, by omega⟩) : Fin (3 * p)).val =
                  2 * p + (x.val - 2 * p + p - (n + 1) % p) % p
          simp only [hcur1, hcur2, ↓reduceDIte]
          have hr1 := mod_succ_eq n p (by omega)
          have hnm : n % p < p := Nat.mod_lt n (by omega)
          let j := x.val - 2 * p
          have hj : j < p := by omega
          have hstep : (j + p - (n + 1) % p) % p = if (j + p - n % p) % p = 0 then p - 1 else (j + p - n % p) % p - 1 := by
            rw [hr1]
            by_cases hwrap : n % p + 1 < p
            · simp only [hwrap, ↓reduceIte]
              by_cases hjlt : j < n % p
              · have h1 : j + p - n % p < p := by omega
                have h2 : j + p - (n % p + 1) < p := by omega
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; simp only [show j + p - n % p ≠ 0 by omega, ↓reduceIte]; omega
              · by_cases hjeq : j = n % p
                · have h1 : (j + p - n % p) % p = 0 := by rw [show j + p - n % p = p by omega, Nat.mod_self]
                  have h2 : j + p - (n % p + 1) = p - 1 := by omega
                  rw [h1, h2, Nat.mod_eq_of_lt (by omega : p - 1 < p)]; simp
                · have h1 : (j + p - n % p) % p = j - n % p := by
                    calc (j + p - n % p) % p = (j - n % p + p) % p := by rw [show j + p - n % p = j - n % p + p by omega]
                      _ = (j - n % p) % p := Nat.add_mod_right _ _
                      _ = j - n % p := Nat.mod_eq_of_lt (by omega)
                  have h2 : (j + p - (n % p + 1)) % p = j - n % p - 1 := by
                    calc (j + p - (n % p + 1)) % p = (j - n % p - 1 + p) % p := by rw [show j + p - (n % p + 1) = j - n % p - 1 + p by omega]
                      _ = (j - n % p - 1) % p := Nat.add_mod_right _ _
                      _ = j - n % p - 1 := Nat.mod_eq_of_lt (by omega)
                  rw [h1, h2]; simp only [show j - n % p ≠ 0 by omega, ↓reduceIte]
            · simp only [hwrap, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              have hnm_eq : n % p = p - 1 := by omega
              rw [hnm_eq]
              by_cases hj_last : j = p - 1
              · rw [hj_last, show p - 1 + p - (p - 1) = p by omega, Nat.mod_self]; simp
              · have h1 : (j + p - (p - 1)) % p = j + 1 := by
                  rw [show j + p - (p - 1) = j + 1 by omega, Nat.mod_eq_of_lt (by omega)]
                rw [h1]; simp only [show j + 1 ≠ 0 by omega, ↓reduceIte]; omega
          have hcur_eq : cur = 2 * p + (j + p - n % p) % p := hcur
          rw [show x.val - 2 * p = j from rfl, hstep]
          by_cases h2p : cur = 2 * p
          · simp only [h2p, ↓reduceIte]
            have hz : (j + p - n % p) % p = 0 := by omega
            simp only [hz, ↓reduceIte]; omega
          · simp only [h2p, ↓reduceIte]
            have hnz : (j + p - n % p) % p ≠ 0 := by omega
            simp only [hnz, ↓reduceIte]; omega
  refine ⟨?_, ?_⟩
  · apply ZPerm.ext
    · intro x; apply Fin.ext; rw [hf_pow p x]; have hxlt := x.isLt
      by_cases hx1 : x.val < p
      · simp [hx1, zperm_one_f, Nat.add_mod_right, Nat.mod_eq_of_lt hx1]
      · by_cases hx2 : x.val < 2 * p
        · simp [hx1, hx2, zperm_one_f, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - p < p)]; omega
        · simp [hx1, hx2, zperm_one_f, Nat.mod_self, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - 2 * p < p)]; omega
    · intro x; exact hv0 p x
  · intro m hm1 hm2 heq
    have h := congrArg (fun g => (g.f ⟨0, by omega⟩).val) heq
    rw [hf_pow m ⟨0, by omega⟩, zperm_one_f] at h
    simp [show (0 : Nat) < p by omega, Nat.mod_eq_of_lt hm2] at h; omega

def hpPairs (p : Nat) : List (Nat × Nat) :=
  sixPairPairs p ++ [(8, 2 * p + p / 2 - 1), (p + 8, 3 * p - 1), (9, p + 9)]

def hpTNat (p x : Nat) : Nat := swapList (hpPairs p) x

theorem hpTNat_lt (p x : Nat) (hp : p ≥ 13) (hx : x < 3 * p) : hpTNat p x < 3 * p :=
  swapList_lt (by
    intro u hu
    simp only [hpPairs, sixPairPairs, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩) hx

theorem hpTNat_invol (p x : Nat) (hp : p ≥ 13) : hpTNat p (hpTNat p x) = x :=
  swapList_invol (by
    simp only [hpPairs, sixPairPairs, List.cons_append, List.nil_append,
      pairListDisj, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl | rfl <;> omega,
            by omega, fun u hu => by rcases hu with rfl; omega,
            by omega, fun u hu => False.elim hu, trivial⟩) x

def hpT (p : Nat) (hp : p ≥ 13) (x : Fin (3 * p)) : Fin (3 * p) :=
  ⟨hpTNat p x.val, hpTNat_lt p x.val hp x.isLt⟩

theorem hpT_invol (p : Nat) (hp : p ≥ 13) (x : Fin (3 * p)) : hpT p hp (hpT p hp x) = x :=
  Fin.ext (hpTNat_invol p x.val hp)

def hpS2 (p : Nat) (hp : p ≥ 13) : ZPerm (3 * p) where
  f := fun x => (hpS1 p hp).fInv (hpT p hp x)
  fInv := fun x => hpT p hp ((hpS1 p hp).f x)
  left_inv := fun x => by rw [(hpS1 p hp).right_inv, hpT_invol]
  right_inv := fun x => by rw [hpT_invol, (hpS1 p hp).left_inv]
  v := fun x => sixPairV p true x.val

/-- Helper: `hpTNat p x` agrees with `sixPairTNat p x` off `{8, 9, p+8, p+9, 2p+p/2-1, 3p-1}`. -/
private theorem hpTNat_eq_sixPair (p x : Nat)
    (h1 : x ≠ 8) (h2 : x ≠ 2 * p + p / 2 - 1) (h3 : x ≠ p + 8) (h4 : x ≠ 3 * p - 1)
    (h5 : x ≠ 9) (h6 : x ≠ p + 9) :
    hpTNat p x = sixPairTNat p x := by
  have haux : ∀ (L1 L2 : List (Nat × Nat)),
      (∀ u ∈ L2, x ≠ u.1 ∧ x ≠ u.2) → swapList (L1 ++ L2) x = swapList L1 x := by
    intro L1 L2 hL2
    induction L1 with
    | nil =>
      simp only [List.nil_append]
      induction L2 with
      | nil => rfl
      | cons hd tl ih =>
        have h0 := hL2 hd (List.mem_cons_self ..)
        rw [swapList_skip h0.1 h0.2]
        exact ih (fun u hu => hL2 u (List.mem_cons_of_mem _ hu))
    | cons hd tl ih =>
      simp only [List.cons_append, swapList]
      split
      · rfl
      · split
        · rfl
        · exact ih
  exact haux (sixPairPairs p) [(8, 2 * p + p / 2 - 1), (p + 8, 3 * p - 1), (9, p + 9)] (by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)

private theorem hpTNat_fixed (p x : Nat) (hp : p ≥ 13)
    (hx : (6 ≤ x ∧ x ≤ 7) ∨ (10 ≤ x ∧ x ≤ p - 1) ∨ (p + 6 ≤ x ∧ x ≤ p + 7) ∨
          (p + 10 ≤ x ∧ x ≤ 2 * p - 1) ∨ (2 * p ≤ x ∧ x ≤ 2 * p + p / 2 - 2) ∨
          (2 * p + p / 2 ≤ x ∧ x ≤ 3 * p - 2)) :
    hpTNat p x = x := by
  rw [hpTNat_eq_sixPair p x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact sixPairTNat_fixed p x (by omega) (by omega)

/-- `hpS1` and `hpS2` satisfy `SixPairAgree` on the core for ALL `p ≥ 13`! -/
theorem hp_agree (p : Nat) (hp : p ≥ 13) :
    SixPairAgree p (3 * p) (by omega) (by omega) true (hpS1 p hp) (hpS2 p hp) where
  s1_v0 := fun _ => rfl
  s1_f_low := fun x hx => by simp [hpS1, show x < p by omega]; split <;> rfl
  s1_f_hi := fun x hx => by simp [hpS1, show ¬ (x < p) by omega, show x < 2 * p by omega]; split <;> rfl
  s1_fInv_low := fun x hx => by simp [hpS1, show x < p by omega]; split <;> rfl
  s1_fInv_hi := fun x hx => by simp [hpS1, show ¬ (x < p) by omega, show x < 2 * p by omega]; split <;> rfl
  s2_f_core := fun x hx => by
    change ((hpS1 p hp).fInv (hpT p hp ⟨x, by omega⟩)).val = ((sixPairS1 p (by omega)).fInv (sixPairT p (by omega) ⟨x, by omega⟩)).val
    have ht : hpTNat p x = sixPairTNat p x :=
      hpTNat_eq_sixPair p x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hlt2 : sixPairTNat p x < 2 * p := sixPairTNat_lt p x (by omega) (by omega)
    simp only [hpS1, sixPairS1, hpT, sixPairT, ht, hlt2, ↓reduceDIte]
    split <;> split <;> rfl
  s2_v_eq := fun _ => rfl

/-- Exact value of `hpS2.f` on any vertex `x < 3 * p`. -/
theorem hpS2_f_eq (p : Nat) (hp : p ≥ 13) (x : Nat) (hx : x < 3 * p) :
    ((hpS2 p hp).f ⟨x, hx⟩).val =
      let y := hpTNat p x
      if y < p then (if y = 0 then p - 1 else y - 1)
      else if y < 2 * p then (if y = p then 2 * p - 1 else y - 1)
      else (if y + 1 < 3 * p then y + 1 else 2 * p) := by
  change ((hpS1 p hp).fInv (hpT p hp ⟨x, hx⟩)).val = _
  simp only [hpS1, hpT]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · split <;> rfl

/-- Cycle 0 of `hpS2` (length `q0 = p + p / 2`, starting at `p + 1`). -/
def hpC0Val (p n : Nat) : Nat :=
  let h := p / 2
  let r := n % (p + h)
  if r = 0 then p + 1
  else if r = 1 then 0
  else if r = 2 then p + 2
  else if r = 3 then p + 3
  else if r ≤ p - 6 then p + 3 - r
  else if r = p - 5 then p + 8
  else if r ≤ p + h - 5 then p + 4 + r
  else if r = p + h - 4 then 7
  else if r = p + h - 3 then 6
  else if r = p + h - 2 then 5
  else p + 4

theorem hpC0Val_lt (p n : Nat) (hp : p ≥ 13) : hpC0Val p n < 3 * p := by
  unfold hpC0Val; dsimp only; repeat (split <;> try omega)

def hpC0 (p : Nat) (hp : p ≥ 13) (n : Nat) : Fin (3 * p) :=
  ⟨hpC0Val p n, hpC0Val_lt p n hp⟩

/-- Cycle 1 of `hpS2` (length `q1 = 2 * p - p / 2`, starting at `1`). -/
def hpC1Val (p n : Nat) : Nat :=
  let h := p / 2
  let r := n % (2 * p - h)
  if r = 0 then 1
  else if r = 1 then p
  else if r = 2 then 2
  else if r = 3 then 3
  else if r ≤ p - 6 then 2 * p + 3 - r
  else if r = p - 5 then 8
  else if r ≤ 2 * p - h - 5 then p + h + 4 + r
  else if r = 2 * p - h - 4 then p + 7
  else if r = 2 * p - h - 3 then p + 6
  else if r = 2 * p - h - 2 then p + 5
  else 4

theorem hpC1Val_lt (p n : Nat) (hp : p ≥ 13) : hpC1Val p n < 3 * p := by
  unfold hpC1Val; dsimp only; repeat (split <;> try omega)

def hpC1 (p : Nat) (hp : p ≥ 13) (n : Nat) : Fin (3 * p) :=
  ⟨hpC1Val p n, hpC1Val_lt p n hp⟩

/-- Helper: `hpTNat` on the 3 new edges `(8, 2p+h-1)`, `(p+8, 3p-1)`, `(9, p+9)`. -/
private theorem hpTNat_new_edges (p : Nat) (hp : p ≥ 13) :
    hpTNat p 8 = 2 * p + p / 2 - 1 ∧
    hpTNat p (2 * p + p / 2 - 1) = 8 ∧
    hpTNat p (p + 8) = 3 * p - 1 ∧
    hpTNat p (3 * p - 1) = p + 8 ∧
    hpTNat p 9 = p + 9 ∧
    hpTNat p (p + 9) = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hpTNat hpPairs sixPairPairs; simp only [List.cons_append, List.nil_append]
    rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]
    exact swapList_hit1 rfl
  · unfold hpTNat hpPairs sixPairPairs; simp only [List.cons_append, List.nil_append]
    rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]
    exact swapList_hit2 (by omega) rfl
  · unfold hpTNat hpPairs sixPairPairs; simp only [List.cons_append, List.nil_append]
    rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega)]
    exact swapList_hit1 rfl
  · unfold hpTNat hpPairs sixPairPairs; simp only [List.cons_append, List.nil_append]
    rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega)]
    exact swapList_hit2 (by omega) rfl
  · unfold hpTNat hpPairs sixPairPairs; simp only [List.cons_append, List.nil_append]
    rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]
    exact swapList_hit1 rfl
  · unfold hpTNat hpPairs sixPairPairs; simp only [List.cons_append, List.nil_append]
    rw [swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega),
        swapList_skip (by omega) (by omega), swapList_skip (by omega) (by omega)]
    exact swapList_hit2 (by omega) rfl

theorem hpC0_step (p : Nat) (hp : p ≥ 13) (n : Nat) :
    (hpS2 p hp).f (hpC0 p hp n) = hpC0 p hp (n + 1) := by
  have F := sp_s2f (hp_agree p hp)
  have ⟨_, ht2ph, htp8, _, ht9, _⟩ := hpTNat_new_edges p hp
  apply Fin.ext
  let h := p / 2
  let q0 := p + h
  let r := n % q0
  have hrlt : r < q0 := Nat.mod_lt n (by omega)
  have hr1 : (n + 1) % q0 = if r + 1 < q0 then r + 1 else 0 := mod_succ_eq n q0 (by omega)
  change ((hpS2 p hp).f ⟨hpC0Val p n, _⟩).val = hpC0Val p (n + 1)
  have hval_n : hpC0Val p n =
      if r = 0 then p + 1 else if r = 1 then 0 else if r = 2 then p + 2 else if r = 3 then p + 3
      else if r ≤ p - 6 then p + 3 - r else if r = p - 5 then p + 8 else if r ≤ p + h - 5 then p + 4 + r
      else if r = p + h - 4 then 7 else if r = p + h - 3 then 6 else if r = p + h - 2 then 5 else p + 4 := rfl
  have hval_n1 : hpC0Val p (n + 1) =
      let r' := if r + 1 < q0 then r + 1 else 0
      if r' = 0 then p + 1 else if r' = 1 then 0 else if r' = 2 then p + 2 else if r' = 3 then p + 3
      else if r' ≤ p - 6 then p + 3 - r' else if r' = p - 5 then p + 8 else if r' ≤ p + h - 5 then p + 4 + r'
      else if r' = p + h - 4 then 7 else if r' = p + h - 3 then 6 else if r' = p + h - 2 then 5 else p + 4 := by
    unfold hpC0Val; dsimp only; rw [hr1]
  rw [hval_n1]; dsimp only
  have eval_at : ∀ a b (ha : a < 3 * p), hpC0Val p n = a → ((hpS2 p hp).f ⟨a, ha⟩).val = b →
      ((hpS2 p hp).f ⟨hpC0Val p n, hpC0Val_lt p n hp⟩).val = b := by
    intro a b ha hna hfb; rw [show (⟨hpC0Val p n, hpC0Val_lt p n hp⟩ : Fin (3 * p)) = ⟨a, ha⟩ from Fin.ext hna]; exact hfb
  by_cases h0 : r = 0
  · rw [eval_at (p + 1) 0 (by omega) (by simp [hval_n, h0]) F.fp1]; simp [h0, show 1 < q0 by omega]
  · by_cases h1 : r = 1
    · rw [eval_at 0 (p + 2) (by omega) (by simp [hval_n, h1]) F.f0]; simp [h1, show 2 < q0 by omega]
    · by_cases h2 : r = 2
      · rw [eval_at (p + 2) (p + 3) (by omega) (by simp [hval_n, h2]) F.fp2]; simp [h2, show 3 < q0 by omega]
      · by_cases h3 : r = 3
        · rw [eval_at (p + 3) (p - 1) (by omega) (by simp [hval_n, h3]) F.fp3]
          simp [h3, show 4 < q0 by omega, show 4 ≤ p - 6 by omega]
        · by_cases h4 : r ≤ p - 6
          · have hn : hpC0Val p n = p + 3 - r := by simp only [hval_n, h0, h1, h2, h3, h4, ↓reduceIte]
            by_cases hlast : r = p - 6
            · have hf9 : ((hpS2 p hp).f ⟨9, by omega⟩).val = p + 8 := by
                rw [hpS2_f_eq, show hpTNat p 9 = p + 9 from ht9]
                simp only [show ¬ (p + 9 < p) by omega, show p + 9 < 2 * p by omega, show p + 9 ≠ p by omega, ↓reduceIte]; omega
              rw [eval_at 9 (p + 8) (by omega) (by rw [hn]; omega) hf9]
              simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega, ↓reduceIte]
              simp only [show r + 1 = p - 5 by omega, ↓reduceIte]
            · have hfx : ((hpS2 p hp).f ⟨p + 3 - r, by omega⟩).val = p + 3 - (r + 1) := by
                rw [hpS2_f_eq, hpTNat_fixed p (p + 3 - r) hp (by omega)]
                simp only [show p + 3 - r < p by omega, show p + 3 - r ≠ 0 by omega, ↓reduceIte]; omega
              rw [eval_at (p + 3 - r) (p + 3 - (r + 1)) (by omega) hn hfx]
              simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show r + 1 ≤ p - 6 by omega, ↓reduceIte]
          · by_cases h5 : r = p - 5
            · have hn : hpC0Val p n = p + 8 := by simp only [hval_n, h0, h1, h2, h3, h4, ↓reduceIte]; simp only [h5, ↓reduceIte]
              have hfp8 : ((hpS2 p hp).f ⟨p + 8, by omega⟩).val = 2 * p := by
                rw [hpS2_f_eq, show hpTNat p (p + 8) = 3 * p - 1 from htp8]
                simp only [show ¬ (3 * p - 1 < p) by omega, show ¬ (3 * p - 1 < 2 * p) by omega,
                  show ¬ (3 * p - 1 + 1 < 3 * p) by omega, ↓reduceIte]
              rw [eval_at (p + 8) (2 * p) (by omega) hn hfp8]
              simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                show r + 1 ≠ p - 5 by omega, show r + 1 ≤ p + h - 5 by omega, ↓reduceIte]; omega
            · by_cases h6 : r ≤ p + h - 5
              · have hn : hpC0Val p n = p + 4 + r := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                by_cases hlast : r = p + h - 5
                · have hfe : ((hpS2 p hp).f ⟨2 * p + h - 1, by omega⟩).val = 7 := by
                    rw [hpS2_f_eq, show hpTNat p (2 * p + h - 1) = 8 from ht2ph]
                    simp only [show 8 < p by omega, show (8 : Nat) ≠ 0 by omega, ↓reduceIte]
                  rw [eval_at (2 * p + h - 1) 7 (by omega) (by rw [hn]; omega) hfe]
                  simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                    show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                    show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ p + h - 5) by omega, ↓reduceIte]
                  simp only [show r + 1 = p + h - 4 by omega, ↓reduceIte]
                · have hfx : ((hpS2 p hp).f ⟨p + 4 + r, by omega⟩).val = p + 4 + (r + 1) := by
                    rw [hpS2_f_eq, hpTNat_fixed p (p + 4 + r) hp (by omega)]
                    simp only [show ¬ (p + 4 + r < p) by omega, show ¬ (p + 4 + r < 2 * p) by omega,
                      show p + 4 + r + 1 < 3 * p by omega, ↓reduceIte]; omega
                  rw [eval_at (p + 4 + r) (p + 4 + (r + 1)) (by omega) hn hfx]
                  simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                    show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                    show r + 1 ≠ p - 5 by omega, show r + 1 ≤ p + h - 5 by omega, ↓reduceIte]
              · by_cases h7 : r = p + h - 4
                · have hn : hpC0Val p n = 7 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; simp only [h7, ↓reduceIte]
                  rw [eval_at 7 6 (by omega) hn F.f7]
                  simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                    show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                    show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ p + h - 5) by omega,
                    show r + 1 ≠ p + h - 4 by omega, ↓reduceIte]
                  simp only [show r + 1 = p + h - 3 by omega, ↓reduceIte]
                · by_cases h8 : r = p + h - 3
                  · have hn : hpC0Val p n = 6 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]; simp only [h8, ↓reduceIte]
                    rw [eval_at 6 5 (by omega) hn F.f6]
                    simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                      show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                      show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ p + h - 5) by omega,
                      show r + 1 ≠ p + h - 4 by omega, show r + 1 ≠ p + h - 3 by omega, ↓reduceIte]
                    simp only [show r + 1 = p + h - 2 by omega, ↓reduceIte]
                  · by_cases h9 : r = p + h - 2
                    · have hn : hpC0Val p n = 5 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; simp only [h9, ↓reduceIte]
                      rw [eval_at 5 (p + 4) (by omega) hn F.f5]
                      simp only [show r + 1 < q0 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                        show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                        show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ p + h - 5) by omega,
                        show r + 1 ≠ p + h - 4 by omega, show r + 1 ≠ p + h - 3 by omega,
                        show r + 1 ≠ p + h - 2 by omega, ↓reduceIte]
                    · have hn : hpC0Val p n = p + 4 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
                      rw [eval_at (p + 4) (p + 1) (by omega) hn F.fp4]
                      simp only [show ¬ (r + 1 < q0) by omega, ↓reduceIte]

theorem hpC1_step (p : Nat) (hp : p ≥ 13) (n : Nat) :
    (hpS2 p hp).f (hpC1 p hp n) = hpC1 p hp (n + 1) := by
  have F := sp_s2f (hp_agree p hp)
  have ⟨ht8, _, _, ht3m1, _, htp9⟩ := hpTNat_new_edges p hp
  apply Fin.ext
  let h := p / 2
  let q1 := 2 * p - h
  let r := n % q1
  have hrlt : r < q1 := Nat.mod_lt n (by omega)
  have hr1 : (n + 1) % q1 = if r + 1 < q1 then r + 1 else 0 := mod_succ_eq n q1 (by omega)
  change ((hpS2 p hp).f ⟨hpC1Val p n, _⟩).val = hpC1Val p (n + 1)
  have hval_n : hpC1Val p n =
      if r = 0 then 1 else if r = 1 then p else if r = 2 then 2 else if r = 3 then 3
      else if r ≤ p - 6 then 2 * p + 3 - r else if r = p - 5 then 8 else if r ≤ 2 * p - h - 5 then p + h + 4 + r
      else if r = 2 * p - h - 4 then p + 7 else if r = 2 * p - h - 3 then p + 6 else if r = 2 * p - h - 2 then p + 5 else 4 := rfl
  have hval_n1 : hpC1Val p (n + 1) =
      let r' := if r + 1 < q1 then r + 1 else 0
      if r' = 0 then 1 else if r' = 1 then p else if r' = 2 then 2 else if r' = 3 then 3
      else if r' ≤ p - 6 then 2 * p + 3 - r' else if r' = p - 5 then 8 else if r' ≤ 2 * p - h - 5 then p + h + 4 + r'
      else if r' = 2 * p - h - 4 then p + 7 else if r' = 2 * p - h - 3 then p + 6 else if r' = 2 * p - h - 2 then p + 5 else 4 := by
    unfold hpC1Val; dsimp only; rw [hr1]
  rw [hval_n1]; dsimp only
  have eval_at : ∀ a b (ha : a < 3 * p), hpC1Val p n = a → ((hpS2 p hp).f ⟨a, ha⟩).val = b →
      ((hpS2 p hp).f ⟨hpC1Val p n, hpC1Val_lt p n hp⟩).val = b := by
    intro a b ha hna hfb; rw [show (⟨hpC1Val p n, hpC1Val_lt p n hp⟩ : Fin (3 * p)) = ⟨a, ha⟩ from Fin.ext hna]; exact hfb
  by_cases h0 : r = 0
  · rw [eval_at 1 p (by omega) (by simp [hval_n, h0]) F.f1]; simp [h0, show 1 < q1 by omega]
  · by_cases h1 : r = 1
    · rw [eval_at p 2 (by omega) (by simp [hval_n, h1]) F.fp]; simp [h1, show 2 < q1 by omega]
    · by_cases h2 : r = 2
      · rw [eval_at 2 3 (by omega) (by simp [hval_n, h2]) F.f2]; simp [h2, show 3 < q1 by omega]
      · by_cases h3 : r = 3
        · rw [eval_at 3 (2 * p - 1) (by omega) (by simp [hval_n, h3]) F.f3]
          simp [h3, show 4 < q1 by omega, show 4 ≤ p - 6 by omega]
        · by_cases h4 : r ≤ p - 6
          · have hn : hpC1Val p n = 2 * p + 3 - r := by simp only [hval_n, h0, h1, h2, h3, h4, ↓reduceIte]
            by_cases hlast : r = p - 6
            · have hfp9 : ((hpS2 p hp).f ⟨p + 9, by omega⟩).val = 8 := by
                rw [hpS2_f_eq, show hpTNat p (p + 9) = 9 from htp9]
                simp only [show 9 < p by omega, show (9 : Nat) ≠ 0 by omega, ↓reduceIte]
              rw [eval_at (p + 9) 8 (by omega) (by rw [hn]; omega) hfp9]
              simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega, ↓reduceIte]
              simp only [show r + 1 = p - 5 by omega, ↓reduceIte]
            · have hfx : ((hpS2 p hp).f ⟨2 * p + 3 - r, by omega⟩).val = 2 * p + 3 - (r + 1) := by
                rw [hpS2_f_eq, hpTNat_fixed p (2 * p + 3 - r) hp (by omega)]
                simp only [show ¬ (2 * p + 3 - r < p) by omega, show 2 * p + 3 - r < 2 * p by omega,
                  show 2 * p + 3 - r ≠ p by omega, ↓reduceIte]; omega
              rw [eval_at (2 * p + 3 - r) (2 * p + 3 - (r + 1)) (by omega) hn hfx]
              simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show r + 1 ≤ p - 6 by omega, ↓reduceIte]
          · by_cases h5 : r = p - 5
            · have hn : hpC1Val p n = 8 := by simp only [hval_n, h0, h1, h2, h3, h4, ↓reduceIte]; simp only [h5, ↓reduceIte]
              have hf8 : ((hpS2 p hp).f ⟨8, by omega⟩).val = 2 * p + h := by
                rw [hpS2_f_eq, show hpTNat p 8 = 2 * p + h - 1 from ht8]
                simp only [show ¬ (2 * p + h - 1 < p) by omega, show ¬ (2 * p + h - 1 < 2 * p) by omega,
                  show 2 * p + h - 1 + 1 < 3 * p by omega, ↓reduceIte]; omega
              rw [eval_at 8 (2 * p + h) (by omega) hn hf8]
              simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                show r + 1 ≠ p - 5 by omega, show r + 1 ≤ 2 * p - h - 5 by omega, ↓reduceIte]; omega
            · by_cases h6 : r ≤ 2 * p - h - 5
              · have hn : hpC1Val p n = p + h + 4 + r := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                by_cases hlast : r = 2 * p - h - 5
                · have hfe : ((hpS2 p hp).f ⟨3 * p - 1, by omega⟩).val = p + 7 := by
                    rw [hpS2_f_eq, show hpTNat p (3 * p - 1) = p + 8 from ht3m1]
                    simp only [show ¬ (p + 8 < p) by omega, show p + 8 < 2 * p by omega,
                      show p + 8 ≠ p by omega, ↓reduceIte]; omega
                  rw [eval_at (3 * p - 1) (p + 7) (by omega) (by rw [hn]; omega) hfe]
                  simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                    show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                    show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ 2 * p - h - 5) by omega, ↓reduceIte]
                  simp only [show r + 1 = 2 * p - h - 4 by omega, ↓reduceIte]
                · have hfx : ((hpS2 p hp).f ⟨p + h + 4 + r, by omega⟩).val = p + h + 4 + (r + 1) := by
                    rw [hpS2_f_eq, hpTNat_fixed p (p + h + 4 + r) hp (by omega)]
                    simp only [show ¬ (p + h + 4 + r < p) by omega, show ¬ (p + h + 4 + r < 2 * p) by omega,
                      show p + h + 4 + r + 1 < 3 * p by omega, ↓reduceIte]; omega
                  rw [eval_at (p + h + 4 + r) (p + h + 4 + (r + 1)) (by omega) hn hfx]
                  simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                    show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                    show r + 1 ≠ p - 5 by omega, show r + 1 ≤ 2 * p - h - 5 by omega, ↓reduceIte]
              · by_cases h7 : r = 2 * p - h - 4
                · have hn : hpC1Val p n = p + 7 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]; simp only [h7, ↓reduceIte]
                  rw [eval_at (p + 7) (p + 6) (by omega) hn F.fp7]
                  simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                    show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                    show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ 2 * p - h - 5) by omega,
                    show r + 1 ≠ 2 * p - h - 4 by omega, ↓reduceIte]
                  simp only [show r + 1 = 2 * p - h - 3 by omega, ↓reduceIte]
                · by_cases h8 : r = 2 * p - h - 3
                  · have hn : hpC1Val p n = p + 6 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]; simp only [h8, ↓reduceIte]
                    rw [eval_at (p + 6) (p + 5) (by omega) hn F.fp6]
                    simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                      show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                      show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ 2 * p - h - 5) by omega,
                      show r + 1 ≠ 2 * p - h - 4 by omega, show r + 1 ≠ 2 * p - h - 3 by omega, ↓reduceIte]
                    simp only [show r + 1 = 2 * p - h - 2 by omega, ↓reduceIte]
                  · by_cases h9 : r = 2 * p - h - 2
                    · have hn : hpC1Val p n = p + 5 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; simp only [h9, ↓reduceIte]
                      rw [eval_at (p + 5) 4 (by omega) hn F.fp5]
                      simp only [show r + 1 < q1 by omega, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
                        show r + 1 ≠ 2 by omega, show r + 1 ≠ 3 by omega, show ¬ (r + 1 ≤ p - 6) by omega,
                        show r + 1 ≠ p - 5 by omega, show ¬ (r + 1 ≤ 2 * p - h - 5) by omega,
                        show r + 1 ≠ 2 * p - h - 4 by omega, show r + 1 ≠ 2 * p - h - 3 by omega,
                        show r + 1 ≠ 2 * p - h - 2 by omega, ↓reduceIte]
                    · have hn : hpC1Val p n = 4 := by simp only [hval_n, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
                      rw [eval_at 4 1 (by omega) hn F.f4]
                      simp only [show ¬ (r + 1 < q1) by omega, ↓reduceIte]

private def hpC0Inv (p y : Nat) : Nat :=
  if y = p + 1 then 0
  else if y = 0 then 1
  else if y = p + 2 then 2
  else if y = p + 3 then 3
  else if 9 ≤ y ∧ y ≤ p - 1 then p + 3 - y
  else if y = p + 8 then p - 5
  else if 2 * p ≤ y ∧ y ≤ 2 * p + p / 2 - 1 then y - p - 4
  else if y = 7 then p + p / 2 - 4
  else if y = 6 then p + p / 2 - 3
  else if y = 5 then p + p / 2 - 2
  else p + p / 2 - 1

private theorem hpC0Inv_left (p x : Nat) (hp : p ≥ 13) (hx : x < p + p / 2) :
    hpC0Inv p (hpC0Val p x) = x := by
  have h1 : ∀ y, y = hpC0Val p x → hpC0Inv p y = x := by
    intro y hy; unfold hpC0Val at hy; dsimp only at hy; rw [Nat.mod_eq_of_lt hx] at hy
    have hsplit : (x = 0 ∧ y = p + 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = p + 2) ∨
        (x = 3 ∧ y = p + 3) ∨ ((4 ≤ x ∧ x ≤ p - 6) ∧ y = p + 3 - x) ∨
        (x = p - 5 ∧ y = p + 8) ∨ ((p - 4 ≤ x ∧ x ≤ p + p / 2 - 5) ∧ y = p + 4 + x) ∨
        (x = p + p / 2 - 4 ∧ y = 7) ∨ (x = p + p / 2 - 3 ∧ y = 6) ∨
        (x = p + p / 2 - 2 ∧ y = 5) ∨ (x = p + p / 2 - 1 ∧ y = p + 4) := by
      split at hy
      · exact Or.inl ⟨by omega, by omega⟩
      · split at hy
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · split at hy
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · split at hy
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            · split at hy
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega⟩))))
              · split at hy
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
                · split at hy
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega⟩))))))
                  · split at hy
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
                    · split at hy
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))
                      · split at hy
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))
    unfold hpC0Inv
    rcases hsplit with ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨⟨h1, h2⟩, ey⟩ | ⟨ex, ey⟩ | ⟨⟨h1, h2⟩, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩
    · simp only [ey, ↓reduceIte]; omega
    · simp only [ey, show (0 : Nat) ≠ p + 1 by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 2 ≠ p + 1 by omega, show p + 2 ≠ 0 by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 3 ≠ p + 1 by omega, show p + 3 ≠ 0 by omega, show p + 3 ≠ p + 2 by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 3 - x ≠ p + 1 by omega, show p + 3 - x ≠ 0 by omega, show p + 3 - x ≠ p + 2 by omega,
        show p + 3 - x ≠ p + 3 by omega, show 9 ≤ p + 3 - x ∧ p + 3 - x ≤ p - 1 by omega, and_self, ↓reduceIte]; omega
    · simp only [ey, show p + 8 ≠ p + 1 by omega, show p + 8 ≠ 0 by omega, show p + 8 ≠ p + 2 by omega,
        show p + 8 ≠ p + 3 by omega, show ¬ (9 ≤ p + 8 ∧ p + 8 ≤ p - 1) by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 4 + x ≠ p + 1 by omega, show p + 4 + x ≠ 0 by omega, show p + 4 + x ≠ p + 2 by omega,
        show p + 4 + x ≠ p + 3 by omega, show ¬ (9 ≤ p + 4 + x ∧ p + 4 + x ≤ p - 1) by omega,
        show p + 4 + x ≠ p + 8 by omega, show 2 * p ≤ p + 4 + x ∧ p + 4 + x ≤ 2 * p + p / 2 - 1 by omega, and_self, ↓reduceIte]; omega
    · simp only [ey, show (7 : Nat) ≠ p + 1 by omega, show (7 : Nat) ≠ 0 by omega, show (7 : Nat) ≠ p + 2 by omega,
        show (7 : Nat) ≠ p + 3 by omega, show ¬ (9 ≤ (7 : Nat) ∧ (7 : Nat) ≤ p - 1) by omega,
        show (7 : Nat) ≠ p + 8 by omega, show ¬ (2 * p ≤ (7 : Nat) ∧ (7 : Nat) ≤ 2 * p + p / 2 - 1) by omega, ↓reduceIte]; omega
    · simp only [ey, show (6 : Nat) ≠ p + 1 by omega, show (6 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ p + 2 by omega,
        show (6 : Nat) ≠ p + 3 by omega, show ¬ (9 ≤ (6 : Nat) ∧ (6 : Nat) ≤ p - 1) by omega,
        show (6 : Nat) ≠ p + 8 by omega, show ¬ (2 * p ≤ (6 : Nat) ∧ (6 : Nat) ≤ 2 * p + p / 2 - 1) by omega,
        show (6 : Nat) ≠ 7 by omega, ↓reduceIte]; omega
    · simp only [ey, show (5 : Nat) ≠ p + 1 by omega, show (5 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ p + 2 by omega,
        show (5 : Nat) ≠ p + 3 by omega, show ¬ (9 ≤ (5 : Nat) ∧ (5 : Nat) ≤ p - 1) by omega,
        show (5 : Nat) ≠ p + 8 by omega, show ¬ (2 * p ≤ (5 : Nat) ∧ (5 : Nat) ≤ 2 * p + p / 2 - 1) by omega,
        show (5 : Nat) ≠ 7 by omega, show (5 : Nat) ≠ 6 by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 4 ≠ p + 1 by omega, show p + 4 ≠ 0 by omega, show p + 4 ≠ p + 2 by omega,
        show p + 4 ≠ p + 3 by omega, show ¬ (9 ≤ p + 4 ∧ p + 4 ≤ p - 1) by omega,
        show p + 4 ≠ p + 8 by omega, show ¬ (2 * p ≤ p + 4 ∧ p + 4 ≤ 2 * p + p / 2 - 1) by omega,
        show p + 4 ≠ 7 by omega, show p + 4 ≠ 6 by omega, show p + 4 ≠ 5 by omega, ↓reduceIte]; omega
  exact h1 _ rfl

private theorem hpC0Val_inj (p a b : Nat) (hp : p ≥ 13)
    (ha : a < p + p / 2) (hb : b < p + p / 2) (hv : hpC0Val p a = hpC0Val p b) : a = b := by
  rw [← hpC0Inv_left p a hp ha, ← hpC0Inv_left p b hp hb, hv]

private def hpC1Inv (p y : Nat) : Nat :=
  if y = 1 then 0
  else if y = p then 1
  else if y = 2 then 2
  else if y = 3 then 3
  else if p + 9 ≤ y ∧ y ≤ 2 * p - 1 then 2 * p + 3 - y
  else if y = 8 then p - 5
  else if 2 * p + p / 2 ≤ y ∧ y ≤ 3 * p - 1 then y - p - p / 2 - 4
  else if y = p + 7 then 2 * p - p / 2 - 4
  else if y = p + 6 then 2 * p - p / 2 - 3
  else if y = p + 5 then 2 * p - p / 2 - 2
  else 2 * p - p / 2 - 1

private theorem hpC1Inv_left (p x : Nat) (hp : p ≥ 13) (hx : x < 2 * p - p / 2) :
    hpC1Inv p (hpC1Val p x) = x := by
  have h1 : ∀ y, y = hpC1Val p x → hpC1Inv p y = x := by
    intro y hy; unfold hpC1Val at hy; dsimp only at hy; rw [Nat.mod_eq_of_lt hx] at hy
    have hsplit : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = p) ∨ (x = 2 ∧ y = 2) ∨
        (x = 3 ∧ y = 3) ∨ ((4 ≤ x ∧ x ≤ p - 6) ∧ y = 2 * p + 3 - x) ∨
        (x = p - 5 ∧ y = 8) ∨ ((p - 4 ≤ x ∧ x ≤ 2 * p - p / 2 - 5) ∧ y = p + p / 2 + 4 + x) ∨
        (x = 2 * p - p / 2 - 4 ∧ y = p + 7) ∨ (x = 2 * p - p / 2 - 3 ∧ y = p + 6) ∨
        (x = 2 * p - p / 2 - 2 ∧ y = p + 5) ∨ (x = 2 * p - p / 2 - 1 ∧ y = 4) := by
      split at hy
      · exact Or.inl ⟨by omega, by omega⟩
      · split at hy
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · split at hy
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · split at hy
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            · split at hy
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega⟩))))
              · split at hy
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
                · split at hy
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega⟩))))))
                  · split at hy
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
                    · split at hy
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))
                      · split at hy
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))
    unfold hpC1Inv
    rcases hsplit with ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨⟨h1, h2⟩, ey⟩ | ⟨ex, ey⟩ | ⟨⟨h1, h2⟩, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩
    · simp only [ey, ↓reduceIte]; omega
    · simp only [ey, show p ≠ 1 by omega, ↓reduceIte]; omega
    · simp only [ey, show (2 : Nat) ≠ 1 by omega, show (2 : Nat) ≠ p by omega, ↓reduceIte]; omega
    · simp only [ey, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ p by omega, show (3 : Nat) ≠ 2 by omega, ↓reduceIte]; omega
    · simp only [ey, show 2 * p + 3 - x ≠ 1 by omega, show 2 * p + 3 - x ≠ p by omega, show 2 * p + 3 - x ≠ 2 by omega,
        show 2 * p + 3 - x ≠ 3 by omega, show p + 9 ≤ 2 * p + 3 - x ∧ 2 * p + 3 - x ≤ 2 * p - 1 by omega, and_self, ↓reduceIte]; omega
    · simp only [ey, show (8 : Nat) ≠ 1 by omega, show (8 : Nat) ≠ p by omega, show (8 : Nat) ≠ 2 by omega,
        show (8 : Nat) ≠ 3 by omega, show ¬ (p + 9 ≤ (8 : Nat) ∧ (8 : Nat) ≤ 2 * p - 1) by omega, ↓reduceIte]; omega
    · simp only [ey, show p + p / 2 + 4 + x ≠ 1 by omega, show p + p / 2 + 4 + x ≠ p by omega, show p + p / 2 + 4 + x ≠ 2 by omega,
        show p + p / 2 + 4 + x ≠ 3 by omega, show ¬ (p + 9 ≤ p + p / 2 + 4 + x ∧ p + p / 2 + 4 + x ≤ 2 * p - 1) by omega,
        show p + p / 2 + 4 + x ≠ 8 by omega, show 2 * p + p / 2 ≤ p + p / 2 + 4 + x ∧ p + p / 2 + 4 + x ≤ 3 * p - 1 by omega, and_self, ↓reduceIte]; omega
    · simp only [ey, show p + 7 ≠ 1 by omega, show p + 7 ≠ p by omega, show p + 7 ≠ 2 by omega,
        show p + 7 ≠ 3 by omega, show ¬ (p + 9 ≤ p + 7 ∧ p + 7 ≤ 2 * p - 1) by omega,
        show p + 7 ≠ 8 by omega, show ¬ (2 * p + p / 2 ≤ p + 7 ∧ p + 7 ≤ 3 * p - 1) by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 6 ≠ 1 by omega, show p + 6 ≠ p by omega, show p + 6 ≠ 2 by omega,
        show p + 6 ≠ 3 by omega, show ¬ (p + 9 ≤ p + 6 ∧ p + 6 ≤ 2 * p - 1) by omega,
        show p + 6 ≠ 8 by omega, show ¬ (2 * p + p / 2 ≤ p + 6 ∧ p + 6 ≤ 3 * p - 1) by omega,
        show p + 6 ≠ p + 7 by omega, ↓reduceIte]; omega
    · simp only [ey, show p + 5 ≠ 1 by omega, show p + 5 ≠ p by omega, show p + 5 ≠ 2 by omega,
        show p + 5 ≠ 3 by omega, show ¬ (p + 9 ≤ p + 5 ∧ p + 5 ≤ 2 * p - 1) by omega,
        show p + 5 ≠ 8 by omega, show ¬ (2 * p + p / 2 ≤ p + 5 ∧ p + 5 ≤ 3 * p - 1) by omega,
        show p + 5 ≠ p + 7 by omega, show p + 5 ≠ p + 6 by omega, ↓reduceIte]; omega
    · simp only [ey, show (4 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ p by omega, show (4 : Nat) ≠ 2 by omega,
        show (4 : Nat) ≠ 3 by omega, show ¬ (p + 9 ≤ (4 : Nat) ∧ (4 : Nat) ≤ 2 * p - 1) by omega,
        show (4 : Nat) ≠ 8 by omega, show ¬ (2 * p + p / 2 ≤ (4 : Nat) ∧ (4 : Nat) ≤ 3 * p - 1) by omega,
        show (4 : Nat) ≠ p + 7 by omega, show (4 : Nat) ≠ p + 6 by omega, show (4 : Nat) ≠ p + 5 by omega, ↓reduceIte]; omega
  exact h1 _ rfl

private theorem hpC1Val_inj (p a b : Nat) (hp : p ≥ 13)
    (ha : a < 2 * p - p / 2) (hb : b < 2 * p - p / 2) (hv : hpC1Val p a = hpC1Val p b) : a = b := by
  rw [← hpC1Inv_left p a hp ha, ← hpC1Inv_left p b hp hb, hv]

private theorem hpC0_c1_ne (p a b : Nat) (hp : p ≥ 13) : hpC0Val p a ≠ hpC1Val p b := by
  have ha : a % (p + p / 2) < p + p / 2 := Nat.mod_lt a (by omega)
  have hb : b % (2 * p - p / 2) < 2 * p - p / 2 := Nat.mod_lt b (by omega)
  have h0 : hpC0Val p a = 0 ∨ (5 ≤ hpC0Val p a ∧ hpC0Val p a ≤ 7) ∨ (9 ≤ hpC0Val p a ∧ hpC0Val p a ≤ p - 1) ∨
      (p + 1 ≤ hpC0Val p a ∧ hpC0Val p a ≤ p + 4) ∨ hpC0Val p a = p + 8 ∨
      (2 * p ≤ hpC0Val p a ∧ hpC0Val p a ≤ 2 * p + p / 2 - 1) := by
    unfold hpC0Val; dsimp only; repeat (split <;> try omega)
  have h1 : (1 ≤ hpC1Val p b ∧ hpC1Val p b ≤ 4) ∨ hpC1Val p b = 8 ∨ hpC1Val p b = p ∨
      (p + 5 ≤ hpC1Val p b ∧ hpC1Val p b ≤ p + 7) ∨ (p + 9 ≤ hpC1Val p b ∧ hpC1Val p b ≤ 2 * p - 1) ∨
      (2 * p + p / 2 ≤ hpC1Val p b ∧ hpC1Val p b ≤ 3 * p - 1) := by
    unfold hpC1Val; dsimp only; repeat (split <;> try omega)
  omega

/-- Half-`p` `IsolatedState p` on `k = 3 * p` vertices (`q0 = p + p/2`, `q1 = 2p - p/2`) for ALL `p ≥ 13`. -/
def sixPairHalfPState (p : Nat) (hp : p ≥ 13) : IsolatedState p (by omega) :=
  have ha := hp_agree p hp
  {
    k := 3 * p
    s1 := hpS1 p hp
    s2 := hpS2 p hp
    t := hpT p hp
    t_invol := hpT_invol p hp
    s1_v0 := fun _ => rfl
    s1_mul_s2_f := fun x => (hpS1 p hp).right_inv (hpT p hp x)
    vt_skew := fun x => by
      change sixPairV p true (hpTNat p x.val) = -sixPairV p true x.val
      by_cases hnew : x.val = 8 ∨ x.val = 2 * p + p / 2 - 1 ∨ x.val = p + 8 ∨ x.val = 3 * p - 1 ∨ x.val = 9 ∨ x.val = p + 9
      · have ⟨ht8, ht2ph, htp8, ht3m1, ht9, htp9⟩ := hpTNat_new_edges p hp
        rcases hnew with e | e | e | e | e | e
        · rw [e, ht8, sp_v_zero true _ (by omega) (by omega) (by omega) (by omega), sp_v_zero true _ (by omega) (by omega) (by omega) (by omega)]; rfl
        · rw [e, ht2ph, sp_v_zero true _ (by omega) (by omega) (by omega) (by omega), sp_v_zero true _ (by omega) (by omega) (by omega) (by omega)]; rfl
        · rw [e, htp8, sp_v_zero true _ (by omega) (by omega) (by omega) (by omega), sp_v_zero true _ (by omega) (by omega) (by omega) (by omega)]; rfl
        · rw [e, ht3m1, sp_v_zero true _ (by omega) (by omega) (by omega) (by omega), sp_v_zero true _ (by omega) (by omega) (by omega) (by omega)]; rfl
        · rw [e, ht9, sp_v_zero true _ (by omega) (by omega) (by omega) (by omega), sp_v_zero true _ (by omega) (by omega) (by omega) (by omega)]; rfl
        · rw [e, htp9, sp_v_zero true _ (by omega) (by omega) (by omega) (by omega), sp_v_zero true _ (by omega) (by omega) (by omega) (by omega)]; rfl
      · have ht : hpTNat p x.val = sixPairTNat p x.val :=
          hpTNat_eq_sixPair p x.val (fun e => hnew (Or.inl e)) (fun e => hnew (Or.inr (Or.inl e)))
            (fun e => hnew (Or.inr (Or.inr (Or.inl e)))) (fun e => hnew (Or.inr (Or.inr (Or.inr (Or.inl e)))))
            (fun e => hnew (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))) (fun e => hnew (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
        rw [ht]; have hsk := sixPairV_skew p (by omega) true x.val; omega
    s1_ord := hpS1_hasOrder p hp
    q0 := p + p / 2
    q1 := 2 * p - p / 2
    hq0 := by omega
    hq1 := by omega
    c0 := hpC0 p hp
    c1 := hpC1 p hp
    c0_step := hpC0_step p hp
    c1_step := hpC1_step p hp
    c0_per := fun n => Fin.ext (by unfold hpC0 hpC0Val; simp [Nat.add_mod_right])
    c1_per := fun n => Fin.ext (by unfold hpC1 hpC1Val; simp [Nat.add_mod_right])
    c0_inj := fun a b ha' hb' heq => hpC0Val_inj p a b hp ha' hb' (congrArg Fin.val heq)
    c1_inj := fun a b ha' hb' heq => hpC1Val_inj p a b hp ha' hb' (congrArg Fin.val heq)
    c0_c1_disj := fun a b heq => hpC0_c1_ne p a b hp (congrArg Fin.val heq)
    cover := fun x => by
      have hx := x.isLt
      by_cases h0 : x.val = 0
      · left; exact ⟨1, by omega, Fin.ext (by unfold hpC0 hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
      · by_cases h1 : x.val = 1
        · right; exact ⟨0, by omega, Fin.ext (by unfold hpC1 hpC1Val; dsimp only; simp; omega)⟩
        · by_cases h2 : x.val = 2
          · right; exact ⟨2, by omega, Fin.ext (by unfold hpC1 hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
          · by_cases h3 : x.val = 3
            · right; exact ⟨3, by omega, Fin.ext (by unfold hpC1 hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
            · by_cases h4 : x.val = 4
              · right; refine ⟨2 * p - p / 2 - 1, by omega, Fin.ext ?_⟩
                change hpC1Val p (2 * p - p / 2 - 1) = x.val
                unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                simp only [show 2 * p - p / 2 - 1 ≠ 0 by omega, show 2 * p - p / 2 - 1 ≠ 1 by omega, show 2 * p - p / 2 - 1 ≠ 2 by omega,
                  show 2 * p - p / 2 - 1 ≠ 3 by omega, show ¬ (2 * p - p / 2 - 1 ≤ p - 6) by omega, show 2 * p - p / 2 - 1 ≠ p - 5 by omega,
                  show ¬ (2 * p - p / 2 - 1 ≤ 2 * p - p / 2 - 5) by omega, show 2 * p - p / 2 - 1 ≠ 2 * p - p / 2 - 4 by omega,
                  show 2 * p - p / 2 - 1 ≠ 2 * p - p / 2 - 3 by omega, show 2 * p - p / 2 - 1 ≠ 2 * p - p / 2 - 2 by omega, ↓reduceIte]; omega
              · by_cases h5 : x.val = 5
                · left; refine ⟨p + p / 2 - 2, by omega, Fin.ext ?_⟩
                  change hpC0Val p (p + p / 2 - 2) = x.val
                  unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                  simp only [show p + p / 2 - 2 ≠ 0 by omega, show p + p / 2 - 2 ≠ 1 by omega, show p + p / 2 - 2 ≠ 2 by omega,
                    show p + p / 2 - 2 ≠ 3 by omega, show ¬ (p + p / 2 - 2 ≤ p - 6) by omega, show p + p / 2 - 2 ≠ p - 5 by omega,
                    show ¬ (p + p / 2 - 2 ≤ p + p / 2 - 5) by omega, show p + p / 2 - 2 ≠ p + p / 2 - 4 by omega,
                    show p + p / 2 - 2 ≠ p + p / 2 - 3 by omega, ↓reduceIte]; omega
                · by_cases h6 : x.val = 6
                  · left; refine ⟨p + p / 2 - 3, by omega, Fin.ext ?_⟩
                    change hpC0Val p (p + p / 2 - 3) = x.val
                    unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                    simp only [show p + p / 2 - 3 ≠ 0 by omega, show p + p / 2 - 3 ≠ 1 by omega, show p + p / 2 - 3 ≠ 2 by omega,
                      show p + p / 2 - 3 ≠ 3 by omega, show ¬ (p + p / 2 - 3 ≤ p - 6) by omega, show p + p / 2 - 3 ≠ p - 5 by omega,
                      show ¬ (p + p / 2 - 3 ≤ p + p / 2 - 5) by omega, show p + p / 2 - 3 ≠ p + p / 2 - 4 by omega, ↓reduceIte]; omega
                  · by_cases h7 : x.val = 7
                    · left; refine ⟨p + p / 2 - 4, by omega, Fin.ext ?_⟩
                      change hpC0Val p (p + p / 2 - 4) = x.val
                      unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                      simp only [show p + p / 2 - 4 ≠ 0 by omega, show p + p / 2 - 4 ≠ 1 by omega, show p + p / 2 - 4 ≠ 2 by omega,
                        show p + p / 2 - 4 ≠ 3 by omega, show ¬ (p + p / 2 - 4 ≤ p - 6) by omega, show p + p / 2 - 4 ≠ p - 5 by omega,
                        show ¬ (p + p / 2 - 4 ≤ p + p / 2 - 5) by omega, ↓reduceIte]; omega
                    · by_cases h8 : x.val = 8
                      · right; refine ⟨p - 5, by omega, Fin.ext ?_⟩
                        change hpC1Val p (p - 5) = x.val
                        unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                        simp only [show p - 5 ≠ 0 by omega, show p - 5 ≠ 1 by omega, show p - 5 ≠ 2 by omega,
                          show p - 5 ≠ 3 by omega, show ¬ (p - 5 ≤ p - 6) by omega, ↓reduceIte]; omega
                      · by_cases hlo : x.val < p
                        · left; refine ⟨p + 3 - x.val, by omega, Fin.ext ?_⟩
                          change hpC0Val p (p + 3 - x.val) = x.val
                          unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                          simp only [show p + 3 - x.val ≠ 0 by omega, show p + 3 - x.val ≠ 1 by omega,
                            show p + 3 - x.val ≠ 2 by omega, show p + 3 - x.val ≠ 3 by omega,
                            show p + 3 - x.val ≤ p - 6 by omega, ↓reduceIte]; omega
                        · by_cases hp0 : x.val = p
                          · right; exact ⟨1, by omega, Fin.ext (by unfold hpC1 hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
                          · by_cases hp1 : x.val = p + 1
                            · left; exact ⟨0, by omega, Fin.ext (by unfold hpC0 hpC0Val; dsimp only; simp; omega)⟩
                            · by_cases hp2 : x.val = p + 2
                              · left; exact ⟨2, by omega, Fin.ext (by unfold hpC0 hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
                              · by_cases hp3 : x.val = p + 3
                                · left; exact ⟨3, by omega, Fin.ext (by unfold hpC0 hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)⟩
                                · by_cases hp4 : x.val = p + 4
                                  · left; refine ⟨p + p / 2 - 1, by omega, Fin.ext ?_⟩
                                    change hpC0Val p (p + p / 2 - 1) = x.val
                                    unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                    simp only [show p + p / 2 - 1 ≠ 0 by omega, show p + p / 2 - 1 ≠ 1 by omega, show p + p / 2 - 1 ≠ 2 by omega,
                                      show p + p / 2 - 1 ≠ 3 by omega, show ¬ (p + p / 2 - 1 ≤ p - 6) by omega, show p + p / 2 - 1 ≠ p - 5 by omega,
                                      show ¬ (p + p / 2 - 1 ≤ p + p / 2 - 5) by omega, show p + p / 2 - 1 ≠ p + p / 2 - 4 by omega,
                                      show p + p / 2 - 1 ≠ p + p / 2 - 3 by omega, show p + p / 2 - 1 ≠ p + p / 2 - 2 by omega, ↓reduceIte]; omega
                                  · by_cases hp5 : x.val = p + 5
                                    · right; refine ⟨2 * p - p / 2 - 2, by omega, Fin.ext ?_⟩
                                      change hpC1Val p (2 * p - p / 2 - 2) = x.val
                                      unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                      simp only [show 2 * p - p / 2 - 2 ≠ 0 by omega, show 2 * p - p / 2 - 2 ≠ 1 by omega, show 2 * p - p / 2 - 2 ≠ 2 by omega,
                                        show 2 * p - p / 2 - 2 ≠ 3 by omega, show ¬ (2 * p - p / 2 - 2 ≤ p - 6) by omega, show 2 * p - p / 2 - 2 ≠ p - 5 by omega,
                                        show ¬ (2 * p - p / 2 - 2 ≤ 2 * p - p / 2 - 5) by omega, show 2 * p - p / 2 - 2 ≠ 2 * p - p / 2 - 4 by omega,
                                        show 2 * p - p / 2 - 2 ≠ 2 * p - p / 2 - 3 by omega, ↓reduceIte]; omega
                                    · by_cases hp6 : x.val = p + 6
                                      · right; refine ⟨2 * p - p / 2 - 3, by omega, Fin.ext ?_⟩
                                        change hpC1Val p (2 * p - p / 2 - 3) = x.val
                                        unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                        simp only [show 2 * p - p / 2 - 3 ≠ 0 by omega, show 2 * p - p / 2 - 3 ≠ 1 by omega, show 2 * p - p / 2 - 3 ≠ 2 by omega,
                                          show 2 * p - p / 2 - 3 ≠ 3 by omega, show ¬ (2 * p - p / 2 - 3 ≤ p - 6) by omega, show 2 * p - p / 2 - 3 ≠ p - 5 by omega,
                                          show ¬ (2 * p - p / 2 - 3 ≤ 2 * p - p / 2 - 5) by omega, show 2 * p - p / 2 - 3 ≠ 2 * p - p / 2 - 4 by omega, ↓reduceIte]; omega
                                      · by_cases hp7 : x.val = p + 7
                                        · right; refine ⟨2 * p - p / 2 - 4, by omega, Fin.ext ?_⟩
                                          change hpC1Val p (2 * p - p / 2 - 4) = x.val
                                          unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                          simp only [show 2 * p - p / 2 - 4 ≠ 0 by omega, show 2 * p - p / 2 - 4 ≠ 1 by omega, show 2 * p - p / 2 - 4 ≠ 2 by omega,
                                            show 2 * p - p / 2 - 4 ≠ 3 by omega, show ¬ (2 * p - p / 2 - 4 ≤ p - 6) by omega, show 2 * p - p / 2 - 4 ≠ p - 5 by omega,
                                            show ¬ (2 * p - p / 2 - 4 ≤ 2 * p - p / 2 - 5) by omega, ↓reduceIte]; omega
                                        · by_cases hp8 : x.val = p + 8
                                          · left; refine ⟨p - 5, by omega, Fin.ext ?_⟩
                                            change hpC0Val p (p - 5) = x.val
                                            unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                            simp only [show p - 5 ≠ 0 by omega, show p - 5 ≠ 1 by omega, show p - 5 ≠ 2 by omega,
                                              show p - 5 ≠ 3 by omega, show ¬ (p - 5 ≤ p - 6) by omega, ↓reduceIte]; omega
                                          · by_cases hmid : x.val < 2 * p
                                            · right; refine ⟨2 * p + 3 - x.val, by omega, Fin.ext ?_⟩
                                              change hpC1Val p (2 * p + 3 - x.val) = x.val
                                              unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                              simp only [show 2 * p + 3 - x.val ≠ 0 by omega, show 2 * p + 3 - x.val ≠ 1 by omega,
                                                show 2 * p + 3 - x.val ≠ 2 by omega, show 2 * p + 3 - x.val ≠ 3 by omega,
                                                show 2 * p + 3 - x.val ≤ p - 6 by omega, ↓reduceIte]; omega
                                            · by_cases hhi1 : x.val < 2 * p + p / 2
                                              · left; refine ⟨x.val - p - 4, by omega, Fin.ext ?_⟩
                                                change hpC0Val p (x.val - p - 4) = x.val
                                                unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                                simp only [show x.val - p - 4 ≠ 0 by omega, show x.val - p - 4 ≠ 1 by omega,
                                                  show x.val - p - 4 ≠ 2 by omega, show x.val - p - 4 ≠ 3 by omega,
                                                  show ¬ (x.val - p - 4 ≤ p - 6) by omega, show x.val - p - 4 ≠ p - 5 by omega,
                                                  show x.val - p - 4 ≤ p + p / 2 - 5 by omega, ↓reduceIte]; omega
                                              · right; refine ⟨x.val - p - p / 2 - 4, by omega, Fin.ext ?_⟩
                                                change hpC1Val p (x.val - p - p / 2 - 4) = x.val
                                                unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
                                                simp only [show x.val - p - p / 2 - 4 ≠ 0 by omega, show x.val - p - p / 2 - 4 ≠ 1 by omega,
                                                  show x.val - p - p / 2 - 4 ≠ 2 by omega, show x.val - p - p / 2 - 4 ≠ 3 by omega,
                                                  show ¬ (x.val - p - p / 2 - 4 ≤ p - 6) by omega, show x.val - p - p / 2 - 4 ≠ p - 5 by omega,
                                                  show x.val - p - p / 2 - 4 ≤ 2 * p - p / 2 - 5 by omega, ↓reduceIte]; omega
    j1 := 0
    j2 := p + p / 2 - 2
    hj1 := by omega
    hj2 := by omega
    c0_vj1 := by
      change sixPairV p true (hpC0Val p 0) = 1
      unfold hpC0Val; dsimp only; simp only [Nat.zero_mod, ↓reduceIte]; exact sp_v_p1 true
    c0_vj2 := by
      change sixPairV p true (hpC0Val p (p + p / 2 - 2)) = -1
      have h5 : hpC0Val p (p + p / 2 - 2) = 5 := by
        unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simp only [show p + p / 2 - 2 ≠ 0 by omega, show p + p / 2 - 2 ≠ 1 by omega, show p + p / 2 - 2 ≠ 2 by omega,
          show p + p / 2 - 2 ≠ 3 by omega, show ¬ (p + p / 2 - 2 ≤ p - 6) by omega, show p + p / 2 - 2 ≠ p - 5 by omega,
          show ¬ (p + p / 2 - 2 ≤ p + p / 2 - 5) by omega, show p + p / 2 - 2 ≠ p + p / 2 - 4 by omega,
          show p + p / 2 - 2 ≠ p + p / 2 - 3 by omega, ↓reduceIte]
      rw [h5, sp_v_5 (by omega) true]; rfl
    c0_vother := fun n hn hne1 hne2 => by
      change sixPairV p true (hpC0Val p n) = 0
      have hval : hpC0Val p n ≠ 1 ∧ hpC0Val p n ≠ 5 ∧ hpC0Val p n ≠ p + 1 ∧ hpC0Val p n ≠ p + 5 := by
        unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt hn]
        repeat (split <;> try exact ⟨by omega, by omega, by omega, by omega⟩)
      exact sp_v_zero true _ hval.1 hval.2.1 hval.2.2.1 hval.2.2.2
    c1_vsum := by
      have hv : ∀ n, n < 2 * p - p / 2 → (hpS2 p hp).v (hpC1 p hp n) = if n = 0 then -1 else if n = 2 * p - p / 2 - 2 then 1 else 0 := by
        intro n hn
        change sixPairV p true (hpC1Val p n) = _
        by_cases h0 : n = 0
        · subst h0; simp only [↓reduceIte]; unfold hpC1Val; dsimp only; simp only [Nat.zero_mod, ↓reduceIte]; exact sp_v_1 (by omega) true
        · by_cases h2 : n = 2 * p - p / 2 - 2
          · subst h2; simp only [show 2 * p - p / 2 - 2 ≠ 0 by omega, ↓reduceIte]
            have hp5 : hpC1Val p (2 * p - p / 2 - 2) = p + 5 := by
              unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
              simp only [show 2 * p - p / 2 - 2 ≠ 0 by omega, show 2 * p - p / 2 - 2 ≠ 1 by omega, show 2 * p - p / 2 - 2 ≠ 2 by omega,
                show 2 * p - p / 2 - 2 ≠ 3 by omega, show ¬ (2 * p - p / 2 - 2 ≤ p - 6) by omega, show 2 * p - p / 2 - 2 ≠ p - 5 by omega,
                show ¬ (2 * p - p / 2 - 2 ≤ 2 * p - p / 2 - 5) by omega, show 2 * p - p / 2 - 2 ≠ 2 * p - p / 2 - 4 by omega,
                show 2 * p - p / 2 - 2 ≠ 2 * p - p / 2 - 3 by omega, ↓reduceIte]
            rw [hp5, sp_v_p5 (by omega) true]; rfl
          · simp only [h0, h2, ↓reduceIte]
            have hne : hpC1Val p n ≠ 1 ∧ hpC1Val p n ≠ 5 ∧ hpC1Val p n ≠ p + 1 ∧ hpC1Val p n ≠ p + 5 := by
              unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt hn]
              repeat (split <;> try exact ⟨by omega, by omega, by omega, by omega⟩)
            exact sp_v_zero true _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
      have haux : ∀ m, m ≤ 2 * p - p / 2 → cycleWindowSum (hpS2 p hp).v (hpC1 p hp) 0 m =
          (if 0 < m then -1 else 0) + (if 2 * p - p / 2 - 2 < m then 1 else 0) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [cycleWindowSum, Nat.zero_add]
          rw [ih (by omega), hv m (by omega)]
          by_cases h0 : m = 0
          · subst h0; simp [show ¬ (2 * p - p / 2 - 2 < 0) by omega, show ¬ (2 * p - p / 2 - 2 < 1) by omega]
          · by_cases h2 : m = 2 * p - p / 2 - 2
            · subst h2; simp [h0, show 0 < 2 * p - p / 2 - 2 by omega, show 0 < 2 * p - p / 2 - 2 + 1 by omega,
                show ¬ (2 * p - p / 2 - 2 < 2 * p - p / 2 - 2) by omega]
            · have h1 : (0 < m) ↔ (0 < m + 1) := by omega
              have h3 : (2 * p - p / 2 - 2 < m) ↔ (2 * p - p / 2 - 2 < m + 1) := by omega
              simp only [h0, h2, h1, h3, ↓reduceIte]; omega
      have h := haux (2 * p - p / 2) (Nat.le_refl _)
      simp only [show 0 < 2 * p - p / 2 by omega, show 2 * p - p / 2 - 2 < 2 * p - p / 2 by omega, ↓reduceIte] at h; exact h
    w := fw10Steps
    S_set := fun x => sixPairS p x.val
    m_S := 8
    hm_S := by omega
    S_inv := (sixPairCore_W8_eval ha).1
    S_fin := (sixPairCore_W8_eval ha).2.1
    bad_b := fun x => sixPairBad p x.val
    bad_ib := fun x => sixPairBad p x.val
    supp_in_bad := fun u hu => by
      have hne : u.val = 1 ∨ u.val = 5 ∨ u.val = p + 1 ∨ u.val = p + 5 :=
        Classical.byContradiction fun h => hu (sp_v_zero true u.val (fun e => h (Or.inl e))
          (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr (Or.inl e)))) (fun e => h (Or.inr (Or.inr (Or.inr e)))))
      have F := sp_s2f ha
      rcases hne with e | e | e | e
      · have hf : ((hpS2 p hp).f u).val = p := by rw [show u = ⟨1, by omega⟩ from Fin.ext e]; exact F.f1
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
      · have hf : ((hpS2 p hp).f u).val = p + 4 := by rw [show u = ⟨5, by omega⟩ from Fin.ext e]; exact F.f5
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
      · have hf : ((hpS2 p hp).f u).val = 0 := by rw [show u = ⟨p + 1, by omega⟩ from Fin.ext e]; exact F.fp1
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
      · have hf : ((hpS2 p hp).f u).val = 4 := by rw [show u = ⟨p + 5, by omega⟩ from Fin.ext e]; exact F.fp5
        exact ⟨by unfold sixPairBad; omega, by unfold sixPairBad; omega⟩
    reaches_in_S := (sixPairCore_bcone ha).1
    S_stays := (sixPairCore_W8_eval ha).2.2
    bcone := (sixPairCore_bcone ha).2
    iWr := ⟨4, by omega⟩
    LWr := 1
    dWr := -2
    hdWr := by omega
    hWr_f := by rw [gpow_one]; exact (sixPairCore_Wr4 ha).1
    hWr_v := by rw [gpow_one]; exact (sixPairCore_Wr4 ha).2.1
    Wr_stays := fun r hr => by
      have hr0 : r = 0 := by omega
      subst hr0; exact (sixPairCore_Wr4 ha).2.2
  }

/-- Range 3 (`2 * p - p / 2 ≤ q ≤ 2 * p - 1`) for ALL `p ≥ 13`! -/
theorem exists_sixPair_range3 (p q : Nat) (hp : p ≥ 13) (hq : q ≥ 3)
    (hlo : 2 * p - p / 2 ≤ q) (hhi : q ≤ 2 * p - 1) :
    Nonempty (InfiniteChiralPolyhedron (.fin p (by omega)) (.fin q hq)) := by
  let S := sixPairHalfPState p hp
  let h := p / 2
  have hsafe0_old : ∀ j, j < p - 12 → (6 + j) < S.q0 ∧ S.IsSafe (S.c0 (6 + j)) := by
    intro j hj
    have hv : hpC0Val p (6 + j) = p - 3 - j := by
      unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show 6 + j ≠ 0 by omega, show 6 + j ≠ 1 by omega, show 6 + j ≠ 2 by omega,
        show 6 + j ≠ 3 by omega, show 6 + j ≤ p - 6 by omega, ↓reduceIte]; omega
    have hv1 : hpC0Val p (6 + j + 1) = p - 4 - j := by
      unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show 6 + j + 1 ≠ 0 by omega, show 6 + j + 1 ≠ 1 by omega, show 6 + j + 1 ≠ 2 by omega,
        show 6 + j + 1 ≠ 3 by omega, show 6 + j + 1 ≤ p - 6 by omega, ↓reduceIte]; omega
    refine ⟨by change 6 + j < p + h; omega, ?_, ?_, ?_⟩
    · apply Fin.ext; change hpTNat p (hpC0Val p (6 + j)) = hpC0Val p (6 + j)
      rw [hv]; exact hpTNat_fixed p (p - 3 - j) hp (by omega)
    · change ¬ sixPairBad p (hpC0Val p (6 + j)); rw [hv]; unfold sixPairBad; omega
    · change ¬ sixPairBad p (S.s2.f (S.c0 (6 + j))).val; rw [S.c0_step]
      change ¬ sixPairBad p (hpC0Val p (6 + j + 1)); rw [hv1]; unfold sixPairBad; omega
  have hsafe0_new : ∀ j, j < h - 1 → (p - 4 + j) < S.q0 ∧ S.IsSafe (S.c0 (p - 4 + j)) := by
    intro j hj
    have hv : hpC0Val p (p - 4 + j) = 2 * p + j := by
      unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show p - 4 + j ≠ 0 by omega, show p - 4 + j ≠ 1 by omega, show p - 4 + j ≠ 2 by omega,
        show p - 4 + j ≠ 3 by omega, show ¬ (p - 4 + j ≤ p - 6) by omega, show p - 4 + j ≠ p - 5 by omega,
        show p - 4 + j ≤ p + p / 2 - 5 by omega, ↓reduceIte]; omega
    have hv1 : hpC0Val p (p - 4 + j + 1) = 2 * p + j + 1 := by
      unfold hpC0Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show p - 4 + j + 1 ≠ 0 by omega, show p - 4 + j + 1 ≠ 1 by omega, show p - 4 + j + 1 ≠ 2 by omega,
        show p - 4 + j + 1 ≠ 3 by omega, show ¬ (p - 4 + j + 1 ≤ p - 6) by omega, show p - 4 + j + 1 ≠ p - 5 by omega,
        show p - 4 + j + 1 ≤ p + p / 2 - 5 by omega, ↓reduceIte]; omega
    refine ⟨by change p - 4 + j < p + h; omega, ?_, ?_, ?_⟩
    · apply Fin.ext; change hpTNat p (hpC0Val p (p - 4 + j)) = hpC0Val p (p - 4 + j)
      rw [hv]; exact hpTNat_fixed p (2 * p + j) hp (by omega)
    · change ¬ sixPairBad p (hpC0Val p (p - 4 + j)); rw [hv]; unfold sixPairBad; omega
    · change ¬ sixPairBad p (S.s2.f (S.c0 (p - 4 + j))).val; rw [S.c0_step]
      change ¬ sixPairBad p (hpC0Val p (p - 4 + j + 1)); rw [hv1]; unfold sixPairBad; omega
  have hsafe1_old : ∀ j, j < p - 12 → (6 + j) < S.q1 ∧ S.IsSafe (S.c1 (6 + j)) := by
    intro j hj
    have hv : hpC1Val p (6 + j) = 2 * p - 3 - j := by
      unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show 6 + j ≠ 0 by omega, show 6 + j ≠ 1 by omega, show 6 + j ≠ 2 by omega,
        show 6 + j ≠ 3 by omega, show 6 + j ≤ p - 6 by omega, ↓reduceIte]; omega
    have hv1 : hpC1Val p (6 + j + 1) = 2 * p - 4 - j := by
      unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show 6 + j + 1 ≠ 0 by omega, show 6 + j + 1 ≠ 1 by omega, show 6 + j + 1 ≠ 2 by omega,
        show 6 + j + 1 ≠ 3 by omega, show 6 + j + 1 ≤ p - 6 by omega, ↓reduceIte]; omega
    refine ⟨by change 6 + j < 2 * p - h; omega, ?_, ?_, ?_⟩
    · apply Fin.ext; change hpTNat p (hpC1Val p (6 + j)) = hpC1Val p (6 + j)
      rw [hv]; exact hpTNat_fixed p (2 * p - 3 - j) hp (by omega)
    · change ¬ sixPairBad p (hpC1Val p (6 + j)); rw [hv]; unfold sixPairBad; omega
    · change ¬ sixPairBad p (S.s2.f (S.c1 (6 + j))).val; rw [S.c1_step]
      change ¬ sixPairBad p (hpC1Val p (6 + j + 1)); rw [hv1]; unfold sixPairBad; omega
  have hsafe1_new : ∀ j, j < p - h - 1 → (p - 4 + j) < S.q1 ∧ S.IsSafe (S.c1 (p - 4 + j)) := by
    intro j hj
    have hv : hpC1Val p (p - 4 + j) = 2 * p + h + j := by
      unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show p - 4 + j ≠ 0 by omega, show p - 4 + j ≠ 1 by omega, show p - 4 + j ≠ 2 by omega,
        show p - 4 + j ≠ 3 by omega, show ¬ (p - 4 + j ≤ p - 6) by omega, show p - 4 + j ≠ p - 5 by omega,
        show p - 4 + j ≤ 2 * p - p / 2 - 5 by omega, ↓reduceIte]; omega
    have hv1 : hpC1Val p (p - 4 + j + 1) = 2 * p + h + j + 1 := by
      unfold hpC1Val; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show p - 4 + j + 1 ≠ 0 by omega, show p - 4 + j + 1 ≠ 1 by omega, show p - 4 + j + 1 ≠ 2 by omega,
        show p - 4 + j + 1 ≠ 3 by omega, show ¬ (p - 4 + j + 1 ≤ p - 6) by omega, show p - 4 + j + 1 ≠ p - 5 by omega,
        show p - 4 + j + 1 ≤ 2 * p - p / 2 - 5 by omega, ↓reduceIte]; omega
    refine ⟨by change p - 4 + j < 2 * p - h; omega, ?_, ?_, ?_⟩
    · apply Fin.ext; change hpTNat p (hpC1Val p (p - 4 + j)) = hpC1Val p (p - 4 + j)
      rw [hv]; exact hpTNat_fixed p (2 * p + h + j) hp (by omega)
    · change ¬ sixPairBad p (hpC1Val p (p - 4 + j)); rw [hv]; unfold sixPairBad; omega
    · change ¬ sixPairBad p (S.s2.f (S.c1 (p - 4 + j))).val; rw [S.c1_step]
      change ¬ sixPairBad p (hpC1Val p (p - 4 + j + 1)); rw [hv1]; unfold sixPairBad; omega
  let L0 := (List.range (p - 12)).map (fun j => 6 + j) ++ (List.range (h - 1)).map (fun j => p - 4 + j)
  let L1 := (List.range (p - 12)).map (fun j => 6 + j) ++ (List.range (p - h - 1)).map (fun j => p - 4 + j)
  have hnd_app : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ a ∈ A, ∀ b ∈ B, a ≠ b) → (A ++ B).Nodup := by
    intro A B hA hB hdisj
    induction A with
    | nil => exact hB
    | cons x xs ih =>
      rw [List.cons_append, List.nodup_cons]
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hA
      refine ⟨fun hmem => ?_, ih hxs (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b hb)⟩
      rcases List.mem_append.mp hmem with hm | hm
      · exact hx hm
      · exact hdisj x (List.mem_cons_self ..) x hm rfl
  have hnd0 : L0.Nodup := hnd_app _ _
    (list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega)
    (list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega)
    (fun a ha b hb => by
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hi; have := List.mem_range.mp hj; omega)
  have hnd1 : L1.Nodup := hnd_app _ _
    (list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega)
    (list_nodup_map_inj_on List.nodup_range fun a _ b _ heq => by omega)
    (fun a ha b hb => by
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hi; have := List.mem_range.mp hj; omega)
  have h0 : ∀ u ∈ L0, u < S.q0 ∧ S.IsSafe (S.c0 u) := by
    intro u hu
    rcases List.mem_append.mp hu with hm | hm
    · rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩; exact hsafe0_old j (List.mem_range.mp hj)
    · rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩; exact hsafe0_new j (List.mem_range.mp hj)
  have h1 : ∀ v ∈ L1, v < S.q1 ∧ S.IsSafe (S.c1 v) := by
    intro v hv
    rcases List.mem_append.mp hv with hm | hm
    · rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩; exact hsafe1_old j (List.mem_range.mp hj)
    · rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩; exact hsafe1_new j (List.mem_range.mp hj)
  have hlen0 : L0.length = (p - 12) + (h - 1) := by simp [L0]
  have hlen1 : L1.length = (p - 12) + (p - h - 1) := by simp [L1]
  exact S.exists_in_range L0 L1 h0 hnd0 h1 hnd1 q hq
    (by change p + h ≤ q; omega) (by change q ≤ (p + h) + L0.length; omega)
    (by change 2 * p - h ≤ q; omega) (by change q ≤ (2 * p - h) + L1.length; omega)

/-- Complete symbolic coverage for ALL `p ≥ 18` and ALL `q ≥ p` (ZERO gaps)! -/
theorem exists_finite_ge_18 (p q : Nat) (hp : p ≥ 18) (hq : q ≥ p) :
    Nonempty (InfiniteChiralPolyhedron (.fin p (by omega)) (.fin q (by omega))) := by
  by_cases h1 : q ≤ 2 * p - 10
  · exact exists_sixPair_range1_and_2 p q (by omega) (by omega) (Or.inl ⟨hq, h1⟩)
  · by_cases h2 : q ≥ 2 * p
    · exact exists_sixPair_range1_and_2 p q (by omega) (by omega) (Or.inr h2)
    · exact exists_sixPair_range3 p q (by omega) (by omega) (by omega) (by omega)

/-- Symbolic coverage for `12 ≤ p ≤ 17` whenever `q ≤ 2p - 10` OR `q ≥ 2p - p/2` (leaving only 12 small gaps)! -/
theorem exists_finite_12_to_17_outside_small (p q : Nat) (hp : p ≥ 12) (hq : q ≥ p)
    (h : q ≤ 2 * p - 10 ∨ (p ≥ 13 ∧ 2 * p - p / 2 ≤ q) ∨ q ≥ 2 * p) :
    Nonempty (InfiniteChiralPolyhedron (.fin p (by omega)) (.fin q (by omega))) := by
  rcases h with h1 | ⟨hp13, h3⟩ | h2
  · exact exists_sixPair_range1_and_2 p q hp (by omega) (Or.inl ⟨hq, h1⟩)
  · by_cases hge : q ≥ 2 * p
    · exact exists_sixPair_range1_and_2 p q hp (by omega) (Or.inr hge)
    · exact exists_sixPair_range3 p q hp13 (by omega) h3 (by omega)
  · exact exists_sixPair_range1_and_2 p q hp (by omega) (Or.inr h2)

end SymbolicSixPair

/-! ## Section 5: Computably Verified Finite Witnesses -/

section FiniteWitnesses

private def s1_ii : RawZP := ⟨[1, 2, 3, 0, 5, 6, 7, 4, 8], [3, 0, 1, 2, 7, 4, 5, 6, 8], [0, 1, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_ii : RawZP := ⟨[0, 3, 8, 4, 5, 2, 7, 6, 1], [0, 8, 5, 1, 3, 4, 7, 6, 2], [0, 0, 0, 0, 0, 0, 0, 0, -1]⟩
theorem exists_infty_infty : Nonempty (InfiniteChiralPolyhedron .infty .infty) :=
  checkInfInfLift_sound [.b, .b, .ia, .ib, .a, .ib, .a] s1_ii s2_ii
    (k := 9) (i1 := 0) (L1 := 4) (i2 := 1) (L2 := 6) (ifix := 0) (m := 9) (i0 := 0) (by decide)

private def s1_pinf_3 : RawZP := ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 9], [2, 0, 1, 5, 3, 4, 8, 6, 7, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_pinf_3 : RawZP := ⟨[6, 0, 8, 5, 7, 9, 1, 2, 3, 4], [1, 6, 7, 8, 9, 3, 0, 4, 2, 5], [0, 0, 1, 0, 0, 0, -1, 0, 0, 0]⟩
theorem exists_p_infty_3 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) .infty) :=
  checkPInfLift_sound (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] s1_pinf_3 s2_pinf_3
    (k := 10) (p := 3) (x1 := 0) (i2 := 0) (L2 := 3) (m := 6) (i0 := 0) (by decide)

private def s1_pinf_4 : RawZP := ⟨[1, 2, 3, 0, 5, 6, 7, 4, 8], [3, 0, 1, 2, 7, 4, 5, 6, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_pinf_4 : RawZP := ⟨[7, 5, 8, 2, 3, 4, 0, 6, 1], [6, 8, 3, 4, 5, 1, 7, 0, 2], [1, 0, 0, 0, -1, 0, 0, 0, 0]⟩
theorem exists_p_infty_4 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) .infty) :=
  checkPInfLift_sound (by omega) [.b, .b, .ia, .ib, .a, .ib, .a] s1_pinf_4 s2_pinf_4
    (k := 9) (p := 4) (x1 := 0) (i2 := 0) (L2 := 3) (m := 7) (i0 := 0) (by decide)

private def s1_pinf_5 : RawZP := ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_pinf_5 : RawZP := ⟨[9, 6, 10, 2, 3, 4, 5, 0, 7, 8, 1], [7, 10, 3, 4, 5, 6, 1, 8, 9, 0, 2], [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
set_option maxRecDepth 4096 in
theorem exists_p_infty_5 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) .infty) :=
  checkPInfLift_sound (by omega) [.b, .b, .ia, .ib, .a, .ib, .a] s1_pinf_5 s2_pinf_5
    (k := 11) (p := 5) (x1 := 0) (i2 := 0) (L2 := 4) (m := 12) (i0 := 0) (by decide)

private def s1_pinf_6 : RawZP := ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 12], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_pinf_6 : RawZP := ⟨[11, 7, 12, 2, 3, 4, 5, 6, 0, 8, 9, 10, 1], [8, 12, 3, 4, 5, 6, 7, 1, 9, 10, 11, 0, 2], [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]⟩
set_option maxRecDepth 4096 in
theorem exists_p_infty_6 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) .infty) :=
  checkPInfLift_sound (by omega) [.b, .b, .ia, .ib, .a, .ib, .a] s1_pinf_6 s2_pinf_6
    (k := 13) (p := 6) (x1 := 0) (i2 := 0) (L2 := 5) (m := 35) (i0 := 0) (by decide)

private def s1_pinf_7 : RawZP := ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 14], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_pinf_7 : RawZP := ⟨[13, 8, 14, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 1], [9, 14, 3, 4, 5, 6, 7, 8, 1, 10, 11, 12, 13, 0, 2], [1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
set_option maxRecDepth 4096 in
theorem exists_p_infty_7 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) .infty) :=
  checkPInfLift_sound (by omega) [.b, .b, .ia, .ib, .a, .ib, .a] s1_pinf_7 s2_pinf_7
    (k := 15) (p := 7) (x1 := 0) (i2 := 0) (L2 := 6) (m := 24) (i0 := 1) (by decide)

private def s1_3_7 : RawZP := ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 27, 28, 105, 107, 108, 106, 101, 104, 102, 103, 110, 109, 112, 111, 51, 49, 50, 52, 44, 43, 42, 41, 47, 46, 48, 45, 34, 35, 33, 36, 32, 31, 30, 29, 38, 39, 37, 40, 96, 94, 93, 95, 92, 89, 91, 90, 98, 100, 99, 97, 73, 74, 75, 76, 66, 65, 68, 67, 71, 69, 70, 72, 87, 88, 85, 86, 84, 81, 83, 82, 80, 77, 79, 78, 55, 54, 56, 53, 60, 57, 59, 58, 61, 63, 64, 62], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 27, 28, 60, 59, 58, 57, 55, 53, 54, 56, 63, 61, 62, 64, 48, 47, 46, 45, 52, 50, 49, 51, 42, 43, 41, 44, 104, 102, 101, 103, 106, 108, 107, 105, 109, 112, 110, 111, 82, 81, 84, 83, 86, 87, 85, 88, 77, 78, 79, 80, 98, 100, 99, 97, 94, 96, 95, 93, 91, 92, 89, 90, 70, 72, 71, 69, 67, 66, 68, 65, 76, 73, 75, 74, 33, 35, 36, 34, 29, 32, 30, 31, 38, 37, 40, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_3_7 : RawZP := ⟨[9, 23, 15, 6, 27, 11, 21, 5, 18, 4, 2, 24, 17, 13, 12, 14, 1, 25, 26, 7, 28, 0, 8, 22, 20, 10, 16, 3, 19, 46, 47, 48, 45, 42, 41, 44, 43, 50, 51, 52, 49, 58, 59, 60, 57, 62, 63, 64, 61, 55, 56, 53, 54, 67, 68, 65, 66, 70, 71, 72, 69, 74, 75, 76, 73, 82, 83, 84, 81, 86, 87, 88, 85, 78, 77, 80, 79, 94, 95, 96, 93, 98, 99, 100, 97, 92, 91, 90, 89, 106, 107, 108, 105, 104, 103, 102, 101, 110, 111, 112, 109, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [21, 16, 10, 27, 9, 7, 3, 19, 22, 0, 25, 5, 14, 13, 15, 2, 26, 12, 8, 28, 24, 6, 23, 1, 11, 17, 18, 4, 20, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 34, 33, 36, 35, 32, 29, 30, 31, 40, 37, 38, 39, 51, 52, 49, 50, 44, 41, 42, 43, 48, 45, 46, 47, 55, 56, 53, 54, 60, 57, 58, 59, 64, 61, 62, 63, 74, 73, 76, 75, 68, 65, 66, 67, 72, 69, 70, 71, 88, 87, 86, 85, 80, 77, 78, 79, 84, 81, 82, 83, 96, 95, 94, 93, 92, 89, 90, 91, 100, 97, 98, 99], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
set_option maxRecDepth 4096 in
theorem exists_3_7 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 7 (by omega))) :=
  checkFiniteLift_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] s1_3_7 s2_3_7
    (k := 113) (p := 3) (q := 7) (x1 := 0) (x2 := 0) (c0 := 29) (j2 := 2) (iU := 29) (LU := 3) (m := 87) (i0 := 0) (by decide)

private def s1_core_3 : RawZP := ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 53, 51, 52], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_3 : RawZP := ⟨[24, 21, 9, 8, 10, 16, 5, 20, 22, 15, 1, 3, 19, 12, 13, 18, 11, 4, 6, 17, 14, 39, 0, 7, 25, 27, 2, 28, 30, 26, 31, 33, 29, 34, 36, 32, 37, 38, 35, 40, 42, 23, 43, 45, 41, 46, 48, 44, 49, 51, 47, 52, 53, 50], [22, 10, 26, 11, 17, 6, 18, 23, 3, 2, 4, 16, 13, 14, 20, 9, 5, 19, 15, 12, 7, 1, 8, 41, 0, 24, 29, 25, 27, 32, 28, 30, 35, 31, 33, 38, 34, 36, 37, 21, 39, 44, 40, 42, 47, 43, 45, 50, 46, 48, 53, 49, 51, 52], [0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_3 (q : Nat) (hq : q ≥ 27) : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] s1_core_3 s2_core_3 [26, 22, 10, 6, 11, 17, 3, 18, 23, 16, 2, 4, 20, 13, 14, 19, 9, 5, 7, 15, 12, 41, 1, 8, 24, 29, 0, 27, 32, 25, 30, 35, 28, 33, 38, 31, 36, 37, 34, 39, 44, 21, 42, 47, 40, 45, 50, 43, 48, 53, 46, 51, 52, 49]
    [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, false, false, false, false, true, true, true, true, false, true, true, false, true, true, false, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, false, false, false, false, true, true, true, true, false, true, true, false, true, true, false, false, false, false, false] [11, 12] [10, 11]
    (k := 54) (p := 3) (q0 := 27) (x1 := 0) (c0_start := 8) (c1_start := 1) (j1 := 0) (j2 := 23) (m_S := 12) (iWr := 1) (LWr := 1) (by decide) q hq (by omega)

private def s1_core_4 : RawZP := ⟨[11, 4, 7, 2, 9, 0, 5, 10, 1, 8, 3, 6, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 27, 24, 25, 26, 31, 28, 29, 30, 35, 32, 33, 34], [5, 8, 3, 10, 1, 6, 11, 2, 9, 4, 7, 0, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20, 25, 26, 27, 24, 29, 30, 31, 28, 33, 34, 35, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_4 : RawZP := ⟨[1, 2, 12, 4, 5, 0, 7, 8, 24, 10, 11, 6, 13, 16, 15, 3, 17, 20, 19, 14, 21, 22, 23, 18, 25, 28, 27, 9, 29, 32, 31, 26, 33, 34, 35, 30], [5, 0, 1, 15, 3, 4, 11, 6, 7, 27, 9, 10, 2, 12, 19, 14, 13, 16, 23, 18, 17, 20, 21, 22, 8, 24, 31, 26, 25, 28, 35, 30, 29, 32, 33, 34], [0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_4 (q : Nat) (hq : q ≥ 18) : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] s1_core_4 s2_core_4 [4, 7, 15, 9, 0, 11, 10, 1, 27, 3, 6, 5, 12, 19, 14, 2, 16, 23, 18, 13, 20, 21, 22, 17, 24, 31, 26, 8, 28, 35, 30, 25, 32, 33, 34, 29]
    [true, true, false, true, true, true, true, true, false, true, true, true, true, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false] [8, 10, 11] [5, 7, 8]
    (k := 36) (p := 4) (q0 := 18) (x1 := 0) (c0_start := 3) (c1_start := 6) (j1 := 0) (j2 := 2) (m_S := 4) (iWr := 0) (LWr := 2) (by decide) q hq (by omega)

private def s1_core_5 : RawZP := ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28, 34, 30, 31, 32, 33, 39, 35, 36, 37, 38], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25, 31, 32, 33, 34, 30, 36, 37, 38, 39, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_5 : RawZP := ⟨[13, 0, 1, 2, 5, 19, 3, 16, 30, 18, 14, 10, 11, 15, 4, 9, 12, 6, 20, 8, 21, 25, 23, 24, 17, 26, 27, 28, 29, 22, 31, 35, 33, 34, 7, 36, 37, 38, 39, 32], [1, 2, 3, 6, 14, 4, 17, 34, 19, 15, 11, 12, 16, 0, 10, 13, 7, 24, 9, 5, 18, 20, 29, 22, 23, 21, 25, 26, 27, 28, 8, 30, 39, 32, 33, 31, 35, 36, 37, 38], [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_5 (q : Nat) (hq : q ≥ 20) : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] s1_core_5 s2_core_5 [14, 1, 2, 3, 6, 15, 4, 17, 34, 19, 10, 11, 12, 16, 0, 5, 13, 7, 24, 9, 20, 29, 22, 23, 18, 25, 26, 27, 28, 21, 30, 39, 32, 33, 8, 35, 36, 37, 38, 31]
    [true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false] [true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false] [true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false] [7, 8, 9, 10] [6, 7, 8, 9]
    (k := 40) (p := 5) (q0 := 20) (x1 := 0) (c0_start := 0) (c1_start := 4) (j1 := 0) (j2 := 3) (m_S := 4) (iWr := 3) (LWr := 2) (by decide) q hq (by omega)

private def s1_core_6 : RawZP := ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 35, 30, 31, 32, 33, 34], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24, 31, 32, 33, 34, 35, 30], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_6 : RawZP := ⟨[12, 3, 9, 24, 0, 6, 11, 4, 10, 8, 1, 7, 13, 18, 15, 16, 17, 5, 19, 20, 21, 22, 23, 14, 25, 30, 27, 28, 29, 2, 31, 32, 33, 34, 35, 26], [4, 10, 29, 1, 7, 17, 5, 11, 9, 2, 8, 6, 0, 12, 23, 14, 15, 16, 13, 18, 19, 20, 21, 22, 3, 24, 35, 26, 27, 28, 25, 30, 31, 32, 33, 34], [0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_6 (q : Nat) (hq : q ≥ 18) : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] s1_core_6 s2_core_6 [17, 4, 10, 29, 1, 7, 6, 5, 11, 9, 2, 8, 12, 23, 14, 15, 16, 0, 18, 19, 20, 21, 22, 13, 24, 35, 26, 27, 28, 3, 30, 31, 32, 33, 34, 25]
    [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false, false, true] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, false, false, true] [4, 5, 6, 7, 10] [3, 4, 5, 6, 9]
    (k := 36) (p := 6) (q0 := 18) (x1 := 0) (c0_start := 1) (c1_start := 0) (j1 := 0) (j2 := 16) (m_S := 12) (iWr := 1) (LWr := 1) (by decide) q hq (by omega)

private def s1_core_7 : RawZP := ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30, 31, 32, 33, 41, 35, 36, 37, 38, 39, 40], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32, 33, 34, 28, 36, 37, 38, 39, 40, 41, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_7 : RawZP := ⟨[8, 4, 1, 12, 28, 0, 5, 13, 11, 6, 9, 14, 7, 2, 15, 21, 17, 18, 19, 20, 10, 22, 23, 24, 25, 26, 27, 16, 29, 35, 31, 32, 33, 34, 3, 36, 37, 38, 39, 40, 41, 30], [5, 2, 13, 34, 1, 6, 9, 12, 0, 10, 20, 8, 3, 7, 11, 14, 27, 16, 17, 18, 19, 15, 21, 22, 23, 24, 25, 26, 4, 28, 41, 30, 31, 32, 33, 29, 35, 36, 37, 38, 39, 40], [0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_7 (q : Nat) (hq : q ≥ 21) : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] s1_core_7 s2_core_7 [9, 5, 2, 13, 34, 1, 6, 7, 12, 0, 10, 20, 8, 3, 14, 27, 16, 17, 18, 19, 11, 21, 22, 23, 24, 25, 26, 15, 28, 41, 30, 31, 32, 33, 4, 35, 36, 37, 38, 39, 40, 29]
    [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false, true] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false, true] [6, 7, 8, 9, 10, 13] [4, 5, 6, 7, 8, 11]
    (k := 42) (p := 7) (q0 := 21) (x1 := 0) (c0_start := 5) (c1_start := 1) (j1 := 0) (j2 := 2) (m_S := 6) (iWr := 8) (LWr := 1) (by decide) q hq (by omega)

private def s1_core_8 : RawZP := ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 39, 32, 33, 34, 35, 36, 37, 38, 47, 40, 41, 42, 43, 44, 45, 46], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 33, 34, 35, 36, 37, 38, 39, 32, 41, 42, 43, 44, 45, 46, 47, 40], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_8 : RawZP := ⟨[10, 8, 3, 15, 1, 12, 16, 6, 2, 0, 11, 7, 9, 4, 32, 14, 17, 18, 19, 24, 21, 22, 23, 5, 25, 26, 27, 28, 29, 30, 31, 20, 33, 34, 35, 40, 37, 38, 39, 13, 41, 42, 43, 44, 45, 46, 47, 36], [9, 4, 8, 2, 13, 23, 7, 11, 1, 12, 0, 10, 5, 39, 15, 3, 6, 16, 17, 18, 31, 20, 21, 22, 19, 24, 25, 26, 27, 28, 29, 30, 14, 32, 33, 34, 47, 36, 37, 38, 35, 40, 41, 42, 43, 44, 45, 46], [0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_8 (q : Nat) (hq : q ≥ 24) : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] s1_core_8 s2_core_8 [11, 9, 4, 8, 2, 13, 23, 7, 3, 1, 12, 0, 10, 5, 39, 15, 16, 17, 18, 31, 20, 21, 22, 6, 24, 25, 26, 27, 28, 29, 30, 19, 32, 33, 34, 47, 36, 37, 38, 14, 40, 41, 42, 43, 44, 45, 46, 35]
    [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false] [8, 10, 11, 12, 13, 14, 15] [8, 10, 11, 12, 13, 14, 15]
    (k := 48) (p := 8) (q0 := 24) (x1 := 0) (c0_start := 9) (c1_start := 1) (j1 := 0) (j2 := 22) (m_S := 12) (iWr := 4) (LWr := 1) (by decide) q hq (by omega)

private def s1_core_9 : RawZP := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 44, 36, 37, 38, 39, 40, 41, 42, 43, 53, 45, 46, 47, 48, 49, 50, 51, 52], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 37, 38, 39, 40, 41, 42, 43, 44, 36, 46, 47, 48, 49, 50, 51, 52, 53, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_9 : RawZP := ⟨[11, 9, 3, 17, 1, 13, 18, 6, 7, 2, 0, 12, 8, 10, 4, 36, 15, 16, 19, 20, 21, 22, 27, 24, 25, 26, 5, 28, 29, 30, 31, 32, 33, 34, 35, 23, 37, 38, 39, 40, 45, 42, 43, 44, 14, 46, 47, 48, 49, 50, 51, 52, 53, 41], [10, 4, 9, 2, 14, 26, 7, 8, 12, 1, 13, 0, 11, 5, 44, 16, 17, 3, 6, 18, 19, 20, 21, 35, 23, 24, 25, 22, 27, 28, 29, 30, 31, 32, 33, 34, 15, 36, 37, 38, 39, 53, 41, 42, 43, 40, 45, 46, 47, 48, 49, 50, 51, 52], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_9 (q : Nat) (hq : q ≥ 27) : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] s1_core_9 s2_core_9 [12, 10, 4, 9, 2, 14, 26, 7, 8, 3, 1, 13, 0, 11, 5, 44, 16, 17, 18, 19, 20, 21, 35, 23, 24, 25, 6, 27, 28, 29, 30, 31, 32, 33, 34, 22, 36, 37, 38, 39, 53, 41, 42, 43, 15, 45, 46, 47, 48, 49, 50, 51, 52, 40]
    [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false] [9, 10, 12, 13, 14, 15, 16, 17] [9, 10, 12, 13, 14, 15, 16, 17]
    (k := 54) (p := 9) (q0 := 27) (x1 := 0) (c0_start := 10) (c1_start := 1) (j1 := 0) (j2 := 25) (m_S := 4) (iWr := 4) (LWr := 1) (by decide) q hq (by omega)

private def s1_core_10 : RawZP := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48, 59, 50, 51, 52, 53, 54, 55, 56, 57, 58], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 51, 52, 53, 54, 55, 56, 57, 58, 59, 50], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_10 : RawZP := ⟨[12, 10, 3, 19, 1, 14, 20, 6, 7, 8, 2, 0, 13, 9, 11, 4, 40, 16, 17, 18, 21, 22, 23, 24, 30, 26, 27, 28, 29, 5, 31, 32, 33, 34, 35, 36, 37, 38, 39, 25, 41, 42, 43, 44, 50, 46, 47, 48, 49, 15, 51, 52, 53, 54, 55, 56, 57, 58, 59, 45], [11, 4, 10, 2, 15, 29, 7, 8, 9, 13, 1, 14, 0, 12, 5, 49, 17, 18, 19, 3, 6, 20, 21, 22, 23, 39, 25, 26, 27, 28, 24, 30, 31, 32, 33, 34, 35, 36, 37, 38, 16, 40, 41, 42, 43, 59, 45, 46, 47, 48, 44, 50, 51, 52, 53, 54, 55, 56, 57, 58], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_10 (q : Nat) (hq : q ≥ 30) : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] s1_core_10 s2_core_10 [13, 11, 4, 10, 2, 15, 29, 7, 8, 9, 3, 1, 14, 0, 12, 5, 49, 17, 18, 19, 20, 21, 22, 23, 39, 25, 26, 27, 28, 6, 30, 31, 32, 33, 34, 35, 36, 37, 38, 24, 40, 41, 42, 43, 59, 45, 46, 47, 48, 16, 50, 51, 52, 53, 54, 55, 56, 57, 58, 44]
    [true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false] [10, 11, 13, 14, 15, 16, 17, 18, 19] [10, 11, 13, 14, 15, 16, 17, 18, 19]
    (k := 60) (p := 10) (q0 := 30) (x1 := 0) (c0_start := 11) (c1_start := 1) (j1 := 0) (j2 := 28) (m_S := 4) (iWr := 4) (LWr := 1) (by decide) q hq (by omega)

private def s1_core_11 : RawZP := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 54, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 65, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 44, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 55], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def s2_core_11 : RawZP := ⟨[13, 11, 3, 21, 1, 15, 22, 6, 7, 8, 9, 2, 0, 14, 10, 12, 4, 44, 17, 18, 19, 20, 23, 24, 25, 26, 27, 33, 29, 30, 31, 32, 5, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 28, 45, 46, 47, 48, 49, 55, 51, 52, 53, 54, 16, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 50], [12, 4, 11, 2, 16, 32, 7, 8, 9, 10, 14, 1, 15, 0, 13, 5, 54, 18, 19, 20, 21, 3, 6, 22, 23, 24, 25, 26, 43, 28, 29, 30, 31, 27, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 17, 44, 45, 46, 47, 48, 65, 50, 51, 52, 53, 49, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
theorem exists_core_11 (q : Nat) (hq : q ≥ 33) : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin q (by omega))) :=
  checkIsolatedCore_sound (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] s1_core_11 s2_core_11 [14, 12, 4, 11, 2, 16, 32, 7, 8, 9, 10, 3, 1, 15, 0, 13, 5, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 43, 28, 29, 30, 31, 6, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 27, 44, 45, 46, 47, 48, 65, 50, 51, 52, 53, 17, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 49]
    [true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false] [true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false] [6, 11, 12, 13, 15, 16, 17, 18, 19, 20] [6, 11, 12, 13, 15, 16, 17, 18, 19, 20]
    (k := 66) (p := 11) (q0 := 33) (x1 := 0) (c0_start := 12) (c1_start := 1) (j1 := 0) (j2 := 31) (m_S := 4) (iWr := 4) (LWr := 1) (by decide) q hq (by omega)

private theorem exists_small_3_8 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 8 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[22, 3, 21, 18, 0, 7, 10, 14, 4, 20, 15, 8, 6, 16, 19, 23, 9, 12, 11, 5, 13, 17, 1, 2], [4, 22, 23, 1, 8, 19, 12, 5, 11, 16, 6, 18, 17, 20, 7, 10, 13, 21, 3, 14, 9, 2, 0, 15], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1]⟩
    (k := 24) (p := 3) (q := 8) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 1) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_3_9 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 9 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 11, 19, 5, 12, 23, 15, 10, 7, 0, 22, 6, 24, 3, 20, 2, 8, 26, 13, 25, 1, 4, 21, 9, 16, 14, 18], [9, 20, 15, 13, 21, 3, 11, 8, 16, 23, 7, 1, 4, 18, 25, 6, 24, 0, 26, 2, 14, 22, 10, 5, 12, 19, 17], [1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 27) (p := 3) (q := 9) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 8) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_3_10 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[12, 0, 27, 18, 29, 4, 20, 10, 7, 24, 22, 6, 26, 2, 15, 28, 13, 21, 8, 5, 19, 25, 16, 9, 14, 11, 23, 3, 1, 17], [1, 28, 13, 27, 5, 19, 11, 8, 18, 23, 7, 25, 0, 16, 24, 14, 22, 29, 3, 20, 6, 17, 10, 26, 9, 21, 12, 2, 15, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1]⟩
    (k := 30) (p := 3) (q := 10) (x1 := 0) (x2 := 0) (c0 := 9) (j2 := 3) (iWr := 6) (LWr := 6) (by decide)
private theorem exists_small_3_11 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 21], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 10, 3, 20, 1, 13, 8, 2, 12, 15, 18, 0, 19, 7, 4, 17, 11, 21, 5, 9, 14, 16], [11, 4, 7, 2, 14, 18, 0, 13, 6, 19, 1, 16, 8, 5, 20, 9, 21, 15, 10, 12, 3, 17], [1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 22) (p := 3) (q := 11) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 10) (iWr := 0) (LWr := 9) (by decide)
private theorem exists_small_3_12 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[23, 4, 7, 5, 6, 0, 9, 3, 1, 15, 8, 19, 17, 12, 13, 14, 11, 20, 16, 21, 10, 2, 18, 22], [5, 8, 21, 7, 1, 3, 4, 2, 10, 6, 20, 16, 13, 14, 15, 9, 18, 12, 22, 11, 17, 19, 23, 0], [0, -1, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 3) (q := 12) (x1 := 0) (x2 := 0) (c0 := 5) (j2 := 9) (iWr := 8) (LWr := 1) (by decide)
private theorem exists_small_3_13 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 24, 25], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[12, 23, 21, 24, 10, 22, 19, 25, 16, 13, 20, 3, 15, 2, 11, 17, 14, 7, 9, 18, 8, 0, 1, 4, 5, 6], [21, 22, 13, 11, 23, 24, 25, 17, 20, 18, 4, 14, 0, 9, 16, 12, 8, 15, 19, 6, 10, 2, 5, 1, 3, 7], [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]⟩
    (k := 26) (p := 3) (q := 13) (x1 := 0) (x2 := 0) (c0 := 21) (j2 := 12) (iWr := 4) (LWr := 6) (by decide)
private theorem exists_small_3_14 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 27], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[19, 15, 27, 8, 22, 18, 5, 13, 10, 24, 14, 7, 9, 16, 6, 25, 0, 12, 21, 4, 2, 26, 20, 3, 23, 11, 17, 1], [16, 27, 20, 23, 19, 6, 14, 11, 3, 12, 8, 25, 17, 7, 10, 1, 13, 26, 5, 0, 22, 18, 4, 24, 9, 15, 21, 2], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0]⟩
    (k := 28) (p := 3) (q := 14) (x1 := 0) (x2 := 0) (c0 := 4) (j2 := 13) (iWr := 0) (LWr := 13) (by decide)
private theorem exists_small_3_15 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[26, 16, 23, 24, 13, 8, 4, 27, 22, 14, 9, 10, 11, 17, 3, 12, 15, 0, 20, 18, 25, 1, 29, 7, 2, 5, 19, 21, 6, 28], [17, 21, 24, 14, 6, 25, 28, 23, 5, 10, 11, 12, 15, 4, 9, 16, 1, 13, 19, 26, 18, 27, 8, 2, 3, 20, 0, 7, 29, 22], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 3) (q := 15) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 14) (iWr := 5) (LWr := 1) (by decide)
private theorem exists_small_3_16 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 30, 31], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 30, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 26, 17, 27, 14, 9, 2, 24, 10, 23, 4, 7, 3, 18, 16, 1, 19, 13, 28, 12, 15, 11, 31, 29, 0, 6, 30, 22, 5, 20, 25, 21], [24, 15, 6, 12, 10, 28, 25, 11, 0, 5, 8, 21, 19, 17, 4, 20, 14, 2, 13, 16, 29, 31, 27, 9, 7, 30, 1, 3, 18, 23, 26, 22], [1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 32) (p := 3) (q := 16) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 15) (iWr := 0) (LWr := 10) (by decide)
private theorem exists_small_3_17 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 33], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[3, 25, 16, 20, 2, 28, 30, 22, 33, 13, 19, 23, 27, 17, 11, 12, 26, 1, 5, 31, 9, 10, 32, 6, 15, 24, 0, 29, 14, 4, 21, 8, 18, 7], [26, 17, 4, 0, 29, 18, 23, 33, 31, 20, 21, 14, 15, 9, 28, 24, 2, 13, 32, 10, 3, 30, 7, 11, 25, 1, 16, 12, 5, 27, 6, 19, 22, 8], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩
    (k := 34) (p := 3) (q := 17) (x1 := 0) (x2 := 0) (c0 := 3) (j2 := 11) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_3_18 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[24, 21, 9, 8, 10, 16, 5, 20, 22, 15, 1, 3, 19, 12, 13, 18, 11, 4, 6, 17, 14, 30, 0, 7, 25, 27, 2, 28, 29, 26, 31, 33, 23, 34, 35, 32], [22, 10, 26, 11, 17, 6, 18, 23, 3, 2, 4, 16, 13, 14, 20, 9, 5, 19, 15, 12, 7, 1, 8, 32, 0, 24, 29, 25, 27, 28, 21, 30, 35, 31, 33, 34], [0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 3) (q := 18) (x1 := 0) (x2 := 0) (c0 := 8) (j2 := 14) (iWr := 1) (LWr := 1) (by decide)
private theorem exists_small_3_19 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 36, 37], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 19, 7, 9, 13, 23, 21, 20, 1, 16, 5, 26, 2, 24, 3, 32, 29, 11, 6, 25, 0, 4, 8, 27, 10, 12, 18, 15, 22, 35, 17, 36, 37, 28, 33, 34, 30, 31], [20, 8, 12, 14, 21, 10, 18, 2, 22, 3, 24, 17, 25, 4, 0, 27, 9, 30, 26, 1, 7, 6, 28, 5, 13, 19, 11, 23, 33, 16, 36, 37, 15, 34, 35, 29, 31, 32], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 3) (q := 19) (x1 := 0) (x2 := 0) (c0 := 3) (j2 := 18) (iWr := 9) (LWr := 2) (by decide)
private theorem exists_small_3_20 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 39], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[3, 13, 19, 5, 2, 17, 22, 32, 16, 28, 36, 26, 29, 18, 0, 4, 30, 7, 23, 12, 1, 20, 33, 8, 10, 35, 25, 14, 34, 11, 6, 15, 39, 24, 21, 27, 38, 9, 37, 31], [14, 20, 4, 0, 15, 3, 30, 17, 23, 37, 24, 29, 19, 1, 27, 31, 8, 5, 13, 2, 21, 34, 6, 18, 33, 26, 11, 35, 9, 12, 16, 39, 7, 22, 28, 25, 10, 38, 36, 32], [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 3) (q := 20) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 11) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_3_21 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[7, 33, 26, 24, 8, 40, 3, 23, 2, 41, 31, 18, 21, 12, 25, 37, 35, 27, 36, 10, 28, 6, 14, 38, 1, 5, 13, 29, 16, 19, 34, 39, 9, 15, 0, 32, 22, 20, 17, 11, 30, 4], [34, 24, 8, 6, 41, 25, 21, 0, 4, 32, 19, 39, 13, 26, 22, 33, 28, 38, 11, 29, 37, 12, 36, 7, 3, 14, 2, 17, 20, 27, 40, 10, 35, 1, 30, 16, 18, 15, 23, 31, 5, 9], [1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 3) (q := 21) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 20) (iWr := 0) (LWr := 31) (by decide)
private theorem exists_small_3_22 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 42, 43], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 42, 43], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[38, 21, 20, 31, 3, 13, 8, 14, 7, 36, 9, 15, 6, 43, 4, 34, 10, 42, 1, 18, 37, 35, 0, 27, 29, 24, 30, 26, 22, 41, 32, 25, 5, 23, 39, 17, 2, 11, 19, 28, 33, 40, 16, 12], [22, 18, 36, 4, 14, 32, 12, 8, 6, 10, 16, 37, 43, 5, 7, 11, 42, 35, 19, 38, 2, 1, 28, 33, 25, 31, 27, 23, 39, 24, 26, 3, 30, 40, 15, 21, 9, 20, 0, 34, 41, 29, 17, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 44) (p := 3) (q := 22) (x1 := 0) (x2 := 0) (c0 := 21) (j2 := 15) (iWr := 0) (LWr := 1) (by decide)
private theorem exists_small_3_23 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 45], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[37, 33, 27, 36, 34, 14, 38, 31, 13, 16, 43, 10, 4, 41, 7, 30, 21, 11, 20, 23, 25, 18, 15, 29, 39, 40, 19, 22, 1, 32, 28, 17, 6, 44, 0, 3, 8, 5, 2, 12, 26, 24, 35, 45, 9, 42], [34, 28, 38, 35, 12, 37, 32, 14, 36, 44, 11, 17, 39, 8, 5, 22, 9, 31, 21, 26, 18, 16, 27, 19, 41, 20, 40, 2, 30, 23, 15, 7, 29, 1, 4, 42, 3, 0, 6, 24, 25, 13, 45, 10, 33, 43], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 3) (q := 23) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 22) (iWr := 5) (LWr := 9) (by decide)
private theorem exists_small_3_24 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 24 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[27, 18, 39, 10, 3, 4, 45, 31, 36, 11, 32, 5, 17, 25, 34, 14, 46, 30, 20, 0, 47, 42, 41, 22, 33, 37, 12, 40, 2, 28, 9, 16, 6, 44, 26, 13, 38, 7, 24, 21, 1, 29, 35, 23, 43, 19, 8, 15], [19, 40, 28, 4, 5, 11, 32, 37, 46, 30, 3, 9, 26, 35, 15, 47, 31, 12, 1, 45, 18, 39, 23, 43, 38, 13, 34, 0, 29, 41, 17, 7, 10, 24, 14, 42, 8, 25, 36, 2, 27, 22, 21, 44, 33, 6, 16, 20], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 48) (p := 3) (q := 24) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 2) (iWr := 0) (LWr := 9) (by decide)
set_option maxRecDepth 4096 in
private theorem exists_small_3_25 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 25 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 48, 49], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 48, 49], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[2, 31, 10, 7, 8, 32, 3, 24, 5, 48, 9, 1, 39, 37, 15, 22, 13, 44, 29, 18, 36, 49, 30, 17, 34, 6, 27, 20, 25, 28, 4, 21, 0, 35, 33, 26, 38, 19, 12, 47, 14, 40, 16, 42, 46, 41, 45, 43, 11, 23], [32, 11, 0, 6, 30, 8, 25, 3, 4, 10, 2, 48, 38, 16, 40, 14, 42, 23, 19, 37, 27, 31, 15, 49, 7, 28, 35, 26, 29, 18, 22, 1, 5, 34, 24, 33, 20, 13, 36, 12, 41, 45, 43, 47, 17, 46, 44, 39, 9, 21], [0, 0, 0, -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 50) (p := 3) (q := 25) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 1) (iWr := 1) (LWr := 20) (by decide)
private theorem exists_small_3_26 : Nonempty (InfiniteChiralPolyhedron (.fin 3 (by omega)) (.fin 26 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 51], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25, 29, 27, 28, 32, 30, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[34, 8, 27, 16, 33, 6, 0, 4, 48, 15, 24, 22, 38, 35, 25, 43, 11, 5, 47, 18, 50, 44, 42, 10, 46, 9, 13, 45, 1, 30, 32, 28, 40, 12, 3, 2, 14, 39, 51, 41, 36, 31, 23, 21, 17, 20, 29, 26, 19, 7, 49, 37], [6, 28, 35, 34, 7, 17, 5, 49, 1, 25, 23, 16, 33, 26, 36, 9, 3, 44, 19, 48, 45, 43, 11, 42, 10, 14, 47, 2, 31, 46, 29, 41, 30, 4, 0, 13, 40, 51, 12, 37, 32, 39, 22, 15, 21, 27, 24, 18, 8, 50, 20, 38], [1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 52) (p := 3) (q := 26) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 25) (iWr := 1) (LWr := 2) (by decide)
private theorem exists_small_4_5 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 5 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[11, 16, 6, 7, 2, 9, 14, 1, 3, 19, 4, 13, 17, 12, 10, 5, 8, 0, 15, 18], [17, 7, 4, 8, 10, 15, 2, 3, 16, 5, 14, 0, 13, 11, 6, 18, 1, 12, 19, 9], [1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]⟩
    (k := 20) (p := 4) (q := 5) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 4) (iWr := 0) (LWr := 8) (by decide)
private theorem exists_small_4_6 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 6 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[5, 6, 1, 9, 7, 11, 3, 0, 4, 10, 2, 8], [7, 2, 10, 6, 8, 0, 1, 4, 11, 3, 9, 5], [1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0]⟩
    (k := 12) (p := 4) (q := 6) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 5) (iWr := 0) (LWr := 6) (by decide)
private theorem exists_small_4_7 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 7 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 12, 13], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 12, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 9, 7, 11, 1, 12, 10, 13, 2, 3, 0, 5, 4, 6], [10, 4, 8, 9, 12, 11, 13, 2, 0, 1, 6, 3, 5, 7], [1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0]⟩
    (k := 14) (p := 4) (q := 7) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 6) (iWr := 0) (LWr := 7) (by decide)
private theorem exists_small_4_8 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 8 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[5, 15, 9, 7, 2, 11, 3, 12, 4, 14, 1, 13, 0, 6, 10, 8], [12, 10, 4, 6, 8, 0, 13, 3, 15, 2, 14, 5, 7, 11, 9, 1], [0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩
    (k := 16) (p := 4) (q := 8) (x1 := 0) (x2 := 0) (c0 := 4) (j2 := 5) (iWr := 0) (LWr := 8) (by decide)
private theorem exists_small_4_9 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 9 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 16, 17], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[10, 5, 16, 6, 13, 17, 0, 2, 15, 8, 9, 3, 11, 14, 7, 12, 1, 4], [6, 16, 7, 11, 17, 1, 3, 14, 9, 10, 0, 12, 15, 4, 13, 8, 2, 5], [0, -1, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 18) (p := 4) (q := 9) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 8) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_4_10 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[3, 14, 5, 9, 18, 4, 1, 10, 11, 8, 2, 6, 19, 12, 16, 0, 15, 13, 17, 7], [15, 6, 10, 0, 5, 2, 11, 19, 9, 3, 7, 8, 13, 17, 1, 16, 14, 18, 4, 12], [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 20) (p := 4) (q := 10) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 6) (iWr := 0) (LWr := 17) (by decide)
private theorem exists_small_4_11 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 20, 21], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 20, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[10, 15, 18, 14, 7, 4, 13, 6, 20, 16, 21, 3, 0, 17, 5, 2, 19, 8, 12, 1, 11, 9], [12, 19, 15, 11, 5, 14, 7, 4, 17, 21, 0, 20, 18, 6, 3, 1, 9, 13, 2, 16, 8, 10], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]⟩
    (k := 22) (p := 4) (q := 11) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 7) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_4_12 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[3, 4, 14, 17, 8, 0, 21, 18, 16, 7, 15, 10, 9, 23, 13, 1, 22, 11, 2, 6, 12, 20, 5, 19], [5, 15, 18, 0, 1, 22, 19, 9, 4, 12, 11, 17, 20, 14, 2, 10, 8, 3, 7, 23, 21, 6, 16, 13], [0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 4) (q := 12) (x1 := 0) (x2 := 0) (c0 := 15) (j2 := 8) (iWr := 1) (LWr := 1) (by decide)
private theorem exists_small_4_13 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20, 24, 25], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[16, 9, 19, 20, 11, 8, 24, 15, 7, 4, 0, 18, 6, 21, 13, 17, 1, 3, 14, 10, 23, 2, 12, 25, 5, 22], [10, 16, 21, 17, 9, 24, 12, 8, 5, 1, 19, 4, 22, 14, 18, 7, 0, 15, 11, 2, 3, 13, 25, 20, 6, 23], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0]⟩
    (k := 26) (p := 4) (q := 13) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 9) (iWr := 0) (LWr := 7) (by decide)
private theorem exists_small_4_14 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20, 25, 26, 27, 24], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 27, 24, 25, 26], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[9, 7, 1, 27, 0, 21, 17, 10, 23, 18, 3, 6, 15, 12, 24, 19, 14, 16, 5, 8, 11, 25, 4, 22, 2, 13, 20, 26], [4, 2, 24, 10, 22, 18, 11, 1, 19, 0, 7, 20, 13, 25, 16, 12, 17, 6, 9, 15, 26, 5, 23, 8, 14, 21, 27, 3], [1, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 4) (q := 14) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 13) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_4_15 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20, 25, 26, 27, 24, 28, 29], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 27, 24, 25, 26, 28, 29], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[7, 18, 11, 22, 3, 4, 23, 24, 1, 8, 21, 19, 17, 27, 16, 28, 10, 13, 15, 0, 5, 20, 9, 2, 12, 6, 25, 29, 14, 26], [19, 8, 23, 4, 5, 20, 25, 0, 9, 22, 16, 2, 24, 17, 28, 18, 14, 12, 1, 11, 21, 10, 3, 6, 7, 26, 29, 13, 15, 27], [1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 4) (q := 15) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 14) (iWr := 3) (LWr := 3) (by decide)
private theorem exists_small_4_16 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20, 25, 26, 27, 24, 29, 30, 31, 28], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 27, 24, 25, 26, 31, 28, 29, 30], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[4, 23, 16, 28, 14, 3, 9, 26, 31, 15, 5, 21, 8, 12, 24, 7, 19, 1, 29, 22, 0, 30, 10, 18, 27, 13, 25, 6, 11, 2, 17, 20], [20, 17, 29, 5, 0, 10, 27, 15, 12, 6, 22, 28, 13, 25, 4, 9, 2, 30, 23, 16, 31, 11, 19, 1, 14, 26, 7, 24, 3, 18, 21, 8], [1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 32) (p := 4) (q := 16) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 15) (iWr := 17) (LWr := 3) (by decide)
private theorem exists_small_4_17 : Nonempty (InfiniteChiralPolyhedron (.fin 4 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20, 25, 26, 27, 24, 29, 30, 31, 28, 32, 33], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 27, 24, 25, 26, 31, 28, 29, 30, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[11, 23, 6, 2, 29, 21, 12, 1, 3, 20, 31, 26, 24, 5, 18, 19, 14, 25, 30, 13, 0, 8, 4, 22, 32, 15, 16, 10, 9, 33, 7, 17, 27, 28], [20, 7, 3, 8, 22, 13, 2, 30, 21, 28, 27, 0, 6, 19, 16, 25, 26, 31, 14, 15, 9, 5, 23, 1, 12, 17, 11, 32, 33, 4, 18, 10, 24, 29], [1, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 4) (q := 17) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 7) (iWr := 13) (LWr := 4) (by decide)
private theorem exists_small_5_5 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 5 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 0, 1, 12, 14, 10, 5, 11, 13, 4, 3, 9, 6, 2, 7], [1, 2, 13, 10, 9, 6, 12, 14, 0, 11, 5, 7, 3, 8, 4], [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0]⟩
    (k := 15) (p := 5) (q := 5) (x1 := 0) (x2 := 0) (c0 := 10) (j2 := 4) (iWr := 0) (LWr := 5) (by decide)
private theorem exists_small_5_6 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 6 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 15, 16, 17], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 15, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 5, 10, 9, 11, 2, 0, 13, 7, 8, 4, 1, 3, 12, 6, 15, 16, 17], [6, 11, 5, 12, 10, 1, 14, 8, 9, 3, 2, 4, 13, 7, 0, 15, 16, 17], [0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩
    (k := 18) (p := 5) (q := 6) (x1 := 0) (x2 := 1) (c0 := 5) (j2 := 3) (iWr := 1) (LWr := 1) (by decide)
private theorem exists_small_5_7 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 7 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 20], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 20], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[16, 12, 17, 6, 13, 11, 20, 2, 15, 8, 14, 10, 9, 0, 3, 19, 7, 4, 1, 18, 5], [13, 18, 7, 14, 17, 20, 3, 16, 9, 12, 11, 5, 1, 4, 10, 8, 0, 2, 19, 15, 6], [0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩
    (k := 21) (p := 5) (q := 7) (x1 := 0) (x2 := 0) (c0 := 7) (j2 := 3) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_5_8 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 8 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 15], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 15], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 15, 11, 12, 10, 7, 8, 14, 9, 5, 6, 3, 1, 2, 4, 0], [15, 12, 13, 11, 14, 9, 10, 5, 6, 8, 4, 2, 3, 0, 7, 1], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0]⟩
    (k := 16) (p := 5) (q := 8) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 3) (iWr := 0) (LWr := 5) (by decide)
private theorem exists_small_5_9 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 9 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 15, 16, 17], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 15, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 5, 1, 7, 10, 9, 0, 12, 2, 11, 16, 3, 8, 6, 15, 13, 14, 4], [6, 2, 8, 11, 17, 1, 13, 3, 12, 5, 4, 9, 7, 15, 16, 14, 10, 0], [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩
    (k := 18) (p := 5) (q := 9) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 3) (iWr := 1) (LWr := 4) (by decide)
private theorem exists_small_5_10 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 7, 8, 15, 17, 19, 11, 16, 0, 1, 12, 13, 5, 14, 10, 9, 2, 6, 3, 4], [8, 9, 16, 18, 19, 12, 17, 1, 2, 15, 14, 6, 10, 11, 13, 3, 7, 4, 0, 5], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1]⟩
    (k := 20) (p := 5) (q := 10) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 1) (iWr := 0) (LWr := 15) (by decide)
private theorem exists_small_5_11 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 20, 21], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 20, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[4, 20, 1, 2, 19, 15, 10, 6, 13, 8, 16, 5, 11, 18, 7, 3, 9, 14, 21, 12, 0, 17], [20, 2, 3, 15, 0, 11, 7, 14, 9, 16, 6, 12, 19, 8, 17, 5, 10, 21, 13, 4, 1, 18], [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
    (k := 22) (p := 5) (q := 11) (x1 := 0) (x2 := 0) (c0 := 5) (j2 := 10) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_5_12 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 20, 21, 22, 23], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 20, 21, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 12, 15, 21, 5, 23, 3, 8, 16, 6, 4, 22, 19, 0, 17, 11, 1, 7, 13, 20, 18, 2, 10, 9], [13, 16, 21, 6, 10, 4, 9, 17, 7, 23, 22, 15, 1, 18, 0, 2, 8, 14, 20, 12, 19, 3, 11, 5], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 5) (q := 12) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 5) (iWr := 0) (LWr := 10) (by decide)
private theorem exists_small_5_13 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 25], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 13, 16, 25, 11, 15, 22, 23, 24, 19, 20, 10, 3, 12, 0, 8, 9, 1, 4, 21, 7, 14, 18, 5, 6, 2], [14, 17, 25, 12, 18, 23, 24, 20, 15, 16, 11, 4, 13, 1, 21, 5, 2, 0, 22, 9, 10, 19, 6, 7, 8, 3], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 26) (p := 5) (q := 13) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 4) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_5_14 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 25, 26, 27], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 25, 26, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 13, 23, 2, 21, 17, 8, 26, 14, 5, 7, 16, 11, 22, 0, 19, 4, 10, 9, 25, 24, 27, 3, 12, 1, 18, 6, 20], [14, 24, 3, 22, 16, 9, 26, 10, 6, 18, 17, 12, 23, 1, 8, 0, 11, 5, 25, 15, 27, 4, 13, 2, 20, 19, 7, 21], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 5) (q := 14) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 13) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_5_15 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 19, 29, 8, 28, 14, 22, 4, 23, 2, 9, 21, 17, 25, 27, 0, 24, 16, 11, 18, 15, 26, 10, 5, 7, 1, 12, 20, 13, 3], [15, 25, 9, 29, 7, 23, 0, 24, 3, 10, 22, 18, 26, 28, 5, 20, 17, 12, 19, 1, 27, 11, 6, 8, 16, 13, 21, 14, 4, 2], [1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 5) (q := 15) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 14) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_5_16 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25, 30, 31], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28, 30, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 0, 3, 9, 1, 2, 11, 6, 27, 17, 21, 15, 5, 22, 24, 23, 10, 16, 8, 4, 13, 29, 14, 12, 19, 20, 31, 30, 7, 28, 26, 25], [1, 4, 5, 2, 19, 12, 7, 28, 18, 3, 16, 6, 23, 20, 22, 11, 17, 9, 0, 24, 25, 10, 13, 15, 14, 31, 30, 8, 29, 21, 27, 26], [0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩
    (k := 32) (p := 5) (q := 16) (x1 := 0) (x2 := 0) (c0 := 4) (j2 := 4) (iWr := 0) (LWr := 1) (by decide)
private theorem exists_small_5_17 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25, 30, 31, 32, 33], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 9, 25, 2, 5, 0, 3, 23, 7, 32, 14, 27, 11, 17, 20, 19, 22, 16, 12, 4, 30, 13, 28, 15, 6, 33, 1, 31, 10, 21, 24, 26, 8, 29], [5, 26, 3, 6, 19, 4, 24, 8, 32, 1, 28, 12, 18, 21, 10, 23, 17, 13, 0, 15, 14, 29, 16, 7, 30, 2, 31, 11, 22, 33, 20, 27, 9, 25], [0, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 5) (q := 17) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 2) (iWr := 1) (LWr := 2) (by decide)
private theorem exists_small_5_18 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25, 31, 32, 33, 34, 30, 35], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28, 34, 30, 31, 32, 33, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[19, 29, 27, 2, 5, 18, 3, 6, 35, 10, 21, 8, 11, 28, 16, 4, 26, 13, 17, 9, 31, 20, 14, 34, 23, 0, 33, 15, 1, 12, 22, 30, 24, 32, 25, 7], [25, 28, 3, 6, 15, 4, 7, 35, 11, 19, 9, 12, 29, 17, 22, 27, 14, 18, 5, 0, 21, 10, 30, 24, 32, 34, 16, 2, 13, 1, 31, 20, 33, 26, 23, 8], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 5) (q := 18) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 17) (iWr := 0) (LWr := 23) (by decide)
private theorem exists_small_5_19 : Nonempty (InfiniteChiralPolyhedron (.fin 5 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 26, 27, 28, 29, 25, 31, 32, 33, 34, 30, 35, 36, 37], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18, 24, 20, 21, 22, 23, 29, 25, 26, 27, 28, 34, 30, 31, 32, 33, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[12, 25, 1, 8, 16, 21, 37, 30, 35, 2, 19, 17, 11, 4, 33, 14, 18, 3, 10, 15, 26, 36, 9, 28, 34, 32, 0, 24, 31, 22, 23, 6, 27, 29, 13, 7, 20, 5], [26, 2, 9, 17, 13, 37, 31, 35, 3, 22, 18, 12, 0, 34, 15, 19, 4, 11, 16, 10, 36, 5, 29, 30, 27, 1, 20, 32, 23, 33, 7, 28, 25, 14, 24, 8, 21, 6], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 5) (q := 19) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 18) (iWr := 0) (LWr := 31) (by decide)
private theorem exists_small_6_6 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 6 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[9, 2, 7, 0, 11, 8, 3, 10, 1, 4, 5, 6], [3, 8, 1, 6, 9, 10, 11, 2, 5, 0, 7, 4], [1, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0]⟩
    (k := 12) (p := 6) (q := 6) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 5) (iWr := 0) (LWr := 6) (by decide)
private theorem exists_small_6_7 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 7 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 12, 13], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 12, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[7, 4, 1, 10, 13, 0, 9, 6, 5, 12, 11, 2, 8, 3], [5, 2, 11, 13, 1, 8, 7, 0, 12, 6, 3, 10, 9, 4], [0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0]⟩
    (k := 14) (p := 6) (q := 7) (x1 := 0) (x2 := 0) (c0 := 5) (j2 := 3) (iWr := 0) (LWr := 8) (by decide)
private theorem exists_small_6_8 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 8 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 12, 13, 14, 15], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 12, 13, 14, 15], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 6, 9, 7, 12, 13, 8, 0, 2, 11, 1, 14, 3, 4, 10, 5], [7, 10, 8, 12, 13, 15, 1, 3, 6, 2, 14, 9, 4, 5, 11, 0], [0, -1, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 16) (p := 6) (q := 8) (x1 := 0) (x2 := 0) (c0 := 7) (j2 := 7) (iWr := 0) (LWr := 4) (by decide)
private theorem exists_small_6_9 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 9 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 0, 13, 17, 10, 12, 11, 5, 14, 8, 16, 3, 2, 4, 1, 7, 15, 9], [1, 14, 12, 11, 13, 7, 0, 15, 9, 17, 4, 6, 5, 2, 8, 16, 10, 3], [1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]⟩
    (k := 18) (p := 6) (q := 9) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 7) (iWr := 1) (LWr := 1) (by decide)
private theorem exists_small_6_10 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 18, 19], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 18, 19], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[5, 15, 16, 19, 17, 6, 11, 4, 7, 18, 9, 13, 3, 12, 10, 14, 0, 1, 8, 2], [16, 17, 19, 12, 7, 0, 5, 8, 18, 10, 14, 6, 13, 11, 15, 1, 2, 4, 9, 3], [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]⟩
    (k := 20) (p := 6) (q := 10) (x1 := 0) (x2 := 0) (c0 := 16) (j2 := 9) (iWr := 3) (LWr := 1) (by decide)
private theorem exists_small_6_11 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 18, 19, 20, 21], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 18, 19, 20, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 9, 13, 8, 21, 6, 17, 4, 14, 2, 0, 19, 11, 15, 1, 7, 12, 20, 5, 10, 16, 3], [10, 14, 9, 21, 7, 18, 5, 15, 3, 1, 19, 12, 16, 2, 8, 13, 20, 6, 0, 11, 17, 4], [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 22) (p := 6) (q := 11) (x1 := 0) (x2 := 0) (c0 := 7) (j2 := 6) (iWr := 1) (LWr := 7) (by decide)
private theorem exists_small_6_12 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[21, 0, 8, 14, 6, 4, 13, 3, 23, 1, 19, 10, 20, 12, 11, 2, 18, 22, 7, 15, 9, 17, 5, 16], [1, 9, 15, 7, 5, 22, 4, 18, 2, 20, 11, 14, 13, 6, 3, 19, 23, 21, 16, 10, 12, 0, 17, 8], [0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 6) (q := 12) (x1 := 0) (x2 := 0) (c0 := 7) (j2 := 7) (iWr := 7) (LWr := 1) (by decide)
private theorem exists_small_6_13 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 24, 25], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[5, 9, 7, 2, 3, 16, 20, 8, 1, 6, 0, 17, 10, 24, 13, 21, 19, 4, 23, 25, 15, 11, 14, 22, 12, 18], [10, 8, 3, 4, 17, 0, 9, 2, 7, 1, 12, 21, 24, 14, 22, 20, 5, 11, 25, 16, 6, 15, 23, 18, 13, 19], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 26) (p := 6) (q := 13) (x1 := 0) (x2 := 0) (c0 := 10) (j2 := 2) (iWr := 6) (LWr := 2) (by decide)
private theorem exists_small_6_14 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 24, 25, 26, 27], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 24, 25, 26, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[19, 13, 18, 17, 14, 27, 25, 24, 7, 8, 22, 26, 2, 21, 0, 3, 20, 16, 23, 1, 5, 15, 12, 9, 6, 11, 10, 4], [14, 19, 12, 15, 27, 20, 24, 8, 9, 23, 26, 25, 22, 1, 4, 21, 17, 3, 2, 0, 16, 13, 10, 18, 7, 6, 11, 5], [0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 6) (q := 14) (x1 := 0) (x2 := 0) (c0 := 12) (j2 := 1) (iWr := 5) (LWr := 1) (by decide)
private theorem exists_small_6_15 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[5, 3, 25, 27, 0, 28, 11, 6, 19, 16, 18, 29, 17, 22, 13, 24, 15, 8, 26, 9, 7, 20, 21, 12, 10, 14, 1, 23, 2, 4], [4, 26, 28, 1, 29, 0, 7, 20, 17, 19, 24, 6, 23, 14, 25, 16, 9, 12, 10, 8, 21, 22, 13, 27, 15, 2, 18, 3, 5, 11], [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩
    (k := 30) (p := 6) (q := 15) (x1 := 0) (x2 := 0) (c0 := 4) (j2 := 4) (iWr := 0) (LWr := 18) (by decide)
private theorem exists_small_6_16 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24, 30, 31], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 30, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[5, 20, 1, 12, 25, 26, 22, 10, 27, 28, 13, 6, 23, 2, 9, 30, 15, 31, 17, 18, 19, 0, 24, 11, 29, 21, 3, 4, 7, 8, 14, 16], [21, 2, 13, 26, 27, 0, 11, 28, 29, 14, 7, 23, 3, 10, 30, 16, 31, 18, 19, 20, 1, 25, 6, 12, 22, 4, 5, 8, 9, 24, 15, 17], [0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 32) (p := 6) (q := 16) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 2) (iWr := 3) (LWr := 1) (by decide)
private theorem exists_small_6_17 : Nonempty (InfiniteChiralPolyhedron (.fin 6 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 14, 15, 16, 17, 12, 19, 20, 21, 22, 23, 18, 25, 26, 27, 28, 29, 24, 30, 31, 32, 33], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 17, 12, 13, 14, 15, 16, 23, 18, 19, 20, 21, 22, 29, 24, 25, 26, 27, 28, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[24, 26, 15, 23, 27, 22, 13, 32, 20, 25, 14, 21, 28, 19, 11, 9, 1, 30, 2, 33, 12, 7, 10, 4, 31, 5, 8, 0, 3, 17, 16, 29, 6, 18], [27, 16, 18, 28, 23, 25, 32, 21, 26, 15, 22, 14, 20, 6, 10, 2, 30, 29, 33, 13, 8, 11, 5, 3, 0, 9, 1, 4, 12, 31, 17, 24, 7, 19], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 6) (q := 17) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 6) (iWr := 0) (LWr := 11) (by decide)
private theorem exists_small_7_7 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 7 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 0, 1, 4, 10, 2, 13, 5, 12, 8, 9, 3, 11, 7], [1, 2, 5, 11, 3, 7, 0, 13, 9, 10, 4, 12, 8, 6], [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1]⟩
    (k := 14) (p := 7) (q := 7) (x1 := 0) (x2 := 0) (c0 := 5) (j2 := 5) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_7_8 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 8 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 14, 15], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 14, 15], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 0, 1, 2, 10, 8, 15, 6, 9, 4, 7, 3, 11, 14, 12, 5], [1, 2, 3, 11, 9, 15, 7, 10, 5, 8, 4, 12, 14, 0, 13, 6], [1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0]⟩
    (k := 16) (p := 7) (q := 8) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 4) (iWr := 0) (LWr := 7) (by decide)
private theorem exists_small_7_9 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 9 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 14, 15, 16, 17], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 9, 7, 10, 17, 4, 16, 14, 1, 11, 0, 2, 8, 12, 13, 6, 5, 3], [10, 8, 11, 17, 5, 16, 15, 2, 12, 1, 3, 9, 13, 14, 7, 0, 6, 4], [0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]⟩
    (k := 18) (p := 7) (q := 9) (x1 := 0) (x2 := 0) (c0 := 10) (j2 := 8) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_7_10 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 14, 15, 16, 17, 18, 19], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[16, 10, 8, 11, 14, 17, 18, 19, 15, 1, 12, 0, 2, 9, 3, 7, 6, 4, 5, 13], [11, 9, 12, 14, 17, 18, 16, 15, 2, 13, 1, 3, 10, 19, 4, 8, 0, 5, 6, 7], [0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 20) (p := 7) (q := 10) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 9) (iWr := 0) (LWr := 5) (by decide)
private theorem exists_small_7_11 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 21], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 19, 21, 2, 9, 4, 15, 13, 17, 8, 3, 10, 11, 12, 16, 14, 5, 20, 7, 18, 0, 1], [20, 21, 3, 10, 5, 16, 0, 18, 9, 4, 11, 12, 13, 7, 15, 6, 14, 8, 19, 1, 17, 2], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩
    (k := 22) (p := 7) (q := 11) (x1 := 0) (x2 := 0) (c0 := 10) (j2 := 4) (iWr := 0) (LWr := 9) (by decide)
private theorem exists_small_7_12 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 21, 22, 23], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 21, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[23, 4, 19, 22, 7, 0, 12, 16, 3, 21, 15, 17, 14, 5, 18, 11, 9, 13, 10, 20, 1, 8, 2, 6], [5, 20, 22, 8, 1, 13, 23, 4, 21, 16, 18, 15, 6, 17, 12, 10, 7, 11, 14, 2, 19, 9, 3, 0], [0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 7) (q := 12) (x1 := 0) (x2 := 0) (c0 := 5) (j2 := 10) (iWr := 0) (LWr := 23) (by decide)
private theorem exists_small_7_13 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 21, 22, 23, 24, 25], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[4, 24, 18, 11, 3, 6, 7, 13, 5, 25, 15, 10, 2, 12, 23, 14, 9, 22, 17, 1, 21, 19, 16, 20, 0, 8], [24, 19, 12, 4, 0, 8, 5, 6, 25, 16, 11, 3, 13, 7, 15, 10, 22, 18, 2, 21, 23, 20, 17, 14, 1, 9], [1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]⟩
    (k := 26) (p := 7) (q := 13) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 10) (iWr := 1) (LWr := 2) (by decide)
private theorem exists_small_7_14 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 10, 11, 9, 25, 7, 12, 14, 4, 6, 2, 0, 1, 5, 21, 13, 15, 26, 24, 27, 19, 18, 20, 22, 23, 17, 3, 16], [11, 12, 10, 26, 8, 13, 9, 5, 0, 3, 1, 2, 6, 15, 7, 16, 27, 25, 21, 20, 22, 14, 23, 24, 18, 4, 17, 19], [0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 7) (q := 14) (x1 := 0) (x2 := 0) (c0 := 8) (j2 := 7) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_7_15 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 28, 29], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 28, 29], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[4, 25, 1, 9, 23, 6, 24, 8, 16, 13, 2, 15, 19, 27, 20, 21, 10, 7, 26, 28, 11, 12, 14, 29, 3, 5, 0, 17, 18, 22], [26, 2, 10, 24, 0, 25, 5, 17, 7, 3, 16, 20, 21, 9, 22, 11, 8, 27, 28, 12, 14, 15, 29, 4, 6, 1, 18, 13, 19, 23], [1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]⟩
    (k := 30) (p := 7) (q := 15) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 14) (iWr := 0) (LWr := 23) (by decide)
private theorem exists_small_7_16 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 28, 29, 30, 31], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[11, 19, 22, 18, 20, 15, 30, 9, 17, 10, 13, 8, 6, 25, 3, 21, 4, 27, 7, 2, 0, 16, 14, 1, 29, 28, 12, 31, 24, 23, 5, 26], [20, 23, 19, 14, 16, 30, 12, 18, 11, 7, 9, 0, 26, 10, 22, 5, 21, 8, 3, 1, 4, 15, 2, 29, 28, 13, 31, 17, 25, 24, 6, 27], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 32) (p := 7) (q := 16) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 12) (iWr := 0) (LWr := 29) (by decide)
private theorem exists_small_7_17 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 28, 29, 30, 31, 32, 33], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[27, 17, 20, 5, 30, 24, 2, 11, 29, 16, 33, 26, 13, 25, 1, 14, 23, 8, 0, 31, 32, 6, 21, 28, 15, 4, 12, 10, 22, 7, 3, 18, 19, 9], [18, 14, 6, 30, 25, 3, 21, 29, 17, 33, 27, 7, 26, 12, 15, 24, 9, 1, 31, 32, 2, 22, 28, 16, 5, 13, 11, 0, 23, 8, 4, 19, 20, 10], [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 7) (q := 17) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 1) (iWr := 0) (LWr := 9) (by decide)
private theorem exists_small_7_18 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32, 33, 34, 28, 35], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30, 31, 32, 33, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 0, 20, 7, 26, 10, 27, 13, 2, 14, 9, 4, 15, 12, 1, 8, 11, 22, 24, 34, 30, 5, 29, 16, 33, 17, 25, 3, 18, 28, 21, 19, 31, 35, 23, 32], [1, 14, 8, 27, 11, 21, 0, 3, 15, 10, 5, 16, 13, 7, 9, 12, 23, 25, 28, 31, 2, 30, 17, 34, 18, 26, 4, 6, 29, 22, 20, 32, 35, 24, 19, 33], [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 7) (q := 18) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 1) (iWr := 5) (LWr := 1) (by decide)
private theorem exists_small_7_19 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32, 33, 34, 28, 35, 36, 37], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30, 31, 32, 33, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 23, 19, 2, 22, 4, 17, 28, 7, 8, 9, 24, 26, 12, 20, 14, 29, 27, 5, 6, 1, 16, 30, 3, 0, 10, 25, 11, 36, 13, 15, 21, 37, 32, 35, 33, 34, 31], [24, 20, 3, 23, 5, 18, 19, 8, 9, 10, 25, 27, 13, 29, 15, 30, 21, 6, 0, 2, 14, 31, 4, 1, 11, 26, 12, 17, 7, 16, 22, 37, 33, 35, 36, 34, 28, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 7) (q := 19) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 18) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_7_20 : Nonempty (InfiniteChiralPolyhedron (.fin 7 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7, 15, 16, 17, 18, 19, 20, 14, 22, 23, 24, 25, 26, 27, 21, 29, 30, 31, 32, 33, 34, 28, 35, 36, 37, 38, 39], [6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 27, 21, 22, 23, 24, 25, 26, 34, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[34, 26, 32, 22, 33, 35, 23, 8, 20, 13, 16, 10, 38, 12, 7, 25, 15, 9, 17, 21, 29, 37, 18, 2, 5, 30, 14, 0, 6, 39, 19, 24, 36, 1, 3, 4, 31, 27, 11, 28], [27, 33, 23, 34, 35, 24, 28, 14, 7, 17, 11, 38, 13, 9, 26, 16, 10, 18, 22, 30, 8, 19, 3, 6, 31, 15, 1, 37, 39, 20, 25, 36, 2, 4, 0, 5, 32, 21, 12, 29], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 7) (q := 20) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 19) (iWr := 3) (LWr := 2) (by decide)
private theorem exists_small_8_9 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 9 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 16, 17], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 16, 17], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[1, 13, 7, 10, 5, 14, 3, 6, 11, 8, 17, 2, 15, 16, 0, 4, 12, 9], [14, 0, 11, 6, 15, 4, 7, 2, 9, 17, 3, 8, 16, 1, 5, 12, 13, 10], [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 18) (p := 8) (q := 9) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 6) (iWr := 1) (LWr := 3) (by decide)
private theorem exists_small_8_10 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 16, 17, 18, 19], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[19, 8, 16, 18, 9, 12, 10, 14, 17, 0, 3, 5, 13, 4, 11, 6, 1, 15, 2, 7], [9, 16, 18, 10, 13, 11, 15, 19, 1, 4, 6, 14, 5, 12, 7, 17, 2, 8, 3, 0], [0, -1, 0, 0, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 20) (p := 8) (q := 10) (x1 := 0) (x2 := 0) (c0 := 9) (j2 := 9) (iWr := 0) (LWr := 9) (by decide)
private theorem exists_small_8_11 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 16, 17, 18, 19, 20, 21], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 18, 19, 6, 10, 15, 5, 2, 4, 7, 21, 3, 17, 20, 13, 16, 14, 11, 0, 1, 12, 9], [18, 19, 7, 11, 8, 6, 3, 9, 0, 21, 4, 17, 20, 14, 16, 5, 15, 12, 1, 2, 13, 10], [0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 22) (p := 8) (q := 11) (x1 := 0) (x2 := 0) (c0 := 7) (j2 := 7) (iWr := 1) (LWr := 2) (by decide)
private theorem exists_small_8_12 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[21, 12, 1, 20, 5, 6, 3, 4, 19, 8, 23, 18, 16, 0, 22, 17, 9, 11, 14, 10, 15, 2, 7, 13], [13, 2, 21, 6, 7, 4, 5, 22, 9, 16, 19, 17, 1, 23, 18, 20, 12, 15, 11, 8, 3, 0, 14, 10], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0]⟩
    (k := 24) (p := 8) (q := 12) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 1) (iWr := 3) (LWr := 3) (by decide)
private theorem exists_small_8_13 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 24, 25], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 6, 1, 20, 10, 18, 22, 0, 15, 11, 9, 3, 8, 25, 21, 7, 23, 19, 24, 4, 16, 2, 13, 5, 17, 12], [7, 2, 21, 11, 19, 23, 1, 15, 12, 10, 4, 9, 25, 22, 0, 8, 20, 24, 5, 17, 3, 14, 6, 16, 18, 13], [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]⟩
    (k := 26) (p := 8) (q := 13) (x1 := 0) (x2 := 0) (c0 := 21) (j2 := 3) (iWr := 1) (LWr := 10) (by decide)
private theorem exists_small_8_14 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 24, 25, 26, 27], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 10, 15, 22, 6, 19, 5, 3, 1, 7, 25, 0, 14, 18, 24, 11, 23, 21, 27, 12, 4, 26, 16, 2, 13, 9, 20, 17], [11, 8, 23, 7, 20, 6, 4, 9, 0, 25, 1, 15, 19, 24, 12, 2, 22, 27, 13, 5, 26, 17, 3, 16, 14, 10, 21, 18], [0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 8) (q := 14) (x1 := 0) (x2 := 0) (c0 := 7) (j2 := 6) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_8_15 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 24, 25, 26, 27, 28, 29], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[29, 16, 27, 2, 25, 4, 21, 13, 28, 24, 12, 14, 19, 9, 6, 10, 23, 0, 26, 18, 11, 22, 5, 20, 8, 3, 17, 1, 15, 7], [17, 27, 3, 25, 5, 22, 14, 29, 24, 13, 15, 20, 10, 7, 11, 28, 1, 26, 19, 12, 23, 6, 21, 16, 9, 4, 18, 2, 8, 0], [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 8) (q := 15) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 10) (iWr := 20) (LWr := 1) (by decide)
private theorem exists_small_8_16 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[22, 0, 3, 21, 1, 23, 31, 26, 27, 24, 28, 10, 29, 20, 13, 14, 4, 25, 17, 18, 19, 12, 2, 7, 5, 8, 16, 6, 15, 9, 11, 30], [1, 4, 22, 2, 16, 24, 27, 23, 25, 29, 11, 30, 21, 14, 15, 28, 26, 18, 19, 20, 13, 3, 0, 5, 9, 17, 7, 8, 10, 12, 31, 6], [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0]⟩
    (k := 32) (p := 8) (q := 16) (x1 := 0) (x2 := 0) (c0 := 24) (j2 := 3) (iWr := 5) (LWr := 1) (by decide)
private theorem exists_small_8_17 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 32, 33], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[7, 18, 30, 21, 25, 22, 5, 13, 9, 14, 15, 10, 19, 23, 6, 8, 12, 33, 28, 0, 11, 20, 2, 4, 31, 24, 3, 32, 29, 17, 27, 1, 26, 16], [19, 31, 22, 26, 23, 6, 14, 0, 15, 8, 11, 20, 16, 7, 9, 10, 33, 29, 1, 12, 21, 3, 5, 13, 25, 4, 32, 30, 18, 28, 2, 24, 27, 17], [0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]⟩
    (k := 34) (p := 8) (q := 17) (x1 := 0) (x2 := 0) (c0 := 26) (j2 := 13) (iWr := 1) (LWr := 3) (by decide)
private theorem exists_small_8_18 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 32, 33, 34, 35], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[23, 13, 1, 29, 32, 6, 21, 4, 31, 20, 24, 35, 11, 18, 0, 26, 7, 30, 25, 12, 33, 8, 5, 22, 15, 9, 17, 14, 27, 34, 2, 16, 3, 19, 28, 10], [14, 2, 30, 32, 7, 22, 5, 16, 21, 25, 35, 12, 19, 1, 27, 24, 31, 26, 13, 33, 9, 6, 23, 0, 10, 18, 15, 28, 34, 3, 17, 8, 4, 20, 29, 11], [0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 8) (q := 18) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 13) (iWr := 0) (LWr := 11) (by decide)
private theorem exists_small_8_19 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 32, 33, 34, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[10, 8, 3, 15, 1, 12, 16, 6, 2, 0, 11, 7, 9, 4, 24, 14, 32, 34, 36, 20, 21, 22, 23, 5, 33, 35, 37, 28, 29, 30, 31, 13, 17, 25, 18, 26, 19, 27], [9, 4, 8, 2, 13, 23, 7, 11, 1, 12, 0, 10, 5, 31, 15, 3, 6, 32, 34, 36, 19, 20, 21, 22, 14, 33, 35, 37, 27, 28, 29, 30, 16, 24, 17, 25, 18, 26], [0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 8) (q := 19) (x1 := 0) (x2 := 0) (c0 := 9) (j2 := 17) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_8_20 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 33, 34, 35, 36, 37, 38, 39, 32], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 39, 32, 33, 34, 35, 36, 37, 38], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 10, 36, 2, 13, 4, 16, 6, 19, 14, 30, 0, 32, 12, 3, 8, 23, 5, 7, 39, 15, 20, 29, 22, 26, 24, 28, 31, 33, 25, 21, 9, 18, 11, 27, 34, 38, 1, 37, 35], [11, 37, 3, 14, 5, 17, 7, 18, 15, 31, 1, 33, 13, 4, 9, 20, 6, 0, 32, 8, 21, 30, 23, 16, 25, 29, 24, 34, 26, 22, 10, 27, 12, 28, 35, 39, 2, 38, 36, 19], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 8) (q := 20) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 4) (iWr := 0) (LWr := 5) (by decide)
private theorem exists_small_8_21 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 33, 34, 35, 36, 37, 38, 39, 32, 40, 41], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 39, 32, 33, 34, 35, 36, 37, 38, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[9, 38, 32, 34, 25, 8, 5, 29, 15, 4, 7, 22, 37, 17, 20, 40, 31, 24, 12, 41, 26, 13, 21, 10, 23, 16, 3, 19, 27, 39, 6, 36, 28, 1, 35, 2, 33, 30, 11, 0, 14, 18], [39, 33, 35, 26, 9, 6, 30, 10, 5, 0, 23, 38, 18, 21, 40, 8, 25, 13, 41, 27, 14, 22, 11, 24, 17, 4, 20, 28, 32, 7, 37, 16, 2, 36, 3, 34, 31, 12, 1, 29, 15, 19], [0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 8) (q := 21) (x1 := 0) (x2 := 0) (c0 := 26) (j2 := 4) (iWr := 0) (LWr := 30) (by decide)
private theorem exists_small_8_22 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 33, 34, 35, 36, 37, 38, 39, 32, 40, 41, 42, 43], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 39, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[28, 32, 3, 26, 1, 23, 43, 12, 10, 34, 41, 15, 16, 6, 13, 19, 4, 11, 38, 29, 14, 27, 35, 30, 37, 42, 39, 2, 20, 7, 18, 22, 25, 0, 40, 8, 21, 36, 31, 17, 33, 9, 24, 5], [33, 4, 27, 2, 16, 43, 13, 29, 35, 41, 8, 17, 7, 14, 20, 11, 12, 39, 30, 15, 28, 36, 31, 5, 42, 32, 3, 21, 0, 19, 23, 38, 1, 40, 9, 22, 37, 24, 18, 26, 34, 10, 25, 6], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 44) (p := 8) (q := 22) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 21) (iWr := 5) (LWr := 4) (by decide)
private theorem exists_small_8_23 : Nonempty (InfiniteChiralPolyhedron (.fin 8 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24, 33, 34, 35, 36, 37, 38, 39, 32, 40, 41, 42, 43, 44, 45], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30, 39, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[34, 2, 35, 0, 28, 41, 17, 13, 39, 32, 19, 36, 21, 43, 6, 14, 45, 38, 5, 20, 9, 18, 11, 30, 44, 40, 25, 26, 27, 3, 37, 22, 15, 8, 42, 7, 1, 10, 29, 16, 24, 4, 33, 12, 31, 23], [3, 36, 1, 29, 41, 18, 14, 35, 33, 20, 37, 22, 43, 7, 15, 32, 39, 6, 21, 10, 19, 12, 31, 45, 40, 26, 27, 28, 4, 38, 23, 44, 9, 42, 0, 2, 11, 30, 17, 8, 25, 5, 34, 13, 24, 16], [1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 8) (q := 23) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 22) (iWr := 3) (LWr := 3) (by decide)
private theorem exists_small_9_10 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 10 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 18, 19], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[2, 11, 17, 8, 18, 4, 5, 6, 15, 1, 12, 19, 0, 9, 16, 14, 7, 13, 3, 10], [12, 9, 0, 18, 5, 6, 7, 16, 3, 13, 19, 1, 10, 17, 15, 8, 14, 2, 4, 11], [1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0]⟩
    (k := 20) (p := 9) (q := 10) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 2) (iWr := 10) (LWr := 1) (by decide)
private theorem exists_small_9_11 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 18, 19, 20, 21], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 0, 19, 12, 13, 17, 20, 8, 15, 4, 16, 21, 11, 2, 3, 18, 7, 9, 14, 1, 5, 10], [1, 19, 13, 14, 9, 20, 0, 16, 7, 17, 21, 12, 3, 4, 18, 8, 10, 5, 15, 2, 6, 11], [1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 22) (p := 9) (q := 11) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 7) (iWr := 1) (LWr := 5) (by decide)
private theorem exists_small_9_12 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 18, 19, 20, 21, 22, 23], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 0, 20, 2, 22, 9, 7, 15, 5, 11, 4, 10, 17, 19, 21, 23, 6, 18, 16, 12, 1, 13, 3, 14], [1, 20, 3, 22, 10, 8, 16, 6, 0, 5, 11, 9, 19, 21, 23, 7, 18, 12, 17, 13, 2, 14, 4, 15], [0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 9) (q := 12) (x1 := 0) (x2 := 0) (c0 := 8) (j2 := 2) (iWr := 0) (LWr := 23) (by decide)
private theorem exists_small_9_13 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 18, 19, 20, 21, 22, 23, 24, 25], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 2, 16, 0, 25, 20, 5, 9, 23, 22, 6, 21, 11, 18, 8, 24, 19, 1, 12, 15, 4, 10, 17, 7, 14, 3], [3, 17, 1, 25, 20, 6, 10, 23, 14, 7, 21, 12, 18, 0, 24, 19, 2, 22, 13, 16, 5, 11, 9, 8, 15, 4], [1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 26) (p := 9) (q := 13) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 12) (iWr := 0) (LWr := 5) (by decide)
private theorem exists_small_9_14 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 27], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[26, 11, 6, 22, 7, 4, 14, 1, 3, 23, 9, 24, 0, 27, 13, 5, 15, 21, 8, 20, 25, 18, 16, 2, 17, 10, 19, 12], [12, 7, 23, 8, 5, 15, 2, 4, 18, 10, 25, 1, 27, 14, 6, 16, 22, 24, 21, 26, 19, 17, 3, 9, 11, 20, 0, 13], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 9) (q := 14) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 13) (iWr := 2) (LWr := 1) (by decide)
private theorem exists_small_9_15 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 27, 28, 29], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[2, 15, 20, 8, 3, 23, 26, 9, 18, 22, 6, 10, 27, 16, 13, 29, 0, 12, 5, 7, 19, 1, 28, 17, 4, 24, 25, 11, 21, 14], [16, 21, 0, 4, 24, 18, 10, 19, 3, 7, 11, 27, 17, 14, 29, 1, 13, 23, 8, 20, 2, 28, 9, 5, 25, 26, 6, 12, 22, 15], [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 9) (q := 15) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 4) (iWr := 0) (LWr := 2) (by decide)
private theorem exists_small_9_16 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 27, 28, 29, 30, 31], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 0, 15, 31, 22, 4, 29, 23, 7, 17, 21, 30, 26, 12, 8, 18, 1, 27, 11, 14, 19, 28, 9, 3, 6, 24, 25, 16, 20, 5, 10, 2], [1, 16, 31, 23, 5, 29, 24, 8, 14, 22, 30, 18, 13, 0, 19, 2, 27, 9, 15, 20, 28, 10, 4, 7, 25, 26, 12, 17, 21, 6, 11, 3], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 32) (p := 9) (q := 16) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 14) (iWr := 0) (LWr := 25) (by decide)
private theorem exists_small_9_17 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 27, 28, 29, 30, 31, 32, 33], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[21, 0, 25, 29, 30, 10, 31, 17, 23, 6, 13, 4, 22, 19, 9, 27, 28, 33, 24, 18, 12, 32, 8, 11, 7, 26, 1, 14, 15, 2, 3, 5, 20, 16], [1, 26, 29, 30, 11, 31, 9, 24, 22, 14, 5, 23, 20, 10, 27, 28, 33, 7, 19, 13, 32, 0, 12, 8, 18, 2, 25, 15, 16, 3, 4, 6, 21, 17], [0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 9) (q := 17) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 15) (iWr := 21) (LWr := 1) (by decide)
private theorem exists_small_9_18 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[16, 27, 5, 18, 15, 22, 1, 11, 31, 17, 19, 33, 6, 32, 25, 14, 3, 8, 23, 2, 9, 29, 24, 4, 26, 21, 13, 35, 0, 30, 20, 28, 7, 12, 10, 34], [28, 6, 19, 16, 23, 2, 12, 32, 17, 20, 34, 7, 33, 26, 15, 4, 0, 9, 3, 10, 30, 25, 5, 18, 22, 14, 24, 1, 31, 21, 29, 8, 13, 11, 35, 27], [0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 9) (q := 18) (x1 := 0) (x2 := 0) (c0 := 19) (j2 := 13) (iWr := 3) (LWr := 2) (by decide)
private theorem exists_small_9_19 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 36, 37], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 0, 29, 32, 9, 24, 33, 23, 28, 18, 3, 27, 16, 37, 13, 8, 15, 11, 26, 17, 22, 20, 30, 19, 6, 4, 35, 25, 10, 7, 1, 21, 36, 2, 5, 34, 31, 12], [1, 30, 33, 10, 25, 34, 24, 29, 15, 4, 28, 17, 37, 14, 0, 16, 12, 19, 9, 23, 21, 31, 20, 7, 5, 27, 18, 11, 8, 2, 22, 36, 3, 6, 35, 26, 32, 13], [0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0]⟩
    (k := 38) (p := 9) (q := 19) (x1 := 0) (x2 := 0) (c0 := 30) (j2 := 12) (iWr := 3) (LWr := 1) (by decide)
private theorem exists_small_9_20 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 36, 37, 38, 39], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[8, 10, 13, 38, 3, 26, 36, 6, 28, 17, 37, 0, 11, 29, 1, 14, 27, 33, 4, 18, 30, 34, 32, 22, 23, 24, 39, 35, 15, 7, 12, 19, 31, 21, 16, 20, 5, 9, 2, 25], [11, 14, 38, 4, 18, 36, 7, 29, 0, 37, 1, 12, 30, 2, 15, 28, 34, 9, 19, 31, 35, 33, 23, 24, 25, 39, 5, 16, 8, 13, 20, 32, 22, 17, 21, 27, 6, 10, 3, 26], [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 9) (q := 20) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 17) (iWr := 1) (LWr := 2) (by decide)
private theorem exists_small_9_21 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 36, 37, 38, 39, 40, 41], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 31, 36, 2, 37, 38, 20, 25, 34, 19, 15, 28, 22, 16, 29, 21, 9, 12, 35, 8, 17, 5, 14, 11, 41, 40, 6, 26, 30, 10, 13, 27, 0, 39, 33, 7, 1, 3, 4, 32, 24, 23], [32, 36, 3, 37, 38, 21, 26, 35, 19, 16, 29, 23, 17, 30, 22, 10, 13, 20, 0, 9, 6, 15, 12, 41, 40, 7, 27, 31, 11, 14, 28, 1, 39, 34, 8, 18, 2, 4, 5, 33, 25, 24], [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 9) (q := 21) (x1 := 0) (x2 := 0) (c0 := 26) (j2 := 18) (iWr := 0) (LWr := 20) (by decide)
private theorem exists_small_9_22 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 36, 37, 38, 39, 40, 41, 42, 43], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[39, 29, 19, 31, 43, 32, 38, 33, 20, 35, 22, 26, 41, 23, 27, 21, 28, 37, 10, 36, 1, 7, 14, 9, 12, 30, 40, 17, 13, 15, 0, 24, 2, 4, 6, 42, 18, 16, 5, 8, 25, 11, 34, 3], [30, 20, 32, 43, 33, 38, 34, 21, 39, 23, 18, 41, 24, 28, 22, 29, 37, 27, 36, 2, 8, 15, 10, 13, 31, 40, 11, 14, 16, 1, 25, 3, 5, 7, 42, 9, 19, 17, 6, 0, 26, 12, 35, 4], [0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 44) (p := 9) (q := 22) (x1 := 0) (x2 := 0) (c0 := 20) (j2 := 9) (iWr := 1) (LWr := 10) (by decide)
private theorem exists_small_9_23 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 37, 38, 39, 40, 41, 42, 43, 44, 36, 45], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 44, 36, 37, 38, 39, 40, 41, 42, 43, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[37, 38, 18, 35, 21, 41, 13, 14, 33, 36, 40, 44, 11, 19, 5, 6, 45, 30, 43, 1, 12, 24, 3, 28, 29, 20, 34, 2, 31, 22, 23, 16, 27, 32, 7, 25, 10, 17, 8, 0, 42, 9, 4, 39, 26, 15], [39, 19, 27, 22, 42, 14, 15, 34, 38, 41, 36, 12, 20, 6, 7, 45, 31, 37, 2, 13, 25, 4, 29, 30, 21, 35, 44, 32, 23, 24, 17, 28, 33, 8, 26, 3, 9, 0, 1, 43, 10, 5, 40, 18, 11, 16], [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 9) (q := 23) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 13) (iWr := 28) (LWr := 1) (by decide)
private theorem exists_small_9_24 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 24 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 37, 38, 39, 40, 41, 42, 43, 44, 36, 45, 46, 47], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 44, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 13, 19, 29, 11, 24, 9, 46, 7, 44, 5, 36, 3, 12, 0, 18, 8, 16, 33, 14, 1, 42, 27, 22, 32, 4, 41, 38, 21, 45, 2, 40, 34, 23, 26, 31, 17, 10, 39, 35, 37, 30, 25, 20, 47, 28, 6, 43], [14, 20, 30, 12, 25, 10, 46, 8, 16, 6, 37, 4, 13, 1, 19, 0, 17, 36, 15, 2, 43, 28, 23, 33, 5, 42, 34, 22, 45, 3, 41, 35, 24, 18, 32, 39, 11, 40, 27, 38, 31, 26, 21, 47, 9, 29, 7, 44], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 48) (p := 9) (q := 24) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 23) (iWr := 5) (LWr := 3) (by decide)
private theorem exists_small_9_25 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 25 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 37, 38, 39, 40, 41, 42, 43, 44, 36, 45, 46, 47, 48, 49], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 44, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 16, 39, 32, 34, 22, 11, 20, 36, 37, 49, 25, 5, 23, 43, 8, 27, 0, 45, 21, 30, 6, 18, 4, 12, 47, 10, 29, 15, 28, 35, 19, 48, 2, 33, 3, 42, 7, 17, 40, 1, 38, 46, 44, 13, 26, 41, 24, 31, 9], [17, 40, 33, 35, 23, 12, 21, 37, 15, 49, 26, 6, 24, 44, 0, 28, 1, 38, 22, 31, 7, 19, 5, 13, 47, 11, 45, 16, 29, 27, 20, 48, 3, 34, 4, 30, 8, 9, 41, 2, 39, 46, 36, 14, 43, 18, 42, 25, 32, 10], [0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 50) (p := 9) (q := 25) (x1 := 0) (x2 := 0) (c0 := 33) (j2 := 23) (iWr := 4) (LWr := 4) (by decide)
set_option maxRecDepth 4096 in
private theorem exists_small_9_26 : Nonempty (InfiniteChiralPolyhedron (.fin 9 (by omega)) (.fin 26 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 16, 17, 9, 19, 20, 21, 22, 23, 24, 25, 26, 18, 28, 29, 30, 31, 32, 33, 34, 35, 27, 37, 38, 39, 40, 41, 42, 43, 44, 36, 45, 46, 47, 48, 49, 50, 51], [8, 0, 1, 2, 3, 4, 5, 6, 7, 17, 9, 10, 11, 12, 13, 14, 15, 16, 26, 18, 19, 20, 21, 22, 23, 24, 25, 35, 27, 28, 29, 30, 31, 32, 33, 34, 44, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[29, 24, 13, 4, 23, 2, 43, 31, 17, 7, 26, 45, 51, 48, 1, 30, 18, 37, 9, 15, 38, 44, 32, 25, 3, 0, 22, 50, 40, 47, 8, 14, 6, 21, 46, 36, 20, 34, 16, 19, 42, 27, 49, 39, 5, 10, 33, 28, 12, 41, 35, 11], [25, 14, 5, 24, 3, 44, 32, 9, 30, 18, 45, 51, 48, 2, 31, 19, 38, 8, 16, 39, 36, 33, 26, 4, 1, 23, 10, 41, 47, 0, 15, 7, 22, 46, 37, 50, 35, 17, 20, 43, 28, 49, 40, 6, 21, 11, 34, 29, 13, 42, 27, 12], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 52) (p := 9) (q := 26) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 19) (iWr := 1) (LWr := 31) (by decide)
private theorem exists_small_10_11 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 11 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 20, 21], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[2, 0, 15, 9, 10, 16, 20, 21, 7, 14, 12, 3, 18, 19, 17, 8, 1, 4, 13, 11, 5, 6], [1, 16, 0, 11, 17, 20, 21, 8, 15, 3, 4, 19, 10, 18, 9, 2, 5, 14, 12, 13, 6, 7], [1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩
    (k := 22) (p := 10) (q := 11) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 8) (iWr := 1) (LWr := 5) (by decide)
private theorem exists_small_10_12 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 20, 21, 22, 23], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 7, 13, 23, 14, 16, 19, 11, 0, 15, 5, 22, 6, 21, 1, 3, 8, 4, 9, 20, 18, 12, 10, 2], [8, 14, 23, 15, 17, 10, 12, 1, 16, 18, 22, 7, 21, 2, 4, 9, 5, 0, 20, 6, 19, 13, 11, 3], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩
    (k := 24) (p := 10) (q := 12) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 3) (iWr := 0) (LWr := 11) (by decide)
private theorem exists_small_10_13 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 20, 21, 22, 23, 24, 25], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[4, 17, 24, 22, 8, 9, 5, 23, 15, 3, 12, 14, 25, 19, 13, 10, 7, 21, 0, 20, 18, 16, 2, 6, 1, 11], [18, 24, 22, 9, 0, 6, 23, 16, 4, 5, 15, 25, 10, 14, 11, 8, 21, 1, 20, 13, 19, 17, 3, 7, 2, 12], [1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 26) (p := 10) (q := 13) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 12) (iWr := 4) (LWr := 2) (by decide)
private theorem exists_small_10_14 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 40, 41], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[31, 13, 15, 24, 20, 35, 34, 25, 10, 27, 32, 7, 28, 40, 0, 26, 1, 30, 39, 33, 23, 3, 38, 41, 29, 2, 6, 14, 8, 11, 17, 16, 9, 19, 18, 5, 4, 37, 36, 21, 12, 22], [14, 16, 25, 21, 36, 35, 26, 11, 28, 32, 8, 29, 40, 1, 27, 2, 31, 30, 34, 33, 4, 39, 41, 20, 3, 7, 15, 9, 12, 24, 17, 0, 10, 19, 6, 5, 38, 37, 22, 18, 13, 23], [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 10) (q := 14) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 3) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_10_15 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[25, 29, 6, 2, 28, 19, 8, 1, 10, 5, 4, 7, 15, 21, 26, 14, 11, 20, 23, 18, 0, 16, 12, 24, 17, 22, 9, 13, 27, 3], [20, 7, 3, 29, 10, 9, 2, 11, 6, 26, 8, 16, 22, 27, 15, 12, 21, 24, 19, 5, 17, 13, 25, 18, 23, 0, 14, 28, 4, 1], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 10) (q := 15) (x1 := 0) (x2 := 0) (c0 := 10) (j2 := 9) (iWr := 1) (LWr := 1) (by decide)
private theorem exists_small_10_16 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 30, 31], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[20, 10, 1, 2, 29, 26, 28, 11, 7, 8, 17, 0, 6, 12, 31, 14, 15, 23, 19, 22, 3, 9, 21, 18, 16, 30, 25, 4, 27, 5, 24, 13], [11, 2, 3, 20, 27, 29, 12, 8, 9, 21, 1, 7, 13, 31, 15, 16, 24, 10, 23, 18, 0, 22, 19, 17, 30, 26, 5, 28, 6, 4, 25, 14], [0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 32) (p := 10) (q := 16) (x1 := 0) (x2 := 0) (c0 := 12) (j2 := 4) (iWr := 2) (LWr := 2) (by decide)
private theorem exists_small_10_17 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .b, .ia, .ia, .b, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 30, 31, 32, 33], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 18, 3, 6, 1, 4, 25, 2, 7, 13, 31, 30, 11, 12, 8, 9, 24, 16, 17, 0, 29, 20, 21, 22, 23, 15, 5, 33, 27, 32, 10, 19, 28, 26], [19, 4, 7, 2, 5, 26, 3, 8, 14, 15, 30, 12, 13, 9, 0, 25, 17, 18, 1, 31, 21, 22, 23, 24, 16, 6, 33, 28, 32, 20, 11, 10, 29, 27], [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 10) (q := 17) (x1 := 0) (x2 := 0) (c0 := 4) (j2 := 1) (iWr := 0) (LWr := 16) (by decide)
private theorem exists_small_10_18 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 30, 31, 32, 33, 34, 35], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[20, 22, 26, 33, 3, 4, 5, 6, 7, 18, 30, 32, 31, 24, 27, 29, 21, 16, 23, 8, 14, 9, 15, 0, 17, 12, 34, 1, 13, 35, 19, 11, 10, 2, 25, 28], [23, 27, 33, 4, 5, 6, 7, 8, 19, 21, 32, 31, 25, 28, 20, 22, 17, 24, 9, 30, 0, 16, 1, 18, 13, 34, 2, 14, 35, 15, 10, 12, 11, 3, 26, 29], [0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 10) (q := 18) (x1 := 0) (x2 := 0) (c0 := 19) (j2 := 8) (iWr := 0) (LWr := 19) (by decide)
private theorem exists_small_10_19 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 30, 31, 32, 33, 34, 35, 36, 37], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 32, 17, 36, 25, 7, 33, 27, 4, 23, 20, 21, 22, 34, 37, 9, 29, 31, 1, 35, 15, 19, 10, 11, 8, 26, 3, 24, 6, 30, 28, 16, 0, 5, 12, 18, 2, 13], [32, 18, 36, 26, 8, 33, 28, 5, 24, 15, 22, 23, 34, 37, 0, 20, 31, 2, 35, 21, 10, 11, 12, 9, 27, 4, 25, 7, 30, 16, 29, 17, 1, 6, 13, 19, 3, 14], [0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 10) (q := 19) (x1 := 0) (x2 := 0) (c0 := 18) (j2 := 13) (iWr := 1) (LWr := 12) (by decide)
private theorem exists_small_10_20 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 0, 1, 33, 3, 27, 22, 11, 26, 8, 39, 20, 6, 36, 9, 24, 21, 23, 17, 32, 34, 10, 15, 5, 16, 14, 31, 7, 4, 28, 19, 37, 25, 18, 2, 29, 35, 12, 30, 38], [1, 2, 34, 4, 28, 23, 12, 27, 9, 14, 21, 7, 37, 0, 25, 22, 24, 18, 33, 30, 11, 16, 6, 17, 15, 32, 8, 5, 29, 35, 38, 26, 19, 3, 20, 36, 13, 31, 39, 10], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 10) (q := 20) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 11) (iWr := 3) (LWr := 3) (by decide)
private theorem exists_small_10_21 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 40, 41], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[10, 0, 34, 30, 27, 17, 8, 29, 33, 5, 38, 9, 31, 23, 39, 14, 35, 41, 4, 18, 6, 26, 40, 22, 12, 24, 36, 20, 3, 32, 13, 2, 11, 28, 7, 1, 15, 25, 37, 19, 21, 16], [1, 35, 31, 28, 18, 9, 20, 34, 6, 11, 0, 32, 24, 30, 15, 36, 41, 5, 19, 39, 27, 40, 23, 13, 25, 37, 21, 4, 33, 7, 3, 12, 29, 8, 2, 16, 26, 38, 10, 14, 22, 17], [0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 10) (q := 21) (x1 := 0) (x2 := 0) (c0 := 18) (j2 := 8) (iWr := 0) (LWr := 9) (by decide)
private theorem exists_small_10_22 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 40, 41, 42, 43], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 0, 40, 43, 3, 36, 22, 10, 21, 24, 30, 6, 11, 29, 13, 14, 9, 42, 25, 18, 12, 41, 7, 5, 31, 8, 17, 33, 35, 32, 34, 19, 23, 28, 26, 39, 27, 4, 37, 38, 1, 20, 16, 2], [1, 40, 43, 4, 37, 23, 11, 22, 25, 16, 7, 12, 20, 14, 15, 0, 42, 26, 19, 31, 41, 8, 6, 32, 9, 18, 34, 36, 33, 13, 10, 24, 29, 27, 30, 28, 5, 38, 39, 35, 2, 21, 17, 3], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 44) (p := 10) (q := 22) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 6) (iWr := 2) (LWr := 13) (by decide)
private theorem exists_small_10_23 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 40, 41, 42, 43, 44, 45], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[21, 41, 38, 28, 6, 39, 43, 3, 20, 13, 14, 33, 26, 45, 8, 19, 15, 36, 22, 35, 24, 7, 9, 17, 42, 29, 32, 11, 44, 2, 4, 40, 37, 25, 10, 34, 18, 16, 31, 1, 30, 0, 23, 5, 27, 12], [41, 39, 29, 7, 30, 43, 4, 21, 14, 22, 34, 27, 45, 9, 10, 16, 37, 23, 36, 15, 8, 0, 18, 42, 20, 33, 12, 44, 3, 25, 40, 38, 26, 11, 35, 19, 17, 32, 2, 5, 31, 1, 24, 6, 28, 13], [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 10) (q := 23) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 1) (iWr := 14) (LWr := 1) (by decide)
private theorem exists_small_10_24 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 24 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 40, 41, 42, 43, 44, 45, 46, 47], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[12, 10, 3, 19, 1, 14, 20, 6, 7, 8, 2, 0, 13, 9, 11, 4, 30, 16, 17, 18, 40, 42, 44, 46, 25, 26, 27, 28, 29, 5, 41, 43, 45, 47, 35, 36, 37, 38, 39, 15, 21, 31, 22, 32, 23, 33, 24, 34], [11, 4, 10, 2, 15, 29, 7, 8, 9, 13, 1, 14, 0, 12, 5, 39, 17, 18, 19, 3, 6, 40, 42, 44, 46, 24, 25, 26, 27, 28, 16, 41, 43, 45, 47, 34, 35, 36, 37, 38, 20, 30, 21, 31, 22, 32, 23, 33], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 48) (p := 10) (q := 24) (x1 := 0) (x2 := 0) (c0 := 11) (j2 := 22) (iWr := 4) (LWr := 1) (by decide)
set_option maxRecDepth 4096 in
private theorem exists_small_10_25 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 25 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[34, 0, 1, 10, 6, 4, 25, 3, 26, 47, 19, 2, 16, 43, 15, 29, 13, 11, 44, 18, 14, 39, 21, 22, 40, 24, 5, 7, 38, 45, 20, 30, 48, 32, 33, 9, 35, 36, 41, 27, 49, 23, 37, 42, 12, 17, 28, 46, 8, 31], [1, 2, 11, 7, 5, 26, 4, 27, 48, 35, 3, 17, 44, 16, 20, 14, 12, 45, 19, 10, 30, 22, 23, 41, 25, 6, 8, 39, 46, 15, 31, 49, 33, 34, 0, 36, 37, 42, 28, 21, 24, 38, 43, 13, 18, 29, 47, 9, 32, 40], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 50) (p := 10) (q := 25) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 22) (iWr := 0) (LWr := 35) (by decide)
private theorem exists_small_10_26 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 26 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 50, 51], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[28, 14, 18, 51, 42, 25, 5, 38, 30, 43, 19, 10, 34, 23, 48, 0, 31, 24, 27, 1, 46, 35, 36, 50, 12, 16, 4, 26, 17, 9, 47, 7, 15, 37, 33, 11, 20, 21, 32, 6, 44, 45, 41, 3, 8, 49, 40, 29, 39, 13, 22, 2], [15, 19, 51, 43, 26, 6, 39, 31, 44, 29, 11, 35, 24, 49, 1, 32, 25, 28, 2, 10, 36, 37, 50, 13, 17, 5, 27, 18, 0, 47, 8, 16, 38, 34, 12, 21, 22, 33, 7, 48, 46, 42, 4, 9, 40, 41, 20, 30, 14, 45, 23, 3], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 52) (p := 10) (q := 26) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 12) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_10_27 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 27 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 50, 51, 52, 53], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[32, 37, 49, 19, 24, 44, 45, 42, 35, 30, 2, 31, 41, 20, 23, 46, 51, 16, 26, 18, 25, 12, 47, 40, 13, 3, 29, 17, 33, 28, 34, 8, 10, 9, 27, 39, 7, 53, 0, 38, 1, 22, 11, 6, 52, 4, 5, 14, 21, 50, 48, 15, 43, 36], [38, 40, 10, 25, 45, 46, 43, 36, 31, 33, 32, 42, 21, 24, 47, 51, 17, 27, 19, 3, 13, 48, 41, 14, 4, 20, 18, 34, 29, 26, 9, 11, 0, 28, 30, 8, 53, 1, 39, 35, 23, 12, 7, 52, 5, 6, 15, 22, 50, 2, 49, 16, 44, 37], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 54) (p := 10) (q := 27) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 2) (iWr := 18) (LWr := 2) (by decide)
private theorem exists_small_10_28 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 28 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 50, 51, 52, 53, 54, 55], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[54, 32, 52, 55, 36, 25, 5, 44, 24, 51, 12, 14, 35, 19, 34, 10, 20, 26, 31, 37, 50, 15, 23, 48, 21, 7, 4, 16, 40, 46, 41, 53, 17, 0, 33, 13, 11, 3, 18, 43, 42, 27, 39, 49, 38, 6, 47, 28, 45, 22, 29, 8, 1, 30, 9, 2], [33, 52, 55, 37, 26, 6, 45, 25, 51, 54, 15, 36, 10, 35, 11, 21, 27, 32, 38, 13, 16, 24, 49, 22, 8, 5, 17, 41, 47, 50, 53, 18, 1, 34, 14, 12, 4, 19, 44, 42, 28, 30, 40, 39, 7, 48, 29, 46, 23, 43, 20, 9, 2, 31, 0, 3], [0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 56) (p := 10) (q := 28) (x1 := 0) (x2 := 0) (c0 := 25) (j2 := 27) (iWr := 0) (LWr := 13) (by decide)
private theorem exists_small_10_29 : Nonempty (InfiniteChiralPolyhedron (.fin 10 (by omega)) (.fin 29 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 31, 32, 33, 34, 35, 36, 37, 38, 39, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 40, 50, 51, 52, 53, 54, 55, 56, 57], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 10, 11, 12, 13, 14, 15, 16, 17, 18, 29, 20, 21, 22, 23, 24, 25, 26, 27, 28, 39, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 56, 8, 16, 23, 41, 36, 47, 42, 1, 34, 21, 15, 22, 25, 57, 11, 2, 9, 51, 32, 50, 10, 12, 3, 24, 13, 40, 33, 46, 39, 35, 53, 29, 27, 19, 30, 5, 43, 55, 52, 26, 4, 7, 37, 44, 54, 28, 6, 48, 20, 18, 49, 31, 45, 38, 0, 14], [56, 9, 17, 24, 42, 37, 48, 43, 2, 18, 22, 16, 23, 26, 57, 12, 3, 0, 51, 35, 50, 11, 13, 4, 25, 14, 41, 34, 47, 33, 36, 53, 20, 28, 10, 31, 6, 44, 55, 30, 27, 5, 8, 38, 45, 54, 29, 7, 49, 52, 21, 19, 40, 32, 46, 39, 1, 15], [0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 58) (p := 10) (q := 29) (x1 := 0) (x2 := 0) (c0 := 42) (j2 := 28) (iWr := 1) (LWr := 10) (by decide)
private theorem exists_small_11_12 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 12 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 22, 23], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[19, 5, 15, 2, 16, 9, 0, 6, 22, 14, 4, 21, 11, 12, 13, 8, 1, 3, 17, 23, 10, 20, 7, 18], [6, 16, 3, 17, 10, 1, 7, 22, 15, 5, 20, 12, 13, 14, 9, 2, 4, 18, 23, 0, 21, 11, 8, 19], [1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]⟩
    (k := 24) (p := 11) (q := 12) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 11) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_11_13 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 13 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 22, 23, 24, 25], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[11, 15, 4, 21, 24, 1, 25, 13, 20, 8, 14, 2, 10, 18, 6, 9, 0, 16, 23, 12, 22, 7, 19, 17, 3, 5], [16, 5, 11, 24, 2, 25, 14, 21, 9, 15, 12, 0, 19, 7, 10, 1, 17, 23, 13, 22, 8, 3, 20, 18, 4, 6], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 26) (p := 11) (q := 13) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 12) (iWr := 2) (LWr := 3) (by decide)
private theorem exists_small_11_14 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 14 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 22, 23, 24, 25, 26, 27], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[12, 0, 27, 20, 3, 16, 11, 6, 24, 17, 21, 9, 5, 10, 13, 23, 22, 4, 8, 26, 25, 2, 15, 14, 7, 19, 18, 1], [1, 27, 21, 4, 17, 12, 7, 24, 18, 11, 13, 6, 0, 14, 23, 22, 5, 9, 26, 25, 3, 10, 16, 15, 8, 20, 19, 2], [0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩
    (k := 28) (p := 11) (q := 14) (x1 := 0) (x2 := 0) (c0 := 17) (j2 := 2) (iWr := 5) (LWr := 4) (by decide)
private theorem exists_small_11_15 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 22, 23, 24, 25, 26, 27, 28, 29], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[28, 5, 16, 26, 22, 27, 0, 6, 29, 13, 19, 18, 24, 15, 8, 25, 12, 1, 23, 21, 9, 20, 3, 17, 11, 14, 2, 4, 10, 7], [6, 17, 26, 22, 27, 1, 7, 29, 14, 20, 28, 24, 16, 9, 25, 13, 2, 23, 11, 10, 21, 19, 4, 18, 12, 15, 3, 5, 0, 8], [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 11) (q := 15) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 4) (iWr := 0) (LWr := 8) (by decide)
private theorem exists_small_11_16 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45, 46, 47], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[2, 1, 0, 10, 39, 22, 6, 5, 36, 23, 44, 19, 47, 18, 27, 16, 40, 14, 45, 12, 21, 38, 28, 4, 8, 33, 26, 25, 13, 32, 31, 43, 29, 30, 24, 35, 34, 7, 42, 20, 3, 15, 46, 37, 9, 17, 41, 11], [2, 1, 0, 40, 23, 7, 6, 37, 24, 44, 3, 47, 19, 28, 17, 41, 15, 45, 13, 11, 39, 20, 5, 9, 34, 27, 26, 14, 22, 32, 33, 30, 29, 25, 36, 35, 8, 43, 21, 4, 16, 46, 38, 31, 10, 18, 42, 12], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 48) (p := 11) (q := 16) (x1 := 0) (x2 := 3) (c0 := 17) (j2 := 10) (iWr := 0) (LWr := 4) (by decide)
private theorem exists_small_11_17 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 33], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[11, 29, 20, 4, 21, 2, 25, 12, 32, 19, 14, 3, 10, 6, 15, 9, 13, 26, 17, 18, 8, 1, 7, 27, 30, 33, 5, 16, 22, 31, 0, 23, 28, 24], [30, 21, 5, 11, 3, 26, 13, 22, 20, 15, 12, 0, 7, 16, 10, 14, 27, 18, 19, 9, 2, 4, 28, 31, 33, 6, 17, 23, 32, 1, 24, 29, 8, 25], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 11) (q := 17) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 4) (iWr := 2) (LWr := 4) (by decide)
private theorem exists_small_11_18 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 33, 34, 35], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[24, 31, 1, 2, 34, 22, 29, 6, 33, 20, 23, 13, 19, 35, 21, 27, 15, 16, 17, 18, 11, 8, 32, 4, 9, 10, 28, 30, 14, 25, 5, 26, 0, 7, 3, 12], [32, 2, 3, 34, 23, 30, 7, 33, 21, 24, 25, 20, 35, 11, 28, 16, 17, 18, 19, 12, 9, 14, 5, 10, 0, 29, 31, 15, 26, 6, 27, 1, 22, 8, 4, 13], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]⟩
    (k := 36) (p := 11) (q := 18) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 17) (iWr := 0) (LWr := 24) (by decide)
private theorem exists_small_11_19 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 33, 34, 35, 36, 37], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 29, 7, 14, 19, 24, 16, 12, 1, 11, 25, 28, 8, 6, 22, 2, 10, 5, 27, 35, 3, 36, 32, 13, 33, 4, 9, 26, 17, 21, 0, 34, 37, 23, 30, 18, 20, 31], [30, 8, 15, 20, 25, 17, 13, 2, 12, 26, 16, 9, 7, 23, 3, 0, 6, 28, 35, 4, 36, 29, 14, 33, 5, 10, 27, 18, 11, 1, 34, 37, 22, 24, 31, 19, 21, 32], [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 11) (q := 19) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 10) (iWr := 0) (LWr := 13) (by decide)
private theorem exists_small_11_20 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 33, 34, 35, 36, 37, 38, 39], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[28, 22, 29, 33, 3, 36, 14, 6, 19, 20, 23, 34, 11, 38, 13, 5, 15, 16, 17, 31, 7, 8, 25, 0, 9, 39, 32, 37, 35, 10, 1, 30, 18, 2, 21, 27, 4, 26, 12, 24], [23, 30, 33, 4, 36, 15, 7, 20, 21, 24, 29, 12, 38, 14, 6, 16, 17, 18, 32, 8, 9, 34, 1, 10, 39, 22, 37, 35, 0, 2, 31, 19, 26, 3, 11, 28, 5, 27, 13, 25], [0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 11) (q := 20) (x1 := 0) (x2 := 0) (c0 := 23) (j2 := 17) (iWr := 24) (LWr := 3) (by decide)
private theorem exists_small_11_21 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 33, 34, 35, 36, 37, 38, 39, 40, 41], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[25, 0, 7, 39, 17, 33, 38, 15, 1, 14, 36, 21, 37, 40, 29, 8, 6, 18, 3, 16, 32, 35, 19, 26, 34, 31, 10, 22, 30, 41, 13, 27, 24, 4, 23, 20, 9, 11, 5, 2, 12, 28], [1, 8, 39, 18, 33, 38, 16, 2, 15, 36, 26, 37, 40, 30, 9, 7, 19, 4, 17, 22, 35, 11, 27, 34, 32, 0, 23, 31, 41, 14, 28, 25, 20, 5, 24, 21, 10, 12, 6, 3, 13, 29], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 11) (q := 21) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 18) (iWr := 7) (LWr := 7) (by decide)
private theorem exists_small_11_22 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[10, 42, 16, 4, 17, 2, 14, 35, 19, 31, 37, 22, 28, 36, 40, 5, 23, 1, 3, 43, 7, 39, 32, 21, 15, 30, 25, 38, 41, 11, 33, 24, 8, 18, 29, 34, 6, 12, 9, 26, 20, 13, 27, 0], [43, 17, 5, 18, 3, 15, 36, 20, 32, 38, 0, 29, 37, 41, 6, 24, 2, 4, 33, 8, 40, 23, 11, 16, 31, 26, 39, 42, 12, 34, 25, 9, 22, 30, 35, 7, 13, 10, 27, 21, 14, 28, 1, 19], [0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩
    (k := 44) (p := 11) (q := 22) (x1 := 0) (x2 := 0) (c0 := 15) (j2 := 15) (iWr := 11) (LWr := 1) (by decide)
private theorem exists_small_11_23 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 23, 7, 21, 15, 33, 5, 6, 1, 25, 45, 2, 28, 37, 13, 10, 3, 19, 17, 35, 16, 29, 32, 22, 0, 24, 8, 43, 39, 11, 20, 30, 38, 26, 4, 42, 18, 44, 12, 31, 27, 40, 41, 34, 36, 9], [24, 8, 11, 16, 34, 6, 7, 2, 26, 45, 15, 29, 38, 14, 0, 4, 20, 18, 36, 17, 30, 3, 23, 1, 25, 9, 33, 40, 12, 21, 31, 39, 22, 5, 43, 19, 44, 13, 32, 28, 41, 42, 35, 27, 37, 10], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 11) (q := 23) (x1 := 0) (x2 := 0) (c0 := 16) (j2 := 12) (iWr := 17) (LWr := 2) (by decide)
set_option maxRecDepth 4096 in
private theorem exists_small_11_24 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 24 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45, 46, 47], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[46, 43, 33, 25, 5, 8, 3, 35, 19, 4, 40, 28, 38, 15, 30, 32, 12, 24, 36, 47, 7, 26, 14, 34, 45, 16, 2, 20, 37, 21, 42, 13, 39, 0, 1, 22, 6, 17, 27, 11, 31, 9, 44, 29, 41, 23, 10, 18], [33, 34, 26, 6, 9, 4, 36, 20, 5, 41, 46, 39, 16, 31, 22, 13, 25, 37, 47, 8, 27, 29, 35, 45, 17, 3, 21, 38, 11, 43, 14, 40, 15, 2, 23, 7, 18, 28, 12, 32, 10, 44, 30, 1, 42, 24, 0, 19], [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩
    (k := 48) (p := 11) (q := 24) (x1 := 0) (x2 := 0) (c0 := 26) (j2 := 5) (iWr := 0) (LWr := 14) (by decide)
private theorem exists_small_11_25 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 25 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45, 46, 47, 48, 49], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[27, 0, 11, 26, 16, 49, 45, 36, 21, 8, 22, 7, 1, 34, 24, 14, 48, 3, 44, 18, 37, 35, 38, 9, 23, 13, 40, 2, 10, 31, 46, 33, 28, 47, 30, 12, 20, 6, 19, 32, 41, 25, 39, 42, 17, 5, 29, 43, 15, 4], [1, 12, 27, 17, 49, 45, 37, 11, 9, 23, 28, 2, 35, 25, 15, 48, 4, 44, 19, 38, 36, 8, 10, 24, 14, 41, 3, 0, 32, 46, 34, 29, 39, 31, 13, 21, 7, 20, 22, 42, 26, 40, 43, 47, 18, 6, 30, 33, 16, 5], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 50) (p := 11) (q := 25) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 1) (iWr := 2) (LWr := 2) (by decide)
private theorem exists_small_11_26 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 26 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45, 46, 47, 48, 49, 50, 51], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 11, 3, 21, 1, 15, 22, 6, 7, 8, 9, 2, 0, 14, 10, 12, 4, 33, 17, 18, 19, 20, 44, 46, 48, 50, 27, 28, 29, 30, 31, 32, 5, 45, 47, 49, 51, 38, 39, 40, 41, 42, 43, 16, 23, 34, 24, 35, 25, 36, 26, 37], [12, 4, 11, 2, 16, 32, 7, 8, 9, 10, 14, 1, 15, 0, 13, 5, 43, 18, 19, 20, 21, 3, 6, 44, 46, 48, 50, 26, 27, 28, 29, 30, 31, 17, 45, 47, 49, 51, 37, 38, 39, 40, 41, 42, 22, 33, 23, 34, 24, 35, 25, 36], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 52) (p := 11) (q := 26) (x1 := 0) (x2 := 0) (c0 := 12) (j2 := 24) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_11_27 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 27 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 11, 3, 21, 1, 15, 22, 6, 7, 8, 9, 2, 0, 14, 10, 12, 4, 33, 17, 18, 19, 20, 44, 46, 48, 50, 52, 28, 29, 30, 31, 32, 5, 45, 47, 49, 51, 53, 39, 40, 41, 42, 43, 16, 23, 34, 24, 35, 25, 36, 26, 37, 27, 38], [12, 4, 11, 2, 16, 32, 7, 8, 9, 10, 14, 1, 15, 0, 13, 5, 43, 18, 19, 20, 21, 3, 6, 44, 46, 48, 50, 52, 27, 28, 29, 30, 31, 17, 45, 47, 49, 51, 53, 38, 39, 40, 41, 42, 22, 33, 23, 34, 24, 35, 25, 36, 26, 37], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 54) (p := 11) (q := 27) (x1 := 0) (x2 := 0) (c0 := 12) (j2 := 25) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_11_28 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 28 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 44, 55], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 54, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[35, 6, 44, 16, 49, 41, 5, 0, 38, 8, 9, 37, 26, 48, 55, 45, 31, 2, 47, 18, 19, 53, 32, 42, 23, 43, 25, 11, 27, 28, 46, 33, 15, 24, 30, 51, 10, 36, 21, 7, 39, 40, 4, 22, 54, 1, 14, 29, 17, 12, 3, 50, 34, 52, 20, 13], [7, 45, 17, 50, 42, 6, 1, 39, 9, 10, 36, 27, 49, 55, 46, 32, 3, 48, 19, 20, 54, 38, 43, 24, 33, 26, 12, 28, 29, 47, 34, 16, 22, 31, 52, 0, 37, 11, 8, 40, 41, 5, 23, 25, 2, 15, 30, 18, 13, 4, 51, 35, 53, 21, 44, 14], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 56) (p := 11) (q := 28) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 20) (iWr := 1) (LWr := 1) (by decide)
set_option maxRecDepth 4096 in
private theorem exists_small_11_29 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 29 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 44, 55, 56, 57], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 54, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[56, 20, 5, 55, 12, 54, 1, 14, 24, 39, 35, 18, 47, 3, 45, 6, 43, 49, 53, 21, 41, 0, 32, 46, 52, 7, 34, 30, 44, 37, 29, 26, 42, 15, 38, 25, 9, 50, 28, 33, 8, 48, 19, 31, 4, 27, 13, 22, 11, 40, 16, 36, 57, 23, 17, 2, 10, 51], [21, 6, 55, 13, 44, 2, 15, 25, 40, 36, 56, 48, 4, 46, 7, 33, 50, 54, 11, 42, 1, 19, 47, 53, 8, 35, 31, 45, 38, 30, 27, 43, 22, 39, 26, 10, 51, 29, 34, 9, 49, 20, 32, 16, 28, 14, 23, 12, 41, 17, 37, 57, 24, 18, 5, 3, 0, 52], [0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 58) (p := 11) (q := 29) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 20) (iWr := 14) (LWr := 2) (by decide)
private theorem exists_small_11_30 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 30 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[13, 11, 3, 21, 1, 15, 22, 6, 7, 8, 9, 2, 0, 14, 10, 12, 4, 33, 17, 18, 19, 20, 44, 46, 48, 50, 52, 54, 56, 58, 31, 32, 5, 45, 47, 49, 51, 53, 55, 57, 59, 42, 43, 16, 23, 34, 24, 35, 25, 36, 26, 37, 27, 38, 28, 39, 29, 40, 30, 41], [12, 4, 11, 2, 16, 32, 7, 8, 9, 10, 14, 1, 15, 0, 13, 5, 43, 18, 19, 20, 21, 3, 6, 44, 46, 48, 50, 52, 54, 56, 58, 30, 31, 17, 45, 47, 49, 51, 53, 55, 57, 59, 41, 42, 22, 33, 23, 34, 24, 35, 25, 36, 26, 37, 27, 38, 28, 39, 29, 40], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 60) (p := 11) (q := 30) (x1 := 0) (x2 := 0) (c0 := 12) (j2 := 28) (iWr := 4) (LWr := 1) (by decide)
set_option maxRecDepth 4096 in
private theorem exists_small_11_31 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 31 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 44, 55, 56, 57, 58, 59, 60, 61], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 54, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 57, 12, 4, 34, 2, 50, 17, 18, 48, 9, 55, 43, 1, 46, 59, 10, 16, 6, 7, 49, 29, 26, 22, 45, 41, 51, 32, 56, 61, 20, 42, 31, 11, 38, 3, 53, 36, 37, 33, 58, 60, 24, 30, 54, 44, 23, 13, 47, 8, 19, 5, 25, 52, 35, 21, 27, 0, 39, 14, 40, 28], [57, 13, 5, 35, 3, 51, 18, 19, 49, 10, 16, 33, 2, 47, 59, 0, 17, 7, 8, 50, 30, 55, 23, 46, 42, 52, 22, 56, 61, 21, 43, 32, 27, 39, 4, 54, 37, 38, 34, 58, 60, 25, 31, 12, 45, 24, 14, 48, 9, 20, 6, 26, 53, 36, 44, 11, 28, 1, 40, 15, 41, 29], [0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 62) (p := 11) (q := 31) (x1 := 0) (x2 := 0) (c0 := 5) (j2 := 2) (iWr := 0) (LWr := 16) (by decide)
private theorem exists_small_11_32 : Nonempty (InfiniteChiralPolyhedron (.fin 11 (by omega)) (.fin 32 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 33, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 44, 55, 56, 57, 58, 59, 60, 61, 62, 63], [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 43, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 54, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[46, 0, 28, 37, 58, 34, 51, 44, 7, 61, 29, 22, 36, 33, 13, 17, 35, 55, 14, 60, 19, 56, 59, 21, 45, 63, 52, 57, 47, 1, 9, 43, 53, 30, 12, 4, 15, 11, 2, 40, 41, 38, 39, 48, 50, 6, 23, 10, 27, 42, 62, 54, 5, 25, 31, 16, 20, 26, 3, 32, 18, 8, 49, 24], [1, 29, 38, 58, 35, 52, 45, 8, 61, 30, 47, 37, 34, 14, 18, 36, 55, 15, 60, 20, 56, 23, 11, 46, 63, 53, 57, 48, 2, 10, 33, 54, 59, 13, 5, 16, 12, 3, 41, 42, 39, 40, 49, 31, 7, 24, 0, 28, 43, 62, 44, 6, 26, 32, 51, 17, 21, 27, 4, 22, 19, 9, 50, 25], [0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 64) (p := 11) (q := 32) (x1 := 0) (x2 := 0) (c0 := 38) (j2 := 23) (iWr := 0) (LWr := 3) (by decide)
private theorem exists_small_12_15 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 15 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ia, .b, .a, .ib, .ib, .ia, .b, .b, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 24, 25, 26, 27, 28, 29], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[20, 16, 27, 18, 14, 4, 24, 17, 28, 12, 9, 29, 25, 8, 22, 3, 26, 0, 6, 2, 21, 11, 19, 13, 5, 23, 15, 1, 7, 10], [17, 27, 19, 15, 5, 24, 18, 28, 13, 10, 29, 21, 9, 23, 4, 26, 1, 7, 3, 22, 0, 20, 14, 25, 6, 12, 16, 2, 8, 11], [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 30) (p := 12) (q := 15) (x1 := 0) (x2 := 0) (c0 := 17) (j2 := 14) (iWr := 0) (LWr := 14) (by decide)
private theorem exists_small_12_16 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 16 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 36], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 47, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[11, 27, 28, 29, 22, 17, 10, 34, 20, 26, 38, 5, 30, 16, 46, 19, 42, 12, 4, 44, 14, 7, 21, 3, 31, 40, 37, 8, 0, 1, 2, 23, 35, 32, 33, 6, 45, 39, 25, 9, 36, 24, 41, 15, 43, 18, 47, 13], [28, 29, 30, 23, 18, 11, 35, 21, 27, 39, 6, 0, 17, 47, 20, 43, 13, 5, 45, 15, 8, 22, 4, 31, 41, 38, 9, 1, 2, 3, 12, 24, 33, 34, 7, 32, 40, 26, 10, 37, 25, 42, 16, 44, 19, 36, 14, 46], [0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 48) (p := 12) (q := 16) (x1 := 0) (x2 := 1) (c0 := 21) (j2 := 14) (iWr := 2) (LWr := 5) (by decide)
private theorem exists_small_12_17 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 12, 3, 23, 1, 16, 24, 26, 28, 30, 32, 10, 2, 0, 15, 11, 13, 4, 25, 27, 29, 31, 33, 22, 5, 17, 6, 18, 7, 19, 8, 20, 9, 21], [13, 4, 12, 2, 17, 24, 26, 28, 30, 32, 11, 15, 1, 16, 0, 14, 5, 25, 27, 29, 31, 33, 23, 3, 6, 18, 7, 19, 8, 20, 9, 21, 10, 22], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 12) (q := 17) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 15) (iWr := 0) (LWr := 15) (by decide)
private theorem exists_small_12_18 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .a, .ib, .a, .ib, .a, .ib, .ib, .ib, .a, .ib] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[21, 25, 29, 12, 8, 18, 13, 34, 28, 3, 26, 33, 31, 2, 5, 14, 15, 19, 17, 4, 16, 22, 11, 20, 35, 24, 0, 9, 27, 7, 1, 32, 23, 30, 10, 6], [26, 30, 13, 9, 19, 14, 35, 29, 4, 27, 34, 22, 3, 6, 15, 16, 20, 18, 5, 17, 23, 0, 21, 32, 25, 1, 10, 28, 8, 2, 33, 12, 31, 11, 7, 24], [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 12) (q := 18) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 17) (iWr := 0) (LWr := 35) (by decide)
private theorem exists_small_12_19 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 36, 37], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[1, 10, 11, 22, 3, 29, 31, 28, 33, 36, 9, 0, 23, 27, 13, 32, 20, 16, 35, 21, 37, 15, 18, 2, 17, 34, 25, 26, 12, 6, 4, 30, 5, 14, 7, 24, 8, 19], [11, 0, 23, 4, 30, 32, 29, 34, 36, 10, 1, 2, 28, 14, 33, 21, 17, 24, 22, 37, 16, 19, 3, 12, 35, 26, 27, 13, 7, 5, 31, 6, 15, 8, 25, 18, 9, 20], [0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 12) (q := 19) (x1 := 0) (x2 := 0) (c0 := 23) (j2 := 16) (iWr := 0) (LWr := 16) (by decide)
private theorem exists_small_12_20 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 36, 37, 38, 39], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[6, 38, 29, 5, 32, 22, 2, 11, 7, 37, 26, 28, 23, 16, 30, 39, 24, 12, 17, 20, 35, 18, 21, 4, 19, 15, 27, 9, 25, 10, 1, 13, 31, 3, 36, 34, 33, 8, 0, 14], [38, 30, 6, 33, 23, 3, 0, 8, 37, 27, 29, 7, 17, 31, 39, 25, 13, 18, 21, 24, 19, 22, 5, 12, 16, 28, 10, 26, 11, 2, 14, 32, 4, 36, 35, 20, 34, 9, 1, 15], [0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 12) (q := 20) (x1 := 0) (x2 := 0) (c0 := 6) (j2 := 15) (iWr := 4) (LWr := 2) (by decide)
private theorem exists_small_12_21 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 36, 37, 38, 39, 40, 41], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[33, 37, 40, 21, 15, 17, 13, 34, 14, 23, 36, 20, 8, 27, 5, 7, 3, 31, 4, 25, 38, 10, 2, 24, 41, 22, 18, 28, 12, 26, 39, 32, 16, 30, 11, 6, 9, 0, 19, 29, 1, 35], [37, 40, 22, 16, 18, 14, 35, 15, 12, 36, 21, 34, 28, 6, 8, 4, 32, 5, 26, 38, 11, 3, 25, 9, 23, 19, 29, 13, 27, 39, 33, 17, 31, 0, 7, 41, 10, 1, 20, 30, 2, 24], [0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 12) (q := 21) (x1 := 0) (x2 := 0) (c0 := 16) (j2 := 1) (iWr := 0) (LWr := 9) (by decide)
private theorem exists_small_12_22 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 36, 37, 38, 39, 40, 41, 42, 43], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 12, 3, 23, 1, 16, 5, 35, 19, 8, 9, 10, 2, 0, 15, 11, 13, 4, 17, 29, 7, 20, 21, 22, 6, 36, 37, 38, 39, 28, 18, 40, 41, 42, 43, 34, 24, 25, 26, 27, 30, 31, 32, 33], [13, 4, 12, 2, 17, 6, 24, 20, 9, 10, 11, 15, 1, 16, 0, 14, 5, 18, 30, 8, 21, 22, 23, 3, 36, 37, 38, 39, 29, 19, 40, 41, 42, 43, 35, 7, 25, 26, 27, 28, 31, 32, 33, 34], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 44) (p := 12) (q := 22) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 20) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_12_23 : Nonempty (InfiniteChiralPolyhedron (.fin 12 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 12, 3, 23, 1, 16, 5, 35, 19, 8, 9, 10, 2, 0, 15, 11, 13, 4, 17, 29, 7, 20, 21, 22, 6, 36, 37, 38, 39, 40, 18, 41, 42, 43, 44, 45, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34], [13, 4, 12, 2, 17, 6, 24, 20, 9, 10, 11, 15, 1, 16, 0, 14, 5, 18, 30, 8, 21, 22, 23, 3, 36, 37, 38, 39, 40, 19, 41, 42, 43, 44, 45, 7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 12) (q := 23) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 21) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_13_17 : Nonempty (InfiniteChiralPolyhedron (.fin 13 (by omega)) (.fin 17 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.ib, .ib, .a, .a, .ib, .a] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 13, 26, 27, 28, 29, 30, 31, 32, 33], [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[14, 26, 8, 18, 19, 15, 32, 28, 17, 1, 9, 23, 29, 30, 31, 12, 4, 24, 7, 2, 3, 33, 27, 22, 10, 16, 0, 21, 6, 11, 25, 13, 5, 20], [26, 9, 19, 20, 16, 32, 28, 18, 2, 10, 24, 29, 15, 31, 0, 5, 25, 8, 3, 4, 33, 27, 23, 11, 17, 30, 1, 22, 7, 12, 13, 14, 6, 21], [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 34) (p := 13) (q := 17) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 8) (iWr := 0) (LWr := 25) (by decide)
private theorem exists_small_13_18 : Nonempty (InfiniteChiralPolyhedron (.fin 13 (by omega)) (.fin 18 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .ia, .b, .ia, .b, .ia, .b, .b, .b, .ia, .b] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 13, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 21, 26, 35, 27, 30, 34, 25, 13, 18, 29, 28, 14, 6, 7, 11, 33, 32, 12, 8, 22, 24, 0, 19, 31, 20, 1, 3, 10, 9, 4, 23, 16, 15, 5, 2], [22, 26, 35, 27, 30, 34, 13, 14, 19, 29, 28, 15, 18, 8, 12, 33, 32, 0, 9, 23, 25, 1, 20, 31, 21, 7, 2, 4, 11, 10, 5, 24, 17, 16, 6, 3], [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 36) (p := 13) (q := 18) (x1 := 0) (x2 := 0) (c0 := 13) (j2 := 11) (iWr := 0) (LWr := 24) (by decide)
private theorem exists_small_13_19 : Nonempty (InfiniteChiralPolyhedron (.fin 13 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 13, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 13, 3, 25, 1, 17, 26, 28, 30, 32, 34, 36, 11, 2, 0, 16, 12, 14, 4, 27, 29, 31, 33, 35, 37, 24, 5, 18, 6, 19, 7, 20, 8, 21, 9, 22, 10, 23], [14, 4, 13, 2, 18, 26, 28, 30, 32, 34, 36, 12, 16, 1, 17, 0, 15, 5, 27, 29, 31, 33, 35, 37, 25, 3, 6, 19, 7, 20, 8, 21, 9, 22, 10, 23, 11, 24], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 13) (q := 19) (x1 := 0) (x2 := 0) (c0 := 14) (j2 := 17) (iWr := 0) (LWr := 17) (by decide)
private theorem exists_small_14_19 : Nonempty (InfiniteChiralPolyhedron (.fin 14 (by omega)) (.fin 19 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 14, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 27, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[15, 0, 36, 8, 19, 7, 14, 31, 4, 2, 29, 24, 18, 32, 30, 5, 13, 22, 17, 11, 3, 37, 28, 16, 35, 10, 33, 34, 21, 9, 27, 6, 12, 25, 26, 23, 1, 20], [1, 36, 9, 20, 8, 15, 31, 5, 3, 29, 25, 19, 32, 16, 6, 0, 23, 18, 12, 4, 37, 28, 17, 35, 11, 33, 34, 30, 22, 10, 14, 7, 13, 26, 27, 24, 2, 21], [1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 38) (p := 14) (q := 19) (x1 := 0) (x2 := 0) (c0 := 0) (j2 := 15) (iWr := 1) (LWr := 7) (by decide)
private theorem exists_small_14_20 : Nonempty (InfiniteChiralPolyhedron (.fin 14 (by omega)) (.fin 20 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 14, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 27, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[16, 14, 3, 27, 1, 18, 28, 30, 32, 34, 36, 38, 11, 12, 2, 0, 17, 13, 15, 4, 29, 31, 33, 35, 37, 39, 25, 26, 5, 19, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24], [15, 4, 14, 2, 19, 28, 30, 32, 34, 36, 38, 12, 13, 17, 1, 18, 0, 16, 5, 29, 31, 33, 35, 37, 39, 26, 27, 3, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24, 11, 25], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 40) (p := 14) (q := 20) (x1 := 0) (x2 := 0) (c0 := 15) (j2 := 18) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_15_21 : Nonempty (InfiniteChiralPolyhedron (.fin 15 (by omega)) (.fin 21 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 15, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 29, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 15, 3, 29, 1, 19, 30, 32, 34, 36, 38, 40, 11, 12, 13, 2, 0, 18, 14, 16, 4, 31, 33, 35, 37, 39, 41, 26, 27, 28, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25], [16, 4, 15, 2, 20, 30, 32, 34, 36, 38, 40, 12, 13, 14, 18, 1, 19, 0, 17, 5, 31, 33, 35, 37, 39, 41, 27, 28, 29, 3, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 42) (p := 15) (q := 21) (x1 := 0) (x2 := 0) (c0 := 16) (j2 := 19) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_15_22 : Nonempty (InfiniteChiralPolyhedron (.fin 15 (by omega)) (.fin 22 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 15, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 29, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[17, 15, 3, 29, 1, 19, 30, 32, 34, 36, 38, 40, 42, 12, 13, 2, 0, 18, 14, 16, 4, 31, 33, 35, 37, 39, 41, 43, 27, 28, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26], [16, 4, 15, 2, 20, 30, 32, 34, 36, 38, 40, 42, 13, 14, 18, 1, 19, 0, 17, 5, 31, 33, 35, 37, 39, 41, 43, 28, 29, 3, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 44) (p := 15) (q := 22) (x1 := 0) (x2 := 0) (c0 := 16) (j2 := 20) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_16_23 : Nonempty (InfiniteChiralPolyhedron (.fin 16 (by omega)) (.fin 23 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 16, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 31, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[18, 16, 3, 31, 1, 20, 32, 34, 36, 38, 40, 42, 44, 12, 13, 14, 2, 0, 19, 15, 17, 4, 33, 35, 37, 39, 41, 43, 45, 28, 29, 30, 5, 21, 6, 22, 7, 23, 8, 24, 9, 25, 10, 26, 11, 27], [17, 4, 16, 2, 21, 32, 34, 36, 38, 40, 42, 44, 13, 14, 15, 19, 1, 20, 0, 18, 5, 33, 35, 37, 39, 41, 43, 45, 29, 30, 31, 3, 6, 22, 7, 23, 8, 24, 9, 25, 10, 26, 11, 27, 12, 28], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 46) (p := 16) (q := 23) (x1 := 0) (x2 := 0) (c0 := 17) (j2 := 21) (iWr := 4) (LWr := 1) (by decide)
private theorem exists_small_17_25 : Nonempty (InfiniteChiralPolyhedron (.fin 17 (by omega)) (.fin 25 (by omega))) :=
  checkFiniteChiral_sound (by omega) (by omega) [.b, .a, .ib, .ia, .b, .b, .a, .ib, .ib, .ia] ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 17, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], [16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 33, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨[19, 17, 3, 33, 1, 21, 34, 36, 38, 40, 42, 44, 46, 48, 13, 14, 15, 2, 0, 20, 16, 18, 4, 35, 37, 39, 41, 43, 45, 47, 49, 30, 31, 32, 5, 22, 6, 23, 7, 24, 8, 25, 9, 26, 10, 27, 11, 28, 12, 29], [18, 4, 17, 2, 22, 34, 36, 38, 40, 42, 44, 46, 48, 14, 15, 16, 20, 1, 21, 0, 19, 5, 35, 37, 39, 41, 43, 45, 47, 49, 31, 32, 33, 3, 6, 23, 7, 24, 8, 25, 9, 26, 10, 27, 11, 28, 12, 29, 13, 30], [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    (k := 50) (p := 17) (q := 25) (x1 := 0) (x2 := 0) (c0 := 18) (j2 := 23) (iWr := 4) (LWr := 1) (by decide)

end FiniteWitnesses

/-! ## Section 6: Complete Resolution of Pellicer (2012), Problem 21 -/

section MainTheorem

/-- Existence of infinite chiral polyhedra of type `{p, ∞}` for ALL `p ≥ 3`. -/
theorem exists_p_infty_all (p : Nat) (hp : p ≥ 3) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) .infty) := by
  by_cases h8 : p ≥ 8
  · exact exists_p_infty_ge_8 p h8
  · if h3 : p = 3 then subst h3; exact exists_p_infty_3
    else if h4 : p = 4 then subst h4; exact exists_p_infty_4
    else if h5 : p = 5 then subst h5; exact exists_p_infty_5
    else if h6 : p = 6 then subst h6; exact exists_p_infty_6
    else if h7 : p = 7 then subst h7; exact exists_p_infty_7
    else omega

/-- Existence of infinite chiral polyhedra of finite hyperbolic type `{p, q}` with `3 ≤ p ≤ q`. -/
theorem exists_finite_ordered (p q : Nat) (hp : p ≥ 3) (hq : q ≥ p) (hhyp : 2 * p + 2 * q < p * q) :
    Nonempty (InfiniteChiralPolyhedron (.fin p hp) (.fin q (by omega))) := by
  by_cases h18 : p ≥ 18
  · exact exists_finite_ge_18 p q h18 hq
  · if hp3 : p = 3 then
      subst hp3
      by_cases hq0 : q ≥ 27
      · exact exists_core_3 q hq0
      · if hq7 : q = 7 then subst hq7; exact exists_3_7
        else if hq8 : q = 8 then subst hq8; exact exists_small_3_8
        else if hq9 : q = 9 then subst hq9; exact exists_small_3_9
        else if hq10 : q = 10 then subst hq10; exact exists_small_3_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_3_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_3_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_3_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_3_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_3_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_3_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_3_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_3_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_3_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_3_20
        else if hq21 : q = 21 then subst hq21; exact exists_small_3_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_3_22
        else if hq23 : q = 23 then subst hq23; exact exists_small_3_23
        else if hq24 : q = 24 then subst hq24; exact exists_small_3_24
        else if hq25 : q = 25 then subst hq25; exact exists_small_3_25
        else if hq26 : q = 26 then subst hq26; exact exists_small_3_26
        else omega
    else if hp4 : p = 4 then
      subst hp4
      by_cases hq0 : q ≥ 18
      · exact exists_core_4 q hq0
      · if hq5 : q = 5 then subst hq5; exact exists_small_4_5
        else if hq6 : q = 6 then subst hq6; exact exists_small_4_6
        else if hq7 : q = 7 then subst hq7; exact exists_small_4_7
        else if hq8 : q = 8 then subst hq8; exact exists_small_4_8
        else if hq9 : q = 9 then subst hq9; exact exists_small_4_9
        else if hq10 : q = 10 then subst hq10; exact exists_small_4_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_4_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_4_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_4_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_4_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_4_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_4_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_4_17
        else omega
    else if hp5 : p = 5 then
      subst hp5
      by_cases hq0 : q ≥ 20
      · exact exists_core_5 q hq0
      · if hq5 : q = 5 then subst hq5; exact exists_small_5_5
        else if hq6 : q = 6 then subst hq6; exact exists_small_5_6
        else if hq7 : q = 7 then subst hq7; exact exists_small_5_7
        else if hq8 : q = 8 then subst hq8; exact exists_small_5_8
        else if hq9 : q = 9 then subst hq9; exact exists_small_5_9
        else if hq10 : q = 10 then subst hq10; exact exists_small_5_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_5_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_5_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_5_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_5_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_5_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_5_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_5_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_5_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_5_19
        else omega
    else if hp6 : p = 6 then
      subst hp6
      by_cases hq0 : q ≥ 18
      · exact exists_core_6 q hq0
      · if hq6 : q = 6 then subst hq6; exact exists_small_6_6
        else if hq7 : q = 7 then subst hq7; exact exists_small_6_7
        else if hq8 : q = 8 then subst hq8; exact exists_small_6_8
        else if hq9 : q = 9 then subst hq9; exact exists_small_6_9
        else if hq10 : q = 10 then subst hq10; exact exists_small_6_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_6_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_6_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_6_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_6_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_6_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_6_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_6_17
        else omega
    else if hp7 : p = 7 then
      subst hp7
      by_cases hq0 : q ≥ 21
      · exact exists_core_7 q hq0
      · if hq7 : q = 7 then subst hq7; exact exists_small_7_7
        else if hq8 : q = 8 then subst hq8; exact exists_small_7_8
        else if hq9 : q = 9 then subst hq9; exact exists_small_7_9
        else if hq10 : q = 10 then subst hq10; exact exists_small_7_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_7_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_7_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_7_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_7_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_7_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_7_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_7_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_7_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_7_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_7_20
        else omega
    else if hp8 : p = 8 then
      subst hp8
      by_cases hq0 : q ≥ 24
      · exact exists_core_8 q hq0
      · if hq8 : q = 8 then subst hq8; exact exists_p_p_ge_8 8 (by omega)
        else if hq9 : q = 9 then subst hq9; exact exists_small_8_9
        else if hq10 : q = 10 then subst hq10; exact exists_small_8_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_8_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_8_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_8_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_8_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_8_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_8_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_8_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_8_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_8_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_8_20
        else if hq21 : q = 21 then subst hq21; exact exists_small_8_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_8_22
        else if hq23 : q = 23 then subst hq23; exact exists_small_8_23
        else omega
    else if hp9 : p = 9 then
      subst hp9
      by_cases hq0 : q ≥ 27
      · exact exists_core_9 q hq0
      · if hq9 : q = 9 then subst hq9; exact exists_p_p_ge_8 9 (by omega)
        else if hq10 : q = 10 then subst hq10; exact exists_small_9_10
        else if hq11 : q = 11 then subst hq11; exact exists_small_9_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_9_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_9_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_9_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_9_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_9_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_9_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_9_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_9_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_9_20
        else if hq21 : q = 21 then subst hq21; exact exists_small_9_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_9_22
        else if hq23 : q = 23 then subst hq23; exact exists_small_9_23
        else if hq24 : q = 24 then subst hq24; exact exists_small_9_24
        else if hq25 : q = 25 then subst hq25; exact exists_small_9_25
        else if hq26 : q = 26 then subst hq26; exact exists_small_9_26
        else omega
    else if hp10 : p = 10 then
      subst hp10
      by_cases hq0 : q ≥ 30
      · exact exists_core_10 q hq0
      · if hq10 : q = 10 then subst hq10; exact exists_p_p_ge_8 10 (by omega)
        else if hq11 : q = 11 then subst hq11; exact exists_small_10_11
        else if hq12 : q = 12 then subst hq12; exact exists_small_10_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_10_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_10_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_10_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_10_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_10_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_10_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_10_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_10_20
        else if hq21 : q = 21 then subst hq21; exact exists_small_10_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_10_22
        else if hq23 : q = 23 then subst hq23; exact exists_small_10_23
        else if hq24 : q = 24 then subst hq24; exact exists_small_10_24
        else if hq25 : q = 25 then subst hq25; exact exists_small_10_25
        else if hq26 : q = 26 then subst hq26; exact exists_small_10_26
        else if hq27 : q = 27 then subst hq27; exact exists_small_10_27
        else if hq28 : q = 28 then subst hq28; exact exists_small_10_28
        else if hq29 : q = 29 then subst hq29; exact exists_small_10_29
        else omega
    else if hp11 : p = 11 then
      subst hp11
      by_cases hq0 : q ≥ 33
      · exact exists_core_11 q hq0
      · if hq11 : q = 11 then subst hq11; exact exists_p_p_ge_8 11 (by omega)
        else if hq12 : q = 12 then subst hq12; exact exists_small_11_12
        else if hq13 : q = 13 then subst hq13; exact exists_small_11_13
        else if hq14 : q = 14 then subst hq14; exact exists_small_11_14
        else if hq15 : q = 15 then subst hq15; exact exists_small_11_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_11_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_11_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_11_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_11_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_11_20
        else if hq21 : q = 21 then subst hq21; exact exists_small_11_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_11_22
        else if hq23 : q = 23 then subst hq23; exact exists_small_11_23
        else if hq24 : q = 24 then subst hq24; exact exists_small_11_24
        else if hq25 : q = 25 then subst hq25; exact exists_small_11_25
        else if hq26 : q = 26 then subst hq26; exact exists_small_11_26
        else if hq27 : q = 27 then subst hq27; exact exists_small_11_27
        else if hq28 : q = 28 then subst hq28; exact exists_small_11_28
        else if hq29 : q = 29 then subst hq29; exact exists_small_11_29
        else if hq30 : q = 30 then subst hq30; exact exists_small_11_30
        else if hq31 : q = 31 then subst hq31; exact exists_small_11_31
        else if hq32 : q = 32 then subst hq32; exact exists_small_11_32
        else omega
    else if hp12 : p = 12 then
      subst hp12
      by_cases hout : q ≤ 2 * 12 - 10 ∨ (12 ≥ 13 ∧ 2 * 12 - 12 / 2 ≤ q) ∨ q ≥ 2 * 12
      · exact exists_finite_12_to_17_outside_small 12 q (by omega) hq hout
      · if hq15 : q = 15 then subst hq15; exact exists_small_12_15
        else if hq16 : q = 16 then subst hq16; exact exists_small_12_16
        else if hq17 : q = 17 then subst hq17; exact exists_small_12_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_12_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_12_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_12_20
        else if hq21 : q = 21 then subst hq21; exact exists_small_12_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_12_22
        else if hq23 : q = 23 then subst hq23; exact exists_small_12_23
        else omega
    else if hp13 : p = 13 then
      subst hp13
      by_cases hout : q ≤ 2 * 13 - 10 ∨ (13 ≥ 13 ∧ 2 * 13 - 13 / 2 ≤ q) ∨ q ≥ 2 * 13
      · exact exists_finite_12_to_17_outside_small 13 q (by omega) hq hout
      · if hq17 : q = 17 then subst hq17; exact exists_small_13_17
        else if hq18 : q = 18 then subst hq18; exact exists_small_13_18
        else if hq19 : q = 19 then subst hq19; exact exists_small_13_19
        else omega
    else if hp14 : p = 14 then
      subst hp14
      by_cases hout : q ≤ 2 * 14 - 10 ∨ (14 ≥ 13 ∧ 2 * 14 - 14 / 2 ≤ q) ∨ q ≥ 2 * 14
      · exact exists_finite_12_to_17_outside_small 14 q (by omega) hq hout
      · if hq19 : q = 19 then subst hq19; exact exists_small_14_19
        else if hq20 : q = 20 then subst hq20; exact exists_small_14_20
        else omega
    else if hp15 : p = 15 then
      subst hp15
      by_cases hout : q ≤ 2 * 15 - 10 ∨ (15 ≥ 13 ∧ 2 * 15 - 15 / 2 ≤ q) ∨ q ≥ 2 * 15
      · exact exists_finite_12_to_17_outside_small 15 q (by omega) hq hout
      · if hq21 : q = 21 then subst hq21; exact exists_small_15_21
        else if hq22 : q = 22 then subst hq22; exact exists_small_15_22
        else omega
    else if hp16 : p = 16 then
      subst hp16
      by_cases hout : q ≤ 2 * 16 - 10 ∨ (16 ≥ 13 ∧ 2 * 16 - 16 / 2 ≤ q) ∨ q ≥ 2 * 16
      · exact exists_finite_12_to_17_outside_small 16 q (by omega) hq hout
      · if hq23 : q = 23 then subst hq23; exact exists_small_16_23
        else omega
    else if hp17 : p = 17 then
      subst hp17
      by_cases hout : q ≤ 2 * 17 - 10 ∨ (17 ≥ 13 ∧ 2 * 17 - 17 / 2 ≤ q) ∨ q ≥ 2 * 17
      · exact exists_finite_12_to_17_outside_small 17 q (by omega) hq hout
      · if hq25 : q = 25 then subst hq25; exact exists_small_17_25
        else omega
    else omega

/-- Existence of an infinite chiral polyhedron for EVERY hyperbolic Schläfli pair `{p, q}`. -/
theorem exists_infinite_chiral_polyhedron_hyperbolic (p q : SchlafliVal) (h : isHyperbolic p q) :
    Nonempty (InfiniteChiralPolyhedron p q) := by
  cases p with
  | infty =>
    cases q with
    | infty => exact exists_infty_infty
    | fin q hq =>
      rcases exists_p_infty_all q hq with ⟨P⟩
      exact ⟨dualPolyhedron P⟩
  | fin p hp =>
    cases q with
    | infty => exact exists_p_infty_all p hp
    | fin q hq =>
      simp only [isHyperbolic] at h
      by_cases hle : p ≤ q
      · exact exists_finite_ordered p q hp hle h
      · have hle2 : q ≤ p := by omega
        have hhyp2 : 2 * q + 2 * p < q * p := by rw [Nat.mul_comm q p]; omega
        rcases exists_finite_ordered q p hq hle2 hhyp2 with ⟨P⟩
        exact ⟨dualPolyhedron P⟩

/-- **Main Theorem (Complete Resolution of Pellicer (2012), Problem 21):**
    For all `p, q ∈ {3, 4, ...} ∪ {∞}`, there exists an infinite chiral polyhedron
    (and equivalently, an infinite chiral map) of Schläfli type `{p, q}` if and only if
    `{p, q}` is hyperbolic (`1/p + 1/q < 1/2`, with `1/∞ = 0`). -/
theorem pellicer_problem_21 (p q : SchlafliVal) :
    (Nonempty (InfiniteChiralPolyhedron p q) ↔ isHyperbolic p q) ∧
    (Nonempty (InfiniteChiralMap p q) ↔ isHyperbolic p q) := by
  constructor
  · constructor
    · intro ⟨P⟩
      exact Classical.byContradiction fun hnh => no_infinite_chiral_map_non_hyperbolic p q hnh ⟨P.toInfiniteChiralMap⟩
    · exact exists_infinite_chiral_polyhedron_hyperbolic p q
  · constructor
    · intro hM
      exact Classical.byContradiction fun hnh => no_infinite_chiral_map_non_hyperbolic p q hnh hM
    · intro h
      rcases exists_infinite_chiral_polyhedron_hyperbolic p q h with ⟨P⟩
      exact ⟨P.toInfiniteChiralMap⟩

end MainTheorem

end PellicerProblem21

#print axioms PellicerProblem21.pellicer_problem_21
