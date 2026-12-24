/-
  Resolution of Csirmaz (2008), "Secret Sharing Schemes: Solved & Unsolved Problems"
  (CECC'08, Slide 23 Open Problems 1 & 2, and Abstract Conjecture c):
  Exact Information Ratios (d + 4)/2 - 1/k for the Graph Family G_{d,k} = (Q_d × P_k)*

  For every d ≥ 1 and k ≥ 2, the finite graph G_{d,k} on k · 2^{d+1} vertices
  (the Cartesian product of the d-dimensional hypercube Q_d and the k-vertex path P_k,
  with a private degree-1 leaf attached to each vertex of Q_d × P_k) has exact worst-case
  information ratio:
      R(G_{d,k}) = (d + 4) / 2 - 1 / k = (k(d + 4) - 2) / (2k).

  Consequences:
  1. Slide 23, Open Problem 1: R(G_{1,3}) = 13/6 (a 12-vertex graph) is in the graph
     spectrum and is not of the form 1, 2 - 1/m, or m/2 for any positive integer m.
  2. Slide 23, Open Problem 2: Every half-integer n/2 ≥ 5/2 is a limit point of the
     graph spectrum (via R(G_{n-4, k}) = n/2 - 1/k → n/2 as k → ∞).
  3. Abstract, Conjecture (c): Every integer m ≥ 3 is a limit point of the graph
     spectrum (taking n = 2m, i.e., d = 2m - 4 ≥ 2, R(G_{2m-4, k}) = m - 1/k → m).
     Together with trees (2 - 1/k → 2), every integer m ≥ 2 is a limit point.
-/

namespace CsirmazGraphSpectrum

/-! ## Part 1: Ordered Abelian Group with Unit (Abstract Entropy Codomain) -/

/-- A linearly ordered abelian group with a distinguished positive unit `one`,
    modeling `(ℝ, +, 0, 1, ≤)` for normalized Shannon entropy `f(A) = H(ξ_A) / H(ξ_s)`. -/
structure OrdAddGroup (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  le : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)

namespace OrdAddGroup

variable {R : Type} (G : OrdAddGroup R)

def sub (a b : R) : R := G.add a (G.neg b)

def nsmul : Nat → R → R
  | 0, _ => G.zero
  | n + 1, x => G.add (nsmul n x) x

def listSum : List R → R
  | [] => G.zero
  | x :: xs => G.add x (listSum xs)

theorem add_zero (a : R) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem add_right_neg (a : R) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem add_le_add_right {a b : R} (c : R) (h : G.le a b) :
    G.le (G.add a c) (G.add b c) := by
  rw [G.add_comm a c, G.add_comm b c]
  exact G.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : G.le a b) (h2 : G.le c d) :
    G.le (G.add a c) (G.add b d) :=
  G.le_trans _ _ _ (G.add_le_add_right c h1) (G.add_le_add_left c d b h2)

theorem add_left_comm (a b c : R) :
    G.add a (G.add b c) = G.add b (G.add a c) := by
  rw [← G.add_assoc, G.add_comm a b, G.add_assoc]

theorem add_right_comm (a b c : R) :
    G.add (G.add a b) c = G.add (G.add a c) b := by
  rw [G.add_assoc, G.add_comm b c, ← G.add_assoc]

theorem add_add_add_comm (a b c d : R) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, G.add_left_comm b c d, ← G.add_assoc]

theorem sub_add_cancel (a b : R) : G.add (G.sub a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

theorem add_sub_cancel (a b : R) : G.sub (G.add a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.add_right_neg, G.add_zero]

theorem neg_zero : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [G.add_zero] at h
  exact h

theorem neg_add (a b : R) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_add_add_comm, G.add_left_neg, G.add_left_neg, G.zero_add]
  have h2 := congrArg (G.add (G.neg (G.add a b))) h1
  rw [G.add_zero, G.add_comm (G.neg (G.add a b)), G.add_assoc, G.add_right_neg, G.add_zero] at h2
  exact h2.symm

theorem le_of_add_le_add_right {a b c : R} (h : G.le (G.add a c) (G.add b c)) :
    G.le a b := by
  have h1 := G.add_le_add_right (G.neg c) h
  rw [G.add_assoc, G.add_right_neg, G.add_zero, G.add_assoc, G.add_right_neg, G.add_zero] at h1
  exact h1

theorem le_of_add_le_add_left {a b c : R} (h : G.le (G.add c a) (G.add c b)) :
    G.le a b := by
  rw [G.add_comm c a, G.add_comm c b] at h
  exact G.le_of_add_le_add_right h

theorem sub_le_sub_of_add_le_add {a b c d : R} (h : G.le (G.add a d) (G.add c b)) :
    G.le (G.sub a b) (G.sub c d) := by
  apply G.le_of_add_le_add_right (c := G.add b d)
  have hL : G.add (G.sub a b) (G.add b d) = G.add a d := by
    unfold sub
    rw [← G.add_assoc, G.add_assoc a (G.neg b) b, G.add_left_neg, G.add_zero]
  have hR : G.add (G.sub c d) (G.add b d) = G.add c b := by
    unfold sub
    rw [G.add_comm b d, ← G.add_assoc, G.add_assoc c (G.neg d) d, G.add_left_neg, G.add_zero]
  rw [hL, hR]
  exact h

theorem nsmul_zero (x : R) : G.nsmul 0 x = G.zero := rfl

theorem nsmul_succ (n : Nat) (x : R) : G.nsmul (n + 1) x = G.add (G.nsmul n x) x := rfl

theorem nsmul_add (m n : Nat) (x : R) :
    G.nsmul (m + n) x = G.add (G.nsmul m x) (G.nsmul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, nsmul_zero, G.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, nsmul_succ, nsmul_succ, ih, G.add_assoc]

theorem nsmul_mul (m n : Nat) (x : R) :
    G.nsmul (m * n) x = G.nsmul m (G.nsmul n x) := by
  induction m with
  | zero => simp [nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, G.nsmul_add, ih, nsmul_succ]

theorem nsmul_le_nsmul (n : Nat) {a b : R} (h : G.le a b) :
    G.le (G.nsmul n a) (G.nsmul n b) := by
  induction n with
  | zero => exact G.le_refl _
  | succ n ih => exact G.add_le_add ih h

theorem listSum_nil : G.listSum [] = G.zero := rfl

theorem listSum_cons (x : R) (xs : List R) :
    G.listSum (x :: xs) = G.add x (G.listSum xs) := rfl

theorem listSum_append (l1 l2 : List R) :
    G.listSum (l1 ++ l2) = G.add (G.listSum l1) (G.listSum l2) := by
  induction l1 with
  | nil => simp [listSum, G.zero_add]
  | cons x xs ih =>
    simp [listSum, ih, G.add_assoc]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → R) :
    G.listSum (l.map (fun x => G.add (f x) (g x))) =
      G.add (G.listSum (l.map f)) (G.listSum (l.map g)) := by
  induction l with
  | nil => simp [listSum, G.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    exact G.add_add_add_comm _ _ _ _

theorem listSum_map_sub {α : Type} (l : List α) (f g : α → R) :
    G.listSum (l.map (fun x => G.sub (f x) (g x))) =
      G.sub (G.listSum (l.map f)) (G.listSum (l.map g)) := by
  induction l with
  | nil => simp [listSum, sub, G.neg_zero, G.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    unfold sub
    rw [G.neg_add, G.add_add_add_comm]

theorem listSum_map_const {α : Type} (l : List α) (c : R) :
    G.listSum (l.map (fun _ => c)) = G.nsmul l.length c := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, List.length_cons, ih, nsmul_succ]
    exact G.add_comm _ _

theorem listSum_map_le {α : Type} (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, G.le (f x) (g x)) :
    G.le (G.listSum (l.map f)) (G.listSum (l.map g)) := by
  induction l with
  | nil => exact G.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons]
    exact G.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem listSum_map_eq_of_eq {α : Type} (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, f x = g x) :
    G.listSum (l.map f) = G.listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, h x (List.Mem.head _),
      ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_map_comp {α β : Type} (l : List α) (g : α → β) (f : β → R) :
    G.listSum ((l.map g).map f) = G.listSum (l.map (fun x => f (g x))) := by
  rw [List.map_map]
  rfl

/-- Pigeonhole principle: if `l` is nonempty, there is an element `x ∈ l` whose value
    times `l.length` is at least the sum over `l`. -/
theorem exists_max_ge_sum {α : Type} :
    ∀ (l : List α), l ≠ [] → ∀ (f : α → R),
      ∃ x ∈ l, G.le (G.listSum (l.map f)) (G.nsmul l.length (f x))
  | [], hne, _ => absurd rfl hne
  | [x], _, f => by
    refine ⟨x, List.Mem.head _, ?_⟩
    simp only [List.map_cons, List.map_nil, listSum_cons, listSum_nil, List.length_singleton,
      nsmul_succ, nsmul_zero, G.add_zero, G.zero_add]
    exact G.le_refl _
  | x :: y :: rest, _, f => by
    have ⟨m, hm_mem, hm_le⟩ := exists_max_ge_sum (y :: rest) (by simp) f
    cases G.le_total (f x) (f m) with
    | inl hxm =>
      refine ⟨m, List.Mem.tail _ hm_mem, ?_⟩
      change G.le (G.add (f x) (G.listSum ((y :: rest).map f)))
                  (G.add (G.nsmul (y :: rest).length (f m)) (f m))
      rw [G.add_comm (G.nsmul (y :: rest).length (f m)) (f m)]
      exact G.add_le_add hxm hm_le
    | inr hmx =>
      refine ⟨x, List.Mem.head _, ?_⟩
      change G.le (G.add (f x) (G.listSum ((y :: rest).map f)))
                  (G.add (G.nsmul (y :: rest).length (f x)) (f x))
      rw [G.add_comm (G.nsmul (y :: rest).length (f x)) (f x)]
      have hm_le' : G.le (G.listSum ((y :: rest).map f)) (G.nsmul (y :: rest).length (f x)) :=
        G.le_trans _ _ _ hm_le (G.nsmul_le_nsmul _ hmx)
      exact G.add_le_add (G.le_refl _) hm_le'

end OrdAddGroup

/-! ## Part 2: Graphs, Independent Sets, and Shannon Polymatroids -/

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  irrefl : ∀ v, ¬ adj v v

def IsIndep {V : Type} (gr : Graph V) (S : V → Prop) : Prop :=
  ∀ u v, S u → S v → ¬ gr.adj u v

def IsQual {V : Type} (gr : Graph V) (S : V → Prop) : Prop :=
  ∃ u v, S u ∧ S v ∧ gr.adj u v

def SubSet {V : Type} (A B : V → Prop) : Prop := ∀ v, A v → B v
def Union {V : Type} (A B : V → Prop) : V → Prop := fun v => A v ∨ B v
def Inter {V : Type} (A B : V → Prop) : V → Prop := fun v => A v ∧ B v
def EmptySet {V : Type} : V → Prop := fun _ => False
def Singleton {V : Type} (x : V) : V → Prop := fun v => v = x
def Insert {V : Type} (x : V) (A : V → Prop) : V → Prop := fun v => v = x ∨ A v
def Erase {V : Type} (x : V) (A : V → Prop) : V → Prop := fun v => A v ∧ v ≠ x

/-- A normalized entropy / polymatroid function for a perfect secret sharing scheme
    realizing the graph `gr`, taking values in an ordered abelian group `(R, G)`. -/
structure ShannonFunc {V : Type} (gr : Graph V) {R : Type} (G : OrdAddGroup R) where
  val : (V → Prop) → R
  ext : ∀ A B, (∀ v, A v ↔ B v) → val A = val B
  empty_eq : val EmptySet = G.zero
  nonneg : ∀ A, G.le G.zero (val A)
  mono : ∀ A B, SubSet A B → G.le (val A) (val B)
  submod : ∀ A B, G.le (G.add (val (Union A B)) (val (Inter A B))) (G.add (val A) (val B))
  strong_mono : ∀ A B, SubSet A B → IsIndep gr A → IsQual gr B →
    G.le (G.add (val A) G.one) (val B)
  strong_submod : ∀ A B, IsQual gr A → IsQual gr B → IsIndep gr (Inter A B) →
    G.le (G.add (G.add (val (Union A B)) (val (Inter A B))) G.one) (G.add (val A) (val B))

namespace ShannonFunc

variable {V R : Type} {gr : Graph V} {G : OrdAddGroup R}

/-- Rearranged submodularity: `f(A ∪ B) - f(A) ≤ f(B) - f(A ∩ B)`,
    or equivalently `f(A ∪ B) - f(B) ≤ f(A) - f(A ∩ B)`. -/
theorem submod_sub (f : ShannonFunc gr G) (A B : V → Prop) :
    G.le (G.sub (f.val (Union A B)) (f.val B)) (G.sub (f.val A) (f.val (Inter A B))) := by
  apply G.sub_le_sub_of_add_le_add
  exact f.submod A B

/-- Rearranged strong submodularity: if `A` and `B` are qualified and `A ∩ B` is independent,
    then `(f(A ∪ B) - f(B)) + 1 ≤ f(A) - f(A ∩ B)`. -/
theorem strong_submod_sub (f : ShannonFunc gr G) (A B : V → Prop)
    (hA : IsQual gr A) (hB : IsQual gr B) (hI : IsIndep gr (Inter A B)) :
    G.le (G.add (G.sub (f.val (Union A B)) (f.val B)) G.one)
      (G.sub (f.val A) (f.val (Inter A B))) := by
  have h := f.strong_submod A B hA hB hI
  -- h : (f(A ∪ B) + f(A ∩ B)) + 1 ≤ f(A) + f(B)
  apply G.le_of_add_le_add_right (c := G.add (f.val B) (f.val (Inter A B)))
  have hL : G.add (G.add (G.sub (f.val (Union A B)) (f.val B)) G.one)
      (G.add (f.val B) (f.val (Inter A B))) =
      G.add (G.add (f.val (Union A B)) (f.val (Inter A B))) G.one := by
    rw [G.add_comm (G.sub _ _) G.one, G.add_assoc, ← G.add_assoc (G.sub _ _) (f.val B),
      G.sub_add_cancel, G.add_comm G.one]
  have hR : G.add (G.sub (f.val A) (f.val (Inter A B)))
      (G.add (f.val B) (f.val (Inter A B))) =
      G.add (f.val A) (f.val B) := by
    rw [G.add_comm (f.val B) (f.val (Inter A B)), ← G.add_assoc, G.sub_add_cancel]
  rw [hL, hR]
  exact h

/-- `f(X) + f(Y) ≥ f(X ∪ Y)` when `X ∩ Y = ∅`. -/
theorem subadd_disjoint (f : ShannonFunc gr G) (A B : V → Prop)
    (hdisj : ∀ v, ¬ (A v ∧ B v)) :
    G.le (f.val (Union A B)) (G.add (f.val A) (f.val B)) := by
  have hI : f.val (Inter A B) = G.zero := by
    rw [f.ext (Inter A B) EmptySet (fun v => ⟨fun h => hdisj v h, False.elim⟩), f.empty_eq]
  have h := f.submod A B
  rw [hI, G.add_zero] at h
  exact h

end ShannonFunc

/-! ## Part 3: The Graph Family G_{d, k} = (Q_d × P_k)* -/

/-- Recursive `d`-dimensional hypercube `Q_d`: `Cube 0 = Unit`, `Cube (d+1) = Bool × Cube d`. -/
abbrev Cube : Nat → Type
  | 0 => Unit
  | d + 1 => Bool × Cube d

def cubeAdj : {d : Nat} → Cube d → Cube d → Prop
  | 0, _, _ => False
  | _ + 1, (b1, x1), (b2, x2) => (b1 ≠ b2 ∧ x1 = x2) ∨ (b1 = b2 ∧ cubeAdj x1 x2)

def cubeParity : {d : Nat} → Cube d → Bool
  | 0, _ => false
  | _ + 1, (b, x) => xor b (cubeParity x)

def cubeList : (d : Nat) → List (Cube d)
  | 0 => [()]
  | d + 1 => (cubeList d).map (fun x => (false, x)) ++ (cubeList d).map (fun x => (true, x))

theorem cubeAdj_symm : ∀ {d : Nat} (x y : Cube d), cubeAdj x y → cubeAdj y x
  | 0, _, _, h => False.elim h
  | _ + 1, (_, _), (_, _), Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
  | _ + 1, (_, _), (_, _), Or.inr ⟨h1, h2⟩ => Or.inr ⟨h1.symm, cubeAdj_symm _ _ h2⟩

theorem cubeAdj_irrefl : ∀ {d : Nat} (x : Cube d), ¬ cubeAdj x x
  | 0, _, h => h
  | _ + 1, (_, _), Or.inl ⟨h1, _⟩ => h1 rfl
  | _ + 1, (_, x), Or.inr ⟨_, h2⟩ => cubeAdj_irrefl x h2

theorem cubeAdj_parity : ∀ {d : Nat} (x y : Cube d), cubeAdj x y → cubeParity x ≠ cubeParity y
  | 0, _, _, h => False.elim h
  | _ + 1, (b1, x1), (b2, x2), Or.inl ⟨hb, hx⟩ => by
    subst hx
    simp only [cubeParity]
    cases b1 <;> cases b2 <;> simp_all
  | _ + 1, (b1, x1), (b2, x2), Or.inr ⟨hb, hx⟩ => by
    subst hb
    simp only [cubeParity]
    have h := cubeAdj_parity x1 x2 hx
    cases b1 <;> cases h1 : cubeParity x1 <;> cases h2 : cubeParity x2 <;> simp_all

theorem cubeList_length (d : Nat) : (cubeList d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold cubeList
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem cubeList_mem : ∀ {d : Nat} (x : Cube d), x ∈ cubeList d
  | 0, () => List.Mem.head _
  | _ + 1, (false, x) =>
    List.mem_append_left _ (List.mem_map_of_mem (cubeList_mem x))
  | _ + 1, (true, x) =>
    List.mem_append_right _ (List.mem_map_of_mem (cubeList_mem x))

/-- Vertices of `G_{d, k}`: `(layer, cubeCoord, isLeaf)`.
    Here `d ≥ 1` and `k ≥ 1` are represented as `d` and `k` (with `k` layers `0 .. k-1`). -/
structure Vertex (d k : Nat) where
  layer : Fin k
  coord : Cube d
  isLeaf : Bool

def vAdj {d k : Nat} (u v : Vertex d k) : Prop :=
  -- Leaf edge: same layer and cube coord, one is core and one is leaf
  (u.layer = v.layer ∧ u.coord = v.coord ∧ u.isLeaf ≠ v.isLeaf) ∨
  -- Horizontal cube edge: both core, same layer, adjacent in Q_d
  (u.isLeaf = false ∧ v.isLeaf = false ∧ u.layer = v.layer ∧ cubeAdj u.coord v.coord) ∨
  -- Vertical path edge: both core, same cube coord, adjacent layers
  (u.isLeaf = false ∧ v.isLeaf = false ∧ u.coord = v.coord ∧
    (u.layer.val + 1 = v.layer.val ∨ v.layer.val + 1 = u.layer.val))

def Ggraph (d k : Nat) : Graph (Vertex d k) where
  adj := vAdj
  symm := by
    intro u v h
    rcases h with ⟨hl, hc, hb⟩ | ⟨hu, hv, hl, ha⟩ | ⟨hu, hv, hc, hstep⟩
    · exact Or.inl ⟨hl.symm, hc.symm, hb.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, hl.symm, cubeAdj_symm _ _ ha⟩)
    · exact Or.inr (Or.inr ⟨hv, hu, hc.symm, hstep.symm⟩)
  irrefl := by
    intro v h
    rcases h with ⟨_, _, hb⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, _, hstep⟩
    · exact hb rfl
    · exact cubeAdj_irrefl _ ha
    · rcases hstep with h1 | h1 <;> omega

/-- Chessboard parity of a vertex in `G_{d, k}`. -/
def vParity {d k : Nat} (v : Vertex d k) : Bool :=
  xor (decide (v.layer.val % 2 = 1)) (xor (cubeParity v.coord) v.isLeaf)

theorem vAdj_parity {d k : Nat} (u v : Vertex d k) (h : vAdj u v) :
    vParity u ≠ vParity v := by
  rcases h with ⟨hl, hc, hb⟩ | ⟨hu, hv, hl, ha⟩ | ⟨hu, hv, hc, hstep⟩
  · simp only [vParity, hl, hc]
    cases h1 : u.isLeaf <;> cases h2 : v.isLeaf <;> cases decide (v.layer.val % 2 = 1) <;>
      cases cubeParity v.coord <;> simp_all
  · simp only [vParity, hl, hu, hv]
    have hp := cubeAdj_parity _ _ ha
    cases decide (v.layer.val % 2 = 1) <;> cases h1 : cubeParity u.coord <;>
      cases h2 : cubeParity v.coord <;> simp_all
  · simp only [vParity, hc, hu, hv]
    have hmod : decide (u.layer.val % 2 = 1) ≠ decide (v.layer.val % 2 = 1) := by
      rcases hstep with h1 | h1 <;>
      · intro heq
        have : u.layer.val % 2 = 1 ↔ v.layer.val % 2 = 1 := by
          simpa using congrArg (· = true) heq
        omega
    cases h1 : decide (u.layer.val % 2 = 1) <;> cases h2 : decide (v.layer.val % 2 = 1) <;>
      cases cubeParity v.coord <;> simp_all

/-- Any subset of vertices all having the same chessboard parity is independent. -/
theorem isIndep_of_same_parity {d k : Nat} (p : Bool) (S : Vertex d k → Prop)
    (hS : ∀ v, S v → vParity v = p) : IsIndep (Ggraph d k) S := by
  intro u v hu hv hadj
  exact vAdj_parity u v hadj ((hS u hu).trans (hS v hv).symm)

/-! ## Part 4: The Unified Gluing Lemma and Lower Bound Proof -/

/-- The Csirmaz / Gyarmati-Ligeti bracket functional `[[X, B, A]]`. -/
def bracket {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) (X : V → Prop) (B A : List V) : R :=
  G.sub (G.listSum (B.map (fun b => f.val (Insert b X))))
        (G.listSum (A.map (fun a => f.val (Erase a X))))

/-- Single-pair gluing inequality (Gyarmati-Ligeti (3.3)–(3.7) / Csirmaz Lemma 4.2).
    Given disjoint independent sets `X1, X2`, a vertex `b` with a neighbor `a1 ∈ X1` and
    unique neighbor `a2 ∈ X2` (so `Insert b (Erase a2 X2)` is independent), we have:
      `(f(b X1) - f(X1)) + (f(X2) - f(X2 - a2)) ≥ 1 + f(b (X1 ∪ X2)) - f((X1 ∪ X2) - a2)`. -/
theorem glue_pair_ineq {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G)
    (X1 X2 : V → Prop) (b a1 a2 : V)
    (ha1 : X1 a1) (ha2 : X2 a2)
    (ha2_not_X1 : ¬ X1 a2)
    (hb_not_X1 : ¬ X1 b) (hb_not_X2 : ¬ X2 b)
    (hb_a1 : gr.adj b a1) (hb_a2 : gr.adj b a2)
    (h_indep : IsIndep gr (Insert b (Erase a2 X2))) :
    G.le (G.add (G.sub (f.val (Insert b (Union X1 X2)))
                       (f.val (Erase a2 (Union X1 X2)))) G.one)
         (G.add (G.sub (f.val (Insert b X1)) (f.val X1))
                (G.sub (f.val X2) (f.val (Erase a2 X2)))) := by
  have hb_ne_a2 : b ≠ a2 := fun h => gr.irrefl b (h ▸ hb_a2)
  have ha1_ne_a2 : a1 ≠ a2 := fun h => ha2_not_X1 (h ▸ ha1)
  -- (I1) f(b (X1 X2 - a2)) - f(X1 X2 - a2) ≤ f(b X1) - f(X1)
  have h1 : G.le (G.sub (f.val (Insert b (Erase a2 (Union X1 X2))))
                        (f.val (Erase a2 (Union X1 X2))))
                 (G.sub (f.val (Insert b X1)) (f.val X1)) := by
    have hs := f.submod_sub (Insert b X1) (Erase a2 (Union X1 X2))
    have hU : f.val (Union (Insert b X1) (Erase a2 (Union X1 X2))) =
              f.val (Insert b (Erase a2 (Union X1 X2))) := by
      apply f.ext; intro v
      simp only [Union, Insert, Erase]
      constructor
      · rintro ((rfl | h) | ⟨h1 | h2, hne⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl h, fun heq => ha2_not_X1 (heq ▸ h)⟩
        · exact Or.inr ⟨Or.inl h1, hne⟩
        · exact Or.inr ⟨Or.inr h2, hne⟩
      · rintro (rfl | ⟨h1 | h2, hne⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨Or.inr h2, hne⟩
    have hI : f.val (Inter (Insert b X1) (Erase a2 (Union X1 X2))) = f.val X1 := by
      apply f.ext; intro v
      simp only [Inter, Insert, Erase, Union]
      constructor
      · rintro ⟨rfl | h, h12, _⟩
        · rcases h12 with h1 | h2
          · exact False.elim (hb_not_X1 h1)
          · exact False.elim (hb_not_X2 h2)
        · exact h
      · intro hv
        exact ⟨Or.inr hv, Or.inl hv, fun heq => ha2_not_X1 (heq ▸ hv)⟩
    rw [hU, hI] at hs
    exact hs
  -- (I2) f(b X2) - f(b (X2 - a2)) ≤ f(X2) - f(X2 - a2)
  have h2 : G.le (G.sub (f.val (Insert b X2)) (f.val (Insert b (Erase a2 X2))))
                 (G.sub (f.val X2) (f.val (Erase a2 X2))) := by
    have hs := f.submod_sub X2 (Insert b (Erase a2 X2))
    have hU : f.val (Union X2 (Insert b (Erase a2 X2))) = f.val (Insert b X2) := by
      apply f.ext; intro v
      simp only [Union, Insert, Erase]
      constructor
      · rintro (h | (rfl | ⟨h, _⟩))
        · exact Or.inr h
        · exact Or.inl rfl
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
    have hI : f.val (Inter X2 (Insert b (Erase a2 X2))) = f.val (Erase a2 X2) := by
      apply f.ext; intro v
      simp only [Inter, Insert, Erase]
      constructor
      · rintro ⟨hv, rfl | ⟨_, hne⟩⟩
        · exact False.elim (hb_not_X2 hv)
        · exact ⟨hv, hne⟩
      · rintro ⟨hv, hne⟩
        exact ⟨hv, Or.inr ⟨hv, hne⟩⟩
    rw [hU, hI] at hs
    exact hs
  -- (I3) (f(a1 b X2) - f(a1 b (X2 - a2))) + 1 ≤ f(b X2) - f(b (X2 - a2))
  have h3 : G.le (G.add (G.sub (f.val (Insert a1 (Insert b X2)))
                               (f.val (Insert a1 (Insert b (Erase a2 X2))))) G.one)
                 (G.sub (f.val (Insert b X2)) (f.val (Insert b (Erase a2 X2)))) := by
    have hQA : IsQual gr (Insert b X2) := ⟨b, a2, Or.inl rfl, Or.inr ha2, hb_a2⟩
    have hQB : IsQual gr (Insert a1 (Insert b (Erase a2 X2))) :=
      ⟨b, a1, Or.inr (Or.inl rfl), Or.inl rfl, hb_a1⟩
    have hInter_eq : ∀ v, Inter (Insert b X2) (Insert a1 (Insert b (Erase a2 X2))) v ↔
                          Insert b (Erase a2 X2) v := by
      intro v
      simp only [Inter, Insert, Erase]
      constructor
      · rintro ⟨hb1 | hv, ha | hb2 | ⟨_, hne⟩⟩
        · exact Or.inl hb1
        · exact Or.inl hb1
        · exact Or.inl hb1
        · exact Or.inr ⟨hv, ha ▸ ha1_ne_a2⟩
        · exact Or.inl hb2
        · exact Or.inr ⟨hv, hne⟩
      · rintro (rfl | ⟨hv, hne⟩)
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr hv, Or.inr (Or.inr ⟨hv, hne⟩)⟩
    have hInd : IsIndep gr (Inter (Insert b X2) (Insert a1 (Insert b (Erase a2 X2)))) := by
      intro u v hu hv
      exact h_indep u v ((hInter_eq u).mp hu) ((hInter_eq v).mp hv)
    have hs := f.strong_submod_sub (Insert b X2) (Insert a1 (Insert b (Erase a2 X2))) hQA hQB hInd
    have hU : f.val (Union (Insert b X2) (Insert a1 (Insert b (Erase a2 X2)))) =
              f.val (Insert a1 (Insert b X2)) := by
      apply f.ext; intro v
      simp only [Union, Insert, Erase]
      constructor
      · rintro ((rfl | hv) | (rfl | rfl | ⟨hv, _⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hv)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hv)
      · rintro (rfl | rfl | hv)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hv)
    have hI : f.val (Inter (Insert b X2) (Insert a1 (Insert b (Erase a2 X2)))) =
              f.val (Insert b (Erase a2 X2)) := f.ext _ _ hInter_eq
    rw [hU, hI] at hs
    exact hs
  -- (I4) f(b (X1 ∪ X2)) - f(b (X1 ∪ X2 - a2)) ≤ f(a1 b X2) - f(a1 b (X2 - a2))
  have h4 : G.le (G.sub (f.val (Insert b (Union X1 X2)))
                        (f.val (Insert b (Erase a2 (Union X1 X2)))))
                 (G.sub (f.val (Insert a1 (Insert b X2)))
                        (f.val (Insert a1 (Insert b (Erase a2 X2))))) := by
    have hs := f.submod_sub (Insert a1 (Insert b X2)) (Insert b (Erase a2 (Union X1 X2)))
    have hU : f.val (Union (Insert a1 (Insert b X2)) (Insert b (Erase a2 (Union X1 X2)))) =
              f.val (Insert b (Union X1 X2)) := by
      apply f.ext; intro v
      simp only [Union, Insert, Erase]
      constructor
      · rintro ((rfl | rfl | hv) | (rfl | ⟨h1 | h2, _⟩))
        · exact Or.inr (Or.inl ha1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hv)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · rintro (rfl | h1 | h2)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr ⟨Or.inl h1, fun heq => ha2_not_X1 (heq ▸ h1)⟩)
        · exact Or.inl (Or.inr (Or.inr h2))
    have hI : f.val (Inter (Insert a1 (Insert b X2)) (Insert b (Erase a2 (Union X1 X2)))) =
              f.val (Insert a1 (Insert b (Erase a2 X2))) := by
      apply f.ext; intro v
      simp only [Inter, Insert, Erase, Union]
      constructor
      · rintro ⟨ha | hb1 | hv, hb2 | ⟨_, hne⟩⟩
        · exact Or.inl ha
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb1)
        · exact Or.inr (Or.inl hb1)
        · exact Or.inr (Or.inl hb2)
        · exact Or.inr (Or.inr ⟨hv, hne⟩)
      · rintro (rfl | rfl | ⟨hv, hne⟩)
        · exact ⟨Or.inl rfl, Or.inr ⟨Or.inl ha1, ha1_ne_a2⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inr hv), Or.inr ⟨Or.inr hv, hne⟩⟩
    rw [hU, hI] at hs
    exact hs
  -- Chain (I4) + (I3) + (I2):
  -- (f(b(X1∪X2)) - f(b(X1∪X2 - a2))) + 1 ≤ f(X2) - f(X2 - a2)
  have h234 : G.le (G.add (G.sub (f.val (Insert b (Union X1 X2)))
                                 (f.val (Insert b (Erase a2 (Union X1 X2))))) G.one)
                   (G.sub (f.val X2) (f.val (Erase a2 X2))) :=
    G.le_trans _ _ _ (G.add_le_add_right G.one h4) (G.le_trans _ _ _ h3 h2)
  -- Add (I1) and h234:
  have hsum := G.add_le_add h1 h234
  -- Cancel f(b(X1∪X2 - a2)) on the LHS:
  have hcancel :
      G.add (G.sub (f.val (Insert b (Erase a2 (Union X1 X2))))
                   (f.val (Erase a2 (Union X1 X2))))
            (G.add (G.sub (f.val (Insert b (Union X1 X2)))
                          (f.val (Insert b (Erase a2 (Union X1 X2))))) G.one) =
      G.add (G.sub (f.val (Insert b (Union X1 X2)))
                   (f.val (Erase a2 (Union X1 X2)))) G.one := by
    unfold OrdAddGroup.sub
    generalize f.val (Insert b (Erase a2 (Union X1 X2))) = P
    generalize f.val (Erase a2 (Union X1 X2)) = Q
    generalize f.val (Insert b (Union X1 X2)) = R0
    rw [← G.add_assoc (G.add P (G.neg Q)) (G.add R0 (G.neg P)) G.one]
    congr 1
    rw [G.add_comm R0 (G.neg P), G.add_add_add_comm P (G.neg Q) (G.neg P) R0,
      G.add_right_neg, G.zero_add, G.add_comm]
  rw [hcancel] at hsum
  exact hsum

/-- Unmatched pair inequality (submodularity): for `a ∈ X1`, `b ∉ X1 ∪ X2`,
    `f(b (X1 ∪ X2)) - f((X1 ∪ X2) - a) ≤ f(b X1) - f(X1 - a)`. -/
theorem glue_unmatched_ineq {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G)
    (X1 X2 : V → Prop) (b a : V)
    (_ha : X1 a) (ha_not_X2 : ¬ X2 a)
    (hb_not_X1 : ¬ X1 b) (hb_not_X2 : ¬ X2 b) :
    G.le (G.sub (f.val (Insert b (Union X1 X2))) (f.val (Erase a (Union X1 X2))))
         (G.sub (f.val (Insert b X1)) (f.val (Erase a X1))) := by
  have hs := f.submod_sub (Insert b X1) (Erase a (Union X1 X2))
  have hU : f.val (Union (Insert b X1) (Erase a (Union X1 X2))) =
            f.val (Insert b (Union X1 X2)) := by
    apply f.ext; intro v
    simp only [Union, Insert, Erase]
    constructor
    · rintro ((rfl | h1) | ⟨h1 | h2, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | h1 | h2)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨Or.inr h2, fun heq => ha_not_X2 (heq ▸ h2)⟩
  have hI : f.val (Inter (Insert b X1) (Erase a (Union X1 X2))) = f.val (Erase a X1) := by
    apply f.ext; intro v
    simp only [Inter, Insert, Erase, Union]
    constructor
    · rintro ⟨rfl | h1, h12, hne⟩
      · rcases h12 with h1 | h2
        · exact False.elim (hb_not_X1 h1)
        · exact False.elim (hb_not_X2 h2)
      · exact ⟨h1, hne⟩
    · rintro ⟨h1, hne⟩
      exact ⟨Or.inr h1, Or.inl h1, hne⟩
  rw [hU, hI] at hs
  exact hs

/-- Helper: summing `f(b X1) - f(X1) + f(X2) - f(X2 - a2) ≥ f(b(X1∪X2)) - f((X1∪X2)-a2) + 1`
    over a list of pairs `(b, a2)`. -/
theorem sum_glue_pairs {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) (X1 X2 : V → Prop) (pairs : List (V × V))
    (h_pairs : ∀ p ∈ pairs,
      ∃ a1, X1 a1 ∧ X2 p.2 ∧ ¬ X1 p.2 ∧ ¬ X1 p.1 ∧ ¬ X2 p.1 ∧
            gr.adj p.1 a1 ∧ gr.adj p.1 p.2 ∧ IsIndep gr (Insert p.1 (Erase p.2 X2))) :
    G.le (G.add (G.sub (G.listSum (pairs.map (fun p => f.val (Insert p.1 (Union X1 X2)))))
                       (G.listSum (pairs.map (fun p => f.val (Erase p.2 (Union X1 X2))))))
                (G.nsmul pairs.length G.one))
         (G.add (G.sub (G.listSum (pairs.map (fun p => f.val (Insert p.1 X1))))
                       (G.nsmul pairs.length (f.val X1)))
                (G.sub (G.nsmul pairs.length (f.val X2))
                       (G.listSum (pairs.map (fun p => f.val (Erase p.2 X2)))))) := by
  induction pairs with
  | nil =>
    simp only [List.map_nil, OrdAddGroup.listSum_nil, List.length_nil, OrdAddGroup.nsmul_zero,
      OrdAddGroup.sub, G.neg_zero, G.add_zero]
    exact G.le_refl _
  | cons p ps ih =>
    have ⟨a1, ha1, ha2, ha2_not, hb1, hb2, hadj1, hadj2, hind⟩ := h_pairs p (List.Mem.head _)
    have hhead := glue_pair_ineq f X1 X2 p.1 a1 p.2 ha1 ha2 ha2_not hb1 hb2 hadj1 hadj2 hind
    have htail := ih (fun q hq => h_pairs q (List.Mem.tail _ hq))
    have hcomb := G.add_le_add hhead htail
    -- Rearrange both sides
    have hL :
        G.add (G.add (G.sub (f.val (Insert p.1 (Union X1 X2)))
                            (f.val (Erase p.2 (Union X1 X2)))) G.one)
              (G.add (G.sub (G.listSum (ps.map (fun q => f.val (Insert q.1 (Union X1 X2)))))
                            (G.listSum (ps.map (fun q => f.val (Erase q.2 (Union X1 X2))))))
                     (G.nsmul ps.length G.one)) =
        G.add (G.sub (G.listSum ((p :: ps).map (fun q => f.val (Insert q.1 (Union X1 X2)))))
                     (G.listSum ((p :: ps).map (fun q => f.val (Erase q.2 (Union X1 X2))))))
              (G.nsmul (p :: ps).length G.one) := by
      simp only [List.map_cons, OrdAddGroup.listSum_cons, List.length_cons, OrdAddGroup.nsmul_succ,
        OrdAddGroup.sub]
      rw [G.add_add_add_comm (G.add _ _) G.one (G.add _ _) _,
        G.add_add_add_comm (f.val (Insert p.fst (Union X1 X2))) _,
        G.neg_add, G.add_comm G.one (G.nsmul ps.length G.one)]
    have hR :
        G.add (G.add (G.sub (f.val (Insert p.1 X1)) (f.val X1))
                     (G.sub (f.val X2) (f.val (Erase p.2 X2))))
              (G.add (G.sub (G.listSum (ps.map (fun q => f.val (Insert q.1 X1))))
                            (G.nsmul ps.length (f.val X1)))
                     (G.sub (G.nsmul ps.length (f.val X2))
                            (G.listSum (ps.map (fun q => f.val (Erase q.2 X2)))))) =
        G.add (G.sub (G.listSum ((p :: ps).map (fun q => f.val (Insert q.1 X1))))
                     (G.nsmul (p :: ps).length (f.val X1)))
              (G.sub (G.nsmul (p :: ps).length (f.val X2))
                     (G.listSum ((p :: ps).map (fun q => f.val (Erase q.2 X2))))) := by
      simp only [List.map_cons, OrdAddGroup.listSum_cons, List.length_cons, OrdAddGroup.nsmul_succ,
        OrdAddGroup.sub]
      rw [G.add_add_add_comm]
      congr 1
      · rw [G.neg_add, G.add_add_add_comm, G.add_comm (G.neg (f.val X1))]
      · rw [G.neg_add, G.add_add_add_comm, G.add_comm (f.val X2)]
    rw [hL, hR] at hcomb
    exact hcomb

/-- Helper: summing `glue_unmatched_ineq` over a list of pairs `(b, a)`. -/
theorem sum_glue_unmatched {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) (X1 X2 : V → Prop) (pairs : List (V × V))
    (h_pairs : ∀ p ∈ pairs, X1 p.2 ∧ ¬ X2 p.2 ∧ ¬ X1 p.1 ∧ ¬ X2 p.1) :
    G.le (G.sub (G.listSum (pairs.map (fun p => f.val (Insert p.1 (Union X1 X2)))))
                (G.listSum (pairs.map (fun p => f.val (Erase p.2 (Union X1 X2))))))
         (G.sub (G.listSum (pairs.map (fun p => f.val (Insert p.1 X1))))
                (G.listSum (pairs.map (fun p => f.val (Erase p.2 X1))))) := by
  induction pairs with
  | nil =>
    simp only [List.map_nil, OrdAddGroup.listSum_nil, OrdAddGroup.sub]
    exact G.le_refl _
  | cons p ps ih =>
    have ⟨ha, ha2, hb1, hb2⟩ := h_pairs p (List.Mem.head _)
    have hhead := glue_unmatched_ineq f X1 X2 p.1 p.2 ha ha2 hb1 hb2
    have htail := ih (fun q hq => h_pairs q (List.Mem.tail _ hq))
    have hcomb := G.add_le_add hhead htail
    simp only [List.map_cons, OrdAddGroup.listSum_cons, OrdAddGroup.sub] at hcomb ⊢
    rw [G.add_add_add_comm (f.val (Insert p.fst (Union X1 X2))) _,
        G.add_add_add_comm (f.val (Insert p.fst X1)) _] at hcomb
    rw [G.neg_add, G.neg_add]
    exact hcomb

/-- **Unified Gluing Lemma** (generalizes both Csirmaz Lemma 4.2 and Gyarmati-Ligeti (3.9)):
    Combines two disjoint parts `(X1, B* ++ B, A* ++ A)` and `(X2, B', A')` when:
    - `pairs12` matches `B` with `A'` (length `M`),
    - `pairs21` matches `B'` with `A` (length `M`),
    - `pairsU` pairs `B*` with `A*`.
    Then `[[X1 ∪ X2, B* ++ B ++ B', A* ++ A ++ A']] + (2 * M) • 1 ≤ [[X1, B* ++ B, A* ++ A]] + [[X2, B', A']]`. -/
theorem gluing_lemma {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) (X1 X2 : V → Prop)
    (pairsU pairs12 pairs21 : List (V × V))
    (hlen : pairs12.length = pairs21.length)
    (hU : ∀ p ∈ pairsU, X1 p.2 ∧ ¬ X2 p.2 ∧ ¬ X1 p.1 ∧ ¬ X2 p.1)
    (h12 : ∀ p ∈ pairs12,
      ∃ a1, X1 a1 ∧ X2 p.2 ∧ ¬ X1 p.2 ∧ ¬ X1 p.1 ∧ ¬ X2 p.1 ∧
            gr.adj p.1 a1 ∧ gr.adj p.1 p.2 ∧ IsIndep gr (Insert p.1 (Erase p.2 X2)))
    (h21 : ∀ p ∈ pairs21,
      ∃ a2, X2 a2 ∧ X1 p.2 ∧ ¬ X2 p.2 ∧ ¬ X2 p.1 ∧ ¬ X1 p.1 ∧
            gr.adj p.1 a2 ∧ gr.adj p.1 p.2 ∧ IsIndep gr (Insert p.1 (Erase p.2 X1))) :
    G.le (G.add (bracket f (Union X1 X2)
                   (pairsU.map Prod.fst ++ pairs12.map Prod.fst ++ pairs21.map Prod.fst)
                   (pairsU.map Prod.snd ++ pairs21.map Prod.snd ++ pairs12.map Prod.snd))
                (G.nsmul (pairs12.length + pairs21.length) G.one))
         (G.add (bracket f X1 (pairsU.map Prod.fst ++ pairs12.map Prod.fst)
                              (pairsU.map Prod.snd ++ pairs21.map Prod.snd))
                (bracket f X2 (pairs21.map Prod.fst) (pairs12.map Prod.snd))) := by
  have sU := sum_glue_unmatched f X1 X2 pairsU hU
  have s12 := sum_glue_pairs f X1 X2 pairs12 h12
  have s21 := sum_glue_pairs f X2 X1 pairs21 h21
  -- Rewrite Union X2 X1 = Union X1 X2 in s21
  have hUcomm : ∀ v, Union X2 X1 v ↔ Union X1 X2 v := fun _ => Or.comm
  have s21' :
      G.le (G.add (G.sub (G.listSum (pairs21.map (fun p => f.val (Insert p.1 (Union X1 X2)))))
                         (G.listSum (pairs21.map (fun p => f.val (Erase p.2 (Union X1 X2))))))
                  (G.nsmul pairs21.length G.one))
           (G.add (G.sub (G.listSum (pairs21.map (fun p => f.val (Insert p.1 X2))))
                         (G.nsmul pairs21.length (f.val X2)))
                  (G.sub (G.nsmul pairs21.length (f.val X1))
                         (G.listSum (pairs21.map (fun p => f.val (Erase p.2 X1)))))) := by
    have eq1 : G.listSum (pairs21.map (fun p => f.val (Insert p.1 (Union X2 X1)))) =
               G.listSum (pairs21.map (fun p => f.val (Insert p.1 (Union X1 X2)))) :=
      G.listSum_map_eq_of_eq pairs21 _ _ (fun p _ => f.ext _ _ (fun v => by
        simp only [Insert]; exact or_congr_right (hUcomm v)))
    have eq2 : G.listSum (pairs21.map (fun p => f.val (Erase p.2 (Union X2 X1)))) =
               G.listSum (pairs21.map (fun p => f.val (Erase p.2 (Union X1 X2)))) :=
      G.listSum_map_eq_of_eq pairs21 _ _ (fun p _ => f.ext _ _ (fun v => by
        simp only [Erase]; exact and_congr_left (fun _ => hUcomm v)))
    rw [eq1, eq2] at s21
    exact s21
  -- Add s12 and s21'; notice nsmul pairs12.length (f.val X1) and (f.val X2) cancel!
  have s_match := G.add_le_add s12 s21'
  have s_all := G.add_le_add sU s_match
  -- Now simplify both sides algebraically
  unfold bracket
  simp only [List.map_append, G.listSum_append, List.map_map, Function.comp_def]
  -- Abstract all list sums as variables so the abelian group identity is 3 lines!
  generalize G.listSum (pairsU.map (fun p => f.val (Insert p.1 (Union X1 X2)))) = U_b12 at s_all ⊢
  generalize G.listSum (pairsU.map (fun p => f.val (Erase p.2 (Union X1 X2)))) = U_a12 at s_all ⊢
  generalize G.listSum (pairs12.map (fun p => f.val (Insert p.1 (Union X1 X2)))) = P_b12 at s_all ⊢
  generalize G.listSum (pairs12.map (fun p => f.val (Erase p.2 (Union X1 X2)))) = P_a12 at s_all ⊢
  generalize G.listSum (pairs21.map (fun p => f.val (Insert p.1 (Union X1 X2)))) = Q_b12 at s_all ⊢
  generalize G.listSum (pairs21.map (fun p => f.val (Erase p.2 (Union X1 X2)))) = Q_a12 at s_all ⊢
  generalize G.listSum (pairsU.map (fun p => f.val (Insert p.1 X1))) = U_b1 at s_all ⊢
  generalize G.listSum (pairsU.map (fun p => f.val (Erase p.2 X1))) = U_a1 at s_all ⊢
  generalize G.listSum (pairs12.map (fun p => f.val (Insert p.1 X1))) = P_b1 at s_all ⊢
  generalize G.listSum (pairs12.map (fun p => f.val (Erase p.2 X2))) = P_a2 at s_all ⊢
  generalize G.listSum (pairs21.map (fun p => f.val (Insert p.1 X2))) = Q_b2 at s_all ⊢
  generalize G.listSum (pairs21.map (fun p => f.val (Erase p.2 X1))) = Q_a1 at s_all ⊢
  rw [← hlen] at s_all ⊢
  rw [G.nsmul_add]
  generalize G.nsmul pairs12.length (f.val X1) = M1 at s_all
  generalize G.nsmul pairs12.length (f.val X2) = M2 at s_all
  generalize G.nsmul pairs12.length G.one = O1 at s_all ⊢
  have hLHS :
      G.add (G.sub U_b12 U_a12)
        (G.add (G.add (G.sub P_b12 P_a12) O1) (G.add (G.sub Q_b12 Q_a12) O1)) =
      G.add (G.sub (G.add (G.add U_b12 P_b12) Q_b12) (G.add (G.add U_a12 Q_a12) P_a12))
            (G.add O1 O1) := by
    unfold OrdAddGroup.sub
    rw [G.add_add_add_comm (G.add P_b12 (G.neg P_a12)) O1 (G.add Q_b12 (G.neg Q_a12)) O1]
    rw [← G.add_assoc (G.add U_b12 (G.neg U_a12)) _ (G.add O1 O1)]
    congr 1
    rw [G.add_add_add_comm P_b12 (G.neg P_a12) Q_b12 (G.neg Q_a12)]
    rw [G.add_add_add_comm U_b12 (G.neg U_a12) (G.add P_b12 Q_b12) (G.add (G.neg P_a12) (G.neg Q_a12))]
    rw [G.neg_add, G.neg_add, G.add_assoc U_b12 P_b12 Q_b12]
    congr 1
    rw [G.add_comm (G.neg P_a12) (G.neg Q_a12), G.add_assoc]
  have hRHS :
      G.add (G.sub U_b1 U_a1)
        (G.add (G.add (G.sub P_b1 M1) (G.sub M2 P_a2))
               (G.add (G.sub Q_b2 M2) (G.sub M1 Q_a1))) =
      G.add (G.sub (G.add U_b1 P_b1) (G.add U_a1 Q_a1)) (G.sub Q_b2 P_a2) := by
    unfold OrdAddGroup.sub
    have hM : G.add (G.add (G.add P_b1 (G.neg M1)) (G.add M2 (G.neg P_a2)))
                    (G.add (G.add Q_b2 (G.neg M2)) (G.add M1 (G.neg Q_a1))) =
              G.add (G.add P_b1 (G.neg Q_a1)) (G.add Q_b2 (G.neg P_a2)) := by
      have h1 : G.add (G.add P_b1 (G.neg M1)) (G.add M1 (G.neg Q_a1)) =
                G.add P_b1 (G.neg Q_a1) := by
        rw [G.add_assoc P_b1 (G.neg M1), ← G.add_assoc (G.neg M1) M1,
          G.add_left_neg, G.zero_add]
      have h2 : G.add (G.add M2 (G.neg P_a2)) (G.add Q_b2 (G.neg M2)) =
                G.add Q_b2 (G.neg P_a2) := by
        rw [G.add_comm (G.add M2 (G.neg P_a2)), G.add_assoc Q_b2 (G.neg M2),
          ← G.add_assoc (G.neg M2) M2, G.add_left_neg, G.zero_add]
      rw [G.add_comm (G.add Q_b2 (G.neg M2)) (G.add M1 (G.neg Q_a1))]
      rw [G.add_add_add_comm (G.add P_b1 (G.neg M1)) (G.add M2 (G.neg P_a2))
                             (G.add M1 (G.neg Q_a1)) (G.add Q_b2 (G.neg M2))]
      rw [h1, h2]
    rw [hM, ← G.add_assoc]
    congr 1
    rw [G.neg_add, G.add_add_add_comm]
  rw [hLHS, hRHS] at s_all
  exact s_all

/-- Base 1D inequality (Gyarmati-Ligeti Lemma 3.2 for d = 1):
    For `a - b - x` with `a ≠ b, b ≠ x, a ≠ x`, `f(abx) - f(x) + 1 ≤ f(a) + f(b)`. -/
theorem base_layer_1d {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) (a b x : V)
    (hab : gr.adj a b) (hbx : gr.adj b x) (hax : a ≠ x) :
    G.le (G.add (G.sub (f.val (Insert b (Insert a (Singleton x)))) (f.val (Singleton x))) G.one)
         (G.add (f.val (Singleton a)) (f.val (Singleton b))) := by
  have hab_ne : a ≠ b := fun h => gr.irrefl a (h ▸ hab)
  have hbx_ne : b ≠ x := fun h => gr.irrefl b (h ▸ hbx)
  -- Strong submodularity on {a, b} and {b, x} (intersection {b} is independent!)
  have hAB : IsQual gr (Insert a (Singleton b)) := ⟨a, b, Or.inl rfl, Or.inr rfl, hab⟩
  have hBX : IsQual gr (Insert b (Singleton x)) := ⟨b, x, Or.inl rfl, Or.inr rfl, hbx⟩
  have hInter : ∀ v, Inter (Insert a (Singleton b)) (Insert b (Singleton x)) v ↔ Singleton b v := by
    intro v
    simp only [Inter, Insert, Singleton]
    constructor
    · rintro ⟨ha | hb1, hb2 | hx⟩
      · exact False.elim (hab_ne (ha.symm.trans hb2))
      · exact False.elim (hax (ha.symm.trans hx))
      · exact hb1
      · exact False.elim (hbx_ne (hb1.symm.trans hx))
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hInd : IsIndep gr (Inter (Insert a (Singleton b)) (Insert b (Singleton x))) := by
    intro u v hu hv
    rw [(hInter u).mp hu, (hInter v).mp hv]
    exact gr.irrefl b
  have hss := f.strong_submod (Insert a (Singleton b)) (Insert b (Singleton x)) hAB hBX hInd
  have hU : f.val (Union (Insert a (Singleton b)) (Insert b (Singleton x))) =
            f.val (Insert b (Insert a (Singleton x))) := by
    apply f.ext; intro v
    simp only [Union, Insert, Singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hI : f.val (Inter (Insert a (Singleton b)) (Insert b (Singleton x))) = f.val (Singleton b) :=
    f.ext _ _ hInter
  rw [hU, hI] at hss
  -- Subadditivity: f(a, b) ≤ f(a) + f(b) and f(b, x) ≤ f(b) + f(x)
  have hsa1 : G.le (f.val (Insert a (Singleton b))) (G.add (f.val (Singleton a)) (f.val (Singleton b))) := by
    have h := f.subadd_disjoint (Singleton a) (Singleton b) (fun v ⟨h1, h2⟩ => hab_ne (h1.symm.trans h2))
    rw [f.ext (Union (Singleton a) (Singleton b)) (Insert a (Singleton b)) (fun _ => Iff.rfl)] at h
    exact h
  have hsa2 : G.le (f.val (Insert b (Singleton x))) (G.add (f.val (Singleton b)) (f.val (Singleton x))) := by
    have h := f.subadd_disjoint (Singleton b) (Singleton x) (fun v ⟨h1, h2⟩ => hbx_ne (h1.symm.trans h2))
    rw [f.ext (Union (Singleton b) (Singleton x)) (Insert b (Singleton x)) (fun _ => Iff.rfl)] at h
    exact h
  have htot := G.le_trans _ _ _ hss (G.add_le_add hsa1 hsa2)
  -- htot : (f(abx) + f(b)) + 1 ≤ (f(a) + f(b)) + (f(b) + f(x))
  -- Cancel f(b) and move f(x) to LHS:
  apply G.le_of_add_le_add_right (c := G.add (f.val (Singleton b)) (f.val (Singleton x)))
  have hL : G.add (G.add (G.sub (f.val (Insert b (Insert a (Singleton x)))) (f.val (Singleton x))) G.one)
                  (G.add (f.val (Singleton b)) (f.val (Singleton x))) =
            G.add (G.add (f.val (Insert b (Insert a (Singleton x)))) (f.val (Singleton b))) G.one := by
    unfold OrdAddGroup.sub
    generalize f.val (Insert b (Insert a (Singleton x))) = P
    generalize f.val (Singleton x) = X0
    generalize f.val (Singleton b) = B0
    rw [G.add_comm B0 X0, G.add_comm (G.add P (G.neg X0)) G.one, G.add_assoc G.one,
      ← G.add_assoc (G.add P (G.neg X0)) X0 B0, G.add_assoc P (G.neg X0) X0,
      G.add_left_neg, G.add_zero, G.add_comm G.one]
  have hR : G.add (G.add (f.val (Singleton a)) (f.val (Singleton b)))
                  (G.add (f.val (Singleton b)) (f.val (Singleton x))) =
            G.add (G.add (f.val (Singleton a)) (f.val (Singleton b)))
                  (G.add (f.val (Singleton b)) (f.val (Singleton x))) := rfl
  rw [hL, hR]
  exact htot

/-- Flip the first coordinate of `Cube (d + 1)`. -/
def cubeFlip0 {d : Nat} : Cube (d + 1) → Cube (d + 1)
  | (b, x) => (!b, x)

theorem cubeFlip0_adj {d : Nat} (x : Cube (d + 1)) : cubeAdj x (cubeFlip0 x) := by
  rcases x with ⟨b, r⟩
  exact Or.inl ⟨by cases b <;> simp, rfl⟩

theorem cubeFlip0_parity {d : Nat} (x : Cube (d + 1)) : cubeParity (cubeFlip0 x) = !cubeParity x := by
  rcases x with ⟨b, r⟩
  simp only [cubeFlip0, cubeParity]
  cases b <;> cases cubeParity r <;> rfl

/-- Partition of `cubeList d` by parity `p : Bool`. -/
def cubeListByParity (d : Nat) (p : Bool) : List (Cube d) :=
  (cubeList d).filter (fun x => cubeParity x == p)

theorem cubeListByParity_succ (d : Nat) (p : Bool) :
    cubeListByParity (d + 1) p =
      (cubeListByParity d p).map (fun x => (false, x)) ++
      (cubeListByParity d (!p)).map (fun x => (true, x)) := by
  unfold cubeListByParity
  change ((cubeList d).map (fun x => (false, x)) ++ (cubeList d).map (fun x => (true, x))).filter
    (fun x => @cubeParity (d + 1) x == p) = _
  rw [List.filter_append, List.filter_map, List.filter_map]
  congr 1
  · congr 1; apply List.filter_congr; intro x _; simp [cubeParity]
  · congr 1; apply List.filter_congr; intro x _; simp only [Function.comp_def, cubeParity]; cases p <;> cases cubeParity x <;> rfl

theorem cubeListByParity_length (d : Nat) (p : Bool) :
    (cubeListByParity (d + 1) p).length = 2 ^ d := by
  unfold cubeListByParity cubeList
  rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  have hcomp1 : (fun x : Cube d => (@cubeParity (d + 1) (false, x) == p)) =
                (fun x => cubeParity x == p) := by
    funext x; simp [cubeParity]
  have hcomp2 : (fun x : Cube d => (@cubeParity (d + 1) (true, x) == p)) =
                (fun x => !(cubeParity x == p)) := by
    funext x; simp only [cubeParity]; cases p <;> cases cubeParity x <;> rfl
  simp only [Function.comp_def, hcomp1, hcomp2]
  have hsplit : ∀ (l : List (Cube d)) (q : Cube d → Bool),
      (l.filter q).length + (l.filter (fun x => !q x)).length = l.length := by
    intro l q
    induction l with
    | nil => rfl
    | cons a as ih =>
      cases hq : q a <;> simp [hq] <;> omega
  rw [hsplit, cubeList_length]

theorem cubeListByParity_mem {d : Nat} {p : Bool} {x : Cube d} :
    x ∈ cubeListByParity d p ↔ cubeParity x = p := by
  unfold cubeListByParity
  rw [List.mem_filter]
  simp [cubeList_mem]

/-- Induced `Q_d^*` subgraph inside a host graph `gr`, parameterized by a base parity `p0`. -/
structure CubeStarEmb {V : Type} (gr : Graph V) (d : Nat) where
  core : Cube d → V
  leaf : Cube d → V
  p0 : Bool
  core_inj : ∀ x y, core x = core y → x = y
  leaf_inj : ∀ x y, leaf x = leaf y → x = y
  core_ne_leaf : ∀ x y, core x ≠ leaf y
  core_adj_iff : ∀ x y, gr.adj (core x) (core y) ↔ cubeAdj x y
  leaf_adj_iff : ∀ x y, gr.adj (core x) (leaf y) ↔ x = y
  leaf_indep : ∀ x y, ¬ gr.adj (leaf x) (leaf y)

namespace CubeStarEmb

variable {V : Type} {gr : Graph V}

/-- The `X`-set of a `CubeStarEmb`: core vertices with `xor p0 (cubeParity x) = false`
    and leaf vertices with `xor p0 (cubeParity x) = true`. -/
def Xset {d : Nat} (e : CubeStarEmb gr d) : V → Prop :=
  fun v => (∃ x, v = e.core x ∧ xor e.p0 (cubeParity x) = false) ∨
           (∃ x, v = e.leaf x ∧ xor e.p0 (cubeParity x) = true)

def Alist {d : Nat} (e : CubeStarEmb gr d) : List V :=
  (cubeListByParity d e.p0).map e.core

def Blist {d : Nat} (e : CubeStarEmb gr d) : List V :=
  (cubeListByParity d (!e.p0)).map e.core

def CoreList {d : Nat} (e : CubeStarEmb gr d) : List V :=
  (cubeList d).map e.core

theorem Xset_core_iff {d : Nat} (e : CubeStarEmb gr d) (x : Cube d) :
    e.Xset (e.core x) ↔ cubeParity x = e.p0 := by
  unfold Xset
  constructor
  · rintro (⟨y, hy, hp⟩ | ⟨y, hy, _⟩)
    · have := e.core_inj x y hy; subst this
      cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all
    · exact False.elim (e.core_ne_leaf x y hy)
  · intro hp
    exact Or.inl ⟨x, rfl, by rw [hp]; cases e.p0 <;> rfl⟩

theorem Xset_leaf_iff {d : Nat} (e : CubeStarEmb gr d) (x : Cube d) :
    e.Xset (e.leaf x) ↔ cubeParity x = !e.p0 := by
  unfold Xset
  constructor
  · rintro (⟨y, hy, _⟩ | ⟨y, hy, hp⟩)
    · exact False.elim (e.core_ne_leaf y x hy.symm)
    · have := e.leaf_inj x y hy; subst this
      cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all
  · intro hp
    exact Or.inr ⟨x, rfl, by rw [hp]; cases e.p0 <;> rfl⟩

/-- Restricting a `CubeStarEmb gr (d + 1)` to one face `b : Bool`. -/
def face {d : Nat} (e : CubeStarEmb gr (d + 1)) (b : Bool) : CubeStarEmb gr d where
  core := fun x => e.core (b, x)
  leaf := fun x => e.leaf (b, x)
  p0 := xor b e.p0
  core_inj := fun x y h => by
    have := e.core_inj _ _ h
    exact Prod.mk.inj this |>.2
  leaf_inj := fun x y h => by
    have := e.leaf_inj _ _ h
    exact Prod.mk.inj this |>.2
  core_ne_leaf := fun x y => e.core_ne_leaf _ _
  core_adj_iff := fun x y => by
    rw [e.core_adj_iff]
    simp [cubeAdj]
  leaf_adj_iff := fun x y => by
    rw [e.leaf_adj_iff]
    simp
  leaf_indep := fun x y => e.leaf_indep _ _

theorem Xset_face_union {d : Nat} (e : CubeStarEmb gr (d + 1)) (v : V) :
    Union (e.face false).Xset (e.face true).Xset v ↔ e.Xset v := by
  simp only [Union, Xset, face, cubeParity]
  constructor
  · rintro ((⟨x, rfl, hp⟩ | ⟨x, rfl, hp⟩) | (⟨x, rfl, hp⟩ | ⟨x, rfl, hp⟩))
    · exact Or.inl ⟨(false, x), rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩
    · exact Or.inr ⟨(false, x), rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩
    · exact Or.inl ⟨(true, x), rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩
    · exact Or.inr ⟨(true, x), rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩
  · rintro (⟨⟨b, x⟩, rfl, hp⟩ | ⟨⟨b, x⟩, rfl, hp⟩)
    · cases b
      · exact Or.inl (Or.inl ⟨x, rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩)
      · exact Or.inr (Or.inl ⟨x, rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩)
    · cases b
      · exact Or.inl (Or.inr ⟨x, rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩)
      · exact Or.inr (Or.inr ⟨x, rfl, by cases h1 : e.p0 <;> cases h2 : cubeParity x <;> simp_all⟩)

theorem Xset_indep {d : Nat} (e : CubeStarEmb gr d) : IsIndep gr e.Xset := by
  intro u v hu hv hadj
  rcases hu with ⟨x, rfl, hpx⟩ | ⟨x, rfl, hpx⟩ <;> rcases hv with ⟨y, rfl, hpy⟩ | ⟨y, rfl, hpy⟩
  · have ha := (e.core_adj_iff x y).mp hadj
    have hp := cubeAdj_parity x y ha
    cases e.p0 <;> cases h1 : cubeParity x <;> cases h2 : cubeParity y <;> simp_all
  · have hxy := (e.leaf_adj_iff x y).mp hadj
    subst hxy
    simp_all
  · have hyx := (e.leaf_adj_iff y x).mp (gr.symm _ _ hadj)
    subst hyx
    simp_all
  · exact e.leaf_indep x y hadj

end CubeStarEmb

/-- **Single-Layer Lower Bound** (Gyarmati-Ligeti Lemma 3.2, proved by induction on `d ≥ 1`):
    For any `CubeStarEmb gr (d + 1)`,
      `[[X, B, A]] + ((d + 1) * 2^d) • 1 ≤ ∑_{v ∈ Core} f(v)`. -/
theorem single_layer_lb {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) :
    ∀ (d : Nat) (e : CubeStarEmb gr (d + 1)),
      G.le (G.add (bracket f e.Xset e.Blist e.Alist) (G.nsmul ((d + 1) * 2 ^ d) G.one))
           (G.listSum (e.CoreList.map (fun v => f.val (Singleton v))))
  | 0, e => by
    -- d = 0: Q_1^* is P_4!
    have hcore : e.CoreList = [e.core (false, ()), e.core (true, ())] := rfl
    rw [hcore]
    cases hp0 : e.p0
    · -- p0 = false: A = [core (false, ())], B = [core (true, ())]
      have hA : e.Alist = [e.core (false, ())] := by
        simp [CubeStarEmb.Alist, cubeListByParity, cubeList, cubeParity, hp0]
      have hB : e.Blist = [e.core (true, ())] := by
        simp [CubeStarEmb.Blist, cubeListByParity, cubeList, cubeParity, hp0]
      rw [hA, hB]
      unfold bracket
      simp only [List.map_cons, List.map_nil, OrdAddGroup.listSum_cons, OrdAddGroup.listSum_nil,
        G.add_zero, Nat.pow_zero, Nat.mul_one, OrdAddGroup.nsmul_succ, OrdAddGroup.nsmul_zero,
        G.zero_add]
      have hX_eq : ∀ v, e.Xset v ↔ Insert (e.core (false, ())) (Singleton (e.leaf (true, ()))) v := by
        intro v
        simp only [CubeStarEmb.Xset, Insert, Singleton, hp0]
        constructor
        · rintro (⟨⟨b, ⟨⟩⟩, rfl, hp⟩ | ⟨⟨b, ⟨⟩⟩, rfl, hp⟩)
          · cases b
            · exact Or.inl rfl
            · simp [cubeParity] at hp
          · cases b
            · simp [cubeParity] at hp
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨(false, ()), rfl, rfl⟩
          · exact Or.inr ⟨(true, ()), rfl, rfl⟩
      have hIns : f.val (Insert (e.core (true, ())) e.Xset) =
                  f.val (Insert (e.core (true, ())) (Insert (e.core (false, ())) (Singleton (e.leaf (true, ()))))) :=
        f.ext _ _ (fun v => by simp only [Insert]; exact or_congr_right (hX_eq v))
      have hEra : f.val (Erase (e.core (false, ())) e.Xset) = f.val (Singleton (e.leaf (true, ()))) := by
        apply f.ext; intro v
        simp only [Erase, Singleton]
        rw [hX_eq v]
        simp only [Insert, Singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact False.elim (hne rfl)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, (e.core_ne_leaf _ _).symm⟩
      rw [hIns, hEra]
      exact base_layer_1d f (e.core (false, ())) (e.core (true, ())) (e.leaf (true, ()))
        ((e.core_adj_iff _ _).mpr (Or.inl ⟨by decide, rfl⟩))
        ((e.leaf_adj_iff _ _).mpr rfl)
        (e.core_ne_leaf _ _)
    · -- p0 = true: A = [core (true, ())], B = [core (false, ())]
      have hA : e.Alist = [e.core (true, ())] := by
        simp [CubeStarEmb.Alist, cubeListByParity, cubeList, cubeParity, hp0]
      have hB : e.Blist = [e.core (false, ())] := by
        simp [CubeStarEmb.Blist, cubeListByParity, cubeList, cubeParity, hp0]
      rw [hA, hB]
      unfold bracket
      simp only [List.map_cons, List.map_nil, OrdAddGroup.listSum_cons, OrdAddGroup.listSum_nil,
        G.add_zero, Nat.pow_zero, Nat.mul_one, OrdAddGroup.nsmul_succ, OrdAddGroup.nsmul_zero,
        G.zero_add]
      have hX_eq : ∀ v, e.Xset v ↔ Insert (e.core (true, ())) (Singleton (e.leaf (false, ()))) v := by
        intro v
        simp only [CubeStarEmb.Xset, Insert, Singleton, hp0]
        constructor
        · rintro (⟨⟨b, ⟨⟩⟩, rfl, hp⟩ | ⟨⟨b, ⟨⟩⟩, rfl, hp⟩)
          · cases b
            · simp [cubeParity] at hp
            · exact Or.inl rfl
          · cases b
            · exact Or.inr rfl
            · simp [cubeParity] at hp
        · rintro (rfl | rfl)
          · exact Or.inl ⟨(true, ()), rfl, rfl⟩
          · exact Or.inr ⟨(false, ()), rfl, rfl⟩
      have hIns : f.val (Insert (e.core (false, ())) e.Xset) =
                  f.val (Insert (e.core (false, ())) (Insert (e.core (true, ())) (Singleton (e.leaf (false, ()))))) :=
        f.ext _ _ (fun v => by simp only [Insert]; exact or_congr_right (hX_eq v))
      have hEra : f.val (Erase (e.core (true, ())) e.Xset) = f.val (Singleton (e.leaf (false, ()))) := by
        apply f.ext; intro v
        simp only [Erase, Singleton]
        rw [hX_eq v]
        simp only [Insert, Singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact False.elim (hne rfl)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, (e.core_ne_leaf _ _).symm⟩
      rw [hIns, hEra, G.add_comm (f.val (Singleton (e.core (false, ()))))]
      exact base_layer_1d f (e.core (true, ())) (e.core (false, ())) (e.leaf (false, ()))
        ((e.core_adj_iff _ _).mpr (Or.inl ⟨by decide, rfl⟩))
        ((e.leaf_adj_iff _ _).mpr rfl)
        (e.core_ne_leaf _ _)
  | d + 1, e => by
    -- Split e into two (d+1)-dimensional faces: e0 = e.face false and e1 = e.face true
    let e0 := e.face false
    let e1 := e.face true
    have ih0 := single_layer_lb f d e0
    have ih1 := single_layer_lb f d e1
    -- Define matching pairs between e0 and e1:
    -- pairs12: b = e0.core x (x with parity !e.p0) matched to a' = e1.core x (in e1.Alist!)
    let pairs12 : List (V × V) := (cubeListByParity (d + 1) (!e.p0)).map (fun x => (e0.core x, e1.core x))
    let pairs21 : List (V × V) := (cubeListByParity (d + 1) e.p0).map (fun x => (e1.core x, e0.core x))
    have hlen : pairs12.length = pairs21.length := by
      simp only [pairs12, pairs21, List.length_map]
      rw [cubeListByParity_length, cubeListByParity_length]
    -- Apply gluing_lemma with pairsU = []!
    have hglue := gluing_lemma f e0.Xset e1.Xset [] pairs12 pairs21 hlen
      (fun _ h => nomatch h)
      (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have hpx : cubeParity x = !e.p0 := cubeListByParity_mem.mp hx
        refine ⟨e0.core (cubeFlip0 x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [e0.Xset_core_iff, cubeFlip0_parity, hpx]
          simp only [e0, CubeStarEmb.face]; cases e.p0 <;> rfl
        · rw [e1.Xset_core_iff, hpx]
          simp only [e1, CubeStarEmb.face]; cases e.p0 <;> rfl
        · intro h
          rcases h with ⟨y, hy, _⟩ | ⟨y, hy, _⟩
          · have := e.core_inj _ _ hy; exact Bool.noConfusion (Prod.mk.inj this).1
          · exact e.core_ne_leaf _ _ hy
        · rw [e0.Xset_core_iff, hpx]
          simp only [e0, CubeStarEmb.face]; cases e.p0 <;> decide
        · intro h
          rcases h with ⟨y, hy, _⟩ | ⟨y, hy, _⟩
          · have := e.core_inj _ _ hy; exact Bool.noConfusion (Prod.mk.inj this).1
          · exact e.core_ne_leaf _ _ hy
        · exact (e0.core_adj_iff _ _).mpr (cubeFlip0_adj x)
        · exact (e.core_adj_iff _ _).mpr (Or.inl ⟨by decide, rfl⟩)
        · -- IsIndep gr (Insert (e0.core x) (Erase (e1.core x) e1.Xset))
          intro u v hu hv hadj
          rcases hu with rfl | ⟨hu1, hune⟩ <;> rcases hv with rfl | ⟨hv1, hvne⟩
          · exact gr.irrefl _ hadj
          · rcases hv1 with ⟨y, rfl, _⟩ | ⟨y, rfl, _⟩
            · have ha := (e.core_adj_iff _ _).mp hadj
              rcases ha with ⟨_, rfl⟩ | ⟨hfalse, _⟩
              · exact hvne rfl
              · exact Bool.noConfusion hfalse
            · have hxy := (e.leaf_adj_iff _ _).mp hadj
              exact Bool.noConfusion (Prod.mk.inj hxy).1
          · rcases hu1 with ⟨y, rfl, _⟩ | ⟨y, rfl, _⟩
            · have ha := (e.core_adj_iff _ _).mp (gr.symm _ _ hadj)
              rcases ha with ⟨_, rfl⟩ | ⟨hfalse, _⟩
              · exact hune rfl
              · exact Bool.noConfusion hfalse
            · have hxy := (e.leaf_adj_iff _ _).mp (gr.symm _ _ hadj)
              exact Bool.noConfusion (Prod.mk.inj hxy).1
          · exact e1.Xset_indep u v hu1 hv1 hadj)
      (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have hpx : cubeParity x = e.p0 := cubeListByParity_mem.mp hx
        refine ⟨e1.core (cubeFlip0 x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [e1.Xset_core_iff, cubeFlip0_parity, hpx]
          simp only [e1, CubeStarEmb.face]; cases e.p0 <;> rfl
        · rw [e0.Xset_core_iff, hpx]
          simp only [e0, CubeStarEmb.face]; cases e.p0 <;> rfl
        · intro h
          rcases h with ⟨y, hy, _⟩ | ⟨y, hy, _⟩
          · have := e.core_inj _ _ hy; exact Bool.noConfusion (Prod.mk.inj this).1
          · exact e.core_ne_leaf _ _ hy
        · rw [e1.Xset_core_iff, hpx]
          simp only [e1, CubeStarEmb.face]; cases e.p0 <;> decide
        · intro h
          rcases h with ⟨y, hy, _⟩ | ⟨y, hy, _⟩
          · have := e.core_inj _ _ hy; exact Bool.noConfusion (Prod.mk.inj this).1
          · exact e.core_ne_leaf _ _ hy
        · exact (e1.core_adj_iff _ _).mpr (cubeFlip0_adj x)
        · exact (e.core_adj_iff _ _).mpr (Or.inl ⟨by decide, rfl⟩)
        · intro u v hu hv hadj
          rcases hu with rfl | ⟨hu1, hune⟩ <;> rcases hv with rfl | ⟨hv1, hvne⟩
          · exact gr.irrefl _ hadj
          · rcases hv1 with ⟨y, rfl, _⟩ | ⟨y, rfl, _⟩
            · have ha := (e.core_adj_iff _ _).mp hadj
              rcases ha with ⟨_, rfl⟩ | ⟨hfalse, _⟩
              · exact hvne rfl
              · exact Bool.noConfusion hfalse
            · have hxy := (e.leaf_adj_iff _ _).mp hadj
              exact Bool.noConfusion (Prod.mk.inj hxy).1
          · rcases hu1 with ⟨y, rfl, _⟩ | ⟨y, rfl, _⟩
            · have ha := (e.core_adj_iff _ _).mp (gr.symm _ _ hadj)
              rcases ha with ⟨_, rfl⟩ | ⟨hfalse, _⟩
              · exact hune rfl
              · exact Bool.noConfusion hfalse
            · have hxy := (e.leaf_adj_iff _ _).mp (gr.symm _ _ hadj)
              exact Bool.noConfusion (Prod.mk.inj hxy).1
          · exact e0.Xset_indep u v hu1 hv1 hadj)
    -- Identify lists in hglue with e0, e1, e:
    have hB0 : pairs12.map Prod.fst = e0.Blist := by
      simp only [pairs12, CubeStarEmb.Blist, e0, CubeStarEmb.face, List.map_map, Function.comp_def]
      cases e.p0 <;> rfl
    have hA1 : pairs12.map Prod.snd = e1.Alist := by
      simp only [pairs12, CubeStarEmb.Alist, e1, CubeStarEmb.face, List.map_map, Function.comp_def]
      cases e.p0 <;> rfl
    have hB1 : pairs21.map Prod.fst = e1.Blist := by
      simp only [pairs21, CubeStarEmb.Blist, e1, CubeStarEmb.face, List.map_map, Function.comp_def]
      cases e.p0 <;> rfl
    have hA0 : pairs21.map Prod.snd = e0.Alist := by
      simp only [pairs21, CubeStarEmb.Alist, e0, CubeStarEmb.face, List.map_map, Function.comp_def]
      cases e.p0 <;> rfl
    have hBe : e.Blist = e0.Blist ++ e1.Blist := by
      unfold CubeStarEmb.Blist
      rw [cubeListByParity_succ, List.map_append, List.map_map, List.map_map]
      simp only [e0, e1, CubeStarEmb.face, Function.comp_def]
      cases e.p0 <;> rfl
    have hAe : e.Alist = e0.Alist ++ e1.Alist := by
      unfold CubeStarEmb.Alist
      rw [cubeListByParity_succ, List.map_append, List.map_map, List.map_map]
      simp only [e0, e1, CubeStarEmb.face, Function.comp_def]
      cases e.p0 <;> rfl
    have hBrEq : bracket f (Union e0.Xset e1.Xset) e.Blist e.Alist = bracket f e.Xset e.Blist e.Alist := by
      unfold bracket
      congr 1
      · exact G.listSum_map_eq_of_eq e.Blist _ _ (fun b _ => f.ext _ _ (fun v => by
          simp only [Insert]; exact or_congr_right (e.Xset_face_union v)))
      · exact G.listSum_map_eq_of_eq e.Alist _ _ (fun a _ => f.ext _ _ (fun v => by
          simp only [Erase]; exact and_congr_left (fun _ => e.Xset_face_union v)))
    simp only [List.map_nil, List.nil_append] at hglue
    rw [hB0, hA1, hB1, hA0, ← hBe, ← hAe, hBrEq] at hglue
    have hcnt : pairs12.length + pairs21.length = 2 ^ (d + 1) := by
      simp only [pairs12, pairs21, List.length_map]
      rw [cubeListByParity_length, cubeListByParity_length, Nat.pow_succ, Nat.mul_two]
    rw [hcnt] at hglue
    -- Combine hglue with ih0 + ih1:
    have hsum_ih := G.add_le_add ih0 ih1
    have hCoreEq : e.CoreList = e0.CoreList ++ e1.CoreList := by
      simp [CubeStarEmb.CoreList, cubeList, List.map_append, List.map_map]
      rfl
    rw [hCoreEq, List.map_append, G.listSum_append]
    have hstep := G.le_trans _ _ _ (G.add_le_add_right (G.nsmul ((d + 1) * 2 ^ d + (d + 1) * 2 ^ d) G.one) hglue)
      (by
        rw [G.nsmul_add]
        rw [G.add_add_add_comm] at hsum_ih
        exact hsum_ih)
    rw [G.add_assoc, ← G.nsmul_add] at hstep
    have harith : 2 ^ (d + 1) + ((d + 1) * 2 ^ d + (d + 1) * 2 ^ d) = (d + 2) * 2 ^ (d + 1) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    rw [harith] at hstep
    exact hstep

/-- Key symmetry: summing over `cubeListByParity (d + 1) (!p)` equals summing over
    `cubeListByParity (d + 1) p` composed with `cubeFlip0`, because they are `L1 ++ L2` vs `L2 ++ L1`. -/
theorem listSum_cubeListByParity_flip0 {R : Type} (G : OrdAddGroup R) (d : Nat) (p : Bool)
    (g : Cube (d + 1) → R) :
    G.listSum ((cubeListByParity (d + 1) (!p)).map g) =
      G.listSum ((cubeListByParity (d + 1) p).map (fun x => g (cubeFlip0 x))) := by
  rw [cubeListByParity_succ, cubeListByParity_succ]
  simp only [List.map_append, G.listSum_append, List.map_map, Function.comp_def, cubeFlip0,
    Bool.not_false, Bool.not_true, Bool.not_not]
  exact G.add_comm _ _

/-- Embedding of layer `i : Fin k` into `Ggraph d k`. -/
def layerEmb (d k : Nat) (i : Fin k) : CubeStarEmb (Ggraph d k) d where
  core := fun x => ⟨i, x, false⟩
  leaf := fun x => ⟨i, x, true⟩
  p0 := decide (i.val % 2 = 1)
  core_inj := fun _ _ h => by injection h
  leaf_inj := fun _ _ h => by injection h
  core_ne_leaf := fun _ _ h => by injection h with _ _ hb; exact Bool.noConfusion hb
  core_adj_iff := fun x y => by
    constructor
    · intro h
      rcases h with ⟨_, _, hb⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, _, hstep⟩
      · exact False.elim (hb rfl)
      · exact ha
      · rcases hstep with h1 | h1 <;> (simp only at h1; omega)
    · intro ha
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, ha⟩)
  leaf_adj_iff := fun x y => by
    constructor
    · intro h
      rcases h with ⟨_, hc, _⟩ | ⟨_, hv, _, _⟩ | ⟨_, hv, _, _⟩
      · exact hc
      · exact Bool.noConfusion hv
      · exact Bool.noConfusion hv
    · intro hxy
      exact Or.inl ⟨rfl, hxy, Bool.false_ne_true⟩
  leaf_indep := fun x y h => by
    rcases h with ⟨_, _, hb⟩ | ⟨hu, _, _, _⟩ | ⟨hu, _, _, _⟩
    · exact hb rfl
    · exact Bool.noConfusion hu
    · exact Bool.noConfusion hu

/-- The `X`-set of layers `0 .. m - 1` in `Ggraph d k`. -/
def prefixX (d k m : Nat) : Vertex d k → Prop :=
  fun v => v.layer.val < m ∧ vParity v = false

def prefixA (d k : Nat) : (m : Nat) → m ≤ k → List (Vertex d k)
  | 0, _ => []
  | m + 1, hm => prefixA d k m (Nat.le_of_succ_le hm) ++ (layerEmb d k ⟨m, hm⟩).Alist

def prefixB (d k : Nat) : (m : Nat) → m ≤ k → List (Vertex d k)
  | 0, _ => []
  | m + 1, hm => prefixB d k m (Nat.le_of_succ_le hm) ++ (layerEmb d k ⟨m, hm⟩).Blist

def prefixCore (d k : Nat) : (m : Nat) → m ≤ k → List (Vertex d k)
  | 0, _ => []
  | m + 1, hm => prefixCore d k m (Nat.le_of_succ_le hm) ++ (layerEmb d k ⟨m, hm⟩).CoreList

theorem layerEmb_Xset_iff (d k : Nat) (i : Fin k) (v : Vertex d k) :
    (layerEmb d k i).Xset v ↔ v.layer = i ∧ vParity v = false := by
  simp only [CubeStarEmb.Xset, layerEmb, vParity]
  constructor
  · rintro (⟨x, rfl, hp⟩ | ⟨x, rfl, hp⟩)
    · refine ⟨rfl, ?_⟩
      cases h1 : decide (i.val % 2 = 1) <;> cases h2 : cubeParity x <;> simp_all
    · refine ⟨rfl, ?_⟩
      cases h1 : decide (i.val % 2 = 1) <;> cases h2 : cubeParity x <;> simp_all
  · rintro ⟨hl, hp⟩
    rcases v with ⟨vl, vc, vb⟩
    simp only at hl hp
    subst hl
    cases vb
    · exact Or.inl ⟨vc, rfl, by
        cases h1 : decide (vl.val % 2 = 1) <;> cases h2 : cubeParity vc <;> simp_all⟩
    · exact Or.inr ⟨vc, rfl, by
        cases h1 : decide (vl.val % 2 = 1) <;> cases h2 : cubeParity vc <;> simp_all⟩

theorem prefixX_succ_iff (d k m : Nat) (hm : m < k) (v : Vertex d k) :
    Union (prefixX d k m) (layerEmb d k ⟨m, hm⟩).Xset v ↔ prefixX d k (m + 1) v := by
  simp only [Union, prefixX, layerEmb_Xset_iff]
  constructor
  · rintro (⟨hlt, hp⟩ | ⟨hl, hp⟩)
    · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
    · exact ⟨by rw [hl]; exact Nat.lt_succ_self m, hp⟩
  · rintro ⟨hlt, hp⟩
    by_cases h : v.layer.val < m
    · exact Or.inl ⟨h, hp⟩
    · have heq : v.layer.val = m := by omega
      exact Or.inr ⟨Fin.ext heq, hp⟩

theorem prefixA_length (d k : Nat) : ∀ (m : Nat) (hm : m ≤ k),
    (prefixA (d + 1) k m hm).length = m * 2 ^ d
  | 0, _ => by simp [prefixA]
  | m + 1, hm => by
    simp only [prefixA, List.length_append, CubeStarEmb.Alist, List.length_map,
      prefixA_length d k m (Nat.le_of_succ_le hm)]
    rw [cubeListByParity_length, Nat.succ_mul]

theorem prefixB_length (d k : Nat) : ∀ (m : Nat) (hm : m ≤ k),
    (prefixB (d + 1) k m hm).length = m * 2 ^ d
  | 0, _ => by simp [prefixB]
  | m + 1, hm => by
    simp only [prefixB, List.length_append, CubeStarEmb.Blist, List.length_map,
      prefixB_length d k m (Nat.le_of_succ_le hm)]
    rw [cubeListByParity_length, Nat.succ_mul]

theorem prefixCore_length (d k : Nat) : ∀ (m : Nat) (hm : m ≤ k),
    (prefixCore d k m hm).length = m * 2 ^ d
  | 0, _ => by simp [prefixCore]
  | m + 1, hm => by
    simp only [prefixCore, List.length_append, CubeStarEmb.CoreList, List.length_map,
      cubeList_length, prefixCore_length d k m (Nat.le_of_succ_le hm)]
    rw [Nat.succ_mul]

theorem prefixA_mem_X (d k : Nat) : ∀ (m : Nat) (hm : m ≤ k) (v : Vertex d k),
    v ∈ prefixA d k m hm → prefixX d k m v
  | 0, _, _, h => nomatch h
  | m + 1, hm, v, h => by
    rw [prefixA, List.mem_append] at h
    rcases h with h1 | h2
    · have ⟨hlt, hp⟩ := prefixA_mem_X d k m (Nat.le_of_succ_le hm) v h1
      exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
    · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
      have hpx := cubeListByParity_mem.mp hx
      refine ⟨Nat.lt_succ_self m, ?_⟩
      simp only [layerEmb, vParity] at hpx ⊢
      cases h1 : decide (m % 2 = 1) <;> cases h2 : cubeParity x <;> simp_all

theorem prefixB_parity (d k : Nat) : ∀ (m : Nat) (hm : m ≤ k) (v : Vertex d k),
    v ∈ prefixB d k m hm → v.layer.val < m ∧ vParity v = true
  | 0, _, _, h => nomatch h
  | m + 1, hm, v, h => by
    rw [prefixB, List.mem_append] at h
    rcases h with h1 | h2
    · have ⟨hlt, hp⟩ := prefixB_parity d k m (Nat.le_of_succ_le hm) v h1
      exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
    · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
      have hpx := cubeListByParity_mem.mp hx
      refine ⟨Nat.lt_succ_self m, ?_⟩
      simp only [layerEmb, vParity] at hpx ⊢
      cases h1 : decide (m % 2 = 1) <;> cases h2 : cubeParity x <;> simp_all

theorem map_fst_zip_eq {α β : Type} : ∀ (l1 : List α) (l2 : List β),
    l1.length = l2.length → (List.zip l1 l2).map Prod.fst = l1
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1
    exact map_fst_zip_eq as bs (Nat.succ.inj h)

theorem map_snd_zip_eq {α β : Type} : ∀ (l1 : List α) (l2 : List β),
    l1.length = l2.length → (List.zip l1 l2).map Prod.snd = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1
    exact map_snd_zip_eq as bs (Nat.succ.inj h)

theorem mem_zip_mem {α β : Type} {l1 : List α} {l2 : List β} {p : α × β}
    (h : p ∈ List.zip l1 l2) : p.1 ∈ l1 ∧ p.2 ∈ l2 := by
  induction l1 generalizing l2 with
  | nil => simp at h
  | cons a as ih =>
    cases l2 with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | htail
      · exact ⟨List.Mem.head _, List.Mem.head _⟩
      · have ⟨h1, h2⟩ := ih htail
        exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

/-- **Multi-Layer Lower Bound** (induction on `m` layers `1 ≤ m ≤ k` in `G_{d+1, k}`):
    `[[X_m, B_m, A_m]] + (m * (d + 1) + 2 * (m - 1)) * 2^d • 1 ≤ ∑_{v ∈ Core_m} f(v)`. -/
theorem multi_layer_lb {R : Type} {G : OrdAddGroup R} (d k : Nat)
    (f : ShannonFunc (Ggraph (d + 1) k) G) :
    ∀ (m : Nat) (hm : m + 1 ≤ k),
      G.le (G.add (bracket f (prefixX (d + 1) k (m + 1))
                             (prefixB (d + 1) k (m + 1) hm)
                             (prefixA (d + 1) k (m + 1) hm))
                  (G.nsmul (((m + 1) * (d + 1) + 2 * m) * 2 ^ d) G.one))
           (G.listSum ((prefixCore (d + 1) k (m + 1) hm).map (fun v => f.val (Singleton v))))
  | 0, hm => by
    -- Base case m = 0 (1 layer: layer 0):
    have h1 := single_layer_lb f d (layerEmb (d + 1) k ⟨0, hm⟩)
    have hX : ∀ v, (layerEmb (d + 1) k ⟨0, hm⟩).Xset v ↔ prefixX (d + 1) k 1 v := by
      intro v
      rw [layerEmb_Xset_iff]
      simp only [prefixX]
      constructor
      · rintro ⟨hl, hp⟩; exact ⟨by rw [hl]; exact Nat.zero_lt_one, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨Fin.ext (by simp only; omega), hp⟩
    have hBr : bracket f (prefixX (d + 1) k 1)
                 (prefixB (d + 1) k 1 hm) (prefixA (d + 1) k 1 hm) =
               bracket f (layerEmb (d + 1) k ⟨0, hm⟩).Xset
                 (layerEmb (d + 1) k ⟨0, hm⟩).Blist (layerEmb (d + 1) k ⟨0, hm⟩).Alist := by
      simp only [prefixB, prefixA, List.nil_append]
      unfold bracket
      congr 1
      · exact G.listSum_map_eq_of_eq _ _ _ (fun b _ => f.ext _ _ (fun v => by
          simp only [Insert]; exact or_congr_right (hX v).symm))
      · exact G.listSum_map_eq_of_eq _ _ _ (fun a _ => f.ext _ _ (fun v => by
          simp only [Erase]; exact and_congr_left (fun _ => (hX v).symm)))
    rw [hBr]
    simp only [prefixCore, List.nil_append, Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
    exact h1
  | m + 1, hm => by
    -- Step from m + 1 layers (0..m) to m + 2 layers (0..m+1):
    have hm1 : m + 1 ≤ k := Nat.le_of_succ_le hm
    have hm0 : m ≤ k := Nat.le_of_succ_le hm1
    have ih := multi_layer_lb d k f m hm1
    let eNew := layerEmb (d + 1) k ⟨m + 1, hm⟩
    let ePrev := layerEmb (d + 1) k ⟨m, hm1⟩
    have hNew := single_layer_lb f d eNew
    -- Parity flip between layer m and layer m + 1:
    have hp_flip : eNew.p0 = !ePrev.p0 := by
      simp only [eNew, ePrev, layerEmb]
      by_cases hmod : m % 2 = 1
      · have hmod2 : (m + 1) % 2 ≠ 1 := by omega
        simp [hmod, hmod2]
      · have hmod2 : (m + 1) % 2 = 1 := by omega
        simp [hmod, hmod2]
    -- Define pairsU (layers 0..m-1), pairs12 (layer m B -> layer m+1 A), pairs21 (layer m+1 B -> layer m A)
    let pairsU := List.zip (prefixB (d + 1) k m hm0) (prefixA (d + 1) k m hm0)
    let pairs12 := (cubeListByParity (d + 1) (!ePrev.p0)).map (fun x => (ePrev.core x, eNew.core x))
    let pairs21 := (cubeListByParity (d + 1) ePrev.p0).map (fun x => (eNew.core x, ePrev.core x))
    have hlen : pairs12.length = pairs21.length := by
      simp only [pairs12, pairs21, List.length_map]
      rw [cubeListByParity_length, cubeListByParity_length]
    have hglue := gluing_lemma f (prefixX (d + 1) k (m + 1)) eNew.Xset pairsU pairs12 pairs21 hlen
      -- hU: unmatched pairs in layers 0..m-1
      (by
        intro p hp
        have ⟨hb_mem, ha_mem⟩ := mem_zip_mem hp
        have ⟨ha_lt, ha_par⟩ := prefixA_mem_X (d + 1) k m hm0 p.2 ha_mem
        have ⟨hb_lt, hb_par⟩ := prefixB_parity (d + 1) k m hm0 p.1 hb_mem
        refine ⟨⟨Nat.lt_succ_of_lt ha_lt, ha_par⟩, ?_, ?_, ?_⟩
        · rw [layerEmb_Xset_iff]; rintro ⟨hl, _⟩; have : p.2.layer.val = m + 1 := congrArg Fin.val hl; omega
        · rintro ⟨_, hpf⟩; rw [hb_par] at hpf; exact Bool.noConfusion hpf
        · rw [layerEmb_Xset_iff]; rintro ⟨hl, _⟩; have : p.1.layer.val = m + 1 := congrArg Fin.val hl; omega)
      -- h12: b = ePrev.core x (layer m, parity true) matched to a' = eNew.core x (layer m+1, parity false)
      (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have hpx : cubeParity x = !ePrev.p0 := cubeListByParity_mem.mp hx
        refine ⟨ePrev.core (cubeFlip0 x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- a1 ∈ prefixX (m+1)
          refine ⟨Nat.lt_succ_self m, ?_⟩
          simp only [ePrev, layerEmb, vParity, cubeFlip0_parity, hpx]
          cases h1 : decide (m % 2 = 1) <;> rfl
        · -- a2 ∈ eNew.Xset
          rw [eNew.Xset_core_iff, hp_flip, hpx]
        · -- a2 ∉ prefixX (m+1)
          rintro ⟨hlt, _⟩; simp [eNew, layerEmb] at hlt
        · -- b ∉ prefixX (m+1)
          rintro ⟨_, hpf⟩
          simp only [ePrev, layerEmb, vParity, hpx] at hpf
          cases h1 : decide (m % 2 = 1) <;> simp_all
        · -- b ∉ eNew.Xset
          rw [layerEmb_Xset_iff]; rintro ⟨hl, _⟩
          have : m = m + 1 := congrArg Fin.val hl; omega
        · -- adj b a1
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl, cubeFlip0_adj x⟩)
        · -- adj b a2
          exact Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inl rfl⟩)
        · -- IsIndep (Insert b (Erase a2 eNew.Xset))
          intro u v hu hv hadj
          rcases hu with rfl | ⟨hu1, hune⟩ <;> rcases hv with rfl | ⟨hv1, hvne⟩
          · exact (Ggraph (d + 1) k).irrefl _ hadj
          · rw [layerEmb_Xset_iff] at hv1
            rcases hadj with ⟨hl, _, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, hv_leaf, hc, _⟩
            · have : m = m + 1 := congrArg Fin.val (hl.trans hv1.1); omega
            · have : m = m + 1 := congrArg Fin.val (hl.trans hv1.1); omega
            · apply hvne
              rcases v with ⟨vl, vc, vb⟩
              simp only [ePrev, eNew, layerEmb] at hv1 hv_leaf hc ⊢
              have hvl : vl = ⟨m + 1, hm⟩ := hv1.1
              subst hvl; subst hv_leaf; subst hc; rfl
          · rw [layerEmb_Xset_iff] at hu1
            have hadj' := (Ggraph (d + 1) k).symm _ _ hadj
            rcases hadj' with ⟨hl, _, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, hu_leaf, hc, _⟩
            · have : m = m + 1 := congrArg Fin.val (hl.trans hu1.1); omega
            · have : m = m + 1 := congrArg Fin.val (hl.trans hu1.1); omega
            · apply hune
              rcases u with ⟨ul, uc, ub⟩
              simp only [ePrev, eNew, layerEmb] at hu1 hu_leaf hc ⊢
              have hul : ul = ⟨m + 1, hm⟩ := hu1.1
              subst hul; subst hu_leaf; subst hc; rfl
          · exact eNew.Xset_indep u v hu1 hv1 hadj)
      -- h21: b' = eNew.core x (layer m+1, parity true) matched to a = ePrev.core x (layer m, parity false)
      (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have hpx : cubeParity x = ePrev.p0 := cubeListByParity_mem.mp hx
        refine ⟨eNew.core (cubeFlip0 x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- a2 ∈ eNew.Xset
          rw [eNew.Xset_core_iff, cubeFlip0_parity, hpx, hp_flip]
        · -- a1 ∈ prefixX (m+1)
          refine ⟨Nat.lt_succ_self m, ?_⟩
          simp only [ePrev, layerEmb, vParity, hpx]
          cases h1 : decide (m % 2 = 1) <;> rfl
        · -- a1 ∉ eNew.Xset
          rw [layerEmb_Xset_iff]; rintro ⟨hl, _⟩
          have : m = m + 1 := congrArg Fin.val hl; omega
        · -- b' ∉ eNew.Xset
          rw [eNew.Xset_core_iff, hpx, hp_flip]
          cases ePrev.p0 <;> decide
        · -- b' ∉ prefixX (m+1)
          rintro ⟨hlt, _⟩; simp [eNew, layerEmb] at hlt
        · -- adj b' a2
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl, cubeFlip0_adj x⟩)
        · -- adj b' a1
          exact Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inr rfl⟩)
        · -- IsIndep (Insert b' (Erase a1 (prefixX (m+1))))
          intro u v hu hv hadj
          rcases hu with rfl | ⟨hu1, hune⟩ <;> rcases hv with rfl | ⟨hv1, hvne⟩
          · exact (Ggraph (d + 1) k).irrefl _ hadj
          · rcases hadj with ⟨hl, _, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, hv_leaf, hc, hstep⟩
            · have : m + 1 = v.layer.val := congrArg Fin.val hl; have := hv1.1; omega
            · have : m + 1 = v.layer.val := congrArg Fin.val hl; have := hv1.1; omega
            · have hvl_eq : v.layer.val = m := by
                have := hv1.1
                rcases hstep with h1 | h1 <;> simp [eNew, layerEmb] at h1 <;> omega
              apply hvne
              rcases v with ⟨vl, vc, vb⟩
              simp only [ePrev, eNew, layerEmb] at hv_leaf hc hvl_eq ⊢
              have hvl : vl = ⟨m, hm1⟩ := Fin.ext hvl_eq
              subst hvl; subst hv_leaf; subst hc; rfl
          · have hadj' := (Ggraph (d + 1) k).symm _ _ hadj
            rcases hadj' with ⟨hl, _, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, hu_leaf, hc, hstep⟩
            · have : m + 1 = u.layer.val := congrArg Fin.val hl; have := hu1.1; omega
            · have : m + 1 = u.layer.val := congrArg Fin.val hl; have := hu1.1; omega
            · have hul_eq : u.layer.val = m := by
                have := hu1.1
                rcases hstep with h1 | h1 <;> simp [eNew, layerEmb] at h1 <;> omega
              apply hune
              rcases u with ⟨ul, uc, ub⟩
              simp only [ePrev, eNew, layerEmb] at hu_leaf hc hul_eq ⊢
              have hul : ul = ⟨m, hm1⟩ := Fin.ext hul_eq
              subst hul; subst hu_leaf; subst hc; rfl
          · exact isIndep_of_same_parity false (prefixX (d + 1) k (m + 1)) (fun _ hw => hw.2)
              u v hu1 hv1 hadj)
    -- Identify the lists in hglue:
    have hU_len : (prefixB (d + 1) k m hm0).length = (prefixA (d + 1) k m hm0).length := by
      rw [prefixB_length, prefixA_length]
    have hU_fst : pairsU.map Prod.fst = prefixB (d + 1) k m hm0 := map_fst_zip_eq _ _ hU_len
    have hU_snd : pairsU.map Prod.snd = prefixA (d + 1) k m hm0 := map_snd_zip_eq _ _ hU_len
    have h12_fst : pairs12.map Prod.fst = ePrev.Blist := by
      simp [pairs12, CubeStarEmb.Blist, List.map_map, Function.comp_def]
    have h12_snd : pairs12.map Prod.snd = eNew.Alist := by
      simp only [pairs12, CubeStarEmb.Alist, List.map_map, Function.comp_def, hp_flip]
    have h21_fst : pairs21.map Prod.fst = eNew.Blist := by
      simp only [pairs21, CubeStarEmb.Blist, List.map_map, Function.comp_def, hp_flip, Bool.not_not]
    have h21_snd : pairs21.map Prod.snd = ePrev.Alist := by
      simp [pairs21, CubeStarEmb.Alist, List.map_map, Function.comp_def]
    have hBrUnion :
        bracket f (Union (prefixX (d + 1) k (m + 1)) eNew.Xset)
          (prefixB (d + 1) k (m + 2) hm) (prefixA (d + 1) k (m + 2) hm) =
        bracket f (prefixX (d + 1) k (m + 2))
          (prefixB (d + 1) k (m + 2) hm) (prefixA (d + 1) k (m + 2) hm) := by
      unfold bracket
      congr 1
      · exact G.listSum_map_eq_of_eq _ _ _ (fun b _ => f.ext _ _ (fun v => by
          simp only [Insert]; exact or_congr_right (prefixX_succ_iff (d + 1) k (m + 1) hm v)))
      · exact G.listSum_map_eq_of_eq _ _ _ (fun a _ => f.ext _ _ (fun v => by
          simp only [Erase]; exact and_congr_left (fun _ => prefixX_succ_iff (d + 1) k (m + 1) hm v)))
    rw [hU_fst, hU_snd, h12_fst, h12_snd, h21_fst, h21_snd] at hglue
    change G.le (G.add (bracket f (Union (prefixX (d + 1) k (m + 1)) eNew.Xset)
                          (prefixB (d + 1) k (m + 2) hm) (prefixA (d + 1) k (m + 2) hm))
                       (G.nsmul (pairs12.length + pairs21.length) G.one))
                (G.add (bracket f (prefixX (d + 1) k (m + 1))
                          (prefixB (d + 1) k (m + 1) hm1) (prefixA (d + 1) k (m + 1) hm1))
                       (bracket f eNew.Xset eNew.Blist eNew.Alist)) at hglue
    rw [hBrUnion] at hglue
    have hcnt : pairs12.length + pairs21.length = 2 * 2 ^ d := by
      simp only [pairs12, pairs21, List.length_map]
      rw [cubeListByParity_length, cubeListByParity_length, Nat.two_mul]
    rw [hcnt] at hglue
    -- Combine hglue with ih + hNew:
    have hsum_ih := G.add_le_add ih hNew
    have hstep := G.le_trans _ _ _
      (G.add_le_add_right (G.nsmul (((m + 1) * (d + 1) + 2 * m) * 2 ^ d + (d + 1) * 2 ^ d) G.one) hglue)
      (by
        rw [G.nsmul_add]
        rw [G.add_add_add_comm] at hsum_ih
        exact hsum_ih)
    rw [G.add_assoc, ← G.nsmul_add] at hstep
    have harith : 2 * 2 ^ d + (((m + 1) * (d + 1) + 2 * m) * 2 ^ d + (d + 1) * 2 ^ d) =
                  ((m + 2) * (d + 1) + 2 * (m + 1)) * 2 ^ d := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    rw [harith] at hstep
    change G.le _ (G.listSum ((prefixCore (d + 1) k (m + 1) hm1 ++ eNew.CoreList).map
                                (fun v => f.val (Singleton v))))
    rw [List.map_append, G.listSum_append]
    exact hstep

/-- Single-pair leaf finalization (Gyarmati-Ligeti (3.11)):
    If `X` is independent, `a ∈ X`, `b` is adjacent to `a`, `y` is a private leaf of `a`
    (so `Insert y (Erase a X)` is independent), then `2 • 1 ≤ f(b X) - f(X - a)`. -/
theorem leaf_pair_ineq {V R : Type} {gr : Graph V} {G : OrdAddGroup R}
    (f : ShannonFunc gr G) (X : V → Prop) (a b y : V)
    (ha : X a) (hX_ind : IsIndep gr X)
    (hab : gr.adj a b) (hay : gr.adj a y)
    (hy_ind : IsIndep gr (Insert y (Erase a X))) :
    G.le (G.nsmul 2 G.one) (G.sub (f.val (Insert b X)) (f.val (Erase a X))) := by
  have hy_not_X : ¬ X y := fun h => hX_ind a y ha h hay
  -- (1) f(X) + 1 ≤ f(b X)  (strong mono)
  have h1 : G.le (G.add (f.val X) G.one) (f.val (Insert b X)) :=
    f.strong_mono X (Insert b X) (fun _ hv => Or.inr hv) hX_ind
      ⟨a, b, Or.inr ha, Or.inl rfl, hab⟩
  -- (2) f(y (X - a)) + 1 ≤ f(y X)  (strong mono)
  have h2 : G.le (G.add (f.val (Insert y (Erase a X))) G.one) (f.val (Insert y X)) :=
    f.strong_mono (Insert y (Erase a X)) (Insert y X)
      (fun _ hv => by rcases hv with rfl | ⟨h, _⟩; exact Or.inl rfl; exact Or.inr h)
      hy_ind ⟨a, y, Or.inr ha, Or.inl rfl, hay⟩
  -- (3) f(y X) + f(X - a) ≤ f(y (X - a)) + f(X)  (submod on Insert y (Erase a X) and X)
  have h3 : G.le (G.add (f.val (Insert y X)) (f.val (Erase a X)))
                 (G.add (f.val (Insert y (Erase a X))) (f.val X)) := by
    have hs := f.submod (Insert y (Erase a X)) X
    have hU : f.val (Union (Insert y (Erase a X)) X) = f.val (Insert y X) := by
      apply f.ext; intro v
      simp only [Union, Insert, Erase]
      constructor
      · rintro ((rfl | ⟨h, _⟩) | h)
        · exact Or.inl rfl
        · exact Or.inr h
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
    have hI : f.val (Inter (Insert y (Erase a X)) X) = f.val (Erase a X) := by
      apply f.ext; intro v
      simp only [Inter, Insert, Erase]
      constructor
      · rintro ⟨rfl | ⟨h, hne⟩, hv⟩
        · exact False.elim (hy_not_X hv)
        · exact ⟨h, hne⟩
      · rintro ⟨h, hne⟩
        exact ⟨Or.inr ⟨h, hne⟩, h⟩
    rw [hU, hI] at hs
    exact hs
  -- Combine (1) + (2) + (3):
  -- f(X) + 1 + f(y(X-a)) + 1 + f(yX) + f(X-a) ≤ f(bX) + f(yX) + f(y(X-a)) + f(X)
  have h12 := G.add_le_add h1 h2
  have h123 := G.add_le_add h12 h3
  -- Cancel f(X) + f(y(X-a)) + f(yX) and move f(X-a) to RHS:
  apply G.le_of_add_le_add_right (c := G.add (f.val (Erase a X))
    (G.add (f.val X) (G.add (f.val (Insert y (Erase a X))) (f.val (Insert y X)))))
  generalize f.val X = FX at h123 ⊢
  generalize f.val (Insert b X) = FBX at h123 ⊢
  generalize f.val (Insert y (Erase a X)) = FYXa at h123 ⊢
  generalize f.val (Insert y X) = FYX at h123 ⊢
  generalize f.val (Erase a X) = FXa at h123 ⊢
  have hLHS : G.add (G.nsmul 2 G.one) (G.add FXa (G.add FX (G.add FYXa FYX))) =
              G.add (G.add (G.add FX G.one) (G.add FYXa G.one)) (G.add FYX FXa) := by
    simp only [OrdAddGroup.nsmul_succ, OrdAddGroup.nsmul_zero, G.zero_add]
    rw [G.add_add_add_comm FX G.one FYXa G.one, G.add_comm (G.add FX FYXa) (G.add G.one G.one),
      G.add_assoc (G.add G.one G.one), G.add_comm FXa, G.add_comm FYX FXa]
    congr 1
    rw [G.add_comm (G.add FX FYXa), G.add_assoc FXa, ← G.add_assoc FX FYXa FYX,
      G.add_comm (G.add FX FYXa) FYX, G.add_comm FXa, G.add_assoc]
  have hRHS : G.add (G.sub FBX FXa) (G.add FXa (G.add FX (G.add FYXa FYX))) =
              G.add (G.add FBX FYX) (G.add FYXa FX) := by
    rw [← G.add_assoc (G.sub FBX FXa) FXa, G.sub_add_cancel,
      G.add_comm FYXa FYX, G.add_left_comm FX FYX FYXa, ← G.add_assoc FBX FYX,
      G.add_comm FX FYXa]
  rw [hLHS, hRHS]
  exact h123

/-- **Leaf Finalization Lemma** (Gyarmati-Ligeti Lemma 3.3 for all `k` layers of `G_{d+1, k}`):
    `(2 * k * 2^d) • 1 ≤ [[X, B, A]]`. -/
theorem leaf_bracket_lb {R : Type} {G : OrdAddGroup R} (d k : Nat)
    (f : ShannonFunc (Ggraph (d + 1) k) G) :
    ∀ (m : Nat) (hm : m ≤ k),
      G.le (G.nsmul (2 * m * 2 ^ d) G.one)
           (bracket f (prefixX (d + 1) k k)
                      (prefixB (d + 1) k m hm)
                      (prefixA (d + 1) k m hm))
  | 0, _ => by
    simp only [Nat.mul_zero, Nat.zero_mul, OrdAddGroup.nsmul_zero, prefixB, prefixA, bracket,
      List.map_nil, OrdAddGroup.listSum_nil, OrdAddGroup.sub, G.neg_zero, G.add_zero]
    exact G.le_refl _
  | m + 1, hm => by
    have hm0 : m ≤ k := Nat.le_of_succ_le hm
    have ih := leaf_bracket_lb d k f m hm0
    let e := layerEmb (d + 1) k ⟨m, hm⟩
    let X := prefixX (d + 1) k k
    have hX_ind : IsIndep (Ggraph (d + 1) k) X :=
      isIndep_of_same_parity false X (fun _ hv => hv.2)
    -- Bound the layer-m bracket: 2 * 2^d ≤ [[X, e.Blist, e.Alist]]
    have hlayer : G.le (G.nsmul (2 * 2 ^ d) G.one) (bracket f X e.Blist e.Alist) := by
      unfold bracket
      simp only [CubeStarEmb.Blist, CubeStarEmb.Alist, List.map_map, Function.comp_def]
      rw [listSum_cubeListByParity_flip0 G d e.p0 (fun x => f.val (Insert (e.core x) X))]
      rw [← G.listSum_map_sub]
      have hlen : (cubeListByParity (d + 1) e.p0).length = 2 ^ d := cubeListByParity_length d e.p0
      have hconst : G.nsmul (2 * 2 ^ d) G.one =
          G.listSum ((cubeListByParity (d + 1) e.p0).map (fun _ => G.nsmul 2 G.one)) := by
        rw [G.listSum_map_const, hlen, ← G.nsmul_mul, Nat.mul_comm]
      rw [hconst]
      apply G.listSum_map_le
      intro x hx
      have hpx : cubeParity x = e.p0 := cubeListByParity_mem.mp hx
      apply leaf_pair_ineq f X (e.core x) (e.core (cubeFlip0 x)) (e.leaf x)
      · refine ⟨hm, ?_⟩
        simp only [e, layerEmb, vParity, hpx]
        cases decide (m % 2 = 1) <;> rfl
      · exact hX_ind
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, cubeFlip0_adj x⟩)
      · exact Or.inl ⟨rfl, rfl, Bool.false_ne_true⟩
      · -- IsIndep (Insert (e.leaf x) (Erase (e.core x) X))
        intro u v hu hv hadj
        rcases hu with rfl | ⟨hu1, hune⟩ <;> rcases hv with rfl | ⟨hv1, hvne⟩
        · exact (Ggraph (d + 1) k).irrefl _ hadj
        · rcases hadj with ⟨hl, hc, hb⟩ | ⟨hu_l, _, _, _⟩ | ⟨hu_l, _, _, _⟩
          · apply hvne
            rcases v with ⟨vl, vc, vb⟩
            simp only [e, layerEmb] at hl hc hb ⊢
            subst hl; subst hc
            cases vb
            · rfl
            · exact False.elim (hb rfl)
          · exact Bool.noConfusion hu_l
          · exact Bool.noConfusion hu_l
        · have hadj' := (Ggraph (d + 1) k).symm _ _ hadj
          rcases hadj' with ⟨hl, hc, hb⟩ | ⟨hu_l, _, _, _⟩ | ⟨hu_l, _, _, _⟩
          · apply hune
            rcases u with ⟨ul, uc, ub⟩
            simp only [e, layerEmb] at hl hc hb ⊢
            subst hl; subst hc
            cases ub
            · rfl
            · exact False.elim (hb rfl)
          · exact Bool.noConfusion hu_l
          · exact Bool.noConfusion hu_l
        · exact hX_ind u v hu1 hv1 hadj
    -- Add ih and hlayer:
    have hcomb := G.add_le_add ih hlayer
    rw [← G.nsmul_add] at hcomb
    have harith : 2 * m * 2 ^ d + 2 * 2 ^ d = 2 * (m + 1) * 2 ^ d := by
      rw [← Nat.add_mul, Nat.mul_add, Nat.mul_one]
    rw [harith] at hcomb
    have hBrAdd :
        G.add (bracket f X (prefixB (d + 1) k m hm0) (prefixA (d + 1) k m hm0))
              (bracket f X e.Blist e.Alist) =
        bracket f X (prefixB (d + 1) k (m + 1) hm) (prefixA (d + 1) k (m + 1) hm) := by
      simp only [prefixB, prefixA, bracket, List.map_append, G.listSum_append, OrdAddGroup.sub]
      rw [G.neg_add, G.add_add_add_comm]
    rw [hBrAdd] at hcomb
    exact hcomb

/-- **Main Lower Bound (Sum Form)** for `G_{d+1, k+1}` (`d_math = d + 1 ≥ 1`, `k_math = k + 1 ≥ 1`):
    For ANY Shannon polymatroid `f` realizing `G_{d+1, k+1}`,
      `((k + 1) * (d + 5) - 2) * 2^d • 1 ≤ ∑_{v ∈ Core(G_{d+1, k+1})} f({v})`. -/
theorem lower_bound_sum {R : Type} {G : OrdAddGroup R} (d k : Nat)
    (f : ShannonFunc (Ggraph (d + 1) (k + 1)) G) :
    G.le (G.nsmul (((k + 1) * (d + 5) - 2) * 2 ^ d) G.one)
         (G.listSum ((prefixCore (d + 1) (k + 1) (k + 1) (Nat.le_refl _)).map
                       (fun v => f.val (Singleton v)))) := by
  have hml := multi_layer_lb d (k + 1) f k (Nat.le_refl _)
  have hlf := leaf_bracket_lb d (k + 1) f (k + 1) (Nat.le_refl _)
  have hstep := G.le_trans _ _ _
    (G.add_le_add_right (G.nsmul (((k + 1) * (d + 1) + 2 * k) * 2 ^ d) G.one) hlf)
    hml
  rw [← G.nsmul_add] at hstep
  have harith : 2 * (k + 1) * 2 ^ d + ((k + 1) * (d + 1) + 2 * k) * 2 ^ d =
                ((k + 1) * (d + 5) - 2) * 2 ^ d := by
    rw [← Nat.add_mul]
    congr 1
    rw [Nat.mul_add (k + 1) d 1, Nat.mul_add (k + 1) d 5, Nat.mul_one]
    omega
  rw [harith] at hstep
  exact hstep

/-- **Main Lower Bound (Worst-Case Information Ratio)** for `G_{d+1, k+1}`:
    For ANY Shannon polymatroid `f` realizing `G_{d+1, k+1}` (including the normalized entropy
    `f(A) = H(ξ_A) / H(ξ_s)` of ANY perfect secret sharing scheme), there exists a vertex `v` with
      `((k + 1) * (d + 5) - 2) • 1 ≤ (2 * (k + 1)) • f({v})`,
    i.e., `f({v}) ≥ (d_math + 4) / 2 - 1 / k_math`. -/
theorem lower_bound_worst_case {R : Type} {G : OrdAddGroup R} (d k : Nat)
    (f : ShannonFunc (Ggraph (d + 1) (k + 1)) G) :
    ∃ v : Vertex (d + 1) (k + 1),
      G.le (G.nsmul (((k + 1) * (d + 5) - 2) * 2 ^ d) G.one)
           (G.nsmul ((2 * (k + 1)) * 2 ^ d) (f.val (Singleton v))) := by
  let coreL := prefixCore (d + 1) (k + 1) (k + 1) (Nat.le_refl _)
  have hlen : coreL.length = (2 * (k + 1)) * 2 ^ d := by
    simp only [coreL, prefixCore_length, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2, ← Nat.mul_assoc, Nat.mul_comm (k + 1) 2,
      ← Nat.mul_assoc]
  have hne : coreL ≠ [] := by
    intro heq
    have h0 : coreL.length = 0 := by rw [heq]; rfl
    rw [hlen] at h0
    have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hpos2 : 0 < (2 * (k + 1)) * 2 ^ d := Nat.mul_pos (by omega) hpos
    omega
  have ⟨v, _, hv⟩ := G.exists_max_ge_sum coreL hne (fun u => f.val (Singleton u))
  rw [hlen] at hv
  exact ⟨v, G.le_trans _ _ _ (lower_bound_sum d k f) hv⟩

/-! ## Part 5: Explicit Perfect Linear (XOR) Secret Sharing Scheme for G_{d+1, k+1} -/

/-- Flip coordinate `j : Fin d` of `Cube d`. -/
def cubeFlip : {d : Nat} → Fin d → Cube d → Cube d
  | 0, j, _ => Fin.elim0 j
  | _ + 1, ⟨0, _⟩, (b, x) => (!b, x)
  | _ + 1, ⟨j + 1, hj⟩, (b, x) => (b, cubeFlip ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x)

theorem cubeFlip_involutive : ∀ {d : Nat} (j : Fin d) (x : Cube d),
    cubeFlip j (cubeFlip j x) = x
  | 0, j, _ => Fin.elim0 j
  | _ + 1, ⟨0, _⟩, (b, x) => by simp [cubeFlip]
  | _ + 1, ⟨j + 1, hj⟩, (b, x) => by
    simp only [cubeFlip]
    rw [cubeFlip_involutive ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x]

theorem cubeFlip_adj : ∀ {d : Nat} (j : Fin d) (x : Cube d),
    cubeAdj x (cubeFlip j x)
  | 0, j, _ => Fin.elim0 j
  | _ + 1, ⟨0, _⟩, (b, x) => Or.inl ⟨by cases b <;> simp, rfl⟩
  | _ + 1, ⟨j + 1, hj⟩, (b, x) => Or.inr ⟨rfl, cubeFlip_adj ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x⟩

theorem cubeAdj_exists_flip : ∀ {d : Nat} {x y : Cube d},
    cubeAdj x y → ∃ j : Fin d, y = cubeFlip j x
  | 0, _, _, h => False.elim h
  | _ + 1, (b1, x1), (b2, x2), Or.inl ⟨hb, hx⟩ => by
    subst hx
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
    simp only [cubeFlip]
    cases b1 <;> cases b2 <;> simp_all
  | _ + 1, (b1, x1), (b2, x2), Or.inr ⟨hb, ha⟩ => by
    subst hb
    have ⟨j, hj⟩ := cubeAdj_exists_flip ha
    refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
    simp only [cubeFlip, hj]

/-- Secret space: `2 * (k + 1)` bits. -/
abbrev Secret (k : Nat) := Fin (2 * (k + 1)) → Bool

/-- Randomness space: one `2 * (k + 1)`-bit mask per core vertex `(i, x)`. -/
abbrev Rand (d k : Nat) := Fin (k + 1) → Cube (d + 1) → Fin (2 * (k + 1)) → Bool

/-- Helper: `finRange n` has length `n`. -/
theorem length_finRange (n : Nat) : (List.finRange n).length = n := List.length_finRange

/-- Helper: `flatMap` over a list where every mapped list has constant length `c`. -/
theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb)), Nat.succ_mul]
    exact Nat.add_comm _ _

/-- Center bits of core vertex `(i, x)`: `r i x t` for `0 ≤ t < 2 * (k + 1)`. -/
def centerBits {d k : Nat} (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) : List Bool :=
  (List.finRange (2 * (k + 1))).map (fun t => r i x t)

/-- Horizontal masked bits received by core vertex `(i, x)` from its `d + 1` cube neighbors. -/
def horizBits {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) : List Bool :=
  let off : Nat := if vParity (⟨i, x, false⟩ : Vertex (d + 1) (k + 1)) then 0 else k + 1
  (List.finRange (d + 1)).flatMap (fun j =>
    (List.finRange (k + 1)).map (fun t =>
      let idx : Fin (2 * (k + 1)) := ⟨off + t.val, by
        simp only [off]; split <;> omega⟩
      xor (r i (cubeFlip j x) idx) (s idx)))

/-- Vertical masked bits received by core vertex `(i, x)` from layer `i - 1` (`2 * i.val` bits). -/
def vertDownBits {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) : List Bool :=
  if hi : 0 < i.val then
    (List.finRange (2 * i.val)).map (fun t =>
      let idx : Fin (2 * (k + 1)) := ⟨t.val, by omega⟩
      xor (r ⟨i.val - 1, by omega⟩ x idx) (s idx))
  else []

/-- Vertical masked bits received by core vertex `(i, x)` from layer `i + 1` (`2 * (k - i.val)` bits). -/
def vertUpBits {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) : List Bool :=
  if hi : i.val < k then
    (List.finRange (2 * (k - i.val))).map (fun t =>
      let idx : Fin (2 * (k + 1)) := ⟨2 * i.val + 2 + t.val, by omega⟩
      xor (r ⟨i.val + 1, by omega⟩ x idx) (s idx))
  else []

/-- Leaf masked bits received by leaf vertex `(i, x, true)` (`2 * (k + 1)` bits). -/
def leafBits {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) : List Bool :=
  (List.finRange (2 * (k + 1))).map (fun t => xor (r i x t) (s t))

/-- The explicit share map of our perfect XOR secret sharing scheme for `G_{d+1, k+1}`. -/
def share {d k : Nat} (s : Secret k) (r : Rand d k) (v : Vertex (d + 1) (k + 1)) : List Bool :=
  match v.isLeaf with
  | true => leafBits s r v.layer v.coord
  | false =>
      centerBits r v.layer v.coord ++
      horizBits s r v.layer v.coord ++
      vertDownBits s r v.layer v.coord ++
      vertUpBits s r v.layer v.coord

theorem centerBits_length {d k : Nat} (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) :
    (centerBits r i x).length = 2 * (k + 1) := by
  simp [centerBits, List.length_finRange]

theorem horizBits_length {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) :
    (horizBits s r i x).length = (d + 1) * (k + 1) := by
  unfold horizBits
  rw [length_flatMap_const _ _ (k + 1) (fun _ _ => by simp [List.length_finRange])]
  simp [List.length_finRange]

theorem vertDownBits_length {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) :
    (vertDownBits s r i x).length = 2 * i.val := by
  unfold vertDownBits
  split
  · simp [List.length_finRange]
  · rename_i h; simp only [List.length_nil]; omega

theorem vertUpBits_length {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) :
    (vertUpBits s r i x).length = 2 * (k - i.val) := by
  unfold vertUpBits
  split
  · simp [List.length_finRange]
  · rename_i h; have := i.isLt; simp only [List.length_nil]; omega

theorem leafBits_length {d k : Nat} (s : Secret k) (r : Rand d k) (i : Fin (k + 1)) (x : Cube (d + 1)) :
    (leafBits s r i x).length = 2 * (k + 1) := by
  simp [leafBits, List.length_finRange]

/-- **Exact Share Length Bound**: Every vertex in `G_{d+1, k+1}` receives at most
    `(k + 1) * (d + 5) - 2` bits (exact equality for every core vertex, `2*(k+1)` for every leaf). -/
theorem scheme_share_length {d k : Nat} (s : Secret k) (r : Rand d k) (v : Vertex (d + 1) (k + 1)) :
    (share s r v).length ≤ (k + 1) * (d + 5) - 2 := by
  unfold share
  cases v.isLeaf
  · simp only [List.length_append, centerBits_length, horizBits_length,
      vertDownBits_length, vertUpBits_length]
    have hi : v.layer.val ≤ k := Nat.le_of_lt_succ v.layer.isLt
    have hmul : (d + 1) * (k + 1) + 2 * (k + 1) + 2 * v.layer.val + 2 * (k - v.layer.val) =
                (k + 1) * (d + 5) - 2 := by
      rw [Nat.mul_comm (d + 1) (k + 1), Nat.mul_add (k + 1) d 1, Nat.mul_add (k + 1) d 5,
        Nat.mul_one]
      omega
    omega
  · simp only [leafBits_length]
    rw [Nat.mul_add (k + 1) d 5]
    omega

/-- Helper: if `(List.finRange n).map f = (List.finRange n).map g`, then `f t = g t`. -/
theorem map_finRange_eq_at {α : Type} {n : Nat} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) (t : Fin n) : f t = g t := by
  have h1 : t.val < ((List.finRange n).map f).length := by simp [List.length_finRange, t.isLt]
  have h2 : t.val < ((List.finRange n).map g).length := by simp [List.length_finRange, t.isLt]
  have hget := congrArg (fun l : List α => l[t.val]?) h
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hget
  simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq] at hget
  exact hget

/-- Helper: extracting element `j * c + t` from `(List.finRange a).flatMap (fun j => (List.finRange c).map (f j))`. -/
theorem getElem_flatMap_finRange {α : Type} (a c : Nat) (f : Fin a → Fin c → α)
    (j : Fin a) (t : Fin c) :
    ∃ (h : j.val * c + t.val < ((List.finRange a).flatMap (fun j' => (List.finRange c).map (f j'))).length),
      ((List.finRange a).flatMap (fun j' => (List.finRange c).map (f j')))[j.val * c + t.val]'h = f j t := by
  have hlen : ((List.finRange a).flatMap (fun j' => (List.finRange c).map (f j'))).length = a * c := by
    rw [length_flatMap_const _ _ c (fun _ _ => by simp [List.length_finRange])]
    simp [List.length_finRange]
  have hlt : j.val * c + t.val < a * c := by
    have h1 : (j.val + 1) * c ≤ a * c := Nat.mul_le_mul_right c j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨by rw [hlen]; exact hlt, ?_⟩
  induction a with
  | zero => exact Fin.elim0 j
  | succ a ih =>
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.finRange_succ, List.flatMap_cons]
      rw [List.getElem_append_left (by simp [List.length_finRange, t.isLt])]
      simp [List.getElem_finRange]
    | succ j' =>
      simp only [List.finRange_succ, List.flatMap_cons]
      have hlen0 : ((List.finRange c).map (f 0)).length = c := by
        simp [List.length_finRange]
      have hge : c ≤ (j' + 1) * c + t.val := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem_append_right (by rw [hlen0]; exact hge)]
      have hsub : (j' + 1) * c + t.val - ((List.finRange c).map (f 0)).length = j' * c + t.val := by
        rw [hlen0, Nat.add_mul, Nat.one_mul]; omega
      simp only [hsub, List.flatMap_map]
      exact ih (fun j0 t0 => f j0.succ t0) ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
        (by
          rw [length_flatMap_const _ _ c (fun _ _ => by simp [List.length_finRange])]
          simp [List.length_finRange])
        (by
          have h1 : (j' + 1) * c ≤ a * c := Nat.mul_le_mul_right c (Nat.lt_of_succ_lt_succ hjv)
          rw [Nat.add_mul, Nat.one_mul] at h1; simp only; omega)

/-- Helper: a single `Bool` XOR identity. -/
theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

/-- Helper: splitting two equal concatenated lists of known lengths. -/
theorem append_eq_append_of_length_eq {α : Type} {l1 l2 r1 r2 : List α}
    (h : l1 ++ l2 = r1 ++ r2) (hlen : l1.length = r1.length) :
    l1 = r1 ∧ l2 = r2 := by
  induction l1 generalizing r1 with
  | nil =>
    cases r1 with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases r1 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      have ⟨h1, h2⟩ := ih h.2 (Nat.succ.inj hlen)
      exact ⟨by rw [h.1, h1], h2⟩

/-- Helper: extracting equality of components from equal core shares. -/
theorem core_share_eq_parts {d k : Nat} {s1 s2 : Secret k} {r1 r2 : Rand d k}
    {i : Fin (k + 1)} {x : Cube (d + 1)}
    (h : share s1 r1 ⟨i, x, false⟩ = share s2 r2 ⟨i, x, false⟩) :
    centerBits r1 i x = centerBits r2 i x ∧
    horizBits s1 r1 i x = horizBits s2 r2 i x ∧
    vertDownBits s1 r1 i x = vertDownBits s2 r2 i x ∧
    vertUpBits s1 r1 i x = vertUpBits s2 r2 i x := by
  unfold share at h
  simp only at h
  have ⟨h123, h4⟩ := append_eq_append_of_length_eq h (by
    simp [List.length_append, centerBits_length, horizBits_length, vertDownBits_length])
  have ⟨h12, h3⟩ := append_eq_append_of_length_eq h123 (by
    simp [List.length_append, centerBits_length, horizBits_length])
  have ⟨h1, h2⟩ := append_eq_append_of_length_eq h12 (by
    simp [centerBits_length])
  exact ⟨h1, h2, h3, h4⟩

/-- **Exact Reconstruction Theorem**: Every edge `{u, v}` of `G_{d+1, k+1}` uniquely
    determines the secret `s` from `(share s r u, share s r v)`! -/
theorem scheme_reconstruction_unique {d k : Nat} (u v : Vertex (d + 1) (k + 1))
    (hadj : vAdj u v) (s1 s2 : Secret k) (r1 r2 : Rand d k)
    (hu : share s1 r1 u = share s2 r2 u) (hv : share s1 r1 v = share s2 r2 v) :
    s1 = s2 := by
  funext t
  rcases hadj with ⟨hl, hc, hb⟩ | ⟨hu_c, hv_c, hl, ha⟩ | ⟨hu_c, hv_c, hc, hstep⟩
  · -- Case 1: Leaf edge
    rcases u with ⟨ui, ux, ub⟩
    rcases v with ⟨vi, vx, vb⟩
    simp only at hl hc hb
    subst hl; subst hc
    cases ub <;> cases vb
    · exact False.elim (hb rfl)
    · -- u is core, v is leaf
      have ⟨hcenter, _, _, _⟩ := core_share_eq_parts hu
      have hleaf : leafBits s1 r1 ui ux = leafBits s2 r2 ui ux := hv
      have hrc : r1 ui ux t = r2 ui ux t := map_finRange_eq_at hcenter t
      have hrl : xor (r1 ui ux t) (s1 t) = xor (r2 ui ux t) (s2 t) := map_finRange_eq_at hleaf t
      rw [hrc] at hrl
      have := congrArg (xor (r2 ui ux t)) hrl
      rw [xor_cancel_left, xor_cancel_left] at this
      exact this
    · -- u is leaf, v is core
      have ⟨hcenter, _, _, _⟩ := core_share_eq_parts hv
      have hleaf : leafBits s1 r1 ui ux = leafBits s2 r2 ui ux := hu
      have hrc : r1 ui ux t = r2 ui ux t := map_finRange_eq_at hcenter t
      have hrl : xor (r1 ui ux t) (s1 t) = xor (r2 ui ux t) (s2 t) := map_finRange_eq_at hleaf t
      rw [hrc] at hrl
      have := congrArg (xor (r2 ui ux t)) hrl
      rw [xor_cancel_left, xor_cancel_left] at this
      exact this
    · exact False.elim (hb rfl)
  · -- Case 2: Horizontal cube edge
    rcases u with ⟨ui, ux, ub⟩
    rcases v with ⟨vi, vx, vb⟩
    simp only at hu_c hv_c hl ha
    subst hu_c; subst hv_c; subst hl
    have ⟨hc_u, hh_u, _, _⟩ := core_share_eq_parts hu
    have ⟨hc_v, hh_v, _, _⟩ := core_share_eq_parts hv
    have ⟨j, hj⟩ := cubeAdj_exists_flip ha
    have hj_sym : ux = cubeFlip j vx := by rw [hj, cubeFlip_involutive]
    have hpar_ne : vParity (⟨ui, ux, false⟩ : Vertex (d + 1) (k + 1)) ≠
                   vParity (⟨ui, vx, false⟩ : Vertex (d + 1) (k + 1)) :=
      vAdj_parity _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl, ha⟩))
    -- Helper to extract center bit for u and v:
    have hr_u : r1 ui ux t = r2 ui ux t := map_finRange_eq_at hc_u t
    have hr_v : r1 ui vx t = r2 ui vx t := map_finRange_eq_at hc_v t
    -- Split on whether t.val < k + 1 or t.val ≥ k + 1, and on parity of u:
    by_cases ht : t.val < k + 1
    · -- Bit t is in {0, ..., k}, received by whichever of u, v has parity true!
      cases hpu : vParity (⟨ui, ux, false⟩ : Vertex (d + 1) (k + 1))
      · -- u has parity false => v has parity true => v receives xor (r ui ux t) (s t)
        have hpv : vParity (⟨ui, vx, false⟩ : Vertex (d + 1) (k + 1)) = true := by
          cases h : vParity (⟨ui, vx, false⟩ : Vertex (d + 1) (k + 1))
          · exact False.elim (hpar_ne (hpu.trans h.symm))
          · rfl
        unfold horizBits at hh_v
        simp only [hpv, ↓reduceIte, Nat.zero_add] at hh_v
        have ⟨h1, hg1⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r1 ui (cubeFlip j' vx) ⟨t'.val, by omega⟩) (s1 ⟨t'.val, by omega⟩)) j ⟨t.val, ht⟩
        have ⟨h2, hg2⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r2 ui (cubeFlip j' vx) ⟨t'.val, by omega⟩) (s2 ⟨t'.val, by omega⟩)) j ⟨t.val, ht⟩
        have heq : xor (r1 ui ux t) (s1 t) = xor (r2 ui ux t) (s2 t) := by
          have hget := congrArg (fun l : List Bool => l[j.val * (k + 1) + t.val]?) hh_v
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hg1, hg2] at hget
          injection hget with hget'
          simpa only [← hj_sym] using hget'
        rw [hr_u] at heq
        have := congrArg (xor (r2 ui ux t)) heq
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this
      · -- u has parity true => u receives xor (r ui vx t) (s t)
        unfold horizBits at hh_u
        simp only [hpu, ↓reduceIte, Nat.zero_add] at hh_u
        have ⟨h1, hg1⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r1 ui (cubeFlip j' ux) ⟨t'.val, by omega⟩) (s1 ⟨t'.val, by omega⟩)) j ⟨t.val, ht⟩
        have ⟨h2, hg2⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r2 ui (cubeFlip j' ux) ⟨t'.val, by omega⟩) (s2 ⟨t'.val, by omega⟩)) j ⟨t.val, ht⟩
        have heq : xor (r1 ui vx t) (s1 t) = xor (r2 ui vx t) (s2 t) := by
          have hget := congrArg (fun l : List Bool => l[j.val * (k + 1) + t.val]?) hh_u
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hg1, hg2] at hget
          injection hget with hget'
          simpa only [← hj] using hget'
        rw [hr_v] at heq
        have := congrArg (xor (r2 ui vx t)) heq
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this
    · -- Bit t is in {k+1, ..., 2k+1}, received by whichever of u, v has parity false!
      have ht' : t.val - (k + 1) < k + 1 := by omega
      have ht_eq : (⟨k + 1 + (t.val - (k + 1)), by omega⟩ : Fin (2 * (k + 1))) = t :=
        Fin.ext (by simp only; omega)
      cases hpu : vParity (⟨ui, ux, false⟩ : Vertex (d + 1) (k + 1))
      · -- u has parity false => u receives xor (r ui vx t) (s t)
        unfold horizBits at hh_u
        simp only [hpu, Bool.false_eq_true, ↓reduceIte] at hh_u
        have ⟨h1, hg1⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r1 ui (cubeFlip j' ux) ⟨k + 1 + t'.val, by omega⟩) (s1 ⟨k + 1 + t'.val, by omega⟩))
          j ⟨t.val - (k + 1), ht'⟩
        have ⟨h2, hg2⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r2 ui (cubeFlip j' ux) ⟨k + 1 + t'.val, by omega⟩) (s2 ⟨k + 1 + t'.val, by omega⟩))
          j ⟨t.val - (k + 1), ht'⟩
        have heq : xor (r1 ui vx t) (s1 t) = xor (r2 ui vx t) (s2 t) := by
          have hget := congrArg (fun l : List Bool => l[j.val * (k + 1) + (t.val - (k + 1))]?) hh_u
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hg1, hg2] at hget
          injection hget with hget'
          simpa only [← hj, ht_eq] using hget'
        rw [hr_v] at heq
        have := congrArg (xor (r2 ui vx t)) heq
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this
      · -- u has parity true => v has parity false => v receives xor (r ui ux t) (s t)
        have hpv : vParity (⟨ui, vx, false⟩ : Vertex (d + 1) (k + 1)) = false := by
          cases h : vParity (⟨ui, vx, false⟩ : Vertex (d + 1) (k + 1))
          · rfl
          · exact False.elim (hpar_ne (hpu.trans h.symm))
        unfold horizBits at hh_v
        simp only [hpv, Bool.false_eq_true, ↓reduceIte] at hh_v
        have ⟨h1, hg1⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r1 ui (cubeFlip j' vx) ⟨k + 1 + t'.val, by omega⟩) (s1 ⟨k + 1 + t'.val, by omega⟩))
          j ⟨t.val - (k + 1), ht'⟩
        have ⟨h2, hg2⟩ := getElem_flatMap_finRange (d + 1) (k + 1)
          (fun j' t' => xor (r2 ui (cubeFlip j' vx) ⟨k + 1 + t'.val, by omega⟩) (s2 ⟨k + 1 + t'.val, by omega⟩))
          j ⟨t.val - (k + 1), ht'⟩
        have heq : xor (r1 ui ux t) (s1 t) = xor (r2 ui ux t) (s2 t) := by
          have hget := congrArg (fun l : List Bool => l[j.val * (k + 1) + (t.val - (k + 1))]?) hh_v
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hg1, hg2] at hget
          injection hget with hget'
          simpa only [← hj_sym, ht_eq] using hget'
        rw [hr_u] at heq
        have := congrArg (xor (r2 ui ux t)) heq
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this
  · -- Case 3: Vertical path edge
    rcases u with ⟨ui, ux, ub⟩
    rcases v with ⟨vi, vx, vb⟩
    simp only at hu_c hv_c hc hstep
    subst hu_c; subst hv_c; subst hc
    have ⟨hc_u, _, hd_u, hup_u⟩ := core_share_eq_parts hu
    have ⟨hc_v, _, hd_v, hup_v⟩ := core_share_eq_parts hv
    have hr_u : r1 ui ux t = r2 ui ux t := map_finRange_eq_at hc_u t
    have hr_v : r1 vi ux t = r2 vi ux t := map_finRange_eq_at hc_v t
    -- Helper lemma for lower layer `lo` and upper layer `hi` with `lo.val + 1 = hi.val`:
    have vert_rec : ∀ (lo hi : Fin (k + 1)), lo.val + 1 = hi.val →
        r1 lo ux t = r2 lo ux t → r1 hi ux t = r2 hi ux t →
        vertDownBits s1 r1 hi ux = vertDownBits s2 r2 hi ux →
        vertUpBits s1 r1 lo ux = vertUpBits s2 r2 lo ux →
        s1 t = s2 t := by
      intro lo hi hlt hrl hrh hdown hup
      by_cases ht : t.val < 2 * hi.val
      · -- Covered by vertDownBits at hi (from lo = hi - 1)!
        have hpos : 0 < hi.val := by omega
        unfold vertDownBits at hdown
        simp only [hpos, ↓reduceDIte] at hdown
        have hget := map_finRange_eq_at hdown ⟨t.val, ht⟩
        have hlo_eq : (⟨hi.val - 1, by omega⟩ : Fin (k + 1)) = lo := Fin.ext (by simp only; omega)
        rw [hlo_eq] at hget
        have hidx : (⟨t.val, by omega⟩ : Fin (2 * (k + 1))) = t := Fin.ext rfl
        rw [hidx, hrl] at hget
        have := congrArg (xor (r2 lo ux t)) hget
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this
      · -- Covered by vertUpBits at lo (from hi = lo + 1)!
        have hlo_lt : lo.val < k := by have := hi.isLt; omega
        unfold vertUpBits at hup
        simp only [hlo_lt, ↓reduceDIte] at hup
        have ht' : t.val - (2 * lo.val + 2) < 2 * (k - lo.val) := by omega
        have hget := map_finRange_eq_at hup ⟨t.val - (2 * lo.val + 2), ht'⟩
        have hhi_eq : (⟨lo.val + 1, by omega⟩ : Fin (k + 1)) = hi := Fin.ext hlt
        rw [hhi_eq] at hget
        have hidx : (⟨2 * lo.val + 2 + (t.val - (2 * lo.val + 2)), by omega⟩ : Fin (2 * (k + 1))) = t :=
          Fin.ext (by simp only; omega)
        rw [hidx, hrh] at hget
        have := congrArg (xor (r2 hi ux t)) hget
        rw [xor_cancel_left, xor_cancel_left] at this
        exact this
    rcases hstep with h1 | h1
    · exact vert_rec ui vi h1 hr_u hr_v hd_v hup_u
    · exact vert_rec vi ui h1 hr_v hr_u hd_u hup_v

/-- Explicit randomness involution for perfect secrecy on any independent set `I`. -/
noncomputable def shiftRand {d k : Nat} (I : Vertex (d + 1) (k + 1) → Prop)
    (s1 s2 : Secret k) (r : Rand d k) : Rand d k :=
  fun i x t =>
    if @Decidable.decide (I ⟨i, x, false⟩) (Classical.propDecidable _)
    then r i x t
    else xor (r i x t) (xor (s1 t) (s2 t))

theorem xor_shift_cancel (a b c : Bool) : xor (xor a (xor b c)) c = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_shift_invol (a b c : Bool) : xor (xor a (xor b c)) (xor b c) = a := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `shiftRand I s1 s2` is an involution (hence a bijection on `Rand d k`). -/
theorem shiftRand_involutive {d k : Nat} (I : Vertex (d + 1) (k + 1) → Prop)
    (s1 s2 : Secret k) (r : Rand d k) :
    shiftRand I s1 s2 (shiftRand I s1 s2 r) = r := by
  funext i x t
  unfold shiftRand
  split
  · rfl
  · exact xor_shift_invol _ _ _

/-- **Perfect Secrecy Theorem**: For EVERY independent set `I` of `G_{d+1, k+1}` and ANY
    two secrets `s1, s2`, the bijection `shiftRand I s1 s2` on the randomness space
    leaves the share of EVERY vertex `v ∈ I` completely unchanged while changing the secret
    from `s1` to `s2`. Thus `{share v : v ∈ I}` is statistically independent of the secret! -/
theorem scheme_perfect_secrecy {d k : Nat} (I : Vertex (d + 1) (k + 1) → Prop)
    (hI : IsIndep (Ggraph (d + 1) (k + 1)) I)
    (s1 s2 : Secret k) (r : Rand d k) (v : Vertex (d + 1) (k + 1)) (hv : I v) :
    share s2 (shiftRand I s1 s2 r) v = share s1 r v := by
  have hshift_not : ∀ (i : Fin (k + 1)) (x : Cube (d + 1)) (t : Fin (2 * (k + 1))),
      ¬ I ⟨i, x, false⟩ →
      xor (shiftRand I s1 s2 r i x t) (s2 t) = xor (r i x t) (s1 t) := by
    intro i x t hnot
    unfold shiftRand
    have hdec : @Decidable.decide (I ⟨i, x, false⟩) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) hnot
    rw [hdec]
    exact xor_shift_cancel _ _ _
  have hshift_in : ∀ (i : Fin (k + 1)) (x : Cube (d + 1)) (t : Fin (2 * (k + 1))),
      I ⟨i, x, false⟩ →
      shiftRand I s1 s2 r i x t = r i x t := by
    intro i x t hin
    unfold shiftRand
    have hdec : @Decidable.decide (I ⟨i, x, false⟩) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) hin
    rw [hdec]
    rfl
  rcases v with ⟨vi, vx, vb⟩
  unfold share
  cases vb
  · -- Core vertex `⟨vi, vx, false⟩ ∈ I`
    simp only
    congr 1; congr 1; congr 1
    · -- centerBits: unchanged because ⟨vi, vx, false⟩ ∈ I
      unfold centerBits
      apply List.map_congr_left
      intro t _
      exact hshift_in vi vx t hv
    · -- horizBits: every neighbor ⟨vi, cubeFlip j vx, false⟩ ∉ I
      unfold horizBits
      have hfm : ∀ {α β : Type} (l : List α) (f g : α → List β),
          (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := by
        intro α β l f g hfg
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, hfg a (List.Mem.head _),
            ih (fun b hb => hfg b (List.Mem.tail _ hb))]
      apply hfm
      intro j _
      apply List.map_congr_left
      intro t _
      apply hshift_not
      intro hmem
      exact hI _ _ hv hmem (Or.inr (Or.inl ⟨rfl, rfl, rfl, cubeFlip_adj j vx⟩))
    · -- vertDownBits: layer vi - 1 neighbor ∉ I
      unfold vertDownBits
      split
      · rename_i hpos
        apply List.map_congr_left
        intro t _
        apply hshift_not
        intro hmem
        exact hI _ _ hv hmem (Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inr (by simp; omega)⟩))
      · rfl
    · -- vertUpBits: layer vi + 1 neighbor ∉ I
      unfold vertUpBits
      split
      · rename_i hlt
        apply List.map_congr_left
        intro t _
        apply hshift_not
        intro hmem
        exact hI _ _ hv hmem (Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inl (by simp)⟩))
      · rfl
  · -- Leaf vertex `⟨vi, vx, true⟩ ∈ I`: its core neighbor `⟨vi, vx, false⟩ ∉ I`!
    simp only
    unfold leafBits
    apply List.map_congr_left
    intro t _
    apply hshift_not
    intro hmem
    exact hI _ _ hv hmem (Or.inl ⟨rfl, rfl, Bool.false_ne_true.symm⟩)

/-! ## Part 6: Exact Resolution of Csirmaz (2008) Open Problems -/

/-- Positive rational number `num / den` (`den > 0`). -/
structure RatPos where
  num : Nat
  den : Nat
  den_pos : 0 < den

def RatPos.eq (p q : RatPos) : Prop := p.num * q.den = q.num * p.den
def RatPos.lt (p q : RatPos) : Prop := p.num * q.den < q.num * p.den

/-- A positive rational `q = num / den` is in the **graph spectrum** `Spec` iff there exists
    a finite graph `gr` on vertex type `V` whose exact optimal worst-case information ratio
    `R(gr)` equals `q`:
    1. **Lower bound (`R(gr) ≥ q`)**: For EVERY ordered abelian group `(R, G)` and EVERY
       Shannon polymatroid `f` realizing `gr`, there exists a vertex `v : V` and `M > 0`
       such that `(q.num * M) • 1 ≤ (q.den * M) • f({v})`.
    2. **Upper bound (`R(gr) ≤ q`)**: There exists an explicit perfect secret sharing scheme
       over `Bool` realizing `gr` with secret length `q.den` bits, exact reconstruction on
       every edge, bijective perfect secrecy on every independent set, and every vertex share
       having length `≤ q.num` bits. -/
def InGraphSpectrum (q : RatPos) : Prop :=
  ∃ (V : Type) (gr : Graph V),
    (∀ (R : Type) (G : OrdAddGroup R) (f : ShannonFunc gr G),
      ∃ (v : V) (M : Nat), 0 < M ∧
        G.le (G.nsmul (q.num * M) G.one) (G.nsmul (q.den * M) (f.val (Singleton v)))) ∧
    (∃ (RandTy : Type) (sh : (Fin q.den → Bool) → RandTy → V → List Bool),
      (∀ s r v, (sh s r v).length ≤ q.num) ∧
      (∀ u v, gr.adj u v → ∀ s1 s2 r1 r2,
        sh s1 r1 u = sh s2 r2 u → sh s1 r1 v = sh s2 r2 v → s1 = s2) ∧
      (∀ (I : V → Prop), IsIndep gr I → ∀ s1 s2,
        ∃ (φ : RandTy → RandTy),
          (∀ r, φ (φ r) = r) ∧
          (∀ r v, I v → sh s2 (φ r) v = sh s1 r v)))

/-- **Main Spectrum Theorem**: For all `d ≥ 1` (`d_math = d + 1`) and `k ≥ 1` (`k_math = k + 1`),
    the exact rational `((k + 1) * (d + 5) - 2) / (2 * (k + 1)) = (d_math + 4) / 2 - 1 / k_math`
    belongs to the graph spectrum, witnessed by `G_{d+1, k+1}`. -/
theorem inGraphSpectrum_G (d k : Nat) :
    InGraphSpectrum ⟨(k + 1) * (d + 5) - 2, 2 * (k + 1), by omega⟩ := by
  refine ⟨Vertex (d + 1) (k + 1), Ggraph (d + 1) (k + 1), ?_, ?_⟩
  · intro R G f
    have ⟨v, hv⟩ := lower_bound_worst_case d k f
    exact ⟨v, 2 ^ d, Nat.pow_pos (by decide), hv⟩
  · refine ⟨Rand d k, @share d k, ?_, ?_, ?_⟩
    · exact fun s r v => scheme_share_length s r v
    · exact fun u v hadj s1 s2 r1 r2 hu hv => scheme_reconstruction_unique u v hadj s1 s2 r1 r2 hu hv
    · intro I hI s1 s2
      exact ⟨shiftRand I s1 s2,
        shiftRand_involutive I s1 s2,
        fun r v hv => scheme_perfect_secrecy I hI s1 s2 r v hv⟩

/-- **Resolution of Csirmaz (2008), Slide 23, Open Problem 1**:
    "Find any value in the spectrum not listed above" (listed: `1`, `2 - 1/m`, `m/2`).
    The rational `13 / 6` belongs to the graph spectrum (achieved by the 12-vertex graph
    `G_{1, 3}`), and `13 / 6` is NOT equal to `1`, NOT of the form `2 - 1 / m`, and
    NOT of the form `m / 2` for any positive integer `m`. -/
theorem csirmaz_slide23_problem1 :
    let q13_6 : RatPos := ⟨13, 6, by decide⟩
    InGraphSpectrum q13_6 ∧
    ¬ RatPos.eq q13_6 ⟨1, 1, by decide⟩ ∧
    (∀ (m : Nat) (hm : 0 < m), ¬ RatPos.eq q13_6 ⟨2 * m - 1, m, hm⟩) ∧
    (∀ m : Nat, ¬ RatPos.eq q13_6 ⟨m, 2, by decide⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact inGraphSpectrum_G 0 2
  · intro h; change 13 * 1 = 1 * 6 at h; omega
  · intro m hm h; change 13 * m = (2 * m - 1) * 6 at h; omega
  · intro m h; change 13 * 2 = m * 6 at h; omega

/-- **Resolution of Csirmaz (2008), Slide 23, Open Problem 2**:
    "Find another limit point in the spectrum" (beyond the previously known limit point `2`).
    EVERY half-integer `n / 2 ≥ 5 / 2` is a limit point of the graph spectrum:
    for every `N ≥ 1`, there exists `q ∈ Spec` strictly below `n / 2` and within `1 / N` of `n / 2`
    (specifically `q = R(G_{n - 4, N + 1}) = n / 2 - 1 / (N + 1)`). -/
theorem csirmaz_slide23_problem2_half_integers (n : Nat) (hn : 5 ≤ n) (N : Nat) (hN : 0 < N) :
    ∃ q : RatPos,
      InGraphSpectrum q ∧
      RatPos.lt q ⟨n, 2, by decide⟩ ∧
      -- `n / 2 - q < 1 / N`, i.e., `q > (n * N - 2) / (2 * N)`
      RatPos.lt ⟨n * N - 2, 2 * N, by omega⟩ q := by
  let d := n - 5
  let q : RatPos := ⟨(N + 1) * (d + 5) - 2, 2 * (N + 1), by omega⟩
  refine ⟨q, inGraphSpectrum_G d N, ?_, ?_⟩
  · unfold RatPos.lt
    have hd : d + 5 = n := by omega
    simp only [q, hd]
    have hpos : 2 ≤ (N + 1) * n := by
      have : 1 * 5 ≤ (N + 1) * n := Nat.mul_le_mul (by omega) hn
      omega
    have heq : n * (2 * (N + 1)) = (N + 1) * n * 2 := by
      rw [Nat.mul_comm 2 (N + 1), ← Nat.mul_assoc, Nat.mul_comm n (N + 1)]
    rw [heq]
    omega
  · unfold RatPos.lt
    have hd : d + 5 = n := by omega
    simp only [q, hd]
    have h1 : 2 ≤ n * N := by
      have : 5 * 1 ≤ n * N := Nat.mul_le_mul hn hN
      omega
    have h2 : 2 ≤ (N + 1) * n := by
      have : 1 * 5 ≤ (N + 1) * n := Nat.mul_le_mul (by omega) hn
      omega
    rw [Nat.sub_mul, Nat.sub_mul]
    have hbig : n * N * (2 * (N + 1)) = (N + 1) * n * (2 * N) := by
      rw [Nat.mul_comm 2 (N + 1), ← Nat.mul_assoc, Nat.mul_comm (n * N) (N + 1),
        ← Nat.mul_assoc, Nat.mul_assoc (N + 1) n N, Nat.mul_assoc (N + 1) (n * N) 2,
        Nat.mul_assoc (N + 1) n (2 * N), Nat.mul_comm 2 N, ← Nat.mul_assoc n N 2]
    rw [hbig]
    have hle1 : 2 * (2 * N) ≤ (N + 1) * n * (2 * N) := Nat.mul_le_mul_right _ h2
    have hle2 : 2 * (2 * (N + 1)) ≤ (N + 1) * n * (2 * N) := by
      rw [← hbig]
      exact Nat.mul_le_mul_right _ h1
    omega

/-- **Resolution of Csirmaz (2008), CECC'08 Abstract, Conjecture (c)**:
    Every integer `m ≥ 3` is a limit point of the graph spectrum (via `R(G_{2m - 4, k}) = m - 1/k → m`).
    Combined with trees (`2 - 1/k → 2`, Csirmaz-Tardos 2006), every integer `m ≥ 2` is a limit point. -/
theorem csirmaz_abstract_conjecture_c (m : Nat) (hm : 3 ≤ m) (N : Nat) (hN : 0 < N) :
    ∃ q : RatPos,
      InGraphSpectrum q ∧
      RatPos.lt q ⟨m, 1, by decide⟩ ∧
      RatPos.lt ⟨m * N - 1, N, hN⟩ q := by
  have ⟨q, hspec, hlt1, hlt2⟩ := csirmaz_slide23_problem2_half_integers (2 * m) (by omega) N hN
  refine ⟨q, hspec, ?_, ?_⟩
  · unfold RatPos.lt at hlt1 ⊢
    simp only at hlt1 ⊢
    rw [Nat.mul_one]
    rw [Nat.mul_assoc 2 m q.den] at hlt1
    omega
  · unfold RatPos.lt at hlt2 ⊢
    simp only at hlt2 ⊢
    have h1 : 1 ≤ m * N := by
      have : 3 * 1 ≤ m * N := Nat.mul_le_mul hm hN
      omega
    have hmul : 2 * m * N - 2 = 2 * (m * N - 1) := by
      rw [Nat.mul_assoc 2 m N]
      omega
    rw [hmul] at hlt2
    rw [Nat.mul_assoc 2 (m * N - 1) q.den, Nat.mul_comm 2 N, ← Nat.mul_assoc q.num N 2,
      Nat.mul_comm (q.num * N) 2] at hlt2
    omega

end CsirmazGraphSpectrum

#print axioms CsirmazGraphSpectrum.lower_bound_worst_case
#print axioms CsirmazGraphSpectrum.scheme_share_length
#print axioms CsirmazGraphSpectrum.scheme_reconstruction_unique
#print axioms CsirmazGraphSpectrum.scheme_perfect_secrecy
#print axioms CsirmazGraphSpectrum.inGraphSpectrum_G
#print axioms CsirmazGraphSpectrum.csirmaz_slide23_problem1
#print axioms CsirmazGraphSpectrum.csirmaz_slide23_problem2_half_integers
#print axioms CsirmazGraphSpectrum.csirmaz_abstract_conjecture_c

