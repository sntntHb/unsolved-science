/-
  Disproof of Conjecture 1 from:
  Ruriko Yoshida, "Open Problems on Connectivity of Fibers with Positive Margins
  in Multi-dimensional Contingency Tables",
  Journal of Algebraic Statistics, Vol. 1, No. 1, 2010, pp. 13-26.
  DOI: 10.18409/jas.v1i1.5

  Self-contained pure Lean 4 (Init-only, zero external imports).
-/

namespace YoshidaConj1

/-! ## 1. Commutative Rings, Integral Domains, and Ideals -/

class CRing (R : Type) extends Zero R, One R, Add R, Neg R, Mul R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

class IDomain (R : Type) extends CRing R where
  one_ne_zero : (1 : R) ≠ 0
  mul_eq_zero : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0

instance [CRing R] : Sub R := ⟨fun a b => a + (-b)⟩

section CRingLemmas
variable {R : Type} [CRing R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [CRing.add_comm]; exact CRing.zero_add a

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [CRing.add_comm]; exact CRing.add_left_neg a

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem mul_one (a : R) : a * 1 = a := by
  rw [CRing.mul_comm]; exact CRing.one_mul a

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← CRing.left_distrib, CRing.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [CRing.mul_comm]; exact mul_zero a

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (CRing.zero_add 0)

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (CRing.add_left_neg a)

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := CRing.add_assoc _ _ _
    _ = a + ((b + (-b)) + (-a)) := by
        rw [CRing.add_comm (-a) (-b), ← CRing.add_assoc b (-b) (-a)]
    _ = a + (0 + (-a)) := by rw [add_right_neg]
    _ = a + (-a) := by rw [CRing.zero_add]
    _ = 0 := add_right_neg a

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, CRing.zero_add]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, CRing.left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [CRing.mul_comm, mul_sub, CRing.mul_comm c a, CRing.mul_comm c b]

theorem sub_eq_zero_iff (a b : R) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a + (-b)) + b = 0 + b := congrArg (fun x => x + b) h
    rw [CRing.add_assoc, CRing.add_left_neg, add_zero, CRing.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

def pow [CRing R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pow a n * a

theorem pow_zero (a : R) : pow a 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : pow a (n + 1) = pow a n * a := rfl
theorem pow_one (a : R) : pow a 1 = a := CRing.one_mul a
theorem pow_two (a : R) : pow a 2 = a * a := by
  rw [pow_succ, pow_one]

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => finSum k f + f k

theorem finSum_zero (f : Nat → R) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → R) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_eq_zero {n : Nat} {f : Nat → R} (h : ∀ i, i < n → f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), add_zero]

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum_zero, CRing.zero_add]
  | succ k ih =>
    simp only [finSum_succ, ih]
    calc (finSum k f + finSum k g) + (f k + g k)
        = finSum k f + (finSum k g + (f k + g k)) := CRing.add_assoc _ _ _
      _ = finSum k f + ((f k + finSum k g) + g k) := by
          rw [← CRing.add_assoc (finSum k g) (f k) (g k), CRing.add_comm (finSum k g) (f k)]
      _ = (finSum k f + f k) + (finSum k g + g k) := by
          rw [CRing.add_assoc (f k), ← CRing.add_assoc (finSum k f)]

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp only [finSum_zero, mul_zero]
  | succ k ih => simp only [finSum_succ, CRing.left_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => simp only [finSum_zero, zero_mul]
  | succ k ih => simp only [finSum_succ, right_distrib, ih]

theorem finSum_succ_shift (n : Nat) (f : Nat → R) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    simp only [finSum_succ, finSum_zero, CRing.zero_add, add_zero]
  | succ k ih =>
    rw [finSum_succ (k + 1) f, ih, finSum_succ k (fun i => f (i + 1)), CRing.add_assoc]

theorem finSum_rev (n : Nat) (f : Nat → R) :
    finSum n (fun i => f (n - 1 - i)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsimp : finSum (k + 1) (fun i => f (k + 1 - 1 - i)) = finSum (k + 1) (fun i => f (k - i)) := by
      apply finSum_congr; intro i _; rw [Nat.add_sub_cancel]
    rw [hsimp, finSum_succ k f, finSum_succ_shift k (fun i => f (k - i))]
    have h0 : k - 0 = k := Nat.sub_zero k
    rw [h0, CRing.add_comm]
    congr 1
    have hcongr : finSum k (fun i => f (k - (i + 1))) = finSum k (fun i => f (k - 1 - i)) := by
      apply finSum_congr
      intro i _
      have : k - (i + 1) = k - 1 - i := by omega
      rw [this]
    rw [hcongr, ih]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero]
    symm
    exact finSum_eq_zero (fun _ _ => rfl)
  | succ k ih =>
    simp only [finSum_succ, ih, finSum_add]

theorem finSum_triangle (n : Nat) (f : Nat → Nat → R) :
    finSum (n + 1) (fun i => finSum (i + 1) (fun j => f j (i - j))) =
    finSum (n + 1) (fun j => finSum (n - j + 1) (fun k => f j k)) := by
  induction n with
  | zero =>
    simp only [finSum_succ, finSum_zero, CRing.zero_add, Nat.sub_zero]
  | succ m ih =>
    rw [finSum_succ (m + 1) (fun i => finSum (i + 1) (fun j => f j (i - j))), ih]
    rw [finSum_succ (m + 1) (fun j => finSum (m + 1 - j + 1) (fun k => f j k))]
    have hlast : m + 1 - (m + 1) + 1 = 1 := by omega
    rw [hlast, finSum_succ 0, finSum_zero, CRing.zero_add]
    have hsplit :
        finSum (m + 1) (fun j => finSum (m + 1 - j + 1) (fun k => f j k)) =
        finSum (m + 1) (fun j => finSum (m - j + 1) (fun k => f j k) + f j (m + 1 - j)) := by
      apply finSum_congr
      intro j hj
      have h1 : m + 1 - j + 1 = (m - j + 1) + 1 := by omega
      have h2 : m - j + 1 = m + 1 - j := by omega
      rw [h1, finSum_succ, h2]
    rw [hsplit, finSum_add, CRing.add_assoc]
    congr 1
    rw [finSum_succ (m + 1) (fun j => f j (m + 1 - j))]
    have hz : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
    rw [hz]

theorem finSum_eq_single {n : Nat} (k : Nat) (hk : k < n) (f : Nat → R)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) :
    finSum n f = f k := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rw [finSum_succ]
    by_cases hkm : k = m
    · subst hkm
      rw [finSum_eq_zero (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
          CRing.zero_add]
    · have hk' : k < m := by omega
      rw [ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (Ne.symm hkm), add_zero]

theorem finSum_extend {m n : Nat} (hmn : m ≤ n) (f : Nat → R)
    (h0 : ∀ i, m ≤ i → i < n → f i = 0) :
    finSum n f = finSum m f := by
  induction n with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst this; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hle : m ≤ k := by omega
      rw [finSum_succ, h0 k hle (Nat.lt_succ_self k), add_zero]
      exact ih hle (fun i h1 h2 => h0 i h1 (Nat.lt_succ_of_lt h2))

end CRingLemmas

/-- Ring homomorphism between commutative rings. -/
structure RingHom (R S : Type) [CRing R] [CRing S] where
  toFun : R → S
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

theorem RingHom.map_neg {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (a : R) :
    f.toFun (-a) = -(f.toFun a) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← f.map_add, add_right_neg, f.map_zero]

theorem RingHom.map_sub {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (a b : R) :
    f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [sub_eq_add_neg, f.map_add, f.map_neg, ← sub_eq_add_neg]

theorem RingHom.map_finSum {R S : Type} [CRing R] [CRing S] (f : RingHom R S)
    (n : Nat) (g : Nat → R) :
    f.toFun (finSum n g) = finSum n (fun i => f.toFun (g i)) := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih => simp only [finSum_succ, f.map_add, ih]

/-- Standard ideal of a commutative ring. -/
structure Ideal (R : Type) [CRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b}, mem a → mem b → mem (a + b)
  mul_mem_left : ∀ (r : R) {a}, mem a → mem (r * a)

section IdealDefs
variable {R : Type} [CRing R]

theorem Ideal.mul_mem_right (I : Ideal R) {a : R} (ha : I.mem a) (r : R) : I.mem (a * r) := by
  rw [CRing.mul_comm]; exact I.mul_mem_left r ha

theorem Ideal.neg_mem (I : Ideal R) {a : R} (ha : I.mem a) : I.mem (-a) := by
  have h : (-1 : R) * a = -a := by rw [neg_mul, CRing.one_mul]
  rw [← h]
  exact I.mul_mem_left (-1) ha

theorem Ideal.sub_mem (I : Ideal R) {a b : R} (ha : I.mem a) (hb : I.mem b) : I.mem (a - b) :=
  I.add_mem ha (I.neg_mem hb)

/-- The unit ideal `⟨1⟩` containing every element of `R`. -/
def Ideal.top : Ideal R where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  mul_mem_left _ _ _ := trivial

/-- Quotient ideal `(I : J) = {f ∈ R | f · J ⊂ I}` (Yoshida 2010, p. 16). -/
def Ideal.colon (I J : Ideal R) : Ideal R where
  mem f := ∀ g, J.mem g → I.mem (f * g)
  zero_mem g _ := by rw [zero_mul]; exact I.zero_mem
  add_mem hf1 hf2 g hg := by rw [right_distrib]; exact I.add_mem (hf1 g hg) (hf2 g hg)
  mul_mem_left r _ hf g hg := by rw [CRing.mul_assoc]; exact I.mul_mem_left r (hf g hg)

/-- Quotient ideal by a single element `(I : p) = {f ∈ R | f · p ∈ I}`. -/
def Ideal.colonElem (I : Ideal R) (p : R) : Ideal R where
  mem f := I.mem (f * p)
  zero_mem := by rw [zero_mul]; exact I.zero_mem
  add_mem hf1 hf2 := by rw [right_distrib]; exact I.add_mem hf1 hf2
  mul_mem_left r _ hf := by rw [CRing.mul_assoc]; exact I.mul_mem_left r hf

/-- Radical ideal predicate (Yoshida 2010, p. 16). -/
def Ideal.isRadical (I : Ideal R) : Prop :=
  ∀ f : R, (∃ a : Nat, a ≥ 1 ∧ I.mem (pow f a)) → I.mem f

/-- Ideal generated by a list of elements `[g₁, ..., gₘ]`. -/
def Ideal.ofList (gens : List R) : Ideal R where
  mem f := ∃ coeffs : List R, f = (List.zipWith (· * ·) coeffs gens).foldl (· + ·) 0
  zero_mem := ⟨[], rfl⟩
  add_mem := by
    intro a b ⟨c1, h1⟩ ⟨c2, h2⟩
    -- Pad both coefficient lists to gens.length
    let pad (cs : List R) : List R :=
      cs.take gens.length ++ List.replicate (gens.length - cs.length) (0 : R)
    have hfold_add : ∀ (l1 l2 : List R) (init1 init2 : R),
        l1.length = l2.length →
        (List.zipWith (· + ·) l1 l2).foldl (· + ·) (init1 + init2) =
        l1.foldl (· + ·) init1 + l2.foldl (· + ·) init2 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 init1 init2 hl
        cases l2 with
        | nil => rfl
        | cons _ _ => cases hl
      | cons x xs ih =>
        intro l2 init1 init2 hl
        cases l2 with
        | nil => cases hl
        | cons y ys =>
          simp only [List.zipWith_cons_cons, List.foldl_cons]
          have hrearr : (init1 + init2) + (x + y) = (init1 + x) + (init2 + y) := by
            calc (init1 + init2) + (x + y)
                = init1 + (init2 + (x + y)) := CRing.add_assoc _ _ _
              _ = init1 + ((x + init2) + y) := by
                  rw [← CRing.add_assoc init2 x y, CRing.add_comm init2 x]
              _ = (init1 + x) + (init2 + y) := by
                  rw [CRing.add_assoc x init2 y, ← CRing.add_assoc init1 x]
          rw [hrearr]
          exact ih ys (init1 + x) (init2 + y) (Nat.succ.inj hl)
    have hpad_eq : ∀ (cs gs : List R) (init : R),
        (List.zipWith (· * ·) (cs.take gs.length ++ List.replicate (gs.length - cs.length) (0 : R)) gs).foldl (· + ·) init =
        (List.zipWith (· * ·) cs gs).foldl (· + ·) init := by
      intro cs gs
      induction gs generalizing cs with
      | nil => intro init; simp only [List.zipWith_nil_right]
      | cons g gs' ih =>
        intro init
        cases cs with
        | nil =>
          simp only [List.take_nil, List.nil_append, List.length_cons, List.length_nil,
            Nat.sub_zero, List.replicate_succ, List.zipWith_cons_cons, zero_mul, add_zero,
            List.zipWith_nil_left, List.foldl_nil, List.foldl_cons]
          have hz : ∀ (l : List R) (acc : R),
              (List.zipWith (· * ·) (List.replicate l.length (0 : R)) l).foldl (· + ·) acc = acc := by
            intro l
            induction l with
            | nil => intro acc; rfl
            | cons x xs ihl =>
              intro acc
              simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
                zero_mul, List.foldl_cons, add_zero]
              exact ihl acc
          exact hz gs' init
        | cons c cs' =>
          simp only [List.length_cons, List.take_succ_cons, List.cons_append,
            Nat.succ_sub_succ_eq_sub, List.zipWith_cons_cons, List.foldl_cons]
          exact ih cs' (init + c * g)
    have hzip_add : ∀ (c1 c2 gs : List R),
        c1.length = gs.length → c2.length = gs.length →
        List.zipWith (· * ·) (List.zipWith (· + ·) c1 c2) gs =
        List.zipWith (· + ·) (List.zipWith (· * ·) c1 gs) (List.zipWith (· * ·) c2 gs) := by
      intro c1 c2 gs
      induction gs generalizing c1 c2 with
      | nil => intro _ _; cases c1 <;> cases c2 <;> rfl
      | cons g gs' ih =>
        intro h1' h2'
        cases c1 with
        | nil => cases h1'
        | cons x xs =>
          cases c2 with
          | nil => cases h2'
          | cons y ys =>
            simp only [List.zipWith_cons_cons, right_distrib]
            congr 1
            exact ih xs ys (Nat.succ.inj h1') (Nat.succ.inj h2')
    have hlen_pad : ∀ (cs : List R), (pad cs).length = gens.length := by
      intro cs; simp only [pad, List.length_append, List.length_take, List.length_replicate]; omega
    refine ⟨List.zipWith (· + ·) (pad c1) (pad c2), ?_⟩
    rw [hzip_add (pad c1) (pad c2) gens (hlen_pad c1) (hlen_pad c2)]
    have hl1 : (List.zipWith (· * ·) (pad c1) gens).length = gens.length := by
      rw [List.length_zipWith, hlen_pad c1]; exact Nat.min_self _
    have hl2 : (List.zipWith (· * ·) (pad c2) gens).length = gens.length := by
      rw [List.length_zipWith, hlen_pad c2]; exact Nat.min_self _
    have hstep := hfold_add (List.zipWith (· * ·) (pad c1) gens) (List.zipWith (· * ·) (pad c2) gens) 0 0 (hl1.trans hl2.symm)
    rw [CRing.zero_add] at hstep
    rw [hstep, hpad_eq c1 gens 0, hpad_eq c2 gens 0, ← h1, ← h2]
  mul_mem_left := by
    intro r a ⟨cs, ha⟩
    have hfold_mul : ∀ (l : List R) (init : R),
        (l.map (r * ·)).foldl (· + ·) (r * init) = r * l.foldl (· + ·) init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons x xs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, ← CRing.left_distrib]
        exact ih (init + x)
    have hzip_mul : ∀ (cs gs : List R),
        List.zipWith (· * ·) (cs.map (r * ·)) gs = (List.zipWith (· * ·) cs gs).map (r * ·) := by
      intro cs gs
      induction cs generalizing gs with
      | nil => rfl
      | cons c cs' ih =>
        cases gs with
        | nil => rfl
        | cons g gs' =>
          simp only [List.map_cons, List.zipWith_cons_cons, CRing.mul_assoc]
          congr 1
          exact ih gs'
    refine ⟨cs.map (r * ·), ?_⟩
    rw [hzip_mul, ha]
    have hstep := hfold_mul (List.zipWith (· * ·) cs gens) 0
    rw [mul_zero] at hstep
    exact hstep.symm

/-- Explicit 4-generator characterization for `Ideal.ofList [g1, g2, g3, g4]`. -/
theorem Ideal.mem_ofList4 {g1 g2 g3 g4 f : R} :
    (Ideal.ofList [g1, g2, g3, g4]).mem f ↔
    ∃ a1 a2 a3 a4 : R, f = a1 * g1 + a2 * g2 + a3 * g3 + a4 * g4 := by
  constructor
  · rintro ⟨cs, hf⟩
    match cs with
    | [] =>
      refine ⟨0, 0, 0, 0, ?_⟩
      simp only [List.zipWith_nil_left, List.foldl_nil] at hf
      rw [hf, zero_mul, zero_mul, zero_mul, zero_mul, CRing.zero_add, CRing.zero_add, CRing.zero_add]
    | [a1] =>
      refine ⟨a1, 0, 0, 0, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      rw [hf, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    | [a1, a2] =>
      refine ⟨a1, a2, 0, 0, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      rw [hf, zero_mul, zero_mul, add_zero, add_zero]
    | [a1, a2, a3] =>
      refine ⟨a1, a2, a3, 0, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      rw [hf, zero_mul, add_zero]
    | a1 :: a2 :: a3 :: a4 :: _ =>
      refine ⟨a1, a2, a3, a4, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      exact hf
  · rintro ⟨a1, a2, a3, a4, hf⟩
    refine ⟨[a1, a2, a3, a4], ?_⟩
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
      CRing.zero_add]
    exact hf

/-- Explicit 3-generator characterization for `Ideal.ofList [g1, g2, g3]`. -/
theorem Ideal.mem_ofList3 {g1 g2 g3 f : R} :
    (Ideal.ofList [g1, g2, g3]).mem f ↔
    ∃ a1 a2 a3 : R, f = a1 * g1 + a2 * g2 + a3 * g3 := by
  constructor
  · rintro ⟨cs, hf⟩
    match cs with
    | [] =>
      refine ⟨0, 0, 0, ?_⟩
      simp only [List.zipWith_nil_left, List.foldl_nil] at hf
      rw [hf, zero_mul, zero_mul, zero_mul, CRing.zero_add, CRing.zero_add]
    | [a1] =>
      refine ⟨a1, 0, 0, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      rw [hf, zero_mul, zero_mul, add_zero, add_zero]
    | [a1, a2] =>
      refine ⟨a1, a2, 0, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      rw [hf, zero_mul, add_zero]
    | a1 :: a2 :: a3 :: _ =>
      refine ⟨a1, a2, a3, ?_⟩
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.foldl_cons, List.foldl_nil,
        CRing.zero_add] at hf
      exact hf
  · rintro ⟨a1, a2, a3, hf⟩
    refine ⟨[a1, a2, a3], ?_⟩
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil,
      CRing.zero_add]
    exact hf

end IdealDefs

/-! ## 2. Univariate Polynomial Ring `Poly R` -/

structure Poly (R : Type) [CRing R] where
  coeff : Nat → R
  finSupp : ∃ B : Nat, ∀ n, B < n → coeff n = 0

namespace Poly

theorem ext {R : Type} [CRing R] {p q : Poly R} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; congr; funext n; exact h n

def zero {R : Type} [CRing R] : Poly R where
  coeff _ := 0
  finSupp := ⟨0, fun _ _ => rfl⟩

def C {R : Type} [CRing R] (r : R) : Poly R where
  coeff n := if n = 0 then r else 0
  finSupp := ⟨0, fun n hn => by simp [Nat.ne_of_gt hn]⟩

def X {R : Type} [CRing R] : Poly R where
  coeff n := if n = 1 then 1 else 0
  finSupp := ⟨1, fun n hn => by simp [Nat.ne_of_gt hn]⟩

def add {R : Type} [CRing R] (p q : Poly R) : Poly R where
  coeff n := p.coeff n + q.coeff n
  finSupp := by
    rcases p.finSupp with ⟨B1, h1⟩
    rcases q.finSupp with ⟨B2, h2⟩
    refine ⟨max B1 B2, fun n hn => ?_⟩
    rw [h1 n (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hn),
        h2 n (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hn), CRing.zero_add]

def neg {R : Type} [CRing R] (p : Poly R) : Poly R where
  coeff n := -(p.coeff n)
  finSupp := by
    rcases p.finSupp with ⟨B, h⟩
    exact ⟨B, fun n hn => by rw [h n hn, neg_zero]⟩

def mul {R : Type} [CRing R] (p q : Poly R) : Poly R where
  coeff n := finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i))
  finSupp := by
    rcases p.finSupp with ⟨B1, h1⟩
    rcases q.finSupp with ⟨B2, h2⟩
    refine ⟨B1 + B2, fun n hn => ?_⟩
    apply finSum_eq_zero
    intro i hi
    by_cases h : B1 < i
    · rw [h1 i h, zero_mul]
    · have h' : B2 < n - i := by omega
      rw [h2 (n - i) h', mul_zero]

instance {R : Type} [CRing R] : CRing (Poly R) where
  zero := Poly.zero
  one := Poly.C 1
  add := Poly.add
  neg := Poly.neg
  mul := Poly.mul
  add_assoc a b c := ext fun n => CRing.add_assoc _ _ _
  add_comm a b := ext fun n => CRing.add_comm _ _
  zero_add a := ext fun n => CRing.zero_add _
  add_left_neg a := ext fun n => CRing.add_left_neg _
  mul_assoc a b c := ext fun n => by
    change finSum (n + 1) (fun i => finSum (i + 1) (fun j => a.coeff j * b.coeff (i - j)) * c.coeff (n - i)) =
           finSum (n + 1) (fun j => a.coeff j * finSum (n - j + 1) (fun k => b.coeff k * c.coeff (n - j - k)))
    have hL : finSum (n + 1) (fun i => finSum (i + 1) (fun j => a.coeff j * b.coeff (i - j)) * c.coeff (n - i)) =
              finSum (n + 1) (fun i => finSum (i + 1) (fun j => (a.coeff j * b.coeff (i - j)) * c.coeff (n - i))) := by
      apply finSum_congr; intro i _; exact finSum_mul_right _ _ _
    rw [hL]
    have htri := finSum_triangle n (fun j k => (a.coeff j * b.coeff k) * c.coeff (n - (j + k)))
    have hL2 : finSum (n + 1) (fun i => finSum (i + 1) (fun j => (a.coeff j * b.coeff (i - j)) * c.coeff (n - i))) =
               finSum (n + 1) (fun i => finSum (i + 1) (fun j => (a.coeff j * b.coeff (i - j)) * c.coeff (n - (j + (i - j))))) := by
      apply finSum_congr; intro i _
      apply finSum_congr; intro j hj
      have : j + (i - j) = i := by omega
      rw [this]
    rw [hL2, htri]
    apply finSum_congr; intro j _
    rw [finSum_mul_left]
    apply finSum_congr; intro k _
    have : n - (j + k) = n - j - k := by omega
    rw [this, CRing.mul_assoc]
  mul_comm a b := ext fun n => by
    change finSum (n + 1) (fun i => a.coeff i * b.coeff (n - i)) =
           finSum (n + 1) (fun i => b.coeff i * a.coeff (n - i))
    rw [← finSum_rev (n + 1) (fun i => a.coeff i * b.coeff (n - i))]
    apply finSum_congr; intro i hi
    have h1 : n + 1 - 1 - i = n - i := by omega
    have h2 : n - (n - i) = i := by omega
    rw [h1, h2, CRing.mul_comm]
  one_mul a := ext fun n => by
    change finSum (n + 1) (fun i => (if i = 0 then (1 : R) else 0) * a.coeff (n - i)) = a.coeff n
    rw [finSum_eq_single 0 (Nat.zero_lt_succ n)]
    · simp [CRing.one_mul]
    · intro i _ hi; simp [hi, zero_mul]
  left_distrib a b c := ext fun n => by
    change finSum (n + 1) (fun i => a.coeff i * (b.coeff (n - i) + c.coeff (n - i))) =
           finSum (n + 1) (fun i => a.coeff i * b.coeff (n - i)) +
           finSum (n + 1) (fun i => a.coeff i * c.coeff (n - i))
    rw [← finSum_add]
    apply finSum_congr; intro i _; exact CRing.left_distrib _ _ _

/-- `Poly R` is an integral domain whenever `R` is an integral domain. -/
theorem has_max_nz {R : Type} [CRing R] (p : Poly R) (hp : p ≠ 0) :
    ∃ d : Nat, p.coeff d ≠ 0 ∧ ∀ n, d < n → p.coeff n = 0 := by
  rcases p.finSupp with ⟨B, hB⟩
  have haux : ∀ k : Nat, (∀ n, k < n → p.coeff n = 0) →
      (∃ d, p.coeff d ≠ 0 ∧ ∀ n, d < n → p.coeff n = 0) ∨ (∀ n, p.coeff n = 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_cases h0 : p.coeff 0 = 0
      · right; intro n
        cases n with
        | zero => exact h0
        | succ m => exact hk (m + 1) (Nat.zero_lt_succ m)
      · left; exact ⟨0, h0, hk⟩
    | succ m ih =>
      intro hk
      by_cases hm : p.coeff (m + 1) = 0
      · apply ih
        intro n hn
        by_cases hnm : n = m + 1
        · subst hnm; exact hm
        · exact hk n (by omega)
      · left; exact ⟨m + 1, hm, hk⟩
  rcases haux B hB with h | hall
  · exact h
  · exact absurd (ext hall) hp

instance {R : Type} [IDomain R] : IDomain (Poly R) where
  one_ne_zero := by
    intro h
    have h0 := congrArg (fun p : Poly R => p.coeff 0) h
    exact IDomain.one_ne_zero h0
  mul_eq_zero a b hab := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · rcases has_max_nz a ha with ⟨da, hda, ha_hi⟩
        rcases has_max_nz b hb with ⟨db, hdb, hb_hi⟩
        have hcoeff := congrArg (fun p : Poly R => p.coeff (da + db)) hab
        change finSum (da + db + 1) (fun i => a.coeff i * b.coeff (da + db - i)) = 0 at hcoeff
        rw [finSum_eq_single da (by omega)] at hcoeff
        · have hsub : da + db - da = db := by omega
          rw [hsub] at hcoeff
          rcases IDomain.mul_eq_zero _ _ hcoeff with h1 | h2
          · exact absurd h1 hda
          · exact absurd h2 hdb
        · intro i _ hne
          by_cases hlt : i < da
          · rw [hb_hi (da + db - i) (by omega), mul_zero]
          · rw [ha_hi i (by omega), zero_mul]

/-- Universal evaluation homomorphism `eval₂ f s : Poly R → S`. -/
noncomputable def eval₂Fun {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (s : S)
    (p : Poly R) : S :=
  let B := Classical.choose p.finSupp
  finSum (B + 1) (fun i => f.toFun (p.coeff i) * pow s i)

theorem eval₂Fun_eq {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (s : S)
    (p : Poly R) (M : Nat) (hM : ∀ n, M < n → p.coeff n = 0) :
    eval₂Fun f s p = finSum (M + 1) (fun i => f.toFun (p.coeff i) * pow s i) := by
  unfold eval₂Fun
  let B := Classical.choose p.finSupp
  have hB : ∀ n, B < n → p.coeff n = 0 := Classical.choose_spec p.finSupp
  have hmaxB : finSum (max B M + 1) (fun i => f.toFun (p.coeff i) * pow s i) =
               finSum (B + 1) (fun i => f.toFun (p.coeff i) * pow s i) := by
    apply finSum_extend (by omega)
    intro i hi _
    rw [hB i (by omega), f.map_zero, zero_mul]
  have hmaxM : finSum (max B M + 1) (fun i => f.toFun (p.coeff i) * pow s i) =
               finSum (M + 1) (fun i => f.toFun (p.coeff i) * pow s i) := by
    apply finSum_extend (by omega)
    intro i hi _
    rw [hM i (by omega), f.map_zero, zero_mul]
  rw [← hmaxB, hmaxM]

theorem pow_add {R : Type} [CRing R] (a : R) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, CRing.mul_assoc]

noncomputable def eval₂ {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (s : S) :
    RingHom (Poly R) S where
  toFun := eval₂Fun f s
  map_zero := by
    rw [eval₂Fun_eq f s 0 0 (fun _ _ => rfl)]
    simp only [finSum_succ, finSum_zero, CRing.zero_add]
    change f.toFun 0 * pow s 0 = 0
    rw [f.map_zero, zero_mul]
  map_one := by
    rw [eval₂Fun_eq f s 1 0 (fun n hn => by change (if n = 0 then (1 : R) else 0) = 0; simp [Nat.ne_of_gt hn])]
    simp [finSum_succ, finSum_zero, CRing.zero_add, pow_zero, mul_one]
    exact f.map_one
  map_add a b := by
    rcases a.finSupp with ⟨Ba, ha⟩
    rcases b.finSupp with ⟨Bb, hb⟩
    let M := max Ba Bb
    have haM : ∀ n, M < n → a.coeff n = 0 := fun n hn => ha n (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hn)
    have hbM : ∀ n, M < n → b.coeff n = 0 := fun n hn => hb n (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hn)
    have habM : ∀ n, M < n → (a + b).coeff n = 0 := fun n hn => by
      change a.coeff n + b.coeff n = 0
      rw [haM n hn, hbM n hn, CRing.zero_add]
    rw [eval₂Fun_eq f s (a + b) M habM, eval₂Fun_eq f s a M haM, eval₂Fun_eq f s b M hbM, ← finSum_add]
    apply finSum_congr; intro i _
    change f.toFun (a.coeff i + b.coeff i) * pow s i = _
    rw [f.map_add, right_distrib]
  map_mul a b := by
    rcases a.finSupp with ⟨Ba, ha⟩
    rcases b.finSupp with ⟨Bb, hb⟩
    have hab : ∀ n, Ba + Bb < n → (a * b).coeff n = 0 := by
      intro n hn
      change finSum (n + 1) (fun i => a.coeff i * b.coeff (n - i)) = 0
      apply finSum_eq_zero; intro i _
      by_cases h : Ba < i
      · rw [ha i h, zero_mul]
      · rw [hb (n - i) (by omega), mul_zero]
    rw [eval₂Fun_eq f s (a * b) (Ba + Bb) hab,
        eval₂Fun_eq f s a Ba ha, eval₂Fun_eq f s b Bb hb]
    have hL : finSum (Ba + Bb + 1) (fun n => f.toFun ((a * b).coeff n) * pow s n) =
              finSum (Ba + Bb + 1) (fun n => finSum (n + 1) (fun i => (f.toFun (a.coeff i) * pow s i) * (f.toFun (b.coeff (n - i)) * pow s (n - i)))) := by
      apply finSum_congr; intro n _
      change f.toFun (finSum (n + 1) (fun i => a.coeff i * b.coeff (n - i))) * pow s n = _
      rw [f.map_finSum, finSum_mul_right]
      apply finSum_congr; intro i hi
      rw [f.map_mul]
      have hni : i + (n - i) = n := by omega
      have hpow : pow s n = pow s i * pow s (n - i) := by rw [← pow_add, hni]
      rw [hpow]
      calc (f.toFun (a.coeff i) * f.toFun (b.coeff (n - i))) * (pow s i * pow s (n - i))
          = f.toFun (a.coeff i) * (f.toFun (b.coeff (n - i)) * (pow s i * pow s (n - i))) := CRing.mul_assoc _ _ _
        _ = f.toFun (a.coeff i) * ((pow s i * f.toFun (b.coeff (n - i))) * pow s (n - i)) := by
            rw [← CRing.mul_assoc (f.toFun (b.coeff (n - i))), CRing.mul_comm (f.toFun (b.coeff (n - i))) (pow s i)]
        _ = (f.toFun (a.coeff i) * pow s i) * (f.toFun (b.coeff (n - i)) * pow s (n - i)) := by
            rw [CRing.mul_assoc (pow s i), ← CRing.mul_assoc (f.toFun (a.coeff i))]
    rw [hL]
    rw [finSum_triangle (Ba + Bb) (fun j k => (f.toFun (a.coeff j) * pow s j) * (f.toFun (b.coeff k) * pow s k))]
    rw [finSum_mul_right]
    have hR : finSum (Ba + 1) (fun i => (f.toFun (a.coeff i) * pow s i) * finSum (Bb + 1) (fun j => f.toFun (b.coeff j) * pow s j)) =
              finSum (Ba + 1) (fun i => finSum (Bb + 1) (fun j => (f.toFun (a.coeff i) * pow s i) * (f.toFun (b.coeff j) * pow s j))) := by
      apply finSum_congr; intro i _; exact finSum_mul_left _ _ _
    rw [hR]
    rw [finSum_extend (m := Ba + 1) (n := Ba + Bb + 1) (by omega)]
    · apply finSum_congr; intro i hi
      rw [finSum_extend (m := Bb + 1) (n := Ba + Bb - i + 1) (by omega)]
      intro j hj _
      rw [hb j (by omega), f.map_zero, zero_mul, mul_zero]
    · intro i hi _
      apply finSum_eq_zero; intro j _
      rw [ha i (by omega), f.map_zero, zero_mul, zero_mul]

theorem eval₂_C {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (s : S) (r : R) :
    (eval₂ f s).toFun (C r) = f.toFun r := by
  change eval₂Fun f s (C r) = f.toFun r
  rw [eval₂Fun_eq f s (C r) 0 (fun n hn => by change (if n = 0 then r else 0) = 0; simp [Nat.ne_of_gt hn])]
  simp [finSum_succ, finSum_zero, CRing.zero_add, C, pow_zero, mul_one]

theorem eval₂_X {R S : Type} [CRing R] [CRing S] (f : RingHom R S) (s : S) :
    (eval₂ f s).toFun X = s := by
  change eval₂Fun f s X = s
  rw [eval₂Fun_eq f s X 1 (fun n hn => by change (if n = 1 then (1 : R) else 0) = 0; simp [Nat.ne_of_gt hn])]
  simp [finSum_succ, finSum_zero, CRing.zero_add, X, f.map_zero, f.map_one, zero_mul, pow_one, CRing.one_mul]

def CHom (R : Type) [CRing R] : RingHom R (Poly R) where
  toFun := C
  map_zero := ext fun n => by change (if n = 0 then (0 : R) else 0) = 0; split <;> rfl
  map_one := rfl
  map_add a b := ext fun n => by
    change (if n = 0 then a + b else 0) = (if n = 0 then a else 0) + (if n = 0 then b else 0)
    split
    · rfl
    · exact (CRing.zero_add 0).symm
  map_mul a b := ext fun n => by
    change (if n = 0 then a * b else 0) =
      finSum (n + 1) (fun i => (if i = 0 then a else 0) * (if n - i = 0 then b else 0))
    rw [finSum_eq_single 0 (Nat.zero_lt_succ n)]
    · simp only [↓reduceIte, Nat.sub_zero]
      split
      · rfl
      · exact (mul_zero a).symm
    · intro i _ hi; simp [hi, zero_mul]

theorem C_zero {R : Type} [CRing R] : C (0 : R) = (0 : Poly R) := (CHom R).map_zero
theorem C_add {R : Type} [CRing R] (a b : R) : C (a + b) = C a + C b := (CHom R).map_add a b
theorem C_mul {R : Type} [CRing R] (a b : R) : C (a * b) = C a * C b := (CHom R).map_mul a b
theorem C_sub {R : Type} [CRing R] (a b : R) : C (a - b) = C a - C b := (CHom R).map_sub a b

/-- Factor theorem: for any `p : Poly R` and `a : R`, `p - C (eval a p)` is divisible by `X - C a`. -/
theorem pow_sub_pow_factor {R : Type} [CRing R] (x y : R) (n : Nat) :
    ∃ q : R, pow x n - pow y n = q * (x - y) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_zero, sub_self, zero_mul]
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * x + pow y k, ?_⟩
    rw [pow_succ, pow_succ, right_distrib, CRing.mul_assoc q x (x - y), CRing.mul_comm x (x - y),
        ← CRing.mul_assoc q (x - y) x, ← hq, sub_mul, mul_sub]
    calc pow x k * x - pow y k * y
        = (pow x k * x - pow y k * x) + (pow y k * x - pow y k * y) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, CRing.add_assoc,
                ← CRing.add_assoc (-(pow y k * x)), CRing.add_left_neg, CRing.zero_add]
      _ = (pow x k * x - pow y k * x) + (pow y k * x - pow y k * y) := rfl

def idHom (R : Type) [CRing R] : RingHom R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem poly_eq_finSum {R : Type} [CRing R] (p : Poly R) (B : Nat) (hB : ∀ n, B < n → p.coeff n = 0) :
    p = finSum (B + 1) (fun i => C (p.coeff i) * pow X i) := by
  have hXpow : ∀ i n : Nat, (pow (X : Poly R) i).coeff n = if n = i then 1 else 0 := by
    intro i
    induction i with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      change finSum (n + 1) (fun j => (pow (X : Poly R) k).coeff j * (if n - j = 1 then (1 : R) else 0)) =
             if n = k + 1 then 1 else 0
      cases n with
      | zero =>
        simp [finSum_succ, finSum_zero, CRing.zero_add, mul_zero]
      | succ m =>
        rw [finSum_eq_single m (by omega)]
        · have hsub : m + 1 - m = 1 := by omega
          rw [hsub, ih m]
          simp only [↓reduceIte, mul_one]
          by_cases hmk : m = k
          · subst hmk; simp
          · simp [hmk]
        · intro j hj hne
          have hsub : m + 1 - j ≠ 1 := by omega
          simp [hsub, mul_zero]
  have hCmul : ∀ (r : R) (i n : Nat), (C r * pow (X : Poly R) i).coeff n = if n = i then r else 0 := by
    intro r i n
    change finSum (n + 1) (fun j => (if j = 0 then r else 0) * (pow (X : Poly R) i).coeff (n - j)) = _
    rw [finSum_eq_single 0 (Nat.zero_lt_succ n)]
    · simp only [↓reduceIte, Nat.sub_zero, hXpow i n]
      split
      · exact mul_one r
      · exact mul_zero r
    · intro j _ hj; simp [hj, zero_mul]
  have hsum_coeff : ∀ (m : Nat) (g : Nat → Poly R) (n : Nat),
      (finSum m g).coeff n = finSum m (fun i => (g i).coeff n) := by
    intro m g n
    induction m with
    | zero => rfl
    | succ k ih =>
      change (finSum k g).coeff n + (g k).coeff n = finSum k (fun i => (g i).coeff n) + (g k).coeff n
      rw [ih]
  apply ext
  intro n
  rw [hsum_coeff]
  by_cases hn : n ≤ B
  · rw [finSum_eq_single n (by omega)]
    · rw [hCmul]; simp
    · intro i _ hne; rw [hCmul]; simp [Ne.symm hne]
  · rw [hB n (by omega)]
    symm
    apply finSum_eq_zero
    intro i hi
    rw [hCmul]
    have hne : n ≠ i := by omega
    simp [hne]

theorem factor_theorem {R : Type} [CRing R] (p : Poly R) (a : R) :
    ∃ q : Poly R, p - C ((eval₂ (idHom R) a).toFun p) = q * (X - C a) := by
  rcases p.finSupp with ⟨B, hB⟩
  have hp : p = finSum (B + 1) (fun i => C (p.coeff i) * pow X i) := poly_eq_finSum p B hB
  have hev : (eval₂ (idHom R) a).toFun p = finSum (B + 1) (fun i => p.coeff i * pow a i) :=
    eval₂Fun_eq (idHom R) a p B hB
  have hC_sum : ∀ (m : Nat) (g : Nat → R), C (finSum m g) = finSum m (fun i => C (g i)) :=
    fun m g => (CHom R).map_finSum m g
  have hC_pow : ∀ (i : Nat), C (pow a i) = pow (C a) i := by
    intro i
    induction i with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, C_mul, ih]
  have hterm : ∀ i : Nat, ∃ qi : Poly R,
      C (p.coeff i) * pow X i - C (p.coeff i * pow a i) = qi * (X - C a) := by
    intro i
    rcases pow_sub_pow_factor (X : Poly R) (C a) i with ⟨qi, hqi⟩
    refine ⟨C (p.coeff i) * qi, ?_⟩
    rw [C_mul, hC_pow i, ← mul_sub, hqi, CRing.mul_assoc]
  have hsum_fac : ∀ m : Nat, ∃ q : Poly R,
      finSum m (fun i => C (p.coeff i) * pow X i) - finSum m (fun i => C (p.coeff i * pow a i)) =
      q * (X - C a) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [finSum_zero, sub_self, zero_mul]
    | succ k ih =>
      rcases ih with ⟨qk, hqk⟩
      rcases hterm k with ⟨q1, hq1⟩
      refine ⟨qk + q1, ?_⟩
      rw [finSum_succ, finSum_succ, right_distrib, ← hqk, ← hq1]
      let A := finSum k (fun i => C (p.coeff i) * pow X i)
      let B' := C (p.coeff k) * pow X k
      let U := finSum k (fun i => C (p.coeff i * pow a i))
      let V := C (p.coeff k * pow a k)
      change (A + B') - (U + V) = (A - U) + (B' - V)
      calc (A + B') - (U + V)
          = (A + B') + ((-U) + (-V)) := by rw [sub_eq_add_neg, neg_add]
        _ = (A + (-U)) + (B' + (-V)) := by
            calc (A + B') + ((-U) + (-V))
                = A + (B' + ((-U) + (-V))) := CRing.add_assoc _ _ _
              _ = A + (((-U) + B') + (-V)) := by
                  rw [← CRing.add_assoc B' (-U) (-V), CRing.add_comm B' (-U)]
              _ = (A + (-U)) + (B' + (-V)) := by
                  rw [CRing.add_assoc (-U) B' (-V), ← CRing.add_assoc A (-U)]
        _ = (A - U) + (B' - V) := rfl
  rcases hsum_fac (B + 1) with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hev, hC_sum]
  rw [← hp] at hq
  exact hq

end Poly

/-! ## 3. Dual Numbers `Dual R = R[ε]/(ε²)` -/

structure Dual (R : Type) [CRing R] where
  re : R
  du : R

namespace Dual

theorem ext {R : Type} [CRing R] {a b : Dual R} (h1 : a.re = b.re) (h2 : a.du = b.du) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance {R : Type} [CRing R] : CRing (Dual R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add a b := ⟨a.re + b.re, a.du + b.du⟩
  neg a := ⟨-a.re, -a.du⟩
  mul a b := ⟨a.re * b.re, a.re * b.du + a.du * b.re⟩
  add_assoc a b c := ext (CRing.add_assoc _ _ _) (CRing.add_assoc _ _ _)
  add_comm a b := ext (CRing.add_comm _ _) (CRing.add_comm _ _)
  zero_add a := ext (CRing.zero_add _) (CRing.zero_add _)
  add_left_neg a := ext (CRing.add_left_neg _) (CRing.add_left_neg _)
  mul_assoc a b c := ext (CRing.mul_assoc _ _ _) (by
    change (a.re * b.re) * c.du + (a.re * b.du + a.du * b.re) * c.re =
           a.re * (b.re * c.du + b.du * c.re) + a.du * (b.re * c.re)
    rw [right_distrib, CRing.left_distrib, CRing.mul_assoc, CRing.mul_assoc,
        CRing.mul_assoc, ← CRing.add_assoc])
  mul_comm a b := ext (CRing.mul_comm _ _) (by
    change a.re * b.du + a.du * b.re = b.re * a.du + b.du * a.re
    rw [CRing.mul_comm a.re b.du, CRing.mul_comm a.du b.re, CRing.add_comm])
  one_mul a := ext (CRing.one_mul _) (by
    change 1 * a.du + 0 * a.re = a.du
    rw [CRing.one_mul, zero_mul, add_zero])
  left_distrib a b c := ext (CRing.left_distrib _ _ _) (by
    change a.re * (b.du + c.du) + a.du * (b.re + c.re) =
           (a.re * b.du + a.du * b.re) + (a.re * c.du + a.du * c.re)
    rw [CRing.left_distrib, CRing.left_distrib]
    calc (a.re * b.du + a.re * c.du) + (a.du * b.re + a.du * c.re)
        = a.re * b.du + (a.re * c.du + (a.du * b.re + a.du * c.re)) := CRing.add_assoc _ _ _
      _ = a.re * b.du + ((a.du * b.re + a.re * c.du) + a.du * c.re) := by
          rw [← CRing.add_assoc (a.re * c.du), CRing.add_comm (a.re * c.du)]
      _ = (a.re * b.du + a.du * b.re) + (a.re * c.du + a.du * c.re) := by
          rw [CRing.add_assoc (a.du * b.re), ← CRing.add_assoc (a.re * b.du)])

def eps (R : Type) [CRing R] : Dual R := ⟨0, 1⟩

def ofR (R : Type) [CRing R] : RingHom R (Dual R) where
  toFun r := ⟨r, 0⟩
  map_zero := rfl
  map_one := rfl
  map_add a b := ext rfl (CRing.zero_add 0).symm
  map_mul a b := ext rfl (by
    change (0 : R) = a * 0 + 0 * b
    rw [mul_zero, zero_mul, CRing.zero_add])

theorem eps_ne_zero {R : Type} [IDomain R] : eps R ≠ (0 : Dual R) := by
  intro h
  have hdu := congrArg Dual.du h
  exact IDomain.one_ne_zero hdu

theorem eps_sq {R : Type} [CRing R] : eps R * eps R = (0 : Dual R) := by
  apply ext
  · exact mul_zero 0
  · change (0 : R) * 1 + 1 * 0 = 0
    rw [zero_mul, mul_zero, CRing.zero_add]

end Dual

/-! ## 4. Multivariate Polynomial Ring `MvPoly4 R = R[x₁, x₂, x₃, x₄]` -/

/-- `R[x₁, x₂, x₃, x₄]` built as 4-fold iterated univariate polynomials. -/
abbrev MvPoly4 (R : Type) [CRing R] := Poly (Poly (Poly (Poly R)))

section MvPoly4Defs
variable {R : Type} [CRing R]

def x1 : MvPoly4 R := Poly.C (Poly.C (Poly.C Poly.X))
def x2 : MvPoly4 R := Poly.C (Poly.C Poly.X)
def x3 : MvPoly4 R := Poly.C Poly.X
def x4 : MvPoly4 R := Poly.X

/-- Ring homomorphism `ψ : R[x₁, x₂, x₃, x₄] → R[t]` sending `x₁, x₂, x₃, x₄ ↦ t`. -/
noncomputable def psiHom (R : Type) [CRing R] : RingHom (MvPoly4 R) (Poly R) :=
  let h1 : RingHom (Poly R) (Poly R) := Poly.idHom (Poly R)
  let h2 : RingHom (Poly (Poly R)) (Poly R) := Poly.eval₂ h1 Poly.X
  let h3 : RingHom (Poly (Poly (Poly R))) (Poly R) := Poly.eval₂ h2 Poly.X
  Poly.eval₂ h3 Poly.X

theorem psi_x1 : (psiHom R).toFun (x1 : MvPoly4 R) = Poly.X := by
  unfold psiHom x1
  rw [Poly.eval₂_C, Poly.eval₂_C, Poly.eval₂_C]; rfl

theorem psi_x2 : (psiHom R).toFun (x2 : MvPoly4 R) = Poly.X := by
  unfold psiHom x2
  rw [Poly.eval₂_C, Poly.eval₂_C, Poly.eval₂_X]

theorem psi_x3 : (psiHom R).toFun (x3 : MvPoly4 R) = Poly.X := by
  unfold psiHom x3
  rw [Poly.eval₂_C, Poly.eval₂_X]

theorem psi_x4 : (psiHom R).toFun (x4 : MvPoly4 R) = Poly.X := by
  unfold psiHom x4
  rw [Poly.eval₂_X]

/-- Ring homomorphism `φ : R[x₁, x₂, x₃, x₄] → Dual R` sending `x₁, x₂ ↦ ε` and `x₃, x₄ ↦ 0`. -/
noncomputable def phiHom (R : Type) [CRing R] : RingHom (MvPoly4 R) (Dual R) :=
  let h1 : RingHom (Poly R) (Dual R) := Poly.eval₂ (Dual.ofR R) (Dual.eps R)
  let h2 : RingHom (Poly (Poly R)) (Dual R) := Poly.eval₂ h1 (Dual.eps R)
  let h3 : RingHom (Poly (Poly (Poly R))) (Dual R) := Poly.eval₂ h2 0
  Poly.eval₂ h3 0

theorem phi_x1 : (phiHom R).toFun (x1 : MvPoly4 R) = Dual.eps R := by
  unfold phiHom x1
  rw [Poly.eval₂_C, Poly.eval₂_C, Poly.eval₂_C, Poly.eval₂_X]

theorem phi_x2 : (phiHom R).toFun (x2 : MvPoly4 R) = Dual.eps R := by
  unfold phiHom x2
  rw [Poly.eval₂_C, Poly.eval₂_C, Poly.eval₂_X]

theorem phi_x3 : (phiHom R).toFun (x3 : MvPoly4 R) = 0 := by
  unfold phiHom x3
  rw [Poly.eval₂_C, Poly.eval₂_X]

theorem phi_x4 : (phiHom R).toFun (x4 : MvPoly4 R) = 0 := by
  unfold phiHom x4
  rw [Poly.eval₂_X]

end MvPoly4Defs

/-! ## 5. The Counterexample to Conjecture 1 of Yoshida (2010) -/

/-- The 1 × 4 design matrix `A_T = (1, 1, 1, 1)` acting on `ℤ⁴` and `ℕ⁴`. -/
abbrev Vec4Z := Int × Int × Int × Int
abbrev Vec4N := Nat × Nat × Nat × Nat

def applyA_Z (v : Vec4Z) : Int := v.1 + v.2.1 + v.2.2.1 + v.2.2.2
def applyA_N (n : Vec4N) : Nat := n.1 + n.2.1 + n.2.2.1 + n.2.2.2

/-- The observed table `n_obs = (1, 0, 0, 0)` with strictly positive margin `t = A_T(n_obs) = 1 > 0`. -/
def n_obs : Vec4N := (1, 0, 0, 0)
def t_margin : Nat := applyA_N n_obs

theorem t_margin_pos : t_margin > 0 := Nat.zero_lt_one

/-- The fiber `F_T(n_obs) = { n ∈ ℕ⁴ | A_T(n) = A_T(n_obs) }`. -/
def inFiber (n : Vec4N) : Prop := applyA_N n = t_margin

/-- The 4 moves in `M ⊂ ker(A_T) ∩ ℤ⁴`. -/
def m1 : Vec4Z := (1, -1, 0, 0)
def m2 : Vec4Z := (0, 0, 1, -1)
def m3 : Vec4Z := (2, -1, -1, 0)
def m4 : Vec4Z := (1, 0, -2, 1)

def movesM : List Vec4Z := [m1, m2, m3, m4]

theorem movesM_in_ker : ∀ m ∈ movesM, applyA_Z m = 0 := by
  intro m hm
  simp only [movesM, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

/-- Vector addition and integer scaling on `ℤ⁴`. -/
def addZ (u v : Vec4Z) : Vec4Z := (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)
def smulZ (c : Int) (v : Vec4Z) : Vec4Z := (c * v.1, c * v.2.1, c * v.2.2.1, c * v.2.2.2)

/-- `M` is a lattice basis of `ker(A_T) ∩ ℤ⁴` (Yoshida 2010, p. 17):
    every `v ∈ ker(A_T) ∩ ℤ⁴` is an integer linear combination of `m1, m2, m3, m4`. -/
theorem movesM_is_lattice_basis (v : Vec4Z) (hv : applyA_Z v = 0) :
    ∃ c1 c2 c3 c4 : Int,
      v = addZ (addZ (addZ (smulZ c1 m1) (smulZ c2 m2)) (smulZ c3 m3)) (smulZ c4 m4) := by
  rcases v with ⟨v1, v2, v3, v4⟩
  refine ⟨-(v1 + 2 * v2), -v4, v1 + v2, 0, ?_⟩
  simp only [applyA_Z] at hv
  simp only [addZ, smulZ, m1, m2, m3, m4, Prod.mk.injEq]
  omega

section AlgebraicProof
variable {R : Type} [IDomain R]

/-- The 4 binomial generators of `I_M` corresponding to `m1, m2, m3, m4`. -/
def g1 : MvPoly4 R := x1 - x2
def g2 : MvPoly4 R := x3 - x4
def g3 : MvPoly4 R := x1 * x1 - x2 * x3
def g4 : MvPoly4 R := x1 * x4 - x3 * x3

/-- `I_M = ⟨x₁ - x₂, x₃ - x₄, x₁² - x₂ x₃, x₁ x₄ - x₃²⟩`. -/
def I_M : Ideal (MvPoly4 R) := Ideal.ofList [g1, g2, g3, g4]

/-- `I_{A_T} = ⟨x₁ - x₂, x₁ - x₃, x₃ - x₄⟩` (the toric ideal of `A_T = (1, 1, 1, 1)`). -/
def I_AT : Ideal (MvPoly4 R) := Ideal.ofList [x1 - x2, x1 - x3, x3 - x4]

/-- `I₁ = ⟨x₁, x₂, x₃, x₄⟩` (the monomial ideal for the single positive margin `t₁ = 1 > 0`). -/
def I_1 : Ideal (MvPoly4 R) := Ideal.ofList [x1, x2, x3, x4]

/-- `I_L = (I_M : I₁)` as in Theorem 2 / Conjecture 1 (Yoshida 2010, p. 19). -/
def I_L : Ideal (MvPoly4 R) := Ideal.colon I_M I_1

/-- `p = x₁ x₂ x₃ x₄`. -/
def p_prod : MvPoly4 R := x1 * x2 * x3 * x4

/-! ### Key algebraic identities showing `xᵢ · (x₁ - x₃) ∈ I_M` -/

theorem x1_mul_diff_mem_IM : (I_M (R := R)).mem (x1 * (x1 - x3)) := by
  rw [I_M, Ideal.mem_ofList4]
  refine ⟨-x3, 0, 1, 0, ?_⟩
  simp only [g1, g2, g3, g4, zero_mul, CRing.one_mul, add_zero, neg_mul]
  rw [mul_sub, mul_sub, sub_eq_add_neg (x3 * x1), neg_add, neg_neg,
      sub_eq_add_neg (x1 * x1), sub_eq_add_neg (x1 * x1)]
  calc x1 * x1 + -(x1 * x3)
      = -(x3 * x1) + (x1 * x1 + 0) := by
          rw [add_zero, CRing.mul_comm x3 x1, CRing.add_comm]
    _ = -(x3 * x1) + (x1 * x1 + (x3 * x2 + -(x2 * x3))) := by
          rw [CRing.mul_comm x3 x2, add_right_neg]
    _ = -(x3 * x1) + (x3 * x2 + (x1 * x1 + -(x2 * x3))) := by
          rw [← CRing.add_assoc (x1 * x1), CRing.add_comm (x1 * x1) (x3 * x2), CRing.add_assoc]
    _ = (-(x3 * x1) + x3 * x2) + (x1 * x1 + -(x2 * x3)) := by
          rw [CRing.add_assoc]

theorem x3_mul_diff_mem_IM : (I_M (R := R)).mem (x3 * (x1 - x3)) := by
  rw [I_M, Ideal.mem_ofList4]
  refine ⟨0, x1, 0, 1, ?_⟩
  simp only [g1, g2, g3, g4, zero_mul, CRing.one_mul, CRing.zero_add, add_zero]
  rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  calc x3 * x1 + -(x3 * x3)
      = x1 * x3 + (0 + -(x3 * x3)) := by rw [CRing.mul_comm x3 x1, CRing.zero_add]
    _ = x1 * x3 + ((-(x1 * x4) + x1 * x4) + -(x3 * x3)) := by rw [CRing.add_left_neg]
    _ = (x1 * x3 + -(x1 * x4)) + (x1 * x4 + -(x3 * x3)) := by
          rw [CRing.add_assoc (-(x1 * x4)), ← CRing.add_assoc (x1 * x3)]

theorem g1_mem_IM : (I_M (R := R)).mem (x1 - x2) := by
  rw [I_M, Ideal.mem_ofList4]
  refine ⟨1, 0, 0, 0, ?_⟩
  simp only [g1, CRing.one_mul, zero_mul, add_zero]

theorem g2_mem_IM : (I_M (R := R)).mem (x3 - x4) := by
  rw [I_M, Ideal.mem_ofList4]
  refine ⟨0, 1, 0, 0, ?_⟩
  simp only [g2, CRing.one_mul, zero_mul, CRing.zero_add, add_zero]

theorem x2_mul_diff_mem_IM : (I_M (R := R)).mem (x2 * (x1 - x3)) := by
  have h1 : (I_M (R := R)).mem (x1 * (x1 - x3)) := x1_mul_diff_mem_IM
  have h2 : (I_M (R := R)).mem ((x1 - x2) * (x1 - x3)) := I_M.mul_mem_right g1_mem_IM (x1 - x3)
  have heq : (x2 : MvPoly4 R) * (x1 - x3) = x1 * (x1 - x3) - (x1 - x2) * (x1 - x3) := by
    rw [sub_mul, sub_eq_add_neg (x1 * (x1 - x3)), sub_eq_add_neg (x1 * (x1 - x3)),
        neg_add, neg_neg, ← CRing.add_assoc, add_right_neg, CRing.zero_add]
  rw [heq]
  exact I_M.sub_mem h1 h2

theorem x4_mul_diff_mem_IM : (I_M (R := R)).mem (x4 * (x1 - x3)) := by
  have h1 : (I_M (R := R)).mem (x3 * (x1 - x3)) := x3_mul_diff_mem_IM
  have h2 : (I_M (R := R)).mem ((x3 - x4) * (x1 - x3)) := I_M.mul_mem_right g2_mem_IM (x1 - x3)
  have heq : (x4 : MvPoly4 R) * (x1 - x3) = x3 * (x1 - x3) - (x3 - x4) * (x1 - x3) := by
    rw [sub_mul, sub_eq_add_neg (x3 * (x1 - x3)), sub_eq_add_neg (x3 * (x1 - x3)),
        neg_add, neg_neg, ← CRing.add_assoc, add_right_neg, CRing.zero_add]
  rw [heq]
  exact I_M.sub_mem h1 h2

/-- Theorem: `I_M` is NOT a radical ideal: `(x₁ - x₃)² ∈ I_M` while `x₁ - x₃ ∉ I_M`. -/
theorem I_M_not_radical : ¬ Ideal.isRadical (I_M (R := R)) := by
  intro hrad
  have hsq : (I_M (R := R)).mem (pow (x1 - x3) 2) := by
    rw [pow_two, sub_mul]
    exact I_M.sub_mem x1_mul_diff_mem_IM x3_mul_diff_mem_IM
  have hmem : (I_M (R := R)).mem (x1 - x3) := hrad (x1 - x3) ⟨2, by omega, hsq⟩
  -- Apply the dual-number homomorphism φ: every element of I_M maps to 0
  have hphi_IM : ∀ f, (I_M (R := R)).mem f → (phiHom R).toFun f = 0 := by
    intro f hf
    rw [I_M, Ideal.mem_ofList4] at hf
    rcases hf with ⟨a1, a2, a3, a4, rfl⟩
    rw [(phiHom R).map_add, (phiHom R).map_add, (phiHom R).map_add,
        (phiHom R).map_mul, (phiHom R).map_mul, (phiHom R).map_mul, (phiHom R).map_mul]
    have hg1 : (phiHom R).toFun (g1 (R := R)) = 0 := by
      unfold g1; rw [(phiHom R).map_sub, phi_x1, phi_x2, sub_self]
    have hg2 : (phiHom R).toFun (g2 (R := R)) = 0 := by
      unfold g2; rw [(phiHom R).map_sub, phi_x3, phi_x4, sub_self]
    have hg3 : (phiHom R).toFun (g3 (R := R)) = 0 := by
      unfold g3
      rw [(phiHom R).map_sub, (phiHom R).map_mul, (phiHom R).map_mul,
          phi_x1, phi_x2, phi_x3, Dual.eps_sq, mul_zero, sub_self]
    have hg4 : (phiHom R).toFun (g4 (R := R)) = 0 := by
      unfold g4
      rw [(phiHom R).map_sub, (phiHom R).map_mul, (phiHom R).map_mul,
          phi_x1, phi_x3, phi_x4, mul_zero, mul_zero, sub_self]
    rw [hg1, hg2, hg3, hg4, mul_zero, mul_zero, mul_zero, mul_zero,
        CRing.zero_add, CRing.zero_add, CRing.zero_add]
  have h0 := hphi_IM (x1 - x3) hmem
  rw [(phiHom R).map_sub, phi_x1, phi_x3, sub_zero] at h0
  exact Dual.eps_ne_zero h0

/-- Exact kernel characterization: `f ∈ I_{A_T} ↔ ψ(f) = 0`. -/
theorem mem_I_AT_iff_psi_eq_zero (f : MvPoly4 R) :
    (I_AT (R := R)).mem f ↔ (psiHom R).toFun f = 0 := by
  constructor
  · intro hf
    rw [I_AT, Ideal.mem_ofList3] at hf
    rcases hf with ⟨a1, a2, a3, rfl⟩
    rw [(psiHom R).map_add, (psiHom R).map_add,
        (psiHom R).map_mul, (psiHom R).map_mul, (psiHom R).map_mul,
        (psiHom R).map_sub, (psiHom R).map_sub, (psiHom R).map_sub,
        psi_x1, psi_x2, psi_x3, psi_x4, sub_self, mul_zero, mul_zero, mul_zero,
        CRing.zero_add, CRing.zero_add]
  · intro hpsi
    -- Apply Factor Theorem 3 times: x4 = x3, x3 = x1, x2 = x1
    -- Step 1: divide f by (x4 - x3) = X - C(Poly.X) in Poly (Poly (Poly (Poly R)))
    rcases Poly.factor_theorem f (Poly.X : Poly (Poly (Poly R))) with ⟨q4, hq4⟩
    let f3 : Poly (Poly (Poly R)) := (Poly.eval₂ (Poly.idHom _) Poly.X).toFun f
    rcases Poly.factor_theorem f3 (Poly.C Poly.X : Poly (Poly R)) with ⟨q3, hq3⟩
    let f2 : Poly (Poly R) := (Poly.eval₂ (Poly.idHom _) (Poly.C Poly.X)).toFun f3
    rcases Poly.factor_theorem f2 (Poly.X : Poly R) with ⟨q2, hq2⟩
    let f1 : Poly R := (Poly.eval₂ (Poly.idHom _) Poly.X).toFun f2
    -- Combine into f = q4 * (x4 - x3) + C q3 * (x3 - x1) + C(C q2) * (x2 - x1) + C(C(C f1))
    have hf3_eq : f3 = q3 * (Poly.X - Poly.C (Poly.C Poly.X)) + Poly.C f2 := by
      have h := congrArg (fun u => u + Poly.C f2) hq3
      rw [sub_eq_add_neg, CRing.add_assoc, CRing.add_left_neg, add_zero] at h
      exact h
    have hf2_eq : f2 = q2 * (Poly.X - Poly.C Poly.X) + Poly.C f1 := by
      have h := congrArg (fun u => u + Poly.C f1) hq2
      rw [sub_eq_add_neg, CRing.add_assoc, CRing.add_left_neg, add_zero] at h
      exact h
    have hf_eq : f = q4 * (x4 - x3) + Poly.C q3 * (x3 - x1) + Poly.C (Poly.C q2) * (x2 - x1) +
                     Poly.C (Poly.C (Poly.C f1)) := by
      have h := congrArg (fun u => u + Poly.C f3) hq4
      rw [sub_eq_add_neg, CRing.add_assoc, CRing.add_left_neg, add_zero] at h
      rw [h, hf3_eq, Poly.C_add, Poly.C_mul, Poly.C_sub,
          hf2_eq, Poly.C_add, Poly.C_add, Poly.C_mul, Poly.C_mul, Poly.C_sub, Poly.C_sub]
      change q4 * (x4 - x3) + (Poly.C q3 * (x3 - x1) + (Poly.C (Poly.C q2) * (x2 - x1) + Poly.C (Poly.C (Poly.C f1)))) = _
      rw [← CRing.add_assoc, ← CRing.add_assoc]
    -- Apply psiHom to hf_eq to deduce f1 = 0
    have hf1_zero : f1 = 0 := by
      have h1 := congrArg (psiHom R).toFun hf_eq
      rw [hpsi] at h1
      rw [(psiHom R).map_add, (psiHom R).map_add, (psiHom R).map_add,
          (psiHom R).map_mul, (psiHom R).map_mul, (psiHom R).map_mul,
          (psiHom R).map_sub, (psiHom R).map_sub, (psiHom R).map_sub,
          psi_x1, psi_x2, psi_x3, psi_x4, sub_self, mul_zero, mul_zero, mul_zero,
          CRing.zero_add, CRing.zero_add, CRing.zero_add] at h1
      have hpsi_CCC : (psiHom R).toFun (Poly.C (Poly.C (Poly.C f1))) = f1 := by
        unfold psiHom
        rw [Poly.eval₂_C, Poly.eval₂_C, Poly.eval₂_C]; rfl
      rw [hpsi_CCC] at h1
      exact h1.symm
    -- Now rewrite f as a combination of (x1 - x2), (x1 - x3), (x3 - x4)
    rw [hf1_zero] at hf_eq
    have hC0 : Poly.C (Poly.C (Poly.C (0 : Poly R))) = (0 : MvPoly4 R) := by
      rw [Poly.C_zero, Poly.C_zero, Poly.C_zero]
    rw [hC0, add_zero] at hf_eq
    rw [I_AT, Ideal.mem_ofList3]
    refine ⟨-Poly.C (Poly.C q2), -Poly.C q3, -q4, ?_⟩
    have hflip : ∀ a b c : MvPoly4 R, (-a) * (b - c) = a * (c - b) := by
      intro a b c
      rw [neg_mul, mul_sub, sub_eq_add_neg, neg_add, neg_neg, CRing.add_comm, ← sub_eq_add_neg, ← mul_sub]
    rw [hflip, hflip, hflip, hf_eq]
    calc q4 * (x4 - x3) + Poly.C q3 * (x3 - x1) + Poly.C (Poly.C q2) * (x2 - x1)
        = Poly.C (Poly.C q2) * (x2 - x1) + (q4 * (x4 - x3) + Poly.C q3 * (x3 - x1)) := CRing.add_comm _ _
      _ = Poly.C (Poly.C q2) * (x2 - x1) + (Poly.C q3 * (x3 - x1) + q4 * (x4 - x3)) := by
            rw [CRing.add_comm (q4 * (x4 - x3))]
      _ = Poly.C (Poly.C q2) * (x2 - x1) + Poly.C q3 * (x3 - x1) + q4 * (x4 - x3) := by
            rw [← CRing.add_assoc]

theorem I_M_subset_I_AT : ∀ f, (I_M (R := R)).mem f → (I_AT (R := R)).mem f := by
  intro f hf
  rw [mem_I_AT_iff_psi_eq_zero]
  rw [I_M, Ideal.mem_ofList4] at hf
  rcases hf with ⟨a1, a2, a3, a4, rfl⟩
  rw [(psiHom R).map_add, (psiHom R).map_add, (psiHom R).map_add,
      (psiHom R).map_mul, (psiHom R).map_mul, (psiHom R).map_mul, (psiHom R).map_mul]
  have h1 : (psiHom R).toFun (g1 (R := R)) = 0 := by
    unfold g1; rw [(psiHom R).map_sub, psi_x1, psi_x2, sub_self]
  have h2 : (psiHom R).toFun (g2 (R := R)) = 0 := by
    unfold g2; rw [(psiHom R).map_sub, psi_x3, psi_x4, sub_self]
  have h3 : (psiHom R).toFun (g3 (R := R)) = 0 := by
    unfold g3; rw [(psiHom R).map_sub, (psiHom R).map_mul, (psiHom R).map_mul, psi_x1, psi_x2, psi_x3, sub_self]
  have h4 : (psiHom R).toFun (g4 (R := R)) = 0 := by
    unfold g4; rw [(psiHom R).map_sub, (psiHom R).map_mul, (psiHom R).map_mul, psi_x1, psi_x3, psi_x4, sub_self]
  rw [h1, h2, h3, h4, mul_zero, mul_zero, mul_zero, mul_zero,
      CRing.zero_add, CRing.zero_add, CRing.zero_add]

theorem X_ne_zero : (Poly.X : Poly R) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : Poly R => p.coeff 1) h
  exact IDomain.one_ne_zero h1

/-- Theorem: `I_L = (I_M : I₁) = I_{A_T}`. -/
theorem I_L_eq_I_AT (f : MvPoly4 R) : (I_L (R := R)).mem f ↔ (I_AT (R := R)).mem f := by
  constructor
  · intro hf
    have hx1 : (I_1 (R := R)).mem x1 := by
      rw [I_1, Ideal.mem_ofList4]; exact ⟨1, 0, 0, 0, by simp [CRing.one_mul, zero_mul, add_zero]⟩
    have hfx1 : (I_M (R := R)).mem (f * x1) := hf x1 hx1
    have hAT : (I_AT (R := R)).mem (f * x1) := I_M_subset_I_AT _ hfx1
    rw [mem_I_AT_iff_psi_eq_zero] at hAT ⊢
    rw [(psiHom R).map_mul, psi_x1] at hAT
    rcases IDomain.mul_eq_zero _ _ hAT with h | h
    · exact h
    · exact absurd h X_ne_zero
  · intro hf g hg
    rw [I_1, Ideal.mem_ofList4] at hg
    rcases hg with ⟨b1, b2, b3, b4, rfl⟩
    rw [CRing.left_distrib, CRing.left_distrib, CRing.left_distrib]
    have hmul_xi : ∀ xi : MvPoly4 R,
        (I_M (R := R)).mem (xi * (x1 - x3)) → (I_M (R := R)).mem (f * xi) := by
      intro xi hxi
      rw [I_AT, Ideal.mem_ofList3] at hf
      rcases hf with ⟨a1, a2, a3, rfl⟩
      rw [right_distrib, right_distrib]
      apply I_M.add_mem
      · apply I_M.add_mem
        · rw [CRing.mul_assoc]; exact I_M.mul_mem_left a1 (I_M.mul_mem_right g1_mem_IM xi)
        · rw [CRing.mul_assoc, CRing.mul_comm (x1 - x3) xi]
          exact I_M.mul_mem_left a2 hxi
      · rw [CRing.mul_assoc]; exact I_M.mul_mem_left a3 (I_M.mul_mem_right g2_mem_IM xi)
    have step : ∀ (b xi : MvPoly4 R), (I_M (R := R)).mem (f * xi) → (I_M (R := R)).mem (f * (b * xi)) := by
      intro b xi h
      have heq : f * (b * xi) = b * (f * xi) := by
        rw [← CRing.mul_assoc, CRing.mul_comm f b, CRing.mul_assoc]
      rw [heq]; exact I_M.mul_mem_left b h
    exact I_M.add_mem (I_M.add_mem (I_M.add_mem
      (step b1 x1 (hmul_xi x1 x1_mul_diff_mem_IM))
      (step b2 x2 (hmul_xi x2 x2_mul_diff_mem_IM)))
      (step b3 x3 (hmul_xi x3 x3_mul_diff_mem_IM)))
      (step b4 x4 (hmul_xi x4 x4_mul_diff_mem_IM))

/-- Theorem: `(I_L : p) = I_L`, where `p = x₁ x₂ x₃ x₄`. -/
theorem I_L_colon_p_eq (f : MvPoly4 R) :
    (Ideal.colonElem (I_L (R := R)) p_prod).mem f ↔ (I_L (R := R)).mem f := by
  constructor
  · intro hf
    change (I_L (R := R)).mem (f * p_prod) at hf
    rw [I_L_eq_I_AT, mem_I_AT_iff_psi_eq_zero] at hf
    rw [I_L_eq_I_AT, mem_I_AT_iff_psi_eq_zero]
    unfold p_prod at hf
    rw [(psiHom R).map_mul, (psiHom R).map_mul, (psiHom R).map_mul, (psiHom R).map_mul,
        psi_x1, psi_x2, psi_x3, psi_x4] at hf
    rcases IDomain.mul_eq_zero _ _ hf with h1 | h2
    · exact h1
    · rcases IDomain.mul_eq_zero _ _ h2 with h3 | h4
      · rcases IDomain.mul_eq_zero _ _ h3 with h5 | h6
        · rcases IDomain.mul_eq_zero _ _ h5 with h7 | h8
          · exact absurd h7 X_ne_zero
          · exact absurd h8 X_ne_zero
        · exact absurd h6 X_ne_zero
      · exact absurd h4 X_ne_zero
  · intro hf
    exact (I_L (R := R)).mul_mem_right hf p_prod

/-- Theorem: Equation (6) of Yoshida (2010) holds: `(I_L : (I_L : p)) = ⟨1⟩`. -/
theorem eq6_holds :
    ∀ f : MvPoly4 R, (Ideal.colon (I_L (R := R)) (Ideal.colonElem I_L p_prod)).mem f := by
  intro f g hg
  rw [I_L_colon_p_eq] at hg
  exact (I_L (R := R)).mul_mem_left f hg

end AlgebraicProof

/-! ## 6. Fiber Disconnectedness under `M` -/

/-- A single valid step `u → v` in `ℕ⁴` using `±m` for some `m ∈ M`. -/
def validStep (u v : Vec4N) : Prop :=
  ∃ m ∈ movesM, ∃ eps : Int, (eps = 1 ∨ eps = -1) ∧
    (v.1 : Int) = (u.1 : Int) + eps * m.1 ∧
    (v.2.1 : Int) = (u.2.1 : Int) + eps * m.2.1 ∧
    (v.2.2.1 : Int) = (u.2.2.1 : Int) + eps * m.2.2.1 ∧
    (v.2.2.2 : Int) = (u.2.2.2 : Int) + eps * m.2.2.2

/-- Reachability by a finite sequence of valid moves in `M` staying inside `ℕ⁴`. -/
inductive ConnectedByM : Vec4N → Vec4N → Prop where
  | refl (u : Vec4N) : ConnectedByM u u
  | step {u v w : Vec4N} : validStep u v → ConnectedByM v w → ConnectedByM u w

def e1 : Vec4N := (1, 0, 0, 0)
def e3 : Vec4N := (0, 0, 1, 0)

theorem e1_in_fiber : inFiber e1 := rfl
theorem e3_in_fiber : inFiber e3 := rfl

/-- The subset `{(1,0,0,0), (0,1,0,0)}` is closed under all valid steps in `M`. -/
theorem left_component_closed {u v : Vec4N}
    (hu : u = (1, 0, 0, 0) ∨ u = (0, 1, 0, 0)) (hstep : validStep u v) :
    v = (1, 0, 0, 0) ∨ v = (0, 1, 0, 0) := by
  rcases hstep with ⟨m, hm, eps, heps, h1, h2, h3, h4⟩
  rcases v with ⟨v1, v2, v3, v4⟩
  simp only [movesM, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hu with rfl | rfl <;>
  rcases hm with rfl | rfl | rfl | rfl <;>
  rcases heps with rfl | rfl <;>
  simp only [m1, m2, m3, m4] at h1 h2 h3 h4 <;>
  (try omega)
  · right; simp only [Prod.mk.injEq]; omega
  · left; simp only [Prod.mk.injEq]; omega

theorem fiber_not_connected : ¬ ConnectedByM e1 e3 := by
  have hinv : ∀ {u w : Vec4N}, ConnectedByM u w →
      (u = (1, 0, 0, 0) ∨ u = (0, 1, 0, 0)) →
      (w = (1, 0, 0, 0) ∨ w = (0, 1, 0, 0)) := by
    intro u w hconn
    induction hconn with
    | refl _ => intro hu; exact hu
    | step hst _ ih => intro hu; exact ih (left_component_closed hu hst)
  intro hconn
  rcases hinv hconn (Or.inl rfl) with h | h <;> cases h

/-! ## 7. Main Theorem: Complete Disproof of Conjecture 1 -/

/--
  Main Theorem (Disproof of Conjecture 1 of Yoshida, 2010):
  For the 1 × 4 design matrix `A_T = (1, 1, 1, 1)`, observed table `n_obs = (1, 0, 0, 0)`
  with positive margin `t₁ = 1 > 0`, and move set
  `M = {(1,-1,0,0), (0,0,1,-1), (2,-1,-1,0), (1,0,-2,1)}`:
  1. `M ⊂ ker(A_T) ∩ ℤ⁴` and `M` is a lattice basis of `ker(A_T) ∩ ℤ⁴`;
  2. `I_M` is not radical;
  3. `I_L = (I_M : I₁) = I_{A_T}` and equation (6) holds: `(I_L : (I_L : p)) = ⟨1⟩`;
  4. Yet `M` does NOT connect all tables in `F_T(n_obs)` (`e₁, e₃ ∈ F_T(n_obs)` are disconnected).
-/
theorem conjecture1_disproved (R : Type) [IDomain R] :
    (t_margin > 0) ∧
    (∀ m ∈ movesM, applyA_Z m = 0) ∧
    (∀ v : Vec4Z, applyA_Z v = 0 →
      ∃ c1 c2 c3 c4 : Int,
        v = addZ (addZ (addZ (smulZ c1 m1) (smulZ c2 m2)) (smulZ c3 m3)) (smulZ c4 m4)) ∧
    (¬ Ideal.isRadical (I_M (R := R))) ∧
    (∀ f : MvPoly4 R, (I_L (R := R)).mem f ↔ (I_AT (R := R)).mem f) ∧
    (∀ f : MvPoly4 R, (Ideal.colon (I_L (R := R)) (Ideal.colonElem I_L p_prod)).mem f) ∧
    (inFiber e1 ∧ inFiber e3 ∧ ¬ ConnectedByM e1 e3) :=
  ⟨t_margin_pos,
   movesM_in_ker,
   movesM_is_lattice_basis,
   I_M_not_radical,
   I_L_eq_I_AT,
   eq6_holds,
   ⟨e1_in_fiber, e3_in_fiber, fiber_not_connected⟩⟩

/-- Concrete instantiation for `Int` (showing `IDomain` is non-vacuous). -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

instance : IDomain Int where
  one_ne_zero := by decide
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

theorem conjecture1_disproved_Int :
    (t_margin > 0) ∧
    (∀ m ∈ movesM, applyA_Z m = 0) ∧
    (∀ v : Vec4Z, applyA_Z v = 0 →
      ∃ c1 c2 c3 c4 : Int,
        v = addZ (addZ (addZ (smulZ c1 m1) (smulZ c2 m2)) (smulZ c3 m3)) (smulZ c4 m4)) ∧
    (¬ Ideal.isRadical (I_M (R := Int))) ∧
    (∀ f : MvPoly4 Int, (I_L (R := Int)).mem f ↔ (I_AT (R := Int)).mem f) ∧
    (∀ f : MvPoly4 Int, (Ideal.colon (I_L (R := Int)) (Ideal.colonElem I_L p_prod)).mem f) ∧
    (inFiber e1 ∧ inFiber e3 ∧ ¬ ConnectedByM e1 e3) :=
  conjecture1_disproved Int

end YoshidaConj1

#print axioms YoshidaConj1.conjecture1_disproved
#print axioms YoshidaConj1.conjecture1_disproved_Int
