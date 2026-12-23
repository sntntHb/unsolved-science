/-!
# Complete Resolution of Problem 15 (Ganikhodzhaev, Mukhamedov, Rozikov, arXiv:0902.4207)

This standalone Lean 4 file (pure `Init`, zero external imports, zero custom axioms)
provides a complete necessary and sufficient characterization of the class of
finite-state quadratic stochastic operators (QSOs) obtainable by the Gibbs-graph
construction (17)-(18) of Section 12 in:

  R. N. Ganikhodzhaev, F. M. Mukhamedov, and U. A. Rozikov,
  "Quadratic Stochastic Operators and Processes: Results and Open Problems",
  arXiv:0902.4207 (IDA-QP 14(2):279-335, 2011).

Main results proved:
1. `problem15_characterization`:
   A QSO `V` on `S^{m-1}` (`m > 0`) is realizable by the Gibbs-graph construction
   (17)-(18) if and only if it satisfies:
   (a) `HasHammingPowerSupport V` (product-interval support with common-base powers),
   (b) `HasRatioIndependence V` (uniform pairwise proportionality on supports), and
   (c) `HasCycleConsistency V` (3-cycle Bradley-Terry / Kolmogorov consistency).
2. `gibbs_measure_unique`:
   The strictly positive Gibbs probability measure `μ` is uniquely determined by `V`
   with an explicit closed-form reconstruction formula from any basepoint `e₀`.
3. `volterra_gibbs_characterization`:
   A Volterra QSO with skew-symmetric matrix `A = (a_{ij})` is Gibbs-graph realizable
   if and only if `|a_{ij}| < 1` for all `i, j` and
   `a_{ij} + a_{jk} + a_{ki} + a_{ij} * a_{jk} * a_{ki} = 0` for all `i, j, k`.
4. `nonvolterra_cardinality_obstruction`:
   A non-Volterra QSO on `S^{m-1}` is Gibbs-graph realizable only if `m = s^N`
   for some `s ≥ 2` and `N ≥ 2` (in particular, impossible for `m = 2, 3, 5, 6, 7, ...`).
5. `one_step_graph_cliques`:
   In the 1-step graph `Γ_V`, the maximal cliques containing any vertex `x` are
   precisely the `q` coordinate fibers of sizes `s^{n_r}`, uniquely determining
   the component count `q` and component-state sizes from `V`.
6. `zakharevich_non_realizable`:
   For `m = 3`, any Volterra QSO whose parameters `a_{01}, a_{12}, a_{20}` share the
   same nonzero sign (the Theorem 3 non-ergodic family) is never Gibbs-graph realizable.
-/

namespace GibbsQSO

/-! ## Section 1: Linearly Ordered Field -/

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a : F, le a a
  le_trans : ∀ a b c : F, le a b → le b c → le a c
  le_antisymm : ∀ a b : F, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : F, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : F, le a b → le (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

section FieldLemmas

variable {F : Type} [OrderedField F]

local notation "fzero" => (OrderedField.zero : F)
local notation "fone" => (OrderedField.one : F)
local infixl:65 " +ᶠ " => OrderedField.add
local prefix:75 "-ᶠ" => OrderedField.neg
local infixl:65 " -ᶠ " => fun a b => OrderedField.add a (OrderedField.neg b)
local infixl:70 " *ᶠ " => OrderedField.mul
local infixl:70 " /ᶠ " => fun a b => OrderedField.mul a (OrderedField.inv b)
local infix:50 " ≤ᶠ " => OrderedField.le
local infix:50 " <ᶠ " => OrderedField.lt

theorem fadd_zero (a : F) : a +ᶠ fzero = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem fadd_right_neg (a : F) : a +ᶠ (-ᶠa) = fzero := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem fmul_one (a : F) : a *ᶠ fone = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem fright_distrib (a b c : F) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : c +ᶠ a = c +ᶠ b) : a = b := by
  have h1 : (-ᶠc) +ᶠ (c +ᶠ a) = (-ᶠc) +ᶠ (c +ᶠ b) := congrArg (OrderedField.add (-ᶠc)) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
      OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : F} (h : a +ᶠ c = b +ᶠ c) : a = b := by
  apply fadd_left_cancel (c := c)
  rw [OrderedField.add_comm c a, OrderedField.add_comm c b]
  exact h

theorem fmul_zero (a : F) : a *ᶠ fzero = fzero := by
  have h : a *ᶠ fzero +ᶠ a *ᶠ fzero = a *ᶠ fzero +ᶠ fzero := by
    rw [← OrderedField.left_distrib, OrderedField.zero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : F) : fzero *ᶠ a = fzero := by
  rw [OrderedField.mul_comm, fmul_zero]

theorem fneg_neg (a : F) : -ᶠ(-ᶠa) = a := by
  apply fadd_right_cancel (c := -ᶠa)
  rw [OrderedField.add_left_neg, fadd_right_neg]

theorem fneg_zero : -ᶠ(fzero : F) = fzero := by
  apply fadd_left_cancel (c := fzero)
  rw [fadd_right_neg, OrderedField.zero_add]

theorem fmul_neg (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  apply fadd_left_cancel (c := a *ᶠ b)
  rw [← OrderedField.left_distrib, fadd_right_neg, fmul_zero, fadd_right_neg]

theorem fneg_mul (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  rw [OrderedField.mul_comm, fmul_neg, OrderedField.mul_comm]

theorem fneg_add (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  apply fadd_left_cancel (c := a +ᶠ b)
  rw [fadd_right_neg]
  have h : (a +ᶠ b) +ᶠ ((-ᶠa) +ᶠ (-ᶠb)) = (a +ᶠ (-ᶠa)) +ᶠ (b +ᶠ (-ᶠb)) := by
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (-ᶠa) (-ᶠb),
        OrderedField.add_comm b (-ᶠa), OrderedField.add_assoc (-ᶠa) b (-ᶠb),
        ← OrderedField.add_assoc]
  rw [h, fadd_right_neg, fadd_right_neg, OrderedField.zero_add]

theorem fsub_self (a : F) : a -ᶠ a = fzero := fadd_right_neg a

theorem fsub_eq_zero {a b : F} : a -ᶠ b = fzero ↔ a = b := by
  constructor
  · intro h
    have h1 : (a -ᶠ b) +ᶠ b = fzero +ᶠ b := congrArg (fun x => x +ᶠ b) h
    rw [OrderedField.add_assoc, OrderedField.add_left_neg, fadd_zero, OrderedField.zero_add] at h1
    exact h1
  · intro h; rw [h, fsub_self]

theorem finv_mul_cancel {a : F} (ha : a ≠ fzero) : OrderedField.inv a *ᶠ a = fone := by
  rw [OrderedField.mul_comm, OrderedField.mul_inv_cancel a ha]

theorem fmul_left_cancel {a b c : F} (hc : c ≠ fzero) (h : c *ᶠ a = c *ᶠ b) : a = b := by
  have h1 : OrderedField.inv c *ᶠ (c *ᶠ a) = OrderedField.inv c *ᶠ (c *ᶠ b) :=
    congrArg (OrderedField.mul (OrderedField.inv c)) h
  rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
      finv_mul_cancel hc, OrderedField.one_mul, OrderedField.one_mul] at h1
  exact h1

theorem fmul_right_cancel {a b c : F} (hc : c ≠ fzero) (h : a *ᶠ c = b *ᶠ c) : a = b := by
  apply fmul_left_cancel hc
  rw [OrderedField.mul_comm c a, OrderedField.mul_comm c b]
  exact h

theorem fdiv_mul_cancel {a b : F} (hb : b ≠ fzero) : (a /ᶠ b) *ᶠ b = a := by
  rw [OrderedField.mul_assoc, finv_mul_cancel hb, fmul_one]

theorem fmul_div_cancel {a b : F} (hb : b ≠ fzero) : (a *ᶠ b) /ᶠ b = a := by
  dsimp only
  rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, fmul_one]

theorem fdiv_eq_iff {a b c : F} (hb : b ≠ fzero) : a /ᶠ b = c ↔ a = c *ᶠ b := by
  constructor
  · intro h; rw [← h, fdiv_mul_cancel hb]
  · intro h; rw [h, fmul_div_cancel hb]

theorem flt_irrefl (a : F) : ¬ (a <ᶠ a) := by
  intro h
  exact ((OrderedField.lt_iff_le_not_le a a).mp h).2 (OrderedField.le_refl a)

theorem fle_of_flt {a b : F} (h : a <ᶠ b) : a ≤ᶠ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem fne_of_flt {a b : F} (h : a <ᶠ b) : a ≠ b := by
  intro heq; subst heq; exact flt_irrefl a h

theorem fne_of_fgt {a b : F} (h : b <ᶠ a) : a ≠ b :=
  fun heq => fne_of_flt h heq.symm

theorem flt_trans {a b c : F} (h1 : a <ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c := by
  rw [OrderedField.lt_iff_le_not_le] at h1 h2 ⊢
  refine ⟨OrderedField.le_trans a b c h1.1 h2.1, fun hca => h1.2 (OrderedField.le_trans b c a h2.1 hca)⟩

theorem flt_of_le_of_lt {a b c : F} (h1 : a ≤ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c := by
  rw [OrderedField.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrderedField.le_trans a b c h1 h2.1, fun hca => h2.2 (OrderedField.le_trans c a b hca h1)⟩

theorem flt_of_lt_of_le {a b c : F} (h1 : a <ᶠ b) (h2 : b ≤ᶠ c) : a <ᶠ c := by
  rw [OrderedField.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrderedField.le_trans a b c h1.1 h2, fun hca => h1.2 (OrderedField.le_trans b c a h2 hca)⟩

theorem fnot_lt_iff_le {a b : F} : ¬ (a <ᶠ b) ↔ b ≤ᶠ a := by
  constructor
  · intro h
    cases OrderedField.le_total a b with
    | inl hab =>
      cases Classical.em (b ≤ᶠ a) with
      | inl hba => exact hba
      | inr hn => exact False.elim (h ((OrderedField.lt_iff_le_not_le a b).mpr ⟨hab, hn⟩))
    | inr hba => exact hba
  · intro hba hlt
    exact ((OrderedField.lt_iff_le_not_le a b).mp hlt).2 hba

theorem fadd_le_add_right {a b c : F} (h : a ≤ᶠ b) : a +ᶠ c ≤ᶠ b +ᶠ c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem fadd_le_add {a b c d : F} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c ≤ᶠ b +ᶠ d :=
  OrderedField.le_trans _ _ _ (fadd_le_add_right h1) (OrderedField.add_le_add_left c d b h2)

theorem fadd_lt_add_left {a b c : F} (h : a <ᶠ b) : c +ᶠ a <ᶠ c +ᶠ b := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedField.add_le_add_left a b c h.1, fun hle => h.2 ?_⟩
  have h1 := OrderedField.add_le_add_left (c +ᶠ b) (c +ᶠ a) (-ᶠc) hle
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
      OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem fadd_lt_add_right {a b c : F} (h : a <ᶠ b) : a +ᶠ c <ᶠ b +ᶠ c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact fadd_lt_add_left h

theorem fadd_pos {a b : F} (ha : fzero <ᶠ a) (hb : fzero <ᶠ b) : fzero <ᶠ a +ᶠ b := by
  have h1 : fzero +ᶠ fzero <ᶠ a +ᶠ fzero := fadd_lt_add_right ha
  have h2 : a +ᶠ fzero <ᶠ a +ᶠ b := fadd_lt_add_left hb
  rw [OrderedField.zero_add] at h1
  exact flt_trans h1 h2

theorem fadd_pos_of_pos_of_nonneg {a b : F} (ha : fzero <ᶠ a) (hb : fzero ≤ᶠ b) : fzero <ᶠ a +ᶠ b := by
  have h1 : fzero +ᶠ fzero <ᶠ a +ᶠ fzero := fadd_lt_add_right ha
  have h2 : a +ᶠ fzero ≤ᶠ a +ᶠ b := OrderedField.add_le_add_left fzero b a hb
  rw [OrderedField.zero_add] at h1
  exact flt_of_lt_of_le h1 h2

theorem fadd_pos_of_nonneg_of_pos {a b : F} (ha : fzero ≤ᶠ a) (hb : fzero <ᶠ b) : fzero <ᶠ a +ᶠ b := by
  rw [OrderedField.add_comm]
  exact fadd_pos_of_pos_of_nonneg hb ha

theorem fadd_nonneg {a b : F} (ha : fzero ≤ᶠ a) (hb : fzero ≤ᶠ b) : fzero ≤ᶠ a +ᶠ b := by
  have h := fadd_le_add ha hb
  rw [OrderedField.zero_add] at h
  exact h

theorem fneg_pos_of_lt_zero {a : F} (ha : a <ᶠ fzero) : fzero <ᶠ -ᶠa := by
  have h := fadd_lt_add_right (c := -ᶠa) ha
  rw [fadd_right_neg, OrderedField.zero_add] at h
  exact h

theorem flt_zero_of_neg_pos {a : F} (ha : fzero <ᶠ -ᶠa) : a <ᶠ fzero := by
  have h := fadd_lt_add_left (c := a) ha
  rw [fadd_zero, fadd_right_neg] at h
  exact h

theorem fzero_lt_one : (fzero : F) <ᶠ fone := by
  cases OrderedField.le_total fzero fone with
  | inl h =>
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨h, fun h1 => OrderedField.zero_ne_one (OrderedField.le_antisymm _ _ h h1)⟩
  | inr h =>
    have hlt : fone <ᶠ fzero := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨h, fun h1 => OrderedField.zero_ne_one (OrderedField.le_antisymm _ _ h1 h)⟩
    have hneg : fzero <ᶠ -ᶠ(fone : F) := fneg_pos_of_lt_zero hlt
    have hsq : fzero <ᶠ (-ᶠ(fone : F)) *ᶠ (-ᶠ(fone : F)) := OrderedField.mul_pos _ _ hneg hneg
    have heq : (-ᶠ(fone : F)) *ᶠ (-ᶠ(fone : F)) = fone := by
      rw [fneg_mul, fmul_neg, fneg_neg, OrderedField.one_mul]
    rw [heq] at hsq
    exact hsq

theorem finv_pos {a : F} (ha : fzero <ᶠ a) : fzero <ᶠ OrderedField.inv a := by
  have hne : a ≠ fzero := fne_of_fgt ha
  cases OrderedField.le_total fzero (OrderedField.inv a) with
  | inl h =>
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨h, fun h1 => ?_⟩
    have h0 : OrderedField.inv a = fzero := (OrderedField.le_antisymm _ _ h h1).symm
    have hmul := OrderedField.mul_inv_cancel a hne
    rw [h0, fmul_zero] at hmul
    exact OrderedField.zero_ne_one hmul
  | inr h =>
    cases Classical.em (OrderedField.inv a = fzero) with
    | inl h0 =>
      have hmul := OrderedField.mul_inv_cancel a hne
      rw [h0, fmul_zero] at hmul
      exact False.elim (OrderedField.zero_ne_one hmul)
    | inr hne' =>
      have hlt : OrderedField.inv a <ᶠ fzero := by
        rw [OrderedField.lt_iff_le_not_le]
        exact ⟨h, fun h1 => hne' (OrderedField.le_antisymm _ _ h h1)⟩
      have hneg := fneg_pos_of_lt_zero hlt
      have hprod := OrderedField.mul_pos _ _ ha hneg
      rw [fmul_neg, OrderedField.mul_inv_cancel a hne] at hprod
      have h1lt0 := flt_zero_of_neg_pos hprod
      exact False.elim (flt_irrefl fzero (flt_trans fzero_lt_one h1lt0))

theorem fdiv_pos {a b : F} (ha : fzero <ᶠ a) (hb : fzero <ᶠ b) : fzero <ᶠ a /ᶠ b :=
  OrderedField.mul_pos a (OrderedField.inv b) ha (finv_pos hb)

theorem fmul_nonneg {a b : F} (ha : fzero ≤ᶠ a) (hb : fzero ≤ᶠ b) : fzero ≤ᶠ a *ᶠ b := by
  cases Classical.em (a = fzero) with
  | inl h0 => rw [h0, fzero_mul]; exact OrderedField.le_refl _
  | inr hna =>
    cases Classical.em (b = fzero) with
    | inl h0 => rw [h0, fmul_zero]; exact OrderedField.le_refl _
    | inr hnb =>
      have hpa : fzero <ᶠ a := (OrderedField.lt_iff_le_not_le _ _).mpr
        ⟨ha, fun h => hna (OrderedField.le_antisymm _ _ h ha)⟩
      have hpb : fzero <ᶠ b := (OrderedField.lt_iff_le_not_le _ _).mpr
        ⟨hb, fun h => hnb (OrderedField.le_antisymm _ _ h hb)⟩
      exact fle_of_flt (OrderedField.mul_pos _ _ hpa hpb)

theorem fzero_lt_two : (fzero : F) <ᶠ fone +ᶠ fone :=
  fadd_pos fzero_lt_one fzero_lt_one

theorem ftwo_ne_zero : (fone : F) +ᶠ fone ≠ fzero :=
  fne_of_fgt fzero_lt_two

theorem flt_iff_sub_pos {a b : F} : a <ᶠ b ↔ fzero <ᶠ b -ᶠ a := by
  constructor
  · intro h
    have h1 := fadd_lt_add_right (c := -ᶠa) h
    rw [fadd_right_neg] at h1
    exact h1
  · intro h
    have h1 := fadd_lt_add_right (c := a) h
    rw [OrderedField.zero_add, OrderedField.add_assoc, OrderedField.add_left_neg, fadd_zero] at h1
    exact h1

theorem feq_zero_of_nonneg_of_not_pos {a : F} (h1 : fzero ≤ᶠ a) (h2 : ¬ (fzero <ᶠ a)) : a = fzero :=
  OrderedField.le_antisymm a fzero (fnot_lt_iff_le.mp h2) h1

end FieldLemmas

/-! ## Section 2: Finite Sums over `Fin m` and Bijections -/

def sumFin {F : Type} [OrderedField F] : {m : Nat} → (Fin m → F) → F
  | 0, _ => OrderedField.zero
  | m + 1, f => OrderedField.add (sumFin (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

section SumFinLemmas

variable {F : Type} [OrderedField F]

theorem sumFin_congr {m : Nat} {f g : Fin m → F} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_zero {m : Nat} : sumFin (fun _ : Fin m => (OrderedField.zero : F)) = OrderedField.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih, fadd_zero]

theorem sumFin_add {m : Nat} (f g : Fin m → F) :
    sumFin (fun i => OrderedField.add (f i) (g i)) = OrderedField.add (sumFin f) (sumFin g) := by
  induction m with
  | zero => simp only [sumFin, OrderedField.zero_add]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h : ∀ a b c d : F,
        OrderedField.add (OrderedField.add a b) (OrderedField.add c d) =
        OrderedField.add (OrderedField.add a c) (OrderedField.add b d) := by
      intro a b c d
      rw [OrderedField.add_assoc, ← OrderedField.add_assoc b c d,
          OrderedField.add_comm b c, OrderedField.add_assoc c b d,
          ← OrderedField.add_assoc]
    exact h _ _ _ _

theorem sumFin_mul_left {m : Nat} (c : F) (f : Fin m → F) :
    sumFin (fun i => OrderedField.mul c (f i)) = OrderedField.mul c (sumFin f) := by
  induction m with
  | zero => simp only [sumFin, fmul_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), OrderedField.left_distrib]

theorem sumFin_mul_right {m : Nat} (f : Fin m → F) (c : F) :
    sumFin (fun i => OrderedField.mul (f i) c) = OrderedField.mul (sumFin f) c := by
  induction m with
  | zero => simp only [sumFin, fzero_mul]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), fright_distrib]

theorem sumFin_nonneg {m : Nat} {f : Fin m → F} (h : ∀ i, OrderedField.le OrderedField.zero (f i)) :
    OrderedField.le OrderedField.zero (sumFin f) := by
  induction m with
  | zero => exact OrderedField.le_refl _
  | succ m ih =>
    simp only [sumFin]
    exact fadd_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem sumFin_pos_of_exists {m : Nat} {f : Fin m → F}
    (hnonneg : ∀ i, OrderedField.le OrderedField.zero (f i))
    (hex : ∃ i, OrderedField.lt OrderedField.zero (f i)) :
    OrderedField.lt OrderedField.zero (sumFin f) := by
  induction m with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [sumFin]
    rcases hex with ⟨i, hi⟩
    exact Fin.lastCases (motive := fun x => OrderedField.lt OrderedField.zero (f x) →
        OrderedField.lt OrderedField.zero (OrderedField.add (sumFin (fun j : Fin m => f j.castSucc)) (f (Fin.last m))))
      (fun hlast => fadd_pos_of_nonneg_of_pos (sumFin_nonneg (fun j => hnonneg j.castSucc)) hlast)
      (fun j hj => fadd_pos_of_pos_of_nonneg (ih (fun k => hnonneg k.castSucc) ⟨j, hj⟩) (hnonneg (Fin.last m)))
      i hi

theorem sumFin_pos {m : Nat} (hm : 0 < m) {f : Fin m → F}
    (h : ∀ i, OrderedField.lt OrderedField.zero (f i)) :
    OrderedField.lt OrderedField.zero (sumFin f) :=
  sumFin_pos_of_exists (fun i => fle_of_flt (h i)) ⟨⟨0, hm⟩, h ⟨0, hm⟩⟩

end SumFinLemmas

/-! ## Section 3: Bijections, Base-`s` Encoding, and Finite Simple Graphs -/

structure Equiv (α : Type) (β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Equiv.refl (α : Type) : Equiv α α where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def Equiv.symm {α β : Type} (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def Equiv.trans {α β γ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  left_inv := fun a => by simp [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by simp [e₁.right_inv, e₂.right_inv]

theorem Equiv.injective {α β : Type} (e : Equiv α β) {a₁ a₂ : α}
    (h : e.toFun a₁ = e.toFun a₂) : a₁ = a₂ := by
  have := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at this
  exact this

/-- Helper for base-`s` division bound. -/
private theorem div_lt_pow_of_lt_pow_succ {s n v : Nat} (hv : v < s ^ (n + 1)) :
    v / s < s ^ n := by
  have h1 : v < s * s ^ n := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact hv
  exact Nat.div_lt_of_lt_mul h1

private theorem mul_add_lt_pow_succ {s n r d : Nat} (hr : r < s ^ n) (hd : d < s) :
    r * s + d < s ^ (n + 1) := by
  have h1 : (r + 1) * s ≤ s ^ n * s := Nat.mul_le_mul_right s hr
  have h2 : r * s + s = (r + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.pow_succ]
  omega

/-- Base-`s` encoding: `(Fin n → Fin s) ≃ Fin (s ^ n)` for any `s ≥ 1`. -/
def finPowEquiv (s : Nat) (hs : 0 < s) : (n : Nat) → Equiv (Fin n → Fin s) (Fin (s ^ n))
  | 0 =>
    { toFun := fun _ => ⟨0, Nat.one_pos⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => by funext i; exact Fin.elim0 i
      right_inv := fun ⟨v, hv⟩ => by
        have hv1 : v < 1 := hv
        have hv0 : v = 0 := by omega
        subst hv0; rfl }
  | n + 1 =>
    let ih := finPowEquiv s hs n
    { toFun := fun f =>
        let r := ih.toFun (fun i : Fin n => f i.castSucc)
        let d := f (Fin.last n)
        ⟨r.val * s + d.val, mul_add_lt_pow_succ r.isLt d.isLt⟩
      invFun := fun x =>
        let q : Fin (s ^ n) := ⟨x.val / s, div_lt_pow_of_lt_pow_succ x.isLt⟩
        let rem : Fin s := ⟨x.val % s, Nat.mod_lt _ hs⟩
        Fin.lastCases rem (ih.invFun q)
      left_inv := fun f => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.lastCases_last]
          apply Fin.ext
          simp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f (Fin.last n)).isLt]
        · intro j
          simp only [Fin.lastCases_castSucc]
          have hdiv : ((ih.toFun (fun i : Fin n => f i.castSucc)).val * s + (f (Fin.last n)).val) / s =
              (ih.toFun (fun i : Fin n => f i.castSucc)).val := by
            rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt (f (Fin.last n)).isLt, Nat.add_zero]
          have hq : (⟨((ih.toFun (fun i : Fin n => f i.castSucc)).val * s + (f (Fin.last n)).val) / s,
              div_lt_pow_of_lt_pow_succ (mul_add_lt_pow_succ (ih.toFun (fun i : Fin n => f i.castSucc)).isLt (f (Fin.last n)).isLt)⟩ : Fin (s ^ n)) =
              ih.toFun (fun i : Fin n => f i.castSucc) := Fin.ext hdiv
          rw [hq]
          exact congrFun (ih.left_inv (fun i : Fin n => f i.castSucc)) j
      right_inv := fun x => by
        apply Fin.ext
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        have h1 : ih.toFun (ih.invFun ⟨x.val / s, div_lt_pow_of_lt_pow_succ x.isLt⟩) =
            ⟨x.val / s, div_lt_pow_of_lt_pow_succ x.isLt⟩ := ih.right_inv _
        rw [h1]
        simp only
        rw [Nat.mul_comm]
        exact Nat.div_add_mod x.val s }

/-- A finite simple graph (irreflexive, symmetric adjacency relation, no loops or multiple edges). -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

inductive Reachable {V : Type} (G : SimpleGraph V) : V → V → Prop where
  | refl (u : V) : Reachable G u u
  | step {u v w : V} : G.adj u v → Reachable G v w → Reachable G u w

theorem Reachable.trans {V : Type} {G : SimpleGraph V} {u v w : V}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem Reachable.symm {V : Type} {G : SimpleGraph V} {u v : V}
    (h : Reachable G u v) : Reachable G v u := by
  induction h with
  | refl _ => exact Reachable.refl _
  | step hadj _ ih => exact Reachable.trans ih (Reachable.step (G.symm _ _ hadj) (Reachable.refl _))

/-- Exact membership predicate for `Ω(G, σ₁, σ₂)` from eq. (17) of arXiv:0902.4207:
    on every connected component of `G`, `σ` agrees with `σ₁` or with `σ₂`. -/
def inOmegaG {N s : Nat} (G : SimpleGraph (Fin N)) (σ₁ σ₂ σ : Fin N → Fin s) : Prop :=
  ∀ v : Fin N, (∀ u : Fin N, Reachable G u v → σ u = σ₁ u) ∨
               (∀ u : Fin N, Reachable G u v → σ u = σ₂ u)

theorem inOmegaG_left {N s : Nat} (G : SimpleGraph (Fin N)) (σ₁ σ₂ : Fin N → Fin s) :
    inOmegaG G σ₁ σ₂ σ₁ :=
  fun _ => Or.inl (fun _ _ => rfl)

theorem inOmegaG_right {N s : Nat} (G : SimpleGraph (Fin N)) (σ₁ σ₂ : Fin N → Fin s) :
    inOmegaG G σ₁ σ₂ σ₂ :=
  fun _ => Or.inr (fun _ _ => rfl)

/-! ## Section 4: Connected Components Decomposition and Disjoint Cliques Graph -/

/-- Helper: index of an element in a `List` given membership proof. -/
def listIndexOf {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: t, x, h =>
    if hax : x = a then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      let idx := listIndexOf t x (by
        rcases List.mem_cons.mp h with rfl | ht
        · exact False.elim (hax rfl)
        · exact ht)
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

theorem listIndexOf_get {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), l[(listIndexOf l x hx).val]'(listIndexOf l x hx).isLt = x
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | a :: t, x, hx => by
    unfold listIndexOf
    split
    · next hax => exact hax.symm
    · next hax =>
      exact listIndexOf_get t x _

theorem listIndexOf_get_eq {α : Type} [DecidableEq α] :
    ∀ (l : List α) (_hl : l.Nodup) (i : Fin l.length) (_hmem : l[i.val]'i.isLt ∈ l),
      listIndexOf l (l[i.val]'i.isLt) _hmem = i
  | [], _, i, _ => Fin.elim0 i
  | a :: t, _, ⟨0, _⟩, _ => by
    unfold listIndexOf
    simp only [List.getElem_cons_zero, dite_true]
  | a :: t, hl, ⟨k + 1, hk⟩, _ => by
    unfold listIndexOf
    have hnot : t[k]'(Nat.lt_of_succ_lt_succ hk) ≠ a := by
      intro heq
      have hmem_t : a ∈ t := heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hk)
      exact (List.nodup_cons.mp hl).1 hmem_t
    simp only [List.getElem_cons_succ]
    split
    · next h => exact False.elim (hnot h)
    · next _ =>
      have ih := listIndexOf_get_eq t (List.nodup_cons.mp hl).2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        (List.getElem_mem (Nat.lt_of_succ_lt_succ hk))
      apply Fin.ext
      simp only
      exact congrArg (fun j : Fin t.length => j.val + 1) ih

theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | a :: t, hl, 0, 0, _, _, _ => rfl
  | a :: t, hl, 0, j + 1, _, hj, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : a ∈ t := heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    exact False.elim ((List.nodup_cons.mp hl).1 hmem)
  | a :: t, hl, i + 1, 0, hi, _, heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hmem : a ∈ t := heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    exact False.elim ((List.nodup_cons.mp hl).1 hmem)
  | a :: t, hl, i + 1, j + 1, hi, hj, heq => by
    have := nodup_getElem_inj (List.nodup_cons.mp hl).2 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) heq
    omega

/-- Connected component partition of a finite simple graph on `Fin N`. -/
structure GraphPartition {N : Nat} (G : SimpleGraph (Fin N)) where
  q : Nat
  hq : 0 < q
  n : Fin q → Nat
  hn : ∀ r, 0 < n r
  vEquiv : Equiv (Fin N) (Σ r : Fin q, Fin (n r))
  same_comp_iff : ∀ u v : Fin N, (vEquiv.toFun u).1 = (vEquiv.toFun v).1 ↔ Reachable G u v

/-- Any finite simple graph on `Fin N` (`N > 0`) has a connected-component partition. -/
noncomputable def graphPartitionOf {N : Nat} (hN : 0 < N) (G : SimpleGraph (Fin N)) :
    GraphPartition G := by
  classical
  let isMinRep (v : Fin N) : Prop := ∀ u : Fin N, u.val < v.val → ¬ Reachable G u v
  have exists_minRep : ∀ v : Fin N, ∃ u : Fin N, Reachable G u v ∧ isMinRep u := by
    intro v
    have hstrong : ∀ k : Nat, ∀ w : Fin N, w.val ≤ k → ∃ u : Fin N, Reachable G u w ∧ isMinRep u := by
      intro k
      induction k with
      | zero =>
        intro w hw
        refine ⟨w, Reachable.refl w, ?_⟩
        intro u hu
        omega
      | succ k ih =>
        intro w hw
        by_cases hmin : isMinRep w
        · exact ⟨w, Reachable.refl w, hmin⟩
        · have hex : ∃ u : Fin N, u.val < w.val ∧ Reachable G u w :=
            Classical.byContradiction fun hno =>
              hmin fun u hu hreach => hno ⟨u, hu, hreach⟩
          rcases hex with ⟨u, hult, hreach⟩
          rcases ih u (by omega) with ⟨u₀, hru, hmin₀⟩
          exact ⟨u₀, Reachable.trans hru hreach, hmin₀⟩
    exact hstrong v.val v (Nat.le_refl _)
  have minRep_unique : ∀ {u₁ u₂ v : Fin N},
      Reachable G u₁ v → Reachable G u₂ v → isMinRep u₁ → isMinRep u₂ → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2 hm1 hm2
    have hr : Reachable G u₁ u₂ := Reachable.trans h1 (Reachable.symm h2)
    by_cases hlt : u₁.val < u₂.val
    · exact False.elim (hm2 u₁ hlt hr)
    · by_cases hgt : u₂.val < u₁.val
      · exact False.elim (hm1 u₂ hgt (Reachable.symm hr))
      · exact Fin.ext (by omega)
  let reps : List (Fin N) := (List.finRange N).filter (fun v => decide (isMinRep v))
  have hreps_nodup : reps.Nodup := (List.nodup_finRange N).filter _
  have hmem_reps : ∀ v : Fin N, v ∈ reps ↔ isMinRep v := by
    intro v
    simp only [reps, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have h0_mem : (⟨0, hN⟩ : Fin N) ∈ reps := by
    rw [hmem_reps]
    intro u hu
    exact False.elim (Nat.not_lt_zero u.val hu)
  have hq_pos : 0 < reps.length := by
    cases h : reps with
    | nil => rw [h] at h0_mem; exact False.elim (List.not_mem_nil h0_mem)
    | cons _ _ => exact Nat.zero_lt_succ _
  let q := reps.length
  let repOf (v : Fin N) : Fin N := Classical.choose (exists_minRep v)
  have hrepOf_spec (v : Fin N) : Reachable G (repOf v) v ∧ isMinRep (repOf v) :=
    Classical.choose_spec (exists_minRep v)
  let comp (v : Fin N) : Fin q :=
    listIndexOf reps (repOf v) ((hmem_reps (repOf v)).mpr (hrepOf_spec v).2)
  have hcomp_eq_iff : ∀ u v : Fin N, comp u = comp v ↔ Reachable G u v := by
    intro u v
    constructor
    · intro heq
      have hget : reps[(comp u).val]'(comp u).isLt = reps[(comp v).val]'(comp v).isLt := by
        simp only [heq]
      rw [listIndexOf_get, listIndexOf_get] at hget
      have hu := (hrepOf_spec u).1
      have hv := (hrepOf_spec v).1
      rw [hget] at hu
      exact Reachable.trans (Reachable.symm hu) hv
    · intro hr
      have huniq : repOf u = repOf v :=
        minRep_unique (Reachable.trans (hrepOf_spec u).1 hr) (hrepOf_spec v).1
          (hrepOf_spec u).2 (hrepOf_spec v).2
      have hget : reps[(comp u).val]'(comp u).isLt = reps[(comp v).val]'(comp v).isLt := by
        rw [listIndexOf_get, listIndexOf_get, huniq]
      have hidx := nodup_getElem_inj hreps_nodup (comp u).isLt (comp v).isLt hget
      exact Fin.ext hidx
  have hcomp_surj : ∀ r : Fin q, ∃ v : Fin N, comp v = r := by
    intro r
    let v := reps[r.val]'r.isLt
    have hv_mem : v ∈ reps := List.getElem_mem r.isLt
    have hv_min : isMinRep v := (hmem_reps v).mp hv_mem
    have hrep_eq : repOf v = v :=
      minRep_unique (hrepOf_spec v).1 (Reachable.refl v) (hrepOf_spec v).2 hv_min
    refine ⟨v, ?_⟩
    have hget : reps[(comp v).val]'(comp v).isLt = reps[r.val]'r.isLt := by
      rw [listIndexOf_get, hrep_eq]
    have hidx := nodup_getElem_inj hreps_nodup (comp v).isLt r.isLt hget
    exact Fin.ext hidx
  let compVerts (r : Fin q) : List (Fin N) :=
    (List.finRange N).filter (fun v => decide (comp v = r))
  have hcv_nodup (r : Fin q) : (compVerts r).Nodup := (List.nodup_finRange N).filter _
  have hcv_mem (r : Fin q) (v : Fin N) : v ∈ compVerts r ↔ comp v = r := by
    simp only [compVerts, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hn_pos (r : Fin q) : 0 < (compVerts r).length := by
    rcases hcomp_surj r with ⟨v, hv⟩
    have hmem : v ∈ compVerts r := (hcv_mem r v).mpr hv
    cases h : compVerts r with
    | nil => rw [h] at hmem; exact False.elim (List.not_mem_nil hmem)
    | cons _ _ => exact Nat.zero_lt_succ _
  let vEquiv : Equiv (Fin N) (Σ r : Fin q, Fin (compVerts r).length) :=
    { toFun := fun v => ⟨comp v, listIndexOf (compVerts (comp v)) v ((hcv_mem (comp v) v).mpr rfl)⟩
      invFun := fun ⟨r, idx⟩ => (compVerts r)[idx.val]'idx.isLt
      left_inv := fun v => by
        simp only
        exact listIndexOf_get (compVerts (comp v)) v _
      right_inv := fun ⟨r, idx⟩ => by
        let v := (compVerts r)[idx.val]'idx.isLt
        have hcomp_v : comp v = r := (hcv_mem r v).mp (List.getElem_mem idx.isLt)
        refine Sigma.ext hcomp_v ?_
        have hidx_eq : ∀ (r' : Fin q) (hr' : r' = r) (hmem : v ∈ compVerts r'),
            HEq (listIndexOf (compVerts r') v hmem) idx := by
          intro r' hr' hmem
          subst hr'
          exact heq_of_eq (listIndexOf_get_eq (compVerts r') (hcv_nodup r') idx hmem)
        exact hidx_eq (comp v) hcomp_v _ }
  exact
    { q := q
      hq := hq_pos
      n := fun r => (compVerts r).length
      hn := hn_pos
      vEquiv := vEquiv
      same_comp_iff := hcomp_eq_iff }

/-- Induced bijection `(Fin N → Fin s) ≃ (∀ r : Fin P.q, Fin (s ^ P.n r))` from a graph partition. -/
def configPartitionEquiv {N s : Nat} (hs : 0 < s) {G : SimpleGraph (Fin N)}
    (P : GraphPartition G) :
    Equiv (Fin N → Fin s) (∀ r : Fin P.q, Fin (s ^ P.n r)) where
  toFun := fun σ r => (finPowEquiv s hs (P.n r)).toFun (fun j => σ (P.vEquiv.invFun ⟨r, j⟩))
  invFun := fun f v =>
    let p := P.vEquiv.toFun v
    (finPowEquiv s hs (P.n p.1)).invFun (f p.1) p.2
  left_inv := fun σ => by
    funext v
    simp only [(finPowEquiv s hs _).left_inv]
    exact congrArg σ (P.vEquiv.left_inv v)
  right_inv := fun f => by
    funext r
    have hinner : (fun j : Fin (P.n r) =>
        let p := P.vEquiv.toFun (P.vEquiv.invFun ⟨r, j⟩)
        (finPowEquiv s hs (P.n p.1)).invFun (f p.1) p.2) =
        (finPowEquiv s hs (P.n r)).invFun (f r) := by
      funext j
      dsimp only
      rw [P.vEquiv.right_inv ⟨r, j⟩]
    rw [hinner, (finPowEquiv s hs (P.n r)).right_inv]

/-- Under `configPartitionEquiv`, `inOmegaG G σ₁ σ₂ σ` is exact coordinatewise membership. -/
theorem inOmegaG_iff_partition {N s : Nat} (hs : 0 < s) {G : SimpleGraph (Fin N)}
    (P : GraphPartition G) (σ₁ σ₂ σ : Fin N → Fin s) :
    inOmegaG G σ₁ σ₂ σ ↔
      ∀ r : Fin P.q,
        (configPartitionEquiv hs P).toFun σ r = (configPartitionEquiv hs P).toFun σ₁ r ∨
        (configPartitionEquiv hs P).toFun σ r = (configPartitionEquiv hs P).toFun σ₂ r := by
  constructor
  · intro h r
    let v0 : Fin N := P.vEquiv.invFun ⟨r, ⟨0, P.hn r⟩⟩
    have hv0_comp : (P.vEquiv.toFun v0).1 = r := by
      have := P.vEquiv.right_inv ⟨r, ⟨0, P.hn r⟩⟩
      exact congrArg Sigma.fst this
    cases h v0 with
    | inl h1 =>
      left
      simp only [configPartitionEquiv]
      congr 1
      funext j
      apply h1
      rw [← P.same_comp_iff]
      have hj : (P.vEquiv.toFun (P.vEquiv.invFun ⟨r, j⟩)).1 = r :=
        congrArg Sigma.fst (P.vEquiv.right_inv ⟨r, j⟩)
      rw [hj, hv0_comp]
    | inr h2 =>
      right
      simp only [configPartitionEquiv]
      congr 1
      funext j
      apply h2
      rw [← P.same_comp_iff]
      have hj : (P.vEquiv.toFun (P.vEquiv.invFun ⟨r, j⟩)).1 = r :=
        congrArg Sigma.fst (P.vEquiv.right_inv ⟨r, j⟩)
      rw [hj, hv0_comp]
  · intro h v
    let r := (P.vEquiv.toFun v).1
    cases h r with
    | inl h1 =>
      left
      intro u hur
      have hu_comp : (P.vEquiv.toFun u).1 = r := (P.same_comp_iff u v).mpr hur
      have hfun : (fun j : Fin (P.n r) => σ (P.vEquiv.invFun ⟨r, j⟩)) =
                  (fun j : Fin (P.n r) => σ₁ (P.vEquiv.invFun ⟨r, j⟩)) :=
        (finPowEquiv s hs (P.n r)).injective h1
      have hu_eq : ∀ (p : Σ r' : Fin P.q, Fin (P.n r')) (hp : p = P.vEquiv.toFun u) (hr : p.1 = r),
          P.vEquiv.invFun ⟨r, hr ▸ p.2⟩ = u := by
        intro ⟨r', j'⟩ hp hr
        dsimp only at hr
        subst hr
        dsimp only
        rw [hp, P.vEquiv.left_inv]
      have := congrFun hfun (hu_comp ▸ (P.vEquiv.toFun u).2)
      rwa [hu_eq (P.vEquiv.toFun u) rfl hu_comp] at this
    | inr h2 =>
      right
      intro u hur
      have hu_comp : (P.vEquiv.toFun u).1 = r := (P.same_comp_iff u v).mpr hur
      have hfun : (fun j : Fin (P.n r) => σ (P.vEquiv.invFun ⟨r, j⟩)) =
                  (fun j : Fin (P.n r) => σ₂ (P.vEquiv.invFun ⟨r, j⟩)) :=
        (finPowEquiv s hs (P.n r)).injective h2
      have hu_eq : ∀ (p : Σ r' : Fin P.q, Fin (P.n r')) (hp : p = P.vEquiv.toFun u) (hr : p.1 = r),
          P.vEquiv.invFun ⟨r, hr ▸ p.2⟩ = u := by
        intro ⟨r', j'⟩ hp hr
        dsimp only at hr
        subst hr
        dsimp only
        rw [hp, P.vEquiv.left_inv]
      have := congrFun hfun (hu_comp ▸ (P.vEquiv.toFun u).2)
      rwa [hu_eq (P.vEquiv.toFun u) rfl hu_comp] at this

/-- Sum of natural numbers over `Fin q`. -/
def sumNat : {q : Nat} → (Fin q → Nat) → Nat
  | 0, _ => 0
  | q + 1, n => sumNat (fun r : Fin q => n r.castSucc) + n (Fin.last q)

theorem sumNat_pos {q : Nat} (hq : 0 < q) (n : Fin q → Nat) (hn : ∀ r, 0 < n r) :
    0 < sumNat n := by
  cases q with
  | zero => omega
  | succ q =>
    simp only [sumNat]
    have hlast := hn (Fin.last q)
    omega

/-- Bijection `(Σ r : Fin q, Fin (n r)) ≃ Fin (sumNat n)`. -/
def sigmaFinEquiv : {q : Nat} → (n : Fin q → Nat) → Equiv (Σ r : Fin q, Fin (n r)) (Fin (sumNat n))
  | 0, _ =>
    { toFun := fun ⟨r, _⟩ => Fin.elim0 r
      invFun := fun x => Fin.elim0 x
      left_inv := fun ⟨r, _⟩ => Fin.elim0 r
      right_inv := fun x => Fin.elim0 x }
  | q + 1, n =>
    let n' : Fin q → Nat := fun r => n r.castSucc
    let ih := sigmaFinEquiv n'
    let S := sumNat n'
    let fwd : (Σ r : Fin (q + 1), Fin (n r)) → Fin (S + n (Fin.last q)) := fun ⟨r, j⟩ =>
      Fin.lastCases (motive := fun r => Fin (n r) → Fin (S + n (Fin.last q)))
        (fun jlast => ⟨S + jlast.val, Nat.add_lt_add_left jlast.isLt S⟩)
        (fun r' j' =>
          let idx := ih.toFun ⟨r', j'⟩
          ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right S _)⟩)
        r j
    let bwd : Fin (S + n (Fin.last q)) → (Σ r : Fin (q + 1), Fin (n r)) := fun x =>
      if hx : x.val < S then
        let p := ih.invFun ⟨x.val, hx⟩
        ⟨p.1.castSucc, p.2⟩
      else
        ⟨Fin.last q, ⟨x.val - S, by have hlt := x.isLt; omega⟩⟩
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨r, j⟩ => by
        refine Fin.lastCases (motive := fun r => ∀ j : Fin (n r), bwd (fwd ⟨r, j⟩) = ⟨r, j⟩)
          (fun jlast => by
            dsimp only [fwd, bwd]
            rw [Fin.lastCases_last]
            split
            · next h =>
              dsimp only at h
              exact False.elim (by omega)
            · next _ =>
              refine Sigma.ext rfl ?_
              apply heq_of_eq
              apply Fin.ext
              dsimp only
              omega)
          (fun r' j' => by
            dsimp only [fwd, bwd]
            rw [Fin.lastCases_castSucc]
            split
            · next hlt =>
              have hback : ih.invFun ⟨(ih.toFun ⟨r', j'⟩).val, hlt⟩ = ⟨r', j'⟩ := ih.left_inv ⟨r', j'⟩
              dsimp only
              rw [hback]
            · next h => exact False.elim (h (ih.toFun ⟨r', j'⟩).isLt))
          r j
      right_inv := fun x => by
        change fwd (bwd x) = x
        by_cases hx : x.val < S
        · have hb : bwd x = ⟨(ih.invFun ⟨x.val, hx⟩).1.castSucc, (ih.invFun ⟨x.val, hx⟩).2⟩ := by
            dsimp only [bwd]
            split
            · rfl
            · next hn => exact False.elim (hn hx)
          rw [hb]
          dsimp only [fwd]
          rw [Fin.lastCases_castSucc]
          apply Fin.ext
          dsimp only
          exact congrArg Fin.val (ih.right_inv ⟨x.val, hx⟩)
        · have hb : bwd x = ⟨Fin.last q, ⟨x.val - S, by have hlt := x.isLt; change x.val < S + n (Fin.last q) at hlt; omega⟩⟩ := by
            dsimp only [bwd]
            split
            · next h => exact False.elim (hx h)
            · rfl
          rw [hb]
          dsimp only [fwd]
          rw [Fin.lastCases_last]
          apply Fin.ext
          dsimp only
          omega }

/-- Canonical finite simple graph realizing any positive component sizes `n : Fin q → Nat`:
    the disjoint union of cliques `K_{n_1} ⊔ ... ⊔ K_{n_q}`. -/
def disjointCliquesGraph {q : Nat} (n : Fin q → Nat) : SimpleGraph (Fin (sumNat n)) where
  adj u v := u ≠ v ∧ ((sigmaFinEquiv n).invFun u).1 = ((sigmaFinEquiv n).invFun v).1
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

theorem disjointCliquesGraph_reachable {q : Nat} (n : Fin q → Nat) (u v : Fin (sumNat n)) :
    Reachable (disjointCliquesGraph n) u v ↔
      ((sigmaFinEquiv n).invFun u).1 = ((sigmaFinEquiv n).invFun v).1 := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | step hadj _ ih => exact hadj.2.trans ih
  · intro hcomp
    by_cases huv : u = v
    · subst huv; exact Reachable.refl u
    · exact Reachable.step ⟨huv, hcomp⟩ (Reachable.refl v)

def disjointCliquesPartition {q : Nat} (hq : 0 < q) (n : Fin q → Nat) (hn : ∀ r, 0 < n r) :
    GraphPartition (disjointCliquesGraph n) where
  q := q
  hq := hq
  n := n
  hn := hn
  vEquiv := (sigmaFinEquiv n).symm
  same_comp_iff := fun u v => (disjointCliquesGraph_reachable n u v).symm

/-! ## Section 5: QSOs, Gibbs-Graph Construction (17)-(18), and Complete Characterization (Problem 15) -/

/-- A quadratic stochastic operator (QSO) on `S^{m-1}` over a linearly ordered field `F`. -/
structure QSO (F : Type) [OrderedField F] (m : Nat) where
  P : Fin m → Fin m → Fin m → F
  nonneg : ∀ i j k : Fin m, OrderedField.le OrderedField.zero (P i j k)
  symm : ∀ i j k : Fin m, P i j k = P j i k
  stoch : ∀ i j : Fin m, sumFin (fun k => P i j k) = OrderedField.one

section MainTheorems

variable {F : Type} [OrderedField F]

local notation "fzero" => (OrderedField.zero : F)
local notation "fone" => (OrderedField.one : F)
local infixl:65 " +ᶠ " => OrderedField.add
local prefix:75 "-ᶠ" => OrderedField.neg
local infixl:65 " -ᶠ " => fun a b => OrderedField.add a (OrderedField.neg b)
local infixl:70 " *ᶠ " => OrderedField.mul
local infixl:70 " /ᶠ " => fun a b => OrderedField.mul a (OrderedField.inv b)
local infix:50 " ≤ᶠ " => OrderedField.le
local infix:50 " <ᶠ " => OrderedField.lt

/-- The Gibbs-graph construction (17)-(18) of Section 12 in arXiv:0902.4207:
    there exist a finite allele set `Φ = Fin s` (`s ≥ 1`), a finite simple graph `G`
    on `Λ = Fin N` (`N ≥ 1`), a bijection `ι : Fin m ≃ (Fin N → Fin s)` identifying
    states with configurations `Ω = Φ^Λ`, and a strictly positive probability measure
    `μ` on `Fin m` (pulled back from `Ω`) such that (17) holds. -/
noncomputable def gibbsMass {m N s : Nat} (G : SimpleGraph (Fin N))
    (ι : Equiv (Fin m) (Fin N → Fin s)) (μ : Fin m → F) (i j : Fin m) : F :=
  letI := Classical.propDecidable
  sumFin (fun l : Fin m => if inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun l) then μ l else fzero)

def IsGibbsRealization {m : Nat} (V : QSO F m)
    (s N : Nat) (_hs : 0 < s) (_hN : 0 < N)
    (G : SimpleGraph (Fin N)) (ι : Equiv (Fin m) (Fin N → Fin s)) (μ : Fin m → F) : Prop :=
  (∀ i : Fin m, fzero <ᶠ μ i) ∧
  sumFin μ = fone ∧
  ∀ i j k : Fin m,
    (inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun k) →
      V.P i j k = μ k /ᶠ gibbsMass G ι μ i j) ∧
    (¬ inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun k) →
      V.P i j k = fzero)

def GibbsGraphRealizable {m : Nat} (V : QSO F m) : Prop :=
  ∃ (s N : Nat) (hs : 0 < s) (hN : 0 < N) (G : SimpleGraph (Fin N))
    (ι : Equiv (Fin m) (Fin N → Fin s)) (μ : Fin m → F),
    IsGibbsRealization V s N hs hN G ι μ

/-- Condition (1): Product-interval (Hamming hull) support with common-base powers. -/
def HasHammingPowerSupport {m : Nat} (V : QSO F m) : Prop :=
  ∃ (s q : Nat) (_ : 0 < s) (_ : 0 < q) (n : Fin q → Nat) (_ : ∀ r, 0 < n r)
    (φ : Equiv (Fin m) (∀ r : Fin q, Fin (s ^ n r))),
    ∀ i j k : Fin m,
      fzero <ᶠ V.P i j k ↔ ∀ r : Fin q, φ.toFun k r = φ.toFun i r ∨ φ.toFun k r = φ.toFun j r

/-- Condition (2): Pairwise ratio-independence (uniform proportionality on supports). -/
def HasRatioIndependence {m : Nat} (V : QSO F m) : Prop :=
  ∀ i j k l : Fin m,
    fzero <ᶠ V.P i j k → fzero <ᶠ V.P i j l →
    V.P i j k *ᶠ V.P k l l = V.P i j l *ᶠ V.P k l k

/-- Condition (3): 3-cycle consistency (Kolmogorov / Bradley-Terry transitivity). -/
def HasCycleConsistency {m : Nat} (V : QSO F m) : Prop :=
  ∀ i j k : Fin m,
    V.P i j i *ᶠ V.P j k j *ᶠ V.P k i k = V.P i j j *ᶠ V.P j k k *ᶠ V.P k i i

theorem gibbsMass_pos {m N s : Nat} (G : SimpleGraph (Fin N))
    (ι : Equiv (Fin m) (Fin N → Fin s)) {μ : Fin m → F}
    (hμ : ∀ i : Fin m, fzero <ᶠ μ i) (i j : Fin m) :
    fzero <ᶠ gibbsMass G ι μ i j := by
  classical
  unfold gibbsMass
  refine sumFin_pos_of_exists (fun l => ?_) ⟨i, ?_⟩
  · split
    · exact fle_of_flt (hμ l)
    · exact OrderedField.le_refl _
  · have hi : inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun i) := inOmegaG_left G _ _
    split
    · exact hμ i
    · next h => exact False.elim (h hi)

/-- Forward direction: any Gibbs-graph realizable QSO satisfies Conditions (1), (2), and (3). -/
theorem gibbs_realizable_implies_conditions {m : Nat} (V : QSO F m)
    (h : GibbsGraphRealizable V) :
    HasHammingPowerSupport V ∧ HasRatioIndependence V ∧ HasCycleConsistency V := by
  rcases h with ⟨s, N, hs, hN, G, ι, μ, hμ_pos, _, hP⟩
  have hpos_iff : ∀ i j k : Fin m,
      fzero <ᶠ V.P i j k ↔ inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun k) := by
    intro i j k
    constructor
    · intro hlt
      exact Classical.byContradiction fun hnot => by
        rw [(hP i j k).2 hnot] at hlt
        exact flt_irrefl fzero hlt
    · intro hin
      rw [(hP i j k).1 hin]
      exact fdiv_pos (hμ_pos k) (gibbsMass_pos G ι hμ_pos i j)
  refine ⟨?_, ?_, ?_⟩
  · -- Condition (1): HasHammingPowerSupport
    let P := graphPartitionOf hN G
    let φ : Equiv (Fin m) (∀ r : Fin P.q, Fin (s ^ P.n r)) :=
      Equiv.trans ι (configPartitionEquiv hs P)
    refine ⟨s, P.q, hs, P.hq, P.n, P.hn, φ, fun i j k => ?_⟩
    rw [hpos_iff i j k, inOmegaG_iff_partition hs P]
    rfl
  · -- Condition (2): HasRatioIndependence
    intro i j k l hk hl
    have hink : inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun k) := (hpos_iff i j k).mp hk
    have hinl : inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun l) := (hpos_iff i j l).mp hl
    have hkk : inOmegaG G (ι.toFun k) (ι.toFun l) (ι.toFun k) := inOmegaG_left G _ _
    have hll : inOmegaG G (ι.toFun k) (ι.toFun l) (ι.toFun l) := inOmegaG_right G _ _
    rw [(hP i j k).1 hink, (hP i j l).1 hinl, (hP k l l).1 hll, (hP k l k).1 hkk]
    have hcomm : ∀ a b c d : F, (a *ᶠ b) *ᶠ (c *ᶠ d) = (c *ᶠ b) *ᶠ (a *ᶠ d) := by
      intro a b c d
      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc b c d,
          OrderedField.mul_comm b c, OrderedField.mul_assoc c b d,
          ← OrderedField.mul_assoc, OrderedField.mul_comm a c,
          OrderedField.mul_assoc, OrderedField.mul_assoc,
          ← OrderedField.mul_assoc a b d, OrderedField.mul_comm a b,
          OrderedField.mul_assoc b a d, ← OrderedField.mul_assoc]
    exact hcomm (μ k) (OrderedField.inv (gibbsMass G ι μ i j))
                (μ l) (OrderedField.inv (gibbsMass G ι μ k l))
  · -- Condition (3): HasCycleConsistency
    intro i j k
    rw [(hP i j i).1 (inOmegaG_left G _ _), (hP j k j).1 (inOmegaG_left G _ _),
        (hP k i k).1 (inOmegaG_left G _ _), (hP i j j).1 (inOmegaG_right G _ _),
        (hP j k k).1 (inOmegaG_right G _ _), (hP k i i).1 (inOmegaG_right G _ _)]
    have h6 : ∀ a b c x y z : F,
        (a *ᶠ x) *ᶠ (b *ᶠ y) *ᶠ (c *ᶠ z) = (b *ᶠ x) *ᶠ (c *ᶠ y) *ᶠ (a *ᶠ z) := by
      intro a b c x y z
      have hreorder : ∀ u v w p q r : F,
          (u *ᶠ p) *ᶠ (v *ᶠ q) *ᶠ (w *ᶠ r) = (u *ᶠ v *ᶠ w) *ᶠ (p *ᶠ q *ᶠ r) := by
        intro u v w p q r
        have h4 : ∀ a₁ b₁ c₁ d₁ : F, (a₁ *ᶠ b₁) *ᶠ (c₁ *ᶠ d₁) = (a₁ *ᶠ c₁) *ᶠ (b₁ *ᶠ d₁) := by
          intro a₁ b₁ c₁ d₁
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc b₁ c₁ d₁,
              OrderedField.mul_comm b₁ c₁, OrderedField.mul_assoc c₁ b₁ d₁,
              ← OrderedField.mul_assoc]
        rw [h4 u p v q, h4 (u *ᶠ v) (p *ᶠ q) w r]
      rw [hreorder a b c x y z, hreorder b c a x y z]
      congr 1
      rw [OrderedField.mul_comm (b *ᶠ c) a, ← OrderedField.mul_assoc]
    exact h6 (μ i) (μ j) (μ k)
      (OrderedField.inv (gibbsMass G ι μ i j))
      (OrderedField.inv (gibbsMass G ι μ j k))
      (OrderedField.inv (gibbsMass G ι μ k i))

/-- Converse direction: Conditions (1), (2), and (3) imply Gibbs-graph realizability. -/
theorem conditions_imply_gibbs_realizable {m : Nat} (hm : 0 < m) (V : QSO F m)
    (h1 : HasHammingPowerSupport V) (h2 : HasRatioIndependence V) (h3 : HasCycleConsistency V) :
    GibbsGraphRealizable V := by
  classical
  rcases h1 with ⟨s, q, hs, hq, n, hn, φ, hsupp⟩
  -- Step A: Every parent is in its own support, so P_{ij,i} > 0 and P_{ij,j} > 0.
  have hdiag_l : ∀ i j : Fin m, fzero <ᶠ V.P i j i := fun i j =>
    (hsupp i j i).mpr (fun _ => Or.inl rfl)
  have hdiag_r : ∀ i j : Fin m, fzero <ᶠ V.P i j j := fun i j =>
    (hsupp i j j).mpr (fun _ => Or.inr rfl)
  -- Step B: Define unnormalized weights w(i) = P_{i e₀, i} / P_{i e₀, e₀} and normalize to μ.
  let e₀ : Fin m := ⟨0, hm⟩
  let w : Fin m → F := fun i => V.P i e₀ i /ᶠ V.P i e₀ e₀
  have hw_pos : ∀ i : Fin m, fzero <ᶠ w i := fun i =>
    fdiv_pos (hdiag_l i e₀) (hdiag_r i e₀)
  let Z : F := sumFin w
  have hZ_pos : fzero <ᶠ Z := sumFin_pos hm hw_pos
  have hZ_ne : Z ≠ fzero := fne_of_fgt hZ_pos
  let μ : Fin m → F := fun i => w i /ᶠ Z
  have hμ_pos : ∀ i : Fin m, fzero <ᶠ μ i := fun i => fdiv_pos (hw_pos i) hZ_pos
  have hμ_sum : sumFin μ = fone := by
    change sumFin (fun i => w i *ᶠ OrderedField.inv Z) = fone
    rw [sumFin_mul_right]
    exact OrderedField.mul_inv_cancel Z hZ_ne
  -- Step C: w(k) * P_{kl, l} = w(l) * P_{kl, k} for all k, l.
  have hw_ratio : ∀ k l : Fin m, w k *ᶠ V.P k l l = w l *ᶠ V.P k l k := by
    intro k l
    have hcyc := h3 k l e₀
    rw [V.symm e₀ k e₀, V.symm e₀ k k] at hcyc
    have hke : V.P k e₀ e₀ ≠ fzero := fne_of_fgt (hdiag_r k e₀)
    have hle : V.P l e₀ e₀ ≠ fzero := fne_of_fgt (hdiag_r l e₀)
    have hprod_ne : V.P k e₀ e₀ *ᶠ V.P l e₀ e₀ ≠ fzero :=
      fne_of_fgt (OrderedField.mul_pos _ _ (hdiag_r k e₀) (hdiag_r l e₀))
    apply fmul_right_cancel hprod_ne
    have hL : (w k *ᶠ V.P k l l) *ᶠ (V.P k e₀ e₀ *ᶠ V.P l e₀ e₀) =
        V.P k l l *ᶠ V.P l e₀ e₀ *ᶠ V.P k e₀ k := by
      dsimp only [w]
      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (V.P k l l) (V.P k e₀ e₀),
          OrderedField.mul_comm (V.P k l l) (V.P k e₀ e₀),
          OrderedField.mul_assoc (V.P k e₀ e₀), ← OrderedField.mul_assoc,
          fdiv_mul_cancel hke, OrderedField.mul_comm (V.P k e₀ k),
          OrderedField.mul_assoc (V.P k l l), OrderedField.mul_comm (V.P l e₀ e₀) (V.P k e₀ k),
          ← OrderedField.mul_assoc]
    have hR : (w l *ᶠ V.P k l k) *ᶠ (V.P k e₀ e₀ *ᶠ V.P l e₀ e₀) =
        V.P k l k *ᶠ V.P l e₀ l *ᶠ V.P k e₀ e₀ := by
      dsimp only [w]
      rw [OrderedField.mul_comm (V.P k e₀ e₀) (V.P l e₀ e₀),
          OrderedField.mul_assoc, ← OrderedField.mul_assoc (V.P k l k) (V.P l e₀ e₀),
          OrderedField.mul_comm (V.P k l k) (V.P l e₀ e₀),
          OrderedField.mul_assoc (V.P l e₀ e₀), ← OrderedField.mul_assoc,
          fdiv_mul_cancel hle, OrderedField.mul_comm (V.P l e₀ l),
          OrderedField.mul_assoc (V.P k l k), OrderedField.mul_comm (V.P k e₀ e₀) (V.P l e₀ l),
          ← OrderedField.mul_assoc]
    rw [hL, hR]
    exact hcyc.symm
  -- Step D: For all i, j and k, l in support(i, j), P_{ij,k} * μ(l) = P_{ij,l} * μ(k).
  have hprop : ∀ i j k l : Fin m,
      fzero <ᶠ V.P i j k → fzero <ᶠ V.P i j l →
      V.P i j k *ᶠ μ l = V.P i j l *ᶠ μ k := by
    intro i j k l hk hl
    have hri := h2 i j k l hk hl
    have hkl_ne : V.P k l l ≠ fzero := fne_of_fgt (hdiag_r k l)
    have hmu_eq : V.P i j k *ᶠ w l = V.P i j l *ᶠ w k := by
      apply fmul_right_cancel hkl_ne
      calc (V.P i j k *ᶠ w l) *ᶠ V.P k l l
          = (V.P i j k *ᶠ V.P k l l) *ᶠ w l := by
            rw [OrderedField.mul_assoc, OrderedField.mul_comm (w l) (V.P k l l), ← OrderedField.mul_assoc]
        _ = (V.P i j l *ᶠ V.P k l k) *ᶠ w l := by rw [hri]
        _ = V.P i j l *ᶠ (w l *ᶠ V.P k l k) := by
            rw [OrderedField.mul_assoc, OrderedField.mul_comm (V.P k l k) (w l)]
        _ = V.P i j l *ᶠ (w k *ᶠ V.P k l l) := by rw [← hw_ratio k l]
        _ = (V.P i j l *ᶠ w k) *ᶠ V.P k l l := by rw [← OrderedField.mul_assoc]
    change V.P i j k *ᶠ (w l *ᶠ OrderedField.inv Z) = V.P i j l *ᶠ (w k *ᶠ OrderedField.inv Z)
    calc V.P i j k *ᶠ (w l *ᶠ OrderedField.inv Z)
        = (V.P i j k *ᶠ w l) *ᶠ OrderedField.inv Z := (OrderedField.mul_assoc _ _ _).symm
      _ = (V.P i j l *ᶠ w k) *ᶠ OrderedField.inv Z := by rw [hmu_eq]
      _ = V.P i j l *ᶠ (w k *ᶠ OrderedField.inv Z) := OrderedField.mul_assoc _ _ _
  -- Step E: Build the canonical graph G = K_{n_1} ⊔ ... ⊔ K_{n_q}.
  let N := sumNat n
  have hN : 0 < N := sumNat_pos hq n hn
  let G : SimpleGraph (Fin N) := disjointCliquesGraph n
  let Ppart : GraphPartition G := disjointCliquesPartition hq n hn
  let ι : Equiv (Fin m) (Fin N → Fin s) :=
    Equiv.trans φ (configPartitionEquiv hs Ppart).symm
  have hin_iff : ∀ i j k : Fin m,
      inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun k) ↔ fzero <ᶠ V.P i j k := by
    intro i j k
    rw [inOmegaG_iff_partition hs Ppart, hsupp i j k]
    have hcancel : ∀ x : Fin m, (configPartitionEquiv hs Ppart).toFun (ι.toFun x) = φ.toFun x :=
      fun x => (configPartitionEquiv hs Ppart).right_inv (φ.toFun x)
    simp only [hcancel]
    rfl
  -- Step F: Verify equation (17) for all i, j, k.
  refine ⟨s, N, hs, hN, G, ι, μ, hμ_pos, hμ_sum, fun i j k => ⟨?_, ?_⟩⟩
  · intro hink
    have hpk : fzero <ᶠ V.P i j k := (hin_iff i j k).mp hink
    have hmass_ne : gibbsMass G ι μ i j ≠ fzero := fne_of_fgt (gibbsMass_pos G ι hμ_pos i j)
    symm
    rw [fdiv_eq_iff hmass_ne]
    -- Show μ k = V.P i j k * gibbsMass G ι μ i j
    symm
    unfold gibbsMass
    rw [← sumFin_mul_left]
    have hterm : ∀ l : Fin m,
        V.P i j k *ᶠ (if inOmegaG G (ι.toFun i) (ι.toFun j) (ι.toFun l) then μ l else fzero) =
        V.P i j l *ᶠ μ k := by
      intro l
      split
      · next hinl =>
        exact hprop i j k l hpk ((hin_iff i j l).mp hinl)
      · next hnotl =>
        have hpl0 : V.P i j l = fzero :=
          feq_zero_of_nonneg_of_not_pos (V.nonneg i j l) (fun hpos => hnotl ((hin_iff i j l).mpr hpos))
        rw [hpl0, fmul_zero, fzero_mul]
    rw [sumFin_congr hterm, sumFin_mul_right, V.stoch i j, OrderedField.one_mul]
  · intro hnotk
    exact feq_zero_of_nonneg_of_not_pos (V.nonneg i j k)
      (fun hpos => hnotk ((hin_iff i j k).mpr hpos))

/-- **Theorem 1 (Complete Resolution of Problem 15, arXiv:0902.4207 Section 12)**:
    A finite-state QSO `V` on `S^{m-1}` (`m > 0`) can be obtained by the Gibbs-graph
    construction (17)-(18) if and only if it satisfies:
    (1) `HasHammingPowerSupport V`,
    (2) `HasRatioIndependence V`, and
    (3) `HasCycleConsistency V`. -/
theorem problem15_characterization {m : Nat} (hm : 0 < m) (V : QSO F m) :
    GibbsGraphRealizable V ↔
      HasHammingPowerSupport V ∧ HasRatioIndependence V ∧ HasCycleConsistency V :=
  ⟨gibbs_realizable_implies_conditions V,
   fun ⟨h1, h2, h3⟩ => conditions_imply_gibbs_realizable hm V h1 h2 h3⟩

/-- **Theorem 2 (Explicit Reconstruction and Uniqueness of the Gibbs Measure `μ`)**:
    For any realization of `V` by construction (17)-(18) and any basepoint `e₀ : Fin m`,
    the strictly positive probability measure `μ` is uniquely determined by the closed form
    `μ(i) = (P_{i e₀, i} / P_{i e₀, e₀}) / ∑_j (P_{j e₀, j} / P_{j e₀, e₀})`. -/
theorem gibbs_measure_formula {m s N : Nat} {hs : 0 < s} {hN : 0 < N}
    {G : SimpleGraph (Fin N)} {ι : Equiv (Fin m) (Fin N → Fin s)}
    {V : QSO F m} {μ : Fin m → F}
    (hreal : IsGibbsRealization V s N hs hN G ι μ) (e₀ i : Fin m) :
    μ i = (V.P i e₀ i /ᶠ V.P i e₀ e₀) /ᶠ sumFin (fun j : Fin m => V.P j e₀ j /ᶠ V.P j e₀ e₀) := by
  rcases hreal with ⟨hμ_pos, hμ_sum, hP⟩
  have hratio : ∀ j : Fin m, V.P j e₀ j /ᶠ V.P j e₀ e₀ = μ j /ᶠ μ e₀ := by
    intro j
    have hj_in : inOmegaG G (ι.toFun j) (ι.toFun e₀) (ι.toFun j) := inOmegaG_left G _ _
    have he_in : inOmegaG G (ι.toFun j) (ι.toFun e₀) (ι.toFun e₀) := inOmegaG_right G _ _
    rw [(hP j e₀ j).1 hj_in, (hP j e₀ e₀).1 he_in]
    have hM_ne : gibbsMass G ι μ j e₀ ≠ fzero := fne_of_fgt (gibbsMass_pos G ι hμ_pos j e₀)
    have hμe_ne : μ e₀ ≠ fzero := fne_of_fgt (hμ_pos e₀)
    have hden_ne : μ e₀ /ᶠ gibbsMass G ι μ j e₀ ≠ fzero :=
      fne_of_fgt (fdiv_pos (hμ_pos e₀) (gibbsMass_pos G ι hμ_pos j e₀))
    rw [fdiv_eq_iff hden_ne]
    rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (OrderedField.inv (μ e₀)) (μ e₀),
        finv_mul_cancel hμe_ne, OrderedField.one_mul]
  have hsum : sumFin (fun j : Fin m => V.P j e₀ j /ᶠ V.P j e₀ e₀) = OrderedField.inv (μ e₀) := by
    rw [sumFin_congr hratio]
    change sumFin (fun j => μ j *ᶠ OrderedField.inv (μ e₀)) = OrderedField.inv (μ e₀)
    rw [sumFin_mul_right, hμ_sum, OrderedField.one_mul]
  rw [hratio i, hsum]
  have hμe_ne : μ e₀ ≠ fzero := fne_of_fgt (hμ_pos e₀)
  have hinv_ne : OrderedField.inv (μ e₀) ≠ fzero := fne_of_fgt (finv_pos (hμ_pos e₀))
  symm
  rw [fdiv_eq_iff hinv_ne]

theorem gibbs_measure_unique {m : Nat} (hm : 0 < m) {V : QSO F m}
    {s₁ N₁ s₂ N₂ : Nat} {hs₁ : 0 < s₁} {hN₁ : 0 < N₁} {hs₂ : 0 < s₂} {hN₂ : 0 < N₂}
    {G₁ : SimpleGraph (Fin N₁)} {ι₁ : Equiv (Fin m) (Fin N₁ → Fin s₁)} {μ₁ : Fin m → F}
    {G₂ : SimpleGraph (Fin N₂)} {ι₂ : Equiv (Fin m) (Fin N₂ → Fin s₂)} {μ₂ : Fin m → F}
    (h1 : IsGibbsRealization V s₁ N₁ hs₁ hN₁ G₁ ι₁ μ₁)
    (h2 : IsGibbsRealization V s₂ N₂ hs₂ hN₂ G₂ ι₂ μ₂) :
    ∀ i : Fin m, μ₁ i = μ₂ i := fun i => by
  rw [gibbs_measure_formula h1 ⟨0, hm⟩ i, gibbs_measure_formula h2 ⟨0, hm⟩ i]

/-! ## Section 6: Volterra Specialization (Sharp Refinement of Theorem 10) and Zakharevich Non-Realizability -/

/-- A QSO is Volterra iff `P_{ij, k} = 0` whenever `k ∉ {i, j}` (Section 3, eq. (6)). -/
def IsVolterra {m : Nat} (V : QSO F m) : Prop :=
  ∀ i j k : Fin m, k ≠ i → k ≠ j → V.P i j k = fzero

/-- The skew-symmetric interaction matrix `a_{ij}` of a Volterra QSO (eq. (8)):
    `a_{ii} = 0` and `a_{ij} = 2 P_{ij,i} - 1` for `i ≠ j`. -/
def volterraMatrix {m : Nat} (V : QSO F m) (i j : Fin m) : F :=
  if i = j then fzero else (fone +ᶠ fone) *ᶠ V.P i j i -ᶠ fone

theorem fin_castSucc_ne_last {n : Nat} (k : Fin n) : k.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

theorem sumFin_eq_single {n : Nat} {g : Fin n → F} (a : Fin n)
    (h0 : ∀ k : Fin n, k ≠ a → g k = fzero) : sumFin g = g a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.lastCases (motive := fun x => (∀ k, k ≠ x → g k = fzero) → sumFin g = g x)
      (fun h0' => by
        simp only [sumFin]
        have hpre : sumFin (fun k : Fin n => g k.castSucc) = fzero := by
          rw [sumFin_congr (fun k => h0' k.castSucc (fin_castSucc_ne_last k)), sumFin_zero]
        rw [hpre, OrderedField.zero_add])
      (fun a' h0' => by
        simp only [sumFin]
        have hlast : g (Fin.last n) = fzero := h0' (Fin.last n) (fin_castSucc_ne_last a').symm
        rw [hlast, fadd_zero]
        exact ih a' (fun k hk => h0' k.castSucc (fun heq => hk (Fin.castSucc_inj.mp heq))))
      a h0

theorem sumFin_eq_two_of_support {m : Nat} {f : Fin m → F} {i j : Fin m} (hij : i ≠ j)
    (hzero : ∀ k : Fin m, k ≠ i → k ≠ j → f k = fzero) :
    sumFin f = f i +ᶠ f j := by
  let fi : Fin m → F := fun k => if k = i then f i else fzero
  let fj : Fin m → F := fun k => if k = j then f j else fzero
  have hsplit : ∀ k : Fin m, f k = fi k +ᶠ fj k := by
    intro k
    by_cases hki : k = i
    · subst hki
      dsimp only [fi, fj]
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
          ite_eq_right_iff.mpr (fun h => False.elim (hij h)), fadd_zero]
    · by_cases hkj : k = j
      · subst hkj
        dsimp only [fi, fj]
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hki h)),
            ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), OrderedField.zero_add]
      · dsimp only [fi, fj]
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hki h)),
            ite_eq_right_iff.mpr (fun h => False.elim (hkj h)), fadd_zero]
        exact hzero k hki hkj
  rw [sumFin_congr hsplit, sumFin_add]
  have hsi : sumFin fi = f i := by
    have := sumFin_eq_single (g := fi) i (fun k hk => by
      dsimp only [fi]; exact ite_eq_right_iff.mpr (fun h => False.elim (hk h)))
    dsimp only [fi] at this
    rwa [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))] at this
  have hsj : sumFin fj = f j := by
    have := sumFin_eq_single (g := fj) j (fun k hk => by
      dsimp only [fj]; exact ite_eq_right_iff.mpr (fun h => False.elim (hk h)))
    dsimp only [fj] at this
    rwa [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))] at this
  rw [hsi, hsj]

theorem volterra_pair_sum {m : Nat} {V : QSO F m} (hV : IsVolterra V) {i j : Fin m} (hij : i ≠ j) :
    V.P i j i +ᶠ V.P i j j = fone := by
  rw [← sumFin_eq_two_of_support hij (hV i j), V.stoch i j]

theorem volterra_diag_one {m : Nat} {V : QSO F m} (hV : IsVolterra V) (i : Fin m) :
    V.P i i i = fone := by
  rw [← sumFin_eq_single (g := V.P i i) i (fun k hk => hV i i k hk hk), V.stoch i i]

theorem volterra_two_P_eq {m : Nat} {V : QSO F m} (hV : IsVolterra V) {i j : Fin m} (hij : i ≠ j) :
    (fone +ᶠ fone) *ᶠ V.P i j i = fone +ᶠ volterraMatrix V i j ∧
    (fone +ᶠ fone) *ᶠ V.P i j j = fone -ᶠ volterraMatrix V i j := by
  have hsum := volterra_pair_sum hV hij
  have hdef : volterraMatrix V i j = (fone +ᶠ fone) *ᶠ V.P i j i -ᶠ fone := by
    unfold volterraMatrix
    exact ite_eq_right_iff.mpr (fun h => False.elim (hij h))
  constructor
  · rw [hdef]
    dsimp only
    rw [OrderedField.add_comm fone ((fone +ᶠ fone) *ᶠ V.P i j i +ᶠ -ᶠfone),
        OrderedField.add_assoc, OrderedField.add_left_neg, fadd_zero]
  · rw [hdef]
    dsimp only
    rw [fneg_add, fneg_neg]
    have h2 : (fone +ᶠ fone) *ᶠ (V.P i j i +ᶠ V.P i j j) = fone +ᶠ fone := by
      rw [hsum, fmul_one]
    rw [OrderedField.left_distrib] at h2
    apply fadd_left_cancel (c := (fone +ᶠ fone) *ᶠ V.P i j i)
    rw [h2]
    rw [OrderedField.add_comm fone (-ᶠ((fone +ᶠ fone) *ᶠ V.P i j i) +ᶠ fone),
        OrderedField.add_assoc, ← OrderedField.add_assoc ((fone +ᶠ fone) *ᶠ V.P i j i),
        fadd_right_neg, OrderedField.zero_add, OrderedField.add_comm]

theorem volterraMatrix_skew {m : Nat} {V : QSO F m} (hV : IsVolterra V) (i j : Fin m) :
    volterraMatrix V j i = -ᶠ(volterraMatrix V i j) := by
  by_cases hij : i = j
  · subst hij
    have h0 : volterraMatrix V i i = fzero := by
      unfold volterraMatrix
      exact ite_eq_left_iff.mpr (fun h => False.elim (h rfl))
    rw [h0, fneg_zero]
  · have hji : j ≠ i := fun h => hij h.symm
    have h1 := (volterra_two_P_eq hV hij).2
    have h2 := (volterra_two_P_eq hV hji).1
    rw [V.symm j i j] at h2
    rw [h1] at h2
    exact fadd_left_cancel (c := fone) h2.symm

/-- Algebraic identity linking the Bradley-Terry 3-cycle condition to the polynomial
    `a + b + c + a*b*c = 0`. -/
theorem expand_one_plus_three (a b c : F) :
    (fone +ᶠ a) *ᶠ (fone +ᶠ b) *ᶠ (fone +ᶠ c) =
    (fone +ᶠ a *ᶠ b +ᶠ b *ᶠ c +ᶠ c *ᶠ a) +ᶠ (a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c) := by
  have h2 : (fone +ᶠ a) *ᶠ (fone +ᶠ b) = fone +ᶠ b +ᶠ (a +ᶠ a *ᶠ b) := by
    rw [fright_distrib, OrderedField.one_mul, OrderedField.left_distrib, fmul_one]
  rw [h2, OrderedField.left_distrib, fmul_one]
  rw [fright_distrib (fone +ᶠ b) (a +ᶠ a *ᶠ b) c,
      fright_distrib fone b c, OrderedField.one_mul,
      fright_distrib a (a *ᶠ b) c]
  rw [OrderedField.mul_comm a c]
  simp only [OrderedField.add_assoc]
  have swap2 : ∀ x y z : F, x +ᶠ (y +ᶠ z) = y +ᶠ (x +ᶠ z) := by
    intro x y z
    rw [← OrderedField.add_assoc, OrderedField.add_comm x y, OrderedField.add_assoc]
  congr 1
  -- LHS: b + (a + (a*b + (c + (b*c + (c*a + a*b*c)))))
  -- RHS: a*b + (b*c + (c*a + (a + (b + (c + a*b*c)))))
  rw [swap2 b a, swap2 b (a *ᶠ b), swap2 a (a *ᶠ b)]
  congr 1
  -- LHS: a + (b + (c + (b*c + (c*a + a*b*c))))
  -- RHS: b*c + (c*a + (a + (b + (c + a*b*c))))
  rw [swap2 c (b *ᶠ c), swap2 b (b *ᶠ c), swap2 a (b *ᶠ c)]
  congr 1
  -- LHS: a + (b + (c + (c*a + a*b*c)))
  -- RHS: c*a + (a + (b + (c + a*b*c)))
  rw [swap2 c (c *ᶠ a), swap2 b (c *ᶠ a), swap2 a (c *ᶠ a)]

theorem bradley_terry_cubic_iff (a b c : F) :
    (fone +ᶠ a) *ᶠ (fone +ᶠ b) *ᶠ (fone +ᶠ c) = (fone -ᶠ a) *ᶠ (fone -ᶠ b) *ᶠ (fone -ᶠ c) ↔
    a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c = fzero := by
  have hexp_pos := expand_one_plus_three a b c
  have hexp_neg : (fone -ᶠ a) *ᶠ (fone -ᶠ b) *ᶠ (fone -ᶠ c) =
      (fone +ᶠ a *ᶠ b +ᶠ b *ᶠ c +ᶠ c *ᶠ a) -ᶠ (a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c) := by
    have hnn : ∀ x y : F, (-ᶠx) *ᶠ (-ᶠy) = x *ᶠ y := by
      intro x y; rw [fneg_mul, fmul_neg, fneg_neg]
    have hnnn : (-ᶠa) *ᶠ (-ᶠb) *ᶠ (-ᶠc) = -ᶠ(a *ᶠ b *ᶠ c) := by
      rw [hnn, fmul_neg]
    have hneg_all : (-ᶠa) +ᶠ (-ᶠb) +ᶠ (-ᶠc) +ᶠ (-ᶠ(a *ᶠ b *ᶠ c)) = -ᶠ(a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c) := by
      rw [fneg_add, fneg_add, fneg_add]
    have h := expand_one_plus_three (-ᶠa) (-ᶠb) (-ᶠc)
    rw [hnnn, hnn, hnn, hnn, hneg_all] at h
    exact h
  rw [hexp_pos, hexp_neg]
  let S := fone +ᶠ a *ᶠ b +ᶠ b *ᶠ c +ᶠ c *ᶠ a
  let D := a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c
  change S +ᶠ D = S +ᶠ (-ᶠD) ↔ D = fzero
  constructor
  · intro h
    have h1 : D = -ᶠD := fadd_left_cancel h
    have h2 : (fone +ᶠ fone) *ᶠ D = fzero := by
      rw [fright_distrib, OrderedField.one_mul]
      conv => lhs; rhs; rw [h1]
      exact fadd_right_neg D
    exact fmul_left_cancel ftwo_ne_zero (by rw [h2, fmul_zero])
  · intro h
    rw [h, fneg_zero]

theorem volterraMatrix_diag {m : Nat} (V : QSO F m) (i : Fin m) :
    volterraMatrix V i i = fzero := by
  unfold volterraMatrix
  exact ite_eq_left_iff.mpr (fun h => False.elim (h rfl))

/-- **Theorem 3 (Complete Characterization of Gibbs-Constructible Volterra QSOs,
    Sharp Refinement of Theorem 10 in arXiv:0902.4207)**:
    A Volterra QSO `V` on `S^{m-1}` (`m > 0`) with skew-symmetric matrix `a_{ij}` is
    obtainable by the Gibbs-graph construction (17)-(18) if and only if
    (1) `-1 < a_{ij} < 1` for all `i, j`, and
    (2) `a_{ij} + a_{jk} + a_{ki} + a_{ij} * a_{jk} * a_{ki} = 0` for all `i, j, k`. -/
theorem volterra_gibbs_characterization {m : Nat} (hm : 0 < m) (V : QSO F m) (hV : IsVolterra V) :
    GibbsGraphRealizable V ↔
      (∀ i j : Fin m, -ᶠfone <ᶠ volterraMatrix V i j ∧ volterraMatrix V i j <ᶠ fone) ∧
      (∀ i j k : Fin m,
        volterraMatrix V i j +ᶠ volterraMatrix V j k +ᶠ volterraMatrix V k i +ᶠ
        volterraMatrix V i j *ᶠ volterraMatrix V j k *ᶠ volterraMatrix V k i = fzero) := by
  rw [problem15_characterization hm V]
  have h8_ne : ((fone +ᶠ fone) *ᶠ (fone +ᶠ fone) *ᶠ (fone +ᶠ fone) : F) ≠ fzero :=
    fne_of_fgt (OrderedField.mul_pos _ _ (OrderedField.mul_pos _ _ fzero_lt_two fzero_lt_two) fzero_lt_two)
  have hfac3 : ∀ t x y z : F,
      (t *ᶠ x) *ᶠ (t *ᶠ y) *ᶠ (t *ᶠ z) = (t *ᶠ t *ᶠ t) *ᶠ (x *ᶠ y *ᶠ z) := by
    intro t x y z
    have h4 : ∀ a₁ b₁ c₁ d₁ : F, (a₁ *ᶠ b₁) *ᶠ (c₁ *ᶠ d₁) = (a₁ *ᶠ c₁) *ᶠ (b₁ *ᶠ d₁) := by
      intro a₁ b₁ c₁ d₁
      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc b₁ c₁ d₁,
          OrderedField.mul_comm b₁ c₁, OrderedField.mul_assoc c₁ b₁ d₁,
          ← OrderedField.mul_assoc]
    rw [h4 t x t y, h4 (t *ᶠ t) (x *ᶠ y) t z]
  have hcyc_iff :
      HasCycleConsistency V ↔
      (∀ i j k : Fin m,
        volterraMatrix V i j +ᶠ volterraMatrix V j k +ᶠ volterraMatrix V k i +ᶠ
        volterraMatrix V i j *ᶠ volterraMatrix V j k *ᶠ volterraMatrix V k i = fzero) := by
    constructor
    · intro hcyc i j k
      rw [← bradley_terry_cubic_iff]
      by_cases hij : i = j
      · subst hij
        rw [volterraMatrix_diag V i]
        dsimp only
        rw [fadd_zero, fneg_zero, fadd_zero, OrderedField.one_mul, OrderedField.one_mul,
            volterraMatrix_skew hV i k, fneg_neg, OrderedField.mul_comm]
      · by_cases hjk : j = k
        · subst hjk
          rw [volterraMatrix_diag V j]
          dsimp only
          rw [fadd_zero, fneg_zero, fadd_zero, fmul_one, fmul_one,
              volterraMatrix_skew hV i j, fneg_neg, OrderedField.mul_comm]
        · by_cases hki : k = i
          · subst hki
            rw [volterraMatrix_diag V k]
            dsimp only
            rw [fadd_zero, fneg_zero, fadd_zero, fmul_one, fmul_one,
                volterraMatrix_skew hV k j, fneg_neg, OrderedField.mul_comm]
          · rw [← (volterra_two_P_eq hV hij).1, ← (volterra_two_P_eq hV hjk).1,
                ← (volterra_two_P_eq hV hki).1, ← (volterra_two_P_eq hV hij).2,
                ← (volterra_two_P_eq hV hjk).2, ← (volterra_two_P_eq hV hki).2]
            rw [hfac3, hfac3, hcyc i j k]
    · intro hcub i j k
      by_cases hij : i = j
      · subst hij
        rw [volterra_diag_one hV i, OrderedField.one_mul, OrderedField.one_mul,
            V.symm k i k, V.symm k i i, OrderedField.mul_comm]
      · by_cases hjk : j = k
        · subst hjk
          rw [volterra_diag_one hV j, fmul_one, fmul_one,
              V.symm j i j, V.symm j i i, OrderedField.mul_comm]
        · by_cases hki : k = i
          · subst hki
            rw [volterra_diag_one hV k, fmul_one, fmul_one,
                V.symm j k j, V.symm j k k, OrderedField.mul_comm]
          · apply fmul_left_cancel h8_ne
            rw [← hfac3, ← hfac3, (volterra_two_P_eq hV hij).1, (volterra_two_P_eq hV hjk).1,
                (volterra_two_P_eq hV hki).1, (volterra_two_P_eq hV hij).2,
                (volterra_two_P_eq hV hjk).2, (volterra_two_P_eq hV hki).2]
            exact (bradley_terry_cubic_iff _ _ _).mpr (hcub i j k)
  constructor
  · intro ⟨h1, _, h3⟩
    refine ⟨?_, hcyc_iff.mp h3⟩
    rcases h1 with ⟨s, q, _, _, n, _, φ, hsupp⟩
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [volterraMatrix_diag V i]
      exact ⟨flt_zero_of_neg_pos (by rw [fneg_neg]; exact fzero_lt_one), fzero_lt_one⟩
    · have hpi : fzero <ᶠ V.P i j i := (hsupp i j i).mpr (fun _ => Or.inl rfl)
      have hpj : fzero <ᶠ V.P i j j := (hsupp i j j).mpr (fun _ => Or.inr rfl)
      have hpos1 : fzero <ᶠ fone +ᶠ volterraMatrix V i j := by
        rw [← (volterra_two_P_eq hV hij).1]
        exact OrderedField.mul_pos _ _ fzero_lt_two hpi
      have hpos2 : fzero <ᶠ fone -ᶠ volterraMatrix V i j := by
        rw [← (volterra_two_P_eq hV hij).2]
        exact OrderedField.mul_pos _ _ fzero_lt_two hpj
      constructor
      · rw [flt_iff_sub_pos]
        dsimp only
        rw [fneg_neg, OrderedField.add_comm]
        exact hpos1
      · exact flt_iff_sub_pos.mpr hpos2
  · intro ⟨hbnd, hcub⟩
    have hdiag_l : ∀ i j : Fin m, fzero <ᶠ V.P i j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [volterra_diag_one hV i]; exact fzero_lt_one
      · have hpos1 : fzero <ᶠ fone +ᶠ volterraMatrix V i j := by
          have h := flt_iff_sub_pos.mp (hbnd i j).1
          dsimp only at h
          rwa [fneg_neg, OrderedField.add_comm] at h
        rw [← (volterra_two_P_eq hV hij).1] at hpos1
        have := OrderedField.mul_pos _ _ (finv_pos fzero_lt_two) hpos1
        rw [← OrderedField.mul_assoc, finv_mul_cancel ftwo_ne_zero, OrderedField.one_mul] at this
        exact this
    have hdiag_r : ∀ i j : Fin m, fzero <ᶠ V.P i j j := by
      intro i j
      rw [V.symm i j j]
      exact hdiag_l j i
    refine ⟨?_, ?_, hcyc_iff.mpr hcub⟩
    · -- HasHammingPowerSupport with s = m, q = 1, n = (fun _ => 1)
      let φ : Equiv (Fin m) (∀ _ : Fin 1, Fin (m ^ 1)) :=
        { toFun := fun i _ => ⟨i.val, by rw [Nat.pow_one]; exact i.isLt⟩
          invFun := fun f => ⟨(f ⟨0, Nat.one_pos⟩).val, by
            have hlt : (f ⟨0, Nat.one_pos⟩).val < m ^ 1 := (f ⟨0, Nat.one_pos⟩).isLt
            simpa [Nat.pow_one] using hlt⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun f => by
            funext r
            have hr0 : r = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
            subst hr0
            exact Fin.ext rfl }
      refine ⟨m, 1, hm, Nat.one_pos, fun _ => 1, fun _ => Nat.one_pos, φ, fun i j k => ?_⟩
      constructor
      · intro hpos r
        by_cases hki : k = i
        · left; subst hki; rfl
        · by_cases hkj : k = j
          · right; subst hkj; rfl
          · rw [hV i j k hki hkj] at hpos
            exact False.elim (flt_irrefl fzero hpos)
      · intro hall
        cases hall ⟨0, Nat.one_pos⟩ with
        | inl hki =>
          have hval : (φ.toFun k ⟨0, Nat.one_pos⟩).val = (φ.toFun i ⟨0, Nat.one_pos⟩).val := congrArg Fin.val hki
          have heq : k = i := Fin.ext hval
          subst heq; exact hdiag_l k j
        | inr hkj =>
          have hval : (φ.toFun k ⟨0, Nat.one_pos⟩).val = (φ.toFun j ⟨0, Nat.one_pos⟩).val := congrArg Fin.val hkj
          have heq : k = j := Fin.ext hval
          subst heq; exact hdiag_r i k
    · -- HasRatioIndependence holds vacuously for Volterra QSOs since S_P(i,j) ⊆ {i,j}
      intro i j k l hk hl
      have hk_in : k = i ∨ k = j :=
        Classical.byContradiction fun hnot => by
          rw [hV i j k (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))] at hk
          exact flt_irrefl fzero hk
      have hl_in : l = i ∨ l = j :=
        Classical.byContradiction fun hnot => by
          rw [hV i j l (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))] at hl
          exact flt_irrefl fzero hl
      rcases hk_in with rfl | rfl <;> rcases hl_in with rfl | rfl
      · rfl
      · rw [OrderedField.mul_comm]
      · rw [V.symm l k l, V.symm l k k, OrderedField.mul_comm]
      · rfl

/-- **Theorem 6 (Dynamical Obstruction — Zakharevich / Ganikhodzhaev-Zanin Non-Ergodic Family)**:
    For `m = 3`, any Volterra QSO whose three cycle parameters `a₀₁, a₁₂, a₂₀` all have
    the same nonzero sign (Theorem 3 of arXiv:0902.4207) is NEVER Gibbs-graph realizable. -/
theorem zakharevich_non_realizable (V : QSO F 3) (hV : IsVolterra V)
    (hsign : (fzero <ᶠ volterraMatrix V ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
              fzero <ᶠ volterraMatrix V ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
              fzero <ᶠ volterraMatrix V ⟨2, by omega⟩ ⟨0, by omega⟩) ∨
             (volterraMatrix V ⟨0, by omega⟩ ⟨1, by omega⟩ <ᶠ fzero ∧
              volterraMatrix V ⟨1, by omega⟩ ⟨2, by omega⟩ <ᶠ fzero ∧
              volterraMatrix V ⟨2, by omega⟩ ⟨0, by omega⟩ <ᶠ fzero)) :
    ¬ GibbsGraphRealizable V := by
  intro hreal
  have hcub := ((volterra_gibbs_characterization (by omega) V hV).mp hreal).2
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  let a := volterraMatrix V ⟨0, by omega⟩ ⟨1, by omega⟩
  let b := volterraMatrix V ⟨1, by omega⟩ ⟨2, by omega⟩
  let c := volterraMatrix V ⟨2, by omega⟩ ⟨0, by omega⟩
  change a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c = fzero at hcub
  rcases hsign with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have hpos : fzero <ᶠ a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c :=
      fadd_pos (fadd_pos (fadd_pos ha hb) hc) (OrderedField.mul_pos _ _ (OrderedField.mul_pos _ _ ha hb) hc)
    rw [hcub] at hpos
    exact flt_irrefl fzero hpos
  · have hna := fneg_pos_of_lt_zero ha
    have hnb := fneg_pos_of_lt_zero hb
    have hnc := fneg_pos_of_lt_zero hc
    have hpos : fzero <ᶠ (-ᶠa) +ᶠ (-ᶠb) +ᶠ (-ᶠc) +ᶠ (-ᶠa) *ᶠ (-ᶠb) *ᶠ (-ᶠc) :=
      fadd_pos (fadd_pos (fadd_pos hna hnb) hnc)
        (OrderedField.mul_pos _ _ (OrderedField.mul_pos _ _ hna hnb) hnc)
    have hneg_eq : (-ᶠa) +ᶠ (-ᶠb) +ᶠ (-ᶠc) +ᶠ (-ᶠa) *ᶠ (-ᶠb) *ᶠ (-ᶠc) =
        -ᶠ(a +ᶠ b +ᶠ c +ᶠ a *ᶠ b *ᶠ c) := by
      have hprod : (-ᶠa) *ᶠ (-ᶠb) *ᶠ (-ᶠc) = -ᶠ(a *ᶠ b *ᶠ c) := by
        have h1 : (-ᶠa) *ᶠ (-ᶠb) = a *ᶠ b := by rw [fneg_mul, fmul_neg, fneg_neg]
        rw [h1, fmul_neg]
      rw [hprod, fneg_add, fneg_add, fneg_add]
    rw [hneg_eq, hcub, fneg_zero] at hpos
    exact flt_irrefl fzero hpos

end MainTheorems

/-! ## Section 7: Cardinality Obstruction for Non-Volterra Gibbs-Constructible QSOs -/

/-- Product of natural numbers over `Fin q`. -/
def prodNat : {q : Nat} → (Fin q → Nat) → Nat
  | 0, _ => 1
  | q + 1, d => prodNat (fun r : Fin q => d r.castSucc) * d (Fin.last q)

theorem prodNat_pow (s : Nat) : ∀ {q : Nat} (n : Fin q → Nat),
    prodNat (fun r => s ^ n r) = s ^ (sumNat n)
  | 0, _ => rfl
  | q + 1, n => by
    simp only [prodNat, sumNat, Nat.pow_add]
    rw [prodNat_pow s (fun r : Fin q => n r.castSucc)]

/-- Bijection `(∀ r : Fin q, Fin (d r)) ≃ Fin (prodNat d)` when all `d r > 0`. -/
def piFinEquiv : {q : Nat} → (d : Fin q → Nat) → (∀ r, 0 < d r) →
    Equiv (∀ r : Fin q, Fin (d r)) (Fin (prodNat d))
  | 0, _, _ =>
    { toFun := fun _ => ⟨0, Nat.one_pos⟩
      invFun := fun _ r => Fin.elim0 r
      left_inv := fun f => by funext r; exact Fin.elim0 r
      right_inv := fun ⟨v, hv⟩ => by
        have hv1 : v < 1 := hv
        have hv0 : v = 0 := by omega
        subst hv0; rfl }
  | q + 1, d, hd =>
    let d' : Fin q → Nat := fun r => d r.castSucc
    let ih := piFinEquiv d' (fun r => hd r.castSucc)
    let P := prodNat d'
    let D := d (Fin.last q)
    have hD : 0 < D := hd (Fin.last q)
    { toFun := fun f =>
        let r := ih.toFun (fun i : Fin q => f i.castSucc)
        let rem := f (Fin.last q)
        ⟨r.val * D + rem.val, by
          have h1 : (r.val + 1) * D ≤ P * D := Nat.mul_le_mul_right D r.isLt
          have h2 : r.val * D + D = (r.val + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
          have h3 := rem.isLt
          change r.val * D + rem.val < P * D
          omega⟩
      invFun := fun x =>
        let qv : Fin P := ⟨x.val / D, by
          have hx : x.val < D * P := by rw [Nat.mul_comm]; exact x.isLt
          exact Nat.div_lt_of_lt_mul hx⟩
        let rem : Fin D := ⟨x.val % D, Nat.mod_lt _ hD⟩
        Fin.lastCases rem (ih.invFun qv)
      left_inv := fun f => by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · simp only [Fin.lastCases_last]
          apply Fin.ext
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f (Fin.last q)).isLt]
        · intro j
          simp only [Fin.lastCases_castSucc]
          have hdiv : ((ih.toFun (fun i : Fin q => f i.castSucc)).val * D + (f (Fin.last q)).val) / D =
              (ih.toFun (fun i : Fin q => f i.castSucc)).val := by
            rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt (f (Fin.last q)).isLt, Nat.add_zero]
          have hq : (⟨((ih.toFun (fun i : Fin q => f i.castSucc)).val * D + (f (Fin.last q)).val) / D,
              by
                have h1 : ((ih.toFun (fun i : Fin q => f i.castSucc)).val + 1) * D ≤ P * D :=
                  Nat.mul_le_mul_right D (ih.toFun (fun i : Fin q => f i.castSucc)).isLt
                have h2 : (ih.toFun (fun i : Fin q => f i.castSucc)).val * D + D =
                    ((ih.toFun (fun i : Fin q => f i.castSucc)).val + 1) * D := by
                  rw [Nat.add_mul, Nat.one_mul]
                have h3 := (f (Fin.last q)).isLt
                have hx : (ih.toFun (fun i : Fin q => f i.castSucc)).val * D + (f (Fin.last q)).val < D * P := by
                  have hlt_PD : (ih.toFun (fun i : Fin q => f i.castSucc)).val * D + (f (Fin.last q)).val < P * D := by omega
                  rw [Nat.mul_comm D P]
                  exact hlt_PD
                exact Nat.div_lt_of_lt_mul hx⟩ : Fin P) =
              ih.toFun (fun i : Fin q => f i.castSucc) := Fin.ext hdiv
          rw [hq]
          exact congrFun (ih.left_inv (fun i : Fin q => f i.castSucc)) j
      right_inv := fun x => by
        apply Fin.ext
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        have h1 := ih.right_inv ⟨x.val / D, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact x.isLt)⟩
        rw [h1]
        dsimp only
        rw [Nat.mul_comm]
        exact Nat.div_add_mod x.val D }

/-- Finite pigeonhole principle: if `f : Fin m → Fin n` is injective, then `m ≤ n`. -/
theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ i j, f i = f j → i = j) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, hinj => by
    let lastVal := f (Fin.last m)
    -- Swap lastVal with Fin.last n so the restriction to Fin m lands in Fin n
    let g : Fin m → Fin n := fun i =>
      let y := f i.castSucc
      have hne : y ≠ lastVal := fun h => fin_castSucc_ne_last i (hinj _ _ h)
      if hlt : y.val < n then ⟨y.val, hlt⟩
      else
        ⟨lastVal.val, by
          have hy_eq : y.val = n := by omega
          have hlv_ne : lastVal.val ≠ n := fun h => hne (Fin.ext (by omega))
          have hlv_lt := lastVal.isLt
          omega⟩
    have hg_inj : ∀ i j : Fin m, g i = g j → i = j := by
      intro i j hij
      dsimp only [g] at hij
      split at hij <;> split at hij
      · have hval := congrArg Fin.val hij
        dsimp only at hval
        exact Fin.castSucc_inj.mp (hinj _ _ (Fin.ext hval))
      · have hval := congrArg Fin.val hij
        dsimp only at hval
        exact False.elim (fin_castSucc_ne_last i (hinj _ _ (Fin.ext hval)))
      · have hval := (congrArg Fin.val hij).symm
        dsimp only at hval
        exact False.elim (fin_castSucc_ne_last j (hinj _ _ (Fin.ext hval)))
      · next hi hj =>
        have hvi : (f i.castSucc).val = n := by have := (f i.castSucc).isLt; omega
        have hvj : (f j.castSucc).val = n := by have := (f j.castSucc).isLt; omega
        exact Fin.castSucc_inj.mp (hinj _ _ (Fin.ext (by omega)))
    exact Nat.succ_le_succ (fin_inj_le g hg_inj)

theorem fin_equiv_eq {m n : Nat} (e : Equiv (Fin m) (Fin n)) : m = n :=
  Nat.le_antisymm (fin_inj_le e.toFun (fun _ _ h => e.injective h))
                  (fin_inj_le e.invFun (fun _ _ h => e.symm.injective h))

/-- **Theorem 4 (Cardinality Obstruction for Non-Volterra Gibbs-Constructible QSOs)**:
    If `V : QSO F m` (`m > 0`) is Gibbs-graph realizable and NOT Volterra, then `m`
    must be a proper perfect power `m = s^N` with `s ≥ 2` and `N ≥ 2`. -/
theorem nonvolterra_cardinality_obstruction {F : Type} [OrderedField F] {m : Nat}
    (V : QSO F m) (hreal : GibbsGraphRealizable V) (hnv : ¬ IsVolterra V) :
    ∃ s N : Nat, 2 ≤ s ∧ 2 ≤ N ∧ m = s ^ N := by
  rcases hreal with ⟨s, N, hs, hN, G, ι, μ, _, _, hP⟩
  have hm_eq : m = s ^ N := fin_equiv_eq (Equiv.trans ι (finPowEquiv s hs N))
  have hs2 : 2 ≤ s := by
    by_cases hs1 : s = 1
    · subst hs1
      rw [Nat.one_pow] at hm_eq
      subst hm_eq
      exfalso
      apply hnv
      intro i j k hki _
      have : k = i := Fin.ext (by omega)
      exact False.elim (hki this)
    · omega
  have hN2 : 2 ≤ N := by
    by_cases hN1 : N = 1
    · subst hN1
      exfalso
      apply hnv
      intro i j k hki hkj
      apply (hP i j k).2
      intro hin
      have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
      cases hin ⟨0, Nat.one_pos⟩ with
      | inl h1 =>
        have heq : ι.toFun k = ι.toFun i := by
          funext u
          have hu : u = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
          subst hu
          exact h1 ⟨0, Nat.one_pos⟩ (Reachable.refl _)
        exact hki (ι.injective heq)
      | inr h2 =>
        have heq : ι.toFun k = ι.toFun j := by
          funext u
          have hu : u = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
          subst hu
          exact h2 ⟨0, Nat.one_pos⟩ (Reachable.refl _)
        exact hkj (ι.injective heq)
    · omega
  exact ⟨s, N, hs2, hN2, hm_eq⟩

/-- Concrete corollary: on `S^5` (`m = 6`), NO non-Volterra QSO is Gibbs-graph realizable. -/
theorem no_nonvolterra_gibbs_m6 {F : Type} [OrderedField F] (V : QSO F 6)
    (hreal : GibbsGraphRealizable V) : IsVolterra V := by
  exact Classical.byContradiction fun hnv => by
    rcases nonvolterra_cardinality_obstruction V hreal hnv with ⟨s, N, hs, hN, hm⟩
    -- For s ≥ 2, N ≥ 2: if s ≥ 3 then s^N ≥ 3^2 = 9 > 6; if s = 2 then N = 2 gives 4, N ≥ 3 gives ≥ 8.
    have hge : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a ≤ a ^ b := fun a b _ hb => by
      cases b with
      | zero => omega
      | succ b =>
        calc a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * a ^ b := Nat.mul_le_mul_left a (Nat.one_le_pow b a (by omega))
          _ = a ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hs3 : 3 ≤ s
    · have hpow : 9 ≤ s ^ N := by
        have h1 : 3 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs3 2
        have h2 : s ^ 2 ≤ s ^ N := Nat.pow_le_pow_right (by omega) hN
        omega
      omega
    · have hs2 : s = 2 := by omega
      subst hs2
      by_cases hN3 : 3 ≤ N
      · have hpow : 8 ≤ 2 ^ N := by
          have h1 : 2 ^ 3 ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hN3
          omega
        omega
      · have hN2 : N = 2 := by omega
        subst hN2
        omega

/-! ## Section 8: Intrinsic Recovery of Connected Components via the 1-Step Graph `Γ_V` -/

section OneStepGraph

variable {F : Type} [OrderedField F]

/-- The 1-step graph `Γ_V` on `Fin m`: `x` and `y` are adjacent iff `x ≠ y` and `S_V(x,y) = {x,y}`. -/
def oneStepGraph {m : Nat} (V : QSO F m) : SimpleGraph (Fin m) where
  adj x y := x ≠ y ∧ ∀ z : Fin m, OrderedField.lt OrderedField.zero (V.P x y z) ↔ z = x ∨ z = y
  symm x y h := ⟨h.1.symm, fun z => by
    rw [V.symm y x z, h.2 z, Or.comm]⟩
  loopless _ h := h.1 rfl

def IsClique {V : Type} (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ u v : V, S u → S v → u ≠ v → G.adj u v

def IsMaximalClique {V : Type} (G : SimpleGraph V) (S : V → Prop) : Prop :=
  IsClique G S ∧ ∀ T : V → Prop, IsClique G T → (∀ u, S u → T u) → ∀ u, T u → S u

/-- **Theorem 5 (Intrinsic Recovery of Component Count `q` and Sizes `s^{n_r}`)**:
    For any QSO `V` with Hamming-power support `φ : Fin m ≃ ∀ r : Fin q, Fin (s ^ n r)`
    (`s ≥ 2`, `n r ≥ 1`), the edges of `Γ_V` are precisely Hamming-distance-1 pairs,
    and the maximal cliques of `Γ_V` containing any vertex `x` are precisely the `q`
    coordinate fibers `C_r(x) = {y | ∀ t ≠ r, φ y t = φ x t}` (each of cardinality `s^{n_r}`). -/
theorem one_step_adj_iff_hamming1 {m s q : Nat} (n : Fin q → Nat)
    (V : QSO F m)
    (φ : Equiv (Fin m) (∀ r : Fin q, Fin (s ^ n r)))
    (hsupp : ∀ i j k : Fin m,
      OrderedField.lt OrderedField.zero (V.P i j k) ↔
      ∀ r : Fin q, φ.toFun k r = φ.toFun i r ∨ φ.toFun k r = φ.toFun j r)
    (x y : Fin m) :
    (oneStepGraph V).adj x y ↔
      ∃ r : Fin q, φ.toFun x r ≠ φ.toFun y r ∧ ∀ t : Fin q, t ≠ r → φ.toFun x t = φ.toFun y t := by
  constructor
  · intro ⟨hxy, hall⟩
    have hex_diff : ∃ r : Fin q, φ.toFun x r ≠ φ.toFun y r :=
      Classical.byContradiction fun hno =>
        hxy (φ.injective (funext fun r => Classical.byContradiction fun hne => hno ⟨r, hne⟩))
    rcases hex_diff with ⟨r, hr_ne⟩
    refine ⟨r, hr_ne, fun t htr => Classical.byContradiction fun ht_ne => ?_⟩
    -- Construct a third vertex z agreeing with x on r and with y on all other coordinates
    let fz : ∀ u : Fin q, Fin (s ^ n u) := fun u => if u = r then φ.toFun x u else φ.toFun y u
    let z := φ.invFun fz
    have hz_phi : φ.toFun z = fz := φ.right_inv fz
    have hz_in : OrderedField.lt OrderedField.zero (V.P x y z) := by
      rw [hsupp]
      intro u
      rw [hz_phi]
      dsimp only [fz]
      split
      · left; rfl
      · right; rfl
    cases (hall z).mp hz_in with
    | inl hzx =>
      have := congrFun (hzx ▸ hz_phi) t
      dsimp only [fz] at this
      rw [ite_eq_right_iff.mpr (fun h => False.elim (htr h))] at this
      exact ht_ne this
    | inr hzy =>
      have := congrFun (hzy ▸ hz_phi) r
      dsimp only [fz] at this
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))] at this
      exact hr_ne this.symm
  · intro ⟨r, hr_ne, hsame⟩
    refine ⟨fun heq => hr_ne (heq ▸ rfl), fun z => ?_⟩
    rw [hsupp]
    constructor
    · intro hcoords
      cases hcoords r with
      | inl hzr =>
        left
        apply φ.injective
        funext t
        by_cases htr : t = r
        · subst htr; exact hzr
        · cases hcoords t with
          | inl h => exact h
          | inr h => rw [h, ← hsame t htr]
      | inr hzr =>
        right
        apply φ.injective
        funext t
        by_cases htr : t = r
        · subst htr; exact hzr
        · cases hcoords t with
          | inl h => rw [h, hsame t htr]
          | inr h => exact h
    · intro hzx
      rcases hzx with rfl | rfl
      · intro _; left; rfl
      · intro _; right; rfl

/-- Helper: replace coordinate `r` of a dependent tuple `f : ∀ t : Fin q, Fin (s ^ n t)`. -/
def updateCoord {s q : Nat} {n : Fin q → Nat}
    (f : ∀ t : Fin q, Fin (s ^ n t)) (r : Fin q) (v : Fin (s ^ n r)) :
    ∀ t : Fin q, Fin (s ^ n t) :=
  fun t => if h : t = r then h ▸ v else f t

theorem updateCoord_same {s q : Nat} {n : Fin q → Nat}
    (f : ∀ t : Fin q, Fin (s ^ n t)) (r : Fin q) (v : Fin (s ^ n r)) :
    updateCoord f r v r = v := by
  unfold updateCoord
  exact dite_eq_left_iff.mpr (fun h => False.elim (h rfl))

theorem updateCoord_other {s q : Nat} {n : Fin q → Nat}
    (f : ∀ t : Fin q, Fin (s ^ n t)) (r : Fin q) (v : Fin (s ^ n r)) {t : Fin q} (htr : t ≠ r) :
    updateCoord f r v t = f t := by
  unfold updateCoord
  exact dite_eq_right_iff.mpr (fun h => False.elim (htr h))

theorem one_step_graph_cliques {m s q : Nat} (hs : 2 ≤ s) (hq : 0 < q) (n : Fin q → Nat)
    (hn : ∀ r, 0 < n r) (V : QSO F m)
    (φ : Equiv (Fin m) (∀ r : Fin q, Fin (s ^ n r)))
    (hsupp : ∀ i j k : Fin m,
      OrderedField.lt OrderedField.zero (V.P i j k) ↔
      ∀ r : Fin q, φ.toFun k r = φ.toFun i r ∨ φ.toFun k r = φ.toFun j r)
    (x : Fin m) (S : Fin m → Prop) (hSx : S x) :
    IsMaximalClique (oneStepGraph V) S ↔
      ∃ r : Fin q, ∀ y : Fin m, S y ↔ ∀ t : Fin q, t ≠ r → φ.toFun y t = φ.toFun x t := by
  have hadj := one_step_adj_iff_hamming1 n V φ hsupp
  -- Every coordinate fiber C_r(x) is a clique
  have hfiber_clique : ∀ r : Fin q,
      IsClique (oneStepGraph V) (fun y => ∀ t : Fin q, t ≠ r → φ.toFun y t = φ.toFun x t) := by
    intro r u v hu hv huv
    rw [hadj]
    refine ⟨r, ?_, fun t htr => by rw [hu t htr, hv t htr]⟩
    intro heq
    apply huv
    apply φ.injective
    funext t
    by_cases htr : t = r
    · subst htr; exact heq
    · rw [hu t htr, hv t htr]
  -- Every coordinate fiber has a vertex distinct from x (since s ^ n r ≥ 2)
  have hpow2 : ∀ r : Fin q, 2 ≤ s ^ n r := fun r => by
    have h1 : s ^ 1 ≤ s ^ n r := Nat.pow_le_pow_right (by omega) (hn r)
    rw [Nat.pow_one] at h1
    omega
  have exists_alt : ∀ r : Fin q, ∃ v : Fin (s ^ n r), v ≠ φ.toFun x r := by
    intro r
    have h2 := hpow2 r
    by_cases h0 : (φ.toFun x r).val = 0
    · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · refine ⟨⟨0, by omega⟩, fun heq => ?_⟩
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
  constructor
  · intro ⟨hS_cliq, hS_max⟩
    -- Does S contain any vertex other than x?
    by_cases hex : ∃ y : Fin m, S y ∧ y ≠ x
    · rcases hex with ⟨y, hSy, hyx⟩
      have hxy_adj : (oneStepGraph V).adj x y := hS_cliq x y hSx hSy hyx.symm
      rcases (hadj x y).mp hxy_adj with ⟨r, hr_ne, hxy_same⟩
      refine ⟨r, fun z => ⟨?_, ?_⟩⟩
      · intro hSz t htr
        by_cases hzx : z = x
        · subst hzx; rfl
        · rcases (hadj x z).mp (hS_cliq x z hSx hSz (fun h => hzx h.symm)) with ⟨r', hr'_ne, hxz_same⟩
          by_cases hrr' : r' = r
          · subst hrr'; exact (hxz_same t htr).symm
          · have hyz : y ≠ z := fun heq => by
              subst heq
              exact hr_ne (hxz_same r (fun h => hrr' h.symm))
            rcases (hadj y z).mp (hS_cliq y z hSy hSz hyz) with ⟨r'', _, hyz_same⟩
            have hdiff_r : φ.toFun y r ≠ φ.toFun z r := by
              rw [← hxz_same r (fun h => hrr' h.symm)]
              exact hr_ne.symm
            have hdiff_r' : φ.toFun y r' ≠ φ.toFun z r' := by
              rw [← hxy_same r' hrr']
              exact hr'_ne
            have hr''_eq_r : r'' = r :=
              Classical.byContradiction fun hne => hdiff_r (hyz_same r (fun h => hne h.symm))
            have hr''_eq_r' : r'' = r' :=
              Classical.byContradiction fun hne => hdiff_r' (hyz_same r' (fun h => hne h.symm))
            exact False.elim (hrr' (hr''_eq_r'.symm.trans hr''_eq_r))
      · intro hz_fiber
        have hsub : ∀ u : Fin m, S u → ∀ t : Fin q, t ≠ r → φ.toFun u t = φ.toFun x t := by
          intro u hSu t htr
          by_cases hux : u = x
          · subst hux; rfl
          · rcases (hadj x u).mp (hS_cliq x u hSx hSu (fun h => hux h.symm)) with ⟨r', hr'_ne, hxu_same⟩
            by_cases hrr' : r' = r
            · subst hrr'; exact (hxu_same t htr).symm
            · have hyu : y ≠ u := fun heq => by
                subst heq; exact hr_ne (hxu_same r (fun h => hrr' h.symm))
              rcases (hadj y u).mp (hS_cliq y u hSy hSu hyu) with ⟨r'', _, hyu_same⟩
              have hdiff_r : φ.toFun y r ≠ φ.toFun u r := by
                rw [← hxu_same r (fun h => hrr' h.symm)]; exact hr_ne.symm
              have hdiff_r' : φ.toFun y r' ≠ φ.toFun u r' := by
                rw [← hxy_same r' hrr']; exact hr'_ne
              have h1 : r'' = r := Classical.byContradiction fun hne => hdiff_r (hyu_same r (fun h => hne h.symm))
              have h2 : r'' = r' := Classical.byContradiction fun hne => hdiff_r' (hyu_same r' (fun h => hne h.symm))
              exact False.elim (hrr' (h2.symm.trans h1))
        exact hS_max _ (hfiber_clique r) hsub z hz_fiber
    · -- S cannot be {x} alone because C_0(x) is a strictly larger clique!
      exfalso
      let r0 : Fin q := ⟨0, hq⟩
      rcases exists_alt r0 with ⟨altVal, halt_ne⟩
      let y := φ.invFun (updateCoord (φ.toFun x) r0 altVal)
      have hy_phi : φ.toFun y = updateCoord (φ.toFun x) r0 altVal := φ.right_inv _
      have hy_fiber : ∀ t : Fin q, t ≠ r0 → φ.toFun y t = φ.toFun x t := by
        intro t htr; rw [hy_phi]; exact updateCoord_other _ r0 altVal htr
      have hy_ne_x : y ≠ x := by
        intro heq
        have := congrFun (heq ▸ hy_phi) r0
        rw [updateCoord_same] at this
        exact halt_ne this.symm
      have hsub : ∀ u : Fin m, S u → ∀ t : Fin q, t ≠ r0 → φ.toFun u t = φ.toFun x t := by
        intro u hSu
        have hux : u = x := Classical.byContradiction fun hne => hex ⟨u, hSu, hne⟩
        subst hux; intro _ _; rfl
      have hSy : S y := hS_max _ (hfiber_clique r0) hsub y hy_fiber
      exact hex ⟨y, hSy, hy_ne_x⟩
  · intro ⟨r, hS_eq⟩
    refine ⟨fun u v hu hv huv => hfiber_clique r u v ((hS_eq u).mp hu) ((hS_eq v).mp hv) huv, ?_⟩
    intro T hT_cliq hST u hTu
    rw [hS_eq u]
    by_cases hux : u = x
    · subst hux; intro _ _; rfl
    · rcases exists_alt r with ⟨altVal, halt_ne⟩
      let y := φ.invFun (updateCoord (φ.toFun x) r altVal)
      have hy_phi : φ.toFun y = updateCoord (φ.toFun x) r altVal := φ.right_inv _
      have hy_fiber : ∀ t : Fin q, t ≠ r → φ.toFun y t = φ.toFun x t := by
        intro t htr; rw [hy_phi]; exact updateCoord_other _ r altVal htr
      have hTy : T y := hST y ((hS_eq y).mpr hy_fiber)
      have hTx : T x := hST x hSx
      by_cases huy : u = y
      · subst huy; exact hy_fiber
      · rcases (hadj x u).mp (hT_cliq x u hTx hTu (fun h => hux h.symm)) with ⟨r', hr'_ne, hxu_same⟩
        by_cases hrr' : r' = r
        · subst hrr'; intro t htr; exact (hxu_same t htr).symm
        · rcases (hadj y u).mp (hT_cliq y u hTy hTu (fun h => huy h.symm)) with ⟨r'', _, hyu_same⟩
          have hdiff_r : φ.toFun y r ≠ φ.toFun u r := by
            rw [← hxu_same r (fun h => hrr' h.symm), hy_phi, updateCoord_same]
            exact halt_ne
          have hdiff_r' : φ.toFun y r' ≠ φ.toFun u r' := by
            rw [hy_fiber r' hrr']
            exact hr'_ne
          have h1 : r'' = r := Classical.byContradiction fun hne => hdiff_r (hyu_same r (fun h => hne h.symm))
          have h2 : r'' = r' := Classical.byContradiction fun hne => hdiff_r' (hyu_same r' (fun h => hne h.symm))
          exact False.elim (hrr' (h2.symm.trans h1))

/-- Explicit bijection between each maximal clique fiber `C_r(x)` and `Fin (s ^ n r)`. -/
def fiberEquiv {m s q : Nat} {n : Fin q → Nat}
    (φ : Equiv (Fin m) (∀ r : Fin q, Fin (s ^ n r))) (x : Fin m) (r : Fin q) :
    Equiv {y : Fin m // ∀ t : Fin q, t ≠ r → φ.toFun y t = φ.toFun x t} (Fin (s ^ n r)) where
  toFun := fun ⟨y, _⟩ => φ.toFun y r
  invFun := fun v =>
    ⟨φ.invFun (updateCoord (φ.toFun x) r v), fun t htr => by
      rw [φ.right_inv]
      exact updateCoord_other _ r v htr⟩
  left_inv := fun ⟨y, hy⟩ => by
    apply Subtype.ext
    dsimp only
    apply φ.injective
    rw [φ.right_inv]
    funext t
    by_cases htr : t = r
    · subst htr; exact updateCoord_same _ t _
    · rw [updateCoord_other _ r _ htr]; exact (hy t htr).symm
  right_inv := fun v => by
    dsimp only
    rw [φ.right_inv]
    exact updateCoord_same _ r v

end OneStepGraph

end GibbsQSO

/-! ## Axiom Audit -/

#print axioms GibbsQSO.problem15_characterization
#print axioms GibbsQSO.gibbs_measure_formula
#print axioms GibbsQSO.gibbs_measure_unique
#print axioms GibbsQSO.volterra_gibbs_characterization
#print axioms GibbsQSO.nonvolterra_cardinality_obstruction
#print axioms GibbsQSO.no_nonvolterra_gibbs_m6
#print axioms GibbsQSO.one_step_adj_iff_hamming1
#print axioms GibbsQSO.one_step_graph_cliques
#print axioms GibbsQSO.zakharevich_non_realizable

