/-
  Disproof of Conjecture 2 and Conjecture 3 of Ruriko Yoshida (2010),
  "Open Problems on Connectivity of Fibers with Positive Margins in
  Multi-dimensional Contingency Tables", Journal of Algebraic Statistics 1(1), 13-26.
  (Equivalently, Conjectures 1 and 2 of Hara-Takemura-Yoshida 2010, JMVA 101(4), 909-925.)

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace YoshidaConj2And3

/-- A covariate cell in the 3 x 3 x 3 grid for m = 3 covariates with I_1 = I_2 = I_3 = 3 levels. -/
abbrev Cell := Fin 3 × Fin 3 × Fin 3

/-- 1-based covariate level along each of the 3 axes, matching Yoshida (2010) and HTY (2010). -/
def lvl1 (c : Cell) : Nat := c.1.val + 1
def lvl2 (c : Cell) : Nat := c.2.1.val + 1
def lvl3 (c : Cell) : Nat := c.2.2.val + 1

/-- Explicit list of all 27 cells in the 3 x 3 x 3 grid. -/
def allCells : List Cell :=
  [ (0,0,0), (0,0,1), (0,0,2),
    (0,1,0), (0,1,1), (0,1,2),
    (0,2,0), (0,2,1), (0,2,2),
    (1,0,0), (1,0,1), (1,0,2),
    (1,1,0), (1,1,1), (1,1,2),
    (1,2,0), (1,2,1), (1,2,2),
    (2,0,0), (2,0,1), (2,0,2),
    (2,1,0), (2,1,1), (2,1,2),
    (2,2,0), (2,2,1), (2,2,2) ]

/-- Sum of a Nat-valued function over all 27 cells. -/
def sumNat (f : Cell → Nat) : Nat :=
  (allCells.map f).foldr (· + ·) 0

/-- Sum of an Int-valued function over all 27 cells. -/
def sumInt (f : Cell → Int) : Int :=
  (allCells.map f).foldr (· + ·) 0

/-- A contingency table for the Lawrence lifting Lambda(A_1 ⊗ A_2 ⊗ A_3):
    x1 c is the success count (Y = 1) and x0 c is the failure count (Y = 0) at cell c. -/
structure LogisticTable where
  x1 : Cell → Nat
  x0 : Cell → Nat

theorem LogisticTable.ext {t1 t2 : LogisticTable}
    (h1 : ∀ c, t1.x1 c = t2.x1 c) (h0 : ∀ c, t1.x0 c = t2.x0 c) : t1 = t2 := by
  cases t1; cases t2
  simp only [LogisticTable.mk.injEq]
  exact ⟨funext h1, funext h0⟩

/-- Response marginal (sample size) at covariate cell c. -/
def respMarginal (t : LogisticTable) (c : Cell) : Nat :=
  t.x1 c + t.x0 c

/-- Strict positivity of all response marginals: n_j > 0 for every cell j. -/
def HasPositiveResponseMarginals (t : LogisticTable) : Prop :=
  ∀ c : Cell, respMarginal t c > 0

/-- Sufficient statistics of the Segre product A_1 ⊗ A_2 ⊗ A_3 applied to x1. -/
def totalSuccesses (t : LogisticTable) : Nat := sumNat t.x1
def moment1 (t : LogisticTable) : Nat := sumNat (fun c => lvl1 c * t.x1 c)
def moment2 (t : LogisticTable) : Nat := sumNat (fun c => lvl2 c * t.x1 c)
def moment3 (t : LogisticTable) : Nat := sumNat (fun c => lvl3 c * t.x1 c)

/-- Two tables belong to the same fiber of Lambda(A_1 ⊗ A_2 ⊗ A_3). -/
def InSameFiber (t1 t2 : LogisticTable) : Prop :=
  (∀ c : Cell, respMarginal t1 c = respMarginal t2 c) ∧
  totalSuccesses t1 = totalSuccesses t2 ∧
  moment1 t1 = moment1 t2 ∧
  moment2 t1 = moment2 t2 ∧
  moment3 t1 = moment3 t2

/-- Standard basis vector e_j on the 3 x 3 x 3 grid. -/
def elemVec (j : Cell) : Cell → Int :=
  fun c => if c = j then 1 else 0

/-- Degree-2 move vector e_{j1} + e_{j4} - e_{j2} - e_{j3}. -/
def deg2MoveVec (j1 j2 j3 j4 : Cell) : Cell → Int :=
  fun c => elemVec j1 c + elemVec j4 c - elemVec j2 c - elemVec j3 c

/-- Balance condition j1 - j2 = j3 - j4 (equivalently j1 + j4 = j2 + j3)
    defining ker_Z(A_1 ⊗ A_2 ⊗ A_3) for degree-2 moves. -/
def IsDeg2Balance (j1 j2 j3 j4 : Cell) : Prop :=
  lvl1 j1 + lvl1 j4 = lvl1 j2 + lvl1 j3 ∧
  lvl2 j1 + lvl2 j4 = lvl2 j2 + lvl2 j3 ∧
  lvl3 j1 + lvl3 j4 = lvl3 j2 + lvl3 j3

/-- The move set B_{Lambda(A_1 ⊗ A_2 ⊗ A_3)} of Conjecture 2:
    all Lawrence-lifted degree-2 moves (z, -z) with z = +-(e_{j1} + e_{j4} - e_{j2} - e_{j3})
    and j1 + j4 = j2 + j3. -/
def InBLambda (z : Cell → Int) : Prop :=
  ∃ j1 j2 j3 j4 : Cell, IsDeg2Balance j1 j2 j3 j4 ∧
    (z = deg2MoveVec j1 j2 j3 j4 ∨ z = fun c => - deg2MoveVec j1 j2 j3 j4 c)

/-- Unit-difference condition of Conjecture 3: every coordinate of j1 - j2 is in {-1, 0, 1}. -/
def IsUnitDiff (j1 j2 : Cell) : Prop :=
  Int.natAbs ((lvl1 j1 : Int) - (lvl1 j2 : Int)) ≤ 1 ∧
  Int.natAbs ((lvl2 j1 : Int) - (lvl2 j2 : Int)) ≤ 1 ∧
  Int.natAbs ((lvl3 j1 : Int) - (lvl3 j2 : Int)) ≤ 1

/-- The unit-difference subset of B_{Lambda(A_1 ⊗ A_2 ⊗ A_3)} in Conjecture 3. -/
def InBLambdaUnit (z : Cell → Int) : Prop :=
  ∃ j1 j2 j3 j4 : Cell, IsDeg2Balance j1 j2 j3 j4 ∧
    (IsUnitDiff j1 j2 ∨ IsUnitDiff j1 j3) ∧
    (z = deg2MoveVec j1 j2 j3 j4 ∨ z = fun c => - deg2MoveVec j1 j2 j3 j4 c)

theorem inBLambdaUnit_subset (z : Cell → Int) : InBLambdaUnit z → InBLambda z := by
  rintro ⟨j1, j2, j3, j4, hbal, _, hz⟩
  exact ⟨j1, j2, j3, j4, hbal, hz⟩

/-- A single valid nonnegative Lawrence-lifted step t1 -> t2 using a move z in M. -/
def ValidStep (M : (Cell → Int) → Prop) (t1 t2 : LogisticTable) : Prop :=
  ∃ z : Cell → Int, M z ∧
    (∀ c : Cell, (t2.x1 c : Int) = (t1.x1 c : Int) + z c) ∧
    (∀ c : Cell, (t2.x0 c : Int) = (t1.x0 c : Int) - z c)

/-- Reachability by a finite sequence of valid nonnegative steps in M. -/
inductive Reachable (M : (Cell → Int) → Prop) : LogisticTable → LogisticTable → Prop
  | refl (t : LogisticTable) : Reachable M t t
  | step {t1 t2 t3 : LogisticTable} : ValidStep M t1 t2 → Reachable M t2 t3 → Reachable M t1 t3

/-- A fiber is connected by M if every two tables in the fiber are mutually reachable. -/
def FiberConnected (M : (Cell → Int) → Prop) (t0 : LogisticTable) : Prop :=
  ∀ t1 t2 : LogisticTable, InSameFiber t0 t1 → InSameFiber t0 t2 → Reachable M t1 t2

theorem reachable_mono {M1 M2 : (Cell → Int) → Prop} (hsub : ∀ z, M1 z → M2 z)
    {t1 t2 : LogisticTable} (hr : Reachable M1 t1 t2) : Reachable M2 t1 t2 := by
  induction hr with
  | refl t => exact Reachable.refl t
  | step hstep _ ih =>
    rcases hstep with ⟨z, hz, hx1, hx0⟩
    exact Reachable.step ⟨z, hsub z hz, hx1, hx0⟩ ih

/-! ## Explicit Counterexample Tables S and T on the 3 x 3 x 3 Grid -/

/-- Support of table S: the 7 points on the three coordinate axes of {0,1,2}^3. -/
def inS (c : Cell) : Bool :=
  (c.1.val == 0 && c.2.1.val == 0) ||
  (c.1.val == 0 && c.2.2.val == 0) ||
  (c.2.1.val == 0 && c.2.2.val == 0)

/-- Support of table T: {0,1}^3 \ {(1,1,1)} (7 points). -/
def inT (c : Cell) : Bool :=
  c.1.val ≤ 1 && c.2.1.val ≤ 1 && c.2.2.val ≤ 1 &&
  !(c.1.val == 1 && c.2.1.val == 1 && c.2.2.val == 1)

def tableS : LogisticTable where
  x1 := fun c => if inS c then 1 else 0
  x0 := fun c => if inS c then 0 else 1

def tableT : LogisticTable where
  x1 := fun c => if inT c then 1 else 0
  x0 := fun c => if inT c then 0 else 1

theorem tableS_pos_marginals : HasPositiveResponseMarginals tableS := by
  intro c
  unfold respMarginal tableS
  cases h : inS c <;> simp [h]

theorem tableS_ne_tableT : tableS ≠ tableT := by
  intro h
  have h1 : tableS.x1 (2, 0, 0) = tableT.x1 (2, 0, 0) := congrArg (fun t => t.x1 (2, 0, 0)) h
  simp [tableS, tableT, inS, inT] at h1

theorem tableS_respMarginal (c : Cell) : respMarginal tableS c = 1 := by
  unfold respMarginal tableS
  cases h : inS c <;> simp [h]

theorem tableT_respMarginal (c : Cell) : respMarginal tableT c = 1 := by
  unfold respMarginal tableT
  cases h : inT c <;> simp [h]

theorem tableS_totalSuccesses : totalSuccesses tableS = 7 := by decide
theorem tableT_totalSuccesses : totalSuccesses tableT = 7 := by decide
theorem tableS_moment1 : moment1 tableS = 10 := by decide
theorem tableT_moment1 : moment1 tableT = 10 := by decide
theorem tableS_moment2 : moment2 tableS = 10 := by decide
theorem tableT_moment2 : moment2 tableT = 10 := by decide
theorem tableS_moment3 : moment3 tableS = 10 := by decide
theorem tableT_moment3 : moment3 tableT = 10 := by decide

theorem tableS_tableT_same_fiber : InSameFiber tableS tableT := by
  refine ⟨fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [tableS_respMarginal, tableT_respMarginal]
  · rw [tableS_totalSuccesses, tableT_totalSuccesses]
  · rw [tableS_moment1, tableT_moment1]
  · rw [tableS_moment2, tableT_moment2]
  · rw [tableS_moment3, tableT_moment3]

/-! ## Helper Lemmas on Sums Over `allCells` -/

private theorem foldr_nat_add (l : List Cell) (f g : Cell → Nat) :
    ((l.map (fun c => f c + g c)).foldr (· + ·) 0) =
    (l.map f).foldr (· + ·) 0 + (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map, List.foldr, ih]; omega

private theorem foldr_nat_mono (l : List Cell) {f g : Cell → Nat} (h : ∀ c, f c ≤ g c) :
    (l.map f).foldr (· + ·) 0 ≤ (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map, List.foldr]
    have ha := h a
    omega

private theorem foldr_int_ofNat (l : List Cell) (f : Cell → Nat) :
    ((l.map (fun c => (f c : Int))).foldr (· + ·) 0) =
    (((l.map f).foldr (· + ·) (0 : Nat) : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map, List.foldr, ih]; omega

private theorem foldr_int_add (l : List Cell) (f g : Cell → Int) :
    ((l.map (fun c => f c + g c)).foldr (· + ·) 0) =
    (l.map f).foldr (· + ·) 0 + (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map, List.foldr, ih]; omega

private theorem foldr_int_sub (l : List Cell) (f g : Cell → Int) :
    ((l.map (fun c => f c - g c)).foldr (· + ·) 0) =
    (l.map f).foldr (· + ·) 0 - (l.map g).foldr (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map, List.foldr, ih]; omega

private theorem foldr_int_neg (l : List Cell) (f : Cell → Int) :
    ((l.map (fun c => - f c)).foldr (· + ·) 0) = - ((l.map f).foldr (· + ·) 0) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map, List.foldr, ih]; omega

theorem sumNat_eq_explicit (f : Cell → Nat) :
    sumNat f =
      f (0,0,0) + f (0,0,1) + f (0,0,2) +
      f (0,1,0) + f (0,1,1) + f (0,1,2) +
      f (0,2,0) + f (0,2,1) + f (0,2,2) +
      f (1,0,0) + f (1,0,1) + f (1,0,2) +
      f (1,1,0) + f (1,1,1) + f (1,1,2) +
      f (1,2,0) + f (1,2,1) + f (1,2,2) +
      f (2,0,0) + f (2,0,1) + f (2,0,2) +
      f (2,1,0) + f (2,1,1) + f (2,1,2) +
      f (2,2,0) + f (2,2,1) + f (2,2,2) := by
  unfold sumNat allCells
  simp only [List.map, List.foldr, Nat.add_zero, Nat.add_assoc]

theorem sumInt_ofNat (f : Cell → Nat) :
    sumInt (fun c => (f c : Int)) = (sumNat f : Int) :=
  foldr_int_ofNat allCells f

theorem sumInt_add (f g : Cell → Int) :
    sumInt (fun c => f c + g c) = sumInt f + sumInt g :=
  foldr_int_add allCells f g

theorem sumInt_sub (f g : Cell → Int) :
    sumInt (fun c => f c - g c) = sumInt f - sumInt g :=
  foldr_int_sub allCells f g

theorem sumInt_neg (f : Cell → Int) :
    sumInt (fun c => - f c) = - sumInt f :=
  foldr_int_neg allCells f

theorem fin3_eq (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem allCells_nodup : allCells.Nodup := by decide

private theorem mem_allCells (j : Cell) : j ∈ allCells := by
  rcases j with ⟨a, b, c⟩
  rcases fin3_eq a with rfl | rfl | rfl <;>
  rcases fin3_eq b with rfl | rfl | rfl <;>
  rcases fin3_eq c with rfl | rfl | rfl <;>
  decide

private theorem foldr_int_weight_elemVec_not_mem (l : List Cell) (w : Cell → Int) (j : Cell)
    (h : j ∉ l) : (l.map (fun c => w c * elemVec j c)).foldr (· + ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ j := fun heq => h (heq ▸ List.Mem.head t)
    have ht : j ∉ t := fun hm => h (List.Mem.tail a hm)
    have he : elemVec j a = 0 := by unfold elemVec; simp [hne]
    simp only [List.map, List.foldr, he, Int.mul_zero, Int.zero_add]
    exact ih ht

private theorem foldr_int_weight_elemVec_mem (l : List Cell) (w : Cell → Int) (j : Cell)
    (hmem : j ∈ l) (hnd : l.Nodup) :
    (l.map (fun c => w c * elemVec j c)).foldr (· + ·) 0 = w j := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hndt⟩
    simp only [List.map, List.foldr]
    by_cases heq : a = j
    · subst heq
      have he : elemVec a a = 1 := by unfold elemVec; simp
      rw [he, Int.mul_one, foldr_int_weight_elemVec_not_mem t w a hnot, Int.add_zero]
    · have he : elemVec j a = 0 := by unfold elemVec; simp [heq]
      rw [he, Int.mul_zero, Int.zero_add]
      have hmemt : j ∈ t := by
        cases hmem with
        | head => exact False.elim (heq rfl)
        | tail _ hm => exact hm
      exact ih hmemt hndt

theorem sumInt_weight_elemVec (w : Cell → Int) (j : Cell) :
    sumInt (fun c => w c * elemVec j c) = w j :=
  foldr_int_weight_elemVec_mem allCells w j (mem_allCells j) allCells_nodup

theorem sumInt_elemVec (j : Cell) : sumInt (elemVec j) = 1 := by
  have h := sumInt_weight_elemVec (fun _ => 1) j
  have hfun : (fun c => (1 : Int) * elemVec j c) = elemVec j := by
    funext c; exact Int.one_mul _
  rw [hfun] at h
  exact h

/-! ## Every Degree-2 Move Preserves the Fiber and Has L1-Norm at Most 4 -/

theorem deg2MoveVec_sum_zero (j1 j2 j3 j4 : Cell) :
    sumInt (deg2MoveVec j1 j2 j3 j4) = 0 := by
  unfold deg2MoveVec
  rw [sumInt_sub, sumInt_sub, sumInt_add,
      sumInt_elemVec, sumInt_elemVec, sumInt_elemVec, sumInt_elemVec]
  omega

theorem deg2MoveVec_moment_zero (w : Cell → Nat) (j1 j2 j3 j4 : Cell)
    (hbal : w j1 + w j4 = w j2 + w j3) :
    sumInt (fun c => (w c : Int) * deg2MoveVec j1 j2 j3 j4 c) = 0 := by
  have hfun : (fun c => (w c : Int) * deg2MoveVec j1 j2 j3 j4 c) =
      (fun c => (w c : Int) * elemVec j1 c + (w c : Int) * elemVec j4 c -
                (w c : Int) * elemVec j2 c - (w c : Int) * elemVec j3 c) := by
    funext c
    unfold deg2MoveVec
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
  rw [hfun, sumInt_sub, sumInt_sub, sumInt_add,
      sumInt_weight_elemVec, sumInt_weight_elemVec,
      sumInt_weight_elemVec, sumInt_weight_elemVec]
  omega

theorem validStep_inBLambda_preserves_fiber {t1 t2 : LogisticTable}
    (hstep : ValidStep InBLambda t1 t2) : InSameFiber t1 t2 := by
  rcases hstep with ⟨z, ⟨j1, j2, j3, j4, ⟨hb1, hb2, hb3⟩, hz⟩, hx1, hx0⟩
  have hsum_z : sumInt z = 0 := by
    rcases hz with rfl | rfl
    · exact deg2MoveVec_sum_zero j1 j2 j3 j4
    · rw [sumInt_neg, deg2MoveVec_sum_zero]; omega
  have hmom_z : ∀ (w : Cell → Nat), w j1 + w j4 = w j2 + w j3 →
      sumInt (fun c => (w c : Int) * z c) = 0 := by
    intro w hw
    rcases hz with rfl | rfl
    · exact deg2MoveVec_moment_zero w j1 j2 j3 j4 hw
    · have hneg : (fun c => (w c : Int) * -deg2MoveVec j1 j2 j3 j4 c) =
          (fun c => - ((w c : Int) * deg2MoveVec j1 j2 j3 j4 c)) := by
        funext c; rw [Int.mul_neg]
      rw [hneg, sumInt_neg, deg2MoveVec_moment_zero w j1 j2 j3 j4 hw]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have h1 := hx1 c
    have h0 := hx0 c
    unfold respMarginal
    omega
  · unfold totalSuccesses
    have h1 : (sumNat t2.x1 : Int) = (sumNat t1.x1 : Int) + sumInt z := by
      rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add]
      congr 1; funext c; exact hx1 c
    rw [hsum_z] at h1
    omega
  · unfold moment1
    have h1 : (sumNat (fun c => lvl1 c * t2.x1 c) : Int) =
        (sumNat (fun c => lvl1 c * t1.x1 c) : Int) + sumInt (fun c => (lvl1 c : Int) * z c) := by
      rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add]
      congr 1; funext c
      rw [Int.natCast_mul, Int.natCast_mul, hx1 c, Int.mul_add]
    rw [hmom_z lvl1 hb1] at h1
    omega
  · unfold moment2
    have h1 : (sumNat (fun c => lvl2 c * t2.x1 c) : Int) =
        (sumNat (fun c => lvl2 c * t1.x1 c) : Int) + sumInt (fun c => (lvl2 c : Int) * z c) := by
      rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add]
      congr 1; funext c
      rw [Int.natCast_mul, Int.natCast_mul, hx1 c, Int.mul_add]
    rw [hmom_z lvl2 hb2] at h1
    omega
  · unfold moment3
    have h1 : (sumNat (fun c => lvl3 c * t2.x1 c) : Int) =
        (sumNat (fun c => lvl3 c * t1.x1 c) : Int) + sumInt (fun c => (lvl3 c : Int) * z c) := by
      rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add]
      congr 1; funext c
      rw [Int.natCast_mul, Int.natCast_mul, hx1 c, Int.mul_add]
    rw [hmom_z lvl3 hb3] at h1
    omega

theorem sumNat_elemVec_abs (j : Cell) :
    sumNat (fun c => Int.natAbs (elemVec j c)) = 1 := by
  rcases j with ⟨a, b, c⟩
  rcases fin3_eq a with rfl | rfl | rfl <;>
  rcases fin3_eq b with rfl | rfl | rfl <;>
  rcases fin3_eq c with rfl | rfl | rfl <;>
  decide

theorem sumNat_mono {f g : Cell → Nat} (h : ∀ c, f c ≤ g c) :
    sumNat f ≤ sumNat g :=
  foldr_nat_mono allCells h

theorem sumNat_add (f g : Cell → Nat) :
    sumNat (fun c => f c + g c) = sumNat f + sumNat g :=
  foldr_nat_add allCells f g

theorem deg2MoveVec_l1_le_4 (j1 j2 j3 j4 : Cell) :
    sumNat (fun c => Int.natAbs (deg2MoveVec j1 j2 j3 j4 c)) ≤ 4 := by
  have hpt : ∀ c : Cell, Int.natAbs (deg2MoveVec j1 j2 j3 j4 c) ≤
      Int.natAbs (elemVec j1 c) + Int.natAbs (elemVec j4 c) +
      Int.natAbs (elemVec j2 c) + Int.natAbs (elemVec j3 c) := by
    intro c
    unfold deg2MoveVec
    omega
  calc sumNat (fun c => Int.natAbs (deg2MoveVec j1 j2 j3 j4 c))
      ≤ sumNat (fun c => Int.natAbs (elemVec j1 c) + Int.natAbs (elemVec j4 c) +
                         Int.natAbs (elemVec j2 c) + Int.natAbs (elemVec j3 c)) :=
        sumNat_mono hpt
    _ = sumNat (fun c => Int.natAbs (elemVec j1 c)) +
        sumNat (fun c => Int.natAbs (elemVec j4 c)) +
        sumNat (fun c => Int.natAbs (elemVec j2 c)) +
        sumNat (fun c => Int.natAbs (elemVec j3 c)) := by
        rw [sumNat_add, sumNat_add, sumNat_add]
    _ = 4 := by
        rw [sumNat_elemVec_abs, sumNat_elemVec_abs,
            sumNat_elemVec_abs, sumNat_elemVec_abs]

theorem inBLambda_l1_le_4 {z : Cell → Int} (hz : InBLambda z) :
    sumNat (fun c => Int.natAbs (z c)) ≤ 4 := by
  rcases hz with ⟨j1, j2, j3, j4, _, rfl | rfl⟩
  · exact deg2MoveVec_l1_le_4 j1 j2 j3 j4
  · have heq : (fun c => Int.natAbs (-deg2MoveVec j1 j2 j3 j4 c)) =
        (fun c => Int.natAbs (deg2MoveVec j1 j2 j3 j4 c)) := by
      funext c; exact Int.natAbs_neg _
    rw [heq]
    exact deg2MoveVec_l1_le_4 j1 j2 j3 j4

/-! ## Exact Classification of the Fiber of `tableS` -/

/-- Every cell of `Fin 3 × Fin 3 × Fin 3` equals one of the 27 explicit triples. -/
theorem cell_eq_table (t1 t2 : LogisticTable)
    (h000 : t1.x1 (0,0,0) = t2.x1 (0,0,0)) (h001 : t1.x1 (0,0,1) = t2.x1 (0,0,1))
    (h002 : t1.x1 (0,0,2) = t2.x1 (0,0,2)) (h010 : t1.x1 (0,1,0) = t2.x1 (0,1,0))
    (h011 : t1.x1 (0,1,1) = t2.x1 (0,1,1)) (h012 : t1.x1 (0,1,2) = t2.x1 (0,1,2))
    (h020 : t1.x1 (0,2,0) = t2.x1 (0,2,0)) (h021 : t1.x1 (0,2,1) = t2.x1 (0,2,1))
    (h022 : t1.x1 (0,2,2) = t2.x1 (0,2,2)) (h100 : t1.x1 (1,0,0) = t2.x1 (1,0,0))
    (h101 : t1.x1 (1,0,1) = t2.x1 (1,0,1)) (h102 : t1.x1 (1,0,2) = t2.x1 (1,0,2))
    (h110 : t1.x1 (1,1,0) = t2.x1 (1,1,0)) (h111 : t1.x1 (1,1,1) = t2.x1 (1,1,1))
    (h112 : t1.x1 (1,1,2) = t2.x1 (1,1,2)) (h120 : t1.x1 (1,2,0) = t2.x1 (1,2,0))
    (h121 : t1.x1 (1,2,1) = t2.x1 (1,2,1)) (h122 : t1.x1 (1,2,2) = t2.x1 (1,2,2))
    (h200 : t1.x1 (2,0,0) = t2.x1 (2,0,0)) (h201 : t1.x1 (2,0,1) = t2.x1 (2,0,1))
    (h202 : t1.x1 (2,0,2) = t2.x1 (2,0,2)) (h210 : t1.x1 (2,1,0) = t2.x1 (2,1,0))
    (h211 : t1.x1 (2,1,1) = t2.x1 (2,1,1)) (h212 : t1.x1 (2,1,2) = t2.x1 (2,1,2))
    (h220 : t1.x1 (2,2,0) = t2.x1 (2,2,0)) (h221 : t1.x1 (2,2,1) = t2.x1 (2,2,1))
    (h222 : t1.x1 (2,2,2) = t2.x1 (2,2,2))
    (hmarg : ∀ c, respMarginal t1 c = respMarginal t2 c) : t1 = t2 := by
  have hx1 : ∀ c : Cell, t1.x1 c = t2.x1 c := by
    rintro ⟨a, b, c⟩
    rcases fin3_eq a with rfl | rfl | rfl <;>
    rcases fin3_eq b with rfl | rfl | rfl <;>
    rcases fin3_eq c with rfl | rfl | rfl <;>
    assumption
  refine LogisticTable.ext hx1 (fun c => ?_)
  have h1 := hx1 c
  have hm := hmarg c
  unfold respMarginal at hm
  omega

private theorem foldr_nat_mul_left (l : List Cell) (k : Nat) (f : Cell → Nat) :
    (l.map (fun c => k * f c)).foldr (· + ·) 0 = k * (l.map f).foldr (· + ·) 0 := by
  induction l with
  | nil => simp [List.map]
  | cons a t ih => simp only [List.map, List.foldr, ih, Nat.mul_add]

private theorem sumNat_mul_left (k : Nat) (f : Cell → Nat) :
    sumNat (fun c => k * f c) = k * sumNat f :=
  foldr_nat_mul_left allCells k f

private def posWt (c : Cell) : Nat :=
  5 - (lvl1 c + lvl2 c + lvl3 c)

private def negWt (c : Cell) : Nat :=
  (lvl1 c + lvl2 c + lvl3 c) - 5

private theorem weight_balance_cell (c : Cell) (v : Nat) :
    5 * v + negWt c * v = (lvl1 c * v + lvl2 c * v + lvl3 c * v) + posWt c * v := by
  have h1 : (5 + negWt c) = (lvl1 c + lvl2 c + lvl3 c) + posWt c := by
    unfold posWt negWt; omega
  have h2 : (5 + negWt c) * v = ((lvl1 c + lvl2 c + lvl3 c) + posWt c) * v := by
    rw [h1]
  simp only [Nat.add_mul] at h2
  omega

private theorem bound_five_eq {a b c d S : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : 2 * a + b + c + d = 5 + S) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ S = 0 := by
  omega

/-- Key Theorem: The fiber of `tableS` consists of literally two tables: `tableS` and `tableT`. -/
theorem fiber_exact (t : LogisticTable) (hf : InSameFiber tableS t) :
    t = tableS ∨ t = tableT := by
  rcases hf with ⟨hmarg, htot, hm1, hm2, hm3⟩
  rw [tableS_totalSuccesses] at htot
  rw [tableS_moment1] at hm1
  rw [tableS_moment2] at hm2
  rw [tableS_moment3] at hm3
  have hle : ∀ c : Cell, t.x1 c ≤ 1 := by
    intro c
    have hc := hmarg c
    rw [tableS_respMarginal] at hc
    unfold respMarginal at hc
    omega
  -- Exact identity: 5 * totalSuccesses + sum(negWt * x1) = moment1 + moment2 + moment3 + sum(posWt * x1).
  have hbal_sum :
      5 * totalSuccesses t + sumNat (fun c => negWt c * t.x1 c) =
      moment1 t + moment2 t + moment3 t + sumNat (fun c => posWt c * t.x1 c) := by
    unfold totalSuccesses moment1 moment2 moment3
    rw [← sumNat_mul_left, ← sumNat_add, ← sumNat_add, ← sumNat_add, ← sumNat_add]
    congr 1; funext c
    exact weight_balance_cell c (t.x1 c)
  rw [← htot, ← hm1, ← hm2, ← hm3] at hbal_sum
  have hpos_eq : sumNat (fun c => posWt c * t.x1 c) =
      2 * t.x1 (0,0,0) + t.x1 (1,0,0) + t.x1 (0,1,0) + t.x1 (0,0,1) := by
    rw [sumNat_eq_explicit]
    simp only [posWt, lvl1, lvl2, lvl3, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have hneg_eq : sumNat (fun c => negWt c * t.x1 c) =
      t.x1 (0,1,2) + t.x1 (0,2,1) + 2 * t.x1 (0,2,2) +
      t.x1 (1,0,2) + t.x1 (1,1,1) + 2 * t.x1 (1,1,2) +
      t.x1 (1,2,0) + 2 * t.x1 (1,2,1) + 3 * t.x1 (1,2,2) +
      t.x1 (2,0,1) + 2 * t.x1 (2,0,2) +
      t.x1 (2,1,0) + 2 * t.x1 (2,1,1) + 3 * t.x1 (2,1,2) +
      2 * t.x1 (2,2,0) + 3 * t.x1 (2,2,1) + 4 * t.x1 (2,2,2) := by
    rw [sumNat_eq_explicit]
    simp only [negWt, lvl1, lvl2, lvl3, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have hcomb :
      2 * t.x1 (0,0,0) + t.x1 (1,0,0) + t.x1 (0,1,0) + t.x1 (0,0,1) =
      5 + (t.x1 (0,1,2) + t.x1 (0,2,1) + 2 * t.x1 (0,2,2) +
           t.x1 (1,0,2) + t.x1 (1,1,1) + 2 * t.x1 (1,1,2) +
           t.x1 (1,2,0) + 2 * t.x1 (1,2,1) + 3 * t.x1 (1,2,2) +
           t.x1 (2,0,1) + 2 * t.x1 (2,0,2) +
           t.x1 (2,1,0) + 2 * t.x1 (2,1,1) + 3 * t.x1 (2,1,2) +
           2 * t.x1 (2,2,0) + 3 * t.x1 (2,2,1) + 4 * t.x1 (2,2,2)) := by
    rw [← hpos_eq, ← hneg_eq]; omega
  rcases bound_five_eq (hle (0,0,0)) (hle (1,0,0)) (hle (0,1,0)) (hle (0,0,1)) hcomb with
    ⟨h000, h100, h010, h001, hzero⟩
  have h012 : t.x1 (0,1,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h021 : t.x1 (0,2,1) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h022 : t.x1 (0,2,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h102 : t.x1 (1,0,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h111 : t.x1 (1,1,1) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h112 : t.x1 (1,1,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h120 : t.x1 (1,2,0) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h121 : t.x1 (1,2,1) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h122 : t.x1 (1,2,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h201 : t.x1 (2,0,1) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h202 : t.x1 (2,0,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h210 : t.x1 (2,1,0) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h211 : t.x1 (2,1,1) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h212 : t.x1 (2,1,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h220 : t.x1 (2,2,0) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h221 : t.x1 (2,2,1) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  have h222 : t.x1 (2,2,2) = 0 := by clear htot hm1 hm2 hm3 hbal_sum hpos_eq hneg_eq hcomb; omega
  clear hbal_sum hpos_eq hneg_eq hcomb hzero
  -- Substitute the 21 determined cells into the three moment equations for the 6 remaining cells:
  -- (2,0,0), (0,2,0), (0,0,2), (0,1,1), (1,0,1), (1,1,0).
  unfold totalSuccesses at htot
  unfold moment1 at hm1
  unfold moment2 at hm2
  unfold moment3 at hm3
  rw [sumNat_eq_explicit] at htot hm1 hm2 hm3
  simp only [lvl1, lvl2, lvl3, Fin.val_zero, Fin.val_one, Fin.val_two] at hm1 hm2 hm3
  rw [h000, h100, h010, h001, h012, h021, h022, h102, h111, h112,
      h120, h121, h122, h201, h202, h210, h211, h212, h220, h221, h222] at htot hm1 hm2 hm3
  have eq1 : 2 * t.x1 (2,0,0) + t.x1 (1,0,1) + t.x1 (1,1,0) = 2 := by omega
  have eq2 : 2 * t.x1 (0,2,0) + t.x1 (0,1,1) + t.x1 (1,1,0) = 2 := by omega
  have eq3 : 2 * t.x1 (0,0,2) + t.x1 (0,1,1) + t.x1 (1,0,1) = 2 := by omega
  have b200 := hle (2,0,0)
  have b020 := hle (0,2,0)
  have b002 := hle (0,0,2)
  have b011 := hle (0,1,1)
  have b101 := hle (1,0,1)
  have b110 := hle (1,1,0)
  have hcase : t.x1 (2,0,0) = 1 ∨ t.x1 (2,0,0) = 0 := by omega
  rcases hcase with h200 | h200
  · have h101 : t.x1 (1,0,1) = 0 := by omega
    have h110 : t.x1 (1,1,0) = 0 := by omega
    have h011 : t.x1 (0,1,1) = 0 := by omega
    have h020 : t.x1 (0,2,0) = 1 := by omega
    have h002 : t.x1 (0,0,2) = 1 := by omega
    left
    exact cell_eq_table t tableS
      h000 h001 h002 h010 h011 h012 h020 h021 h022
      h100 h101 h102 h110 h111 h112 h120 h121 h122
      h200 h201 h202 h210 h211 h212 h220 h221 h222
      (fun c => (hmarg c).symm)
  · have h101 : t.x1 (1,0,1) = 1 := by omega
    have h110 : t.x1 (1,1,0) = 1 := by omega
    have h020 : t.x1 (0,2,0) = 0 := by omega
    have h011 : t.x1 (0,1,1) = 1 := by omega
    have h002 : t.x1 (0,0,2) = 0 := by omega
    right
    exact cell_eq_table t tableT
      h000 h001 h002 h010 h011 h012 h020 h021 h022
      h100 h101 h102 h110 h111 h112 h120 h121 h122
      h200 h201 h202 h210 h211 h212 h220 h221 h222
      (fun c => by rw [← hmarg c, tableS_respMarginal, tableT_respMarginal])

/-! ## Disproof of Conjecture 2 and Conjecture 3 -/

/-- The L1 distance between `tableS` and `tableT` is 6 (a degree-3 move). -/
theorem tableS_tableT_l1_eq_6 :
    sumNat (fun c => Int.natAbs ((tableT.x1 c : Int) - (tableS.x1 c : Int))) = 6 := by
  decide

/-- No move in B_{Lambda(A_1 ⊗ A_2 ⊗ A_3)} can move `tableS` to any other table. -/
theorem validStep_from_S_eq_S {t2 : LogisticTable}
    (hstep : ValidStep InBLambda tableS t2) : t2 = tableS := by
  have hfib : InSameFiber tableS t2 := validStep_inBLambda_preserves_fiber hstep
  rcases fiber_exact t2 hfib with rfl | rfl
  · rfl
  · rcases hstep with ⟨z, hz, hx1, _⟩
    have hz_eq : ∀ c, z c = (tableT.x1 c : Int) - (tableS.x1 c : Int) := by
      intro c; have := hx1 c; omega
    have h6 : sumNat (fun c => Int.natAbs (z c)) = 6 := by
      have hfun : (fun c => Int.natAbs (z c)) =
          (fun c => Int.natAbs ((tableT.x1 c : Int) - (tableS.x1 c : Int))) := by
        funext c; rw [hz_eq c]
      rw [hfun]
      exact tableS_tableT_l1_eq_6
    have h4 : sumNat (fun c => Int.natAbs (z c)) ≤ 4 := inBLambda_l1_le_4 hz
    omega

/-- `tableS` is an isolated vertex in the fiber graph under B_{Lambda(A_1 ⊗ A_2 ⊗ A_3)}. -/
theorem reachable_from_S_eq_S {t : LogisticTable}
    (hr : Reachable InBLambda tableS t) : t = tableS := by
  have aux : ∀ t0 t1, Reachable InBLambda t0 t1 → t0 = tableS → t1 = tableS := by
    intro t0 t1 h
    induction h with
    | refl _ => intro heq; exact heq
    | step hstep _ ih =>
      intro heq
      subst heq
      exact ih (validStep_from_S_eq_S hstep)
  exact aux tableS t hr rfl

/-- Main Theorem 1: Disproof of Conjecture 2 of Yoshida (2010)
    (Conjecture 1 of Hara-Takemura-Yoshida 2010).
    There exists a fiber of the 3-covariate logistic regression model Lambda(A_1 ⊗ A_2 ⊗ A_3)
    with strictly positive response marginals that is NOT connected by B_{Lambda(A_1 ⊗ A_2 ⊗ A_3)}. -/
theorem conjecture2_disproved :
    ∃ t0 : LogisticTable, HasPositiveResponseMarginals t0 ∧ ¬ FiberConnected InBLambda t0 := by
  refine ⟨tableS, tableS_pos_marginals, ?_⟩
  intro hconn
  have hreach : Reachable InBLambda tableS tableT :=
    hconn tableS tableT
      ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
      tableS_tableT_same_fiber
  exact tableS_ne_tableT (reachable_from_S_eq_S hreach).symm

/-- Main Theorem 2: Disproof of Conjecture 3 of Yoshida (2010)
    (Conjecture 2 of Hara-Takemura-Yoshida 2010).
    The same positive-margin fiber is NOT connected by the unit-difference subset of
    B_{Lambda(A_1 ⊗ A_2 ⊗ A_3)}. -/
theorem conjecture3_disproved :
    ∃ t0 : LogisticTable, HasPositiveResponseMarginals t0 ∧ ¬ FiberConnected InBLambdaUnit t0 := by
  refine ⟨tableS, tableS_pos_marginals, ?_⟩
  intro hconn
  have hreachU : Reachable InBLambdaUnit tableS tableT :=
    hconn tableS tableT
      ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
      tableS_tableT_same_fiber
  have hreach : Reachable InBLambda tableS tableT :=
    reachable_mono inBLambdaUnit_subset hreachU
  exact tableS_ne_tableT (reachable_from_S_eq_S hreach).symm

/-! ## Structural Explanation: Connectivity in Poisson Regression (Without Upper Bounds) -/

/-- Intermediate Poisson table obtained from `tableS.x1` by the degree-2 move
    (2,0,0) + (0,2,0) -> 2 * (1,1,0), which puts count 2 at cell (1,1,0). -/
def poissonMid : Cell → Nat :=
  fun c =>
    if c = (1,1,0) then 2
    else if c = (2,0,0) || c = (0,2,0) then 0
    else tableS.x1 c

/-- In the Poisson regression fiber (no upper bound n_j = 1), `tableS.x1` reaches `tableT.x1`
    in exactly 2 valid nonnegative degree-2 moves from B_{A_1 ⊗ A_2 ⊗ A_3}. -/
theorem poisson_connected_in_two_steps :
    ∃ z1 z2 : Cell → Int,
      InBLambda z1 ∧ InBLambda z2 ∧
      (∀ c : Cell, (poissonMid c : Int) = (tableS.x1 c : Int) + z1 c) ∧
      (∀ c : Cell, (tableT.x1 c : Int) = (poissonMid c : Int) + z2 c) := by
  refine ⟨deg2MoveVec (1,1,0) (2,0,0) (0,2,0) (1,1,0),
          deg2MoveVec (1,0,1) (1,1,0) (0,0,2) (0,1,1),
          ?_, ?_, ?_, ?_⟩
  · refine ⟨(1,1,0), (2,0,0), (0,2,0), (1,1,0), ?_, Or.inl rfl⟩
    exact ⟨by decide, by decide, by decide⟩
  · refine ⟨(1,0,1), (1,1,0), (0,0,2), (0,1,1), ?_, Or.inl rfl⟩
    exact ⟨by decide, by decide, by decide⟩
  · rintro ⟨a, b, c⟩
    rcases fin3_eq a with rfl | rfl | rfl <;>
    rcases fin3_eq b with rfl | rfl | rfl <;>
    rcases fin3_eq c with rfl | rfl | rfl <;>
    decide
  · rintro ⟨a, b, c⟩
    rcases fin3_eq a with rfl | rfl | rfl <;>
    rcases fin3_eq b with rfl | rfl | rfl <;>
    rcases fin3_eq c with rfl | rfl | rfl <;>
    decide

#print axioms conjecture2_disproved
#print axioms conjecture3_disproved
#print axioms fiber_exact
#print axioms poisson_connected_in_two_steps

end YoshidaConj2And3
