/-
  Problem 4 of Shaoshi Chen and Manuel Kauers,
  "Some Open Problems related to Creative Telescoping" (arXiv:1609.03768, 2016/2017):
  "Derive bounds for the bit size of telescopers for hyperexponential terms."

  This standalone, Init-only Lean 4 formalization proves explicit, non-asymptotic
  order-degree-height and bit-size bounds for telescopers of general bivariate
  hyperexponential terms
      h(x, y) = c_0(x, y) * exp(a(x, y) / b(x, y)) * prod_{l=1}^L c_l(x, y)^{e_l / m}
  over Z[x, y], via exact polynomial derivative height bounds, an unconditional
  algebraic certificate non-vanishing theorem, and a constructive Weighted Siegel's
  Lemma over Z proved from scratch by the pigeonhole principle.
-/

namespace HyperExpBitSize

/-! ==========================================================================
    SECTION 1: Finite Sums, Pigeonhole Principle, and Weighted Siegel's Lemma
    ========================================================================== -/

/-- Finite sum of integers over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Finite sum of natural numbers over `Fin n`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Int.add_mul]

theorem finSum_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, finSum, Int.add_zero]
    exact finSum_congr (fun _ => rfl)
  | succ b ih =>
    simp only [Nat.add_succ, finSum]
    change finSum (a + b) (fun i => f i.castSucc) + f ⟨a + b, _⟩ = _
    rw [ih (fun i => f i.castSucc)]
    have h1 : finSum a (fun i => f (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)) =
              finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) :=
      finSum_congr (fun _ => rfl)
    have h2 : finSum b (fun j => f (Fin.castSucc ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) =
              finSum b (fun i => f ⟨a + i.castSucc.val, Nat.add_lt_add_left i.castSucc.isLt a⟩) :=
      finSum_congr (fun _ => rfl)
    rw [h1, h2, Int.add_assoc]

theorem finSumNat_le_sum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat n f ≤ finSumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSumNat_const (n c : Nat) : finSumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih, Nat.succ_mul]

theorem finSum_natAbs_le (n : Nat) (f : Fin n → Int) :
    (finSum n f).natAbs ≤ finSumNat n (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [finSum, finSumNat]
  | succ n ih =>
    simp only [finSum, finSumNat]
    have h1 := Int.natAbs_add_le (finSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)
    exact Nat.le_trans h1 (Nat.add_le_add_right (ih (fun i => f i.castSucc)) _)

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ i : Fin n, i ≠ k → f i = 0) :
    finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have hz : finSum n (fun i => f i.castSucc) = 0 := by
        rw [← finSum_zero n]
        apply finSum_congr
        intro i
        apply h i.castSucc
        intro heq
        have := congrArg Fin.val heq
        exact Nat.ne_of_lt i.isLt this
      rw [hz, Int.zero_add]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply h
        intro heq
        exact hk (congrArg Fin.val heq).symm
      rw [hlast, Int.add_zero]
      exact ih ⟨k.val, hlt⟩ (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq
        apply hi
        exact Fin.ext (by have := congrArg Fin.val heq; simpa using this))

/-- Positive part of an integer as a `Nat`. -/
def posPart (x : Int) : Nat := if 0 ≤ x then x.natAbs else 0

/-- Negative part of an integer as a `Nat`. -/
def negPart (x : Int) : Nat := if 0 ≤ x then 0 else x.natAbs

theorem posPart_add_negPart (x : Int) : posPart x + negPart x = x.natAbs := by
  unfold posPart negPart
  split <;> omega

theorem neg_negPart_le_mul_le_posPart (m : Int) (z H : Nat) (hz : z ≤ H) :
    -((H * negPart m : Nat) : Int) ≤ m * (z : Int) ∧
    m * (z : Int) ≤ ((H * posPart m : Nat) : Int) := by
  unfold posPart negPart
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte, Nat.mul_zero, Int.ofNat_zero, Int.neg_zero]
    have hmeq : m = (m.natAbs : Int) := (Int.natAbs_of_nonneg hm).symm
    rw [hmeq]
    constructor
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · have hle : m.natAbs * z ≤ H * m.natAbs := by
        rw [Nat.mul_comm H m.natAbs]
        exact Nat.mul_le_mul_left m.natAbs hz
      exact Int.ofNat_le.mpr hle
  · simp only [hm, ↓reduceIte, Nat.mul_zero, Int.ofNat_zero]
    have hmeq : m = -((m.natAbs : Int)) := by omega
    rw [hmeq]
    have hna : (-((m.natAbs : Int))).natAbs = m.natAbs := by omega
    rw [hna]
    constructor
    · have hle : m.natAbs * z ≤ H * m.natAbs := by
        rw [Nat.mul_comm H m.natAbs]
        exact Nat.mul_le_mul_left m.natAbs hz
      have hle' : ((m.natAbs * z : Nat) : Int) ≤ ((H * m.natAbs : Nat) : Int) :=
        Int.ofNat_le.mpr hle
      rw [Int.neg_mul]
      have : ((m.natAbs : Int) * (z : Int)) = ((m.natAbs * z : Nat) : Int) := rfl
      omega
    · rw [Int.neg_mul]
      have : 0 ≤ (m.natAbs : Int) * (z : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      omega

theorem finSum_box_bounds {n : Nat} (row : Fin n → Int) (z : Fin n → Nat)
    (H : Fin n → Nat) (hz : ∀ j, z j ≤ H j) :
    -((finSumNat n (fun j => H j * negPart (row j)) : Nat) : Int) ≤
      finSum n (fun j => row j * (z j : Int)) ∧
    finSum n (fun j => row j * (z j : Int)) ≤
      ((finSumNat n (fun j => H j * posPart (row j)) : Nat) : Int) := by
  induction n with
  | zero =>
    simp [finSum, finSumNat]
  | succ n ih =>
    simp only [finSum, finSumNat]
    have h1 := ih (fun i => row i.castSucc) (fun i => z i.castSucc)
                  (fun i => H i.castSucc) (fun i => hz i.castSucc)
    have h2 := neg_negPart_le_mul_le_posPart
                  (row ⟨n, Nat.lt_succ_self n⟩)
                  (z ⟨n, Nat.lt_succ_self n⟩)
                  (H ⟨n, Nat.lt_succ_self n⟩)
                  (hz ⟨n, Nat.lt_succ_self n⟩)
    omega

/-- Pigeonhole principle on `Fin`. -/
theorem pigeonhole {A B : Nat} (f : Fin A → Fin B) (h : B < A) :
    ∃ x y : Fin A, x ≠ y ∧ f x = f y := by
  induction B generalizing A with
  | zero =>
    exact Fin.elim0 (f ⟨0, h⟩)
  | succ B ih =>
    cases A with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ A =>
      by_cases hhit : ∃ x y : Fin (A + 1), x ≠ y ∧ f x = ⟨B, Nat.lt_succ_self B⟩ ∧ f y = ⟨B, Nat.lt_succ_self B⟩
      · obtain ⟨x, y, hne, hx, hy⟩ := hhit
        exact ⟨x, y, hne, hx.trans hy.symm⟩
      · -- At most one element maps to B.
        by_cases hex : ∃ k : Fin (A + 1), f k = ⟨B, Nat.lt_succ_self B⟩
        · obtain ⟨k, hk⟩ := hex
          -- Map Fin A -> Fin (A + 1) skipping k
          let skip : Fin A → Fin (A + 1) := fun i =>
            if hlt : i.val < k.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
          have hskip_ne : ∀ i : Fin A, skip i ≠ k := by
            intro i heq
            dsimp [skip] at heq
            split at heq
            · rename_i hlt
              have hval : i.val = k.val := congrArg Fin.val heq
              exact Nat.ne_of_lt hlt hval
            · rename_i hge
              have hval : i.val + 1 = k.val := congrArg Fin.val heq
              omega
          have hskip_inj : ∀ i j : Fin A, skip i = skip j → i = j := by
            intro i j heq
            dsimp [skip] at heq
            split at heq <;> split at heq
            · have hval := congrArg Fin.val heq
              exact Fin.ext hval
            · have hval : i.val = j.val + 1 := congrArg Fin.val heq; omega
            · have hval : i.val + 1 = j.val := congrArg Fin.val heq; omega
            · have hval : i.val + 1 = j.val + 1 := congrArg Fin.val heq
              exact Fin.ext (by omega)
          let g : Fin A → Fin B := fun i =>
            ⟨(f (skip i)).val, by
              have hlt := (f (skip i)).isLt
              have hne : (f (skip i)).val ≠ B := by
                intro heq
                have hf : f (skip i) = ⟨B, Nat.lt_succ_self B⟩ := Fin.ext heq
                exact hhit ⟨skip i, k, hskip_ne i, hf, hk⟩
              omega⟩
          have hBA : B < A := Nat.lt_of_succ_lt_succ h
          obtain ⟨i, j, hij, hfg⟩ := ih g hBA
          refine ⟨skip i, skip j, fun heq => hij (hskip_inj i j heq), ?_⟩
          have hval := congrArg Fin.val hfg
          exact Fin.ext hval
        · -- No element maps to B, restrict f to Fin A -> Fin B
          let g : Fin A → Fin B := fun i =>
            ⟨(f i.castSucc).val, by
              have hlt := (f i.castSucc).isLt
              have hne : (f i.castSucc).val ≠ B := by
                intro heq
                exact hex ⟨i.castSucc, Fin.ext heq⟩
              omega⟩
          have hBA : B < A := Nat.lt_of_succ_lt_succ h
          obtain ⟨i, j, hij, hfg⟩ := ih g hBA
          refine ⟨i.castSucc, j.castSucc, fun heq => hij (Fin.ext (by have := congrArg Fin.val heq; simpa using this)), ?_⟩
          have hval := congrArg Fin.val hfg
          exact Fin.ext hval

/-- Mixed-radix encoding of `Fin n → Fin base` into `Fin (base ^ n)`. -/
def encodeVec (base : Nat) : (n : Nat) → (Fin n → Fin base) → Fin (base ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, v =>
    let rest := encodeVec base n (fun i => v i.castSucc)
    let last := v ⟨n, Nat.lt_succ_self n⟩
    ⟨rest.val * base + last.val, by
      rw [Nat.pow_succ]
      have h1 : rest.val * base + last.val < rest.val * base + base :=
        Nat.add_lt_add_left last.isLt _
      have h2 : rest.val * base + base = (rest.val + 1) * base := by
        rw [Nat.succ_mul]
      have h3 : (rest.val + 1) * base ≤ base ^ n * base :=
        Nat.mul_le_mul_right base rest.isLt
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

/-- Mixed-radix decoding from `Fin (base ^ n)` to `Fin n → Fin base`. -/
def decodeVec (base : Nat) (hbase : 0 < base) : (n : Nat) → Fin (base ^ n) → (Fin n → Fin base)
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i =>
    if hlt : i.val < n then
      decodeVec base hbase n ⟨x.val / base, by
        have hx : x.val < base ^ n * base := by
          simpa [Nat.pow_succ] using x.isLt
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm (base ^ n) base ▸ hx)⟩ ⟨i.val, hlt⟩
    else
      ⟨x.val % base, Nat.mod_lt x.val hbase⟩

theorem encodeVec_inj (base : Nat) (n : Nat) (u v : Fin n → Fin base)
    (h : encodeVec base n u = encodeVec base n v) : u = v := by
  induction n with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ n ih =>
    have hval : (encodeVec base (n + 1) u).val = (encodeVec base (n + 1) v).val :=
      congrArg Fin.val h
    simp only [encodeVec] at hval
    have hu := (u ⟨n, Nat.lt_succ_self n⟩).isLt
    have hv := (v ⟨n, Nat.lt_succ_self n⟩).isLt
    have hbase : 0 < base := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
    have hlast : (u ⟨n, Nat.lt_succ_self n⟩).val = (v ⟨n, Nat.lt_succ_self n⟩).val := by
      have h1 := congrArg (· % base) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h1
      rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
      exact h1
    have hrest : (encodeVec base n (fun i => u i.castSucc)).val =
                 (encodeVec base n (fun i => v i.castSucc)).val := by
      have h2 := congrArg (· / base) hval
      rw [Nat.mul_comm _ base, Nat.mul_comm _ base] at h2
      rw [Nat.mul_add_div hbase, Nat.mul_add_div hbase] at h2
      rw [Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.add_zero] at h2
      exact h2
    have hprev := ih (fun i => u i.castSucc) (fun i => v i.castSucc) (Fin.ext hrest)
    funext i
    by_cases hi : i.val < n
    · have := congrFun hprev ⟨i.val, hi⟩
      exact this
    · have hival : i.val = n := by
        have := i.isLt
        omega
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hival
      rw [heq]
      exact Fin.ext hlast

theorem encodeVec_decodeVec (base : Nat) (hbase : 0 < base) (n : Nat) (x : Fin (base ^ n)) :
    encodeVec base n (decodeVec base hbase n x) = x := by
  induction n with
  | zero =>
    apply Fin.ext
    have hx := x.isLt
    simp only [Nat.pow_zero] at hx
    simp only [encodeVec]
    omega
  | succ n ih =>
    apply Fin.ext
    simp only [encodeVec]
    have h1 : (fun i : Fin n => decodeVec base hbase (n + 1) x i.castSucc) =
              decodeVec base hbase n ⟨x.val / base, by
                have hx : x.val < base ^ n * base := by
                  simpa [Nat.pow_succ] using x.isLt
                exact Nat.div_lt_of_lt_mul (Nat.mul_comm (base ^ n) base ▸ hx)⟩ := by
      funext i
      simp [decodeVec, i.isLt]
    rw [h1, ih]
    have h2 : decodeVec base hbase (n + 1) x ⟨n, Nat.lt_succ_self n⟩ =
              ⟨x.val % base, Nat.mod_lt x.val hbase⟩ := by
      simp [decodeVec]
    rw [h2]
    exact (Nat.div_add_mod' x.val base)

/-- **Weighted Siegel's Lemma** (exact integer form, proved from scratch via pigeonhole):
    For any integer matrix `M` with `E` rows and `V_P + V_Q` columns whose row-wise
    L1-norms on the two column blocks are bounded by `R_P` and `R_Q`, and any box
    bounds `H_P, H_Q` satisfying `(H_P * R_P + H_Q * R_Q + 1)^E < (H_P + 1)^V_P * (H_Q + 1)^V_Q`,
    there exists a nonzero integer kernel vector `z` with `|z_j| ≤ H_P` on the first
    block and `|z_j| ≤ H_Q` on the second block. -/
theorem weighted_siegel_lemma {E V_P V_Q : Nat}
    (M : Fin E → Fin (V_P + V_Q) → Int)
    (R_P R_Q H_P H_Q : Nat)
    (hRP : ∀ i : Fin E,
      finSumNat V_P (fun j => (M i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs) ≤ R_P)
    (hRQ : ∀ i : Fin E,
      finSumNat V_Q (fun j => (M i ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs) ≤ R_Q)
    (hBox : (H_P * R_P + H_Q * R_Q + 1) ^ E < (H_P + 1) ^ V_P * (H_Q + 1) ^ V_Q) :
    ∃ z : Fin (V_P + V_Q) → Int,
      (∀ i : Fin E, finSum (V_P + V_Q) (fun j => M i j * z j) = 0) ∧
      (∃ j : Fin (V_P + V_Q), z j ≠ 0) ∧
      (∀ j : Fin V_P, (z ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs ≤ H_P) ∧
      (∀ j : Fin V_Q, (z ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs ≤ H_Q) := by
  let A := (H_P + 1) ^ V_P * (H_Q + 1) ^ V_Q
  let outBase := H_P * R_P + H_Q * R_Q + 1
  let B := outBase ^ E
  have hQP_pos : 0 < (H_Q + 1) ^ V_Q := Nat.pow_pos (Nat.succ_pos H_Q)
  have hHP_pos : 0 < H_P + 1 := Nat.succ_pos H_P
  have hHQ_pos : 0 < H_Q + 1 := Nat.succ_pos H_Q
  -- Decode an index `idx : Fin A` into a pair `(vP, vQ)` of lattice vectors
  let toVec : Fin A → Fin (V_P + V_Q) → Nat := fun idx j =>
    let idxP : Fin ((H_P + 1) ^ V_P) :=
      ⟨idx.val / (H_Q + 1) ^ V_Q, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ idx.isLt)⟩
    let idxQ : Fin ((H_Q + 1) ^ V_Q) :=
      ⟨idx.val % (H_Q + 1) ^ V_Q, Nat.mod_lt idx.val hQP_pos⟩
    if hj : j.val < V_P then
      (decodeVec (H_P + 1) hHP_pos V_P idxP ⟨j.val, hj⟩).val
    else
      (decodeVec (H_Q + 1) hHQ_pos V_Q idxQ ⟨j.val - V_P, by omega⟩).val
  have htoVec_bound : ∀ (idx : Fin A) (j : Fin (V_P + V_Q)),
      toVec idx j ≤ (if j.val < V_P then H_P else H_Q) := by
    intro idx j
    dsimp [toVec]
    split
    · rename_i hj
      have hlt := (decodeVec (H_P + 1) hHP_pos V_P
        ⟨idx.val / (H_Q + 1) ^ V_Q, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ idx.isLt)⟩
        ⟨j.val, hj⟩).isLt
      omega
    · rename_i hj
      have hlt := (decodeVec (H_Q + 1) hHQ_pos V_Q
        ⟨idx.val % (H_Q + 1) ^ V_Q, Nat.mod_lt idx.val hQP_pos⟩
        ⟨j.val - V_P, by omega⟩).isLt
      omega
  -- Row-wise offset `negSum i`
  let Hvec : Fin (V_P + V_Q) → Nat := fun j => if j.val < V_P then H_P else H_Q
  let negSum : Fin E → Nat := fun i =>
    finSumNat (V_P + V_Q) (fun j => Hvec j * negPart (M i j))
  let posSum : Fin E → Nat := fun i =>
    finSumNat (V_P + V_Q) (fun j => Hvec j * posPart (M i j))
  have hSum_le : ∀ i : Fin E, posSum i + negSum i ≤ H_P * R_P + H_Q * R_Q := by
    intro i
    -- Prove posSum + negSum = sum Hvec j * |M i j|
    have hcomb : ∀ n (r : Fin n → Int) (h : Fin n → Nat),
        finSumNat n (fun j => h j * posPart (r j)) +
        finSumNat n (fun j => h j * negPart (r j)) =
        finSumNat n (fun j => h j * (r j).natAbs) := by
      intro n r h
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [finSumNat]
        have h1 := ih (fun j => r j.castSucc) (fun j => h j.castSucc)
        have h2 : h ⟨n, Nat.lt_succ_self n⟩ * posPart (r ⟨n, Nat.lt_succ_self n⟩) +
                  h ⟨n, Nat.lt_succ_self n⟩ * negPart (r ⟨n, Nat.lt_succ_self n⟩) =
                  h ⟨n, Nat.lt_succ_self n⟩ * (r ⟨n, Nat.lt_succ_self n⟩).natAbs := by
          rw [← Nat.mul_add, posPart_add_negPart]
        omega
    rw [hcomb (V_P + V_Q) (M i) Hvec]
    -- Split finSumNat (V_P + V_Q)
    have hsplit : ∀ a b (f : Fin (a + b) → Nat),
        finSumNat (a + b) f =
        finSumNat a (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right a b)⟩) +
        finSumNat b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
      intro a b f
      induction b with
      | zero =>
        simp only [Nat.add_zero, finSumNat, Nat.add_zero]
        exact finSumNat_congr (fun _ => rfl)
      | succ b ih =>
        simp only [Nat.add_succ, finSumNat]
        change finSumNat (a + b) (fun j => f j.castSucc) + f ⟨a + b, _⟩ = _
        rw [ih (fun j => f j.castSucc)]
        have h1 : finSumNat a (fun j => f (Fin.castSucc ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right a b)⟩)) =
                  finSumNat a (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right a (b + 1))⟩) :=
          finSumNat_congr (fun _ => rfl)
        have h2 : finSumNat b (fun j => f (Fin.castSucc ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) =
                  finSumNat b (fun i => f ⟨a + i.castSucc.val, Nat.add_lt_add_left i.castSucc.isLt a⟩) :=
          finSumNat_congr (fun _ => rfl)
        rw [h1, h2, Nat.add_assoc]
    rw [hsplit V_P V_Q]
    have hP_eq : finSumNat V_P (fun j => Hvec ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩ *
                   (M i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs) =
                 H_P * finSumNat V_P (fun j => (M i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs) := by
      have hmul : ∀ n c (f : Fin n → Nat), finSumNat n (fun j => c * f j) = c * finSumNat n f := by
        intro n c f
        induction n with
        | zero => simp [finSumNat]
        | succ n ih => simp only [finSumNat]; rw [ih, Nat.mul_add]
      rw [← hmul]
      exact finSumNat_congr (fun j => by simp [Hvec, j.isLt])
    have hQ_eq : finSumNat V_Q (fun j => Hvec ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩ *
                   (M i ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs) =
                 H_Q * finSumNat V_Q (fun j => (M i ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs) := by
      have hmul : ∀ n c (f : Fin n → Nat), finSumNat n (fun j => c * f j) = c * finSumNat n f := by
        intro n c f
        induction n with
        | zero => simp [finSumNat]
        | succ n ih => simp only [finSumNat]; rw [ih, Nat.mul_add]
      rw [← hmul]
      exact finSumNat_congr (fun j => by
        have hnot : ¬ (V_P + j.val < V_P) := by omega
        simp [Hvec, hnot])
    rw [hP_eq, hQ_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left H_P (hRP i)) (Nat.mul_le_mul_left H_Q (hRQ i))
  -- Map `Fin A → Fin B` by encoding `(M * toVec idx)_i + negSum i`
  let mapRow : Fin A → Fin E → Fin outBase := fun idx i =>
    let val : Int := finSum (V_P + V_Q) (fun j => M i j * (toVec idx j : Int)) + (negSum i : Int)
    ⟨val.toNat, by
      have hb := finSum_box_bounds (M i) (toVec idx) Hvec (htoVec_bound idx)
      have hs := hSum_le i
      dsimp [val, outBase, posSum, negSum] at *
      omega⟩
  let phi : Fin A → Fin B := fun idx => encodeVec outBase E (mapRow idx)
  obtain ⟨x, y, hxy, hphi⟩ := pigeonhole phi hBox
  have hrow_eq : mapRow x = mapRow y := encodeVec_inj outBase E (mapRow x) (mapRow y) hphi
  -- Define z = toVec x - toVec y
  let z : Fin (V_P + V_Q) → Int := fun j => (toVec x j : Int) - (toVec y j : Int)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · -- Kernel condition: M z = 0
    intro i
    have hi := congrArg Fin.val (congrFun hrow_eq i)
    have hbx := finSum_box_bounds (M i) (toVec x) Hvec (htoVec_bound x)
    have hby := finSum_box_bounds (M i) (toVec y) Hvec (htoVec_bound y)
    have hEqSum : finSum (V_P + V_Q) (fun j => M i j * (toVec x j : Int)) =
                  finSum (V_P + V_Q) (fun j => M i j * (toVec y j : Int)) := by
      dsimp [mapRow, negSum] at hi
      omega
    have hdiff : finSum (V_P + V_Q) (fun j => M i j * z j) =
                 finSum (V_P + V_Q) (fun j => M i j * (toVec x j : Int)) -
                 finSum (V_P + V_Q) (fun j => M i j * (toVec y j : Int)) := by
      rw [← finSum_sub]
      apply finSum_congr
      intro j
      dsimp [z]
      rw [Int.mul_sub]
    rw [hdiff, hEqSum, Int.sub_self]
  · -- Nonzero condition: since x ≠ y, toVec x ≠ toVec y
    by_cases hne : ∃ j : Fin (V_P + V_Q), z j ≠ 0
    · exact hne
    · exfalso
      apply hxy
      have hall : ∀ j : Fin (V_P + V_Q), toVec x j = toVec y j := by
        intro j
        have hz0 : z j = 0 := by
          by_cases h0 : z j = 0
          · exact h0
          · exact absurd ⟨j, h0⟩ hne
        dsimp [z] at hz0
        omega
      -- Recover idxP and idxQ equality
      let xP : Fin ((H_P + 1) ^ V_P) :=
        ⟨x.val / (H_Q + 1) ^ V_Q, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ x.isLt)⟩
      let yP : Fin ((H_P + 1) ^ V_P) :=
        ⟨y.val / (H_Q + 1) ^ V_Q, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ y.isLt)⟩
      let xQ : Fin ((H_Q + 1) ^ V_Q) :=
        ⟨x.val % (H_Q + 1) ^ V_Q, Nat.mod_lt x.val hQP_pos⟩
      let yQ : Fin ((H_Q + 1) ^ V_Q) :=
        ⟨y.val % (H_Q + 1) ^ V_Q, Nat.mod_lt y.val hQP_pos⟩
      have hPdec : decodeVec (H_P + 1) hHP_pos V_P xP = decodeVec (H_P + 1) hHP_pos V_P yP := by
        funext j
        have hj := hall ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩
        dsimp [toVec] at hj
        simp only [j.isLt, ↓reduceDIte] at hj
        exact Fin.ext hj
      have hQdec : decodeVec (H_Q + 1) hHQ_pos V_Q xQ = decodeVec (H_Q + 1) hHQ_pos V_Q yQ := by
        funext j
        have hj := hall ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩
        dsimp [toVec] at hj
        have hnot : ¬ (V_P + j.val < V_P) := by omega
        simp only [hnot, ↓reduceDIte] at hj
        have hsub : V_P + j.val - V_P = j.val := by omega
        have hj' : (decodeVec (H_Q + 1) hHQ_pos V_Q xQ j).val =
                   (decodeVec (H_Q + 1) hHQ_pos V_Q yQ j).val := by
          simpa [hsub] using hj
        exact Fin.ext hj'
      have hxPyP : xP = yP := by
        rw [← encodeVec_decodeVec (H_P + 1) hHP_pos V_P xP,
            ← encodeVec_decodeVec (H_P + 1) hHP_pos V_P yP, hPdec]
      have hxQyQ : xQ = yQ := by
        rw [← encodeVec_decodeVec (H_Q + 1) hHQ_pos V_Q xQ,
            ← encodeVec_decodeVec (H_Q + 1) hHQ_pos V_Q yQ, hQdec]
      apply Fin.ext
      have hdiv := congrArg Fin.val hxPyP
      have hmod := congrArg Fin.val hxQyQ
      dsimp [xP, yP, xQ, yQ] at hdiv hmod
      have hx_eq := (Nat.div_add_mod x.val ((H_Q + 1) ^ V_Q)).symm
      have hy_eq := (Nat.div_add_mod y.val ((H_Q + 1) ^ V_Q)).symm
      rw [hx_eq, hy_eq, hdiv, hmod]
  · -- Bound on first block
    intro j
    have hxj := htoVec_bound x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩
    have hyj := htoVec_bound y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩
    simp only [j.isLt, ↓reduceIte] at hxj hyj
    dsimp [z]
    omega
  · -- Bound on second block
    intro j
    have hnot : ¬ (V_P + j.val < V_P) := by omega
    have hxj := htoVec_bound x ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩
    have hyj := htoVec_bound y ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩
    simp only [hnot, ↓reduceIte] at hxj hyj
    dsimp [z]
    omega

/-- Bit length of a natural number: `0` has length `0`, and `n ≥ 1` has length `⌊log₂ n⌋ + 1`. -/
def bitLen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  unfold bitLen
  split
  · rename_i h; subst h; simp
  · rename_i h
    exact Nat.lt_log2_self

theorem two_pow_bitLen_sub_one_le {n : Nat} (hn : 1 ≤ n) : 2 ^ (bitLen n - 1) ≤ n := by
  unfold bitLen
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact Nat.log2_self_le hne

theorem bitLen_le_of_lt_pow {n b : Nat} (h : n < 2 ^ b) : bitLen n ≤ b := by
  unfold bitLen
  split
  · exact Nat.zero_le b
  · rename_i hne
    have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hne
    have h2 : 2 ^ Nat.log2 n < 2 ^ b := Nat.lt_of_le_of_lt h1 h
    have h3 : Nat.log2 n < b := by
      by_cases hge : b ≤ Nat.log2 n
      · exact absurd (Nat.pow_le_pow_right (by omega : 0 < 2) hge) (Nat.not_le_of_lt h2)
      · omega
    omega

/-- Explicit power-of-2 bit-size bound from Weighted Siegel's Lemma. -/
def siegelBitBound (E V_P V_Q R_P R_Q : Nat) : Nat :=
  let delta := V_P + V_Q - E
  let s := if R_Q = 0 then 0 else Nat.log2 (R_P / R_Q)
  let kMax := max (bitLen R_P) (bitLen R_Q)
  let num := E * (1 + kMax) - s * V_Q
  max 1 ((num + delta - 1) / delta)

theorem weighted_siegel_bitsize {E V_P V_Q : Nat}
    (M : Fin E → Fin (V_P + V_Q) → Int)
    (R_P R_Q : Nat)
    (hRP_pos : 1 ≤ R_P) (hRQ_pos : 1 ≤ R_Q)
    (hDelta : E < V_P + V_Q)
    (hRP : ∀ i : Fin E,
      finSumNat V_P (fun j => (M i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs) ≤ R_P)
    (hRQ : ∀ i : Fin E,
      finSumNat V_Q (fun j => (M i ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs) ≤ R_Q) :
    ∃ z : Fin (V_P + V_Q) → Int,
      (∀ i : Fin E, finSum (V_P + V_Q) (fun j => M i j * z j) = 0) ∧
      (∃ j : Fin (V_P + V_Q), z j ≠ 0) ∧
      (∀ j : Fin V_P,
        bitLen (z ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs ≤
        siegelBitBound E V_P V_Q R_P R_Q) := by
  let b := siegelBitBound E V_P V_Q R_P R_Q
  have hb_pos : 1 ≤ b := Nat.le_max_left 1 _
  let s := Nat.log2 (R_P / R_Q)
  let H_P := 2 ^ b - 1
  let H_Q := 2 ^ (b + s) - 1
  have h2b_pos : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
  have h2bs_pos : 1 ≤ 2 ^ (b + s) := Nat.pow_pos (by omega : 0 < 2)
  have hHP1 : H_P + 1 = 2 ^ b := Nat.sub_add_cancel h2b_pos
  have hHQ1 : H_Q + 1 = 2 ^ (b + s) := Nat.sub_add_cancel h2bs_pos
  -- Show 2^s * R_Q ≤ max R_P R_Q
  have h2sRQ : 2 ^ s * R_Q ≤ max R_P R_Q := by
    by_cases hq : R_P / R_Q = 0
    · have hs0 : s = 0 := by simp [s, hq]
      rw [hs0, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_max_right R_P R_Q
    · have h1 : 2 ^ s ≤ R_P / R_Q := Nat.log2_self_le hq
      have h2 : 2 ^ s * R_Q ≤ (R_P / R_Q) * R_Q := Nat.mul_le_mul_right R_Q h1
      have h3 : (R_P / R_Q) * R_Q ≤ R_P := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le R_P R_Q
      exact Nat.le_trans (Nat.le_trans h2 h3) (Nat.le_max_left R_P R_Q)
  -- Show H_P * R_P + H_Q * R_Q + 1 < 2 ^ (b + 1 + kMax)
  let kMax := max (bitLen R_P) (bitLen R_Q)
  have hMax_lt : max R_P R_Q < 2 ^ kMax := by
    by_cases hle : R_P ≤ R_Q
    · rw [Nat.max_eq_right hle]
      exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen R_Q)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
      exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen R_P)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hRow_lt : H_P * R_P + H_Q * R_Q + 1 < 2 ^ (b + 1 + kMax) := by
    have h1 : H_P * R_P + R_P = 2 ^ b * R_P := by
      have : (H_P + 1) * R_P = H_P * R_P + R_P := by rw [Nat.add_mul, Nat.one_mul]
      rw [← this, hHP1]
    have h2 : H_Q * R_Q + R_Q = 2 ^ (b + s) * R_Q := by
      have : (H_Q + 1) * R_Q = H_Q * R_Q + R_Q := by rw [Nat.add_mul, Nat.one_mul]
      rw [← this, hHQ1]
    have h3 : H_P * R_P + H_Q * R_Q + 1 < 2 ^ b * R_P + 2 ^ (b + s) * R_Q := by omega
    have h4 : 2 ^ (b + s) * R_Q = 2 ^ b * (2 ^ s * R_Q) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    have h5 : 2 ^ b * R_P + 2 ^ (b + s) * R_Q ≤ 2 ^ b * max R_P R_Q + 2 ^ b * max R_P R_Q := by
      rw [h4]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
                           (Nat.mul_le_mul_left _ h2sRQ)
    have h6 : 2 ^ b * max R_P R_Q + 2 ^ b * max R_P R_Q = 2 ^ (b + 1) * max R_P R_Q := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, Nat.two_mul]
    have h7 : 2 ^ (b + 1) * max R_P R_Q ≤ 2 ^ (b + 1) * 2 ^ kMax :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hMax_lt)
    have h8 : 2 ^ (b + 1) * 2 ^ kMax = 2 ^ (b + 1 + kMax) := (Nat.pow_add 2 (b + 1) kMax).symm
    exact Nat.lt_of_lt_of_le h3 (h8 ▸ Nat.le_trans (h6 ▸ h5) h7)
  -- Show box inequality holds!
  have hBox : (H_P * R_P + H_Q * R_Q + 1) ^ E < (H_P + 1) ^ V_P * (H_Q + 1) ^ V_Q := by
    rw [hHP1, hHQ1, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    by_cases hE0 : E = 0
    · subst hE0
      simp only [Nat.pow_zero]
      have hexp : 1 ≤ b * V_P + (b + s) * V_Q := by
        have hVpos : 1 ≤ V_P + V_Q := by omega
        have h1 : b * (V_P + V_Q) ≤ b * V_P + (b + s) * V_Q := by
          rw [Nat.mul_add, Nat.add_mul]
          omega
        have h2 : 1 ≤ b * (V_P + V_Q) := Nat.mul_le_mul hb_pos hVpos
        omega
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hexp)
    · have hE_pos : 0 < E := Nat.pos_of_ne_zero hE0
      have hPow1 : (H_P * R_P + H_Q * R_Q + 1) ^ E < (2 ^ (b + 1 + kMax)) ^ E :=
        Nat.pow_lt_pow_left hRow_lt hE0
      rw [← Nat.pow_mul] at hPow1
      -- Show (b + 1 + kMax) * E ≤ b * V_P + (b + s) * V_Q
      have hExp : (b + 1 + kMax) * E ≤ b * V_P + (b + s) * V_Q := by
        let delta := V_P + V_Q - E
        have hdelta_pos : 0 < delta := by omega
        have hRQ_ne : R_Q ≠ 0 := by omega
        have hb_ge : ((E * (1 + kMax) - s * V_Q) + delta - 1) / delta ≤ b := by
          dsimp [b, siegelBitBound]
          simp only [hRQ_ne, ↓reduceIte]
          exact Nat.le_max_right 1 _
        have hceil : E * (1 + kMax) - s * V_Q ≤ b * delta := by
          have h1 := Nat.mul_le_mul_right delta hb_ge
          have h2 : E * (1 + kMax) - s * V_Q ≤
              ((E * (1 + kMax) - s * V_Q) + delta - 1) / delta * delta := by
            have hmod := Nat.div_add_mod ((E * (1 + kMax) - s * V_Q) + delta - 1) delta
            have hmlt := Nat.mod_lt ((E * (1 + kMax) - s * V_Q) + delta - 1) hdelta_pos
            rw [Nat.mul_comm] at hmod
            omega
          exact Nat.le_trans h2 h1
        have hmul1 : (b + 1 + kMax) * E = b * E + E * (1 + kMax) := by
          rw [Nat.add_assoc b 1 kMax, Nat.add_mul, Nat.mul_comm (1 + kMax) E]
        have hmul2 : b * V_P + (b + s) * V_Q = b * (V_P + V_Q) + s * V_Q := by
          rw [Nat.add_mul, Nat.mul_add]; omega
        have hmul3 : b * (V_P + V_Q) = b * E + b * delta := by
          rw [← Nat.mul_add]
          congr 1; omega
        omega
      exact Nat.lt_of_lt_of_le hPow1 (Nat.pow_le_pow_right (by omega) hExp)
  obtain ⟨z, hker, hnz, hboundP, _⟩ := weighted_siegel_lemma M R_P R_Q H_P H_Q hRP hRQ hBox
  refine ⟨z, hker, hnz, ?_⟩
  intro j
  apply bitLen_le_of_lt_pow
  have hj := hboundP j
  dsimp [H_P, b] at hj
  have h2b : 1 ≤ 2 ^ siegelBitBound E V_P V_Q R_P R_Q := Nat.pow_pos (by omega : 0 < 2)
  omega

/-! ==========================================================================
    SECTION 2: Univariate & Bivariate Polynomials over Z
    ========================================================================== -/

/-- Univariate polynomials in `x` over `Z`, represented by coefficient sequences. -/
abbrev UnivPoly := Nat → Int

def upMul (p q : UnivPoly) : UnivPoly :=
  fun n => finSum (n + 1) (fun a => p a.val * q (n - a.val))

def upHasExactDeg (p : UnivPoly) (d : Nat) : Prop :=
  (∀ i, d < i → p i = 0) ∧ p d ≠ 0

theorem up_exists_exact_deg (p : UnivPoly) (D : Nat)
    (hdeg : ∀ i, D < i → p i = 0) (hnz : ∃ i, p i ≠ 0) :
    ∃ d, d ≤ D ∧ upHasExactDeg p d := by
  induction D with
  | zero =>
    obtain ⟨i, hi⟩ := hnz
    have hi0 : i = 0 := by
      by_cases h0 : i = 0
      · exact h0
      · exact absurd (hdeg i (by omega)) hi
    subst hi0
    exact ⟨0, Nat.le_refl 0, hdeg, hi⟩
  | succ D ih =>
    by_cases htop : p (D + 1) = 0
    · have hdeg' : ∀ i, D < i → p i = 0 := by
        intro i hi
        by_cases heq : i = D + 1
        · subst heq; exact htop
        · exact hdeg i (by omega)
      obtain ⟨d, hdle, hd⟩ := ih hdeg'
      exact ⟨d, Nat.le_trans hdle (Nat.le_succ D), hd⟩
    · exact ⟨D + 1, Nat.le_refl _, hdeg, htop⟩

theorem upMul_exact_deg {p q : UnivPoly} {d1 d2 : Nat}
    (hp : upHasExactDeg p d1) (hq : upHasExactDeg q d2) :
    upHasExactDeg (upMul p q) (d1 + d2) := by
  constructor
  · intro n hn
    unfold upMul
    rw [← finSum_zero (n + 1)]
    apply finSum_congr
    intro a
    by_cases ha : d1 < a.val
    · rw [hp.1 a.val ha, Int.zero_mul]
    · have hb : d2 < n - a.val := by omega
      rw [hq.1 (n - a.val) hb, Int.mul_zero]
  · unfold upMul
    have hsingle : finSum (d1 + d2 + 1) (fun a => p a.val * q (d1 + d2 - a.val)) =
                   p d1 * q (d1 + d2 - d1) := by
      apply finSum_single ⟨d1, by omega⟩
      intro a hne
      have hne' : a.val ≠ d1 := fun h => hne (Fin.ext h)
      by_cases ha : d1 < a.val
      · rw [hp.1 a.val ha, Int.zero_mul]
      · have hb : d2 < d1 + d2 - a.val := by omega
        rw [hq.1 (d1 + d2 - a.val) hb, Int.mul_zero]
    rw [hsingle]
    have hsub : d1 + d2 - d1 = d2 := by omega
    rw [hsub]
    exact Int.mul_ne_zero hp.2 hq.2

theorem upMul_ne_zero {p q : UnivPoly} {D1 D2 : Nat}
    (hpdeg : ∀ i, D1 < i → p i = 0) (hqdeg : ∀ i, D2 < i → q i = 0)
    (hp : ∃ i, p i ≠ 0) (hq : ∃ i, q i ≠ 0) :
    ∃ i, upMul p q i ≠ 0 := by
  obtain ⟨d1, _, hd1⟩ := up_exists_exact_deg p D1 hpdeg hp
  obtain ⟨d2, _, hd2⟩ := up_exists_exact_deg q D2 hqdeg hq
  exact ⟨d1 + d2, (upMul_exact_deg hd1 hd2).2⟩

/-- Bivariate polynomials in `x, y` over `Z`, represented by coefficient tables. -/
abbrev BivPoly := Nat → Nat → Int

def bpZero : BivPoly := fun _ _ => 0
def bpOne : BivPoly := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def bpAdd (p q : BivPoly) : BivPoly := fun i j => p i j + q i j
def bpSub (p q : BivPoly) : BivPoly := fun i j => p i j - q i j
def bpNeg (p : BivPoly) : BivPoly := fun i j => -p i j
def bpScale (c : Int) (p : BivPoly) : BivPoly := fun i j => c * p i j
def bpMul (p q : BivPoly) : BivPoly :=
  fun i j => finSum (i + 1) (fun a => finSum (j + 1) (fun b => p a.val b.val * q (i - a.val) (j - b.val)))
def bpPow (p : BivPoly) : Nat → BivPoly
  | 0 => bpOne
  | n + 1 => bpMul p (bpPow p n)
def bpDx (p : BivPoly) : BivPoly := fun i j => ((i + 1 : Nat) : Int) * p (i + 1) j
def bpDy (p : BivPoly) : BivPoly := fun i j => ((j + 1 : Nat) : Int) * p i (j + 1)
def bpShiftXY (u w : Nat) (p : BivPoly) : BivPoly :=
  fun i j => if u ≤ i ∧ w ≤ j then p (i - u) (j - w) else 0
def bpMonom (u w : Nat) : BivPoly :=
  fun i j => if i = u ∧ j = w then 1 else 0

def HasDegBound (p : BivPoly) (dx dy : Nat) : Prop :=
  ∀ i j, dx < i ∨ dy < j → p i j = 0

def HeightBound (p : BivPoly) (H : Nat) : Prop :=
  ∀ i j, (p i j).natAbs ≤ H

def IsNonZero (p : BivPoly) : Prop :=
  ∃ i j, p i j ≠ 0

def HasExactYDeg (p : BivPoly) (dx dy : Nat) : Prop :=
  HasDegBound p dx dy ∧ ∃ i, p i dy ≠ 0

-- Basic ring laws for `BivPoly`
theorem bpAdd_comm (p q : BivPoly) : bpAdd p q = bpAdd q p := by
  funext i j; exact Int.add_comm _ _

theorem bpAdd_assoc (p q r : BivPoly) : bpAdd (bpAdd p q) r = bpAdd p (bpAdd q r) := by
  funext i j; exact Int.add_assoc _ _ _

theorem bpAdd_zero (p : BivPoly) : bpAdd p bpZero = p := by
  funext i j; exact Int.add_zero _

theorem bpZero_add (p : BivPoly) : bpAdd bpZero p = p := by
  funext i j; exact Int.zero_add _

theorem bpMul_zero (p : BivPoly) : bpMul p bpZero = bpZero := by
  funext i j; simp only [bpMul, bpZero]
  refine Eq.trans ?_ (finSum_zero (i + 1))
  apply finSum_congr; intro a
  refine Eq.trans ?_ (finSum_zero (j + 1))
  apply finSum_congr; intro b; exact Int.mul_zero _

theorem bpZero_mul (p : BivPoly) : bpMul bpZero p = bpZero := by
  funext i j; simp only [bpMul, bpZero]
  refine Eq.trans ?_ (finSum_zero (i + 1))
  apply finSum_congr; intro a
  refine Eq.trans ?_ (finSum_zero (j + 1))
  apply finSum_congr; intro b; exact Int.zero_mul _

theorem bpMul_one (p : BivPoly) : bpMul p bpOne = p := by
  funext i j; simp only [bpMul, bpOne]
  have h1 : finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
      p a.val b.val * (if i - a.val = 0 ∧ j - b.val = 0 then 1 else 0))) =
      finSum (j + 1) (fun b => p i b.val * (if i - i = 0 ∧ j - b.val = 0 then 1 else 0)) := by
    apply finSum_single ⟨i, Nat.lt_succ_self i⟩
    intro a hne
    have hne' : a.val ≠ i := fun h => hne (Fin.ext h)
    have hgt : i - a.val ≠ 0 := by have := a.isLt; omega
    refine Eq.trans ?_ (finSum_zero (j + 1))
    apply finSum_congr; intro b; simp [hgt]
  rw [h1]
  have h2 : finSum (j + 1) (fun b => p i b.val * (if i - i = 0 ∧ j - b.val = 0 then 1 else 0)) =
            p i j * (if i - i = 0 ∧ j - j = 0 then 1 else 0) := by
    apply finSum_single ⟨j, Nat.lt_succ_self j⟩
    intro b hne
    have hne' : b.val ≠ j := fun h => hne (Fin.ext h)
    have hgt : j - b.val ≠ 0 := by have := b.isLt; omega
    simp [hgt]
  rw [h2]; simp

theorem bpMul_add_left (p q r : BivPoly) : bpMul p (bpAdd q r) = bpAdd (bpMul p q) (bpMul p r) := by
  funext i j; simp only [bpMul, bpAdd]
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro b
  exact Int.mul_add _ _ _

theorem bpMul_add_right (p q r : BivPoly) : bpMul (bpAdd p q) r = bpAdd (bpMul p r) (bpMul q r) := by
  funext i j; simp only [bpMul, bpAdd]
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro b
  exact Int.add_mul _ _ _

theorem bpMul_sub_left (p q r : BivPoly) : bpMul p (bpSub q r) = bpSub (bpMul p q) (bpMul p r) := by
  funext i j; simp only [bpMul, bpSub]
  rw [← finSum_sub]
  apply finSum_congr; intro a
  rw [← finSum_sub]
  apply finSum_congr; intro b
  exact Int.mul_sub _ _ _

theorem bpMul_sub_right (p q r : BivPoly) : bpMul (bpSub p q) r = bpSub (bpMul p r) (bpMul q r) := by
  funext i j; simp only [bpMul, bpSub]
  rw [← finSum_sub]
  apply finSum_congr; intro a
  rw [← finSum_sub]
  apply finSum_congr; intro b
  exact Int.sub_mul _ _ _

theorem bpScale_mul_left (c : Int) (p q : BivPoly) :
    bpMul (bpScale c p) q = bpScale c (bpMul p q) := by
  funext i j; simp only [bpMul, bpScale]
  rw [← finSum_mul_left]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]
  apply finSum_congr; intro b
  exact Int.mul_assoc _ _ _

theorem bpScale_mul_right (c : Int) (p q : BivPoly) :
    bpMul p (bpScale c q) = bpScale c (bpMul p q) := by
  funext i j; simp only [bpMul, bpScale]
  rw [← finSum_mul_left]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]
  apply finSum_congr; intro b
  rw [← Int.mul_assoc, Int.mul_comm (p a.val b.val) c, Int.mul_assoc]

/-- Reversing the order of summation in `finSum`. -/
theorem finSum_rev (n : Nat) (f : Fin n → Int) :
    finSum n (fun i => f ⟨n - 1 - i.val, by omega⟩) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Split off the first term of LHS and last term of RHS
    have hsplit_first : ∀ (m : Nat) (g : Fin (m + 1) → Int),
        finSum (m + 1) g = g ⟨0, Nat.succ_pos m⟩ + finSum m (fun i => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) := by
      intro m g
      induction m with
      | zero => simp [finSum]
      | succ m ihm =>
        change finSum (m + 1) (fun i => g i.castSucc) + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = _
        rw [ihm (fun i => g i.castSucc)]
        have hcongr : finSum m (fun i => g (Fin.castSucc ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)) =
                      finSum m (fun i => g ⟨i.castSucc.val + 1, Nat.add_lt_add_right i.castSucc.isLt 1⟩) :=
          finSum_congr (fun _ => rfl)
        have h0eq : g (Fin.castSucc ⟨0, Nat.succ_pos m⟩) = g ⟨0, Nat.succ_pos (m + 1)⟩ := rfl
        simp only [finSum]
        rw [hcongr, h0eq]
        omega
    rw [hsplit_first n (fun i => f ⟨n + 1 - 1 - i.val, by omega⟩)]
    simp only [finSum]
    have h0 : f ⟨n + 1 - 1 - 0, by omega⟩ = f ⟨n, Nat.lt_succ_self n⟩ := by
      congr 1
    rw [h0, Int.add_comm]
    congr 1
    have hrest : finSum n (fun i => f ⟨n + 1 - 1 - (i.val + 1), by omega⟩) =
                 finSum n (fun i => f (Fin.castSucc ⟨n - 1 - i.val, by omega⟩)) := by
      apply finSum_congr; intro i
      congr 1; apply Fin.ext; dsimp; omega
    rw [hrest, ih (fun i => f i.castSucc)]

theorem bpMul_comm (p q : BivPoly) : bpMul p q = bpMul q p := by
  funext i j; simp only [bpMul]
  rw [← finSum_rev (i + 1)]
  apply finSum_congr; intro a
  rw [← finSum_rev (j + 1)]
  apply finSum_congr; intro b
  dsimp only
  have ha : i - (i + 1 - 1 - a.val) = a.val := by have := a.isLt; omega
  have hb : j - (j + 1 - 1 - b.val) = b.val := by have := b.isLt; omega
  have ha' : i + 1 - 1 - a.val = i - a.val := by omega
  have hb' : j + 1 - 1 - b.val = j - b.val := by omega
  rw [ha, hb, ha', hb', Int.mul_comm]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

/-- Triple convolution associativity for `finSum`. -/
theorem finSum_conv_assoc (n : Nat) (f g h : Nat → Int) :
    finSum (n + 1) (fun a => finSum (a.val + 1) (fun b => f b.val * g (a.val - b.val)) * h (n - a.val)) =
    finSum (n + 1) (fun b => f b.val * finSum (n - b.val + 1) (fun c => g c.val * h (n - b.val - c.val))) := by
  -- Expand LHS into double sum over Fin (n+1) x Fin (n+1) with indicator b <= a
  have hL : finSum (n + 1) (fun a => finSum (a.val + 1) (fun b => f b.val * g (a.val - b.val)) * h (n - a.val)) =
            finSum (n + 1) (fun a => finSum (n + 1) (fun b => if b.val ≤ a.val then f b.val * g (a.val - b.val) * h (n - a.val) else 0)) := by
    apply finSum_congr; intro a
    rw [← finSum_mul_right]
    have hsplit : n + 1 = (a.val + 1) + (n - a.val) := by have := a.isLt; omega
    -- Prove by induction on k := n - a.val
    have hpad : ∀ (m k : Nat) (F : Nat → Int),
        finSum m (fun i => F i.val) = finSum (m + k) (fun i => if i.val < m then F i.val else 0) := by
      intro m k F
      induction k with
      | zero =>
        simp only [Nat.add_zero]
        apply finSum_congr; intro i; simp [i.isLt]
      | succ k ihk =>
        change _ = finSum (m + k) (fun i => if i.val < m then F i.val else 0) +
                   (if m + k < m then F (m + k) else 0)
        have hnot : ¬ (m + k < m) := by omega
        simp only [hnot, ↓reduceIte, Int.add_zero]
        exact ihk
    have h1 := hpad (a.val + 1) (n - a.val) (fun b => f b * g (a.val - b) * h (n - a.val))
    rw [h1]
    have htr : ∀ (N1 N2 : Nat) (heq : N1 = N2) (G : Nat → Int),
        finSum N1 (fun i => G i.val) = finSum N2 (fun i => G i.val) := by
      intro N1 N2 heq G; subst heq; rfl
    rw [htr ((a.val + 1) + (n - a.val)) (n + 1) hsplit.symm
        (fun b => if b < a.val + 1 then f b * g (a.val - b) * h (n - a.val) else 0)]
    apply finSum_congr; intro b
    by_cases hle : b.val ≤ a.val
    · have hlt : b.val < a.val + 1 := by omega
      simp [hle, hlt]
    · have hlt : ¬ (b.val < a.val + 1) := by omega
      simp [hle, hlt]
  rw [hL, finSum_swap]
  apply finSum_congr; intro b
  rw [← finSum_mul_left]
  have hshift : ∀ (B K : Nat) (G : Nat → Int),
      finSum (B + K) (fun a => if B ≤ a.val then G (a.val - B) else 0) =
      finSum K (fun c => G c.val) := by
    intro B K G
    rw [finSum_split B K]
    have hz : finSum B (fun i => if B ≤ i.val then G (i.val - B) else 0) = 0 := by
      refine Eq.trans ?_ (finSum_zero B)
      apply finSum_congr; intro i
      have hnot : ¬ (B ≤ i.val) := by have := i.isLt; omega
      simp [hnot]
    rw [hz, Int.zero_add]
    apply finSum_congr; intro c
    have hle : B ≤ B + c.val := Nat.le_add_right B c.val
    have hsub : B + c.val - B = c.val := by omega
    simp [hle, hsub]
  have hsplit : b.val + (n - b.val + 1) = n + 1 := by have := b.isLt; omega
  have htr : ∀ (N1 N2 : Nat) (heq : N1 = N2) (G : Nat → Int),
      finSum N1 (fun i => G i.val) = finSum N2 (fun i => G i.val) := by
    intro N1 N2 heq G; subst heq; rfl
  rw [htr (n + 1) (b.val + (n - b.val + 1)) hsplit.symm
      (fun a => if b.val ≤ a then f b.val * g (a - b.val) * h (n - a) else 0)]
  have h2 := hshift b.val (n - b.val + 1) (fun c => f b.val * (g c * h (n - b.val - c)))
  rw [← h2]
  apply finSum_congr; intro a
  by_cases hle : b.val ≤ a.val
  · simp only [hle, ↓reduceIte]
    have hsub : n - b.val - (a.val - b.val) = n - a.val := by omega
    rw [hsub, Int.mul_assoc]
  · simp [hle]

theorem bpMul_assoc (p q r : BivPoly) : bpMul (bpMul p q) r = bpMul p (bpMul q r) := by
  funext i j
  simp only [bpMul]
  -- Move inner sum over b out
  have hL : finSum (i + 1) (fun a => finSum (j + 1) (fun b =>
      finSum (a.val + 1) (fun a1 => finSum (b.val + 1) (fun b1 => p a1.val b1.val * q (a.val - a1.val) (b.val - b1.val))) *
      r (i - a.val) (j - b.val))) =
      finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
      finSum (j + 1) (fun b => finSum (b.val + 1) (fun b1 => p a1.val b1.val * q (a.val - a1.val) (b.val - b1.val)) *
      r (i - a.val) (j - b.val)))) := by
    apply finSum_congr; intro a
    have h1 : finSum (j + 1) (fun b =>
        finSum (a.val + 1) (fun a1 => finSum (b.val + 1) (fun b1 => p a1.val b1.val * q (a.val - a1.val) (b.val - b1.val))) *
        r (i - a.val) (j - b.val)) =
        finSum (j + 1) (fun b =>
        finSum (a.val + 1) (fun a1 => finSum (b.val + 1) (fun b1 => p a1.val b1.val * q (a.val - a1.val) (b.val - b1.val)) *
        r (i - a.val) (j - b.val))) := by
      apply finSum_congr; intro b
      rw [← finSum_mul_right]
    rw [h1, finSum_swap]
  rw [hL]
  -- Apply finSum_conv_assoc on the y-variable inside
  have hMid : finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
      finSum (j + 1) (fun b => finSum (b.val + 1) (fun b1 => p a1.val b1.val * q (a.val - a1.val) (b.val - b1.val)) *
      r (i - a.val) (j - b.val)))) =
      finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
      finSum (j + 1) (fun b1 => p a1.val b1.val *
      finSum (j - b1.val + 1) (fun b2 => q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))))) := by
    apply finSum_congr; intro a
    apply finSum_congr; intro a1
    exact finSum_conv_assoc j (fun b1 => p a1.val b1) (fun b2 => q (a.val - a1.val) b2) (fun b3 => r (i - a.val) b3)
  rw [hMid]
  -- Swap b1 to the outside of a and a1, then apply finSum_conv_assoc on x-variable
  have hSwap1 : finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
      finSum (j + 1) (fun b1 => p a1.val b1.val *
      finSum (j - b1.val + 1) (fun b2 => q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))))) =
      finSum (j + 1) (fun b1 => finSum (j - b1.val + 1) (fun b2 =>
      finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
      p a1.val b1.val * q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))))) := by
    -- Move b1 outside a1, then outside a
    have h1 : ∀ a : Fin (i + 1),
        finSum (a.val + 1) (fun a1 =>
          finSum (j + 1) (fun b1 => p a1.val b1.val *
            finSum (j - b1.val + 1) (fun b2 => q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val)))) =
        finSum (j + 1) (fun b1 =>
          finSum (a.val + 1) (fun a1 => p a1.val b1.val *
            finSum (j - b1.val + 1) (fun b2 => q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val)))) :=
      fun a => finSum_swap (a.val + 1) (j + 1) _
    rw [finSum_congr h1, finSum_swap]
    apply finSum_congr; intro b1
    have h2 : ∀ a : Fin (i + 1),
        finSum (a.val + 1) (fun a1 => p a1.val b1.val *
          finSum (j - b1.val + 1) (fun b2 => q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))) =
        finSum (j - b1.val + 1) (fun b2 =>
          finSum (a.val + 1) (fun a1 => p a1.val b1.val * q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))) := by
      intro a
      have h2a : finSum (a.val + 1) (fun a1 => p a1.val b1.val *
          finSum (j - b1.val + 1) (fun b2 => q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))) =
          finSum (a.val + 1) (fun a1 =>
          finSum (j - b1.val + 1) (fun b2 => p a1.val b1.val * q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))) := by
        apply finSum_congr; intro a1
        rw [← finSum_mul_left]
        apply finSum_congr; intro b2
        exact (Int.mul_assoc _ _ _).symm
      rw [h2a, finSum_swap]
    rw [finSum_congr h2, finSum_swap]
  rw [hSwap1]
  -- Apply finSum_conv_assoc on the x-variable!
  have hConvX : finSum (j + 1) (fun b1 => finSum (j - b1.val + 1) (fun b2 =>
      finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
      p a1.val b1.val * q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))))) =
      finSum (j + 1) (fun b1 => finSum (j - b1.val + 1) (fun b2 =>
      finSum (i + 1) (fun a1 => p a1.val b1.val *
      finSum (i - a1.val + 1) (fun a2 => q a2.val b2.val * r (i - a1.val - a2.val) (j - b1.val - b2.val))))) := by
    apply finSum_congr; intro b1
    apply finSum_congr; intro b2
    have hfactor : finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
        p a1.val b1.val * q (a.val - a1.val) b2.val * r (i - a.val) (j - b1.val - b2.val))) =
        finSum (i + 1) (fun a => finSum (a.val + 1) (fun a1 =>
        p a1.val b1.val * q (a.val - a1.val) b2.val) * r (i - a.val) (j - b1.val - b2.val)) := by
      apply finSum_congr; intro a
      rw [← finSum_mul_right]
    rw [hfactor]
    exact finSum_conv_assoc i (fun a1 => p a1 b1.val) (fun a2 => q a2 b2.val) (fun a3 => r a3 (j - b1.val - b2.val))
  rw [hConvX]
  -- Now rearrange back to RHS
  have hR : finSum (j + 1) (fun b1 => finSum (j - b1.val + 1) (fun b2 =>
      finSum (i + 1) (fun a1 => p a1.val b1.val *
      finSum (i - a1.val + 1) (fun a2 => q a2.val b2.val * r (i - a1.val - a2.val) (j - b1.val - b2.val))))) =
      finSum (i + 1) (fun a1 => finSum (j + 1) (fun b1 =>
      p a1.val b1.val * finSum (i - a1.val + 1) (fun a2 => finSum (j - b1.val + 1) (fun b2 =>
      q a2.val b2.val * r (i - a1.val - a2.val) (j - b1.val - b2.val))))) := by
    have h1 : ∀ b1 : Fin (j + 1),
        finSum (j - b1.val + 1) (fun b2 =>
          finSum (i + 1) (fun a1 => p a1.val b1.val *
            finSum (i - a1.val + 1) (fun a2 => q a2.val b2.val * r (i - a1.val - a2.val) (j - b1.val - b2.val)))) =
        finSum (i + 1) (fun a1 => p a1.val b1.val *
          finSum (i - a1.val + 1) (fun a2 => finSum (j - b1.val + 1) (fun b2 =>
            q a2.val b2.val * r (i - a1.val - a2.val) (j - b1.val - b2.val)))) := by
      intro b1
      rw [finSum_swap]
      apply finSum_congr; intro a1
      rw [finSum_mul_left, finSum_swap, ← finSum_mul_left]
    rw [finSum_congr h1, finSum_swap]
  exact hR

-- Degree bounds for `BivPoly` operations
theorem hasDegBound_mono {p : BivPoly} {dx1 dy1 dx2 dy2 : Nat}
    (h : HasDegBound p dx1 dy1) (hx : dx1 ≤ dx2) (hy : dy1 ≤ dy2) :
    HasDegBound p dx2 dy2 := by
  intro i j hij
  apply h i j
  omega

theorem hasDegBound_zero (dx dy : Nat) : HasDegBound bpZero dx dy :=
  fun _ _ _ => rfl

theorem hasDegBound_one : HasDegBound bpOne 0 0 := by
  intro i j hij
  simp only [bpOne]
  have : ¬ (i = 0 ∧ j = 0) := by omega
  simp [this]

theorem hasDegBound_add {p q : BivPoly} {dx dy : Nat}
    (hp : HasDegBound p dx dy) (hq : HasDegBound q dx dy) :
    HasDegBound (bpAdd p q) dx dy := by
  intro i j hij
  simp only [bpAdd, hp i j hij, hq i j hij, Int.add_zero]

theorem hasDegBound_sub {p q : BivPoly} {dx dy : Nat}
    (hp : HasDegBound p dx dy) (hq : HasDegBound q dx dy) :
    HasDegBound (bpSub p q) dx dy := by
  intro i j hij
  simp only [bpSub, hp i j hij, hq i j hij, Int.sub_self]

theorem hasDegBound_scale {p : BivPoly} {dx dy : Nat} (c : Int)
    (hp : HasDegBound p dx dy) : HasDegBound (bpScale c p) dx dy := by
  intro i j hij
  simp only [bpScale, hp i j hij, Int.mul_zero]

theorem hasDegBound_mul {p q : BivPoly} {dx1 dy1 dx2 dy2 : Nat}
    (hp : HasDegBound p dx1 dy1) (hq : HasDegBound q dx2 dy2) :
    HasDegBound (bpMul p q) (dx1 + dx2) (dy1 + dy2) := by
  intro i j hij
  simp only [bpMul]
  rw [← finSum_zero (i + 1)]
  apply finSum_congr; intro a
  rw [← finSum_zero (j + 1)]
  apply finSum_congr; intro b
  cases hij with
  | inl hi =>
    by_cases ha : dx1 < a.val
    · rw [hp a.val b.val (Or.inl ha), Int.zero_mul]
    · have ha' : dx2 < i - a.val := by omega
      rw [hq (i - a.val) (j - b.val) (Or.inl ha'), Int.mul_zero]
  | inr hj =>
    by_cases hb : dy1 < b.val
    · rw [hp a.val b.val (Or.inr hb), Int.zero_mul]
    · have hb' : dy2 < j - b.val := by omega
      rw [hq (i - a.val) (j - b.val) (Or.inr hb'), Int.mul_zero]

theorem hasDegBound_pow {p : BivPoly} {dx dy : Nat} (hp : HasDegBound p dx dy) (k : Nat) :
    HasDegBound (bpPow p k) (k * dx) (k * dy) := by
  induction k with
  | zero => simp only [bpPow, Nat.zero_mul]; exact hasDegBound_one
  | succ k ih =>
    simp only [bpPow, Nat.succ_mul]
    have h := hasDegBound_mul hp ih
    exact hasDegBound_mono h (by omega) (by omega)

theorem hasDegBound_dx {p : BivPoly} {dx dy : Nat} (hp : HasDegBound p dx dy) :
    HasDegBound (bpDx p) dx dy := by
  intro i j hij
  simp only [bpDx]
  cases hij with
  | inl hi => rw [hp (i + 1) j (Or.inl (by omega)), Int.mul_zero]
  | inr hj => rw [hp (i + 1) j (Or.inr hj), Int.mul_zero]

theorem hasDegBound_dy_sub {p : BivPoly} {dx dy : Nat} (hp : HasDegBound p dx dy) :
    HasDegBound (bpDy p) dx (dy - 1) := by
  intro i j hij
  simp only [bpDy]
  cases hij with
  | inl hi => rw [hp i (j + 1) (Or.inl hi), Int.mul_zero]
  | inr hj => rw [hp i (j + 1) (Or.inr (by omega)), Int.mul_zero]

theorem hasDegBound_dy {p : BivPoly} {dx dy : Nat} (hp : HasDegBound p dx dy) :
    HasDegBound (bpDy p) dx dy :=
  hasDegBound_mono (hasDegBound_dy_sub hp) (Nat.le_refl _) (Nat.sub_le dy 1)

theorem hasDegBound_shiftXY {p : BivPoly} {dx dy : Nat} (u w : Nat)
    (hp : HasDegBound p dx dy) :
    HasDegBound (bpShiftXY u w p) (u + dx) (w + dy) := by
  intro i j hij
  simp only [bpShiftXY]
  split
  · rename_i hle
    apply hp
    omega
  · rfl

-- Height bounds for `BivPoly` operations
theorem heightBound_mono {p : BivPoly} {H1 H2 : Nat} (h : HeightBound p H1) (hle : H1 ≤ H2) :
    HeightBound p H2 := fun i j => Nat.le_trans (h i j) hle

theorem heightBound_zero : HeightBound bpZero 0 := fun _ _ => Nat.le_refl 0

theorem heightBound_one : HeightBound bpOne 1 := by
  intro i j; simp only [bpOne]; split <;> decide

theorem heightBound_add {p q : BivPoly} {Hp Hq : Nat}
    (hp : HeightBound p Hp) (hq : HeightBound q Hq) :
    HeightBound (bpAdd p q) (Hp + Hq) := by
  intro i j
  exact Nat.le_trans (Int.natAbs_add_le (p i j) (q i j)) (Nat.add_le_add (hp i j) (hq i j))

theorem heightBound_sub {p q : BivPoly} {Hp Hq : Nat}
    (hp : HeightBound p Hp) (hq : HeightBound q Hq) :
    HeightBound (bpSub p q) (Hp + Hq) := by
  intro i j
  have h1 : (p i j - q i j).natAbs ≤ (p i j).natAbs + (q i j).natAbs := by omega
  exact Nat.le_trans h1 (Nat.add_le_add (hp i j) (hq i j))

theorem heightBound_scale {p : BivPoly} {Hp : Nat} (c : Int) (hp : HeightBound p Hp) :
    HeightBound (bpScale c p) (c.natAbs * Hp) := by
  intro i j
  simp only [bpScale, Int.natAbs_mul]
  exact Nat.mul_le_mul_left c.natAbs (hp i j)

theorem heightBound_shiftXY {p : BivPoly} {Hp : Nat} (u w : Nat) (hp : HeightBound p Hp) :
    HeightBound (bpShiftXY u w p) Hp := by
  intro i j
  simp only [bpShiftXY]
  split
  · exact hp (i - u) (j - w)
  · exact Nat.zero_le Hp

theorem heightBound_dx {p : BivPoly} {dx dy Hp : Nat}
    (hdeg : HasDegBound p dx dy) (hp : HeightBound p Hp) :
    HeightBound (bpDx p) (dx * Hp) := by
  intro i j
  simp only [bpDx]
  by_cases hi : dx < i + 1
  · rw [hdeg (i + 1) j (Or.inl hi), Int.mul_zero]
    exact Nat.zero_le _
  · rw [Int.natAbs_mul]
    have h1 : (((i + 1 : Nat) : Int)).natAbs = i + 1 := Int.natAbs_natCast (i + 1)
    rw [h1]
    exact Nat.mul_le_mul (by omega) (hp (i + 1) j)

theorem heightBound_dy {p : BivPoly} {dx dy Hp : Nat}
    (hdeg : HasDegBound p dx dy) (hp : HeightBound p Hp) :
    HeightBound (bpDy p) (dy * Hp) := by
  intro i j
  simp only [bpDy]
  by_cases hj : dy < j + 1
  · rw [hdeg i (j + 1) (Or.inr hj), Int.mul_zero]
    exact Nat.zero_le _
  · rw [Int.natAbs_mul]
    have h1 : (((j + 1 : Nat) : Int)).natAbs = j + 1 := Int.natAbs_natCast (j + 1)
    rw [h1]
    exact Nat.mul_le_mul (by omega) (hp i (j + 1))

/-- Key helper: a sum over `Fin n` where at most `K` indices are nonzero (specifically
    those in a contiguous range `lo ≤ a ≤ lo + K - 1` or `a ≤ K - 1`) has bounded `natAbs`. -/
theorem finSum_natAbs_window {n : Nat} (f : Fin n → Int) (lo K B : Nat)
    (hzero : ∀ a : Fin n, a.val < lo ∨ lo + K ≤ a.val → f a = 0)
    (hbound : ∀ a : Fin n, (f a).natAbs ≤ B) :
    (finSum n f).natAbs ≤ K * B := by
  have h1 := finSum_natAbs_le n f
  refine Nat.le_trans h1 ?_
  -- Count nonzero terms in `Fin n` via induction on `n`
  suffices ∀ (m : Nat) (g : Fin m → Nat),
      (∀ a : Fin m, a.val < lo ∨ lo + K ≤ a.val → g a = 0) →
      (∀ a : Fin m, g a ≤ B) →
      finSumNat m g ≤ min K (m - lo) * B by
    exact Nat.le_trans (this n (fun a => (f a).natAbs)
      (fun a ha => by rw [hzero a ha]; rfl) hbound)
      (Nat.mul_le_mul_right B (Nat.min_le_left K (n - lo)))
  intro m g hg0 hgB
  induction m with
  | zero => simp [finSumNat]
  | succ m ih =>
    simp only [finSumNat]
    have hprev := ih (fun a => g a.castSucc)
      (fun a ha => hg0 a.castSucc ha) (fun a => hgB a.castSucc)
    by_cases hlt : m < lo
    · have hlast : g ⟨m, Nat.lt_succ_self m⟩ = 0 := hg0 _ (Or.inl hlt)
      rw [hlast, Nat.add_zero]
      have hsub1 : m - lo = 0 := by omega
      have hsub2 : m + 1 - lo = 0 := by omega
      rw [hsub1] at hprev; rw [hsub2]; exact hprev
    · by_cases hge : lo + K ≤ m
      · have hlast : g ⟨m, Nat.lt_succ_self m⟩ = 0 := hg0 _ (Or.inr hge)
        rw [hlast, Nat.add_zero]
        have hmin1 : min K (m - lo) = K := Nat.min_eq_left (by omega)
        have hmin2 : min K (m + 1 - lo) = K := Nat.min_eq_left (by omega)
        rw [hmin1] at hprev; rw [hmin2]; exact hprev
      · have hlast : g ⟨m, Nat.lt_succ_self m⟩ ≤ B := hgB _
        have hmin1 : min K (m - lo) = m - lo := Nat.min_eq_right (by omega)
        have hmin2 : min K (m + 1 - lo) = (m - lo) + 1 := by
          have : m + 1 - lo = (m - lo) + 1 := by omega
          rw [this]; exact Nat.min_eq_right (by omega)
        rw [hmin1] at hprev; rw [hmin2, Nat.succ_mul]
        exact Nat.add_le_add hprev hlast

/-- Product height bound: `‖p * q‖_∞ ≤ (dx2 + 1)(dy2 + 1) ‖p‖_∞ ‖q‖_∞`. -/
theorem heightBound_mul_right {p q : BivPoly} {dx2 dy2 Hp Hq : Nat}
    (hqdeg : HasDegBound q dx2 dy2) (hp : HeightBound p Hp) (hq : HeightBound q Hq) :
    HeightBound (bpMul p q) ((dx2 + 1) * (dy2 + 1) * Hp * Hq) := by
  intro i j
  simp only [bpMul]
  have houter := finSum_natAbs_window
    (fun a : Fin (i + 1) => finSum (j + 1) (fun b => p a.val b.val * q (i - a.val) (j - b.val)))
    (i - dx2) (dx2 + 1) ((dy2 + 1) * (Hp * Hq))
    (by
      intro a ha
      have hgt : dx2 < i - a.val := by have := a.isLt; omega
      rw [← finSum_zero (j + 1)]
      apply finSum_congr; intro b
      rw [hqdeg (i - a.val) (j - b.val) (Or.inl hgt), Int.mul_zero])
    (by
      intro a
      exact finSum_natAbs_window
        (fun b : Fin (j + 1) => p a.val b.val * q (i - a.val) (j - b.val))
        (j - dy2) (dy2 + 1) (Hp * Hq)
        (by
          intro b hb
          have hgt : dy2 < j - b.val := by have := b.isLt; omega
          rw [hqdeg (i - a.val) (j - b.val) (Or.inr hgt), Int.mul_zero])
        (by
          intro b
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hp a.val b.val) (hq (i - a.val) (j - b.val))))
  have hassoc : (dx2 + 1) * ((dy2 + 1) * (Hp * Hq)) = (dx2 + 1) * (dy2 + 1) * Hp * Hq := by
    rw [← Nat.mul_assoc (dx2 + 1) (dy2 + 1) (Hp * Hq), ← Nat.mul_assoc ((dx2 + 1) * (dy2 + 1)) Hp Hq]
  exact hassoc ▸ houter

theorem heightBound_mul_left {p q : BivPoly} {dx1 dy1 Hp Hq : Nat}
    (hpdeg : HasDegBound p dx1 dy1) (hp : HeightBound p Hp) (hq : HeightBound q Hq) :
    HeightBound (bpMul p q) ((dx1 + 1) * (dy1 + 1) * Hp * Hq) := by
  rw [bpMul_comm]
  have h := heightBound_mul_right hpdeg hq hp
  have hcomm : (dx1 + 1) * (dy1 + 1) * Hq * Hp = (dx1 + 1) * (dy1 + 1) * Hp * Hq := by
    rw [Nat.mul_assoc, Nat.mul_comm Hq Hp, ← Nat.mul_assoc]
  exact hcomm ▸ h

-- Exact y-degree lemmas
theorem exists_exactYDeg {p : BivPoly} {dx dy : Nat}
    (hdeg : HasDegBound p dx dy) (hnz : IsNonZero p) :
    ∃ d, d ≤ dy ∧ HasExactYDeg p dx d := by
  induction dy with
  | zero =>
    obtain ⟨i, j, hij⟩ := hnz
    have hj0 : j = 0 := by
      by_cases h0 : j = 0
      · exact h0
      · exact absurd (hdeg i j (Or.inr (by omega))) hij
    subst hj0
    exact ⟨0, Nat.le_refl 0, hdeg, ⟨i, hij⟩⟩
  | succ dy ih =>
    by_cases htop : ∃ i, p i (dy + 1) ≠ 0
    · exact ⟨dy + 1, Nat.le_refl _, hdeg, htop⟩
    · have hdeg' : HasDegBound p dx dy := by
        intro i j hij
        cases hij with
        | inl hi => exact hdeg i j (Or.inl hi)
        | inr hj =>
          by_cases heq : j = dy + 1
          · subst heq
            by_cases h0 : p i (dy + 1) = 0
            · exact h0
            · exact absurd ⟨i, h0⟩ htop
          · exact hdeg i j (Or.inr (by omega))
      obtain ⟨d, hdle, hd⟩ := ih hdeg'
      exact ⟨d, Nat.le_trans hdle (Nat.le_succ dy), hd⟩

theorem bpMul_slice_top {p q : BivPoly} {dx1 d1 dx2 d2 : Nat}
    (hp : HasDegBound p dx1 d1) (hq : HasDegBound q dx2 d2) (i : Nat) :
    bpMul p q i (d1 + d2) = upMul (fun a => p a d1) (fun a => q a d2) i := by
  simp only [bpMul, upMul]
  apply finSum_congr; intro a
  have hsingle : finSum (d1 + d2 + 1) (fun b => p a.val b.val * q (i - a.val) (d1 + d2 - b.val)) =
                 p a.val d1 * q (i - a.val) (d1 + d2 - d1) := by
    apply finSum_single ⟨d1, by omega⟩
    intro b hne
    have hne' : b.val ≠ d1 := fun h => hne (Fin.ext h)
    by_cases hb : d1 < b.val
    · rw [hp a.val b.val (Or.inr hb), Int.zero_mul]
    · have hb' : d2 < d1 + d2 - b.val := by omega
      rw [hq (i - a.val) (d1 + d2 - b.val) (Or.inr hb'), Int.mul_zero]
  rw [hsingle]
  have hsub : d1 + d2 - d1 = d2 := by omega
  rw [hsub]

theorem hasExactYDeg_mul {p q : BivPoly} {dx1 d1 dx2 d2 : Nat}
    (hp : HasExactYDeg p dx1 d1) (hq : HasExactYDeg q dx2 d2) :
    HasExactYDeg (bpMul p q) (dx1 + dx2) (d1 + d2) := by
  constructor
  · exact hasDegBound_mul hp.1 hq.1
  · have hup := upMul_ne_zero
      (p := fun a => p a d1) (q := fun a => q a d2) (D1 := dx1) (D2 := dx2)
      (fun i hi => hp.1 i d1 (Or.inl hi))
      (fun i hi => hq.1 i d2 (Or.inl hi))
      hp.2 hq.2
    obtain ⟨i, hi⟩ := hup
    exact ⟨i, by rw [bpMul_slice_top hp.1 hq.1 i]; exact hi⟩

theorem bpMul_ne_zero {p q : BivPoly} {dx1 dy1 dx2 dy2 : Nat}
    (hpdeg : HasDegBound p dx1 dy1) (hqdeg : HasDegBound q dx2 dy2)
    (hp : IsNonZero p) (hq : IsNonZero q) :
    IsNonZero (bpMul p q) := by
  obtain ⟨d1, _, hd1⟩ := exists_exactYDeg hpdeg hp
  obtain ⟨d2, _, hd2⟩ := exists_exactYDeg hqdeg hq
  obtain ⟨i, hi⟩ := (hasExactYDeg_mul hd1 hd2).2
  exact ⟨i, d1 + d2, hi⟩

theorem bpDy_eq_zero_of_deg_zero {p : BivPoly} {dx : Nat} (h : HasDegBound p dx 0) :
    bpDy p = bpZero := by
  funext i j
  simp only [bpDy, bpZero]
  rw [h i (j + 1) (Or.inr (Nat.succ_pos j)), Int.mul_zero]

/-- Product of a `Fin L`-indexed family of bivariate polynomials. -/
def bpProd : (L : Nat) → (Fin L → BivPoly) → BivPoly
  | 0, _ => bpOne
  | L + 1, f => bpMul (bpProd L (fun i => f i.castSucc)) (f ⟨L, Nat.lt_succ_self L⟩)

/-- Product of all factors except index `k`. -/
def bpProdExcept (L : Nat) (f : Fin L → BivPoly) (k : Fin L) : BivPoly :=
  bpProd L (fun i => if i = k then bpOne else f i)

theorem bpProd_mul_except (L : Nat) (f : Fin L → BivPoly) (k : Fin L) :
    bpMul (bpProdExcept L f k) (f k) = bpProd L f := by
  induction L with
  | zero => exact Fin.elim0 k
  | succ L ih =>
    simp only [bpProdExcept, bpProd]
    by_cases hk : k.val = L
    · have hk' : k = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hk
      subst hk'
      simp only [↓reduceIte, bpMul_one]
      have hcongr : bpProd L (fun i : Fin L => if i.castSucc = ⟨L, Nat.lt_succ_self L⟩ then bpOne else f i.castSucc) =
                    bpProd L (fun i => f i.castSucc) := by
        congr 1; funext i
        have hne : i.castSucc ≠ ⟨L, Nat.lt_succ_self L⟩ := by
          intro heq
          have := congrArg Fin.val heq
          exact Nat.ne_of_lt i.isLt this
        simp [hne]
      rw [hcongr]
    · have hlt : k.val < L := by have := k.isLt; omega
      have hne_last : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ≠ k := by
        intro heq; exact hk (congrArg Fin.val heq).symm
      simp only [hne_last, ↓reduceIte]
      rw [bpMul_assoc, bpMul_comm (f ⟨L, Nat.lt_succ_self L⟩) (f k), ← bpMul_assoc]
      have hcongr : bpProd L (fun i : Fin L => if i.castSucc = k then bpOne else f i.castSucc) =
                    bpProdExcept L (fun i => f i.castSucc) ⟨k.val, hlt⟩ := by
        unfold bpProdExcept; congr 1; funext i
        by_cases hi : i = ⟨k.val, hlt⟩
        · simp [hi]
        · have hi' : i.castSucc ≠ k := by
            intro heq; apply hi; exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
          simp [hi, hi']
      rw [hcongr]
      have hfk : f k = (fun i : Fin L => f i.castSucc) ⟨k.val, hlt⟩ := rfl
      rw [hfk, ih (fun i => f i.castSucc) ⟨k.val, hlt⟩]

theorem bpProd_deg_bound {L : Nat} (f : Fin L → BivPoly) (dx dy : Fin L → Nat)
    (h : ∀ i, HasDegBound (f i) (dx i) (dy i)) :
    HasDegBound (bpProd L f) (finSumNat L dx) (finSumNat L dy) := by
  induction L with
  | zero => exact hasDegBound_one
  | succ L ih =>
    simp only [bpProd, finSumNat]
    exact hasDegBound_mul
      (ih (fun i => f i.castSucc) (fun i => dx i.castSucc) (fun i => dy i.castSucc) (fun i => h i.castSucc))
      (h ⟨L, Nat.lt_succ_self L⟩)

theorem bpProd_exactYDeg {L : Nat} (f : Fin L → BivPoly) (dx dy : Fin L → Nat)
    (h : ∀ i, HasExactYDeg (f i) (dx i) (dy i)) :
    HasExactYDeg (bpProd L f) (finSumNat L dx) (finSumNat L dy) := by
  induction L with
  | zero =>
    simp only [bpProd, finSumNat]
    exact ⟨hasDegBound_one, ⟨0, by simp [bpOne]⟩⟩
  | succ L ih =>
    simp only [bpProd, finSumNat]
    exact hasExactYDeg_mul
      (ih (fun i => f i.castSucc) (fun i => dx i.castSucc) (fun i => dy i.castSucc) (fun i => h i.castSucc))
      (h ⟨L, Nat.lt_succ_self L⟩)

theorem bpProd_exactYDeg_slice {L : Nat} (f : Fin L → BivPoly) (dx dy : Fin L → Nat)
    (h : ∀ i, HasDegBound (f i) (dx i) (dy i)) :
    ∀ k : Fin L, ∀ i : Nat,
      bpMul (bpProdExcept L f k) (bpDy (f k)) i (finSumNat L dy - 1) =
        if dy k = 0 then 0
        else ((dy k : Nat) : Int) * bpProd L f i (finSumNat L dy) := by
  intro k i
  by_cases hdyk : dy k = 0
  · simp only [hdyk, ↓reduceIte]
    have hzero : bpDy (f k) = bpZero := bpDy_eq_zero_of_deg_zero (hdyk ▸ h k)
    rw [hzero, bpMul_zero]; rfl
  · simp only [hdyk, ↓reduceIte]
    -- Degree of bpProdExcept L f k is (finSumNat L dx - dx k, finSumNat L dy - dy k)
    let dx' : Fin L → Nat := fun j => if j = k then 0 else dx j
    let dy' : Fin L → Nat := fun j => if j = k then 0 else dy j
    have hdeg_ex : HasDegBound (bpProdExcept L f k) (finSumNat L dx') (finSumNat L dy') := by
      apply bpProd_deg_bound
      intro j
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, dx', dy']; exact hasDegBound_one
      · simp only [hjk, ↓reduceIte, dx', dy']; exact h j
    have hsum_dy : finSumNat L dy' + dy k = finSumNat L dy := by
      -- Prove sum of (if j = k then 0 else dy j) + dy k = sum dy
      suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
          finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from
        this L dy k
      intro M g idx
      induction M with
      | zero => exact Fin.elim0 idx
      | succ M ihM =>
        simp only [finSumNat]
        by_cases hidx : idx.val = M
        · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
          subst hidx'
          simp only [↓reduceIte, Nat.add_zero]
          have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                    finSumNat M (fun j => g j.castSucc) := by
            apply finSumNat_congr; intro j
            have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq =>
              Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
            simp [hne]
          rw [hc]
        · have hlt : idx.val < M := by have := idx.isLt; omega
          have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq =>
            hidx (congrArg Fin.val heq).symm
          simp only [hne_last, ↓reduceIte]
          have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                    finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) := by
            apply finSumNat_congr; intro j
            by_cases hj : j = ⟨idx.val, hlt⟩
            · simp [hj]
            · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
              simp [hj, hj']
          rw [hc]
          have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
          have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
          omega
    have hsub_eq : finSumNat L dy - 1 = finSumNat L dy' + (dy k - 1) := by omega
    rw [hsub_eq, bpMul_slice_top hdeg_ex (hasDegBound_dy_sub (h k)) i]
    rw [← bpProd_mul_except L f k, ← hsum_dy, bpMul_slice_top hdeg_ex (h k) i]
    unfold upMul
    rw [← finSum_mul_left]
    apply finSum_congr; intro a
    simp only [bpDy]
    have hsucc : dy k - 1 + 1 = dy k := by omega
    rw [hsucc, ← Int.mul_assoc, Int.mul_comm (bpProdExcept L f k a.val (finSumNat L dy')) ((dy k : Nat) : Int),
        Int.mul_assoc]

/-- Finite sum of `BivPoly` over `Fin n`. -/
def bpFinSum : (n : Nat) → (Fin n → BivPoly) → BivPoly
  | 0, _ => bpZero
  | n + 1, f => bpAdd (bpFinSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem bpFinSum_apply (n : Nat) (f : Fin n → BivPoly) (i j : Nat) :
    bpFinSum n f i j = finSum n (fun k => f k i j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bpFinSum, bpAdd, finSum, ih]

theorem bpFinSum_deg_bound {n : Nat} (f : Fin n → BivPoly) (dx dy : Nat)
    (h : ∀ k, HasDegBound (f k) dx dy) :
    HasDegBound (bpFinSum n f) dx dy := by
  induction n with
  | zero => exact hasDegBound_zero dx dy
  | succ n ih =>
    simp only [bpFinSum]
    exact hasDegBound_add (ih (fun k => f k.castSucc) (fun k => h k.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem bpMul_finSum_left (n : Nat) (p : BivPoly) (f : Fin n → BivPoly) :
    bpMul p (bpFinSum n f) = bpFinSum n (fun k => bpMul p (f k)) := by
  induction n with
  | zero => exact bpMul_zero p
  | succ n ih =>
    simp only [bpFinSum]
    rw [bpMul_add_left, ih]

/-! ==========================================================================
    SECTION 3: General Bivariate Hyperexponential Terms & Telescoping Equation
    ========================================================================== -/

/-- Complete algebraic data of a general bivariate hyperexponential term
    `h(x, y) = c_0(x, y) * exp(a(x, y) / b(x, y)) * prod_{l=1}^L c_l(x, y)^{e_l / m}`
    over `Z[x, y]`, with `m ≥ 1`, `bstar` a divisor of `b` satisfying
    `bstar * D_x b = b * bx` and `bstar * D_y b = b * by_` (e.g. the primitive
    squarefree part of `b`, or simply `bstar = b` with `bx = D_x b, by_ = D_y b`). -/
structure HyperExpData where
  m : Nat
  hm_pos : 1 ≤ m
  a : BivPoly
  b : BivPoly
  bstar : BivPoly
  bx : BivPoly
  by_ : BivPoly
  c0 : BivPoly
  L : Nat
  cs : Fin L → BivPoly
  etildes : Fin L → Int
  -- Degree bounds
  dax : Nat
  day : Nat
  dbx : Nat
  dby : Nat
  dbstarx : Nat
  dbstary : Nat
  dx0 : Nat
  dy0 : Nat
  dcx : Fin L → Nat
  dcy : Fin L → Nat
  ha_deg : HasDegBound a dax day
  hb_deg : HasDegBound b dbx dby
  hbstar_deg : HasDegBound bstar dbstarx dbstary
  hbx_deg : HasDegBound bx dbstarx dbstary
  hby_deg : HasDegBound by_ dbstarx (dbstary - 1)
  hby_zero : dbstary = 0 → by_ = bpZero
  hc0_deg : HasDegBound c0 dx0 dy0
  hcs_deg : ∀ l, HasDegBound (cs l) (dcx l) (dcy l)
  -- Exactness of y-degrees for b, bstar, cs (so v = b * bstar * prod cs has exact y-degree)
  hb_ydeg : ∃ i, b i dby ≠ 0
  hbstar_ydeg : ∃ i, bstar i dbstary ≠ 0
  hcs_ydeg : ∀ l, ∃ i, cs l i (dcy l) ≠ 0
  hc0_nz : IsNonZero c0
  -- Squarefree derivative identities: bstar * D_x b = b * bx, bstar * D_y b = b * by_
  hbx_eq : bpMul bstar (bpDx b) = bpMul b bx
  hby_eq : bpMul bstar (bpDy b) = bpMul b by_
  -- Non-degeneracy in y: γ = max(day, dby) + dbstary + ∑ dcy l ≥ 1
  hgamma_pos : 1 ≤ max day dby + dbstary + finSumNat L dcy

namespace HyperExpData

def Cprod (H : HyperExpData) : BivPoly := bpProd H.L H.cs
def Cne (H : HyperExpData) (l : Fin H.L) : BivPoly := bpProdExcept H.L H.cs l
def v (H : HyperExpData) : BivPoly := bpMul (bpMul H.b H.bstar) H.Cprod

def Wx_exp (H : HyperExpData) : BivPoly :=
  bpScale (H.m : Int) (bpMul H.Cprod (bpSub (bpMul (bpDx H.a) H.bstar) (bpMul H.a H.bx)))

def Wx_alg (H : HyperExpData) : BivPoly :=
  bpFinSum H.L (fun l => bpScale (H.etildes l) (bpMul (bpMul (bpMul H.b H.bstar) (H.Cne l)) (bpDx (H.cs l))))

def Wx (H : HyperExpData) : BivPoly := bpAdd H.Wx_exp H.Wx_alg

def Wy_exp (H : HyperExpData) : BivPoly :=
  bpScale (H.m : Int) (bpMul H.Cprod (bpSub (bpMul (bpDy H.a) H.bstar) (bpMul H.a H.by_)))

def Wy_alg (H : HyperExpData) : BivPoly :=
  bpFinSum H.L (fun l => bpScale (H.etildes l) (bpMul (bpMul (bpMul H.b H.bstar) (H.Cne l)) (bpDy (H.cs l))))

def Wy (H : HyperExpData) : BivPoly := bpAdd H.Wy_exp H.Wy_alg

-- Characteristic degree parameters
def alpha (H : HyperExpData) : Nat := H.dbx + H.dbstarx + finSumNat H.L H.dcx
def sigma_x (H : HyperExpData) : Nat := max H.dax H.dbx + H.dbstarx + finSumNat H.L H.dcx
def gamma_v (H : HyperExpData) : Nat := H.dby + H.dbstary + finSumNat H.L H.dcy
def gamma (H : HyperExpData) : Nat := max H.day H.dby + H.dbstary + finSumNat H.L H.dcy

/-- Numerator sequence `N_i ∈ Z[x, y]` such that `(D_x^i h)/h = N_i / (m^i * c_0 * v^i)`. -/
def N_seq (H : HyperExpData) : Nat → BivPoly
  | 0 => H.c0
  | i + 1 =>
    bpAdd
      (bpSub
        (bpScale (H.m : Int) (bpMul (bpDx (H.N_seq i)) H.v))
        (bpScale ((i * H.m : Nat) : Int) (bpMul (H.N_seq i) (bpDx H.v))))
      (bpMul (H.N_seq i) H.Wx)

/-- Common-denominator numerator `Ñ_{r, i} = m^(r-i) * v^(r-i) * N_i`. -/
def N_tilde (H : HyperExpData) (r i : Nat) : BivPoly :=
  bpScale ((H.m ^ (r - i) : Nat) : Int) (bpMul (bpPow H.v (r - i)) (H.N_seq i))

/-- Certificate operator `L_y(U) = m * (D_y U) * v - (r - 1) * m * U * (D_y v) + U * W_y`,
    satisfying `D_y(U h / (m^(r-1) c_0 v^(r-1))) = L_y(U) * h / (m^r c_0 v^r)`. -/
def certOp (H : HyperExpData) (r : Nat) (U : BivPoly) : BivPoly :=
  bpAdd
    (bpSub
      (bpScale (H.m : Int) (bpMul (bpDy U) H.v))
      (bpScale (((r - 1) * H.m : Nat) : Int) (bpMul U (bpDy H.v))))
    (bpMul U H.Wy)

/-- Exact polynomial telescoper action `∑_{i=0}^r ∑_{j=0}^d P_{i,j} * x^j * Ñ_{r,i}`. -/
def teleOp (H : HyperExpData) (r d : Nat) (P : Fin (r + 1) → Fin (d + 1) → Int) : BivPoly :=
  bpFinSum (r + 1) (fun i =>
    bpFinSum (d + 1) (fun j =>
      bpScale (P i j) (bpShiftXY j.val 0 (H.N_tilde r i.val))))

/-- `P` is a nonzero telescoper of order `≤ r` and degree `≤ d` for the hyperexponential term `H`,
    meaning `P ≠ 0` and there exists a certificate numerator `U ∈ Z[x, y]` with
    `P(h) = D_y(U h / (m^(r-1) c_0 v^(r-1)))` (equivalently `teleOp H r d P = certOp H r U`). -/
def IsTelescoper (H : HyperExpData) (r d : Nat) (P : Fin (r + 1) → Fin (d + 1) → Int) : Prop :=
  (∃ i j, P i j ≠ 0) ∧ ∃ U : BivPoly, H.teleOp r d P = H.certOp r U

/-! ==========================================================================
    SECTION 4: Degree and Height Bounds for `v`, `Wx`, `Wy`, `N_seq`, `N_tilde`
    ========================================================================== -/

theorem v_deg_bound (H : HyperExpData) : HasDegBound H.v H.alpha H.gamma_v := by
  unfold v Cprod alpha gamma_v
  exact hasDegBound_mul (hasDegBound_mul H.hb_deg H.hbstar_deg)
    (bpProd_deg_bound H.cs H.dcx H.dcy H.hcs_deg)

theorem v_exactYDeg (H : HyperExpData) : HasExactYDeg H.v H.alpha H.gamma_v := by
  unfold v Cprod alpha gamma_v
  exact hasExactYDeg_mul
    (hasExactYDeg_mul ⟨H.hb_deg, H.hb_ydeg⟩ ⟨H.hbstar_deg, H.hbstar_ydeg⟩)
    (bpProd_exactYDeg H.cs H.dcx H.dcy (fun l => ⟨H.hcs_deg l, H.hcs_ydeg l⟩))

theorem Wx_deg_bound (H : HyperExpData) : HasDegBound H.Wx H.sigma_x H.gamma := by
  unfold Wx Wx_exp Wx_alg sigma_x gamma
  apply hasDegBound_add
  · apply hasDegBound_scale
    have h1 : HasDegBound (bpMul (bpDx H.a) H.bstar) (H.dax + H.dbstarx) (H.day + H.dbstary) :=
      hasDegBound_mul (hasDegBound_dx H.ha_deg) H.hbstar_deg
    have h2 : HasDegBound (bpMul H.a H.bx) (H.dax + H.dbstarx) (H.day + H.dbstary) :=
      hasDegBound_mul H.ha_deg H.hbx_deg
    have hsub := hasDegBound_sub h1 h2
    have hmul := hasDegBound_mul (bpProd_deg_bound H.cs H.dcx H.dcy H.hcs_deg) hsub
    exact hasDegBound_mono hmul (by omega) (by omega)
  · apply bpFinSum_deg_bound
    intro l
    apply hasDegBound_scale
    have hCne : HasDegBound (H.Cne l) (finSumNat H.L H.dcx) (finSumNat H.L H.dcy) := by
      unfold Cne bpProdExcept
      have h1 := bpProd_deg_bound
        (fun i => if i = l then bpOne else H.cs i)
        (fun i => if i = l then 0 else H.dcx i)
        (fun i => if i = l then 0 else H.dcy i)
        (fun i => by split; exact hasDegBound_one; exact H.hcs_deg i)
      refine hasDegBound_mono h1 ?_ ?_
      · exact finSumNat_le_sum (fun i => by split; exact Nat.zero_le _; exact Nat.le_refl _)
      · exact finSumNat_le_sum (fun i => by split; exact Nat.zero_le _; exact Nat.le_refl _)
    -- More tightly: sum of dcx without l plus dcx l = sum dcx
    let dcx' : Fin H.L → Nat := fun i => if i = l then 0 else H.dcx i
    let dcy' : Fin H.L → Nat := fun i => if i = l then 0 else H.dcy i
    have hCne' : HasDegBound (H.Cne l) (finSumNat H.L dcx') (finSumNat H.L dcy') := by
      unfold Cne bpProdExcept
      exact bpProd_deg_bound _ dcx' dcy' (fun i => by
        dsimp [dcx', dcy']; split; exact hasDegBound_one; exact H.hcs_deg i)
    have hsum_x : finSumNat H.L dcx' + H.dcx l = finSumNat H.L H.dcx := by
      suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
          finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from
        this H.L H.dcx l
      intro M g idx
      induction M with
      | zero => exact Fin.elim0 idx
      | succ M ihM =>
        simp only [finSumNat]
        by_cases hidx : idx.val = M
        · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
          subst hidx'; simp only [↓reduceIte, Nat.add_zero]
          have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                    finSumNat M (fun j => g j.castSucc) :=
            finSumNat_congr (fun j => by
              have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
              simp [hne])
          rw [hc]
        · have hlt : idx.val < M := by have := idx.isLt; omega
          have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq =>
            hidx (congrArg Fin.val heq).symm
          simp only [hne_last, ↓reduceIte]
          have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                    finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) :=
            finSumNat_congr (fun j => by
              by_cases hj : j = ⟨idx.val, hlt⟩
              · simp [hj]
              · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
                simp [hj, hj'])
          rw [hc]
          have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
          have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
          omega
    have hsum_y : finSumNat H.L dcy' + H.dcy l = finSumNat H.L H.dcy := by
      suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
          finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from
        this H.L H.dcy l
      intro M g idx
      induction M with
      | zero => exact Fin.elim0 idx
      | succ M ihM =>
        simp only [finSumNat]
        by_cases hidx : idx.val = M
        · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
          subst hidx'; simp only [↓reduceIte, Nat.add_zero]
          have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                    finSumNat M (fun j => g j.castSucc) :=
            finSumNat_congr (fun j => by
              have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
              simp [hne])
          rw [hc]
        · have hlt : idx.val < M := by have := idx.isLt; omega
          have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq =>
            hidx (congrArg Fin.val heq).symm
          simp only [hne_last, ↓reduceIte]
          have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                    finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) :=
            finSumNat_congr (fun j => by
              by_cases hj : j = ⟨idx.val, hlt⟩
              · simp [hj]
              · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
                simp [hj, hj'])
          rw [hc]
          have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
          have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
          omega
    have hmul := hasDegBound_mul (hasDegBound_mul (hasDegBound_mul H.hb_deg H.hbstar_deg) hCne')
      (hasDegBound_dx (H.hcs_deg l))
    exact hasDegBound_mono hmul (by omega) (by omega)

theorem Wy_deg_bound (H : HyperExpData) : HasDegBound H.Wy H.sigma_x (H.gamma - 1) := by
  unfold Wy Wy_exp Wy_alg sigma_x gamma
  apply hasDegBound_add
  · apply hasDegBound_scale
    by_cases h0 : H.day = 0 ∧ H.dbstary = 0
    · rw [bpDy_eq_zero_of_deg_zero (h0.1 ▸ H.ha_deg), bpZero_mul, H.hby_zero h0.2, bpMul_zero]
      have hsub0 : bpSub bpZero bpZero = bpZero := by funext x y; simp [bpSub, bpZero]
      rw [hsub0, bpMul_zero]
      exact hasDegBound_zero _ _
    · have h1 : HasDegBound (bpMul (bpDy H.a) H.bstar) (H.dax + H.dbstarx) (H.day + H.dbstary - 1) := by
        by_cases hda : H.day = 0
        · rw [bpDy_eq_zero_of_deg_zero (hda ▸ H.ha_deg), bpZero_mul]
          exact hasDegBound_zero _ _
        · have hm := hasDegBound_mul (hasDegBound_dy_sub H.ha_deg) H.hbstar_deg
          exact hasDegBound_mono hm (Nat.le_refl _) (by omega)
      have h2 : HasDegBound (bpMul H.a H.by_) (H.dax + H.dbstarx) (H.day + H.dbstary - 1) := by
        by_cases hdb : H.dbstary = 0
        · rw [H.hby_zero hdb, bpMul_zero]
          exact hasDegBound_zero _ _
        · have hm := hasDegBound_mul H.ha_deg H.hby_deg
          exact hasDegBound_mono hm (Nat.le_refl _) (by omega)
      have hsub := hasDegBound_sub h1 h2
      have hmul := hasDegBound_mul (bpProd_deg_bound H.cs H.dcx H.dcy H.hcs_deg) hsub
      exact hasDegBound_mono hmul (by omega) (by omega)
  · apply bpFinSum_deg_bound
    intro l
    apply hasDegBound_scale
    by_cases hdl : H.dcy l = 0
    · rw [bpDy_eq_zero_of_deg_zero (hdl ▸ H.hcs_deg l), bpMul_zero]
      exact hasDegBound_zero _ _
    · let dcx' : Fin H.L → Nat := fun i => if i = l then 0 else H.dcx i
      let dcy' : Fin H.L → Nat := fun i => if i = l then 0 else H.dcy i
      have hCne' : HasDegBound (H.Cne l) (finSumNat H.L dcx') (finSumNat H.L dcy') := by
        unfold Cne bpProdExcept
        exact bpProd_deg_bound _ dcx' dcy' (fun i => by
          dsimp [dcx', dcy']; split; exact hasDegBound_one; exact H.hcs_deg i)
      have hsum_x : finSumNat H.L dcx' + H.dcx l = finSumNat H.L H.dcx := by
        suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
            finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from
          this H.L H.dcx l
        intro M g idx
        induction M with
        | zero => exact Fin.elim0 idx
        | succ M ihM =>
          simp only [finSumNat]
          by_cases hidx : idx.val = M
          · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
            subst hidx'; simp only [↓reduceIte, Nat.add_zero]
            have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                      finSumNat M (fun j => g j.castSucc) :=
              finSumNat_congr (fun j => by
                have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                simp [hne])
            rw [hc]
          · have hlt : idx.val < M := by have := idx.isLt; omega
            have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq =>
              hidx (congrArg Fin.val heq).symm
            simp only [hne_last, ↓reduceIte]
            have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                      finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) :=
              finSumNat_congr (fun j => by
                by_cases hj : j = ⟨idx.val, hlt⟩
                · simp [hj]
                · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
                  simp [hj, hj'])
            rw [hc]
            have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
            have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
            omega
      have hsum_y : finSumNat H.L dcy' + H.dcy l = finSumNat H.L H.dcy := by
        suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
            finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from
          this H.L H.dcy l
        intro M g idx
        induction M with
        | zero => exact Fin.elim0 idx
        | succ M ihM =>
          simp only [finSumNat]
          by_cases hidx : idx.val = M
          · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
            subst hidx'; simp only [↓reduceIte, Nat.add_zero]
            have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                      finSumNat M (fun j => g j.castSucc) :=
              finSumNat_congr (fun j => by
                have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                simp [hne])
            rw [hc]
          · have hlt : idx.val < M := by have := idx.isLt; omega
            have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq =>
              hidx (congrArg Fin.val heq).symm
            simp only [hne_last, ↓reduceIte]
            have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                      finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) :=
              finSumNat_congr (fun j => by
                by_cases hj : j = ⟨idx.val, hlt⟩
                · simp [hj]
                · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
                  simp [hj, hj'])
            rw [hc]
            have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
            have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
            omega
      have hmul := hasDegBound_mul (hasDegBound_mul (hasDegBound_mul H.hb_deg H.hbstar_deg) hCne')
        (hasDegBound_dy_sub (H.hcs_deg l))
      exact hasDegBound_mono hmul (by omega) (by omega)

theorem N_seq_deg_bound (H : HyperExpData) (i : Nat) :
    HasDegBound (H.N_seq i) (H.dx0 + i * H.sigma_x) (H.dy0 + i * H.gamma) := by
  induction i with
  | zero =>
    simp only [N_seq, Nat.zero_mul, Nat.add_zero]
    exact H.hc0_deg
  | succ i ih =>
    simp only [N_seq, Nat.succ_mul]
    have hv := H.v_deg_bound
    have hWx := H.Wx_deg_bound
    have halpha : H.alpha ≤ H.sigma_x := by unfold alpha sigma_x; omega
    have hgv : H.gamma_v ≤ H.gamma := by unfold gamma_v gamma; omega
    apply hasDegBound_add
    · apply hasDegBound_sub
      · apply hasDegBound_scale
        exact hasDegBound_mono (hasDegBound_mul (hasDegBound_dx ih) hv) (by omega) (by omega)
      · apply hasDegBound_scale
        exact hasDegBound_mono (hasDegBound_mul ih (hasDegBound_dx hv)) (by omega) (by omega)
    · exact hasDegBound_mono (hasDegBound_mul ih hWx) (by omega) (by omega)

theorem N_tilde_deg_bound (H : HyperExpData) (r i : Nat) (hi : i ≤ r) :
    HasDegBound (H.N_tilde r i) (H.dx0 + r * H.sigma_x) (H.dy0 + r * H.gamma) := by
  unfold N_tilde
  apply hasDegBound_scale
  have hpow := hasDegBound_pow H.v_deg_bound (r - i)
  have hNi := H.N_seq_deg_bound i
  have hmul := hasDegBound_mul hpow hNi
  have halpha : H.alpha ≤ H.sigma_x := by unfold alpha sigma_x; omega
  have hgv : H.gamma_v ≤ H.gamma := by unfold gamma_v gamma; omega
  have hx : (r - i) * H.alpha + (H.dx0 + i * H.sigma_x) ≤ H.dx0 + r * H.sigma_x := by
    have h1 : (r - i) * H.alpha ≤ (r - i) * H.sigma_x := Nat.mul_le_mul_left (r - i) halpha
    have h2 : (r - i) * H.sigma_x + i * H.sigma_x = r * H.sigma_x := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hy : (r - i) * H.gamma_v + (H.dy0 + i * H.gamma) ≤ H.dy0 + r * H.gamma := by
    have h1 : (r - i) * H.gamma_v ≤ (r - i) * H.gamma := Nat.mul_le_mul_left (r - i) hgv
    have h2 : (r - i) * H.gamma + i * H.gamma = r * H.gamma := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  exact hasDegBound_mono hmul hx hy

/-- Single-step height growth factor `K(r)` for the derivative recurrence `N_i`
    given height bounds `Hv, HWx` on `v` and `Wx`. -/
def stepFactor (H : HyperExpData) (Hv HWx r : Nat) : Nat :=
  let A1 := H.m * (H.alpha + 1) * (H.gamma_v + 1) * Hv
  let A2 := (H.sigma_x + 1) * (H.gamma + 1) * HWx
  A1 * (H.dx0 + r * (H.sigma_x + H.alpha) + 1) + A2

theorem N_seq_height_bound (H : HyperExpData) (H0 Hv HWx r : Nat)
    (hH0 : HeightBound H.c0 H0)
    (hHv : HeightBound H.v Hv)
    (hHWx : HeightBound H.Wx HWx) :
    ∀ i, i ≤ r → HeightBound (H.N_seq i) (H0 * (H.stepFactor Hv HWx r) ^ i) := by
  intro i hi
  induction i with
  | zero =>
    simp only [N_seq, Nat.pow_zero, Nat.mul_one]
    exact hH0
  | succ i ih =>
    have hprev := ih (Nat.le_of_succ_le hi)
    have hNi_deg := H.N_seq_deg_bound i
    simp only [N_seq]
    let A1 := H.m * (H.alpha + 1) * (H.gamma_v + 1) * Hv
    let A2 := (H.sigma_x + 1) * (H.gamma + 1) * HWx
    let K := H.stepFactor Hv HWx r
    let Bprev := H0 * K ^ i
    -- Term 1: m * (D_x N_i) * v
    have ht1 : HeightBound (bpScale (H.m : Int) (bpMul (bpDx (H.N_seq i)) H.v))
        (H.m * ((H.alpha + 1) * (H.gamma_v + 1) * ((H.dx0 + i * H.sigma_x) * Bprev) * Hv)) := by
      have hdx := heightBound_dx hNi_deg hprev
      have hmul := heightBound_mul_right H.v_deg_bound hdx hHv
      have hsc := heightBound_scale (H.m : Int) hmul
      simpa [Int.natAbs_natCast] using hsc
    -- Term 2: (i * m) * N_i * (D_x v)
    have ht2 : HeightBound (bpScale ((i * H.m : Nat) : Int) (bpMul (H.N_seq i) (bpDx H.v)))
        ((i * H.m) * ((H.alpha + 1) * (H.gamma_v + 1) * Bprev * (H.alpha * Hv))) := by
      have hdv := heightBound_dx H.v_deg_bound hHv
      have hmul := heightBound_mul_right (hasDegBound_dx H.v_deg_bound) hprev hdv
      have hsc := heightBound_scale ((i * H.m : Nat) : Int) hmul
      have hna : (((i * H.m : Nat) : Int)).natAbs = i * H.m := Int.natAbs_natCast (i * H.m)
      rw [hna] at hsc
      exact hsc
    -- Term 3: N_i * Wx
    have ht3 : HeightBound (bpMul (H.N_seq i) H.Wx)
        ((H.sigma_x + 1) * (H.gamma + 1) * Bprev * HWx) :=
      heightBound_mul_right H.Wx_deg_bound hprev hHWx
    have hcomb := heightBound_add (heightBound_sub ht1 ht2) ht3
    refine heightBound_mono hcomb ?_
    -- Show sum of the three bounds ≤ Bprev * K = H0 * K^(i + 1)
    have heq1 : H.m * ((H.alpha + 1) * (H.gamma_v + 1) * ((H.dx0 + i * H.sigma_x) * Bprev) * Hv) =
                Bprev * (A1 * (H.dx0 + i * H.sigma_x)) := by
      dsimp [A1]
      ac_rfl
    have heq2 : (i * H.m) * ((H.alpha + 1) * (H.gamma_v + 1) * Bprev * (H.alpha * Hv)) =
                Bprev * (A1 * (i * H.alpha)) := by
      dsimp [A1]
      ac_rfl
    have heq3 : (H.sigma_x + 1) * (H.gamma + 1) * Bprev * HWx = Bprev * A2 := by
      dsimp [A2]
      ac_rfl
    rw [heq1, heq2, heq3, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    have hstep : A1 * (H.dx0 + i * H.sigma_x + i * H.alpha) + A2 ≤ K := by
      dsimp [K, stepFactor, A1, A2]
      have hle : H.dx0 + i * H.sigma_x + i * H.alpha ≤ H.dx0 + r * (H.sigma_x + H.alpha) + 1 := by
        have h1 : i * H.sigma_x + i * H.alpha = i * (H.sigma_x + H.alpha) := (Nat.mul_add _ _ _).symm
        have h2 : i * (H.sigma_x + H.alpha) ≤ r * (H.sigma_x + H.alpha) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
        omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left A1 hle) A2
    have hpow : Bprev * K = H0 * K ^ (i + 1) := by
      dsimp [Bprev]; rw [Nat.pow_succ, Nat.mul_assoc]
    rw [← hpow]
    exact Nat.mul_le_mul_left Bprev hstep

theorem N_tilde_height_bound (H : HyperExpData) (H0 Hv HWx r : Nat)
    (hH0 : HeightBound H.c0 H0)
    (hHv : HeightBound H.v Hv)
    (hHWx : HeightBound H.Wx HWx) :
    ∀ i, i ≤ r → HeightBound (H.N_tilde r i) (H0 * (H.stepFactor Hv HWx r) ^ r) := by
  intro i hi
  unfold N_tilde
  let A1 := H.m * (H.alpha + 1) * (H.gamma_v + 1) * Hv
  let K := H.stepFactor Hv HWx r
  have hA1_le_K : A1 ≤ K := by
    dsimp [K, stepFactor, A1]
    have h1 : A1 * 1 ≤ A1 * (H.dx0 + r * (H.sigma_x + H.alpha) + 1) :=
      Nat.mul_le_mul_left A1 (by omega)
    have h2 : A1 ≤ A1 * (H.dx0 + r * (H.sigma_x + H.alpha) + 1) := by simpa using h1
    exact Nat.le_trans h2 (Nat.le_add_right _ _)
  -- Prove by induction on k := r - i that HeightBound (m^k • (v^k * N_i)) (H0 * K^(i + k))
  have hmul_k : ∀ k, HeightBound (bpScale ((H.m ^ k : Nat) : Int) (bpMul (bpPow H.v k) (H.N_seq i)))
      (H0 * K ^ i * A1 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.pow_zero, bpPow, bpMul_comm bpOne, bpMul_one, Nat.mul_one]
      have hsc := heightBound_scale (1 : Int) (H.N_seq_height_bound H0 Hv HWx r hH0 hHv hHWx i hi)
      simpa using hsc
    | succ k ihk =>
      simp only [bpPow]
      have hrearr : bpScale ((H.m ^ (k + 1) : Nat) : Int) (bpMul (bpMul H.v (bpPow H.v k)) (H.N_seq i)) =
                    bpScale (H.m : Int) (bpMul H.v (bpScale ((H.m ^ k : Nat) : Int) (bpMul (bpPow H.v k) (H.N_seq i)))) := by
        rw [bpMul_assoc, bpScale_mul_right]
        funext x y; simp only [bpScale, Nat.pow_succ]
        have hm : (((H.m ^ k * H.m : Nat) : Int)) = (H.m : Int) * ((H.m ^ k : Nat) : Int) := by
          rw [Nat.mul_comm]; rfl
        rw [hm, Int.mul_assoc]
      rw [hrearr]
      have h1 := heightBound_mul_left H.v_deg_bound hHv ihk
      have h2 := heightBound_scale (H.m : Int) h1
      refine heightBound_mono h2 ?_
      have heq : ((H.m : Int)).natAbs * ((H.alpha + 1) * (H.gamma_v + 1) * Hv * (H0 * K ^ i * A1 ^ k)) =
                 H0 * K ^ i * A1 ^ (k + 1) := by
        rw [Int.natAbs_natCast, Nat.pow_succ]
        dsimp [A1]
        ac_rfl
      rw [heq]
      exact Nat.le_refl _
  refine heightBound_mono (hmul_k (r - i)) ?_
  have hpow_le : A1 ^ (r - i) ≤ K ^ (r - i) := Nat.pow_le_pow_left hA1_le_K (r - i)
  have h1 : H0 * K ^ i * A1 ^ (r - i) ≤ H0 * K ^ i * K ^ (r - i) :=
    Nat.mul_le_mul_left _ hpow_le
  have h2 : H0 * K ^ i * K ^ (r - i) = H0 * K ^ r := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  exact h2 ▸ h1

/-- Degree and height bounds for `certOp r (bpMonom u w)`. -/
theorem certOp_monom_eq (H : HyperExpData) (r u w : Nat) :
    H.certOp r (bpMonom u w) =
      bpAdd
        (bpSub
          (if w = 0 then bpZero else bpScale ((H.m * w : Nat) : Int) (bpShiftXY u (w - 1) H.v))
          (bpScale (((r - 1) * H.m : Nat) : Int) (bpShiftXY u w (bpDy H.v))))
        (bpShiftXY u w H.Wy) := by
  have hmul_monom : ∀ (a b : Nat) (p : BivPoly), bpMul (bpMonom a b) p = bpShiftXY a b p := by
    intro a b p
    funext i j
    simp only [bpMul, bpMonom, bpShiftXY]
    by_cases hai : a ≤ i
    · have h1 : finSum (i + 1) (fun x => finSum (j + 1) (fun y =>
          (if x.val = a ∧ y.val = b then 1 else 0) * p (i - x.val) (j - y.val))) =
          finSum (j + 1) (fun y => (if a = a ∧ y.val = b then 1 else 0) * p (i - a) (j - y.val)) := by
        apply finSum_single ⟨a, by omega⟩
        intro x hne
        have hne' : x.val ≠ a := fun h => hne (Fin.ext h)
        refine Eq.trans ?_ (finSum_zero (j + 1))
        apply finSum_congr; intro y; simp [hne']
      rw [h1]
      by_cases hbj : b ≤ j
      · simp only [hai, hbj, and_self, ↓reduceIte]
        have h2 : finSum (j + 1) (fun y => (if True ∧ y.val = b then 1 else 0) * p (i - a) (j - y.val)) =
                  (if True ∧ b = b then 1 else 0) * p (i - a) (j - b) := by
          apply finSum_single ⟨b, by omega⟩
          intro y hne
          have hne' : y.val ≠ b := fun h => hne (Fin.ext h)
          simp [hne']
        simpa using h2
      · have hnot : ¬ (a ≤ i ∧ b ≤ j) := fun h => hbj h.2
        simp only [hnot, ↓reduceIte]
        refine Eq.trans ?_ (finSum_zero (j + 1))
        apply finSum_congr; intro y
        have hne' : y.val ≠ b := by have := y.isLt; omega
        simp [hne']
    · have hnot : ¬ (a ≤ i ∧ b ≤ j) := fun h => hai h.1
      simp only [hnot, ↓reduceIte]
      refine Eq.trans ?_ (finSum_zero (i + 1))
      apply finSum_congr; intro x
      have hne' : x.val ≠ a := by have := x.isLt; omega
      refine Eq.trans ?_ (finSum_zero (j + 1))
      apply finSum_congr; intro y; simp [hne']
  unfold certOp
  rw [hmul_monom u w (bpDy H.v), hmul_monom u w H.Wy]
  congr 1; congr 1
  by_cases hw : w = 0
  · subst hw; simp only [↓reduceIte]
    have hdy0 : bpDy (bpMonom u 0) = bpZero := by
      funext i j; simp only [bpDy, bpMonom, bpZero]; simp
    rw [hdy0, bpZero_mul]
    funext i j; simp [bpScale, bpZero]
  · simp only [hw, ↓reduceIte]
    have hdyw : bpDy (bpMonom u w) = bpScale (w : Int) (bpMonom u (w - 1)) := by
      funext i j; simp only [bpDy, bpMonom, bpScale]
      by_cases hi : i = u
      · by_cases hj : j + 1 = w
        · have hj' : j = w - 1 := by omega
          have hsub : w - 1 + 1 = w := by omega
          simp [hi, hj', hsub]
        · have hj' : j ≠ w - 1 := by omega
          simp [hi, hj, hj']
      · simp [hi]
    rw [hdyw, bpScale_mul_left, hmul_monom u (w - 1) H.v]
    funext i j; simp only [bpScale]
    have : ((H.m * w : Nat) : Int) = (H.m : Int) * (w : Int) := rfl
    rw [this, Int.mul_assoc]

theorem certOp_monom_deg_bound (H : HyperExpData) (r u w : Nat) :
    HasDegBound (H.certOp r (bpMonom u w)) (u + H.sigma_x) (w + H.gamma - 1) := by
  rw [H.certOp_monom_eq r u w]
  have halpha : H.alpha ≤ H.sigma_x := by unfold alpha sigma_x; omega
  have hgv : H.gamma_v ≤ H.gamma := by unfold gamma_v gamma; omega
  have hgpos := H.hgamma_pos
  have hgpos' : 1 ≤ H.gamma := hgpos
  apply hasDegBound_add
  · apply hasDegBound_sub
    · split
      · exact hasDegBound_zero _ _
      · rename_i hw
        apply hasDegBound_scale
        exact hasDegBound_mono (hasDegBound_shiftXY u (w - 1) H.v_deg_bound) (by omega) (by omega)
    · apply hasDegBound_scale
      by_cases hgv0 : H.gamma_v = 0
      · rw [bpDy_eq_zero_of_deg_zero (hgv0 ▸ H.v_deg_bound)]
        intro i j _; simp [bpShiftXY, bpZero]
      · exact hasDegBound_mono (hasDegBound_shiftXY u w (hasDegBound_dy_sub H.v_deg_bound))
          (by omega) (by omega)
  · exact hasDegBound_mono (hasDegBound_shiftXY u w H.Wy_deg_bound) (by omega) (by omega)

/-- Height bound `B_Q` on every certificate basis column `certOp r (bpMonom u w)` for `w ≤ s2`. -/
def certHeightBound (H : HyperExpData) (Hv HWy r s2 : Nat) : Nat :=
  H.m * s2 * Hv + (r - 1) * H.m * H.gamma_v * Hv + HWy

theorem certOp_monom_height_bound (H : HyperExpData) (Hv HWy r s2 u w : Nat)
    (hHv : HeightBound H.v Hv) (hHWy : HeightBound H.Wy HWy) (hw : w ≤ s2) :
    HeightBound (H.certOp r (bpMonom u w)) (H.certHeightBound Hv HWy r s2) := by
  rw [H.certOp_monom_eq r u w]
  unfold certHeightBound
  apply heightBound_add
  · apply heightBound_sub
    · split
      · exact heightBound_mono heightBound_zero (Nat.zero_le _)
      · have h1 := heightBound_scale ((H.m * w : Nat) : Int) (heightBound_shiftXY u (w - 1) hHv)
        refine heightBound_mono h1 ?_
        rw [Int.natAbs_natCast]
        exact Nat.mul_le_mul_right Hv (Nat.mul_le_mul_left H.m hw)
    · have h1 := heightBound_scale (((r - 1) * H.m : Nat) : Int)
        (heightBound_shiftXY u w (heightBound_dy H.v_deg_bound hHv))
      refine heightBound_mono h1 ?_
      rw [Int.natAbs_natCast]
      have heq : (r - 1) * H.m * (H.gamma_v * Hv) = (r - 1) * H.m * H.gamma_v * Hv := by ac_rfl
      rw [heq]
      exact Nat.le_refl _
  · exact heightBound_shiftXY u w hHWy

/-! ==========================================================================
    SECTION 5: Unconditional Certificate Non-Vanishing Theorem
    ========================================================================== -/

/-- Exact forbidden y-degree `j*` (when `day ≤ dby` and `m ∣ ((r-1)*m*gamma_v - ∑ e_l * dcy_l)`). -/
def isForbiddenYDeg (H : HyperExpData) (r j : Nat) : Prop :=
  ((H.m * j : Nat) : Int) - (((r - 1) * H.m * H.gamma_v : Nat) : Int) +
    finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) = 0

/-- True when `a` is nonzero and its exact `y`-degree strictly exceeds `deg_y(b)`. -/
def HasHighExpYDeg (H : HyperExpData) : Prop :=
  ∃ da, H.dby < da ∧ HasExactYDeg H.a H.dax da

/-- Helper: if `HasDegBound H.a H.dax H.dby`, then `Wy_exp` vanishes at all `j ≥ gamma_v - 1`
    (and is identically `0` when `gamma_v = 0`). -/
theorem Wy_exp_vanishes_top (H : HyperExpData) (ha_le : HasDegBound H.a H.dax H.dby) :
    ∀ i j, (H.gamma_v = 0 ∨ H.gamma_v - 1 ≤ j) → H.Wy_exp i j = 0 := by
  let D := bpSub (bpMul (bpDy H.a) H.bstar) (bpMul H.a H.by_)
  let E := bpSub (bpMul (bpDy H.a) H.b) (bpMul H.a (bpDy H.b))
  have hbD : bpMul H.b D = bpMul H.bstar E := by
    dsimp [D, E]
    rw [bpMul_sub_left, bpMul_sub_left]
    congr 1
    · rw [← bpMul_assoc, bpMul_comm H.b (bpDy H.a), bpMul_assoc, bpMul_comm H.b H.bstar,
          ← bpMul_assoc, bpMul_comm (bpDy H.a) H.bstar, bpMul_assoc]
    · rw [← bpMul_assoc, bpMul_comm H.b H.a, bpMul_assoc, ← H.hby_eq,
          ← bpMul_assoc, bpMul_comm H.a H.bstar, bpMul_assoc]
  have hE_vanish : ∀ i j, (H.dby = 0 ∨ 2 * H.dby - 1 ≤ j) → E i j = 0 := by
    intro i j hj
    by_cases hdb0 : H.dby = 0
    · have h1 : bpDy H.a = bpZero := bpDy_eq_zero_of_deg_zero (hdb0 ▸ ha_le)
      have h2 : bpDy H.b = bpZero := bpDy_eq_zero_of_deg_zero (hdb0 ▸ H.hb_deg)
      dsimp [E]; rw [h1, h2, bpZero_mul, bpMul_zero]; rfl
    · have hge : 2 * H.dby - 1 ≤ j := by omega
      by_cases hgt : 2 * H.dby - 1 < j
      · dsimp [E, bpSub]
        have h1 : bpMul (bpDy H.a) H.b i j = 0 :=
          (hasDegBound_mul (hasDegBound_dy_sub ha_le) H.hb_deg) i j (Or.inr (by omega))
        have h2 : bpMul H.a (bpDy H.b) i j = 0 :=
          (hasDegBound_mul ha_le (hasDegBound_dy_sub H.hb_deg)) i j (Or.inr (by omega))
        rw [h1, h2, Int.sub_self]
      · have hj_eq : j = 2 * H.dby - 1 := by omega
        subst hj_eq
        dsimp [E, bpSub]
        have hsum1 : 2 * H.dby - 1 = (H.dby - 1) + H.dby := by omega
        have hsum2 : 2 * H.dby - 1 = H.dby + (H.dby - 1) := by omega
        rw [hsum1, bpMul_slice_top (hasDegBound_dy_sub ha_le) H.hb_deg i]
        rw [← hsum1, hsum2, bpMul_slice_top ha_le (hasDegBound_dy_sub H.hb_deg) i]
        unfold upMul
        have hcongr : finSum (i + 1) (fun a => bpDy H.a a.val (H.dby - 1) * H.b (i - a.val) H.dby) =
                      finSum (i + 1) (fun a => H.a a.val H.dby * bpDy H.b (i - a.val) (H.dby - 1)) := by
          apply finSum_congr; intro a
          simp only [bpDy]
          have hb1 : H.dby - 1 + 1 = H.dby := by omega
          rw [hb1]
          rw [← Int.mul_assoc, Int.mul_comm ((H.dby : Nat) : Int) (H.a a.val H.dby), Int.mul_assoc]
        rw [hcongr, Int.sub_self]
  have hD_vanish : ∀ i j, (H.dby = 0 ∨ H.dbstary + H.dby - 1 ≤ j) → D i j = 0 := by
    by_cases hD0 : IsNonZero D
    · have hD_deg : HasDegBound D (H.dax + H.dbstarx) (H.dby + H.dbstary) :=
        hasDegBound_sub (hasDegBound_mul (hasDegBound_dy ha_le) H.hbstar_deg)
          (hasDegBound_mul ha_le (hasDegBound_mono H.hby_deg (Nat.le_refl _) (Nat.sub_le _ 1)))
      obtain ⟨dD, _, hdD⟩ := exists_exactYDeg hD_deg hD0
      have hbD_ex := hasExactYDeg_mul ⟨H.hb_deg, H.hb_ydeg⟩ hdD
      obtain ⟨i0, hi0⟩ := hbD_ex.2
      rw [hbD] at hi0
      have hdb_pos : H.dby ≠ 0 := by
        intro h0
        have hE0 : E = bpZero := by funext x y; exact hE_vanish x y (Or.inl h0)
        rw [hE0, bpMul_zero] at hi0
        exact hi0 rfl
      have hE_deg : HasDegBound E (H.dax + H.dbx) (2 * H.dby - 2) := by
        intro x y hxy
        cases hxy with
        | inl hx =>
          exact (hasDegBound_sub (hasDegBound_mul (hasDegBound_dy ha_le) H.hb_deg)
            (hasDegBound_mul ha_le (hasDegBound_dy H.hb_deg))) x y (Or.inl hx)
        | inr hy =>
          exact hE_vanish x y (Or.inr (by omega))
      have hbE_deg := hasDegBound_mul H.hbstar_deg hE_deg
      have hdD_lt : dD + 1 < H.dbstary + H.dby := by
        by_cases hge : H.dbstary + (2 * H.dby - 2) < H.dby + dD
        · exact absurd (hbE_deg i0 (H.dby + dD) (Or.inr hge)) hi0
        · omega
      intro i j hj
      have hj' : dD < j := by omega
      exact hdD.1 i j (Or.inr hj')
    · intro i j _
      by_cases h0 : D i j = 0
      · exact h0
      · exact absurd ⟨i, j, h0⟩ hD0
  intro i j hj
  unfold Wy_exp
  change (H.m : Int) * bpMul H.Cprod D i j = 0
  by_cases hdb1 : H.dby = 0 ∨ H.dbstary + H.dby = 1
  · have hD0 : D = bpZero := by
      funext x y
      cases hdb1 with
      | inl h0 => exact hD_vanish x y (Or.inl h0)
      | inr h1 => exact hD_vanish x y (Or.inr (by omega))
    rw [hD0, bpMul_zero]; simp [bpZero]
  · have hD_deg : HasDegBound D (H.dax + H.dbstarx) (H.dbstary + H.dby - 2) := by
      intro x y hxy
      cases hxy with
      | inl hx =>
        exact (hasDegBound_sub (hasDegBound_mul (hasDegBound_dy ha_le) H.hbstar_deg)
          (hasDegBound_mul ha_le (hasDegBound_mono H.hby_deg (Nat.le_refl _) (Nat.sub_le _ 1)))) x y (Or.inl hx)
      | inr hy =>
        exact hD_vanish x y (Or.inr (by omega))
    have hmul_deg := hasDegBound_mul (bpProd_deg_bound H.cs H.dcx H.dcy H.hcs_deg) hD_deg
    have hgv_def : H.gamma_v = H.dby + H.dbstary + finSumNat H.L H.dcy := rfl
    have hgt : finSumNat H.L H.dcy + (H.dbstary + H.dby - 2) < j := by omega
    have hmul0 : bpMul H.Cprod D i j = 0 := hmul_deg i j (Or.inr hgt)
    rw [hmul0, Int.mul_zero]

/-- **Unconditional Certificate Non-Vanishing Theorem**:
    For any hyperexponential term `H`, any `r ≥ 1`, and any nonzero certificate
    numerator `U ∈ Z[x, y]` with `HasDegBound U s1 s2` such that either:
    (a) `HasHighExpYDeg H` (i.e. `deg_y(a) > deg_y(b)`), OR
    (b) `U` has zero coefficient at any forbidden y-degree `j*` (`isForbiddenYDeg H r j*`),
    we have `certOp H r U ≠ 0`! -/
theorem certOp_ne_zero (H : HyperExpData) (r s1 s2 : Nat)
    (U : BivPoly) (hU_deg : HasDegBound U s1 s2) (hU_nz : IsNonZero U)
    (hSafe : H.HasHighExpYDeg ∨ (∀ d, H.isForbiddenYDeg r d → ∀ i, U i d = 0)) :
    IsNonZero (H.certOp r U) := by
  obtain ⟨dU, _, hdU⟩ := exists_exactYDeg hU_deg hU_nz
  by_cases hcase1 : H.HasHighExpYDeg
  · -- Case 1: a has exact y-degree da > dby!
    obtain ⟨da, hda_gt, hda⟩ := hcase1
    let D := bpSub (bpMul (bpDy H.a) H.bstar) (bpMul H.a H.by_)
    let E := bpSub (bpMul (bpDy H.a) H.b) (bpMul H.a (bpDy H.b))
    have hbD : bpMul H.b D = bpMul H.bstar E := by
      dsimp [D, E]
      rw [bpMul_sub_left, bpMul_sub_left]
      congr 1
      · rw [← bpMul_assoc, bpMul_comm H.b (bpDy H.a), bpMul_assoc, bpMul_comm H.b H.bstar,
            ← bpMul_assoc, bpMul_comm (bpDy H.a) H.bstar, bpMul_assoc]
      · rw [← bpMul_assoc, bpMul_comm H.b H.a, bpMul_assoc, ← H.hby_eq,
            ← bpMul_assoc, bpMul_comm H.a H.bstar, bpMul_assoc]
    have hE_ex : HasExactYDeg E (H.dax + H.dbx) (da + H.dby - 1) := by
      constructor
      · exact hasDegBound_sub
          (hasDegBound_mono (hasDegBound_mul (hasDegBound_dy_sub hda.1) H.hb_deg) (Nat.le_refl _) (by omega))
          (by
            by_cases hdb0 : H.dby = 0
            · rw [bpDy_eq_zero_of_deg_zero (hdb0 ▸ H.hb_deg), bpMul_zero]
              exact hasDegBound_zero _ _
            · exact hasDegBound_mono (hasDegBound_mul hda.1 (hasDegBound_dy_sub H.hb_deg)) (Nat.le_refl _) (by omega))
      · have hup := upMul_ne_zero
          (p := fun x => H.a x da) (q := fun x => H.b x H.dby)
          (D1 := H.dax) (D2 := H.dbx)
          (fun x hx => hda.1 x da (Or.inl hx))
          (fun x hx => H.hb_deg x H.dby (Or.inl hx))
          hda.2 H.hb_ydeg
        obtain ⟨i0, hi0⟩ := hup
        refine ⟨i0, ?_⟩
        dsimp [E, bpSub]
        have hsum1 : da + H.dby - 1 = (da - 1) + H.dby := by omega
        rw [hsum1, bpMul_slice_top (hasDegBound_dy_sub hda.1) H.hb_deg i0]
        have hterm1 : upMul (fun x => bpDy H.a x (da - 1)) (fun x => H.b x H.dby) i0 =
                      ((da : Nat) : Int) * upMul (fun x => H.a x da) (fun x => H.b x H.dby) i0 := by
          unfold upMul; rw [← finSum_mul_left]
          apply finSum_congr; intro a
          simp only [bpDy]
          have h1 : da - 1 + 1 = da := by omega
          rw [h1, Int.mul_assoc]
        have hterm2 : bpMul H.a (bpDy H.b) i0 (da - 1 + H.dby) =
                      ((H.dby : Nat) : Int) * upMul (fun x => H.a x da) (fun x => H.b x H.dby) i0 := by
          by_cases hdb0 : H.dby = 0
          · rw [bpDy_eq_zero_of_deg_zero (hdb0 ▸ H.hb_deg), bpMul_zero, hdb0]
            simp [bpZero]
          · have hsum2 : da - 1 + H.dby = da + (H.dby - 1) := by omega
            rw [hsum2, bpMul_slice_top hda.1 (hasDegBound_dy_sub H.hb_deg) i0]
            unfold upMul; rw [← finSum_mul_left]
            apply finSum_congr; intro a
            simp only [bpDy]
            have h1 : H.dby - 1 + 1 = H.dby := by omega
            rw [h1, ← Int.mul_assoc, Int.mul_comm (H.a a.val da) ((H.dby : Nat) : Int), Int.mul_assoc]
        rw [hterm1, hterm2, ← Int.sub_mul]
        have hdiff_ne : ((da : Nat) : Int) - ((H.dby : Nat) : Int) ≠ 0 := by omega
        exact Int.mul_ne_zero hdiff_ne hi0
    have hbE_ex := hasExactYDeg_mul ⟨H.hbstar_deg, H.hbstar_ydeg⟩ hE_ex
    have hD_nz : IsNonZero D := by
      by_cases hnz : IsNonZero D
      · exact hnz
      · exfalso
        have hD0 : D = bpZero := by
          funext x y
          by_cases hxy : D x y = 0; exact hxy; exact absurd ⟨x, y, hxy⟩ hnz
        rw [hD0, bpMul_zero] at hbD
        obtain ⟨i0, hi0⟩ := hbE_ex.2
        rw [← hbD] at hi0; exact hi0 rfl
    have hD_deg : HasDegBound D (H.dax + H.dbstarx) (da + H.dbstary - 1) := by
      apply hasDegBound_sub
      · exact hasDegBound_mono (hasDegBound_mul (hasDegBound_dy_sub hda.1) H.hbstar_deg) (Nat.le_refl _) (by omega)
      · by_cases hdb0 : H.dbstary = 0
        · rw [H.hby_zero hdb0, bpMul_zero]; exact hasDegBound_zero _ _
        · exact hasDegBound_mono (hasDegBound_mul hda.1 H.hby_deg) (Nat.le_refl _) (by omega)
    obtain ⟨dD, _, hdD⟩ := exists_exactYDeg hD_deg hD_nz
    have hbD_ex := hasExactYDeg_mul ⟨H.hb_deg, H.hb_ydeg⟩ hdD
    have hdD_eq : dD = da + H.dbstary - 1 := by
      have h1 : H.dby + dD ≤ H.dbstary + (da + H.dby - 1) := by
        by_cases hgt : H.dbstary + (da + H.dby - 1) < H.dby + dD
        · obtain ⟨i0, hi0⟩ := hbD_ex.2
          rw [hbD] at hi0
          exact absurd (hbE_ex.1 i0 (H.dby + dD) (Or.inr hgt)) hi0
        · omega
      have h2 : H.dbstary + (da + H.dby - 1) ≤ H.dby + dD := by
        by_cases hgt : H.dby + dD < H.dbstary + (da + H.dby - 1)
        · obtain ⟨i0, hi0⟩ := hbE_ex.2
          rw [← hbD] at hi0
          exact absurd (hbD_ex.1 i0 (H.dbstary + (da + H.dby - 1)) (Or.inr hgt)) hi0
        · omega
      omega
    subst hdD_eq
    have hCprod_ex := bpProd_exactYDeg H.cs H.dcx H.dcy (fun l => ⟨H.hcs_deg l, H.hcs_ydeg l⟩)
    have hCD_ex := hasExactYDeg_mul hCprod_ex hdD
    let g_exp := finSumNat H.L H.dcy + (da + H.dbstary - 1)
    have hWy_exp_ex : HasExactYDeg H.Wy_exp H.sigma_x g_exp := by
      constructor
      · refine hasDegBound_scale _ (hasDegBound_mono hCD_ex.1 ?_ (Nat.le_refl _))
        unfold sigma_x; omega
      · obtain ⟨i0, hi0⟩ := hCD_ex.2
        refine ⟨i0, ?_⟩
        unfold Wy_exp bpScale
        exact Int.mul_ne_zero (by have := H.hm_pos; omega) hi0
    have hWy_alg_zero_ge : ∀ i j, g_exp ≤ j → H.Wy_alg i j = 0 := by
      intro i j hj
      unfold Wy_alg
      rw [bpFinSum_apply]
      refine Eq.trans ?_ (finSum_zero H.L)
      apply finSum_congr; intro l
      simp only [bpScale]
      by_cases hdl : H.dcy l = 0
      · rw [bpDy_eq_zero_of_deg_zero (hdl ▸ H.hcs_deg l), bpMul_zero]; simp [bpZero]
      · have hgv_pos : 1 ≤ H.gamma_v := by
          have hle : H.dcy l ≤ finSumNat H.L H.dcy := by
            suffices ∀ (M : Nat) (g : Fin M → Nat) (k : Fin M), g k ≤ finSumNat M g from this H.L H.dcy l
            intro M g k; induction M with
            | zero => exact Fin.elim0 k
            | succ M ihM =>
              simp only [finSumNat]
              by_cases hk : k.val = M
              · have hk' : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hk; subst hk'; exact Nat.le_add_left _ _
              · have hlt : k.val < M := by have := k.isLt; omega
                exact Nat.le_trans (ihM (fun j => g j.castSucc) ⟨k.val, hlt⟩) (Nat.le_add_right _ _)
          have hgv_def : H.gamma_v = H.dby + H.dbstary + finSumNat H.L H.dcy := rfl
          omega
        let dcy' : Fin H.L → Nat := fun j => if j = l then 0 else H.dcy j
        have hCne' : HasDegBound (H.Cne l) (finSumNat H.L H.dcx) (finSumNat H.L dcy') := by
          unfold Cne bpProdExcept
          let dcx' : Fin H.L → Nat := fun j => if j = l then 0 else H.dcx j
          have h1 := bpProd_deg_bound (fun j => if j = l then bpOne else H.cs j) dcx' dcy'
            (fun j => by dsimp [dcx', dcy']; split; exact hasDegBound_one; exact H.hcs_deg j)
          exact hasDegBound_mono h1
            (finSumNat_le_sum (fun j => by dsimp [dcx']; split; exact Nat.zero_le _; exact Nat.le_refl _))
            (Nat.le_refl _)
        have hsum_y : finSumNat H.L dcy' + H.dcy l = finSumNat H.L H.dcy := by
          suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
              finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from this H.L H.dcy l
          intro M g idx; induction M with
          | zero => exact Fin.elim0 idx
          | succ M ihM =>
            simp only [finSumNat]
            by_cases hidx : idx.val = M
            · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
              subst hidx'; simp only [↓reduceIte, Nat.add_zero]
              have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                        finSumNat M (fun j => g j.castSucc) :=
                finSumNat_congr (fun j => by
                  have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                  simp [hne])
              rw [hc]
            · have hlt : idx.val < M := by have := idx.isLt; omega
              have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq => hidx (congrArg Fin.val heq).symm
              simp only [hne_last, ↓reduceIte]
              have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                        finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) :=
                finSumNat_congr (fun j => by
                  by_cases hj : j = ⟨idx.val, hlt⟩
                  · simp [hj]
                  · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
                    simp [hj, hj'])
              rw [hc]
              have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
              have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
              omega
        have hm := hasDegBound_mul (hasDegBound_mul (hasDegBound_mul H.hb_deg H.hbstar_deg) hCne')
          (hasDegBound_dy_sub (H.hcs_deg l))
        have hgv_def : H.gamma_v = H.dby + H.dbstary + finSumNat H.L H.dcy := rfl
        have hlt : H.dby + H.dbstary + finSumNat H.L dcy' + (H.dcy l - 1) < j := by
          dsimp [g_exp] at hj; omega
        rw [hm i j (Or.inr hlt), Int.mul_zero]
    have hWy_ex : HasExactYDeg H.Wy H.sigma_x g_exp := by
      constructor
      · intro i j hij
        unfold Wy bpAdd
        cases hij with
        | inl hx =>
          rw [hWy_exp_ex.1 i j (Or.inl hx)]
          -- Wy_alg also has x-degree ≤ sigma_x
          have h1 := H.Wy_deg_bound i j (Or.inl hx)
          unfold Wy bpAdd at h1
          rw [hWy_exp_ex.1 i j (Or.inl hx), Int.zero_add] at h1
          rw [h1, Int.add_zero]
        | inr hy =>
          rw [hWy_exp_ex.1 i j (Or.inr hy), hWy_alg_zero_ge i j (by omega), Int.add_zero]
      · obtain ⟨i0, hi0⟩ := hWy_exp_ex.2
        refine ⟨i0, ?_⟩
        unfold Wy bpAdd
        rw [hWy_alg_zero_ge i0 g_exp (Nat.le_refl _), Int.add_zero]
        exact hi0
    have hUWy_ex := hasExactYDeg_mul hdU hWy_ex
    obtain ⟨i0, hi0⟩ := hUWy_ex.2
    refine ⟨i0, dU + g_exp, ?_⟩
    unfold certOp bpAdd bpSub bpScale
    have h1 : bpMul (bpDy U) H.v i0 (dU + g_exp) = 0 := by
      by_cases hdU0 : dU = 0
      · rw [bpDy_eq_zero_of_deg_zero (hdU0 ▸ hdU.1), bpZero_mul]; rfl
      · have hgv_def : H.gamma_v = H.dby + H.dbstary + finSumNat H.L H.dcy := rfl
        exact (hasDegBound_mul (hasDegBound_dy_sub hdU.1) H.v_deg_bound) i0 (dU + g_exp)
          (Or.inr (by dsimp [g_exp]; omega))
    have h2 : bpMul U (bpDy H.v) i0 (dU + g_exp) = 0 := by
      by_cases hgv0 : H.gamma_v = 0
      · rw [bpDy_eq_zero_of_deg_zero (hgv0 ▸ H.v_deg_bound), bpMul_zero]; rfl
      · have hgv_def : H.gamma_v = H.dby + H.dbstary + finSumNat H.L H.dcy := rfl
        exact (hasDegBound_mul hdU.1 (hasDegBound_dy_sub H.v_deg_bound)) i0 (dU + g_exp)
          (Or.inr (by dsimp [g_exp]; omega))
    rw [h1, h2]
    simpa using hi0
  · -- Case 2: ¬ HasHighExpYDeg H, so HasDegBound H.a H.dax H.dby!
    have ha_le : HasDegBound H.a H.dax H.dby := by
      by_cases ha_nz : IsNonZero H.a
      · obtain ⟨da, _, hda⟩ := exists_exactYDeg H.ha_deg ha_nz
        have hda_le : da ≤ H.dby := by
          by_cases hgt : H.dby < da
          · exact absurd ⟨da, hgt, hda⟩ hcase1
          · omega
        exact hasDegBound_mono hda.1 (Nat.le_refl _) hda_le
      · intro x y _
        by_cases h0 : H.a x y = 0; exact h0; exact absurd ⟨x, y, h0⟩ ha_nz
    have hNoForb : ∀ d, H.isForbiddenYDeg r d → ∀ i, U i d = 0 := by
      cases hSafe with
      | inl h1 => exact absurd h1 hcase1
      | inr h2 => exact h2
    have hLambda_ne : ((H.m * dU : Nat) : Int) - (((r - 1) * H.m * H.gamma_v : Nat) : Int) +
        finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) ≠ 0 := by
      intro hforb
      obtain ⟨i0, hi0⟩ := hdU.2
      exact hi0 (hNoForb dU hforb i0)
    have htop_pos : 1 ≤ dU + H.gamma_v := by
      by_cases h0 : dU + H.gamma_v = 0
      · have hdU0 : dU = 0 := by omega
        have hgv0 : H.gamma_v = 0 := by omega
        exfalso; apply hLambda_ne
        rw [hdU0, hgv0]
        have hsum0 : finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) = 0 := by
          refine Eq.trans ?_ (finSum_zero H.L)
          apply finSum_congr; intro l
          have hdl0 : H.dcy l = 0 := by
            have hle : H.dcy l ≤ finSumNat H.L H.dcy := by
              suffices ∀ (M : Nat) (g : Fin M → Nat) (k : Fin M), g k ≤ finSumNat M g from this H.L H.dcy l
              intro M g k; induction M with
              | zero => exact Fin.elim0 k
              | succ M ihM =>
                simp only [finSumNat]
                by_cases hk : k.val = M
                · have hk' : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hk
                  subst hk'; exact Nat.le_add_left _ _
                · have hlt : k.val < M := by have := k.isLt; omega
                  exact Nat.le_trans (ihM (fun j => g j.castSucc) ⟨k.val, hlt⟩) (Nat.le_add_right _ _)
            unfold gamma_v at hgv0; omega
          rw [hdl0]; simp
        rw [hsum0]; simp
      · omega
    -- Evaluate certOp H r U at (i0, dU + gamma_v - 1) where (U * v) i0 (dU + gamma_v) ≠ 0!
    have hUv_ex := hasExactYDeg_mul hdU H.v_exactYDeg
    obtain ⟨i0, hi0⟩ := hUv_ex.2
    refine ⟨i0, dU + H.gamma_v - 1, ?_⟩
    -- Compute each of the 4 pieces at (i0, dU + gamma_v - 1):
    -- Piece 1: m * ((D_y U) * v) i0 (dU + gamma_v - 1) = (m * dU) * (U * v) i0 (dU + gamma_v)
    have hp1 : bpScale (H.m : Int) (bpMul (bpDy U) H.v) i0 (dU + H.gamma_v - 1) =
               ((H.m * dU : Nat) : Int) * bpMul U H.v i0 (dU + H.gamma_v) := by
      simp only [bpScale]
      by_cases hdU0 : dU = 0
      · rw [bpDy_eq_zero_of_deg_zero (hdU0 ▸ hdU.1), bpZero_mul, hdU0]
        simp [bpZero]
      · have hsum : dU + H.gamma_v - 1 = (dU - 1) + H.gamma_v := by omega
        rw [hsum, bpMul_slice_top (hasDegBound_dy_sub hdU.1) H.v_deg_bound i0,
            bpMul_slice_top hdU.1 H.v_deg_bound i0]
        unfold upMul
        rw [← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr; intro a
        simp only [bpDy]
        have h1 : dU - 1 + 1 = dU := by omega
        rw [h1]
        have h2 : ((H.m * dU : Nat) : Int) = (H.m : Int) * (dU : Int) := rfl
        rw [h2, Int.mul_assoc, Int.mul_assoc]
    -- Piece 2: ((r-1)*m) * (U * D_y v) i0 (dU + gamma_v - 1) = ((r-1)*m*gamma_v) * (U * v) i0 (dU + gamma_v)
    have hp2 : bpScale (((r - 1) * H.m : Nat) : Int) (bpMul U (bpDy H.v)) i0 (dU + H.gamma_v - 1) =
               (((r - 1) * H.m * H.gamma_v : Nat) : Int) * bpMul U H.v i0 (dU + H.gamma_v) := by
      simp only [bpScale]
      by_cases hgv0 : H.gamma_v = 0
      · rw [bpDy_eq_zero_of_deg_zero (hgv0 ▸ H.v_deg_bound), bpMul_zero, hgv0]
        simp [bpZero]
      · have hsum : dU + H.gamma_v - 1 = dU + (H.gamma_v - 1) := by omega
        rw [hsum, bpMul_slice_top hdU.1 (hasDegBound_dy_sub H.v_deg_bound) i0,
            bpMul_slice_top hdU.1 H.v_deg_bound i0]
        unfold upMul
        rw [← finSum_mul_left, ← finSum_mul_left]
        apply finSum_congr; intro a
        simp only [bpDy]
        have h1 : H.gamma_v - 1 + 1 = H.gamma_v := by omega
        rw [h1]
        have h2 : (((r - 1) * H.m * H.gamma_v : Nat) : Int) = (((r - 1) * H.m : Nat) : Int) * (H.gamma_v : Int) := rfl
        rw [h2, ← Int.mul_assoc (U a.val dU) (H.gamma_v : Int), Int.mul_comm (U a.val dU) (H.gamma_v : Int),
            Int.mul_assoc (H.gamma_v : Int), ← Int.mul_assoc (((r - 1) * H.m : Nat) : Int)]
    -- Piece 3: (U * Wy_exp) i0 (dU + gamma_v - 1) = 0
    have hp3 : bpMul U H.Wy_exp i0 (dU + H.gamma_v - 1) = 0 := by
      have hvan := H.Wy_exp_vanishes_top ha_le
      by_cases hgv0 : H.gamma_v = 0
      · have h0 : H.Wy_exp = bpZero := by funext x y; exact hvan x y (Or.inl hgv0)
        rw [h0, bpMul_zero]; rfl
      · by_cases hgv1 : H.gamma_v = 1
        · have h0 : H.Wy_exp = bpZero := by funext x y; exact hvan x y (Or.inr (by omega))
          rw [h0, bpMul_zero]; rfl
        · have hdeg : HasDegBound H.Wy_exp H.sigma_x (H.gamma_v - 2) := by
            intro x y hxy
            cases hxy with
            | inl hx =>
              have h1 := hasDegBound_mul (bpProd_deg_bound H.cs H.dcx H.dcy H.hcs_deg)
                (hasDegBound_sub (hasDegBound_mul (hasDegBound_dy ha_le) H.hbstar_deg)
                  (hasDegBound_mul ha_le (hasDegBound_mono H.hby_deg (Nat.le_refl _) (Nat.sub_le _ 1))))
              have hle_sx : finSumNat H.L H.dcx + (H.dax + H.dbstarx) ≤ H.sigma_x := by
                unfold sigma_x; omega
              have h2 := hasDegBound_scale (H.m : Int) (hasDegBound_mono h1 hle_sx (Nat.le_refl _))
              exact h2 x y (Or.inl hx)
            | inr hy => exact hvan x y (Or.inr (by omega))
          exact (hasDegBound_mul hdU.1 hdeg) i0 (dU + H.gamma_v - 1) (Or.inr (by omega))
    -- Piece 4: (U * Wy_alg) i0 (dU + gamma_v - 1) = (∑ e_l * dcy_l) * (U * v) i0 (dU + gamma_v)
    have hp4 : bpMul U H.Wy_alg i0 (dU + H.gamma_v - 1) =
               finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) * bpMul U H.v i0 (dU + H.gamma_v) := by
      unfold Wy_alg
      rw [bpMul_finSum_left, bpFinSum_apply, ← finSum_mul_right]
      apply finSum_congr; intro l
      rw [bpScale_mul_right]
      simp only [bpScale]
      rw [Int.mul_assoc]
      congr 1
      -- Show bpMul U ((b * bstar * Cne l) * D_y(c_l)) i0 (dU + gamma_v - 1) = (dcy l) * (U * v) i0 (dU + gamma_v)
      by_cases hdl : H.dcy l = 0
      · rw [bpDy_eq_zero_of_deg_zero (hdl ▸ H.hcs_deg l), bpMul_zero, bpMul_zero, hdl]
        simp [bpZero]
      · have hgv_pos : 1 ≤ H.gamma_v := by
          have hle : H.dcy l ≤ finSumNat H.L H.dcy := by
            suffices ∀ (M : Nat) (g : Fin M → Nat) (k : Fin M), g k ≤ finSumNat M g from this H.L H.dcy l
            intro M g k; induction M with
            | zero => exact Fin.elim0 k
            | succ M ihM =>
              simp only [finSumNat]
              by_cases hk : k.val = M
              · have hk' : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hk; subst hk'; exact Nat.le_add_left _ _
              · have hlt : k.val < M := by have := k.isLt; omega
                exact Nat.le_trans (ihM (fun j => g j.castSucc) ⟨k.val, hlt⟩) (Nat.le_add_right _ _)
          unfold gamma_v; omega
        -- Rearrange (b * bstar * Cne l) * D_y(c_l) = (b * bstar) * (Cne l * D_y(c_l))
        have hrearr : bpMul (bpMul (bpMul H.b H.bstar) (H.Cne l)) (bpDy (H.cs l)) =
                      bpMul (bpMul H.b H.bstar) (bpMul (H.Cne l) (bpDy (H.cs l))) :=
          bpMul_assoc (bpMul H.b H.bstar) (H.Cne l) (bpDy (H.cs l))
        rw [hrearr]
        have hsum_y : finSumNat H.L (fun j => if j = l then 0 else H.dcy j) + H.dcy l = finSumNat H.L H.dcy := by
          suffices ∀ (M : Nat) (g : Fin M → Nat) (idx : Fin M),
              finSumNat M (fun j => if j = idx then 0 else g j) + g idx = finSumNat M g from this H.L H.dcy l
          intro M g idx; induction M with
          | zero => exact Fin.elim0 idx
          | succ M ihM =>
            simp only [finSumNat]
            by_cases hidx : idx.val = M
            · have hidx' : idx = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hidx
              subst hidx'; simp only [↓reduceIte, Nat.add_zero]
              have hc : finSumNat M (fun j : Fin M => if j.castSucc = ⟨M, Nat.lt_succ_self M⟩ then 0 else g j.castSucc) =
                        finSumNat M (fun j => g j.castSucc) :=
                finSumNat_congr (fun j => by
                  have hne : j.castSucc ≠ ⟨M, Nat.lt_succ_self M⟩ := fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                  simp [hne])
              rw [hc]
            · have hlt : idx.val < M := by have := idx.isLt; omega
              have hne_last : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ idx := fun heq => hidx (congrArg Fin.val heq).symm
              simp only [hne_last, ↓reduceIte]
              have hc : finSumNat M (fun j : Fin M => if j.castSucc = idx then 0 else g j.castSucc) =
                        finSumNat M (fun j : Fin M => if j = ⟨idx.val, hlt⟩ then 0 else g j.castSucc) :=
                finSumNat_congr (fun j => by
                  by_cases hj : j = ⟨idx.val, hlt⟩
                  · simp [hj]
                  · have hj' : j.castSucc ≠ idx := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
                    simp [hj, hj'])
              rw [hc]
              have hprev := ihM (fun j => g j.castSucc) ⟨idx.val, hlt⟩
              have hgidx : g idx = g (Fin.castSucc ⟨idx.val, hlt⟩) := rfl
              omega
        have hCne_dy_deg : HasDegBound (bpMul (H.Cne l) (bpDy (H.cs l)))
            (finSumNat H.L H.dcx + H.dcx l) (finSumNat H.L H.dcy - 1) := by
          unfold Cne bpProdExcept
          let dcx' : Fin H.L → Nat := fun j => if j = l then 0 else H.dcx j
          let dcy' : Fin H.L → Nat := fun j => if j = l then 0 else H.dcy j
          have h1 := bpProd_deg_bound (fun j => if j = l then bpOne else H.cs j) dcx' dcy'
            (fun j => by dsimp [dcx', dcy']; split; exact hasDegBound_one; exact H.hcs_deg j)
          have h2 := hasDegBound_mul h1 (hasDegBound_dy_sub (H.hcs_deg l))
          have hle_x : finSumNat H.L dcx' ≤ finSumNat H.L H.dcx :=
            finSumNat_le_sum (fun j => by dsimp [dcx']; split; exact Nat.zero_le _; exact Nat.le_refl _)
          have hsum_y' : finSumNat H.L dcy' + H.dcy l = finSumNat H.L H.dcy := hsum_y
          exact hasDegBound_mono h2 (Nat.add_le_add_right hle_x _) (by omega)
        have hbb_deg : HasDegBound (bpMul H.b H.bstar) (H.dbx + H.dbstarx) (H.dby + H.dbstary) :=
          hasDegBound_mul H.hb_deg H.hbstar_deg
        have hprod_deg : HasDegBound (bpMul (bpMul H.b H.bstar) (bpMul (H.Cne l) (bpDy (H.cs l))))
            (H.dbx + H.dbstarx + (finSumNat H.L H.dcx + H.dcx l)) (H.gamma_v - 1) := by
          have hm := hasDegBound_mul hbb_deg hCne_dy_deg
          exact hasDegBound_mono hm (Nat.le_refl _) (by unfold gamma_v; omega)
        have hsum_top : dU + H.gamma_v - 1 = dU + (H.gamma_v - 1) := by omega
        rw [hsum_top, bpMul_slice_top hdU.1 hprod_deg i0, bpMul_slice_top hdU.1 H.v_deg_bound i0]
        unfold upMul
        rw [← finSum_mul_left]
        apply finSum_congr; intro a
        -- Need: (b*bstar * (Cne l * D_y c_l)) x (gamma_v - 1) = (dcy l) * v x gamma_v
        have hslice_v : bpMul (bpMul H.b H.bstar) (bpMul (H.Cne l) (bpDy (H.cs l))) (i0 - a.val) (H.gamma_v - 1) =
                        ((H.dcy l : Nat) : Int) * H.v (i0 - a.val) H.gamma_v := by
          have hgv_split : H.gamma_v - 1 = (H.dby + H.dbstary) + (finSumNat H.L H.dcy - 1) := by
            unfold gamma_v; omega
          rw [hgv_split, bpMul_slice_top hbb_deg hCne_dy_deg (i0 - a.val)]
          unfold v Cprod gamma_v
          rw [bpMul_slice_top hbb_deg (bpProd_deg_bound H.cs H.dcx H.dcy H.hcs_deg) (i0 - a.val)]
          unfold upMul
          rw [← finSum_mul_left]
          apply finSum_congr; intro a2
          have hcs_slice := bpProd_exactYDeg_slice H.cs H.dcx H.dcy H.hcs_deg l (i0 - a.val - a2.val)
          simp only [hdl, ↓reduceIte] at hcs_slice
          unfold Cne at *
          dsimp only
          rw [hcs_slice, ← Int.mul_assoc, Int.mul_comm (bpMul H.b H.bstar a2.val (H.dby + H.dbstary)) ((H.dcy l : Nat) : Int),
              Int.mul_assoc]
        dsimp only
        rw [hslice_v, ← Int.mul_assoc, Int.mul_comm (U a.val dU) ((H.dcy l : Nat) : Int), Int.mul_assoc]
    -- Combine all 4 pieces!
    unfold certOp Wy
    rw [bpMul_add_left]
    simp only [bpAdd, bpSub]
    rw [hp1, hp2, hp3, hp4, Int.zero_add]
    have hcomb : ((H.m * dU : Nat) : Int) * bpMul U H.v i0 (dU + H.gamma_v) -
                 (((r - 1) * H.m * H.gamma_v : Nat) : Int) * bpMul U H.v i0 (dU + H.gamma_v) +
                 finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) * bpMul U H.v i0 (dU + H.gamma_v) =
                 ((((H.m * dU : Nat) : Int) - (((r - 1) * H.m * H.gamma_v : Nat) : Int) +
                   finSum H.L (fun l => H.etildes l * (H.dcy l : Int))) *
                  bpMul U H.v i0 (dU + H.gamma_v)) := by
      rw [← Int.sub_mul, ← Int.add_mul]
    rw [hcomb]
    exact Int.mul_ne_zero hLambda_ne hi0

/-! ==========================================================================
    SECTION 6: Linear System Assembly & Main Bit-Size Bound Theorems
    ========================================================================== -/

/-- Exact forbidden `y`-degree in `{0, ..., s2}` if one exists, else `none`. -/
def skipY (H : HyperExpData) (r s2 : Nat) : Option (Fin (s2 + 1)) :=
  let num : Int := (((r - 1) * H.m * H.gamma_v : Nat) : Int) -
                   finSum H.L (fun l => H.etildes l * (H.dcy l : Int))
  if h1 : 0 ≤ num ∧ num.toNat % H.m = 0 ∧ num.toNat / H.m ≤ s2 then
    some ⟨num.toNat / H.m, Nat.lt_succ_of_le h1.2.2⟩
  else
    none

def phiFlag (H : HyperExpData) (r s2 : Nat) : Nat :=
  if (H.skipY r s2).isSome then 1 else 0

def numAllowedY (H : HyperExpData) (r s2 : Nat) : Nat :=
  s2 + 1 - H.phiFlag r s2

/-- Strictly increasing injection from `Fin (numAllowedY H r s2)` into `Fin (s2 + 1)`
    omitting `skipY H r s2` when present. -/
def yOfIdx (H : HyperExpData) (r s2 : Nat) (k : Fin (H.numAllowedY r s2)) : Fin (s2 + 1) :=
  match h : H.skipY r s2 with
  | none =>
    ⟨k.val, by
      have hk : k.val < H.numAllowedY r s2 := k.isLt
      have hne : H.numAllowedY r s2 = s2 + 1 := by
        unfold numAllowedY phiFlag; rw [h]; simp
      omega⟩
  | some jstar =>
    if hlt : k.val < jstar.val then
      ⟨k.val, Nat.lt_trans hlt jstar.isLt⟩
    else
      ⟨k.val + 1, by
        have hk : k.val < H.numAllowedY r s2 := k.isLt
        have hne : H.numAllowedY r s2 = s2 := by
          unfold numAllowedY phiFlag; rw [h]; simp
        omega⟩

theorem yOfIdx_inj (H : HyperExpData) (r s2 : Nat) (k1 k2 : Fin (H.numAllowedY r s2))
    (h : H.yOfIdx r s2 k1 = H.yOfIdx r s2 k2) : k1 = k2 := by
  have hval := congrArg Fin.val h
  unfold yOfIdx at hval
  split at hval
  · exact Fin.ext hval
  · split at hval <;> split at hval
    · exact Fin.ext hval
    · dsimp at hval; omega
    · dsimp at hval; omega
    · dsimp at hval; exact Fin.ext (by omega)

theorem yOfIdx_not_forbidden (H : HyperExpData) (r s2 : Nat) (k : Fin (H.numAllowedY r s2)) :
    ¬ H.isForbiddenYDeg r (H.yOfIdx r s2 k).val := by
  intro hforb
  unfold isForbiddenYDeg at hforb
  let num : Int := (((r - 1) * H.m * H.gamma_v : Nat) : Int) -
                   finSum H.L (fun l => H.etildes l * (H.dcy l : Int))
  have hmeq : ((H.m * (H.yOfIdx r s2 k).val : Nat) : Int) = num := by
    have h1 : ((H.m * (H.yOfIdx r s2 k).val : Nat) : Int) -
              (((r - 1) * H.m * H.gamma_v : Nat) : Int) +
              finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) = 0 := hforb
    have h2 : num = (((r - 1) * H.m * H.gamma_v : Nat) : Int) -
                    finSum H.L (fun l => H.etildes l * (H.dcy l : Int)) := rfl
    omega
  have hnum_nn : 0 ≤ num := by rw [← hmeq]; exact Int.natCast_nonneg _
  have hnum_toNat : num.toNat = H.m * (H.yOfIdx r s2 k).val := by
    have : (num.toNat : Int) = num := Int.toNat_of_nonneg hnum_nn
    omega
  have hm_pos : 0 < H.m := H.hm_pos
  have hmod : num.toNat % H.m = 0 := by
    rw [hnum_toNat, Nat.mul_mod_right]
  have hdiv : num.toNat / H.m = (H.yOfIdx r s2 k).val := by
    rw [hnum_toNat, Nat.mul_div_cancel_left _ hm_pos]
  have hle : num.toNat / H.m ≤ s2 := by
    rw [hdiv]; exact Nat.lt_succ_iff.mp (H.yOfIdx r s2 k).isLt
  have hcond : 0 ≤ num ∧ num.toNat % H.m = 0 ∧ num.toNat / H.m ≤ s2 := ⟨hnum_nn, hmod, hle⟩
  have hskip : H.skipY r s2 = some ⟨num.toNat / H.m, Nat.lt_succ_of_le hle⟩ := by
    unfold skipY
    dsimp only
    split
    · rfl
    · rename_i hnot; exact absurd hcond hnot
  have hne : (H.yOfIdx r s2 k).val ≠ num.toNat / H.m := by
    unfold yOfIdx
    split
    · rename_i hnone; rw [hnone] at hskip; cases hskip
    · rename_i jstar hsome
      rw [hsome] at hskip
      have hj_eq : jstar.val = num.toNat / H.m := by
        cases hskip; rfl
      split
      · rename_i hlt; dsimp; omega
      · rename_i hge; dsimp; omega
  exact hne hdiv.symm

/-- Linearity of `certOp` with respect to addition, scaling, and finite sums. -/
theorem certOp_add (H : HyperExpData) (r : Nat) (U V : BivPoly) :
    H.certOp r (bpAdd U V) = bpAdd (H.certOp r U) (H.certOp r V) := by
  have hdy : bpDy (bpAdd U V) = bpAdd (bpDy U) (bpDy V) := by
    funext i j; simp only [bpDy, bpAdd, Int.mul_add]
  unfold certOp
  rw [hdy, bpMul_add_right, bpMul_add_right, bpMul_add_right]
  funext i j; simp only [bpAdd, bpSub, bpScale]; rw [Int.mul_add, Int.mul_add]; omega

theorem certOp_scale (H : HyperExpData) (r : Nat) (c : Int) (U : BivPoly) :
    H.certOp r (bpScale c U) = bpScale c (H.certOp r U) := by
  have hdy : bpDy (bpScale c U) = bpScale c (bpDy U) := by
    funext i j; simp only [bpDy, bpScale]
    rw [← Int.mul_assoc, Int.mul_comm ((j + 1 : Nat) : Int) c, Int.mul_assoc]
  unfold certOp
  rw [hdy, bpScale_mul_left, bpScale_mul_left, bpScale_mul_left]
  funext i j; simp only [bpAdd, bpSub, bpScale]
  rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (H.m : Int) c, Int.mul_assoc,
      ← Int.mul_assoc (((r - 1) * H.m : Nat) : Int) c, Int.mul_comm (((r - 1) * H.m : Nat) : Int) c, Int.mul_assoc]

theorem certOp_zero (H : HyperExpData) (r : Nat) : H.certOp r bpZero = bpZero := by
  have hdy : bpDy bpZero = bpZero := by funext i j; simp [bpDy, bpZero]
  unfold certOp
  rw [hdy, bpZero_mul, bpZero_mul, bpZero_mul]
  funext i j; simp [bpAdd, bpSub, bpScale, bpZero]

theorem certOp_finSum (H : HyperExpData) (r n : Nat) (f : Fin n → BivPoly) :
    H.certOp r (bpFinSum n f) = bpFinSum n (fun k => H.certOp r (f k)) := by
  induction n with
  | zero => exact H.certOp_zero r
  | succ n ih =>
    simp only [bpFinSum]
    rw [H.certOp_add, ih]

/-- Flatten a 2D `finSum` over `Fin a × Fin b` into a 1D `finSum` over `Fin (a * b)`. -/
theorem finSum_prod (a b : Nat) (f : Fin a → Fin b → Int) :
    finSum (a * b) (fun idx =>
      have hb : 0 < b := by
        by_cases h0 : b = 0
        · subst h0; simp at idx; exact Fin.elim0 idx
        · omega
      f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩
        ⟨idx.val % b, Nat.mod_lt idx.val hb⟩) =
    finSum a (fun i => finSum b (fun j => f i j)) := by
  induction a with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    have htr : ∀ (N : Nat) (hN : N = 0) (g : Fin N → Int), finSum N g = 0 := by
      intro N hN g; subst hN; rfl
    exact htr (0 * b) h0 _
  | succ a ih =>
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.mul_zero, finSum, Int.add_zero]
      exact (finSum_zero a).symm
    · have hb : 0 < b := Nat.pos_of_ne_zero hb0
      have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
      have htr : ∀ (N1 N2 : Nat) (heq : N1 = N2) (G : Nat → Int),
          finSum N1 (fun k => G k.val) = finSum N2 (fun k => G k.val) := by
        intro N1 N2 heq G; subst heq; rfl
      let G : Nat → Int := fun k =>
        if hlt : k / b < a + 1 then f ⟨k / b, hlt⟩ ⟨k % b, Nat.mod_lt k hb⟩ else 0
      have hL : finSum ((a + 1) * b) (fun idx =>
          f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm (a + 1) b ▸ idx.isLt)⟩
            ⟨idx.val % b, Nat.mod_lt idx.val hb⟩) =
          finSum ((a + 1) * b) (fun idx => G idx.val) := by
        apply finSum_congr; intro idx
        have hlt : idx.val / b < a + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (a + 1) b ▸ idx.isLt)
        simp [G, hlt]
      rw [hL, htr ((a + 1) * b) (a * b + b) hmul G, finSum_split (a * b) b]
      simp only [finSum]
      congr 1
      · rw [← ih (fun i j => f i.castSucc j)]
        apply finSum_congr; intro idx
        have hlt : idx.val / b < a := Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)
        have hlt' : idx.val / b < a + 1 := Nat.lt_succ_of_lt hlt
        simp only [G, hlt', ↓reduceDIte]
        rfl
      · apply finSum_congr; intro j
        have hdiv : (a * b + j.val) / b = a := by
          rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (a * b + j.val) % b = j.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hlt' : (a * b + j.val) / b < a + 1 := by rw [hdiv]; exact Nat.lt_succ_self a
        simp only [G, hlt', ↓reduceDIte]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod

/-- Flatten a 2D `finSumNat` over `Fin a × Fin b` into a 1D `finSumNat` over `Fin (a * b)`. -/
theorem finSumNat_prod (a b : Nat) (f : Fin a → Fin b → Nat) :
    finSumNat (a * b) (fun idx =>
      have hb : 0 < b := by
        by_cases h0 : b = 0
        · subst h0; simp at idx; exact Fin.elim0 idx
        · omega
      f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩
        ⟨idx.val % b, Nat.mod_lt idx.val hb⟩) =
    finSumNat a (fun i => finSumNat b (fun j => f i j)) := by
  have hsplit : ∀ x y (g : Fin (x + y) → Nat),
      finSumNat (x + y) g =
      finSumNat x (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right x y)⟩) +
      finSumNat y (fun j => g ⟨x + j.val, Nat.add_lt_add_left j.isLt x⟩) := by
    intro x y g; induction y with
    | zero => simp only [Nat.add_zero, finSumNat, Nat.add_zero]; exact finSumNat_congr (fun _ => rfl)
    | succ y ihy =>
      simp only [Nat.add_succ, finSumNat]
      change finSumNat (x + y) (fun i => g i.castSucc) + g ⟨x + y, _⟩ = _
      rw [ihy (fun i => g i.castSucc)]
      have h1 : finSumNat x (fun i => g (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right x y)⟩)) =
                finSumNat x (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right x (y + 1))⟩) :=
        finSumNat_congr (fun _ => rfl)
      have h2 : finSumNat y (fun j => g (Fin.castSucc ⟨x + j.val, Nat.add_lt_add_left j.isLt x⟩)) =
                finSumNat y (fun i => g ⟨x + i.castSucc.val, Nat.add_lt_add_left i.castSucc.isLt x⟩) :=
        finSumNat_congr (fun _ => rfl)
      rw [h1, h2, Nat.add_assoc]
  induction a with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    have htr : ∀ (N : Nat) (hN : N = 0) (g : Fin N → Nat), finSumNat N g = 0 := by
      intro N hN g; subst hN; rfl
    exact htr (0 * b) h0 _
  | succ a ih =>
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.mul_zero, finSumNat, Nat.add_zero]
      rw [finSumNat_const, Nat.mul_zero]
    · have hb : 0 < b := Nat.pos_of_ne_zero hb0
      have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
      have htr : ∀ (N1 N2 : Nat) (heq : N1 = N2) (G : Nat → Nat),
          finSumNat N1 (fun k => G k.val) = finSumNat N2 (fun k => G k.val) := by
        intro N1 N2 heq G; subst heq; rfl
      let G : Nat → Nat := fun k =>
        if hlt : k / b < a + 1 then f ⟨k / b, hlt⟩ ⟨k % b, Nat.mod_lt k hb⟩ else 0
      have hL : finSumNat ((a + 1) * b) (fun idx =>
          f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm (a + 1) b ▸ idx.isLt)⟩
            ⟨idx.val % b, Nat.mod_lt idx.val hb⟩) =
          finSumNat ((a + 1) * b) (fun idx => G idx.val) := by
        apply finSumNat_congr; intro idx
        have hlt : idx.val / b < a + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (a + 1) b ▸ idx.isLt)
        simp [G, hlt]
      rw [hL, htr ((a + 1) * b) (a * b + b) hmul G, hsplit (a * b) b]
      simp only [finSumNat]
      congr 1
      · rw [← ih (fun i j => f i.castSucc j)]
        apply finSumNat_congr; intro idx
        have hlt : idx.val / b < a := Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)
        have hlt' : idx.val / b < a + 1 := Nat.lt_succ_of_lt hlt
        simp only [G, hlt', ↓reduceDIte]
        rfl
      · apply finSumNat_congr; intro j
        have hdiv : (a * b + j.val) / b = a := by
          rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (a * b + j.val) % b = j.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hlt' : (a * b + j.val) / b < a + 1 := by rw [hdiv]; exact Nat.lt_succ_self a
        simp only [G, hlt', ↓reduceDIte]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod

/-- Window bound for `finSumNat`: if `g` is zero outside `[lo, lo + K)`, then `finSumNat n g ≤ K * B`. -/
theorem finSumNat_window {n : Nat} (g : Fin n → Nat) (lo K B : Nat)
    (hzero : ∀ a : Fin n, a.val < lo ∨ lo + K ≤ a.val → g a = 0)
    (hbound : ∀ a : Fin n, g a ≤ B) :
    finSumNat n g ≤ K * B := by
  suffices ∀ (m : Nat) (h : Fin m → Nat),
      (∀ a : Fin m, a.val < lo ∨ lo + K ≤ a.val → h a = 0) →
      (∀ a : Fin m, h a ≤ B) →
      finSumNat m h ≤ min K (m - lo) * B by
    exact Nat.le_trans (this n g hzero hbound) (Nat.mul_le_mul_right B (Nat.min_le_left K (n - lo)))
  intro m h hh0 hhB
  induction m with
  | zero => simp [finSumNat]
  | succ m ih =>
    simp only [finSumNat]
    have hprev := ih (fun a => h a.castSucc) (fun a ha => hh0 a.castSucc ha) (fun a => hhB a.castSucc)
    by_cases hlt : m < lo
    · rw [hh0 _ (Or.inl hlt), Nat.add_zero]
      have h1 : m - lo = 0 := by omega
      have h2 : m + 1 - lo = 0 := by omega
      rw [h1] at hprev; rw [h2]; exact hprev
    · by_cases hge : lo + K ≤ m
      · rw [hh0 _ (Or.inr hge), Nat.add_zero]
        have h1 : min K (m - lo) = K := Nat.min_eq_left (by omega)
        have h2 : min K (m + 1 - lo) = K := Nat.min_eq_left (by omega)
        rw [h1] at hprev; rw [h2]; exact hprev
      · have hlast := hhB ⟨m, Nat.lt_succ_self m⟩
        have h1 : min K (m - lo) = m - lo := Nat.min_eq_right (by omega)
        have h2 : min K (m + 1 - lo) = (m - lo) + 1 := by
          have : m + 1 - lo = (m - lo) + 1 := by omega
          rw [this]; exact Nat.min_eq_right (by omega)
        rw [h1] at hprev; rw [h2, Nat.succ_mul]
        exact Nat.add_le_add hprev hlast

/-- Linear system dimensions for order `r` and degree `d`. -/
def sysEx (H : HyperExpData) (r d : Nat) : Nat := H.dx0 + d + r * H.sigma_x
def sysEy (H : HyperExpData) (r : Nat) : Nat := H.dy0 + r * H.gamma
def sysE (H : HyperExpData) (r d : Nat) : Nat := (H.sysEx r d + 1) * (H.sysEy r + 1)
def sysS1 (H : HyperExpData) (r d : Nat) : Nat := H.dx0 + d + (r - 1) * H.sigma_x
def sysS2 (H : HyperExpData) (r : Nat) : Nat := H.dy0 + (r - 1) * H.gamma + 1
def sysVP (r d : Nat) : Nat := (r + 1) * (d + 1)
def sysVQ (H : HyperExpData) (r d : Nat) : Nat :=
  (H.sysS1 r d + 1) * H.numAllowedY r (H.sysS2 r)

/-- Row-sum bounds `R_P` (telescoper block) and `R_Q` (certificate block). -/
def rowBoundP (H : HyperExpData) (H0 Hv HWx r d : Nat) : Nat :=
  max 1 (sysVP r d * (H0 * (H.stepFactor Hv HWx r) ^ r))

def rowBoundQ (H : HyperExpData) (Hv HWy r : Nat) : Nat :=
  max 1 ((H.sigma_x + 1) * (H.gamma + 1) * H.certHeightBound Hv HWy r (H.sysS2 r))

/-- **MAIN THEOREM (Resolution of Problem 4 of Chen & Kauers, arXiv:1609.03768)**:
    For ANY general bivariate hyperexponential term
        `h(x, y) = c_0(x, y) * exp(a(x, y) / b(x, y)) * prod_{l=1}^L c_l(x, y)^{e_l / m}`
    over `Z[x, y]` with height bounds `H0, Hv, HWx, HWy` on `c_0, v, W_x, W_y`,
    and ANY order `r ≥ 1` and degree `d` in the admissible order-degree region
    `sysE H r d < sysVP r d + sysVQ H r d`, there exists a **nonzero** telescoper
        `P = ∑_{i=0}^r ∑_{j=0}^d P_{i,j} x^j D_x^i ∈ Z[x][D_x] \ {0}`
    for `h` whose every integer coefficient `P_{i,j}` has bit length bounded by
        `bitLen |P_{i,j}| ≤ siegelBitBound E V_P V_Q R_P R_Q`. -/
theorem hyperexp_telescoper_bitsize_bound (H : HyperExpData)
    (H0 Hv HWx HWy r d : Nat)
    (hH0 : HeightBound H.c0 H0)
    (hHv : HeightBound H.v Hv)
    (hHWx : HeightBound H.Wx HWx)
    (hHWy : HeightBound H.Wy HWy)
    (hr : 1 ≤ r)
    (hSurplus : H.sysE r d < sysVP r d + H.sysVQ r d) :
    ∃ P : Fin (r + 1) → Fin (d + 1) → Int,
      H.IsTelescoper r d P ∧
      ∀ (i : Fin (r + 1)) (j : Fin (d + 1)),
        bitLen (P i j).natAbs ≤
          siegelBitBound (H.sysE r d) (sysVP r d) (H.sysVQ r d)
            (H.rowBoundP H0 Hv HWx r d) (H.rowBoundQ Hv HWy r) := by
  let Ex := H.sysEx r d
  let Ey := H.sysEy r
  let E := H.sysE r d
  let s1 := H.sysS1 r d
  let s2 := H.sysS2 r
  let nY := H.numAllowedY r s2
  let V_P := sysVP r d
  let V_Q := H.sysVQ r d
  let R_P := H.rowBoundP H0 Hv HWx r d
  let R_Q := H.rowBoundQ Hv HWy r
  have hEy_pos : 0 < Ey + 1 := Nat.succ_pos Ey
  have hd_pos : 0 < d + 1 := Nat.succ_pos d
  have hnY_pos : 0 < nY := by
    dsimp [nY, numAllowedY, phiFlag, s2, sysS2]
    split <;> omega
  -- Construct the integer matrix `M : Fin E → Fin (V_P + V_Q) → Int`
  let M : Fin E → Fin (V_P + V_Q) → Int := fun row col =>
    let px : Nat := row.val / (Ey + 1)
    let py : Nat := row.val % (Ey + 1)
    if hcol : col.val < V_P then
      let i : Nat := col.val / (d + 1)
      let j : Nat := col.val % (d + 1)
      bpShiftXY j 0 (H.N_tilde r i) px py
    else
      -(H.certOp r (bpMonom ((col.val - V_P) / nY)
        (H.yOfIdx r s2 ⟨(col.val - V_P) % nY, Nat.mod_lt (col.val - V_P) hnY_pos⟩).val) px py)
  -- Verify row-sum bound on the telescoper block `V_P`
  have hRP_bound : ∀ row : Fin E,
      finSumNat V_P (fun j => (M row ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs) ≤ R_P := by
    intro row
    have h1 : finSumNat V_P (fun j => (M row ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right V_P V_Q)⟩).natAbs) ≤
              finSumNat V_P (fun _ => H0 * (H.stepFactor Hv HWx r) ^ r) := by
      apply finSumNat_le_sum; intro colP
      dsimp [M]
      simp only [colP.isLt]
      have hi_le : colP.val / (d + 1) ≤ r := by
        have hlt : colP.val / (d + 1) < r + 1 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) (d + 1) ▸ colP.isLt)
        omega
      exact heightBound_shiftXY (colP.val % (d + 1)) 0
        (H.N_tilde_height_bound H0 Hv HWx r hH0 hHv hHWx (colP.val / (d + 1)) hi_le) _ _
    rw [finSumNat_const] at h1
    exact Nat.le_trans h1 (Nat.le_max_right 1 _)
  -- Verify row-sum bound on the certificate block `V_Q`
  have hRQ_bound : ∀ row : Fin E,
      finSumNat V_Q (fun j => (M row ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs) ≤ R_Q := by
    intro row
    let px := row.val / (Ey + 1)
    let py := row.val % (Ey + 1)
    let B_Q := H.certHeightBound Hv HWy r s2
    have hflat : finSumNat V_Q (fun j => (M row ⟨V_P + j.val, Nat.add_lt_add_left j.isLt V_P⟩).natAbs) =
                 finSumNat (s1 + 1) (fun u => finSumNat nY (fun k =>
                   (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs)) := by
      rw [← finSumNat_prod (s1 + 1) nY]
      apply finSumNat_congr; intro colQ
      dsimp [M]
      have hnot : ¬ (V_P + colQ.val < V_P) := by omega
      have hsub : V_P + colQ.val - V_P = colQ.val := by omega
      simp [hnot, hsub, px, py]
    rw [hflat]
    -- Outer window in u: nonzero only when px - sigma_x ≤ u ≤ px (window width sigma_x + 1)
    have houter : finSumNat (s1 + 1) (fun u => finSumNat nY (fun k =>
        (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs)) ≤
        (H.sigma_x + 1) * ((H.gamma + 1) * B_Q) := by
      apply finSumNat_window _ (px - H.sigma_x) (H.sigma_x + 1) ((H.gamma + 1) * B_Q)
      · intro u hu
        have hu_out : u.val + H.sigma_x < px ∨ px < u.val := by omega
        have hzero_all : ∀ k : Fin nY, (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs = 0 := by
          intro k
          cases hu_out with
          | inl hgt =>
            have h0 := (H.certOp_monom_deg_bound r u.val (H.yOfIdx r s2 k).val) px py (Or.inl hgt)
            rw [h0]; rfl
          | inr hlt =>
            rw [H.certOp_monom_eq]
            have hnot2 : ¬ (u.val ≤ px ∧ (H.yOfIdx r s2 k).val ≤ py) := fun h => by omega
            simp only [bpAdd, bpSub, bpScale, bpShiftXY, hnot2, ↓reduceIte]
            split
            · simp [bpZero]
            · simp [bpScale, bpShiftXY, show ¬(u.val ≤ px) by omega]
        have hsum0 : finSumNat nY (fun k => (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs) =
                     finSumNat nY (fun _ => 0) := finSumNat_congr hzero_all
        rw [hsum0, finSumNat_const, Nat.mul_zero]
      · intro u
        -- Inner window in k: yOfIdx is strictly increasing, so we bound by sum over all w ∈ Fin (s2 + 1)!
        -- Specifically, bound ∑_{k < nY} f(yOfIdx k) ≤ ∑_{w ≤ s2} f(w) ≤ (gamma + 1) * B_Q!
        have hinj_le : finSumNat nY (fun k => (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs) ≤
                       finSumNat (s2 + 1) (fun w => (H.certOp r (bpMonom u.val w.val) px py).natAbs) := by
          cases hs : H.skipY r s2 with
          | none =>
            have hnY_eq : nY = s2 + 1 := by
              dsimp [nY, numAllowedY, phiFlag]; rw [hs]; simp
            have hL : finSumNat nY (fun k => (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs) =
                      finSumNat nY (fun k => (H.certOp r (bpMonom u.val k.val) px py).natAbs) := by
              apply finSumNat_congr; intro k
              have hyk : (H.yOfIdx r s2 k).val = k.val := by
                unfold yOfIdx
                split
                · rfl
                · rename_i jstar hsome; rw [hs] at hsome; cases hsome
              rw [hyk]
            have htr : ∀ (N1 N2 : Nat) (heq : N1 = N2) (G : Nat → Nat),
                finSumNat N1 (fun k => G k.val) = finSumNat N2 (fun k => G k.val) := by
              intro N1 N2 heq G; subst heq; rfl
            rw [hL, htr nY (s2 + 1) hnY_eq (fun w => (H.certOp r (bpMonom u.val w) px py).natAbs)]
            exact Nat.le_refl _
          | some jstar =>
            have hnY_eq : nY = s2 := by
              dsimp [nY, numAllowedY, phiFlag]; rw [hs]; simp
            suffices ∀ (M : Nat) (skip : Fin (M + 1)) (F : Nat → Nat),
                finSumNat M (fun k => F (if k.val < skip.val then k.val else k.val + 1)) ≤
                finSumNat (M + 1) (fun w => F w.val) by
              have h1 := this s2 jstar (fun w => (H.certOp r (bpMonom u.val w) px py).natAbs)
              have htr : ∀ (N1 N2 : Nat) (heq : N1 = N2) (G : Nat → Nat),
                  finSumNat N1 (fun k => G k.val) = finSumNat N2 (fun k => G k.val) := by
                intro N1 N2 heq G; subst heq; rfl
              have hL : finSumNat nY (fun k => (H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py).natAbs) =
                  finSumNat nY (fun k => (H.certOp r (bpMonom u.val (if k.val < jstar.val then k.val else k.val + 1)) px py).natAbs) := by
                apply finSumNat_congr; intro k
                have hyk : (H.yOfIdx r s2 k).val = (if k.val < jstar.val then k.val else k.val + 1) := by
                  unfold yOfIdx
                  split
                  · rename_i hnone; rw [hs] at hnone; cases hnone
                  · rename_i j2 hsome
                    rw [hs] at hsome
                    have hj_eq : j2 = jstar := Option.some.inj hsome.symm
                    subst hj_eq
                    split <;> rfl
                rw [hyk]
              rw [hL, htr nY s2 hnY_eq (fun k => (H.certOp r (bpMonom u.val (if k < jstar.val then k else k + 1)) px py).natAbs)]
              exact h1
            intro M skip F
            induction M with
            | zero => simp [finSumNat]
            | succ M ihM =>
              by_cases hlast : skip.val = M + 1
              · have hcongr : finSumNat (M + 1) (fun k : Fin (M + 1) => F (if k.val < skip.val then k.val else k.val + 1)) =
                              finSumNat (M + 1) (fun w : Fin (M + 1) => F w.val) := by
                  apply finSumNat_congr; intro k
                  have hlt : k.val < skip.val := by have := k.isLt; omega
                  simp [hlt]
                change finSumNat (M + 1) (fun k : Fin (M + 1) => F (if k.val < skip.val then k.val else k.val + 1)) ≤
                       finSumNat (M + 1) (fun w : Fin (M + 1) => F w.val) + F (M + 1)
                rw [hcongr]
                exact Nat.le_add_right _ _
              · have hlt : skip.val < M + 1 := by have := skip.isLt; omega
                change finSumNat M (fun k => F (if k.val < skip.val then k.val else k.val + 1)) +
                       F (if M < skip.val then M else M + 1) ≤
                       finSumNat (M + 1) (fun w => F w.val) + F (M + 1)
                have hnotM : ¬ (M < skip.val) := by omega
                simp only [hnotM, ↓reduceIte]
                exact Nat.add_le_add_right (ihM ⟨skip.val, hlt⟩) (F (M + 1))
        refine Nat.le_trans hinj_le ?_
        -- Now apply finSumNat_window on w ∈ [py + 1 - gamma, py + 1] (width gamma + 1)!
        apply finSumNat_window _ (py + 1 - H.gamma) (H.gamma + 1) B_Q
        · intro w hw
          have hgpos : 1 ≤ H.gamma := H.hgamma_pos
          have hw_out : w.val + H.gamma - 1 < py ∨ py + 1 < w.val := by omega
          cases hw_out with
          | inl hgt =>
            have h0 := (H.certOp_monom_deg_bound r u.val w.val) px py (Or.inr hgt)
            rw [h0]; rfl
          | inr hlt =>
            rw [H.certOp_monom_eq]
            have hnot2 : ¬ (u.val ≤ px ∧ w.val ≤ py) := fun h => by omega
            simp only [bpAdd, bpSub, bpScale, bpShiftXY, hnot2, ↓reduceIte]
            split
            · simp [bpZero]
            · simp [bpScale, bpShiftXY, show ¬(w.val - 1 ≤ py) by omega]
        · intro w
          exact H.certOp_monom_height_bound Hv HWy r s2 u.val w.val hHv hHWy (Nat.lt_succ_iff.mp w.isLt) _ _
    have hassoc : (H.sigma_x + 1) * ((H.gamma + 1) * B_Q) = (H.sigma_x + 1) * (H.gamma + 1) * B_Q := by
      rw [Nat.mul_assoc]
    exact Nat.le_trans (hassoc ▸ houter) (Nat.le_max_right 1 _)
  -- Apply Weighted Siegel's Lemma (`weighted_siegel_bitsize`)!
  obtain ⟨z, hker, hnz, hbits⟩ := weighted_siegel_bitsize M R_P R_Q
    (Nat.le_max_left 1 _) (Nat.le_max_left 1 _) hSurplus hRP_bound hRQ_bound
  -- Unpack `z` into telescoper `P` and certificate numerator `U`
  let P : Fin (r + 1) → Fin (d + 1) → Int := fun i j =>
    z ⟨i.val * (d + 1) + j.val, by
      have h1 : i.val * (d + 1) + j.val < (r + 1) * (d + 1) := by
        have hlt1 : i.val * (d + 1) + j.val < i.val * (d + 1) + (d + 1) := Nat.add_lt_add_left j.isLt _
        have hlt2 : i.val * (d + 1) + (d + 1) = (i.val + 1) * (d + 1) := (Nat.succ_mul i.val (d + 1)).symm
        have hlt3 : (i.val + 1) * (d + 1) ≤ (r + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) i.isLt
        exact Nat.lt_of_lt_of_le (hlt2 ▸ hlt1) hlt3
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right V_P V_Q)⟩
  let q : Fin (s1 + 1) → Fin nY → Int := fun u k =>
    z ⟨V_P + (u.val * nY + k.val), by
      have h1 : u.val * nY + k.val < (s1 + 1) * nY := by
        have hlt1 : u.val * nY + k.val < u.val * nY + nY := Nat.add_lt_add_left k.isLt _
        have hlt2 : u.val * nY + nY = (u.val + 1) * nY := (Nat.succ_mul u.val nY).symm
        have hlt3 : (u.val + 1) * nY ≤ (s1 + 1) * nY := Nat.mul_le_mul_right nY u.isLt
        exact Nat.lt_of_lt_of_le (hlt2 ▸ hlt1) hlt3
      exact Nat.add_lt_add_left h1 V_P⟩
  let U : BivPoly := bpFinSum (s1 + 1) (fun u =>
    bpFinSum nY (fun k => bpScale (q u k) (bpMonom u.val (H.yOfIdx r s2 k).val)))
  -- Prove `H.teleOp r d P = H.certOp r U`!
  have hEq : H.teleOp r d P = H.certOp r U := by
    have htele_deg : HasDegBound (H.teleOp r d P) Ex Ey := by
      unfold teleOp
      apply bpFinSum_deg_bound; intro i
      apply bpFinSum_deg_bound; intro j
      apply hasDegBound_scale
      have h1 := hasDegBound_shiftXY j.val 0 (H.N_tilde_deg_bound r i.val (Nat.lt_succ_iff.mp i.isLt))
      exact hasDegBound_mono h1 (by dsimp [Ex, sysEx]; have := j.isLt; omega) (by dsimp [Ey, sysEy]; omega)
    have hcert_deg : HasDegBound (H.certOp r U) Ex Ey := by
      dsimp [U]
      rw [H.certOp_finSum]
      apply bpFinSum_deg_bound; intro u
      rw [H.certOp_finSum]
      apply bpFinSum_deg_bound; intro k
      rw [H.certOp_scale]
      apply hasDegBound_scale
      have h1 := H.certOp_monom_deg_bound r u.val (H.yOfIdx r s2 k).val
      have hs1_eq : s1 + H.sigma_x = Ex := by
        dsimp [s1, sysS1, Ex, sysEx]
        have hrm : (r - 1) * H.sigma_x + H.sigma_x = r * H.sigma_x := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hs2_eq : s2 + H.gamma - 1 = Ey := by
        dsimp [s2, sysS2, Ey, sysEy]
        have hrm : (r - 1) * H.gamma + H.gamma = r * H.gamma := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      have hu_le : u.val ≤ s1 := Nat.lt_succ_iff.mp u.isLt
      have hw_le : (H.yOfIdx r s2 k).val ≤ s2 := Nat.lt_succ_iff.mp (H.yOfIdx r s2 k).isLt
      exact hasDegBound_mono h1 (by omega) (by omega)
    funext px py
    by_cases hbound : Ex < px ∨ Ey < py
    · rw [htele_deg px py hbound, hcert_deg px py hbound]
    · have hpx : px ≤ Ex := by omega
      have hpy : py ≤ Ey := by omega
      let row : Fin E := ⟨px * (Ey + 1) + py, by
        have h1 : px * (Ey + 1) + py < px * (Ey + 1) + (Ey + 1) := Nat.add_lt_add_left (by omega) _
        have h2 : px * (Ey + 1) + (Ey + 1) = (px + 1) * (Ey + 1) := (Nat.succ_mul px (Ey + 1)).symm
        have h3 : (px + 1) * (Ey + 1) ≤ (Ex + 1) * (Ey + 1) := Nat.mul_le_mul_right (Ey + 1) (by omega)
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩
      have hrow_div : row.val / (Ey + 1) = px := by
        dsimp [row]; rw [Nat.mul_comm px (Ey + 1), Nat.mul_add_div hEy_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hrow_mod : row.val % (Ey + 1) = py := by
        dsimp [row]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hker_row := hker row
      rw [finSum_split V_P V_Q] at hker_row
      -- Identify first sum with `H.teleOp r d P px py`
      have hsumP : finSum V_P (fun colP => M row ⟨colP.val, Nat.lt_of_lt_of_le colP.isLt (Nat.le_add_right V_P V_Q)⟩ *
            z ⟨colP.val, Nat.lt_of_lt_of_le colP.isLt (Nat.le_add_right V_P V_Q)⟩) =
            H.teleOp r d P px py := by
        unfold teleOp
        rw [bpFinSum_apply]
        have h2 : finSum (r + 1) (fun i => bpFinSum (d + 1) (fun j => bpScale (P i j) (bpShiftXY j.val 0 (H.N_tilde r i.val))) px py) =
                  finSum (r + 1) (fun i => finSum (d + 1) (fun j => P i j * bpShiftXY j.val 0 (H.N_tilde r i.val) px py)) := by
          apply finSum_congr; intro i
          rw [bpFinSum_apply]
          rfl
        rw [h2, ← finSum_prod (r + 1) (d + 1)]
        apply finSum_congr; intro colP
        dsimp [M, P]
        have hlt : colP.val < V_P := colP.isLt
        simp [hlt, hrow_div, hrow_mod]
        have hdm : colP.val / (d + 1) * (d + 1) + colP.val % (d + 1) = colP.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod colP.val (d + 1)
        rw [Int.mul_comm]
        congr 2; exact Fin.ext hdm.symm
      -- Identify second sum with `-(H.certOp r U px py)`
      have hsumQ : finSum V_Q (fun colQ => M row ⟨V_P + colQ.val, Nat.add_lt_add_left colQ.isLt V_P⟩ *
            z ⟨V_P + colQ.val, Nat.add_lt_add_left colQ.isLt V_P⟩) =
            -(H.certOp r U px py) := by
        dsimp [U]
        rw [H.certOp_finSum, bpFinSum_apply]
        have h2 : finSum (s1 + 1) (fun u => H.certOp r (bpFinSum nY (fun k => bpScale (q u k) (bpMonom u.val (H.yOfIdx r s2 k).val))) px py) =
                  finSum (s1 + 1) (fun u => finSum nY (fun k => q u k * H.certOp r (bpMonom u.val (H.yOfIdx r s2 k).val) px py)) := by
          apply finSum_congr; intro u
          rw [H.certOp_finSum, bpFinSum_apply]
          apply finSum_congr; intro k
          rw [H.certOp_scale]; rfl
        rw [h2, ← finSum_prod (s1 + 1) nY]
        have hneg : ∀ (n : Nat) (f : Fin n → Int), -(finSum n f) = finSum n (fun k => -(f k)) := by
          intro n f; induction n with
          | zero => simp [finSum]
          | succ n ihn => simp only [finSum]; rw [← ihn]; omega
        rw [hneg]
        apply finSum_congr; intro colQ
        dsimp [M, q]
        have hnot : ¬ (V_P + colQ.val < V_P) := by omega
        have hsub : V_P + colQ.val - V_P = colQ.val := by omega
        have hdm : colQ.val / nY * nY + colQ.val % nY = colQ.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod colQ.val nY
        simp [hnot, hrow_div, hrow_mod, hsub]
        rw [Int.mul_comm, Int.mul_neg]
        congr 1
        congr 2
        apply Fin.ext; dsimp; omega
      rw [hsumP, hsumQ] at hker_row
      omega
  -- Prove `P` is nonzero using `certOp_ne_zero`!
  have hP_nz : ∃ i j, P i j ≠ 0 := by
    by_cases hP : ∃ i j, P i j ≠ 0
    · exact hP
    · exfalso
      -- If P = 0, then teleOp = 0, and q ≠ 0, so U ≠ 0, so certOp r U ≠ 0, contradiction!
      have hP0 : ∀ i j, P i j = 0 := by
        intro i j
        by_cases h0 : P i j = 0; exact h0; exact absurd ⟨i, j, h0⟩ hP
      have htele0 : H.teleOp r d P = bpZero := by
        funext px py; unfold teleOp; rw [bpFinSum_apply]
        refine Eq.trans ?_ (finSum_zero (r + 1))
        apply finSum_congr; intro i
        rw [bpFinSum_apply]
        refine Eq.trans ?_ (finSum_zero (d + 1))
        apply finSum_congr; intro j
        simp [bpScale, hP0 i j]
      -- Find nonzero entry of q
      obtain ⟨j0, hj0⟩ := hnz
      have hj0_ge : V_P ≤ j0.val := by
        by_cases hlt : j0.val < V_P
        · let i : Fin (r + 1) := ⟨j0.val / (d + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) (d + 1) ▸ hlt)⟩
          let j : Fin (d + 1) := ⟨j0.val % (d + 1), Nat.mod_lt j0.val hd_pos⟩
          have heq : P i j = z j0 := by
            dsimp [P, i, j]; congr 1; apply Fin.ext
            dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod j0.val (d + 1)
          exact absurd (heq.symm.trans (hP0 i j)) hj0
        · omega
      let cQ := j0.val - V_P
      have hcQ_lt : cQ < V_Q := by have := j0.isLt; omega
      let u0 : Fin (s1 + 1) := ⟨cQ / nY, Nat.div_lt_of_lt_mul (Nat.mul_comm (s1 + 1) nY ▸ hcQ_lt)⟩
      let k0 : Fin nY := ⟨cQ % nY, Nat.mod_lt cQ hnY_pos⟩
      have hq_ne : q u0 k0 ≠ 0 := by
        have heq : q u0 k0 = z j0 := by
          dsimp [q, u0, k0]; congr 1; apply Fin.ext; dsimp
          have hdm : cQ / nY * nY + cQ % nY = cQ := by rw [Nat.mul_comm]; exact Nat.div_add_mod cQ nY
          have hcQ_def : cQ = j0.val - V_P := rfl
          omega
        rw [heq]; exact hj0
      -- Evaluate U at (u0, yOfIdx k0) to see U is nonzero!
      have hU_at : U u0.val (H.yOfIdx r s2 k0).val = q u0 k0 := by
        dsimp [U]
        rw [bpFinSum_apply]
        rw [finSum_single u0]
        · rw [bpFinSum_apply, finSum_single k0]
          · simp [bpScale, bpMonom]
          · intro k hk
            simp only [bpScale, bpMonom]
            have hne : (H.yOfIdx r s2 k0).val ≠ (H.yOfIdx r s2 k).val := fun heq =>
              hk (H.yOfIdx_inj r s2 k k0 (Fin.ext heq.symm))
            simp [hne]
        · intro u hu
          rw [bpFinSum_apply]
          refine Eq.trans ?_ (finSum_zero nY)
          apply finSum_congr; intro k
          simp only [bpScale, bpMonom]
          have hne : u0.val ≠ u.val := fun heq => hu (Fin.ext heq.symm)
          simp [hne]
      have hU_nz : IsNonZero U := ⟨u0.val, (H.yOfIdx r s2 k0).val, hU_at ▸ hq_ne⟩
      have hU_deg : HasDegBound U s1 s2 := by
        dsimp [U]
        apply bpFinSum_deg_bound; intro u
        apply bpFinSum_deg_bound; intro k
        apply hasDegBound_scale
        intro px py hxy; simp only [bpMonom]
        have hu_le := Nat.lt_succ_iff.mp u.isLt
        have hw_le := Nat.lt_succ_iff.mp (H.yOfIdx r s2 k).isLt
        have hnot : ¬ (px = u.val ∧ py = (H.yOfIdx r s2 k).val) := by omega
        simp [hnot]
      have hU_safe : ∀ w, H.isForbiddenYDeg r w → ∀ px, U px w = 0 := by
        intro w hw px
        dsimp [U]; rw [bpFinSum_apply]
        refine Eq.trans ?_ (finSum_zero (s1 + 1))
        apply finSum_congr; intro u
        rw [bpFinSum_apply]
        refine Eq.trans ?_ (finSum_zero nY)
        apply finSum_congr; intro k
        simp only [bpScale, bpMonom]
        have hne : w ≠ (H.yOfIdx r s2 k).val := fun heq =>
          H.yOfIdx_not_forbidden r s2 k (heq ▸ hw)
        simp [hne]
      have hcert_nz := H.certOp_ne_zero r s1 s2 U hU_deg hU_nz (Or.inr hU_safe)
      rw [← hEq, htele0] at hcert_nz
      obtain ⟨px, py, hne⟩ := hcert_nz
      exact hne rfl
  -- Combine existence, telescoper property, and bit-size bound!
  refine ⟨P, ⟨hP_nz, ⟨U, hEq⟩⟩, ?_⟩
  intro i j
  let colP : Fin V_P := ⟨i.val * (d + 1) + j.val, by
    have h1 : i.val * (d + 1) + j.val < i.val * (d + 1) + (d + 1) := Nat.add_lt_add_left j.isLt _
    have h2 : i.val * (d + 1) + (d + 1) = (i.val + 1) * (d + 1) := (Nat.succ_mul i.val (d + 1)).symm
    have h3 : (i.val + 1) * (d + 1) ≤ (r + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) i.isLt
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩
  exact hbits colP

/-- **EXPLICIT ORDER-DEGREE CURVE SUFFICIENCY THEOREM**:
    For any `r ≥ max 1 (H.gamma + phi - 1)` and any `d` satisfying
        `(r + 2 - H.gamma - phi) * d >
           (H.gamma - 1 + phi) * (H.dx0 + (r - 1) * H.sigma_x + 1) +
           H.sigma_x * (H.dy0 + r * H.gamma + 1) - (r + 1)`,
    we have `sysE H r d < sysVP r d + sysVQ H r d` (so the main theorem applies!). -/
theorem order_degree_surplus_pos (H : HyperExpData) (r d : Nat) (hr1 : 1 ≤ r)
    (hr_min : H.gamma + H.phiFlag r (H.sysS2 r) ≤ r + 1)
    (hd_curve : (H.gamma - 1 + H.phiFlag r (H.sysS2 r)) * (H.dx0 + (r - 1) * H.sigma_x + 1) +
                H.sigma_x * (H.dy0 + r * H.gamma + 1) <
                (r + 1) + (r + 2 - H.gamma - H.phiFlag r (H.sysS2 r)) * d) :
    H.sysE r d < sysVP r d + H.sysVQ r d := by
  let phi := H.phiFlag r (H.sysS2 r)
  let Ax := H.dx0 + d + (r - 1) * H.sigma_x + 1
  let Ay := H.dy0 + (r - 1) * H.gamma + 1
  have hphi_le : phi ≤ 1 := by dsimp [phi, phiFlag]; split <;> decide
  have hgpos : 1 ≤ H.gamma := H.hgamma_pos
  have hEx : H.sysEx r d + 1 = Ax + H.sigma_x := by
    dsimp [sysEx, Ax]
    have : (r - 1) * H.sigma_x + H.sigma_x = r * H.sigma_x := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hEy : H.sysEy r + 1 = Ay + H.gamma := by
    dsimp [sysEy, Ay]
    have : (r - 1) * H.gamma + H.gamma = r * H.gamma := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hS1 : H.sysS1 r d + 1 = Ax := rfl
  have hNY : H.numAllowedY r (H.sysS2 r) = Ay + 1 - phi := rfl
  -- Compute E and V_Q in terms of Ax and Ay
  have hE_eq : H.sysE r d = Ax * Ay + Ax * H.gamma + H.sigma_x * (Ay + H.gamma) := by
    unfold sysE; rw [hEx, hEy, Nat.add_mul, Nat.mul_add]
  have hVQ_eq : H.sysVQ r d = Ax * Ay + Ax * (1 - phi) := by
    unfold sysVQ; rw [hS1, hNY]
    have h1 : Ay + 1 - phi = Ay + (1 - phi) := by omega
    rw [h1, Nat.mul_add]
  have hAx_diff : Ax * H.gamma = Ax * (1 - phi) + Ax * (H.gamma - 1 + phi) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hVP_eq : sysVP r d = (r + 1) + (r + 1) * d := by
    unfold sysVP; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hAx_split : Ax = (H.dx0 + (r - 1) * H.sigma_x + 1) + d := by dsimp [Ax]; omega
  have h1 : Ax * (H.gamma - 1 + phi) =
      (H.gamma - 1 + phi) * (H.dx0 + (r - 1) * H.sigma_x + 1) + (H.gamma - 1 + phi) * d := by
    rw [hAx_split, Nat.add_mul, Nat.mul_comm (H.dx0 + (r - 1) * H.sigma_x + 1), Nat.mul_comm d]
  have h2 : (r + 1) * d = (H.gamma - 1 + phi) * d + (r + 2 - H.gamma - phi) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  have h3 : Ay + H.gamma = H.dy0 + r * H.gamma + 1 := by
    dsimp [Ay]; have : (r - 1) * H.gamma + H.gamma = r * H.gamma := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  rw [hE_eq, hVQ_eq, hVP_eq, hAx_diff, h1, h2, h3]
  have hd_curve' : (H.gamma - 1 + phi) * (H.dx0 + (r - 1) * H.sigma_x + 1) +
                   H.sigma_x * (H.dy0 + r * H.gamma + 1) <
                   (r + 1) + (r + 2 - H.gamma - phi) * d := hd_curve
  omega

/-- **EXPLICIT SPLIT BIT-SIZE UPPER BOUND**:
    When `1 ≤ R_Q ≤ R_P` and `E < V_P + V_Q`, the Weighted Siegel bit-size bound satisfies
        `siegelBitBound E V_P V_Q R_P R_Q ≤
           max 1 (((E - V_Q) * bitLen R_P + V_Q * bitLen R_Q + E + V_Q + (V_P + V_Q - E) - 1) / (V_P + V_Q - E))`,
    showing explicitly that the large telescoper block `bitLen R_P` is weighted only by
    `E - V_Q ≤ V_P - 1`, the much smaller certificate block `bitLen R_Q` is weighted by `V_Q`,
    and the entire bit length is divided by the nullspace surplus `Δ = V_P + V_Q - E`. -/
theorem siegelBitBound_le_split (E V_P V_Q R_P R_Q : Nat)
    (hRQ_pos : 1 ≤ R_Q) (hRQ_le : R_Q ≤ R_P) (hDelta : E < V_P + V_Q) :
    siegelBitBound E V_P V_Q R_P R_Q ≤
      max 1 (((E - V_Q) * bitLen R_P + V_Q * bitLen R_Q + E + V_Q + (V_P + V_Q - E) - 1) / (V_P + V_Q - E)) := by
  have hRP_pos : 1 ≤ R_P := Nat.le_trans hRQ_pos hRQ_le
  have hRQ_ne : R_Q ≠ 0 := by omega
  have hk_le : bitLen R_Q ≤ bitLen R_P := by
    apply bitLen_le_of_lt_pow
    exact Nat.lt_of_le_of_lt hRQ_le (lt_two_pow_bitLen R_P)
  have hkMax : max (bitLen R_P) (bitLen R_Q) = bitLen R_P := Nat.max_eq_left hk_le
  -- Show Nat.log2 (R_P / R_Q) + bitLen R_Q + 1 ≥ bitLen R_P
  have hs_ge : bitLen R_P ≤ Nat.log2 (R_P / R_Q) + bitLen R_Q + 1 := by
    have h1 : 2 ^ (bitLen R_P - 1) ≤ R_P := two_pow_bitLen_sub_one_le hRP_pos
    have h2 : R_Q < 2 ^ bitLen R_Q := lt_two_pow_bitLen R_Q
    have hq_pos : 1 ≤ R_P / R_Q := (Nat.le_div_iff_mul_le hRQ_pos).mpr (by simpa using hRQ_le)
    have hq_lt : R_P / R_Q < 2 ^ (Nat.log2 (R_P / R_Q) + 1) := by
      have hne : R_P / R_Q ≠ 0 := by omega
      exact Nat.lt_log2_self
    have hRP_lt : R_P < (R_P / R_Q + 1) * R_Q := by
      have hmod := Nat.div_add_mod R_P R_Q
      have hmlt := Nat.mod_lt R_P hRQ_pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (R_P / R_Q) R_Q]
      omega
    have hRP_lt2 : R_P < 2 ^ (Nat.log2 (R_P / R_Q) + 1 + bitLen R_Q) := by
      rw [Nat.pow_add]
      have hA : R_P / R_Q + 1 ≤ 2 ^ (Nat.log2 (R_P / R_Q) + 1) := hq_lt
      have hB : (R_P / R_Q + 1) * R_Q < 2 ^ (Nat.log2 (R_P / R_Q) + 1) * 2 ^ bitLen R_Q := by
        have h1' : (R_P / R_Q + 1) * R_Q < (R_P / R_Q + 1) * 2 ^ bitLen R_Q :=
          Nat.mul_lt_mul_of_pos_left h2 (Nat.succ_pos _)
        have h2' : (R_P / R_Q + 1) * 2 ^ bitLen R_Q ≤ 2 ^ (Nat.log2 (R_P / R_Q) + 1) * 2 ^ bitLen R_Q :=
          Nat.mul_le_mul_right _ hA
        exact Nat.lt_of_lt_of_le h1' h2'
      exact Nat.lt_trans hRP_lt hB
    have hbl := bitLen_le_of_lt_pow hRP_lt2
    omega
  -- Now compare numerators in siegelBitBound
  unfold siegelBitBound
  simp only [hRQ_ne, ↓reduceIte, hkMax]
  let delta := V_P + V_Q - E
  have hnum_le : E * (1 + bitLen R_P) - Nat.log2 (R_P / R_Q) * V_Q ≤
      (E - V_Q) * bitLen R_P + V_Q * bitLen R_Q + E + V_Q := by
    have h1 : E * (1 + bitLen R_P) = E + E * bitLen R_P := by rw [Nat.mul_add, Nat.mul_one]
    rw [h1]
    have h2 : bitLen R_P * V_Q ≤ (Nat.log2 (R_P / R_Q) + bitLen R_Q + 1) * V_Q :=
      Nat.mul_le_mul_right V_Q hs_ge
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h2
    by_cases hEV : V_Q ≤ E
    · have h3 : E * bitLen R_P = (E - V_Q) * bitLen R_P + V_Q * bitLen R_P := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [h3, Nat.mul_comm V_Q (bitLen R_P), Nat.mul_comm V_Q (bitLen R_Q)]
      omega
    · have h3 : E * bitLen R_P ≤ V_Q * bitLen R_P := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm V_Q (bitLen R_P)] at h3
      rw [Nat.mul_comm V_Q (bitLen R_Q)]
      omega
  have hdiv_le : (E * (1 + bitLen R_P) - Nat.log2 (R_P / R_Q) * V_Q + (V_P + V_Q - E) - 1) / (V_P + V_Q - E) ≤
      ((E - V_Q) * bitLen R_P + V_Q * bitLen R_Q + E + V_Q + (V_P + V_Q - E) - 1) / (V_P + V_Q - E) :=
    Nat.div_le_div_right (by omega)
  exact Nat.max_le.mpr ⟨Nat.le_max_left 1 _, Nat.le_trans hdiv_le (Nat.le_max_right 1 _)⟩

/-- Convenience constructor for unfactored hyperexponential terms (`bstar = b`, `bx = D_x b`, `by_ = D_y b`). -/
def ofUnfactored
    (m : Nat) (hm_pos : 1 ≤ m)
    (a b c0 : BivPoly) (L : Nat) (cs : Fin L → BivPoly) (etildes : Fin L → Int)
    (dax day dbx dby dx0 dy0 : Nat) (dcx dcy : Fin L → Nat)
    (ha_deg : HasDegBound a dax day)
    (hb_deg : HasDegBound b dbx dby)
    (hc0_deg : HasDegBound c0 dx0 dy0)
    (hcs_deg : ∀ l, HasDegBound (cs l) (dcx l) (dcy l))
    (hb_ydeg : ∃ i, b i dby ≠ 0)
    (hcs_ydeg : ∀ l, ∃ i, cs l i (dcy l) ≠ 0)
    (hc0_nz : IsNonZero c0)
    (hgamma_pos : 1 ≤ max day dby + dby + finSumNat L dcy) : HyperExpData where
  m := m
  hm_pos := hm_pos
  a := a
  b := b
  bstar := b
  bx := bpDx b
  by_ := bpDy b
  c0 := c0
  L := L
  cs := cs
  etildes := etildes
  dax := dax
  day := day
  dbx := dbx
  dby := dby
  dbstarx := dbx
  dbstary := dby
  dx0 := dx0
  dy0 := dy0
  dcx := dcx
  dcy := dcy
  ha_deg := ha_deg
  hb_deg := hb_deg
  hbstar_deg := hb_deg
  hbx_deg := hasDegBound_dx hb_deg
  hby_deg := hasDegBound_dy_sub hb_deg
  hby_zero := fun h0 => bpDy_eq_zero_of_deg_zero (h0 ▸ hb_deg)
  hc0_deg := hc0_deg
  hcs_deg := hcs_deg
  hb_ydeg := hb_ydeg
  hbstar_ydeg := hb_ydeg
  hcs_ydeg := hcs_ydeg
  hc0_nz := hc0_nz
  hbx_eq := rfl
  hby_eq := rfl
  hgamma_pos := hgamma_pos

end HyperExpData

end HyperExpBitSize

#print axioms HyperExpBitSize.weighted_siegel_lemma
#print axioms HyperExpBitSize.weighted_siegel_bitsize
#print axioms HyperExpBitSize.HyperExpData.certOp_ne_zero
#print axioms HyperExpBitSize.HyperExpData.order_degree_surplus_pos
#print axioms HyperExpBitSize.HyperExpData.siegelBitBound_le_split
#print axioms HyperExpBitSize.HyperExpData.hyperexp_telescoper_bitsize_bound
